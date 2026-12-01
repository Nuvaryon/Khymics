using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed partial class StackSlotForwarding
{
    /// <summary>
    /// <c>IL2CPP_NO_SPILL_VALUE_STABILITY=1</c>：关掉 <see cref="SpillStability"/>，退回「写进槽的式子原样代到后面的读上」。
    /// </summary>
    private static readonly bool DisabledSpillValueStability =
        Environment.GetEnvironmentVariable("IL2CPP_NO_SPILL_VALUE_STABILITY") == "1";

    /// <summary>
    /// 槽表里的一项说的是「这一格里现在装的就是这个式子的值」。式子是写的那一刻求的值；把它代到后面的读上，等于在读的地方重新求一遍，
    /// 得还是同一个值、求值本身也不能多做事才行：
    /// <list type="number">
    /// <item>式子里没有写内存的求值（调用、分配）——重算就是再做一次（<see cref="IsReevaluable"/>）；</item>
    /// <item>写与读之间没有哪条语句写到式子读的内存（按片区判别名，<see cref="StorageRegions"/>）；</item>
    /// <item>写与读之间式子读的局部 / 形参没被改过。</item>
    /// </list>
    /// 后两条用 <see cref="SemanticValueStability"/> 的账（各趟「把定义式抄到使用点」用的同一套），这里只是一句一句地问。
    /// 不满足的项从表里拿掉：那次读照旧读帧，写留着，帧变量恢复把这一格建成局部（<c>old = this.count; this.count = 5; return old;</c>）。
    ///
    /// 本趟沿用的前提：不是从本帧 <c>sp</c> 派生的指针不指着本帧的溅出格（槽的内容一直是按这条跨过堆上的写前递的）。
    /// 帧上按确切位移的读（式子里嵌着的 <c>load(sp, off)</c>）由本趟自己按位移跟踪（<see cref="DropSlotsReading"/>），不在这里重复判。
    /// </summary>
    private sealed class SpillStability
    {
        private readonly SemanticValueStability _stability;
        private readonly StorageRegions _regions;
        private readonly IReadOnlyDictionary<int, SemanticExpression> _definitions;
        private readonly Dictionary<int, bool> _frameLocals;
        private readonly Dictionary<SemanticExpression, ValueDependencies> _dependencies = new(ReferenceEqualityComparer.Instance);
        private readonly HashSet<(int Local, long Offset)> _stale = [];
        private UniqueDependents? _unique;

        public SpillStability(
            SemanticMethod method,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            Dictionary<int, bool> frameLocals)
        {
            _stability = new SemanticValueStability(method);
            _definitions = definitions;
            _frameLocals = frameLocals;
            // 若本方法把帧地址交给了调用、写入堆/Span 或取址逃逸，未知指针（例如 Span<T> / 返回的 ref）
            // 就可能指回本帧，不能再假设 unknownPointers 只在帧外。
            var unknownRegion = MethodEscapesFrameAddress(method, definitions, frameLocals)
                ? StorageRegion.Any
                : StorageRegion.Outside;
            _regions = new StorageRegions(definitions, IsOwnFrame, unknownPointers: unknownRegion);
        }

        private static bool MethodEscapesFrameAddress(
            SemanticMethod method,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            Dictionary<int, bool> frameLocals)
        {
            bool IsFrameExpr(SemanticExpression expr) =>
                expr is SemanticExpression.Local local && IsFrameSlot((local.Id, 0), definitions, frameLocals)
                || expr is SemanticExpression.Binary { Operator: "+" or "-", Left: SemanticExpression.Local leftLocal }
                    && IsFrameSlot((leftLocal.Id, 0), definitions, frameLocals)
                || expr is SemanticExpression.AddressOf;

            bool IsFrameStoreTarget(SemanticStatement.StoreIntrinsic store)
            {
                if (store.Arguments.Length < 2)
                {
                    return false;
                }

                if (store.Name == "store.unknown")
                {
                    return IsFrameExpr(store.Arguments[1]);
                }

                var addrIndex = store.ValueCount > 0 && store.ValueCount < store.Arguments.Length
                    ? store.ValueCount
                    : store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _)
                        ? store.Arguments.Length - 2
                        : store.Arguments.Length - 1;
                return IsFrameExpr(store.Arguments[addrIndex]);
            }

            foreach (var block in method.Blocks)
            {
                foreach (var statement in block.Statements)
                {
                    // 帧地址作为值存进非本帧的堆/外部内存（例如 Span<T>._pointer = &slot）：未知指针此后可指回本帧。
                    // 仅将帧地址溅出到本帧另一个栈槽（store.unknown(sp+88, sp, 24)）属于帧内保存，并未外泄到堆。
                    if (statement is SemanticStatement.StoreIntrinsic { Arguments: [var stored, ..] } store
                        && IsFrameExpr(stored)
                        && !IsFrameStoreTarget(store))
                    {
                        return true;
                    }

                    if (statement is SemanticStatement.Assign { Target: not SemanticExpression.Local, Value: var assigned }
                        && IsFrameExpr(assigned))
                    {
                        return true;
                    }

                    foreach (var expr in SemanticExpressionWalk.All(statement))
                    {
                        if (expr is SemanticExpression.AddressOf or SemanticExpression.StackAlloc)
                        {
                            return true;
                        }
                    }
                }
            }

            return false;
        }

        /// <summary>
        /// 这个局部是本方法帧上的地址，口径就是本趟自己的（<see cref="IsFrameSlot"/>）：<c>sp</c> 派生的、几路帧地址汇合成的 φ、
        /// 整个方法里从没赋过值的入口寄存器（帧指针、返回值缓冲区这一类，都是这次调用独占的存储）。
        /// </summary>
        private bool IsOwnFrame(int local) => IsFrameSlot((local, 0), _definitions, _frameLocals);

        /// <summary>式子里没有写内存的求值（调用、分配、挂起）：在别处重算一遍不多做任何事。</summary>
        public static bool IsReevaluable(SemanticExpression value) =>
            !SemanticExpressionWalk.All(value).Any(EvaluationEffects.WritesMemory);

        public StatementWrites WritesAt(int block, int index) => _stability.WritesAt(block, index, _regions);

        /// <summary>这一格的式子在某个点上失效过：那之后的读没有换成值，写不能按「读都换掉了」删。</summary>
        public bool WentStale((int Local, long Offset) slot) => _stale.Contains(slot);

        public ValueDependencies DependenciesOf(SemanticExpression value)
        {
            if (!_dependencies.TryGetValue(value, out var known))
            {
                _dependencies[value] = known = _stability.DependenciesOf(value, _regions, TrackedByOffset);
            }

            return known;
        }

        private bool TrackedByOffset(SemanticExpression node) =>
            node is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown" }
            && TryLoadLocation(node, _definitions, out var local, out _)
            && IsOwnFrame(local);

        /// <summary>同块槽表（含继承来的）：拿掉这条语句之后已经不是原值的项。</summary>
        public void DropChanged(
            StatementWrites writes,
            Dictionary<(int Local, long Offset), SemanticExpression> slots,
            int? unchangedLocal)
        {
            if (writes.IsNothing || slots.Count == 0)
            {
                return;
            }

            List<(int Local, long Offset)>? changed = null;
            foreach (var (slot, value) in slots)
            {
                if (writes.Changes(DependenciesOf(value), unchangedLocal))
                {
                    (changed ??= []).Add(slot);
                }
            }

            if (changed is null)
            {
                return;
            }

            foreach (var slot in changed)
            {
                slots.Remove(slot);
                _stale.Add(slot);
            }
        }

        /// <summary>
        /// unique 表：这条语句之后式子已经不是原值的槽，此刻起读到的不再能用那次写的式子代（<see cref="UniqueReach.Other"/>），
        /// 直到那次写再执行一遍。
        /// </summary>
        public void MarkChanged(
            StatementWrites writes,
            IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
            Dictionary<(int Local, long Offset), UniqueReach> reach,
            int? unchangedLocal)
        {
            if (writes.IsNothing || unique.Count == 0)
            {
                return;
            }

            var dependents = _unique ??= new UniqueDependents(unique, this);
            if (writes.Memory != StorageRegion.None)
            {
                foreach (var (slot, region) in dependents.Memory)
                {
                    if (StorageRegions.MayOverlap(writes.Memory, region))
                    {
                        Mark(slot);
                    }
                }
            }

            foreach (var local in writes.Locals)
            {
                if (local != unchangedLocal)
                {
                    MarkAll(dependents.ByLocal, local);
                }
            }

            foreach (var parameter in writes.Parameters)
            {
                MarkAll(dependents.ByParameter, parameter);
            }

            foreach (var local in writes.AssignedLocals)
            {
                if (local != unchangedLocal)
                {
                    MarkAll(dependents.ByAddressedLocal, local);
                }
            }

            foreach (var parameter in writes.AssignedParameters)
            {
                MarkAll(dependents.ByAddressedParameter, parameter);
            }

            void MarkAll(Dictionary<int, List<(int Local, long Offset)>> readers, int id)
            {
                if (readers.TryGetValue(id, out var slots))
                {
                    foreach (var slot in slots)
                    {
                        Mark(slot);
                    }
                }
            }

            void Mark((int Local, long Offset) slot)
            {
                if (reach.GetValueOrDefault(slot) == UniqueReach.Unique)
                {
                    reach[slot] = UniqueReach.Other;
                    _stale.Add(slot);
                }
            }
        }

        /// <summary>
        /// 这条语句求值的过程中，有没有一次写内存的求值（调用、分配）排在一处可能读槽的地方前面（<c>x = Call() + [sp+16]</c>）。
        /// 槽表是按语句推进的：这种语句里排在后面的那次读，看到的得是调用之后的表。求值顺序按 C# 的：操作数从左到右、先子表达式后自己。
        /// 读槽总要提到槽的基址：帧基址局部，或表里某一项的基址局部；写语句自己的写基址不算读。
        /// </summary>
        public bool WritesBeforeSlotRead(
            SemanticStatement statement,
            IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots)
        {
            SemanticExpression? ownBase = null;
            if (statement is SemanticStatement.StoreIntrinsic store)
            {
                var basis = StoreBaseIndex(store.Arguments);
                if (basis >= 0 && basis < store.Arguments.Length && store.Arguments[basis] is SemanticExpression.Local)
                {
                    ownBase = store.Arguments[basis];
                }
            }

            var written = false;
            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                if (!ReferenceEquals(root, ownBase) && Visit(root))
                {
                    return true;
                }
            }

            return false;

            bool Visit(SemanticExpression node)
            {
                // lambda 的体不在这条语句里执行。
                if (node is SemanticExpression.Lambda)
                {
                    return false;
                }

                foreach (var child in SemanticExpressionWalk.Children(node))
                {
                    if (Visit(child))
                    {
                        return true;
                    }
                }

                if (written
                    && node is SemanticExpression.Local local
                    && (IsFrameSlot((local.Id, 0), _definitions, _frameLocals) || slots.Keys.Any(slot => slot.Local == local.Id)))
                {
                    return true;
                }

                written |= EvaluationEffects.WritesMemory(node);
                return false;
            }
        }

        /// <summary>式子在这几块从头执行到尾之后还是原来那个值（分支条件跨过两臂拿到汇合块重算）。</summary>
        public bool SurvivesBlocks(SemanticExpression value, IEnumerable<SemanticBlock> blocks)
        {
            if (!IsReevaluable(value))
            {
                return false;
            }

            var dependencies = DependenciesOf(value);
            if (dependencies.IsInvariant)
            {
                return true;
            }

            foreach (var block in blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    if (WritesAt(block.Id, index).Changes(dependencies))
                    {
                        return false;
                    }
                }
            }

            return true;
        }

        /// <summary>unique 表里每个槽的式子依赖什么，倒过来记：改了某个局部 / 写了某片内存，哪些槽的式子跟着失效。</summary>
        private sealed class UniqueDependents
        {
            public UniqueDependents(
                IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
                SpillStability stability)
            {
                foreach (var (slot, value) in unique)
                {
                    var dependencies = stability.DependenciesOf(value);
                    if (dependencies.Memory != StorageRegion.None)
                    {
                        Memory.Add((slot, dependencies.Memory));
                    }

                    Note(ByLocal, dependencies.Locals, slot);
                    Note(ByParameter, dependencies.Parameters, slot);
                    Note(ByAddressedLocal, dependencies.AddressedLocals, slot);
                    Note(ByAddressedParameter, dependencies.AddressedParameters, slot);
                }
            }

            public List<((int Local, long Offset) Slot, StorageRegion Region)> Memory { get; } = [];

            public Dictionary<int, List<(int Local, long Offset)>> ByLocal { get; } = [];

            public Dictionary<int, List<(int Local, long Offset)>> ByParameter { get; } = [];

            public Dictionary<int, List<(int Local, long Offset)>> ByAddressedLocal { get; } = [];

            public Dictionary<int, List<(int Local, long Offset)>> ByAddressedParameter { get; } = [];

            private static void Note(Dictionary<int, List<(int Local, long Offset)>> readers, IReadOnlySet<int> ids, (int Local, long Offset) slot)
            {
                foreach (var id in ids)
                {
                    if (!readers.TryGetValue(id, out var slots))
                    {
                        readers[id] = slots = [];
                    }

                    slots.Add(slot);
                }
            }
        }
    }
}
