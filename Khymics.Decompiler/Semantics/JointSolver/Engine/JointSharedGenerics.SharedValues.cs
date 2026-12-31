using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Analyst;
using Khymics.Decompiler.Semantics.Fgs;
using TransferArm = Khymics.Decompiler.Semantics.JointSolver.ParallelAssignmentFacts.Arm;
using CopyPlan = Khymics.Decompiler.Semantics.JointSolver.ExclusiveCopyFacts.Plan;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static partial class JointSharedGenericsSolver
{
    private static partial class SharedValueSolver
    {
        private sealed partial class Shape
        {
        private bool IsSelectForSlot(SemanticExpression expr, long slotOffset, int paramIndex)
        {
            var peeled = Peel(FrameSlotFacts.UnwrapPointerCast(expr), _definitions);
            return peeled is SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select", Arguments: [var cond, var y, var n] }
                && IsValueTypeTest(cond, out var pos, out _)
                && Peel(pos ? y : n, _definitions) is SemanticExpression.Parameter p
                && p.Index == paramIndex
                && _frame.Value.Form(pos ? n : y) is { IsFrame: true, Constant: var off }
                && off == slotOffset;
        }

        /// <summary>memcpy 的目的地直接是 T 形参：按值的 T 形参从来不会被这样写，这是 <c>out T</c> / <c>ref T</c>，形参就是那个数据指针。</summary>
        private Pointer? WrittenParameter(SemanticExpression destination) =>
            destination is SemanticExpression.Parameter parameter && SharedValueType(parameter.Type) is not null
                ? new ParameterPointer(parameter)
                : null;

        private TypeConstraint? SharedValueType(TypeConstraint type) =>
            KeyOf(type) is { } key && _storage.Shared(key) ? type : null;

        /// <summary>
        /// φ 的一路是一颗对象引用（不是任何一种数据指针）：完全共享体里只有 UnBox / UnBox_Any 交回的数据指针会是这样——按隐式拆箱的约定
        /// 写成了对象本身（带缓冲的 UnBox_Any 引用类型那臂交的是缓冲，同样写成对象）。另一路是 T 的栈槽时这次汇合就是「(T)obj 或那颗 T」：
        /// actor ReflectionHelper.GetAttribute&lt;T&gt; 的 `return (attrs == null || attrs.Length == 0) ? default(T) : (T)attrs[0]`，
        /// 认不出时整块放弃、返回缺失写成 `throw null`。
        /// 源局部本身也可以是多处赋值的 φ（每条写都是托管对象引用或装箱结果，例如 ComplexTypeSerializer.ReadValue 汇合各分支反序列化出的 object）。
        /// </summary>
        private Pointer? Unboxed(SemanticExpression source)
        {
            if (IsBoxedObject(source))
            {
                return new UnboxedPointer(source);
            }

            if (source is SemanticExpression.RuntimeIntrinsic call
                && RuntimeOperandFacts.TryBufferedUnbox(call, out var unboxObj, out var unboxType, out var unboxScratch, _definitions)
                && TryCoerceBufferedUnboxObject(unboxObj, call.Evidence, helperBound: call.Operation == RuntimeOperation.BoxUnbox, out var coercedObj)
                && TryToken(unboxType) is { } unboxToken
                && Resolve(unboxScratch) is SlotPointer scratchSlot
                && unboxScratch.Id == scratchSlot.Slot
                && SameToken(_slots[scratchSlot.Slot], unboxToken))
            {
                return new UnboxedPointer(coercedObj);
            }

            return null;
        }

        private bool TryCoerceBufferedUnboxObject(SemanticExpression unboxObj, EvidenceSet evidence, bool helperBound, out SemanticExpression coerced)
        {
            coerced = unboxObj;
            if (IsBoxedObject(unboxObj))
            {
                return true;
            }

            if (unboxObj.Type is TypeConstraint.ManagedValue { Type: var aggregate }
                && _layout is IInstanceFieldLookup fields
                && fields.UnboxedInstanceSize(aggregate, _method.Method.DeclaringType) is > 8 and <= 16
                && fields.FindInstanceField(aggregate, 0, _method.Method.DeclaringType) is
                    { Type: TypeConstraint.ManagedReference { Type: { } reference } }
                && IsBoxReference(reference))
            {
                var word = RegisterLanes.ObjectWord(unboxObj, evidence, _coreLib);
                if (word.Type is TypeConstraint.ManagedReference)
                {
                    coerced = word;
                    return true;
                }
            }

            if (!helperBound
                || unboxObj is SemanticExpression.Local loc && (_slots.ContainsKey(loc.Id) || _allocations.Contains(loc.Id))
                || unboxObj.Type is TypeConstraint.ManagedValue or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef
                    or TypeConstraint.Float or TypeConstraint.Enum
                || _frame.Value.MayReferToFrame(unboxObj))
            {
                return false;
            }

            if (unboxObj.Type is not TypeConstraint.ManagedReference)
            {
                coerced = new SemanticExpression.Unary(
                    "cast",
                    unboxObj,
                    new TypeConstraint.ManagedReference(new TypeKey(_coreLib, "System", "Object"), evidence),
                    evidence);
            }

            return true;
        }

        private Dictionary<int, SemanticExpression>? _boxedLocals;

        private bool IsBoxedObject(SemanticExpression value) =>
            value is SemanticExpression.Local local && _writes.ContainsKey(local.Id)
                ? (_boxedLocals ??= Copies.Prove((target, source) =>
                    !_allocations.Contains(target.Id) && !_slots.ContainsKey(target.Id),
                    (target, source) => BoxSource(target, source) ? source : null, static (_, _) => true)).ContainsKey(local.Id)
                : BoxSource(value, value);

        // An unresolved short name is evidence of neither shared storage nor an
        // object reference. In particular a failed field binding must not turn
        // into a successful unbox merely because a parameter has a reference view.
        private static bool IsBoxReference(TypeKey key) =>
            !FactDbSemanticAdapters.IsBareTypeParameter(key) && !SharedStorageFacts.Marker(key) && !ManagedArrayType.IsArray(key);

        private bool BoxSource(SemanticExpression target, SemanticExpression source) =>
            source.Type is TypeConstraint.ManagedReference { Type: { } boxed }
                && IsBoxReference(boxed)
            || source is SemanticExpression.Unary { Operator: "box" }
                or SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box }
            || source is SemanticExpression.ArrayElement { Array: var array }
                && VectorElement(array) is TypeConstraint.ManagedReference { Type: { } held } && IsBoxReference(held);

        private bool IsPointerAlias(int local) =>
            !_slots.ContainsKey(local)
            && _definitions.TryGetValue(local, out var definition)
            && Resolve(definition) is SlotPointer or PhiPointer;

        /// <summary>
        /// 从一块的地址算出来、却没有人读的局部：算完就丢了，不是这块的用法。调用前把 sp 挪到最低一块下面给栈传实参腾地方
        /// （<c>sub sp, x10, #16</c>）就是这样——那几格写进调用的实参表之后，这个 sp 再没人提。
        /// </summary>
        private bool IsUnreadArithmetic(SemanticStatement.Assign assign) =>
            assign.Target is SemanticExpression.Local target && (_unreadArithmetic ??= UnreadArithmetic()).Contains(target.Id);

        private bool IsLocalReadAnywhere(int localId) =>
            (_readLocals ??= CollectReadLocals()).Contains(localId);

        private HashSet<int>? _readLocals;

        private HashSet<int> CollectReadLocals()
        {
            var read = new HashSet<int>();
            foreach (var statement in _method.Blocks.SelectMany(block => block.Statements))
            {
                var exprs = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                    ? SemanticExpressionWalk.All(assign.Value)
                    : SemanticExpressionWalk.All(statement);
                foreach (var node in exprs)
                {
                    if (node is SemanticExpression.Local loc)
                    {
                        read.Add(loc.Id);
                    }
                }
            }

            return read;
        }

        private HashSet<int>? _unreadArithmetic;

        /// <summary>每次赋值都只是地址算术、读它的又只有这样的局部的定义：一串算完没人用的地址（调用后 <c>add sp, sp, #16</c> 挪回去的那个 sp 也在里面）。</summary>
        private HashSet<int> UnreadArithmetic() => ComputeUnreadArithmetic(null);

        private HashSet<int> ComputeUnreadArithmetic(IReadOnlyDictionary<int, SemanticBlock>? rewritten)
        {
            static bool Arithmetic(SemanticExpression value) =>
                SemanticExpressionWalk.All(value).All(node => node is SemanticExpression.Local or SemanticExpression.Constant or SemanticExpression.Binary
                    or SemanticExpression.RuntimeIntrinsic { Name: WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback });

            var readers = new Dictionary<int, HashSet<int>>();
            var writeValues = new Dictionary<int, List<SemanticExpression>>();
            foreach (var block in _method.Blocks)
            {
                var statements = rewritten is not null && rewritten.TryGetValue(block.Id, out var changed)
                    ? changed.Statements
                    : block.Statements;
                foreach (var statement in statements)
                {
                    if (ReferenceEquals(statement, Dropped)) continue;
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local assignedTarget } def)
                    {
                        if (!writeValues.TryGetValue(assignedTarget.Id, out var list))
                            writeValues[assignedTarget.Id] = list = [];
                        list.Add(def.Value);
                    }

                    var (reader, reads) = statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                        ? (target.Id, SemanticExpressionWalk.All(assign.Value))
                        : (-1, SemanticExpressionWalk.All(statement));
                    foreach (var read in reads.OfType<SemanticExpression.Local>())
                    {
                        if (!readers.TryGetValue(read.Id, out var set))
                        {
                            readers[read.Id] = set = [];
                        }

                        set.Add(reader);
                    }
                }
            }

            var candidates = writeValues
                .Where(pair => pair.Value.Count > 0 && pair.Value.All(Arithmetic))
                .Select(pair => pair.Key)
                .ToHashSet();
            var unread = new HashSet<int>();
            var grown = true;
            while (grown)
            {
                grown = false;
                foreach (var local in candidates)
                {
                    if (!unread.Contains(local)
                        && (!readers.TryGetValue(local, out var set) || set.All(reader => reader == local || unread.Contains(reader))))
                    {
                        unread.Add(local);
                        grown = true;
                    }
                }
            }

            return unread;
        }

        /// <summary>
        /// 证明在 <c>alloca</c> 栈槽 <c>base</c> 下方按对齐常量开辟的固定负偏移子栈区 <c>sub = base - K</c>（<c>K &gt; 0, K % alignment == 0</c>，含多步减法 <c>(base - 32) - 32</c>）：
        /// 若改写后其全部传递性使用仅限于死算术或区间严格落在 <c>[-K, 0)</c> 内的有界读写（永不触及 <c>[0, sizeof(T))</c>，亦不作为地址实参逃逸），
        /// 则该子栈区与上方 <c>T</c> 槽字节区间互不相交，绝不构成 <c>base</c> 泄漏。
        /// </summary>
        private HashSet<int> ComputeDisjointFixedSubFrames(
            IReadOnlyDictionary<int, SemanticBlock> rewritten,
            HashSet<int> postRewriteUnread)
        {
            var alignment = TargetAbiSpec.From(_method.Abi).StackAlignmentBytes;
            var postDefs = new Dictionary<int, List<SemanticExpression>>();
            var allStatements = new List<SemanticStatement>();
            foreach (var block in _method.Blocks)
            {
                var statements = rewritten.TryGetValue(block.Id, out var changed) ? changed.Statements : block.Statements;
                foreach (var stmt in statements)
                {
                    if (ReferenceEquals(stmt, Dropped)) continue;
                    allStatements.Add(stmt);
                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local t } a)
                    {
                        if (!postDefs.TryGetValue(t.Id, out var defs)) postDefs[t.Id] = defs = [];
                        defs.Add(a.Value);
                    }
                }
            }

            bool TryNegativeOffsetBelowStackBase(SemanticExpression expr, int depth, out long negOffset)
            {
                negOffset = 0;
                if (depth > 8) return false;
                if (expr is SemanticExpression.Local loc)
                {
                    if (IsStackBase(loc)) return false;
                    if (!postDefs.TryGetValue(loc.Id, out var defs) || defs.Count != 1) return false;
                    return TryNegativeOffsetBelowStackBase(defs[0], depth + 1, out negOffset);
                }

                if (expr is SemanticExpression.Binary { Operator: "-" or "sub", Left: var left, Right: var right }
                    && SemanticConstants.TryInt64(right, out var step) && step > 0 && step <= 0x10000)
                {
                    if (IsStackBase(left))
                    {
                        negOffset = -step;
                        return (-negOffset) % alignment == 0;
                    }

                    if (TryNegativeOffsetBelowStackBase(left, depth + 1, out var parentNeg))
                    {
                        negOffset = parentNeg - step;
                        return (-negOffset) % alignment == 0;
                    }
                }

                return false;
            }

            var seeds = new Dictionary<int, long>();
            foreach (var (localId, defs) in postDefs)
            {
                if (_slots.ContainsKey(localId) || _allocations.Contains(localId) || defs.Count != 1) continue;
                if (TryNegativeOffsetBelowStackBase(defs[0], 0, out var negOffset) && negOffset < 0)
                {
                    seeds[localId] = negOffset;
                }
            }

            var proven = new HashSet<int>();
            foreach (var (seedId, seedOffset) in seeds)
            {
                if (proven.Contains(seedId)) continue;
                var offsets = new Dictionary<int, long> { [seedId] = seedOffset };
                var queue = new Queue<int>();
                queue.Enqueue(seedId);
                var ok = true;

                while (ok && queue.TryDequeue(out var curId))
                {
                    var curOffset = offsets[curId];
                    foreach (var stmt in allStatements)
                    {
                        if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local defTarget } defAssign)
                        {
                            if (defTarget.Id == curId) continue;
                            if (!MentionsLocal(defAssign.Value, curId)) continue;
                            if (postRewriteUnread.Contains(defTarget.Id)) continue;
                            if (TryDerivedOffset(defAssign.Value, curId, curOffset, out var derivedOffset)
                                && derivedOffset < 0
                                && postDefs.TryGetValue(defTarget.Id, out var targetDefs) && targetDefs.Count == 1)
                            {
                                if (offsets.TryGetValue(defTarget.Id, out var existing))
                                {
                                    if (existing != derivedOffset) { ok = false; break; }
                                }
                                else
                                {
                                    offsets[defTarget.Id] = derivedOffset;
                                    queue.Enqueue(defTarget.Id);
                                }

                                continue;
                            }

                            if (IsSafeSubFrameReadOnlyAssign(defAssign.Value, curId, curOffset))
                            {
                                continue;
                            }

                            ok = false;
                            break;
                        }

                        if (!MentionsLocalStmt(stmt, curId)) continue;
                        if (IsSafeSubFrameStore(stmt, curId, curOffset)) continue;
                        ok = false;
                        break;
                    }
                }

                if (ok)
                {
                    proven.UnionWith(offsets.Keys);
                }
            }

            return proven;

            static bool MentionsLocal(SemanticExpression expr, int id) =>
                SemanticExpressionWalk.All(expr).Any(n => n is SemanticExpression.Local l && l.Id == id);

            static bool MentionsLocalStmt(SemanticStatement stmt, int id) =>
                SemanticExpressionWalk.All(stmt).Any(n => n is SemanticExpression.Local l && l.Id == id);

            static bool TryDerivedOffset(SemanticExpression expr, int baseId, long baseOffset, out long result)
            {
                result = 0;
                if (expr is SemanticExpression.Local l && l.Id == baseId)
                {
                    result = baseOffset;
                    return true;
                }

                if (expr is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub", Left: SemanticExpression.Local left, Right: var right }
                    && left.Id == baseId
                    && SemanticConstants.TryInt64(right, out var delta)
                    && Math.Abs(delta) <= 0x10000)
                {
                    result = expr is SemanticExpression.Binary { Operator: "-" or "sub" } ? baseOffset - delta : baseOffset + delta;
                    return true;
                }

                return false;
            }

            bool IsSafeSubFrameLoad(SemanticExpression expr, int id, long baseOffset)
            {
                if (expr is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: var args } load
                    || args.Length is < 1 or > 2)
                {
                    return false;
                }

                if (!TryAddressDisp(args[0], args.Length == 2 ? args[1] : null, id, out var disp))
                {
                    return false;
                }

                var width = load.AccessWidth > 0 ? load.AccessWidth : _abi.PointerSize;
                return baseOffset + disp >= -0x20000 && baseOffset + disp + width <= 0;
            }

            bool IsSafeSubFrameReadOnlyAssign(SemanticExpression rhs, int id, long baseOffset)
            {
                if (IsSafeSubFrameLoad(rhs, id, baseOffset)) return true;
                return false;
            }

            bool IsSafeSubFrameStore(SemanticStatement stmt, int id, long baseOffset)
            {
                if (stmt is not SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: var args } store
                    || args.Length < 2)
                {
                    return false;
                }

                // 存储的值绝不能引用子栈区地址本身（防止地址逃逸）。
                for (var i = 1; i < args.Length; i++)
                {
                    if (i == 2 && args.Length == 3 && SemanticConstants.TryInt64(args[2], out _)) continue;
                    if (MentionsLocal(args[i], id)) return false;
                }

                var explicitOffset = args.Length == 3 ? args[2] : null;
                if (!TryAddressDisp(args[0], explicitOffset, id, out var disp))
                {
                    return false;
                }

                var width = store.AccessWidth > 0 ? store.AccessWidth : _abi.PointerSize;
                return baseOffset + disp >= -0x20000 && baseOffset + disp + width <= 0;
            }

            static bool TryAddressDisp(SemanticExpression addr, SemanticExpression? extraOffset, int id, out long disp)
            {
                disp = 0;
                var extra = 0L;
                if (extraOffset is not null && !SemanticConstants.TryInt64(extraOffset, out extra))
                {
                    return false;
                }

                if (addr is SemanticExpression.Local l && l.Id == id)
                {
                    disp = extra;
                    return true;
                }

                if (addr is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub", Left: SemanticExpression.Local left, Right: var right }
                    && left.Id == id
                    && SemanticConstants.TryInt64(right, out var delta))
                {
                    disp = (addr is SemanticExpression.Binary { Operator: "-" or "sub" } ? -delta : delta) + extra;
                    return true;
                }

                return false;
            }
        }

        private void Trace(int local, SemanticStatement statement)
        {
            if (Tracing)
            {
                Console.Error.WriteLine($"[shared-values] {_method.Method.Name} 放弃 {local}：{SemanticDump.Statement(statement)}");
            }
        }

        private IEnumerable<int> SlotsBehind(SemanticExpression.Local local)
        {
            if (_transferred.ContainsKey(local.Id))
            {
                yield break;
            }

            switch (Resolve(local))
            {
                case SlotPointer slot:
                    yield return slot.Slot;
                    break;
                case PhiPointer phi:
                    foreach (var write in _writes[phi.Local])
                    {
                        if (_transfers.TryGetValue((write.Block, write.Index), out var rewrittenWrite)
                            && ReferenceEquals(rewrittenWrite, Dropped))
                        {
                            continue;
                        }

                        if (Resolve(write.Value) is SlotPointer member)
                        {
                            yield return member.Slot;
                        }
                    }

                    break;
            }
        }

        private bool TryAllocation(SemanticExpression value, out SemanticExpression token, out bool boxBuffer, bool namingOnly = false, bool allowOpenGenericType = false)
        {
            token = null!;
            boxBuffer = false;
            if (value is not SemanticExpression.Binary { Operator: "-" or "sub" } subtract
                || (!PointerRepresentation(subtract.Type) && !(allowOpenGenericType && KeyOf(subtract.Type) is { } openKey && _storage.Slot(openKey) is not null))
                || AlignedAmount(subtract.Right, namingOnly) is not var (sized, extra)
                || !IsStackBase(subtract.Left, allowOpenGenericType))
            {
                return false;
            }

            if (extra == 0)
            {
                token = sized;
                return true;
            }

            // Il2CppFakeBoxBuffer：对象头 + T。
            if (_layout.ObjectHeaderSize is { } header && extra == header)
            {
                token = sized;
                boxBuffer = true;
                return true;
            }

            return false;
        }

        /// <summary>局部是不是栈上地址（帧基址、或从它一路减出来的 alloca）。按局部记下：一串 alloca 一块接一块从上一块减出来，十几块的链按深度截断会够不到帧基址。</summary>
        private readonly Dictionary<int, bool> _stackBases = [];

        private RawPointer? UnmanagedRawPointer(SemanticExpression expression, Dictionary<int, SemanticExpression.Local> phis)
        {
            if (IsBoxedObject(expression))
            {
                return null;
            }

            foreach (var node in SemanticExpressionWalk.All(expression))
            {
                if (node is SemanticExpression.Local loc
                    && (_slots.ContainsKey(loc.Id) || _allocations.Contains(loc.Id) || phis.ContainsKey(loc.Id)))
                {
                    return null;
                }

                if (node is SemanticExpression.RuntimeIntrinsic { Name: "runtime.shared_return" })
                {
                    return null;
                }
            }

            // 仅接受明确证成非托管裸指针的表达式：NativePointer / IntPtr / UIntPtr、
            // 或由动态栈子分配（IL localloc 菱形/选择）产生的栈指针；绝不把未定型的堆地址（如未声明类型的 arr + 32）误当裸指针。
            if (!IsProvenUnmanagedRawPointer(expression, []))
            {
                return null;
            }

            return new RawPointer(expression);
        }

        private bool IsProvenUnmanagedRawPointer(SemanticExpression expression, HashSet<int> visited)
        {
            var current = StripCasts(expression);
            if (current.Type is TypeConstraint.NativePointer
                or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "IntPtr" or "UIntPtr" } })
            {
                return true;
            }

            if (current is SemanticExpression.RuntimeIntrinsic { Name: "stackalloc" or "ptr.to_pointer" }
                || current is SemanticExpression.Call { Method.Name: "AsPointer" or "ToPointer" or "AddrOfPinnedObject" })
            {
                return true;
            }

            if (TryDisjointSubAllocationAmount(current, out _))
            {
                return true;
            }

            if (current is SemanticExpression.Local loc
                && !_slots.ContainsKey(loc.Id)
                && !_allocations.Contains(loc.Id)
                && visited.Add(loc.Id)
                && _writes.TryGetValue(loc.Id, out var writes)
                && writes.Count > 0)
            {
                var sawNonZero = false;
                foreach (var write in writes)
                {
                    if (SemanticConstants.TryInt64(write.Value, out var z) && z == 0)
                    {
                        continue;
                    }

                    if (!IsProvenUnmanagedRawPointer(write.Value, visited))
                    {
                        return false;
                    }

                    sawNonZero = true;
                }

                return sawNonZero;
            }

            return false;
        }

        private SemanticExpression MakeUnsafeReadUnaligned(
            SemanticExpression address,
            TypeKey typeKey,
            TypeConstraint type,
            EvidenceSet evidence)
        {
            var rawVoidPtr = new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, evidence);
            var ptrArg = address.Type is TypeConstraint.NativePointer
                ? address
                : new SemanticExpression.Unary("cast", address, rawVoidPtr, evidence);
            return new SemanticExpression.Call(
                new MethodKey(UnsafeTypeKey, "ReadUnaligned", GenericArity: 1, GenericArguments: [typeKey]),
                "Unsafe.ReadUnaligned",
                null,
                [ptrArg],
                CallDispatch.Direct,
                type,
                evidence,
                [rawVoidPtr])
            {
                GenericArgumentsProven = true
            };
        }

        private SemanticStatement MakeUnsafeWriteUnaligned(
            SemanticExpression address,
            SemanticExpression value,
            TypeKey typeKey,
            TypeConstraint type,
            EvidenceSet evidence)
        {
            var rawVoidPtr = new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, evidence);
            var ptrArg = address.Type is TypeConstraint.NativePointer
                ? address
                : new SemanticExpression.Unary("cast", address, rawVoidPtr, evidence);
            var voidType = new TypeConstraint.ManagedValue(new TypeKey(_coreLib, "System", "Void"), evidence);
            var call = new SemanticExpression.Call(
                new MethodKey(UnsafeTypeKey, "WriteUnaligned", GenericArity: 1, GenericArguments: [typeKey]),
                "Unsafe.WriteUnaligned",
                null,
                [ptrArg, value],
                CallDispatch.Direct,
                voidType,
                evidence,
                [rawVoidPtr, type])
            {
                GenericArgumentsProven = true
            };
            return new SemanticStatement.Expression(call, evidence);
        }

        private bool TryDisjointSubAllocationAmount(SemanticExpression expression, out SemanticExpression amount)
        {
            amount = null!;
            if (expression is SemanticExpression.Binary { Operator: "-" or "sub", Left: var left, Right: var right }
                && AlignedDynamicAmount(right, _definitions) is not null
                && IsStackBase(left))
            {
                amount = right;
                return true;
            }

            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select", Arguments: [_, var whenTrue, var whenFalse] })
            {
                if (SemanticConstants.TryInt64(whenFalse, out var fz) && fz == 0 && TryDisjointSubAllocationAmount(whenTrue, out amount))
                {
                    return true;
                }

                if (SemanticConstants.TryInt64(whenTrue, out var tz) && tz == 0 && TryDisjointSubAllocationAmount(whenFalse, out amount))
                {
                    return true;
                }
            }

            return false;
        }

        private bool IsStackBase(SemanticExpression expression, bool allowOpenGenericType = false)
        {
            bool ValidStackType(TypeConstraint t) =>
                PointerRepresentation(t) || (allowOpenGenericType && KeyOf(t) is { } k && _storage.Slot(k) is not null);
            // 单链前向追踪，暂记 false 既是环标记，也是断链时的最终答案。
            List<int>? path = null;
            while (true)
            {
                if (!ValidStackType(expression.Type)) return false;
                if (expression is SemanticExpression.Local local)
                {
                    if (_stackBases.TryGetValue(local.Id, out var known))
                    {
                        if (!known) return false;
                        break;
                    }

                    _stackBases[local.Id] = false;
                    if (!_definitions.TryGetValue(local.Id, out var definition)
                        || !_writes.TryGetValue(local.Id, out var writes) || writes.Count != 1
                        || _frame.Value.Cfg.Blocks[writes[0].Block].Statements[writes[0].Index]
                            is not SemanticStatement.Assign { Target: var target }
                        || !ValidStackType(target.Type)) return false;
                    (path ??= []).Add(local.Id);
                    expression = definition;
                    continue;
                }

                if (FramePointerAddressFolding.IsFrameAddress(expression)) break;
                switch (expression)
                {
                    case SemanticExpression.Binary { Operator: "-" or "sub" or "+" or "add", Right: SemanticExpression.Constant } binary:
                        expression = binary.Left;
                        continue;
                    case SemanticExpression.Binary { Operator: "-" or "sub" } dynamic
                        when AlignedDynamicAmount(dynamic.Right, _definitions, TargetAbiSpec.From(_method.Abi).StackAlignmentBytes) is not null:
                        expression = dynamic.Left;
                        continue;
                    case SemanticExpression.RuntimeIntrinsic { Name: var wbName, Arguments.Length: >= 1 } writeback
                        when wbName == "store_writeback" || wbName.EndsWith(".store_writeback", StringComparison.Ordinal):
                        expression = writeback.Arguments[0];
                        continue;
                    default:
                        return false;
                }
            }

            if (path is not null)
                foreach (var id in path) _stackBases[id] = true;
            return true;
        }

        /// <summary><c>((sizeof(T) + extra) + alignMask) &amp; ~alignMask</c>：返回 T 的类型令牌和多出来的字节数。</summary>
        private (SemanticExpression Token, long Extra)? AlignedAmount(SemanticExpression expression, bool namingOnly = false) =>
            SharedAmount(expression, _definitions, _sizeOffset, TargetAbiSpec.From(_method.Abi).StackAlignmentBytes, namingOnly);

        /// <summary><c>klass-&gt;stack_slot_size</c>（<c>il2cpp_codegen_sizeof</c>）或已经收好的 <c>sizeof(T)</c>：返回 T 的类型令牌。</summary>
        private SemanticExpression? TryTypeOfSize(SemanticExpression expression) =>
            FgsProtocolLifter.SizeToken(expression, _definitions, _sizeOffset);

        private SemanticExpression? TryToken(SemanticExpression expression) =>
            FgsProtocolLifter.TryTypeToken(expression, _definitions);

        /// <summary><c>(int32)load(klass, byval_arg 的类型字) &lt; 0</c>：T 是值类型（<c>&gt;= 0</c> 时反过来）。</summary>
        private bool IsValueTypeTest(SemanticExpression condition, out bool positive)
            => IsValueTypeTest(condition, out positive, out _);

        private bool IsValueTypeTest(SemanticExpression condition, out bool positive, out SemanticExpression? token)
        {
            var match = TrySharedValueTypeTest(condition, _definitions,
                _layout.ClassValueTypeWordDisplacement ?? 0, out positive, out var type, typedContext: true);
            token = type;
            return match;
        }


        /// <summary>
        /// <c>arr + kIl2CppSizeOfArray + i * arr-&gt;klass-&gt;element_size</c>（项的先后、乘法两边的次序都不定），
        /// 返回数组和下标。元素宽必须读自同一个数组的 klass，否则不是这个数组的元素。
        /// </summary>
        private ElementPointer? TryElement(SemanticExpression expression)
        {
            if (_layout.ClassElementSizeDisplacement is not { } elementSize)
            {
                return null;
            }

            if (!TrySum(expression, _definitions, false, out var constant, out var others)) return null;
            var vectorOffset = ManagedArrayType.VectorOffsetFor(_abi.PointerSize);

            // 下标 0 的元素：`0 * element_size` 被编译器消掉，只剩 `arr + kIl2CppSizeOfArray`（bd StructExtensions.Next<T> 的
            // `return (Arr.Length == j) ? Arr[0] : Arr[j]`，Arr[0] 那一臂的 memcpy 源认不出，整个槽放弃）。没有乘法那一项替它证明
            // 是数组，就看它的类型 / 赋给它的局部声明成的类型是不是一维数组。
            if (constant == vectorOffset && others.Count == 1 && VectorElement(others[0]) is { } first)
            {
                return new(others[0], new SemanticExpression.Constant(0, new TypeConstraint.Integer(32, Signedness.Signed, expression.Evidence), expression.Evidence), first);
            }

            if (constant != vectorOffset || others.Count != 2)
            {
                return null;
            }

            for (var side = 0; side < 2; side++)
            {
                var array = others[side];
                if (VectorElement(array) is not { } element
                    || Peel(others[1 - side], _definitions) is not SemanticExpression.Binary { Operator: "*" or "mul" } product)
                {
                    continue;
                }

                if (IsElementSizeOf(product.Right, array, elementSize))
                {
                    return new(array, StripExtension(product.Left), element);
                }

                if (IsElementSizeOf(product.Left, array, elementSize))
                {
                    return new(array, StripExtension(product.Right), element);
                }
            }

            return null;
        }

        private Dictionary<int, TypeConstraint>? _vectorArrayLocals;

        private TypeConstraint? VectorElement(SemanticExpression value)
        {
            if (value is not SemanticExpression.Local local) return Element(value.Type);

            return (_vectorArrayLocals ??= SolveVectorLocals()).TryGetValue(local.Id, out var element)
                && CompatibleVector(value.Type, element) ? element : null;
        }

        // 在有定义的局部上，使用处的寄存器类型不能覆盖分支中的未知值或冲突。
        // 沿复制边分别传播一维数组证据和否决证据，循环没有外部来源时不能自行证明。
        private LocalCopyFacts? _copies;
        private LocalCopyFacts Copies => _copies ??= new(_method, Graph, _references, _writes);

        private Dictionary<int, TypeConstraint> SolveVectorLocals() =>
            Copies.Prove((target, source) => CompatibleVector(target.Type, Element(source.Type))
                    && CompatibleVector(source.Type, null),
                (target, source) => Element(source.Type) ?? Element(target.Type), SameElement, ReferencedElement);

        private TypeConstraint? ReferencedElement(SemanticExpression.Local local, SemanticExpression invocation, int index)
        {
            var signature = _arguments.Parameters(invocation);
            return !signature.IsDefault && index < signature.Length
                && signature[index] is TypeConstraint.ManagedByRef { Type: { } type, ErasedReference: false }
                && Element(new TypeConstraint.ManagedReference(type, local.Evidence)) is { } element
                && CompatibleVector(local.Type, element) ? element : null;
        }

        private static TypeConstraint? Element(TypeConstraint type) =>
            ManagedArrayType.IsSingleDimensional(type) && ManagedArrayType.TryElement(type, out var element) ? element : null;

        private bool CompatibleVector(TypeConstraint type, TypeConstraint? expected) =>
            type is TypeConstraint.Unknown or TypeConstraint.Integer { Width: 64 }
                or TypeConstraint.NativePointer or TypeConstraint.ManagedReference { Type: null }
            || Element(type) is { } element && (expected is null || SameElement(element, expected));

        private bool SameElement(TypeConstraint left, TypeConstraint right) =>
            ManagedArrayType.KeyOf(left) is { } a && ManagedArrayType.KeyOf(right) is { } b && _storage.Same(a, b);

        private bool IsElementSizeOf(SemanticExpression size, SemanticExpression array, long elementSize)
        {
            var current = Peel(size, _definitions);
            HashSet<SemanticExpression>? visited = null;
            while (current is SemanticExpression.Unary
                { Operator: "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "copy",
                  Type: TypeConstraint.Integer { Width: >= 32 } or TypeConstraint.Unknown } cast)
            {
                if (!(visited ??= new(ReferenceEqualityComparer.Instance)).Add(cast)) return false;
                current = Peel(cast.Operand, _definitions);
            }
            return current is SemanticExpression.RuntimeIntrinsic
                    { Name: "load.unknown", Arguments: [var obj, var at], AccessWidth: 0 or 4,
                      Type: TypeConstraint.Unknown or TypeConstraint.Integer { Width: 32 or 64 } } load
                && FgsProtocolLifter.IsPlain(load) && !FrameByteIntervals.IsVolatileOrAcquireLoad(load)
                && SemanticConstants.TryInt64(at, out var offset) && offset == elementSize
                && Peel(obj, _definitions) is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } klass
                && (klass.AccessWidth == 0 || klass.AccessWidth == _abi.PointerSize)
                && FgsProtocolLifter.IsPlain(klass) && !FrameByteIntervals.IsVolatileOrAcquireLoad(klass)
                && (klass.Arguments.Length == 1 || klass.Arguments.Length == 2
                    && SemanticConstants.TryInt64(klass.Arguments[1], out var zero) && zero == 0)
                && (AccessPathFacts.SameValue(klass.Arguments[0], array)
                    || AccessPathFacts.SameValue(Peel(klass.Arguments[0], _definitions), Peel(array, _definitions)));
        }

        private static SemanticExpression StripExtension(SemanticExpression expression) =>
            expression is SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" } extension
                ? extension.Operand
                : expression;

        private static SemanticExpression StripCasts(SemanticExpression expression)
        {
            var current = expression;
            while (current is SemanticExpression.Unary
                {
                    Operator: "sign_extend" or "zero_extend" or "truncate" or "int_convert" or "uint_convert" or "cast"
                } unary)
            {
                current = unary.Operand;
            }

            return current;
        }

        private SemanticExpression.Call? StructureReturnCall(SemanticStatement statement) =>
            statement switch
            {
                SemanticStatement.Expression { Value: SemanticExpression.Call { StructureReturn: not null } call } => call,
                // 别的趟给结果配了个没人读的临时（`t = task.GetAwaiter()`）：值其实写进了 sret 指着的那块。
                SemanticStatement.Assign { Target: SemanticExpression.Local temporary, Value: SemanticExpression.Call { StructureReturn: not null } call }
                    when _reads.GetValueOrDefault(temporary.Id) == 0 => call,
                _ => null
            };

        private bool TryCopy(SemanticStatement statement, string kind, out SemanticExpression.RuntimeIntrinsic call)
        {
            call = null!;
            var value = statement switch
            {
                SemanticStatement.Expression { Value: var expression } => expression,
                SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var assigned }
                    when _reads.GetValueOrDefault(target.Id) == 0 => assigned,
                SemanticStatement.Return { Value: { } returned } => returned,
                _ => null
            };

            SemanticExpression.RuntimeIntrinsic? intrinsic = null;
            if (value is SemanticExpression.RuntimeIntrinsic { Arguments.Length: 3, Operation: null,
                    StructureReturn: null, FloatRegisters.IsDefaultOrEmpty: true } directIntrinsic
                && (directIntrinsic.Name == "call." + kind || directIntrinsic.Name == kind))
            {
                intrinsic = directIntrinsic;
            }
            else if (value is SemanticExpression.Call
                {
                    Receiver: null,
                    Method: { DeclaringType: { Namespace: "System.Runtime.CompilerServices", Name: "Unsafe" }, Name: var unsafeName },
                    Arguments: [var a0, var a1, var a2]
                } unsafeCall
                && (kind == "memcpy" && unsafeName is "CopyBlock" or "CopyBlockUnaligned"
                    || kind == "memset" && unsafeName is "InitBlock" or "InitBlockUnaligned"))
            {
                intrinsic = new SemanticExpression.RuntimeIntrinsic(
                    "call." + kind,
                    [
                        UnwrapRawCopyPointer(a0),
                        kind == "memset" ? UnwrapRawCopyInteger(a1) : UnwrapRawCopyPointer(a1),
                        UnwrapRawCopyInteger(a2)
                    ],
                    unsafeCall.Type,
                    unsafeCall.Evidence);
            }

            if (intrinsic is null)
            {
                return false;
            }

            // return memcpy/memset(…) 只在写的是 il2cppRetVal 时才是 return 本身。
            if (statement is SemanticStatement.Return
                && intrinsic.Arguments[0] is not SemanticExpression.RuntimeIntrinsic { Name: "runtime.shared_return" })
            {
                return false;
            }

            call = intrinsic;
            return true;

            static SemanticExpression UnwrapRawCopyPointer(SemanticExpression operand)
            {
                while (operand is SemanticExpression.Unary
                    {
                        Operator: "cast" or "conv.u" or "conv.i" or "conv.u8" or "conv.i8",
                        Type: var castType,
                        Operand: var inner
                    }
                    && (PointerRepresentation(castType)
                        || castType is TypeConstraint.ManagedByRef { Type: { Namespace: "System", Name: "Byte" } }
                        || castType is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } }))
                {
                    operand = inner;
                }

                return operand;
            }

            static SemanticExpression UnwrapRawCopyInteger(SemanticExpression operand)
            {
                while (operand is SemanticExpression.Unary
                    {
                        Operator: "cast" or "conv.u" or "conv.i" or "conv.u4" or "conv.i4" or "conv.u8" or "conv.i8" or "conv.u1",
                        Type: TypeConstraint.Integer,
                        Operand: var inner
                    })
                {
                    operand = inner;
                }

                return operand;
            }
        }
    }

    private static TypeConstraint TokenType(SemanticExpression token) =>
        token.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue
            ? token.Type
            : new TypeConstraint.Unknown(token.Evidence);

    internal static bool SameToken(SemanticExpression left, SemanticExpression right) =>
        left is SemanticExpression.RuntimeIntrinsic a && right is SemanticExpression.RuntimeIntrinsic b
        && BoxingFacts.TypeOf(a) is { } x && BoxingFacts.TypeOf(b) is { } y
        && SharedStorageFacts.Same(x, y, null)
        && (a.Type is TypeConstraint.ManagedValue) == (b.Type is TypeConstraint.ManagedValue)
        && (a.Type is TypeConstraint.ManagedReference) == (b.Type is TypeConstraint.ManagedReference);

    private static bool IsNull(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || SemanticConstants.TryInt64(expression, out var value) && value == 0;

    /// <summary>值类型的布局随 T 变（<c>ValueTuple&lt;UniTask&lt;T1&gt;, …&gt;</c>）：完全共享里它和 struct 占位一样按数据指针传。</summary>
    private static bool DependsOnShared(TypeConstraint type, IStaticFieldLookup? layout, TypeKey context) =>
        type is TypeConstraint.ManagedValue { Type: { } key }
        && !key.Arguments.IsDefaultOrEmpty
        && FullySharedGenericAbi.LayoutVariesWithShared(key, layout as IInstanceFieldLookup, context);

    private static bool IsStructMarker(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedValue { Type: { } value } => value,
            TypeConstraint.ManagedReference { Type: { } reference } => reference,
            _ => (TypeKey?)null
        } is { } key
        && !key.IsConstructed && key.Name is FullySharedGenericAbi.StructTypeName or FullySharedGenericAbi.StructTypedefName;

    private static SemanticExpression Peel(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        expression is SemanticExpression.Local ? SemanticDefinitions.Deref(expression, definitions) : expression;

    private static string ResolveCoreLibAssembly(SemanticMethod method, IStaticFieldLookup? layout)
    {
        if (layout is FactDbSemanticAdapters adapters)
        {
            return adapters.CoreLibAssemblyName();
        }

        foreach (var candidate in EnumerateCoreLibCandidates(method.Method.DeclaringType))
        {
            return candidate;
        }

        foreach (var parameter in method.Parameters)
        {
            if (parameter.Type is TypeConstraint.ManagedReference { Type: { } r })
            {
                foreach (var candidate in EnumerateCoreLibCandidates(r))
                {
                    return candidate;
                }
            }
            else if (parameter.Type is TypeConstraint.ManagedValue { Type: var v })
            {
                foreach (var candidate in EnumerateCoreLibCandidates(v))
                {
                    return candidate;
                }
            }
        }

        return "mscorlib.dll";

        static IEnumerable<string> EnumerateCoreLibCandidates(TypeKey type)
        {
            if (TypeKey.IsCoreLibAssembly(type.Assembly))
            {
                yield return type.Assembly;
            }

            foreach (var arg in type.Arguments)
            {
                foreach (var nested in EnumerateCoreLibCandidates(arg))
                {
                    yield return nested;
                }
            }
        }
    }



    /// <summary>
    /// alloca 出来的每一块都要有一个只赋值一次的局部拿着它的地址：<see cref="Shape"/> 按这个局部认栈槽、查泄漏。机器码不总是这样留着：
    /// <list type="bullet">
    /// <item>地址溢出到帧上又前递回来之后只剩代进各处的算式（<c>memset(上一块 - 对齐(size), 0, size)</c>、构造的接收者），没有局部；</item>
    /// <item>出 SSA 时地址和往 T 形参传值的那个局部并成了一个（<c>x27 = P; if (值类型) memcpy(x27, V) else x27 = *V</c>），
    /// 下一块 alloca 又是从它减出来的；</item>
    /// <item>同一个算式算了两遍，各进一个局部。</item>
    /// </list>
    /// 一块的地址由它在 alloca 链上的位置定：<c>上一块 - 对齐(sizeof(T) + 多出的字节)</c>，一路写到帧基址。链上每个局部都只赋值一次，
    /// 所以这个算式在哪儿求值都是同一个地址。按它给每一块定名：只有一个单赋值局部拿着它、别处再没有这个算式的不用动；
    /// 否则在算式各项都有了定义之后补一个名字，各处出现（代进语句里的算式、局部的定义、多次赋值的局部的那一次赋值）都换成它，
    /// 多次赋值的局部里只被那一次赋值到达的读也跟着换。一轮只认基址已经有名字的块，链要走几轮。
    /// </summary>
    internal static SemanticMethod NameAllocations(SemanticMethod method, IStaticFieldLookup layout, long sizeOffset, out int count)
    {
        count = 0;
        while (true)
        {
            DecompilerCancellation.Current.ThrowIfCancellationRequested();
            if (new Shape(method, layout, sizeOffset).NameAllocations(out var added) is not { } named)
            {
                return method;
            }

            count += added;
            method = named;
        }
    }

    private sealed partial class Shape
    {
        private readonly Dictionary<int, int> _canonicalLocals = [];
        private readonly Dictionary<long, int> _frames = [];
        private readonly Dictionary<(int Parent, TypeKey Token, bool Reference, bool ValueType, long Extra, long Mask), int> _addresses = [];

        /// <summary>
        /// 沿定义链迭代到入口 sp，再从基址向下给相同的分配步骤分配同一编号。
        /// 帧基址使用负数，分配使用正数，0 表示遇到环或缺少可证明的基址。
        /// </summary>
        private int Canonical(SemanticExpression expression)
        {
            var path = new Stack<(int? Local, SemanticExpression.RuntimeIntrinsic? Token, long Extra, long Mask)>();
            int key;
            while (true)
            {
                if (expression is SemanticExpression.Local local)
                {
                    if (_canonicalLocals.TryGetValue(local.Id, out key)) break;
                    if (!_definitions.TryGetValue(local.Id, out var definition)) return 0;
                    _canonicalLocals[local.Id] = 0;
                    path.Push((local.Id, null, 0, 0));
                    expression = definition;
                    continue;
                }

                if (expression is SemanticExpression.Binary { Operator: "-" or "sub" } subtract
                    && SharedAmount(
                        subtract.Right,
                        _definitions,
                        _sizeOffset,
                        TargetAbiSpec.From(_method.Abi).StackAlignmentBytes,
                        namingOnly: true,
                        requireCapacity: false) is var (sized, extra))
                {
                    if (sized is not SemanticExpression.RuntimeIntrinsic token
                        || !BoxingFacts.IsToken(token)
                        || Peel(subtract.Right, _definitions) is not SemanticExpression.Binary mask
                        || !SemanticConstants.TryInt64(mask.Right, out var bits) && !SemanticConstants.TryInt64(mask.Left, out bits)) return 0;
                    path.Push((null, token, extra, bits));
                    expression = subtract.Left;
                    continue;
                }

                if (AddressForm.Of(expression, _definitions, _abi.PointerSize) is not { IsFrame: true } frame) return 0;
                if (!_frames.TryGetValue(frame.Constant, out key)) _frames[frame.Constant] = key = -(_frames.Count + 1);
                break;
            }

            if (key == 0) return 0;
            while (path.TryPop(out var step))
            {
                if (step.Local is { } id)
                {
                    _canonicalLocals[id] = key;
                    continue;
                }
                var token = step.Token!;
                if (BoxingFacts.TypeOf(token) is not { } identity
                    || !_storage.Same(identity, identity)) return 0;
                var address = (key, identity, token.Type is TypeConstraint.ManagedReference,
                    token.Type is TypeConstraint.ManagedValue, step.Extra, step.Mask);
                if (!_addresses.TryGetValue(address, out key)) _addresses[address] = key = _addresses.Count + 1;
            }
            return key;
        }

        private readonly record struct Site(int Block, int Index);
        private readonly record struct Occurrence(Site Site, SemanticExpression.Binary Value, int? Target);

        /// <summary>每次只提取最内层地址。所有替换都在本轮的原语句上完成，新增赋值留到下一轮分析。</summary>
        public SemanticMethod? NameAllocations(out int added)
        {
            added = 0;
            var groups = new Dictionary<int, List<Occurrence>>();
            var identities = new Dictionary<SemanticExpression, int>(ReferenceEqualityComparer.Instance);
            foreach (var block in _method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    foreach (var node in SemanticExpressionWalk.Evaluated(statement))
                    {
                        if (node is not SemanticExpression.Binary { Operator: "-" or "sub" } binary) continue;
                        int? target = statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign
                            && ReferenceEquals(assign.Value, binary) ? local.Id : null;
                        var key = TryAllocation(binary, out _, out _, namingOnly: true, allowOpenGenericType: true) ? Canonical(binary) : 0;
                        if (key <= 0)
                        {
                            // 窄加法可能回绕。保留临时缓冲区的原始地址作为后继分配的基址，
                            // 仅按表达式身份命名，不能推断容量或与宽加法合并。
                            if (target is not { } id || _writes[id].Count == 1
                                || _layout.ObjectHeaderSize is not > 0
                                || SharedAmount(binary.Right, _definitions, _sizeOffset,
                                    TargetAbiSpec.From(_method.Abi).StackAlignmentBytes,
                                    namingOnly: true, requireCapacity: false) is not var (_, extra)
                                || extra != _layout.ObjectHeaderSize || !IsStackBase(binary.Left, allowOpenGenericType: true)) continue;
                            if (!identities.TryGetValue(binary, out key)) identities[binary] = key = -identities.Count - 1;
                        }
                        if (!groups.TryGetValue(key, out var list)) groups[key] = list = [];
                        list.Add(new(new(block.Id, index), binary, target));
                    }
                }
            }

            var candidates = groups.Values.Where(uses => uses.Count > 1
                || uses[0].Target is not { } id || _writes[id].Count != 1).ToList();
            if (candidates.Count == 0) return null;

            var cfg = SemanticCfg.Build(_method);
            if (cfg.HasUnresolvedIndirectBranch) return null;
            var dominators = SemanticDominators.Compute(_method);
            var earlyExits = new Dictionary<int, HashSet<int>>();
            var nested = candidates.SelectMany(list => list).Select(use => use.Value)
                .ToHashSet(ReferenceEqualityComparer.Instance);
            var names = new Dictionary<SemanticExpression, SemanticExpression.Local>(ReferenceEqualityComparer.Instance);
            var hoisted = new Dictionary<Site, List<SemanticStatement>>();
            var shared = new HashSet<int>();
            var remaining = new Dictionary<int, int>();
            foreach (var occurrences in candidates)
            {
                // 同时提取内外两层会把内层重新复制到新赋值，还可能在外层定义处提前读到内层的新名字。
                if (occurrences.Any(use => SemanticExpressionWalk.Evaluated(use.Value).Skip(1).Any(nested.Contains))) continue;
                if (occurrences.Any(use => !SafeAt(use.Value, use.Site))) continue;

                // 同一个地址可经不同局部别名写出。选择所有使用点都能读到的那一个，不依赖块的枚举顺序。
                var sample = occurrences.FirstOrDefault(use => HoistPoint(use.Value) is { } point
                    && occurrences.All(other => Available(point, other.Site)));
                if (sample.Value is null || HoistPoint(sample.Value) is not { } place) continue;

                var name = new SemanticExpression.Local(_firstLocal + added++, null, sample.Value.Type, sample.Value.Evidence);
                remaining[name.Id] = occurrences.Count;
                if (!hoisted.TryGetValue(place, out var statements)) hoisted[place] = statements = [];
                statements.Add(new SemanticStatement.Assign(name, sample.Value, sample.Value.Evidence));
                foreach (var use in occurrences)
                {
                    names[use.Value] = name;
                    if (use.Target is { } local && _writes[local].Count > 1) shared.Add(local);
                }
            }
            if (added == 0) return null;

            var reaching = shared.Count == 0 ? null : new ReachingDefinitions(_method);
            var rebuilt = new List<SemanticBlock>(_method.Blocks.Count);
            foreach (var block in _method.Blocks)
            {
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                if (hoisted.TryGetValue(new(block.Id, -1), out var entry)) statements.AddRange(entry);
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var next = SemanticExpressionRewrite.StatementReads(block.Statements[index], Replace);
                    if (reaching is not null)
                    {
                        next = SemanticExpressionRewrite.StatementReads(next, node =>
                            node is SemanticExpression.Local read && shared.Contains(read.Id)
                            && reaching.TryResolve(read.Id, (block.Id, index), out var written)
                            && names.TryGetValue(written, out var name) ? name : node);
                    }
                    statements.Add(next);
                    if (hoisted.TryGetValue(new(block.Id, index), out var after)) statements.AddRange(after);
                }
                rebuilt.Add(new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors));
            }

            // 收敛度量为 (二元算式总数, 不由单赋值局部直接持有的二元算式数)。
            // 每组原位移走至少一棵树，只放回其中一棵；若恰好移走一棵，它原先必无单赋值持有者。
            if (remaining.Values.Any(count => count != 0)) return null;
            var result = ReplaceMethodBlocks(_method, rebuilt);
            return SemanticDefUse.ReadBeforeDefinition(result, remaining.Keys.ToHashSet()).Count == 0 ? result : null;

            SemanticExpression Replace(SemanticExpression node)
            {
                if (!names.TryGetValue(node, out var name)) return node;
                remaining[name.Id]--;
                return name;
            }

            bool Available(Site source, Site use)
            {
                if (!dominators.Dominates(source.Block, use.Block)) return false;
                if (source.Block == use.Block) return source.Index < use.Index;
                var exits = cfg.Blocks[source.Block].ExceptionSuccessors;
                if (exits.IsDefaultOrEmpty) return true;
                // 异常边可在定义之前离开块，此时块支配不足以证明语句支配。
                if (!earlyExits.TryGetValue(source.Block, out var bypass))
                {
                    earlyExits[source.Block] = bypass = [];
                    foreach (var exit in exits) bypass.UnionWith(cfg.ReachableFrom(exit));
                }
                return !bypass.Contains(use.Block);
            }

            bool SafeAt(SemanticExpression value, Site use)
            {
                foreach (var node in SemanticExpressionWalk.Evaluated(value))
                {
                    if (node is SemanticExpression.Local local)
                    {
                        if (!_definitions.ContainsKey(local.Id) || !_writes.TryGetValue(local.Id, out var writes)
                            || writes.Count != 1 || !Available(new(writes[0].Block, writes[0].Index), use)) return false;
                    }
                    else if (!Movable(node)) return false;
                }
                return true;
            }

            Site? HoistPoint(SemanticExpression value)
            {
                var place = new Site(_method.EntryBlockId, -1);
                foreach (var local in SemanticExpressionWalk.Evaluated(value).OfType<SemanticExpression.Local>())
                {
                    var write = _writes[local.Id][0];
                    var site = new Site(write.Block, write.Index);
                    if (Available(place, site)) place = site;
                    else if (site != place && !Available(site, place)) return null;
                }
                return place;
            }
        }

        // 仅允许无副作用、无异常的地址算术。元数据字段读取也应保留原有的求值位置。
        private static bool Movable(SemanticExpression node) => node switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Unknown => FramePointerAddressFolding.IsStackPointerLiveIn(node),
            SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" or "&" } => true,
            SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "copy" or "cast" or "uint_convert" or "int_convert" } u
                when u.Type is TypeConstraint.Integer && u.Operand.Type is TypeConstraint.Integer or TypeConstraint.Unknown => true,
            SemanticExpression.RuntimeIntrinsic { Operation: null, Access: null, StructureReturn: null,
                FloatRegisters.IsDefaultOrEmpty: true, IsSlotAddress: false } intrinsic =>
                intrinsic.Name is "sizeof" or "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub" or "runtime.methodinfo"
                || BoxingFacts.IsToken(intrinsic)
                || intrinsic.Arguments.IsEmpty && (intrinsic.Name == "Default"
                    || intrinsic.Name.StartsWith("metadata.type", StringComparison.Ordinal)
                    || intrinsic.Name.StartsWith("typeof", StringComparison.Ordinal)),
            _ => false
        };
    }


    // 不改写任何仍可观察的地址。只有最后一个使用者消失时，其基址和尺寸才可能一起被删除。
    private static SemanticMethod DropDeadFakeBoxAllocations(
        SemanticMethod method, IStaticFieldLookup layout, long sizeOffset, out int dropped)
    {
        dropped = 0;
        if (layout.ObjectHeaderSize is not { } header || header <= 0
            || !method.Blocks.Any(b => b.Statements.Any(s => s is SemanticStatement.Assign
                { Target: SemanticExpression.Local, Value: SemanticExpression.Binary { Operator: "-" or "sub" } })))
            return method;

        var alignment = TargetAbiSpec.From(method.Abi).StackAlignmentBytes;
        var definitions = SemanticDefinitions.Collect(method);
        var allocations = new Dictionary<int, SemanticExpression>();
        var sizeInputs = new HashSet<int>();
        IncrementalJointWorklist? facts = null;
        foreach (var (id, value) in definitions)
        {
            if (value is not SemanticExpression.Binary { Operator: "-" or "sub" } sub
                || !TryBufferSize(sub.Right, definitions, sizeOffset, header, alignment, out var inputs)
                || !IncrementalJointWorklist.IsStrictlyPureExpression(sub.Left)
                || (facts ??= new(method)).GetDefCount(id) != 1)
                continue;

            allocations.Add(id, sub.Left);
            sizeInputs.UnionWith(inputs);
        }
        if (facts is null || allocations.Count == 0) return method;

        var rooted = new Dictionary<int, bool>();
        bool IsStackAllocation(int id)
        {
            if (rooted.TryGetValue(id, out var cached)) return cached;
            var path = new HashSet<int>();
            var current = allocations[id];
            var valid = false;
            while (true)
            {
                if (current is not SemanticExpression.Local local)
                {
                    valid = FramePointerAddressFolding.IsFrameAddress(current);
                    break;
                }
                if (rooted.TryGetValue(local.Id, out valid)) break;
                if (!path.Add(local.Id)) break;
                if (facts.GetDefCount(local.Id) == 0)
                {
                    valid = local.Type is TypeConstraint.NativePointer { AddressSpace: MemoryRegion.Stack };
                    break;
                }
                if (!definitions.TryGetValue(local.Id, out var parent)) break;
                if (allocations.TryGetValue(local.Id, out var preceding)) current = preceding;
                else if (parent is SemanticExpression.Local) current = parent;
                else
                {
                    valid = FramePointerAddressFolding.IsFrameAddress(parent);
                    break;
                }
            }
            foreach (var item in path) rooted[item] = valid;
            return rooted[id] = valid;
        }

        var dead = allocations.Keys.Where(id => facts.GetTotalReadCount(id) == 0 && IsStackAllocation(id)).ToHashSet();
        if (dead.Count == 0) return method;
        bool Eligible(int id) => allocations.ContainsKey(id) ? IsStackAllocation(id)
            : sizeInputs.Contains(id) && facts.GetDefCount(id) == 1 && definitions.ContainsKey(id);
        JointDeadCodeSolver.DrainUnused(dead, facts.GetTotalReadCount, Eligible, id =>
            SemanticExpressionWalk.All(definitions[id]).OfType<SemanticExpression.Local>().Select(x => x.Id));

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var kept = block.Statements.RemoveAll(s => s is SemanticStatement.Assign
                { Target: SemanticExpression.Local target } && dead.Contains(target.Id));
            if (kept.Length != block.Statements.Length)
                rewritten.Add(block.Id, block with { Statements = kept });
        }
        var candidate = IncrementalJointWorklist.ReplaceBlocksPreservingMetadata(method, rewritten);
        var guarded = SemanticDefUse.Guard(method, candidate, nameof(DropDeadFakeBoxAllocations));
        if (!ReferenceEquals(method, guarded)) dropped = dead.Count(allocations.ContainsKey);
        return guarded;
    }

    // stack_slot_size 为 32 位。掩码需要完整保留尺寸和进位，允许高位已被零扩展消去。
    private static bool IsAlignmentMask(long bits, int alignment, bool namingOnly)
    {
        if (alignment <= 0 || (alignment & (alignment - 1)) != 0) return false;
        var low = (ulong)(alignment - 1);
        var mask = unchecked((ulong)bits);
        // A stronger alignment identifies a different address. It may round down
        // into the payload, so only use that information for naming.
        if (namingOnly && mask != 0) low = Math.Max(low, (mask & unchecked(0UL - mask)) - 1);
        var full = mask | low;
        return (mask & low) == 0 && full > uint.MaxValue && (full & unchecked(full + 1)) == 0;
    }

    // A leaf reached through a copy still denotes that local in an array address.
    // A sum, even one with zero displacement, already has its own operand identities.
    private readonly record struct SumFact(long Offset, SemanticExpression? First = null,
        SemanticExpression? Second = null, bool Leaf = false)
    {
        public int Count => Second != null ? 2 : First != null ? 1 : 0;
    }

    private static bool TrySum(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool size, out long displacement, out List<SemanticExpression> terms, HashSet<int>? inputs = null,
        bool requireCapacity = false)
    {
        terms = [];
        displacement = 0;
        (SemanticExpression?, SemanticExpression?) Operands(SemanticExpression node)
        {
            switch (node)
            {
                case SemanticExpression.Local local when definitions.TryGetValue(local.Id, out var source):
                    inputs?.Add(local.Id);
                    return (source, null);
                case SemanticExpression.Binary { Operator: "+" or "add" } add:
                    return (add.Left, add.Right);
                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var first, var second] } pointer
                    when !size && FgsProtocolLifter.IsPlain(pointer):
                    return (first, second);
                case SemanticExpression.Unary
                    {
                        Operator: "zero_extend" or "cast" or "truncate" or "uint_convert" or "int_convert" or "copy",
                        Operand: var operand
                    } widen
                    when size && widen.Type is TypeConstraint.Unknown or TypeConstraint.Integer { Width: >= 32 }:
                    return (operand, null);
                default:
                    return default;
            }
        }

        SumFact? Reduce(SemanticExpression node, SumFact? left, SumFact? right)
        {
            if (left is not { } a)
            {
                if (SemanticConstants.TryInt64(node, out var number)) return number < 0 ? null : new(number);
                return new(0, node, Leaf: true);
            }
            if (right is not { } b) return !size && a.Leaf ? a with { First = node } : a;
            if (requireCapacity && node.Type is TypeConstraint.Integer { Width: < 33 }) return null;
            if (a.Count + b.Count > (size ? 1 : 2) || b.Offset > long.MaxValue - a.Offset) return null;
            return new(a.Offset + b.Offset, a.First ?? b.First, a.First == null ? b.Second : a.Second ?? b.First);
        }

        if (!ExpressionDagSolver.TrySolve<SumFact>(expression, Operands, Reduce, out var result)) return false;
        displacement = result.Offset;
        if (result.First != null) terms.Add(result.First);
        if (result.Second != null) terms.Add(result.Second);
        return terms.Count > 0;
    }

    private static (SemanticExpression Size, long Extra)? AlignedDynamicAmount(
        SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions,
        int stackAlignmentBytes = 16, HashSet<int>? inputs = null, bool namingOnly = false, bool requireCapacity = false)
    {
        while (expression is SemanticExpression.Local alias && definitions.TryGetValue(alias.Id, out var source))
        {
            if (inputs == null) { expression = Peel(expression, definitions); break; }
            if (!inputs.Add(alias.Id)) return null;
            expression = source;
        }
        if (expression is not SemanticExpression.Binary { Operator: "&" or "and" } mask
            || requireCapacity && mask.Type is TypeConstraint.Integer { Width: < 33 }
            || (SemanticConstants.TryInt64(mask.Right, out var bits) ? mask.Left
                : SemanticConstants.TryInt64(mask.Left, out bits) ? mask.Right : null) is not { } padded
            || !IsAlignmentMask(bits, stackAlignmentBytes, namingOnly)
            || !TrySum(padded, definitions, true, out var padding, out var terms, inputs, requireCapacity)
            || padding < stackAlignmentBytes - 1 || padding > uint.MaxValue)
            return null;
        return (terms[0], padding - (stackAlignmentBytes - 1));
    }

    private static (SemanticExpression Token, long Extra)? SharedAmount(
        SemanticExpression amount, IReadOnlyDictionary<int, SemanticExpression> definitions,
        long sizeOffset, int alignment, bool namingOnly = false, bool requireCapacity = true) =>
        AlignedDynamicAmount(amount, definitions, alignment, namingOnly: namingOnly, requireCapacity: requireCapacity) is var (size, extra)
            && !(requireCapacity && SemanticDefinitions.Deref(size, definitions) is SemanticExpression.Unary { Operator: "sign_extend" or "sext" })
            && FgsProtocolLifter.SizeToken(size, definitions, sizeOffset) is { } token
                ? (token, extra) : null;

    private static bool TryBufferSize(
        SemanticExpression amount, IReadOnlyDictionary<int, SemanticExpression> definitions,
        long sizeOffset, long header, int alignment, out HashSet<int> inputs)
    {
        inputs = [];
        if (AlignedDynamicAmount(amount, definitions, alignment, inputs) is not var (size, extra)
            || extra != header || size is not SemanticExpression.RuntimeIntrinsic intrinsic
            || !FgsProtocolLifter.IsPlain(intrinsic) || FrameByteIntervals.IsVolatileOrAcquireLoad(intrinsic))
            return false;
        if (intrinsic is { Name: "sizeof", Arguments: [var token] })
            return IncrementalJointWorklist.IsStrictlyPureExpression(token);
        if (intrinsic is not { Name: "load.unknown", Arguments: [var klass, var offset], AccessWidth: 0 or 4 }
            || !SemanticConstants.TryInt64(offset, out var displacement) || displacement != sizeOffset)
            return false;
        return SemanticDefinitions.Deref(klass, definitions) is SemanticExpression.Local { Type: TypeConstraint.ManagedReference }
            || FgsProtocolLifter.TryTypeToken(klass, definitions) is not null;
    }


    private sealed partial class Shape
    {
        // A fixed-size result below a runtime-sized stack allocation has no constant
        // frame offset. Its type comes from the unique call writing the result.
        public void RegisterFixedResults()
        {
            if (_slots.Count == 0) return;
            var alignment = TargetAbiSpec.From(_method.Abi).StackAlignmentBytes;
            var candidates = new Dictionary<int, (int Parent, long Capacity)>();
            foreach (var (id, writes) in _writes)
            {
                if (writes is not [var write] || write.Value is not SemanticExpression.Binary
                    { Operator: "-" or "sub", Left: SemanticExpression.Local top, Right: SemanticExpression.Constant size }
                    || !_slots.ContainsKey(top.Id) || _reads.GetValueOrDefault(top.Id) != 1
                    || !SemanticConstants.TryInt64(size, out var bytes)
                    || bytes <= 0 || bytes % alignment != 0 || !PointerRepresentation(top.Type)) continue;
                candidates[id] = (top.Id, bytes);
            }
            if (candidates.Count == 0 || Graph.HasUnresolvedIndirectBranch) return;

            var results = new Dictionary<int, (Site Site, SemanticExpression.Call Call)>();
            var fields = new Dictionary<int, List<(Site Site, FieldKey Field)>>();
            var conflicts = new HashSet<int>();
            foreach (var block in _method.Blocks)
            for (int i = 0; i < block.Statements.Length; ++i)
            {
                var statement = block.Statements[i];
                if (StructureReturnCall(statement) is { Method: not null, Type: TypeConstraint.ManagedValue,
                    StructureReturn: SemanticExpression.Local buffer } call && candidates.ContainsKey(buffer.Id)
                    && !results.TryAdd(buffer.Id, (new(block.Id, i), call))) conflicts.Add(buffer.Id);
                foreach (var node in SemanticExpressionWalk.Evaluated(statement))
                {
                    if (node is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner } field
                        && candidates.ContainsKey(owner.Id) && !(statement is SemanticStatement.Assign a && ReferenceEquals(a.Target, field)))
                    {
                        if (!fields.TryGetValue(owner.Id, out var list)) fields[owner.Id] = list = [];
                        list.Add((new(block.Id, i), field.Key));
                    }
                }
            }
            foreach (var (id, (parent, capacity)) in candidates)
            {
                if (conflicts.Contains(id) || !results.TryGetValue(id, out var result)
                    || result.Call.Type is not TypeConstraint.ManagedValue type
                    || !fields.TryGetValue(id, out var uses) || _reads[id] != uses.Count + 1
                    || _layout is IAbiLayoutClassifier abi && abi.TryClassifyValueTypeReturn(type) is { Size: var size } && size > capacity)
                    continue;
                var definition = _writes[id][0];
                var top = _writes[parent][0];
                var facts = _frame.Value;
                if (!facts.Definitions.ContainsKey(parent) || !facts.Definitions.ContainsKey(id)
                    || !facts.Available(top.Block, top.Index, definition.Block, definition.Index)
                    || !facts.Available(definition.Block, definition.Index, result.Site.Block, result.Site.Index)
                    || uses.Any(use => !TypeKey.SameDefinition(use.Field.DeclaringType, type.Type)
                        || !facts.Available(result.Site.Block, result.Site.Index, use.Site.Block, use.Site.Index))) continue;
                // A fresh SSA name can recompute the same dynamic stack address.
                var basis = facts.Form(top.Value);
                if (_writes.Any(pair => pair.Key != parent && pair.Key != id && pair.Value.Any(write =>
                    write.Value is SemanticExpression.Binary && facts.Form(write.Value).TryDistance(basis, out var offset)
                    && offset <= 0 && offset >= -capacity))) continue;
                _allocations.Add(id);
                _slots[id] = new SemanticExpression.RuntimeIntrinsic($"metadata.type:{type.Type}", [], type, result.Call.Evidence);
            }
        }
    }


    internal static bool TryDynamicSlot(FrameSlotFacts facts, SemanticExpression expression,
        long sizeOffset, int alignment, out SemanticExpression token, out long top)
    {
        token = null!;
        top = default;
        var definitions = facts.Definitions;
        var seen = new HashSet<int>();
        while (expression is SemanticExpression.Local part && facts.Stable(part) && seen.Add(part.Id)
            && SemanticDefinitions.Deref(part, definitions) is SemanticExpression.Binary { Operator: "-" or "sub" } sub)
        {
            if (SharedAmount(sub.Right, definitions, sizeOffset, alignment, requireCapacity: token is null) is var (sized, extra))
            {
                if (token is null && extra != 0) return false;
                token ??= sized;
            }
            else if (token is null || !SemanticConstants.TryInt64(sub.Right, out var gap)
                || gap <= 0 || gap > int.MaxValue || gap % alignment != 0) return false;
            expression = sub.Left;
            if (facts.Form(expression) is not { IsFrame: true } frame) continue;
            top = frame.Constant;
            return true;
        }
        return false;
    }

    private sealed partial class Shape
    {
        private readonly Dictionary<(int Block, int Index), SemanticStatement> _transfers = [];
        private SemanticCfg? _cfg;
        private SemanticCfg Graph => _cfg ??= SemanticCfg.Build(_method);
        private SemanticDominators? _dominators;
        private readonly record struct ValueUse(int Block, int Index, TypeKey? Expected, SemanticExpression.Local? Operand);
        private readonly record struct TransferPlan(HashSet<int> Outputs,
            Dictionary<(int Block, int Index), SemanticStatement> Effects);
        private Dictionary<int, TypeConstraint> _transferred = [];
        private readonly Dictionary<int, List<ValueUse>> _uses = [];
        private ExclusiveCopyFacts? _copyFacts;
        private ExclusiveCopyFacts CopyFacts => _copyFacts ??= new(_method, _frame.Value);

        // Count occurrences, not object identities. A local node may be reused as both
        // a typed argument and an address, even in the same expression tree.
        private void IndexUses(Dictionary<int, SemanticExpression.Local> homes)
        {
            _uses.Clear();
            var reads = new Dictionary<int, int>();
            foreach (var block in _method.Blocks)
            for (var position = 0; position < block.Statements.Length; ++position)
            {
                var statement = block.Statements[position];
                reads.Clear();
                var nodes = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } a
                    ? SemanticExpressionWalk.All(a.Value) : SemanticExpressionWalk.All(statement);
                foreach (var read in nodes.OfType<SemanticExpression.Local>())
                    reads[read.Id] = reads.GetValueOrDefault(read.Id) + 1;
                if (reads.Count == 0) continue;

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local,
                        Value: SemanticExpression.Local source })
                {
                    reads[source.Id]--;
                    Record(source.Id, new(block.Id, position, null, source));
                }
                if (statement is SemanticStatement.Return { Value: SemanticExpression.Local returned })
                    Accept(returned, _method.ReturnType);
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field field, Value: SemanticExpression.Local rhs }
                    && KeyOf(field.Type) is not null)
                    Accept(rhs, field.Type);
                foreach (var node in SemanticExpressionWalk.Evaluated(statement))
                {
                    if (node is SemanticExpression.Call call)
                    {
                        var parameters = _arguments.Parameters(call);
                        if (call is { Receiver: SemanticExpression.Local receiver, Method: { } method }
                            && Resolve(receiver) is SlotPointer slot && homes.TryGetValue(slot.Slot, out var home)
                            && KeyOf(home.Type) is { } owner && TypeKey.SameDefinition(method.DeclaringType, owner))
                            _arguments.TryReceiver(call, owner, out parameters);
                        Arguments(call.Arguments, parameters);
                    }
                    else if (node is SemanticExpression.NewObject created)
                        Arguments(created.Arguments, _arguments.Parameters(created));
                }

                void Arguments(ImmutableArray<SemanticExpression> arguments, ImmutableArray<TypeConstraint> types)
                {
                    if (types.IsDefaultOrEmpty) return;
                    for (var i = 0; i < arguments.Length; ++i)
                    {
                        if (arguments[i] is not SemanticExpression.Local local) continue;
                        Accept(local, types[i]);
                    }
                }
                // All() includes lambda captures and hidden operands. Only direct
                // value positions in the evaluated tree can discharge a read.
                foreach (var (id, remaining) in reads)
                    if (remaining != 0) Record(id, new(block.Id, position, null, null));

                void Accept(SemanticExpression.Local local, TypeConstraint type)
                {
                    if (KeyOf(type) is not { } key) return;
                    reads[local.Id]--;
                    Record(local.Id, new(block.Id, position, key, local));
                }
            }

            void Record(int id, ValueUse use)
            {
                if (!_uses.TryGetValue(id, out var uses)) _uses.Add(id, uses = []);
                uses.Add(use);
            }
        }

        private bool IsReferenceRead(SemanticExpression.RuntimeIntrinsic read) =>
            read is { Name: "load.unknown", Arguments.Length: 1 } && FgsProtocolLifter.IsPlain(read)
            && (read.AccessWidth == _abi.PointerSize || read.AccessWidth == 0 && read.Type is TypeConstraint.Unknown)
            && !FrameByteIntervals.IsVolatileOrAcquireLoad(read);

        // Commit the whole transfer or none of it. Reads stay at the original branch, even
        // when an address used as an argument was prepared before the source was written.
        private void SolveTransfers(Dictionary<int, SemanticExpression.Local> homes)
        {
            _transfers.Clear();
            _transferred.Clear();
            SolveWholeReads(homes);
            var plans = new List<TransferPlan>();
            var reserved = _transfers.Keys.ToHashSet();
            var seeds = new Dictionary<(int Block, int Index), TypeConstraint>();
            var removed = new HashSet<(int Block, int Index)>();
            var consumed = new HashSet<(int Block, int Index, int Target)>();
            foreach (var split in _method.Blocks)
            {
                if (split.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                    || branch.TrueBlock == branch.FalseBlock
                    || !IsValueTypeTest(branch.Condition, out var positive, out var token)
                    || token is null || KeyOf(TokenType(token)) is not { } expected)
                    continue;
                if (Graph.HasUnresolvedIndirectBranch) return;

                var valueId = positive ? branch.TrueBlock : branch.FalseBlock;
                var referenceId = positive ? branch.FalseBlock : branch.TrueBlock;
                if (!split.ExceptionSuccessors.IsDefaultOrEmpty
                    && (!Graph.Blocks.TryGetValue(valueId, out var valBlk)
                        || !Graph.Blocks.TryGetValue(referenceId, out var refBlk)
                        || (!valBlk.ExceptionSuccessors.IsDefaultOrEmpty && !ExceptionPathFacts.SameHandlers(split, valBlk, Graph.Blocks))
                        || (!refBlk.ExceptionSuccessors.IsDefaultOrEmpty && !ExceptionPathFacts.SameHandlers(split, refBlk, Graph.Blocks))))
                    continue;
                if (!TryTransferArm(split, valueId, out var values)
                    || !TryTransferArm(split, referenceId, out var rawReferences)
                    || values.Join != rawReferences.Join)
                    continue;

                var references = CollapseReferenceLoadRelays(rawReferences, split, out var relayDroppedSites);
                if (!ParallelAssignmentFacts.TryAlign(values, references, CopyDestination, out var positions))
                    continue;

                var effects = new Dictionary<(int Block, int Index), SemanticStatement>();
                foreach (var relaySite in relayDroppedSites)
                {
                    effects[relaySite] = Dropped;
                }
                CopyPlan? copies = null;
                var valid = true;
                for (var i = 0; i < positions.Length; i++)
                {
                    if (references.Statements[i] is not SemanticStatement.Assign { Target: SemanticExpression.Local output } reference
                        || !TryTransfer(split.Id, values, references, positions[i].Index, positions[i].Forward, i,
                            reference, output, token, expected, homes, effects, reserved, ref copies))
                    {
                        valid = false;
                        break;
                    }
                }
                if (!valid || copies is { Complete: false }) continue;
                if (copies is not null)
                    foreach (var site in copies.Copies)
                        if (!effects.TryAdd(site, Dropped)) valid = false;
                if (!valid || effects.Keys.Any(reserved.Contains)) continue;
                var assignments = references.Sites.Select(site => effects[site]).OfType<SemanticStatement.Assign>().ToArray();
                var targets = assignments.Select(a => ((SemanticExpression.Local)a.Target).Id).ToHashSet();
                if (!split.ExceptionSuccessors.IsDefaultOrEmpty && targets.Any(t => IsLocalLiveInTransferHandlers(t, split)))
                    continue;
                if (assignments.SelectMany(a => SemanticExpressionWalk.All(a.Value)).OfType<SemanticExpression.Local>()
                    .Any(l => targets.Contains(l.Id))) continue;
                effects[(split.Id, split.Statements.Length - 1)] = new SemanticStatement.Branch(referenceId, branch.Evidence);
                plans.Add(new(targets, effects));
                reserved.UnionWith(effects.Keys);
                for (var i = 0; i < assignments.Length; i++)
                {
                    var target = (SemanticExpression.Local)assignments[i].Target;
                    seeds.Add(references.Sites[i], target.Type);
                    var site = values.Sites[positions[i].Index];
                    consumed.Add((site.Block, site.Index, target.Id));
                }
                foreach (var (site, effect) in effects)
                    if (ReferenceEquals(effect, Dropped)) removed.Add(site);
            }
            if (plans.Count == 0) return;
            IndexUses(homes);
            _transferred = Copies.ProveTransfers<TypeConstraint>(
                new(seeds, removed, plans.Select(p => p.Outputs), Compatible, ValidUses), SameElement);
            foreach (var plan in plans)
                if (plan.Outputs.All(_transferred.ContainsKey))
                    foreach (var (site, statement) in plan.Effects) _transfers.Add(site, statement);

            bool Compatible(SemanticExpression.Local local, TypeConstraint type) =>
                local.Type is TypeConstraint.Unknown or TypeConstraint.ManagedReference { Type: null }
                    or TypeConstraint.Integer { Width: 64 } || SameElement(local.Type, type);

            bool ValidUses(int target, TypeConstraint type)
            {
                if (KeyOf(type) is not { } key) return false;
                if (!_uses.TryGetValue(target, out var uses)) return true;
                foreach (var use in uses)
                {
                    if (consumed.Contains((use.Block, use.Index, target))) continue;
                    if (use.Operand is not { } local || !Compatible(local, type)
                        || use.Expected is { } expected && !_storage.Same(expected, key)
                        || reserved.Contains((use.Block, use.Index))) return false;
                }
                return true;
            }
        }

        private static SemanticExpression StripTransferRelayCast(SemanticExpression expression)
        {
            while (expression is SemanticExpression.Unary { Operator: "cast" or "copy" } unary
                && PointerRepresentation(unary.Type))
            {
                expression = unary.Operand;
            }

            return expression;
        }

        private bool TryTransferArm(SemanticBlock split, int start, out TransferArm arm)
        {
            arm = default!;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var sites = ImmutableArray.CreateBuilder<(int, int)>();
            var blocks = new HashSet<int>();
            var parent = split.Id;
            var id = start;
            while (Graph.Blocks.TryGetValue(id, out var block) && id != Graph.EntryBlockId && id != split.Id)
            {
                if (Graph.PredecessorsOf(id) is not [var from] || from != parent)
                {
                    if (statements.Count == 0) return false;
                    arm = new(statements.ToImmutable(), sites.ToImmutable(), blocks, id);
                    return true;
                }

                if (!blocks.Add(id)
                    || !(block.ExceptionSuccessors.IsDefaultOrEmpty || ExceptionPathFacts.SameHandlers(split, block, Graph.Blocks))
                    || block.Statements.LastOrDefault() is not SemanticStatement.Branch exit)
                {
                    return false;
                }

                for (var index = 0; index < block.Statements.Length - 1; index++)
                {
                    statements.Add(block.Statements[index]);
                    sites.Add((id, index));
                }

                parent = id;
                id = exit.TargetBlock;
            }

            return false;
        }

        private TransferArm CollapseReferenceLoadRelays(
            TransferArm raw,
            SemanticBlock split,
            out List<(int Block, int Index)> droppedSites)
        {
            droppedSites = [];
            if (raw.Statements.Length < 2)
            {
                return raw;
            }

            var dropIndices = new HashSet<int>();
            var replacements = new Dictionary<int, SemanticStatement>();
            for (var i = 0; i < raw.Statements.Length; i++)
            {
                if (dropIndices.Contains(i)
                    || raw.Statements[i] is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local tempLocal,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments.Length: 1 } tempLoad
                    }
                    || !IsReferenceRead(tempLoad)
                    || _reads.GetValueOrDefault(tempLocal.Id) != 1
                    || (_writes.TryGetValue(tempLocal.Id, out var tempWrites) && tempWrites.Count > 1)
                    || IsLocalLiveInTransferHandlers(tempLocal.Id, split))
                {
                    continue;
                }

                for (var j = i + 1; j < raw.Statements.Length; j++)
                {
                    if (raw.Statements[j] is SemanticStatement.Assign { Target: SemanticExpression.Local finalOut, Value: var relayVal } finalAssign
                        && finalOut.Id != tempLocal.Id
                        && !replacements.ContainsKey(j)
                        && StripTransferRelayCast(relayVal) is SemanticExpression.Local { Id: var relayId }
                        && relayId == tempLocal.Id)
                    {
                        dropIndices.Add(i);
                        droppedSites.Add(raw.Sites[i]);
                        replacements[j] = finalAssign with { Value = tempLoad };
                        break;
                    }

                    if (raw.Statements[j] is not SemanticStatement.Assign { Target: SemanticExpression.Local midTarget, Value: var midVal }
                        || midTarget.Id == tempLocal.Id
                        || EvaluationEffects.WritesMemory(midVal)
                        || midVal is SemanticExpression.Call or SemanticExpression.NewObject
                        || midVal is SemanticExpression.RuntimeIntrinsic { Operation: not null }
                        || SemanticExpressionWalk.All(tempLoad).Any(n => n is SemanticExpression.Local l && l.Id == midTarget.Id))
                    {
                        break;
                    }
                }
            }

            if (droppedSites.Count == 0)
            {
                return raw;
            }

            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(raw.Statements.Length - dropIndices.Count);
            var sites = ImmutableArray.CreateBuilder<(int Block, int Index)>(raw.Sites.Length - dropIndices.Count);
            for (var i = 0; i < raw.Statements.Length; i++)
            {
                if (dropIndices.Contains(i))
                {
                    continue;
                }

                stmts.Add(replacements.TryGetValue(i, out var repl) ? repl : raw.Statements[i]);
                sites.Add(raw.Sites[i]);
            }

            return new TransferArm(stmts.ToImmutable(), sites.ToImmutable(), raw.Blocks, raw.Join);
        }

        private int? CopyDestination(SemanticStatement statement) =>
            (TryCopy(statement, "memcpy", out var copy) || TryCopy(statement, "memmove", out copy))
            && copy.Arguments is [SemanticExpression.Local destination, _, _] ? destination.Id : null;

        private bool TryTransfer(int split, TransferArm values, TransferArm references, int valueIndex, int? forward, int referenceIndex,
            SemanticStatement.Assign reference, SemanticExpression.Local output, SemanticExpression token, TypeKey expected,
            Dictionary<int, SemanticExpression.Local> homes, Dictionary<(int Block, int Index), SemanticStatement> effects,
            IReadOnlySet<(int Block, int Index)> reserved, ref CopyPlan? copies)
        {
            var statement = values.Statements[valueIndex];
            SemanticExpression source;
            SemanticExpression value;
            var unbox = false;
            var peeledRefVal = StripTransferRelayCast(reference.Value);
            if (peeledRefVal is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var address],
                    Operation: null, StructureReturn: null, FloatRegisters.IsDefaultOrEmpty: true } read
                && IsReferenceRead(read)
                && address is SemanticExpression.Local or SemanticExpression.Parameter)
            {
                source = address;
                if (Resolve(address) is { } pointer and (SlotPointer or ParameterPointer)
                    && KeyOf(TestedType(pointer, homes)) is { } held && _storage.Same(held, expected)
                    && (pointer is not SlotPointer slot || SameToken(_slots[slot.Slot], token))
                    && Read(pointer, homes, (SemanticExpression.Local?)null, TokenType(token), read.Evidence) is { } lifted)
                    value = lifted;
                else if (address is SemanticExpression.Local result
                    && TryUnboxResult(result, statement, references.Sites[referenceIndex], values.Sites[valueIndex],
                        token, expected, effects, copies ??= new(CopyFacts, split, PointerRepresentation),
                        out source, out var castResult))
                    value = castResult;
                else return false;
            }
            else if (reference.Value is SemanticExpression.Unary { Operator: "cast", Operand: var boxed } cast
                && boxed is SemanticExpression.Parameter or SemanticExpression.Local
                && boxed.Type is TypeConstraint.ManagedReference && KeyOf(cast.Type) == expected)
            {
                source = boxed;
                value = cast;
                unbox = true;
            }
            else if (reference.Value is (SemanticExpression.Parameter or SemanticExpression.Local) and var directSource
                && ((KeyOf(directSource.Type) is { } directKey && _storage.Same(directKey, expected))
                    || (Resolve(directSource) is { } directPtr and (SlotPointer or ParameterPointer)
                        && KeyOf(TestedType(directPtr, homes)) is { } heldDirect && _storage.Same(heldDirect, expected)
                        && (directPtr is not SlotPointer directSlot || SameToken(_slots[directSlot.Slot], token)))))
            {
                source = directSource;
                var targetTokenType = TokenType(token);
                value = Resolve(directSource) is { } resolvedDirect and (SlotPointer or ParameterPointer)
                    && !(KeyOf(directSource.Type) is { } dk && _storage.Same(dk, expected))
                    && Read(resolvedDirect, homes, (SemanticExpression.Local?)null, targetTokenType, reference.Evidence) is { } liftedDirect
                        ? liftedDirect
                        : SameElement(directSource.Type, targetTokenType)
                            ? directSource
                            : new SemanticExpression.Unary("cast", directSource, targetTokenType, reference.Evidence);
            }
            else return false;

            var directCopy = statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var direct }
                && target.Id == output.Id && (SemanticDefinitions.StructurallyEqual(source, direct) || SameSlotAtSplitEnd(split, direct, source, token));
            var viaTemporary = statement is SemanticStatement.Expression
                && (TryCopy(statement, "memcpy", out var copy) || TryCopy(statement, "memmove", out copy))
                && copy.Arguments is [SemanticExpression.Local into, var input, var size]
                && (SemanticDefinitions.StructurallyEqual(input, source) || SameSlotAtSplitEnd(split, input, source, token))
                && (!unbox || Unboxed(source) is not null)
                && TryTypeOfSize(size) is { } copied && SameToken(copied, token)
                && ProveTemporary(split, values, references, valueIndex, forward, referenceIndex, into, output, token, source, effects, reserved);
            if (!directCopy && !viaTemporary) return false;

            effects[references.Sites[referenceIndex]] = reference with { Target = output with { Type = value.Type }, Value = value };
            effects[values.Sites[valueIndex]] = Dropped;
            return true;
        }

        // UnBox_Any returns the boxed payload or a pointer to the scratch buffer.
        // Both representations become a value only when the complete transfer
        // consumes the result. The throwing conversion stays at its producer.
        private bool TryUnboxResult(SemanticExpression.Local result, SemanticStatement transfer,
            (int Block, int Index) readSite, (int Block, int Index) copySite, SemanticExpression token,
            TypeKey expected, Dictionary<(int Block, int Index), SemanticStatement> effects,
            CopyPlan copies, out SemanticExpression source, out SemanticExpression.Local value)
        {
            source = value = default!;
            var other = transfer is SemanticStatement.Assign { Value: SemanticExpression.Local direct } ? direct
                : (TryCopy(transfer, "memcpy", out var copy) || TryCopy(transfer, "memmove", out copy))
                    && copy.Arguments is [_, SemanticExpression.Local input, _] ? input : null;
            if (other is null || !copies.Consume(result, readSite, out var producer)
                || !copies.Consume(other, copySite, out var paired) || producer.Local != paired.Local
                || !TryUnboxProducer(producer, token, expected, effects, out value)) return false;
            source = other;
            return true;
        }

        private bool SameSlotAtSplitEnd(int splitId, SemanticExpression first, SemanticExpression second, SemanticExpression token)
        {
            if (Resolve(first) is not SlotPointer leftSlot
                || Resolve(second) is not SlotPointer rightSlot
                || leftSlot.Slot == rightSlot.Slot
                || !SameToken(_slots[leftSlot.Slot], token)
                || !SameToken(_slots[rightSlot.Slot], token)
                || !Graph.Blocks.TryGetValue(splitId, out var currentBlock))
            {
                return false;
            }

            var visited = new HashSet<int> { splitId };
            var startIndex = currentBlock.Statements.Length - 2;
            for (var hop = 0; hop < 8; hop++)
            {
                for (var index = startIndex; index >= 0; index--)
                {
                    var stmt = currentBlock.Statements[index];
                    if (index == startIndex && hop > 0 && stmt is SemanticStatement.Branch)
                    {
                        continue;
                    }

                    if ((TryCopy(stmt, "memcpy", out var copy) || TryCopy(stmt, "memmove", out copy))
                        && copy.Arguments is [var dst, var src, var size]
                        && TryTypeOfSize(size) is { } copied && SameToken(copied, token)
                        && Resolve(dst) is SlotPointer dstSlot
                        && Resolve(src) is SlotPointer srcSlot)
                    {
                        if ((dstSlot.Slot == leftSlot.Slot && srcSlot.Slot == rightSlot.Slot)
                            || (dstSlot.Slot == rightSlot.Slot && srcSlot.Slot == leftSlot.Slot))
                        {
                            return true;
                        }

                        if (dstSlot.Slot == leftSlot.Slot || dstSlot.Slot == rightSlot.Slot)
                        {
                            return false;
                        }

                        continue;
                    }

                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local }
                        && !SemanticExpressionWalk.Evaluated(stmt).Any(EvaluationEffects.WritesMemory))
                    {
                        continue;
                    }

                    return false;
                }

                if (Graph.PredecessorsOf(currentBlock.Id) is not [var predId]
                    || !visited.Add(predId)
                    || !Graph.Blocks.TryGetValue(predId, out var predBlock)
                    || !predBlock.ExceptionSuccessors.IsDefaultOrEmpty
                    || Graph.SuccessorsOf(predId).Length != 1)
                {
                    break;
                }

                currentBlock = predBlock;
                startIndex = currentBlock.Statements.Length - 1;
            }

            return false;
        }

        private void SolveWholeReads(Dictionary<int, SemanticExpression.Local> homes)
        {
            if (_abi.PointerSize != 8 || _slots.Count == 0 || Graph.HasUnresolvedIndirectBranch) return;
            foreach (var (id, writes) in _writes)
            {
                if (writes is not [var def] || def.Value is not SemanticExpression.RuntimeIntrinsic call
                    || !RuntimeOperandFacts.TryBufferedUnbox(call, out _, out var type, out _, _definitions)
                    || TryToken(type) is not { } token || KeyOf(TokenType(token)) is not { } expected
                    || !CopyFacts.TryReads(id, PointerRepresentation, out var aliases, out var copies, out var sinks))
                    continue;
                var effects = new Dictionary<(int Block, int Index), SemanticStatement>();
                if (!TryUnboxProducer(new(id, ((SemanticStatement.Assign)Graph.Blocks[def.Block].Statements[def.Index]).Target.Type,
                        def.Block, def.Index, call), token, expected, effects, out var value, sinks.Keys)
                    || !JoinedReadFacts.StableAtAllReads(Graph, id, read => aliases.Contains(read.Id)))
                    continue;
                foreach (var site in copies) effects.Add(site, Dropped);
                var tokenType = TokenType(token);
                foreach (var (site, input) in sinks)
                {
                    var statement = Graph.Blocks[site.Block].Statements[site.Index];
                    if ((TryCopy(statement, "memcpy", out var copy) || TryCopy(statement, "memmove", out copy))
                        && copy.Arguments is [var dstExpr, SemanticExpression.Local copySrc, var copySize]
                        && copySrc.Id == input && PointerRepresentation(copySrc.Type)
                        && !SemanticExpressionWalk.All(dstExpr).OfType<SemanticExpression.Local>().Any(l => l.Id == input)
                        && !SemanticExpressionWalk.All(copySize).OfType<SemanticExpression.Local>().Any(l => l.Id == input)
                        && TryTypeOfSize(copySize) is { } copied && SameToken(copied, token))
                    {
                        var destPtr = Resolve(dstExpr) ?? FieldAddress(dstExpr, site) ?? WrittenParameter(dstExpr) ?? ValueStorage(dstExpr, tokenType);
                        if (destPtr is ReturnPointer)
                        {
                            var block = Graph.Blocks[site.Block];
                            var canReturn = (KeyOf(_method.ReturnType) is not { } retExpected || retExpected == expected
                                    || !retExpected.IsConstructed && retExpected.Name == FullySharedGenericAbi.StructTypeName
                                        && _layout is IMethodReturnTypeLookup retLookup
                                        && retLookup.DeclaredReturnParameter(_method.Method) == expected)
                                && (statement is SemanticStatement.Return
                                    || SharedReturnSolver.EndsWithVoidReturn(block, site.Index, Graph.Blocks));
                            if (canReturn)
                            {
                                effects.Add(site, new SemanticStatement.Return(value, statement.Evidence));
                                continue;
                            }
                        }
                        else if (destPtr is not null and not PhiPointer
                            && CompatibleSize(destPtr, copied, homes)
                            && Write(destPtr, homes, tokenType, statement.Evidence) is { } destTarget)
                        {
                            effects.Add(site, new SemanticStatement.Assign(destTarget, value, statement.Evidence));
                            continue;
                        }
                    }

                    var count = 0;
                    var next = Map(statement, expression =>
                    {
                        if (expression is not SemanticExpression.RuntimeIntrinsic
                            { Name: "load.unknown", Arguments: [SemanticExpression.Local address],
                              AccessWidth: 0, MarksReference: false } load
                            || address.Id != input || !PointerRepresentation(address.Type)
                            || !FgsProtocolLifter.IsPlain(load) || FrameByteIntervals.IsVolatileOrAcquireLoad(load)
                            || KeyOf(load.Type) is not { } held || !_storage.Same(held, expected)) return null;
                        count++;
                        return value;
                    });
                    if (count == 1) effects.Add(site, next);
                }
                if (effects.Count != 1 + copies.Count + sinks.Count || effects.Keys.Any(_transfers.ContainsKey)) continue;
                foreach (var (site, replacement) in effects) _transfers.Add(site, replacement);
            }
        }

        private bool TryUnboxProducer(ExclusiveCopyFacts.Definition producer,
            SemanticExpression token, TypeKey expected, Dictionary<(int Block, int Index), SemanticStatement> effects,
            out SemanticExpression.Local value, IReadOnlyCollection<(int Block, int Index)>? wholeReadSinks = null)
        {
            value = default!;
            if (_abi.PointerSize != 8 || _storage.Slot(expected) is null
                || producer.Value is not SemanticExpression.RuntimeIntrinsic call
                || !RuntimeOperandFacts.TryBufferedUnbox(call, out var obj, out var type, out var storage, _definitions)
                || TryToken(type) is not { } actual || !SameToken(token, actual)
                || Resolve(storage) is not SlotPointer scratch || storage.Id != scratch.Slot
                || !SameToken(_slots[scratch.Slot], token)
                || !Available(storage) || !Available(type) || !Available(obj)
                || (!CopyFacts.PrivateStorage(storage, (producer.Block, producer.Index), _allocations, PointerRepresentation)
                    && (wholeReadSinks is null || !ScratchKilledBeforeSubsequentReads(scratch.Slot, (producer.Block, producer.Index), wholeReadSinks, token))))
                return false;

            if (!TryCoerceBufferedUnboxObject(obj, call.Evidence, helperBound: call.Operation == RuntimeOperation.BoxUnbox, out var coercedObj))
            {
                if (obj.Type is not TypeConstraint.ManagedValue { Type: var aggregate }
                    || _layout is not IInstanceFieldLookup fields
                    || fields.UnboxedInstanceSize(aggregate, _method.Method.DeclaringType) is not (> 8 and <= 16)
                    || fields.FindInstanceField(aggregate, 0, _method.Method.DeclaringType) is not
                        { Type: TypeConstraint.ManagedReference { Type: { } reference } }
                    || !IsBoxReference(reference)) return false;
                obj = RegisterLanes.ObjectWord(obj, call.Evidence, _coreLib);
                if (obj.Type is not TypeConstraint.ManagedReference) return false;
            }
            else
            {
                obj = coercedObj;
            }
            var site = (producer.Block, producer.Index);
            var assignment = (SemanticStatement.Assign)Graph.Blocks[producer.Block].Statements[producer.Index];
            value = ((SemanticExpression.Local)assignment.Target) with { Type = TokenType(token) };
            var replacement = assignment with { Target = value,
                Value = new SemanticExpression.Unary("cast", obj, value.Type, call.Evidence) };
            return effects.TryAdd(site, replacement) || effects[site] == replacement;

            bool Available(SemanticExpression operand) => operand is not SemanticExpression.Local local
                || _writes.GetValueOrDefault(local.Id) is [var source]
                    && _frame.Value.Available(source.Block, source.Index, producer.Block, producer.Index);
        }

        /// <summary>
        /// Clang 常将 <c>UnBox_Any(obj, T, scratch)</c> 的临时栈槽在结果已被 <c>memcpy</c> 消费后复用于后续另一个 <c>sizeof(T)</c> 临时拷贝：
        /// 只要 (1) <c>producer</c> 之前没有任何到达定义写入过 <c>scratchSlot</c>，且 (2) 从 <c>producer</c> 出发的每条控制流（含异常边）
        /// 在遇到任何对 <c>scratchSlot</c> 的读取之前都先经历一次完整的 <c>sizeof(T)</c> 覆盖写（且该覆盖写不在 <c>wholeReadSinks</c> 消费前篡改它），
        /// 则 <c>UnBox_Any</c> 对 <c>scratchSlot</c> 的内部草稿写入完全不可观测，可安全提升。
        /// </summary>
        private bool ScratchKilledBeforeSubsequentReads(
            int scratchSlot,
            (int Block, int Index) producerSite,
            IReadOnlyCollection<(int Block, int Index)> wholeReadSinks,
            SemanticExpression token)
        {
            bool IsChildAllocaRead(SemanticStatement stmt)
            {
                return stmt is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local child,
                        Value: SemanticExpression.Binary { Operator: "-" or "sub", Left: SemanticExpression.Local basis } sub
                    }
                    && basis.Id == scratchSlot
                    && _allocations.Contains(child.Id)
                    && !SemanticExpressionWalk.All(sub.Right).OfType<SemanticExpression.Local>().Any(l => l.Id == scratchSlot);
            }

            bool IsFullSlotKill(SemanticStatement stmt)
            {
                if ((TryCopy(stmt, "memcpy", out var copy) || TryCopy(stmt, "memmove", out copy))
                    && copy.Arguments is [var dst, var src, var size]
                    && Resolve(dst) is SlotPointer dstSlot && dstSlot.Slot == scratchSlot
                    && TryTypeOfSize(size) is { } copied && SameToken(copied, token)
                    && !SemanticExpressionWalk.All(src).OfType<SemanticExpression.Local>().Any(l => SlotsBehind(l).Contains(scratchSlot))
                    && !SemanticExpressionWalk.All(size).OfType<SemanticExpression.Local>().Any(l => SlotsBehind(l).Contains(scratchSlot)))
                {
                    return true;
                }

                if (TryCopy(stmt, "memset", out var clear)
                    && SemanticConstants.TryInt64(clear.Arguments[1], out var fill) && fill == 0
                    && TryTypeOfSize(clear.Arguments[2]) is { } cleared && SameToken(cleared, token)
                    && Resolve(clear.Arguments[0]) is SlotPointer clearSlot && clearSlot.Slot == scratchSlot)
                {
                    return true;
                }

                return false;
            }

            bool MentionsSlot((int Block, int Index) site, SemanticStatement stmt)
            {
                if (site == producerSite || IsChildAllocaRead(stmt))
                {
                    return false;
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local defTarget } && defTarget.Id == scratchSlot)
                {
                    return false;
                }

                return SemanticExpressionWalk.All(stmt)
                    .OfType<SemanticExpression.Local>()
                    .Any(l => l.Id == scratchSlot || SlotsBehind(l).Contains(scratchSlot));
            }

            // 1) 反向：producer 之前绝不能有任何触碰 scratchSlot 的读写。
            var backVisited = new HashSet<int>();
            var backStack = new Stack<(int Block, int EndExclusive)>();
            backStack.Push((producerSite.Block, producerSite.Index));
            while (backStack.TryPop(out var item))
            {
                var blk = Graph.Blocks[item.Block];
                for (var idx = item.EndExclusive - 1; idx >= 0; idx--)
                {
                    if (MentionsSlot((item.Block, idx), blk.Statements[idx]))
                    {
                        return false;
                    }
                }

                foreach (var pred in Graph.PredecessorsOf(item.Block))
                {
                    if (backVisited.Add(pred) && Graph.Blocks.TryGetValue(pred, out var predBlk))
                    {
                        backStack.Push((pred, predBlk.Statements.Length));
                    }
                }
            }

            // 2) 正向：从 producer+1 出发，遇到全覆盖写即在该路径上杀死草稿值（且此时所有 wholeReadSinks 不得位于该覆盖写可达之后）；
            // 若未遇全覆盖写就遇到任何其它提及 scratchSlot 的语句则拒绝。
            var sinkSet = wholeReadSinks.ToHashSet();
            var fwdVisited = new HashSet<int>();
            var killBlocks = new HashSet<(int Block, int Index)>();
            var fwdStack = new Stack<(int Block, int StartIndex)>();
            fwdStack.Push((producerSite.Block, producerSite.Index + 1));
            while (fwdStack.TryPop(out var item))
            {
                var blk = Graph.Blocks[item.Block];
                if (!blk.ExceptionSuccessors.IsDefaultOrEmpty)
                {
                    foreach (var exc in blk.ExceptionSuccessors)
                    {
                        if (fwdVisited.Add(exc) && Graph.Blocks.TryGetValue(exc, out _))
                        {
                            fwdStack.Push((exc, 0));
                        }
                    }
                }

                var killedInBlock = false;
                for (var idx = item.StartIndex; idx < blk.Statements.Length; idx++)
                {
                    var site = (item.Block, idx);
                    var stmt = blk.Statements[idx];
                    if (!MentionsSlot(site, stmt))
                    {
                        continue;
                    }

                    if (!sinkSet.Contains(site) && IsFullSlotKill(stmt))
                    {
                        killBlocks.Add(site);
                        killedInBlock = true;
                        break;
                    }

                    return false;
                }

                if (killedInBlock)
                {
                    continue;
                }

                foreach (var succ in Graph.SuccessorsOf(item.Block))
                {
                    if (fwdVisited.Add(succ) && Graph.Blocks.TryGetValue(succ, out _))
                    {
                        fwdStack.Push((succ, 0));
                    }
                }
            }

            // 确保没有任何 wholeReadSink 可从任一 killSite 到达（防止覆盖写篡改尚未被 sink 读取的 UnBox_Any 返回缓冲区）。
            foreach (var killSite in killBlocks)
            {
                var killBlk = Graph.Blocks[killSite.Block];
                for (var idx = killSite.Index; idx < killBlk.Statements.Length; idx++)
                {
                    if (sinkSet.Contains((killSite.Block, idx)))
                    {
                        return false;
                    }
                }

                var reachableAfterKill = Graph.ReachableFrom(killSite.Block, includeSelf: false);
                if (sinkSet.Any(s => reachableAfterKill.Contains(s.Block)))
                {
                    return false;
                }
            }

            return true;
        }

        private bool ProveTemporary(int split, TransferArm values, TransferArm references, int valueIndex, int? forward, int referenceIndex,
            SemanticExpression.Local into, SemanticExpression.Local output, SemanticExpression token,
            SemanticExpression source, Dictionary<(int Block, int Index), SemanticStatement> effects,
            IReadOnlySet<(int Block, int Index)> reserved)
        {
            if (!_writes.TryGetValue(output.Id, out var writes) || writes.Count < 2 || forward.HasValue && writes.Count != 2)
                return false;
            var dom = _dominators ??= SemanticDominators.Compute(_method);
            int? scratchSlotId = null;
            (int Block, int Index)? allocDefSite = null;
            var definitions = new HashSet<int>();
            foreach (var (block, position, expression) in writes)
            {
                if ((block, position) == references.Sites[referenceIndex]) continue;
                bool delivered = forward is { } move && (block, position) == values.Sites[move];
                int matchedId;
                SemanticExpression matchedToken;
                if (expression is SemanticExpression.Local exprLoc && Resolve(expression) is SlotPointer storage)
                {
                    matchedId = storage.Slot;
                    matchedToken = _slots[storage.Slot];
                    _ = exprLoc;
                }
                else if (expression is SemanticExpression.Local coalescedLoc && _coalescedSlots.TryGetValue(coalescedLoc.Id, out var cInfo))
                {
                    matchedId = coalescedLoc.Id;
                    matchedToken = cInfo.Token;
                    allocDefSite = (cInfo.Block, cInfo.Index);
                }
                else if (!forward.HasValue && _coalescedSlots.TryGetValue(output.Id, out var selfCoalesced) && (block, position) == (selfCoalesced.Block, selfCoalesced.Index))
                {
                    matchedId = output.Id;
                    matchedToken = selfCoalesced.Token;
                    allocDefSite = (selfCoalesced.Block, selfCoalesced.Index);
                }
                else
                {
                    return false;
                }

                if (scratchSlotId is not null && scratchSlotId != matchedId
                    || !SameToken(matchedToken, token)
                    || !delivered && (values.Blocks.Contains(block) || references.Blocks.Contains(block) || dom.Dominates(split, block) && block != split))
                    return false;
                scratchSlotId = matchedId;
                definitions.Add(block);
                if (!reserved.Contains((block, position)))
                    effects[(block, position)] = Dropped;
            }
            var firstSlotWriteBlock = allocDefSite?.Block ?? (scratchSlotId is { } sid && _writes.TryGetValue(sid, out var sw) ? sw[0].Block : -1);
            if (scratchSlotId is not { } verifiedSlot
                || into.Id != output.Id && into.Id != verifiedSlot
                || (Resolve(source) is SlotPointer srcSlot && srcSlot.Slot == verifiedSlot)
                || (source is SemanticExpression.Local srcLoc && srcLoc.Id == verifiedSlot)
                || firstSlotWriteBlock < 0 || !dom.Dominates(firstSlotWriteBlock, split)) return false;

            // Every path to the split must carry the same temporary, including shared
            // predecessors and loops. An exception can bypass a definition in its block.
            var pending = new Stack<int>();
            if (!forward.HasValue) pending.Push(split);
            var seen = new HashSet<int>();
            while (pending.TryPop(out var block))
            {
                if (!seen.Add(block) || definitions.Contains(block)) continue;
                if (block == Graph.EntryBlockId || Graph.PredecessorsOf(block).IsEmpty) return false;
                foreach (var parent in Graph.PredecessorsOf(block))
                {
                    if (Graph.Blocks[parent].ExceptionSuccessors.Contains(block) || references.Blocks.Contains(parent) || values.Blocks.Contains(parent))
                        return false;
                    pending.Push(parent);
                }
            }

            bool MentionsScratch(SemanticExpression.Local l) =>
                l.Id == verifiedSlot || SlotsBehind(l).Contains(verifiedSlot);

            HashSet<int>? afterCopy = null;
            foreach (var block in _method.Blocks)
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var site = (block.Id, i);
                if (site == values.Sites[valueIndex] || site == references.Sites[referenceIndex] || reserved.Contains(site)) continue;
                if (forward is { } fwdIdx && site == values.Sites[fwdIdx]) continue;
                if (allocDefSite is { } aSite && site == aSite) continue;
                var statement = block.Statements[i];
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    if (target.Id == verifiedSlot || target.Id == output.Id) continue;
                    if (assign.Value is SemanticExpression.Binary { Operator: "-" or "sub", Left: SemanticExpression.Local baseSlot } below
                        && baseSlot.Id == verifiedSlot && TryAllocation(below, out _, out _, allowOpenGenericType: true)
                        && !SemanticExpressionWalk.All(below.Right).OfType<SemanticExpression.Local>()
                            .Any(l => l.Id == verifiedSlot || l.Id == output.Id)) continue;
                }
                foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
                {
                    if (local.Id != output.Id && MentionsScratch(local))
                    {
                        if (SemanticExpressionWalk.Evaluated(statement).Any(n => MayEscape(n, local.Id, token))) return false;
                        if (!forward.HasValue) return false;
                        if ((afterCopy ??= Graph.ReachableFrom(values.Sites[valueIndex].Block)).Contains(block.Id)
                            && (!dom.Dominates(values.Join, block.Id)
                                || Graph.ReachableFrom(block.Id).Contains(split)
                                || IsOutputLiveAtSite(output.Id, values.Join, site)))
                            return false;
                    }
                    if (local.Id == output.Id && (block.Id == split
                        || references.Blocks.Contains(block.Id) || values.Blocks.Contains(block.Id) || !dom.Dominates(split, block.Id))) return false;
                }
            }
            return true;
        }

        /// <summary>
        /// 判断从 <paramref name="joinBlockId"/> 出发，<paramref name="outputId"/> 在到达 <paramref name="scratchUseSite"/> 之后是否仍可能被读取：
        /// 若 <paramref name="outputId"/> 的所有读取均在 <paramref name="scratchUseSite"/> 之前结束（如第一个 <c>TryGetValue(key3, ...)</c> 之后
        /// <c>key3</c> 已死亡，随后第二个菱形复用 <c>key2</c> 缓冲），则两次菱形互不干扰，完全等价于两次独立的按值拷贝。
        /// </summary>
        private bool IsOutputLiveAtSite(int outputId, int joinBlockId, (int Block, int Index) scratchUseSite)
        {
            if (!Graph.Blocks.TryGetValue(scratchUseSite.Block, out var startBlk)) return true;
            for (var idx = scratchUseSite.Index; idx < startBlk.Statements.Length; idx++)
            {
                var stmt = startBlk.Statements[idx];
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var rhs } && tgt.Id == outputId)
                {
                    return SemanticExpressionWalk.All(rhs).OfType<SemanticExpression.Local>().Any(l => l.Id == outputId);
                }
                if (SemanticExpressionWalk.All(stmt).OfType<SemanticExpression.Local>().Any(l => l.Id == outputId)) return true;
            }

            var visited = new HashSet<int> { scratchUseSite.Block };
            var queue = new Queue<int>();
            foreach (var succ in Graph.SuccessorsOf(scratchUseSite.Block))
                if (visited.Add(succ)) queue.Enqueue(succ);
            foreach (var eh in startBlk.ExceptionSuccessors)
                if (visited.Add(eh)) queue.Enqueue(eh);

            while (queue.Count > 0)
            {
                var blkId = queue.Dequeue();
                if (!Graph.Blocks.TryGetValue(blkId, out var blk)) continue;
                var killed = false;
                foreach (var stmt in blk.Statements)
                {
                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var rhs } && tgt.Id == outputId)
                    {
                        if (SemanticExpressionWalk.All(rhs).OfType<SemanticExpression.Local>().Any(l => l.Id == outputId)) return true;
                        killed = true;
                        break;
                    }
                    if (SemanticExpressionWalk.All(stmt).OfType<SemanticExpression.Local>().Any(l => l.Id == outputId)) return true;
                }
                if (killed) continue;
                foreach (var succ in Graph.SuccessorsOf(blkId))
                    if (visited.Add(succ)) queue.Enqueue(succ);
                foreach (var eh in blk.ExceptionSuccessors)
                    if (visited.Add(eh)) queue.Enqueue(eh);
            }
            _ = joinBlockId;
            return false;
        }

        private bool IsLocalLiveInTransferHandlers(int localId, SemanticBlock region)
        {
            if (region.ExceptionSuccessors.IsDefaultOrEmpty) return false;
            var visited = new HashSet<int>();
            var queue = new Queue<int>();
            foreach (var eh in region.ExceptionSuccessors)
                if (visited.Add(eh)) queue.Enqueue(eh);
            while (queue.Count > 0)
            {
                var blkId = queue.Dequeue();
                if (!Graph.Blocks.TryGetValue(blkId, out var blk)) continue;
                var killed = false;
                foreach (var stmt in blk.Statements)
                {
                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var rhs } && tgt.Id == localId)
                    {
                        if (SemanticExpressionWalk.All(rhs).OfType<SemanticExpression.Local>().Any(l => l.Id == localId)) return true;
                        killed = true;
                        break;
                    }
                    if (SemanticExpressionWalk.All(stmt).OfType<SemanticExpression.Local>().Any(l => l.Id == localId)) return true;
                }
                if (killed) continue;
                foreach (var succ in Graph.SuccessorsOf(blkId))
                    if (visited.Add(succ)) queue.Enqueue(succ);
                foreach (var eh in blk.ExceptionSuccessors)
                    if (visited.Add(eh)) queue.Enqueue(eh);
            }
            return false;
        }

        private bool MayEscape(SemanticExpression node, int slot, SemanticExpression token)
        {
            var arguments = node switch
            {
                SemanticExpression.Call call => call.Arguments,
                SemanticExpression.NewObject created => created.Arguments,
                _ => default
            };
            if (arguments.IsDefaultOrEmpty) return false;
            for (var i = 0; i < arguments.Length; i++)
            {
                if (arguments[i] is not SemanticExpression.Local local || local.Id != slot) continue;
                var types = _arguments.Parameters(node);
                if (types.IsDefaultOrEmpty || KeyOf(types[i]) is not { } requested
                    || KeyOf(TokenType(token)) is not { } held || !_storage.Same(held, requested)) return true;
            }
            return false;
        }
    }

    private static bool TryUnwrapReferenceArmLoad(
        FrameSlotFacts facts,
        SemanticCfg cfg,
        FrameSlotFacts.Word reference,
        out SemanticExpression.RuntimeIntrinsic load,
        out SemanticExpression source)
    {
        load = default!;
        source = default!;
        if (reference.Value is SemanticExpression.RuntimeIntrinsic { Arguments: [var directSrc], Access: null } directLoad)
        {
            load = directLoad;
            source = directSrc;
            return true;
        }

        if (reference.Value is not SemanticExpression.Local refTmp
            || !facts.DefinedOnce(refTmp.Id)
            || !cfg.Blocks.TryGetValue(reference.Block, out var refBlk))
        {
            return false;
        }

        for (var i = reference.Index - 1; i >= 0; i--)
        {
            var stmt = refBlk.Statements[i];
            if (stmt is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local defTarget,
                    Value: SemanticExpression.RuntimeIntrinsic { Arguments: [var tmpSrc], Access: null } tmpLoad
                }
                && defTarget.Id == refTmp.Id)
            {
                for (var k = i + 1; k < reference.Index; k++)
                {
                    if (refBlk.Statements[k] is not SemanticStatement.Assign { Target: SemanticExpression.Local midTarget, Value: var midVal }
                        || EvaluationEffects.WritesMemory(midVal)
                        || midVal is SemanticExpression.Call or SemanticExpression.NewObject
                        || midVal is SemanticExpression.RuntimeIntrinsic { Operation: not null }
                        || SemanticExpressionWalk.All(tmpSrc).Any(n => n is SemanticExpression.Local l && l.Id == midTarget.Id))
                    {
                        return false;
                    }
                }

                load = tmpLoad;
                source = tmpSrc;
                return true;
            }
        }

        return false;
    }

    private static bool IsPureSelectArmOperand(SemanticExpression expr) =>
        expr switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.RuntimeIntrinsic intr => BoxingFacts.IsToken(intr)
                || (intr.Name == "runtime.methodinfo" && intr.Arguments.IsDefaultOrEmpty),
            SemanticExpression.Unary { Operator: "cast" or "bit_cast" or "copy" or "zero_extend" or "sign_extend", Operand: var inner } =>
                IsPureSelectArmOperand(inner),
            _ => false
        };

    private static SemanticMethod LowerJoinValueTypeSelects(
        SemanticMethod method,
        IStaticFieldLookup layout,
        out int lowered)
    {
        lowered = 0;
        if (layout.ClassValueTypeWordDisplacement is not { } typeOffset
            || typeOffset <= 0
            || !method.Blocks.Any(b => b.Statements.Any(s => s is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect" }
                })))
        {
            return method;
        }

        var cfg = SemanticCfg.Build(method);
        if (cfg.HasUnresolvedIndirectBranch)
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var localWriteCounts = new Dictionary<int, int>();
        foreach (var blk in method.Blocks)
        {
            foreach (var stmt in blk.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                {
                    localWriteCounts[target.Id] = localWriteCounts.GetValueOrDefault(target.Id) + 1;
                }
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var split in method.Blocks)
        {
            if (rewritten.ContainsKey(split.Id)
                || split.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                || branch.TrueBlock == branch.FalseBlock
                || !FgsProtocolLifter.TryValueTypeTest(branch.Condition, definitions, typeOffset, out var splitPos, out var splitTok, typedContext: true))
            {
                continue;
            }

            var valId = splitPos ? branch.TrueBlock : branch.FalseBlock;
            var refId = splitPos ? branch.FalseBlock : branch.TrueBlock;
            if (valId == split.Id || refId == split.Id
                || rewritten.ContainsKey(valId) || rewritten.ContainsKey(refId)
                || cfg.PredecessorsOf(valId) is not [var vp] || vp != split.Id
                || cfg.PredecessorsOf(refId) is not [var rp] || rp != split.Id
                || !cfg.Blocks.TryGetValue(valId, out var valBlk)
                || valBlk.Statements is not [.., SemanticStatement.Branch valExit]
                || !cfg.Blocks.TryGetValue(refId, out var refBlk)
                || refBlk.Statements is not [.., SemanticStatement.Branch refExit]
                || valExit.TargetBlock != refExit.TargetBlock)
            {
                continue;
            }

            var joinId = valExit.TargetBlock;
            if (joinId == split.Id || joinId == valId || joinId == refId
                || rewritten.ContainsKey(joinId)
                || cfg.PredecessorsOf(joinId).Length != 2
                || !cfg.Blocks.TryGetValue(joinId, out var joinBlk)
                || !(valBlk.ExceptionSuccessors.IsDefaultOrEmpty || ExceptionPathFacts.SameHandlers(split, valBlk, cfg.Blocks))
                || !(refBlk.ExceptionSuccessors.IsDefaultOrEmpty || ExceptionPathFacts.SameHandlers(split, refBlk, cfg.Blocks))
                || !(joinBlk.ExceptionSuccessors.IsDefaultOrEmpty || ExceptionPathFacts.SameHandlers(split, joinBlk, cfg.Blocks)))
            {
                continue;
            }

            var prefixWritten = new HashSet<int>();
            var prefixRead = new HashSet<int>();
            var valAppended = new List<SemanticStatement>();
            var refAppended = new List<SemanticStatement>();
            var joinRetained = ImmutableArray.CreateBuilder<SemanticStatement>(joinBlk.Statements.Length);

            foreach (var stmt in joinBlk.Statements)
            {
                if (stmt is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local outLoc,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var selCond, var whenTrue, var whenFalse] }
                    } assign
                    && localWriteCounts.GetValueOrDefault(outLoc.Id) == 1
                    && !prefixWritten.Contains(outLoc.Id)
                    && !prefixRead.Contains(outLoc.Id)
                    && IsPureSelectArmOperand(whenTrue)
                    && IsPureSelectArmOperand(whenFalse)
                    && !SemanticExpressionWalk.All(whenTrue).Concat(SemanticExpressionWalk.All(whenFalse))
                        .Any(n => n is SemanticExpression.Local l && prefixWritten.Contains(l.Id))
                    && FgsProtocolLifter.TryValueTypeTest(selCond, definitions, typeOffset, out var selPos, out var selTok, typedContext: true)
                    && FrameSlotFacts.SameToken(splitTok, selTok))
                {
                    var (valExpr, refExpr) = selPos ? (whenTrue, whenFalse) : (whenFalse, whenTrue);
                    valAppended.Add(new SemanticStatement.Assign(outLoc, valExpr, assign.Evidence));
                    refAppended.Add(new SemanticStatement.Assign(outLoc, refExpr, assign.Evidence));
                    lowered++;
                    continue;
                }

                foreach (var n in stmt is SemanticStatement.Assign { Target: SemanticExpression.Local } a
                    ? SemanticExpressionWalk.All(a.Value)
                    : SemanticExpressionWalk.All(stmt))
                {
                    if (n is SemanticExpression.Local rl)
                    {
                        prefixRead.Add(rl.Id);
                    }
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local wl })
                {
                    prefixWritten.Add(wl.Id);
                }

                joinRetained.Add(stmt);
            }

            if (valAppended.Count == 0)
            {
                continue;
            }

            rewritten[valId] = valBlk with { Statements = [.. valBlk.Statements[..^1], .. valAppended, valExit] };
            rewritten[refId] = refBlk with { Statements = [.. refBlk.Statements[..^1], .. refAppended, refExit] };
            rewritten[joinId] = joinBlk with { Statements = joinRetained.ToImmutable() };
        }

        if (lowered == 0)
        {
            return method;
        }

        var candidate = IncrementalJointWorklist.ReplaceBlocksPreservingMetadata(method, rewritten);
        var guarded = SemanticDefUse.Guard(method, candidate, nameof(LowerJoinValueTypeSelects));
        if (ReferenceEquals(guarded, method))
        {
            lowered = 0;
        }

        return guarded;
    }

    }
}
