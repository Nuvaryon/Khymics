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
    internal static class SharedSlotSolver
    {
    public static (SemanticMethod Method, int Folded) Apply(
        SemanticMethod method,
        IStaticFieldLookup? lookup) => Solve(method, lookup, lookup as IInstanceFieldLookup, returnOnly: false);

    internal static (SemanticMethod Method, int Folded) ApplyReturns(
        SemanticMethod method,
        IInstanceFieldLookup? fields) => Solve(method, fields as IStaticFieldLookup, fields, returnOnly: true);

    private static (SemanticMethod Method, int Folded) Solve(
        SemanticMethod method,
        IStaticFieldLookup? lookup,
        IInstanceFieldLookup? fields,
        bool returnOnly)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (returnOnly && !method.Blocks.SelectMany(b => b.Statements)
                .Any(statement => TryCall(statement)?.StructureReturn is not null))
        {
            return new(method, 0);
        }
        var sizeOffset = lookup?.ClassStackSlotSizeDisplacement is { } stackSlot && stackSlot > 0
            ? stackSlot
            : lookup?.ClassInstanceSizeDisplacement is { } instSize && instSize > 0 && IsOpenSharedMethod(method)
                ? instSize
                : -1L;
        if (!returnOnly && sizeOffset <= 0 && !IsOpenSharedMethod(method))
        {
            return (method, 0);
        }

        var assignments = SemanticDefinitions.Collect(method);
        var uncovered = DefinitionCoverage.Uncovered(method);
        foreach (var id in uncovered) assignments.Remove(id);
        var sizeLocals = sizeOffset > 0
            ? assignments.Where(pair => IsSizeOf(pair.Value, assignments, sizeOffset)).Select(pair => pair.Key).ToHashSet()
            : new HashSet<int>();
        if (!returnOnly && sizeLocals.Count == 0 && !IsOpenSharedMethod(method))
        {
            return (method, 0);
        }
        var alignedLocals = sizeOffset > 0
            ? assignments.Where(pair => IsAlignedSize(pair.Value, assignments, sizeLocals, sizeOffset))
                .Select(pair => pair.Key).ToHashSet()
            : new HashSet<int>();
        var slotLocals = sizeOffset > 0
            ? CollectSlotLocals(
                assignments,
                sizeLocals,
                alignedLocals,
                sizeOffset)
            : new HashSet<int>();
        if (IsOpenSharedMethod(method))
        {
            // 完全共享泛型体里 clang 常把固定指针宽度的 alloca（如 `align(8) = 16`）常量折叠为 `sp - 16`，
            // 不再出现 `klass->stack_slot_size` 读；开放泛型返回调用的 `StructureReturn` 缓冲局部仍是同一种 alloca 返回槽。
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (TryCall(statement) is { StructureReturn: SemanticExpression.Local retSlot } openCall
                    && IsOpenGenericReturn(openCall)
                    && assignments.TryGetValue(retSlot.Id, out var retDef)
                    && IsConstantStackAlloca(retDef, assignments))
                {
                    slotLocals.Add(retSlot.Id);
                }
            }
        }

        if (returnOnly)
        {
            // A structure-return argument also identifies a slot when alloca was
            // folded away. Do not create a second slot for a copy of its address.
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (TryCall(statement)?.StructureReturn is SemanticExpression.Local written
                    && !uncovered.Contains(written.Id)
                    && !TrySlot(written, assignments, slotLocals, out _))
                {
                    var visited = new HashSet<int>();
                    while (visited.Add(written.Id)
                           && assignments.GetValueOrDefault(written.Id) is SemanticExpression.Local alias)
                        written = alias;
                    slotLocals.Add(written.Id);
                }
            }
        }

        if (slotLocals.Count == 0)
        {
            return (method, 0);
        }

        var calls = CollectOpenCalls(method, assignments, slotLocals, returnOnly);
        var copies = CollectCopies(method, assignments, slotLocals, sizeLocals, sizeOffset, fields);
        if (calls.Count == 0 && copies.Count == 0)
        {
            return (method, 0);
        }

        if (!returnOnly)
        {
            PairCallsToSlots(method, calls, copies, slotLocals, assignments);
        }
        var values = BindSlotValues(calls, copies, assignments);
        if (returnOnly)
        {
            var returned = copies.Where(copy => copy.Returns).Select(copy => copy.SourceSlot).ToHashSet();
            var writers = calls.Select(call => call.Slot).ToHashSet();
            foreach (var slot in values.Keys.Where(slot => !returned.Contains(slot) || !writers.Contains(slot)).ToArray())
            {
                values.Remove(slot);
            }
        }
        foreach (var call in calls)
        {
            if (call.Slot is { } id && values.TryGetValue(id, out var value)
                && !TypeConstraintShape.Same(value.Type, call.Call.Type))
                values.Remove(id);
        }
        var widths = new Dictionary<int, SemanticExpression>();
        foreach (var copy in copies)
        {
            if (!copy.Clears && copy.Destination is { } target && values.TryGetValue(target, out var value)
                && (copy.SourceSlot is { } from ? values.GetValueOrDefault(from)?.Type : copy.Source.Type) is { } sourceType
                && !TypeConstraintShape.Same(value.Type, sourceType))
                values.Remove(target);
            if (copy.Returns && copy.SourceSlot is { } source && values.TryGetValue(source, out var returned)
                && !TypeConstraintShape.Same(method.ReturnType, returned.Type))
                values.Remove(source);
            CheckWidth(copy.Destination, copy.Size);
            CheckWidth(copy.SourceSlot, copy.Size);
        }

        var storageTypes = new Dictionary<int, TypeKey>();
        foreach (var (id, value) in values.ToArray())
        {
            var held = ManagedArrayType.KeyOf(value.Type);
            if (held is { } erased && SharedStorageFacts.Marker(erased)
                && copies.Exists(c => c.SourceSlot == id && c.Returns))
                held = SharedReturnSolver.DeclaredStorage(method, fields);
            var sized = widths.TryGetValue(id, out var width)
                && FgsProtocolLifter.SizeToken(width, assignments, sizeOffset) is { } token
                ? BoxingFacts.TypeOf(token) : null;
            if (held is { } type && sized is { } sizeType && !SharedStorageFacts.Same(type, sizeType, null))
                values.Remove(id);
            else if ((held ?? (value.Type is TypeConstraint.Unknown ? sized : null)) is { } proven)
                storageTypes.Add(id, proven);
        }

        void CheckWidth(int? slot, SemanticExpression size)
        {
            if (slot is { } id && !widths.TryAdd(id, size)
                && !SemanticDefinitions.StructurallyEqual(widths[id], size))
                values.Remove(id);
        }
        // 只给每处用法都认得的块开局部：地址被当成值存进内存（多半是调用的栈上实参区：UniTask 的 GetAwaiter<T1, …> 把十几块的地址存进出参区
        // 交给 WhenAll），或者改写之后块指针还留在别处（经它读字段的 `块.Item1`），那边读的还是这块栈，往局部里的赋值没人读、被当死代码删掉，
        // 数据流就断了。改写一遍、查出这样的块、去掉它们的局部再来。
        while (values.Count > 0)
        {
            DecompilerCancellation.Current.ThrowIfCancellationRequested();
            var (rewritten, folded, homes) = Fold(method, values, calls, copies, slotLocals, assignments, storageTypes, returnOnly);
            var leaked = LeakedSlots(method, rewritten, values.Keys, slotLocals, assignments);
            var candidate = SemanticReachability.KeepReachable(method, rewritten);
            var ids = homes.Values.Select(home => home.Id).ToHashSet();
            var unassigned = SemanticDefUse.ReadBeforeDefinition(candidate, ids);
            unassigned.UnionWith(DefiniteAssignment.UnassignedReads(candidate, ids));
            foreach (var (slot, home) in homes)
            {
                if (unassigned.Contains(home.Id))
                {
                    leaked.Add(slot);
                }
            }

            if (leaked.Count == 0)
            {
                if (!returnOnly && copies.Any(copy => copy.Returns && copy.SourceSlot is { } id && homes.ContainsKey(id))
                    && candidate.Blocks.SelectMany(b => b.Statements).Any(s => s is SemanticStatement.Return { Value: null }))
                    return new(method, 0);
                var guarded = SemanticDefUse.Guard(method, candidate, "JointSharedSlot");
                if (returnOnly && !ReferenceEquals(guarded, method))
                {
                    guarded = ReturnAdjacentValues(guarded, ids);
                }
                return ReferenceEquals(guarded, method) || folded == 0
                    ? new(method, 0)
                    : new(guarded, returnOnly ? copies.Count(copy => copy.Returns && copy.SourceSlot is { } src && homes.ContainsKey(src)) : folded);
            }

            var previous = values.Count;
            foreach (var slot in leaked) values.Remove(slot);
            if (values.Count == previous) break;
        }

        return (method, 0);
    }

    private static SemanticMethod ReturnAdjacentValues(SemanticMethod method, HashSet<int> homes)
    {
        var counts = method.Blocks.SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>()
            .Where(local => homes.Contains(local.Id)).CountBy(local => local.Id).ToDictionary();
        var updated = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements is [..,
                SemanticStatement.Assign { Target: SemanticExpression.Local local } assign,
                SemanticStatement.Return { Value: SemanticExpression.Local returned } ret]
                && local.Id == returned.Id && counts.GetValueOrDefault(local.Id) == 2)
            {
                updated[block.Id] = block with
                {
                    Statements = block.Statements[..^2].Add(new SemanticStatement.Return(assign.Value, ret.Evidence.Union(assign.Evidence)))
                };
            }
        }

        return updated.Count > 0 ? SemanticReachability.KeepReachable(method, updated) : method;
    }

    private static (Dictionary<int, SemanticBlock> Rewritten, int Folded, Dictionary<int, SemanticExpression.Local> Homes) Fold(
        SemanticMethod method,
        Dictionary<int, SemanticExpression> values,
        List<OpenCall> calls,
        List<SlotCopy> copies,
        HashSet<int> slotLocals,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<int, TypeKey> storageTypes,
        bool returnOnly)
    {
        var phis = returnOnly ? new Dictionary<int, int>() : CollectValuePhis(method, assignments, slotLocals, values);
        var nextLocal = NextLocalId(method);
        var homes = new Dictionary<int, SemanticExpression.Local>();
        foreach (var slot in values.Keys)
        {
            var value = values[slot];
            // 不起名字：`t<块号>` 这种临时名一旦写进去，发射时就照它印（`T t1057 = awaiter.GetResult()`），按来源起名（result）的机会就没了。
            homes[slot] = new SemanticExpression.Local(
                nextLocal++,
                null,
                value.Type,
                value.Evidence);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (TryCopy(copies, block.Id, index) is { } copy
                    && TrySlotValue(copy.SourceSlot ?? -1, copy.Source, homes, phis)
                        is { } copied)
                {
                    if (copy.Returns && copy.SourceSlot is { } returned && homes.TryGetValue(returned, out var result))
                    {
                        statements.Add(new SemanticStatement.Return(result, statement.Evidence));
                        folded++;
                        changed = true;
                        break;
                    }

                    if (copy.Destination is { } dest && homes.TryGetValue(dest, out var destHome))
                    {
                        statements.Add(new SemanticStatement.Assign(
                            destHome,
                            copy.Clears ? new SemanticExpression.RuntimeIntrinsic("Default", [], destHome.Type, statement.Evidence) : copied,
                            statement.Evidence));
                        folded++;
                        changed = true;
                        continue;
                    }

                    statements.Add(statement);
                    continue;
                }

                if (TryOpenCall(calls, block.Id, index) is { } open
                    && open.Slot is { } written
                    && homes.TryGetValue(written, out var callHome))
                {
                    statements.Add(new SemanticStatement.Assign(
                        callHome,
                        open.Call with { StructureReturn = null },
                        statement.Evidence));
                    folded++;
                    changed = true;
                    continue;
                }

                if (IsValuePhiAssign(statement, phis))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                if (statement is SemanticStatement.ConditionalBranch branch
                    && TryValueTypeSelectJoin(method, branch, phis) is { } join)
                {
                    statements.Add(new SemanticStatement.Branch(join, statement.Evidence));
                    folded++;
                    changed = true;
                    continue;
                }

                if (returnOnly)
                {
                    statements.Add(statement);
                    continue;
                }

                var replaced = ReplaceSlotReads(
                    statement,
                    slotLocals,
                    homes,
                    phis,
                    storageTypes,
                    assignments);
                if (!ReferenceEquals(replaced, statement))
                {
                    statements.Add(replaced);
                    folded++;
                    changed = true;
                    continue;
                }

                statements.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return (rewritten, folded, homes);
    }

    /// <summary>
    /// 改写之后块指针还出现在别处的块：除了块地址自己的定义（以及以它为基址的下一块 alloca），任何还提到它的语句都说明这块栈仍被直接读写。
    /// </summary>
    private static HashSet<int> LeakedSlots(
        SemanticMethod method,
        Dictionary<int, SemanticBlock> rewritten,
        IEnumerable<int> homed,
        HashSet<int> slotLocals,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var watched = homed.ToHashSet();
        var leaked = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in rewritten.GetValueOrDefault(block.Id, block).Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                    && assignments.ContainsKey(target.Id)
                    && (slotLocals.Contains(target.Id)
                        || value is SemanticExpression.Local && TrySlot(target, assignments, slotLocals, out _)))
                {
                    continue;
                }

                foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
                {
                    if (TrySlot(local, assignments, slotLocals, out var slot) && watched.Contains(slot))
                    {
                        leaked.Add(slot);
                    }
                }
            }
        }

        return leaked;
    }

    private sealed record OpenCall(
        int BlockId,
        int Index,
        SemanticExpression.Call Call,
        int? Slot);

    private sealed record SlotCopy(
        int BlockId,
        int Index,
        int? Destination,
        SemanticExpression Source,
        int? SourceSlot,
        SemanticExpression Size,
        bool Returns,
        bool Clears);

    private static HashSet<int> CollectSlotLocals(
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        HashSet<int> sizeLocals,
        HashSet<int> alignedLocals,
        long sizeOffset) =>
        assignments.Where(pair => IsSlotAddress(pair.Value, assignments, sizeLocals, alignedLocals, sizeOffset))
            .Select(pair => pair.Key).ToHashSet();

    private static List<OpenCall> CollectOpenCalls(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        HashSet<int> slotLocals,
        bool returnOnly)
    {
        var calls = new List<OpenCall>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (TryCall(block.Statements[index]) is not { } call
                    || (!returnOnly && !IsOpenGenericReturn(call))
                    || block.Statements[index] is not SemanticStatement.Expression)
                {
                    continue;
                }

                int? slot = null;
                if (call.StructureReturn is { } structure
                    && TrySlot(structure, assignments, slotLocals, out var written))
                {
                    slot = written;
                }

                calls.Add(new OpenCall(block.Id, index, call, slot));
            }
        }

        return calls;
    }

    private static List<SlotCopy> CollectCopies(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        HashSet<int> slotLocals,
        HashSet<int> sizeLocals,
        long sizeOffset,
        IInstanceFieldLookup? fields)
    {
        var copies = new List<SlotCopy>();
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var assigned = method.Blocks.SelectMany(b => b.Statements).OfType<SemanticStatement.Assign>()
            .Select(a => a.Target).OfType<SemanticExpression.Local>().Select(l => l.Id).ToHashSet();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (!TryTransfer(statement, out var dest, out var source, out var size, out var clears))
                {
                    continue;
                }

                int? destSlot = TrySlot(dest, assignments, slotLocals, out var destId) ? destId : null;
                int? sourceSlot = TrySlot(source, assignments, slotLocals, out var sourceId) ? sourceId : null;
                if (destSlot is null && sourceSlot is null)
                {
                    continue;
                }

                var returns = sourceSlot is not null
                    && SharedReturnSolver.IsSharedReturn(dest, assignments)
                    && SharedReturnSolver.EndsWithVoidReturn(block, index, blocks);
                if (returns
                    ? SharedReturnSolver.IsWholeWidth(method, size, assignments, fields, sizeOffset)
                        || method.ReturnType is TypeConstraint.Unknown && size is SemanticExpression.Local id && !assigned.Contains(id.Id)
                    : IsSizeOperand(size, assignments, sizeLocals, sizeOffset))
                {
                    var width = SemanticDefinitions.Deref(size, assignments);
                    var visited = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
                    while (width is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" } extend
                           && visited.Add(width))
                        width = SemanticDefinitions.Deref(extend.Operand, assignments);
                    copies.Add(new SlotCopy(block.Id, index, destSlot, source, sourceSlot, width, returns, clears));
                }
            }
        }

        return copies;
    }

    // 缺失显式隐藏结果地址时，只使用所有路径都保证发生的首次读取。
    // 从已证明的读逆传，未读即退出、遇到新调用或自循环的路径无法自行产生证明。
    private static void PairCallsToSlots(
        SemanticMethod method,
        List<OpenCall> calls,
        List<SlotCopy> copies,
        HashSet<int> slotLocals,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (!calls.Exists(c => c.Slot is null && c.Call.StructureReturn is null)) return;
        var cfg = SemanticCfg.Build(method);
        if (cfg.HasUnresolvedIndirectBranch) return;

        var firstRead = new Dictionary<int, int>();
        var pending = new Queue<int>();
        var remaining = new Dictionary<int, int>();
        foreach (var block in cfg.Blocks.Values)
        {
            if (HasBoundary(block, 0, out var read))
            {
                if (read is { } slot) Prove(block.Id, slot);
            }
            else
                remaining.Add(block.Id, cfg.SuccessorsOf(block.Id).Length);
        }

        while (pending.TryDequeue(out var blockId))
        {
            DecompilerCancellation.Current.ThrowIfCancellationRequested();
            foreach (var pred in cfg.PredecessorsOf(blockId))
                if (remaining.ContainsKey(pred) && --remaining[pred] == 0 && CommonSuccessorRead(pred) is { } slot)
                    Prove(pred, slot);
        }

        // 先收集所有写址，避免让语句或块的枚举顺序决定哪次调用占用同一个槽。
        var writers = new Dictionary<int, List<(int Block, int Index)>>();
        var proposals = new Dictionary<int, int>();
        foreach (var copy in copies)
            if (copy.Destination is { } dest) RecordWrite(dest, copy.BlockId, copy.Index);
        for (var i = 0; i < calls.Count; i++)
        {
            var call = calls[i];
            if (call.Slot is { } written)
                RecordWrite(written, call.BlockId, call.Index);
            else if (call.Call.StructureReturn is null)
            {
                if (!HasBoundary(cfg.Blocks[call.BlockId], call.Index + 1, out var read))
                    read = CommonSuccessorRead(call.BlockId);
                if (read is not { } slot) continue;
                proposals.Add(i, slot);
                RecordWrite(slot, call.BlockId, call.Index);
            }
        }
        foreach (var (i, slot) in proposals)
        {
            var call = calls[i];
            if (!writers[slot].Exists(w => cfg.CanReachStatementAfter(w.Block, w.Index, call.BlockId, call.Index)))
                calls[i] = call with { Slot = slot };
        }

        void Prove(int id, int slot)
        {
            firstRead.Add(id, slot);
            pending.Enqueue(id);
        }

        void RecordWrite(int slot, int block, int index)
        {
            if (!writers.TryGetValue(slot, out var sites)) writers[slot] = sites = [];
            sites.Add((block, index));
        }

        int? CommonSuccessorRead(int id)
        {
            int? common = null;
            foreach (var successor in cfg.SuccessorsOf(id))
            {
                if (!firstRead.TryGetValue(successor, out var slot) || common is { } previous && previous != slot)
                    return null;
                common = slot;
            }
            return common;
        }

        bool HasBoundary(SemanticBlock block, int start, out int? read)
        {
            read = null;
            if (!block.ExceptionSuccessors.IsDefaultOrEmpty) return true;
            for (var i = start; i < block.Statements.Length; i++)
            {
                var statement = block.Statements[i];
                if (TryTransfer(statement, out _, out var source, out _, out _))
                {
                    if (TrySlot(source, assignments, slotLocals, out var from)) read = from;
                    return true;
                }
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
                {
                    if (slotLocals.Contains(local.Id)) return true;
                    if (TrySlotRead(value, assignments, slotLocals, out var slot)
                        || TrySlot(value, assignments, slotLocals, out slot))
                    {
                        read = slot;
                        return true;
                    }
                }
                if (statement is SemanticStatement.Return or SemanticStatement.Throw or SemanticStatement.StoreIntrinsic
                    || SemanticExpressionWalk.All(statement).Any(e => e is SemanticExpression.Call or SemanticExpression.NewObject
                        || e is SemanticExpression.RuntimeIntrinsic { StructureReturn: not null })) return true;
            }
            return false;
        }
    }

    private static Dictionary<int, SemanticExpression> BindSlotValues(
        List<OpenCall> calls,
        List<SlotCopy> copies,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var values = new Dictionary<int, SemanticExpression>();
        foreach (var call in calls)
        {
            if (call.Slot is { } slot)
            {
                values[slot] = call.Call with { StructureReturn = null };
            }
        }

        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var copy in copies)
            {
                if (copy.Clears || copy.Destination is not { } dest || values.ContainsKey(dest))
                {
                    continue;
                }

                if (copy.SourceSlot is { } source && values.TryGetValue(source, out var bound))
                {
                    values[dest] = bound;
                    changed = true;
                    continue;
                }

                if (copy.SourceSlot is null)
                {
                    values[dest] = Unwrap(copy.Source, assignments);
                    changed = true;
                }
            }
        }

        return values;
    }

    private static Dictionary<int, int> CollectValuePhis(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        HashSet<int> slotLocals,
        Dictionary<int, SemanticExpression> values)
    {
        var writes = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            if (!writes.TryGetValue(local.Id, out var list))
            {
                list = [];
                writes[local.Id] = list;
            }

            list.Add(assign.Value);
        }

        var phis = new Dictionary<int, int>();
        foreach (var (id, defs) in writes)
        {
            if (slotLocals.Contains(id))
            {
                continue;
            }

            int? slot = null;
            var matches = true;
            foreach (var def in defs)
            {
                if (!TrySlotRead(def, assignments, slotLocals, out var read)
                    && !TrySlot(def, assignments, slotLocals, out read))
                {
                    matches = false;
                    break;
                }

                if (slot is { } current && current != read)
                {
                    matches = false;
                    break;
                }

                slot = read;
            }

            if (matches && slot is { } bound && values.ContainsKey(bound) && defs.Count >= 1)
            {
                phis[id] = bound;
            }
        }

        return phis;
    }

    private static SemanticStatement ReplaceSlotReads(
        SemanticStatement statement,
        HashSet<int> slotLocals,
        Dictionary<int, SemanticExpression.Local> homes,
        Dictionary<int, int> phis,
        IReadOnlyDictionary<int, TypeKey> storageTypes,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        SemanticExpressionRewrite.Statement(
            statement,
            expression =>
            {
                if (expression is SemanticExpression.Local local
                    && phis.TryGetValue(local.Id, out var phiSlot)
                    && homes.TryGetValue(phiSlot, out var phiHome))
                {
                    return phiHome;
                }

                if (TrySlotRead(expression, assignments, slotLocals, out var slot)
                    && homes.TryGetValue(slot, out var home))
                {
                    return home;
                }

                if (TryBoxedSlot(expression, assignments, slotLocals, storageTypes, out var boxed)
                    && homes.TryGetValue(boxed, out var boxedHome))
                {
                    return boxedHome;
                }

                return expression;
            });

    private static bool TryBoxedSlot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        HashSet<int> slotLocals,
        IReadOnlyDictionary<int, TypeKey> storageTypes,
        out int slot)
    {
        slot = 0;
        // Matching storage says nothing about the effects of a constructor.
        return expression is SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" or "box" } box
            && BoxingFacts.HasTwoOperands(box)
            && FgsProtocolLifter.TryTypeToken(box.Arguments[0], assignments) is { } token
            && BoxingFacts.TypeOf(token) is { } requested
            && TrySlot(box.Arguments[1], assignments, slotLocals, out slot)
            && storageTypes.TryGetValue(slot, out var held)
            && SharedStorageFacts.Same(held, requested, null);
    }

    // Only expression statements discard the result. Assignments may store the
    // returned pointer and the target expression may itself be observable.
    internal static bool TryTransfer(
        SemanticStatement statement,
        out SemanticExpression destination,
        out SemanticExpression source,
        out SemanticExpression size,
        out bool clears)
    {
        destination = source = size = default!;
        clears = false;
        if (statement is not SemanticStatement.Expression { Value: var value }) return false;
        ImmutableArray<SemanticExpression> arguments;
        switch (value)
        {
            case SemanticExpression.RuntimeIntrinsic
                { Name: "call.memcpy" or "memcpy" or "call.memset" or "memset", Arguments.Length: 3 } intrinsic
                when FgsProtocolLifter.IsPlain(intrinsic.DirectCallSite is null
                    ? intrinsic : intrinsic with { DirectCallSite = null }):
                clears = intrinsic.Name is "call.memset" or "memset";
                arguments = intrinsic.Arguments;
                break;
            case SemanticExpression.Call
                {
                    Method: { Name: "CopyBlockUnaligned" or "InitBlockUnaligned",
                        DeclaringType: { Namespace: "System.Runtime.CompilerServices", Name: "Unsafe" } } key,
                    Receiver: null, StructureReturn: null, HiddenMethodInfo: null, RuntimeMethodStackOffset: null,
                    Arguments.Length: 3, Dispatch: CallDispatch.Direct
                } call:
                clears = key.Name == "InitBlockUnaligned";
                arguments = call.Arguments;
                break;
            default:
                return false;
        }
        if (clears && (!SemanticConstants.TryInt64(arguments[1], out var fill) || fill != 0)) return false;
        destination = arguments[0];
        source = arguments[1];
        size = arguments[2];
        return true;
    }

    private static int? TryValueTypeSelectJoin(
        SemanticMethod method,
        SemanticStatement.ConditionalBranch branch,
        Dictionary<int, int> phis)
    {
        if (phis.Count == 0 || SemanticExpressionWalk.Evaluated(branch.Condition).Any(node =>
                node is SemanticExpression.Call or SemanticExpression.Field or SemanticExpression.ArrayElement
                || EvaluationEffects.IsObservable(node)
                || node is SemanticExpression.RuntimeIntrinsic intrinsic
                    && (!FgsProtocolLifter.IsPlain(intrinsic) || FrameByteIntervals.IsVolatileOrAcquireLoad(intrinsic))))
        {
            return null;
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        if (!ArmIsOnlyValuePhis(blocks, branch.TrueBlock, phis, out var trueJoin)
            || !ArmIsOnlyValuePhis(blocks, branch.FalseBlock, phis, out var falseJoin)
            || trueJoin != falseJoin)
        {
            return null;
        }

        return trueJoin;
    }

    private static bool ArmIsOnlyValuePhis(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int entry,
        Dictionary<int, int> phis,
        out int join)
    {
        join = SemanticReachability.Converge(blocks, entry);
        var current = entry;
        var seen = new HashSet<int>();
        while (seen.Add(current) && current != join)
        {
            if (!blocks.TryGetValue(current, out var block))
            {
                return false;
            }

            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Branch)
                {
                    continue;
                }

                if (!IsValuePhiAssign(statement, phis))
                {
                    return false;
                }
            }

            var successors = SemanticReachability.StatementSuccessors(block).ToArray();
            if (successors.Length != 1)
            {
                return false;
            }

            current = successors[0];
        }

        return current == join;
    }

    private static bool IsValuePhiAssign(SemanticStatement statement, Dictionary<int, int> phis) =>
        statement is SemanticStatement.Assign { Target: SemanticExpression.Local local }
        && phis.ContainsKey(local.Id);

    private static SemanticExpression? TrySlotValue(
        int sourceSlot,
        SemanticExpression source,
        Dictionary<int, SemanticExpression.Local> homes,
        Dictionary<int, int> phis)
    {
        if (sourceSlot >= 0 && homes.TryGetValue(sourceSlot, out var home))
        {
            return home;
        }

        if (source is SemanticExpression.Local local && phis.TryGetValue(local.Id, out var phi)
            && homes.TryGetValue(phi, out var phiHome))
        {
            return phiHome;
        }

        return sourceSlot >= 0 ? null : source;
    }

    private static SlotCopy? TryCopy(List<SlotCopy> copies, int blockId, int index)
    {
        foreach (var copy in copies)
        {
            if (copy.BlockId == blockId && copy.Index == index)
            {
                return copy;
            }
        }

        return null;
    }

    private static OpenCall? TryOpenCall(List<OpenCall> calls, int blockId, int index)
    {
        foreach (var call in calls)
        {
            if (call.BlockId == blockId && call.Index == index)
            {
                return call;
            }
        }

        return null;
    }

    private static bool IsConstantStackAlloca(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = expression;
        var sawSubtract = false;
        var visited = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        while (visited.Add(current))
        {
            switch (current)
            {
                case SemanticExpression.Binary { Operator: "-", Left: var left, Right: var right }
                    when SemanticConstants.TryInt64(right, out var amount) && amount > 0:
                    sawSubtract = true;
                    current = left;
                    continue;
                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.subtract", Arguments: [var left, var right] }
                    when SemanticConstants.TryInt64(right, out var amount) && amount > 0:
                    sawSubtract = true;
                    current = left;
                    continue;
                case SemanticExpression.Local local:
                    if (local.PreferredName is "sp" or "wsp")
                    {
                        return sawSubtract;
                    }

                    if (assignments.TryGetValue(local.Id, out var defined))
                    {
                        current = defined;
                        continue;
                    }

                    return false;
                default:
                    return false;
            }
        }

        return false;
    }

    private static bool IsSizeOf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        long sizeOffset)
    {
        if (FgsProtocolLifter.SizeToken(expression, assignments, sizeOffset) is not null) return true;
        return sizeOffset > 0 && Unwrap(expression, assignments) is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: 2, AccessWidth: 0 or 4
            } load
            && FgsProtocolLifter.IsPlain(load)
            && !FrameByteIntervals.IsVolatileOrAcquireLoad(load)
            && IsTypeInfo(load.Arguments[0], assignments)
            && SemanticConstants.TryInt64(load.Arguments[1], out var offset)
            && offset == sizeOffset;
    }

    private static bool IsAlignedSize(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        HashSet<int> sizeLocals,
        long sizeOffset)
    {
        var current = Unwrap(expression, assignments);
        return current is SemanticExpression.Binary { Operator: "&" } mask
            && (IsAlignmentMaskOperand(mask.Right)
                && IsSizePlusPadding(mask.Left, assignments, sizeLocals, sizeOffset)
                || IsAlignmentMaskOperand(mask.Left)
                && IsSizePlusPadding(mask.Right, assignments, sizeLocals, sizeOffset));
    }

    private static bool IsAlignmentMaskOperand(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var bits) && IsAlignmentMask(bits);

    private static bool IsSizePlusPadding(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        HashSet<int> sizeLocals,
        long sizeOffset)
    {
        var current = Unwrap(expression, assignments);
        return IsSizeOperand(current, assignments, sizeLocals, sizeOffset)
            || current is SemanticExpression.Binary { Operator: "+" } add
                && (IsSizeOperand(add.Left, assignments, sizeLocals, sizeOffset)
                    && SemanticConstants.TryInt64(add.Right, out var pad)
                    && pad is 7 or 15
                    || IsSizeOperand(add.Right, assignments, sizeLocals, sizeOffset)
                    && SemanticConstants.TryInt64(add.Left, out var leftPad)
                    && leftPad is 7 or 15);
    }

    private static bool IsAlignmentMask(long mask) =>
        mask != 0 && (mask & 0xF) == 0;

    private static bool IsSlotAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        HashSet<int> sizeLocals,
        HashSet<int> alignedLocals,
        long sizeOffset)
    {
        // 不要顺着局部往下剥。valuetype 选择的一边就是「槽地址本身」，
        // 剥开以后会把 φ 局部误收成新开的栈槽，后面就认不出这次选择了。
        if (expression is SemanticExpression.Local)
        {
            return false;
        }

        var current = Unwrap(expression, assignments);
        var visited = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        while (visited.Add(current))
        {
            if (current is not SemanticExpression.Binary { Operator: "-" } subtract)
            {
                return false;
            }

            if (IsSizeOrAligned(subtract.Right, assignments, sizeLocals, alignedLocals, sizeOffset))
            {
                return true;
            }

            // `fp - (align(size) + 16)`
            if (subtract.Right is SemanticExpression.Binary { Operator: "+" } add
                && (IsSizeOrAligned(add.Left, assignments, sizeLocals, alignedLocals, sizeOffset)
                    && IsFramePad(add.Right)
                    || IsSizeOrAligned(add.Right, assignments, sizeLocals, alignedLocals, sizeOffset)
                        && IsFramePad(add.Left)))
            {
                return true;
            }

            // store_writeback 会连着扣 64 / 16：`(fp - 64) - 16 - align(size)`。
            if (!IsFramePad(subtract.Right))
            {
                return false;
            }

            current = Unwrap(subtract.Left, assignments);
        }

        return false;
    }

    private static bool IsFramePad(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var pad) && pad is 8 or 16 or 32 or 64;

    private static bool IsSizeOrAligned(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        HashSet<int> sizeLocals,
        HashSet<int> alignedLocals,
        long sizeOffset) =>
        IsSizeOperand(expression, assignments, sizeLocals, sizeOffset)
        || IsSizeOperand(expression, assignments, alignedLocals, sizeOffset)
        || IsAlignedSize(expression, assignments, sizeLocals, sizeOffset);

    private static bool IsSizeOperand(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        HashSet<int> sizeLocals,
        long sizeOffset)
    {
        var current = expression;
        var visited = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        while (visited.Add(current))
        {
            if (current is SemanticExpression.Unary
                {
                    Operator: "cast" or "zero_extend" or "sign_extend", Type: TypeConstraint.Integer { Width: >= 32 }
                } unary)
            {
                current = unary.Operand;
                continue;
            }

            if (current is SemanticExpression.Local local)
            {
                if (sizeLocals.Contains(local.Id))
                {
                    return true;
                }

                if (assignments.TryGetValue(local.Id, out var definition)
                    && definition is SemanticExpression.Local or SemanticExpression.Unary
                    {
                        Operator: "cast" or "zero_extend" or "sign_extend", Type: TypeConstraint.Integer { Width: >= 32 }
                    })
                {
                    current = definition;
                    continue;
                }
            }

            return IsSizeOf(current, assignments, sizeOffset);
        }

        return false;
    }

    private static bool TrySlot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        HashSet<int> slotLocals,
        out int slot)
    {
        slot = 0;
        var current = expression;
        var visited = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        while (visited.Add(current))
        {
            if (current is SemanticExpression.Unary
                {
                    Operator: "cast" or "zero_extend" or "sign_extend", Type: TypeConstraint.Integer { Width: >= 32 }
                } unary)
            {
                current = unary.Operand;
                continue;
            }

            if (current is SemanticExpression.Local local)
            {
                if (slotLocals.Contains(local.Id))
                {
                    slot = local.Id;
                    return true;
                }

                if (assignments.TryGetValue(local.Id, out var definition)
                    && definition is SemanticExpression.Local or SemanticExpression.Unary
                    {
                        Operator: "cast" or "zero_extend" or "sign_extend", Type: TypeConstraint.Integer { Width: >= 32 }
                    })
                {
                    current = definition;
                    continue;
                }
            }

            return false;
        }

        return false;
    }

    private static bool TrySlotRead(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        HashSet<int> slotLocals,
        out int slot)
    {
        slot = 0;
        var current = Unwrap(expression, assignments);
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: { Length: 1 or 2 } loadArgs
            } load
            && FgsProtocolLifter.IsPlain(load)
            && !FrameByteIntervals.IsVolatileOrAcquireLoad(load)
            && (loadArgs.Length == 1
                || (SemanticConstants.TryInt64(loadArgs[1], out var zeroOffset) && zeroOffset == 0)))
        {
            return TrySlot(loadArgs[0], assignments, slotLocals, out slot);
        }

        return false;
    }

    private static SemanticExpression.Call? TryCall(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Expression { Value: SemanticExpression.Call call } => call,
            SemanticStatement.Assign { Value: SemanticExpression.Call call } => call,
            SemanticStatement.Return { Value: SemanticExpression.Call call } => call,
            _ => null
        };

    private static bool IsOpenSharedMethod(SemanticMethod method) =>
        FullySharedGenericAbi.IsFullySharedGeneric(method)
        || method.Method.GenericArity > 0
        || IsGenericDeclaringType(method.Method.DeclaringType);

    /// <summary>
    /// 实例方法挂在泛型类型上时，codegen 同样走 <c>method-&gt;klass-&gt;rgctx_data</c>
    /// 和 <c>il2cpp_codegen_sizeof</c>。方法自己的 GenericArity 经常是 0。
    /// </summary>
    private static bool IsGenericDeclaringType(TypeKey type) =>
        type.IsConstructed
        || FullySharedGenericAbi.IsFullySharedGenericType(type)
        || type.Name.Contains('`', StringComparison.Ordinal)
        || type.Name.Contains('<', StringComparison.Ordinal) && type.Name.EndsWith('>');

    private static bool IsOpenGenericReturn(SemanticExpression.Call call)
    {
        if (IsItemGetter(call) && IsGenericCallSite(call))
        {
            return true;
        }

        if (call.Method is { } key && FullySharedGenericAbi.IsFullySharedGenericMethod(key))
        {
            return true;
        }

        return call.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } type } =>
                SharedGenericUseFolding.IsTypeParameter(type)
                || FullySharedGenericAbi.IsFullySharedGenericType(type),
            TypeConstraint.ManagedValue { Type: { } type } =>
                SharedGenericUseFolding.IsTypeParameter(type)
                || FullySharedGenericAbi.IsFullySharedGenericType(type),
            _ => false
        };
    }

    private static bool IsGenericCallSite(SemanticExpression.Call call) =>
        call.StructureReturn is not null
        || call.Method is { DeclaringType: var decl } && IsGenericDeclaringType(decl)
        || call.Receiver?.Type is TypeConstraint.ManagedReference { Type: { } rec } && IsGenericDeclaringType(rec)
        || call.Receiver?.Type is TypeConstraint.ManagedValue { Type: var valRec } && IsGenericDeclaringType(valRec);

    private static bool IsItemGetter(SemanticExpression.Call call)
    {
        if (call.Method?.Name is "get_Item" or "Item")
        {
            return true;
        }

        var display = call.DisplayName;
        return display is "get_Item" or "Item"
            || display.EndsWith(".get_Item", StringComparison.Ordinal)
            || display.EndsWith(".Item", StringComparison.Ordinal);
    }

    private static bool IsTypeInfo(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        if (IsNamedTypeUsage(current) || IsMethodInfo(current))
        {
            return true;
        }

        // sizeof / alloca 的 klass 经常是
        // method->klass->rgctx_data 的 ldp 高半，还没收成 typeof。
        var visited = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        while (visited.Add(current))
        {
            if (current is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound" or "load.compound_part",
                    Arguments.Length: 1 or 2
                } load || !FgsProtocolLifter.IsPlain(load) || FrameByteIntervals.IsVolatileOrAcquireLoad(load)
                || load.Arguments.Length == 2 && !SemanticConstants.TryInt64(load.Arguments[1], out _))
            {
                return IsNamedTypeUsage(current) || IsMethodInfo(current);
            }

            current = Unwrap(load.Arguments[0], assignments);
            if (IsNamedTypeUsage(current) || IsMethodInfo(current))
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsNamedTypeUsage(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Arguments.IsEmpty: true } intrinsic
        && FgsProtocolLifter.IsPlain(intrinsic)
        && (intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
            || intrinsic.Name.StartsWith("typeof:", StringComparison.Ordinal)
            || FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                intrinsic.Name,
                out _,
                out _));

    private static bool IsMethodInfo(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Arguments.IsEmpty: true } intrinsic
        && FgsProtocolLifter.IsPlain(intrinsic)
        && (intrinsic.Name.StartsWith("runtime.methodinfo", StringComparison.Ordinal)
            || intrinsic.Name.StartsWith("metadata.method:", StringComparison.Ordinal));

    private static SemanticExpression Unwrap(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        SemanticDefinitions.Deref(expression, assignments);

    private static int NextLocalId(SemanticMethod method)
    {
        var max = -1;
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Local local)
            {
                max = Math.Max(max, local.Id);
            }
        }

        return max + 1;
    }

    }

    internal static class SharedReturnSolver
    {
    public static (SemanticMethod Method, int Folded) Apply(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var slots = SharedSlotSolver.ApplyReturns(method, lookup);
        var candidate = MaterializeValueReturnBuffer(slots.Method, lookup);
        var guarded = candidate is null ? slots.Method
            : SemanticDefUse.Guard(slots.Method, candidate, "JointSharedReturn");
        if (slots.Folded > 0 && guarded.Blocks.SelectMany(b => b.Statements)
            .Any(s => s is SemanticStatement.Return { Value: null })) return new(method, 0);
        return new(guarded, slots.Folded + (ReferenceEquals(guarded, slots.Method) ? 0 : 1));
    }

    private static TypeKey? ReturnKey(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedValue { Type: var key } when key is not { Namespace: "System", Name: "Void" } => key,
        TypeConstraint.Enum e => e.Type,
        TypeConstraint.ManagedReference { Type: { } key } when FullySharedGenericAbi.IsOpenSharedReturn(type) => key,
        _ => null
    };

    private static int? ValueWidth(SemanticMethod method, IInstanceFieldLookup? lookup) =>
        method.ReturnType switch
        {
            TypeConstraint.ManagedValue value => lookup?.UnboxedInstanceSize(value.Type, method.Method.DeclaringType),
            TypeConstraint.Enum { Underlying.Width: 8 or 16 or 32 or 64 } e => e.Underlying.Width / 8,
            _ => null
        };

    internal static TypeKey? DeclaredStorage(SemanticMethod method, IInstanceFieldLookup? fields)
    {
        var result = ReturnKey(method.ReturnType);
        return result is { } key && SharedStorageFacts.Marker(key)
            ? (fields as IMethodReturnTypeLookup)?.DeclaredReturnParameter(method.Method) : result;
    }

    internal static bool IsWholeWidth(SemanticMethod method, SemanticExpression size,
        IReadOnlyDictionary<int, SemanticExpression> definitions, IInstanceFieldLookup? fields, long sizeOffset)
    {
        if (SemanticConstants.TryInt64(SemanticDefinitions.Deref(size, definitions), out var bytes))
            return bytes > 0 && bytes == ValueWidth(method, fields);
        var token = FgsProtocolLifter.SizeToken(size, definitions, sizeOffset);
        if (token is null || DeclaredStorage(method, fields) is not { } expected
            || !FactDbVirtualDispatchResolver.TryParseTypeUsageName(token.Name, out var assembly, out var name))
            return false;
        return name == expected.FullName
            && (assembly.Length == 0 || TypeKey.SameAssemblyOrCoreLib(expected.Assembly, assembly))
            && (token.Type switch
            {
                TypeConstraint.ManagedValue v => v.Type.Equals(expected),
                TypeConstraint.ManagedReference { Type: { } r } => r.Equals(expected),
                _ => true
            });
    }

    internal static bool IsSharedReturn(SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        SemanticDefinitions.Deref(expression, assignments) is SemanticExpression.RuntimeIntrinsic
            { Name: "runtime.shared_return", Arguments.IsEmpty: true } marker && FgsProtocolLifter.IsPlain(marker);

    private static SemanticMethod? MaterializeValueReturnBuffer(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        if (ReturnKey(method.ReturnType) is null || !method.Blocks.SelectMany(b => b.Statements)
            .SelectMany(SemanticExpressionWalk.All).Any(e => e is SemanticExpression.RuntimeIntrinsic { Name: "runtime.shared_return" }))
            return null;

        var cfg = SemanticCfg.Build(method);
        if (cfg.HasUnresolvedIndirectBranch || !cfg.Blocks.ContainsKey(method.EntryBlockId)) return null;
        var definitions = SemanticDefinitions.Collect(method);
        foreach (var id in DefinitionCoverage.Uncovered(method)) definitions.Remove(id);
        bool Buffer(SemanticExpression node) => IsSharedReturn(node, definitions);
        bool UsesBuffer(SemanticExpression node) => SemanticExpressionWalk.All(node).Any(Buffer);

        var width = ValueWidth(method, lookup);
        var sizeOffset = (lookup as IStaticFieldLookup)?.ClassStackSlotSizeDisplacement ?? -1;
        // An open T has one indivisible unit. Only a typed whole-value write can establish it.
        var full = new FrameByteInterval(0, width is > 0 ? width.Value : 1);
        var writes = new Dictionary<(int Block, int Index), FrameByteInterval>();
        var returned = new HashSet<int>();
        var aliases = new HashSet<(int Block, int Index)>();
        var hasStores = false;
        var hasReturn = false;
        var result = new SemanticExpression.Local(NextLocalId(method), "retVal", method.ReturnType, EvidenceSet.Empty);
        var updated = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            for (var i = 0; i < statements.Count; i++)
            {
                var statement = statements[i];
                if (statement is SemanticStatement.Return { Value: null } ret)
                {
                    hasReturn = true;
                    statements[i] = new SemanticStatement.Return(result, ret.Evidence);
                    continue;
                }
                if (!SemanticExpressionWalk.All(statement).Any(Buffer)) continue;

                var site = (block.Id, i);
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } alias
                    && Buffer(target) && Buffer(alias.Value))
                {
                    aliases.Add(site);
                    continue;
                }

                if (statement is SemanticStatement.StoreIntrinsic store && width is > 0
                    && TryStore(store, width.Value, Buffer, out var interval))
                {
                    writes[site] = interval;
                    hasStores = true;
                    statements[i] = SemanticExpressionMap.Map(statement, e => Buffer(e) ? result : e);
                    continue;
                }

                SemanticExpression value;
                if (statement is SemanticStatement.Expression { Value: SemanticExpression.Call { StructureReturn: { } sr } call }
                    && Buffer(sr) && TypeConstraintShape.Same(method.ReturnType, call.Type))
                {
                    value = call with { StructureReturn = null };
                    if (UsesBuffer(value)) return null;
                }
                else if (SharedSlotSolver.TryTransfer(statement, out var dest, out var source, out var size, out var clears)
                    && Buffer(dest) && !UsesBuffer(source) && !UsesBuffer(size)
                    && IsWholeWidth(method, size, definitions, lookup, sizeOffset))
                {
                    if (clears)
                        value = new SemanticExpression.RuntimeIntrinsic("Default", [], method.ReturnType, statement.Evidence);
                    else
                    {
                        if (source is not (SemanticExpression.Local or SemanticExpression.Parameter)
                            || !TypeConstraintShape.Same(source.Type, method.ReturnType)) return null;
                        if (source is SemanticExpression.Local local) returned.Add(local.Id);
                        value = source;
                    }
                }
                else return null;
                writes[site] = full;
                statements[i] = new SemanticStatement.Assign(result, value, statement.Evidence);
            }
            updated[block.Id] = block with { Statements = statements.ToImmutable() };
        }

        if (writes.Count == 0 || !hasReturn || !CompleteOnEveryReturn(cfg, writes, full)) return null;

        if (returned.Count > 0)
        {
            // A pending structure result denotes memory, not a managed local. A
            // branch that skipped its writer cannot be repaired by a default.
            var pending = method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All)
                .Select(e => e switch
                {
                    SemanticExpression.Call call => call.StructureReturn,
                    SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.StructureReturn,
                    _ => null
                }).OfType<SemanticExpression>();
            foreach (var address in pending)
            {
                if (address is SemanticExpression.Local local && returned.Contains(local.Id)) return null;
                var root = SemanticDefinitions.Deref(address, definitions);
                if (root is SemanticExpression.Local baseLocal && returned.Contains(baseLocal.Id)
                    || returned.Any(id => definitions.TryGetValue(id, out var def)
                        && SemanticDefinitions.StructurallyEqual(root, SemanticDefinitions.Deref(def, definitions))))
                    return null;
            }
            if (DefiniteAssignment.UnassignedReads(method, returned).Count != 0
                || SemanticDefUse.ReadBeforeDefinition(method, returned).Count != 0)
                return null;
        }

        foreach (var block in method.Blocks)
        {
            var statements = updated[block.Id].Statements;
            var folded = ImmutableArray.CreateBuilder<SemanticStatement>();
            // Only fieldwise construction needs an addressable value upfront.
            // CompleteOnEveryReturn has already proved that no byte is supplied by this initializer.
            if (hasStores && block.Id == method.EntryBlockId)
                folded.Add(new SemanticStatement.Assign(result,
                    new SemanticExpression.RuntimeIntrinsic("Default", [], result.Type, result.Evidence), result.Evidence));
            for (var i = 0; i < statements.Length; ++i)
            {
                if (aliases.Contains((block.Id, i))) continue;
                if (writes.ContainsKey((block.Id, i)) && statements[i] is SemanticStatement.Assign a
                    && EndsWithVoidReturn(block, i, cfg.Blocks))
                {
                    folded.Add(new SemanticStatement.Return(a.Value, a.Evidence.Union(block.Statements[i + 1].Evidence)));
                    break;
                }
                folded.Add(statements[i]);
            }
            updated[block.Id] = block with { Statements = folded.ToImmutable() };
        }
        return SemanticReachability.KeepReachable(method, updated);
    }

    private static bool TryStore(SemanticStatement.StoreIntrinsic store, int width,
        Func<SemanticExpression, bool> buffer, out FrameByteInterval interval)
    {
        interval = default;
        if (store.Name is not ("store.unknown" or "store.compound")
            || FrameByteIntervals.ExactStoreWidth(store) is not { } bytes || bytes > width)
            return false;
        var count = FrameByteIntervals.ValueOperandCount(store);
        var args = store.Arguments;
        if (count <= 0 || args.Length - count is not (1 or 2)
            || store.ValueCount != 0 && count != store.ValueCount
            || store.Name == "store.unknown" && count != 1 || bytes % count != 0
            || args.Take(count).SelectMany(SemanticExpressionWalk.All).Any(buffer))
            return false;
        var address = args[count];
        var offset = 0L;
        if (args.Length - count == 2 && !SemanticConstants.TryInt64(args[^1], out offset)) return false;
        if (address is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var root, var delta] } add)
        {
            if (!FgsProtocolLifter.IsPlain(add) || !SemanticConstants.TryInt64(delta, out var extra)
                || extra < 0 || extra > width || offset < 0 || offset > width) return false;
            address = root;
            offset += extra;
        }
        if (!buffer(address) || offset < 0 || offset > width - bytes) return false;
        interval = new(offset, offset + bytes);
        return true;
    }

    // A partition boundary is needed only where a write starts or ends. A
    // missing interval flows over every normal edge, and before all writes on
    // an exceptional edge. Each (block, interval) pair is visited at most once.
    private static bool CompleteOnEveryReturn(SemanticCfg cfg,
        Dictionary<(int Block, int Index), FrameByteInterval> writes, FrameByteInterval full)
    {
        var starts = writes.Values.SelectMany(w => new[] { w.Start, w.End }).Append(full.Start)
            .Where(offset => offset < full.End).Distinct();
        var seen = new HashSet<(int Block, long Offset)>();
        var pending = new Queue<(int Block, long Offset)>();
        foreach (var start in starts) pending.Enqueue((cfg.EntryBlockId, start));
        while (pending.TryDequeue(out var site))
        {
            if (!seen.Add(site)) continue;
            DecompilerCancellation.Current.ThrowIfCancellationRequested();
            var block = cfg.Blocks[site.Block];
            foreach (var handler in block.ExceptionSuccessors)
                if (cfg.Blocks.ContainsKey(handler)) pending.Enqueue((handler, site.Offset));
            var covered = false;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                if (writes.TryGetValue((site.Block, i), out var write) && write.ContainsOffset(site.Offset))
                {
                    covered = true;
                    break;
                }
                if (block.Statements[i] is SemanticStatement.Return { Value: null }) return false;
            }
            if (!covered)
                foreach (var successor in cfg.SuccessorsOf(site.Block, includeExceptions: false))
                    pending.Enqueue((successor, site.Offset));
        }
        return true;
    }

    internal static bool EndsWithVoidReturn(SemanticBlock block, int index, IReadOnlyDictionary<int, SemanticBlock> blocks) =>
        block.ExceptionSuccessors.IsDefaultOrEmpty
        && index == block.Statements.Length - 2
        && ReturnsNothingNext(block.Statements[index + 1], blocks);

    private static bool ReturnsNothingNext(SemanticStatement next, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var visited = new HashSet<int>();
        while (next is SemanticStatement.Branch branch
            && visited.Add(branch.TargetBlock)
            && blocks.TryGetValue(branch.TargetBlock, out var tail)
            && tail.ExceptionSuccessors.IsDefaultOrEmpty
            && tail.Statements is [var continuation])
        {
            next = continuation;
        }

        return next is SemanticStatement.Return { Value: null };
    }

    private static int NextLocalId(SemanticMethod method)
    {
        var max = -1;
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Local local)
            {
                max = Math.Max(max, local.Id);
            }
        }

        return max + 1;
    }

    }
}
