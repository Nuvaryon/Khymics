using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public readonly record struct SharedGenericSlotFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 完整泛型共享给开放 <c>T</c> 开栈的那一套：
/// <c>size = klass-&gt;stack_slot_size</c>（<c>il2cpp_codegen_sizeof</c>，
/// 2022+ 才有这个域）、<c>alloca(align(size))</c>、
/// <c>memcpy</c> / <c>memset</c>，以及
/// <c>(int32)klass-&gt;byval_arg.valuetype &lt; 0 ? slot : *slot</c>。
///
/// 位移全部来自画像，不是写死的 252 / 40。2020/2021 没有
/// <c>stack_slot_size</c> 时整趟不做——那两代的 252 是
/// <c>actual_size</c>，套上去会把别的字段收错。
///
/// 源码里没有这次按字节搬，就是 <c>T tmp = a; a = b; b = tmp</c>。
/// </summary>
public static class SharedGenericSlotFolding
{
    public static SharedGenericSlotFoldingResult Apply(
        SemanticMethod method,
        IStaticFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        var sizeOffset = lookup?.ClassStackSlotSizeDisplacement is { } stackSlot && stackSlot > 0
            ? stackSlot
            : lookup?.ClassInstanceSizeDisplacement is { } instSize && instSize > 0 && IsOpenSharedMethod(method)
                ? instSize
                : -1L;
        if (sizeOffset <= 0 && !IsOpenSharedMethod(method))
        {
            return new SharedGenericSlotFoldingResult(method, 0);
        }

        var assignments = SemanticDefinitions.Collect(method);
        var sizeLocals = sizeOffset > 0
            ? CollectSizeLocals(method, assignments, sizeOffset)
            : new HashSet<int>();
        if (sizeLocals.Count == 0 && !IsOpenSharedMethod(method))
        {
            return new SharedGenericSlotFoldingResult(method, 0);
        }
        var alignedLocals = sizeOffset > 0
            ? CollectAlignedLocals(method, assignments, sizeLocals, sizeOffset)
            : new HashSet<int>();
        var slotLocals = sizeOffset > 0
            ? CollectSlotLocals(
                method,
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

        if (slotLocals.Count == 0)
        {
            return new SharedGenericSlotFoldingResult(method, 0);
        }

        var calls = CollectOpenCalls(method, assignments, slotLocals);
        var copies = CollectCopies(method, assignments, slotLocals, sizeLocals, sizeOffset);
        if (calls.Count == 0 && copies.Count == 0)
        {
            return new SharedGenericSlotFoldingResult(method, 0);
        }

        PairCallsToSlots(method, calls, slotLocals);
        var values = BindSlotValues(calls, copies, assignments);
        // 只给每处用法都认得的块开局部：地址被当成值存进内存（多半是调用的栈上实参区：UniTask 的 GetAwaiter<T1, …> 把十几块的地址存进出参区
        // 交给 WhenAll），或者改写之后块指针还留在别处（经它读字段的 `块.Item1`），那边读的还是这块栈，往局部里的赋值没人读、被当死代码删掉，
        // 数据流就断了。改写一遍、查出这样的块、去掉它们的局部再来。
        var excluded = new HashSet<int>();
        for (var round = 0; round < 8; round++)
        {
            foreach (var slot in excluded)
            {
                values.Remove(slot);
            }

            if (values.Count == 0)
            {
                return new SharedGenericSlotFoldingResult(method, 0);
            }

            var (rewritten, folded) = Fold(method, values, calls, copies, slotLocals, sizeLocals, sizeOffset, assignments);
            var leaked = LeakedSlots(method, rewritten, values.Keys, slotLocals);
            if (leaked.Count == 0)
            {
                return folded == 0
                    ? new SharedGenericSlotFoldingResult(method, 0)
                    : new SharedGenericSlotFoldingResult(
                        SemanticReachability.KeepReachable(method, rewritten),
                        folded);
            }

            excluded.UnionWith(leaked);
        }

        return new SharedGenericSlotFoldingResult(method, 0);
    }

    private static (Dictionary<int, SemanticBlock> Rewritten, int Folded) Fold(
        SemanticMethod method,
        Dictionary<int, SemanticExpression> values,
        List<OpenCall> calls,
        List<SlotCopy> copies,
        HashSet<int> slotLocals,
        HashSet<int> sizeLocals,
        long sizeOffset,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var phis = CollectValuePhis(method, assignments, slotLocals, values);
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
                if (IsSlotInit(statement, assignments, slotLocals, sizeLocals, sizeOffset))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                if (TryCopy(copies, block.Id, index) is { } copy
                    && TrySlotValue(copy.SourceSlot ?? -1, copy.Source, values, homes, phis)
                        is { } copied)
                {
                    if (copy.Destination is { } dest && homes.TryGetValue(dest, out var destHome))
                    {
                        statements.Add(new SemanticStatement.Assign(
                            destHome,
                            copied,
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

                var replaced = ReplaceSlotReads(
                    statement,
                    slotLocals,
                    homes,
                    phis,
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

        return (rewritten, folded);
    }

    /// <summary>
    /// 改写之后块指针还出现在别处的块：除了块地址自己的定义（以及以它为基址的下一块 alloca），任何还提到它的语句都说明这块栈仍被直接读写。
    /// </summary>
    private static HashSet<int> LeakedSlots(
        SemanticMethod method,
        Dictionary<int, SemanticBlock> rewritten,
        IEnumerable<int> homed,
        HashSet<int> slotLocals)
    {
        var watched = homed.ToHashSet();
        var leaked = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in rewritten.GetValueOrDefault(block.Id, block).Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && slotLocals.Contains(target.Id))
                {
                    continue;
                }

                foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
                {
                    if (watched.Contains(local.Id))
                    {
                        leaked.Add(local.Id);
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
        int? SourceSlot);

    private static HashSet<int> CollectSizeLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        long sizeOffset)
    {
        var locals = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: { } value
                }
                && IsSizeOf(value, assignments, sizeOffset))
            {
                locals.Add(local.Id);
            }
        }

        return locals;
    }

    private static HashSet<int> CollectAlignedLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        HashSet<int> sizeLocals,
        long sizeOffset)
    {
        var locals = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: { } value
                }
                && IsAlignedSize(value, assignments, sizeLocals, sizeOffset))
            {
                locals.Add(local.Id);
            }
        }

        return locals;
    }

    private static HashSet<int> CollectSlotLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        HashSet<int> sizeLocals,
        HashSet<int> alignedLocals,
        long sizeOffset)
    {
        var slots = new HashSet<int>();
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: { } value
                    }
                    || slots.Contains(local.Id)
                    || !IsSlotAddress(value, assignments, sizeLocals, alignedLocals, sizeOffset))
                {
                    continue;
                }

                slots.Add(local.Id);
                changed = true;
            }
        }

        return slots;
    }

    private static List<OpenCall> CollectOpenCalls(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        HashSet<int> slotLocals)
    {
        var calls = new List<OpenCall>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (TryCall(block.Statements[index]) is not { } call
                    || !IsOpenGenericReturn(call))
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
        long sizeOffset)
    {
        var copies = new List<SlotCopy>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (!TryMemcpy(block.Statements[index], out var dest, out var source, out var size)
                    || !IsSizeOperand(size, assignments, sizeLocals, sizeOffset))
                {
                    continue;
                }

                int? destSlot = TrySlot(dest, assignments, slotLocals, out var destId) ? destId : null;
                int? sourceSlot = TrySlot(source, assignments, slotLocals, out var sourceId) ? sourceId : null;
                if (destSlot is null && sourceSlot is null)
                {
                    continue;
                }

                copies.Add(new SlotCopy(block.Id, index, destSlot, source, sourceSlot));
            }
        }

        return copies;
    }

    private static void PairCallsToSlots(
        SemanticMethod method,
        List<OpenCall> calls,
        HashSet<int> slotLocals)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        for (var index = 0; index < calls.Count; index++)
        {
            var call = calls[index];
            if (call.Slot is not null)
            {
                continue;
            }

            if (TryNearestSlotRead(method, blocks, call, calls, slotLocals) is { } slot)
            {
                calls[index] = call with { Slot = slot };
            }
        }
    }

    private static int? TryNearestSlotRead(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        OpenCall call,
        List<OpenCall> calls,
        HashSet<int> slotLocals)
    {
        var assignments = SemanticDefinitions.Collect(method);
        var pending = new Queue<(int BlockId, int Index)>();
        var seen = new HashSet<(int BlockId, int Index)>();
        var matchedSlots = new HashSet<int>();
        var writtenSlots = new HashSet<int>();
        EnqueueAfter(call.BlockId, call.Index);
        while (pending.Count > 0)
        {
            var (blockId, index) = pending.Dequeue();
            if (!seen.Add((blockId, index)) || !blocks.TryGetValue(blockId, out var block))
            {
                continue;
            }

            if (index >= block.Statements.Length)
            {
                foreach (var successor in block.Statements.LastOrDefault() switch
                {
                    SemanticStatement.Branch branch => [branch.TargetBlock],
                    SemanticStatement.ConditionalBranch branch => new[] { branch.TrueBlock, branch.FalseBlock },
                    _ => []
                })
                {
                    Enqueue(successor, 0);
                }

                continue;
            }

            if (calls.Exists(other =>
                    other.BlockId == blockId
                    && other.Index == index
                    && !ReferenceEquals(other.Call, call.Call)))
            {
                continue;
            }

            var statement = block.Statements[index];
            if (TryMemcpy(statement, out var dst, out var source, out _))
            {
                if (TrySlot(source, assignments, slotLocals, out var from) && !writtenSlots.Contains(from))
                {
                    matchedSlots.Add(from);
                    continue;
                }

                if (TrySlot(dst, assignments, slotLocals, out var writtenDst))
                {
                    writtenSlots.Add(writtenDst);
                }
            }

            if (statement is SemanticStatement.Assign { Value: { } value }
                && (TrySlotRead(value, assignments, slotLocals, out var read)
                    || TrySlot(value, assignments, slotLocals, out read))
                && !writtenSlots.Contains(read))
            {
                matchedSlots.Add(read);
                continue;
            }

            Enqueue(blockId, index + 1);
        }

        // 只有在所有可达后继路径上唯一汇合到同一个未被改写的槽位时才认；多分支遇到不同槽位绝不猜。
        return matchedSlots.Count == 1 ? matchedSlots.First() : null;

        void EnqueueAfter(int blockId, int index) => Enqueue(blockId, index + 1);

        void Enqueue(int blockId, int index)
        {
            if (seen.Contains((blockId, index)))
            {
                return;
            }

            pending.Enqueue((blockId, index));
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
                if (copy.Destination is not { } dest || values.ContainsKey(dest))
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

                if (IsBufferCtor(expression, assignments, slotLocals, homes, out var constructed)
                    && homes.TryGetValue(constructed, out var ctorHome))
                {
                    return ctorHome;
                }

                return expression;
            });

    private static bool IsBufferCtor(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        HashSet<int> slotLocals,
        Dictionary<int, SemanticExpression.Local> homes,
        out int slot)
    {
        slot = 0;
        switch (expression)
        {
            // 绝不可抹除真实的用户/BCL 单参构造（如 `new Box<T>(item)`、`new Nullable<T>(item)`）：
            // 仅当被构造类型本身是开放类型形参/FGS 占位或与槽位主值完全同型（ABI 复制包装）时才剥离。
            case SemanticExpression.NewObject { Arguments.Length: 1 } created
                when TrySlot(created.Arguments[0], assignments, slotLocals, out var candidateSlot)
                    && homes.TryGetValue(candidateSlot, out var home)
                    && IsSameOrBufferWrapperType(created.ObjectType, home.Type):
                slot = candidateSlot;
                return true;
            case SemanticExpression.Call { DisplayName: ".ctor", Arguments.Length: 1 } ctor
                when TrySlot(ctor.Arguments[0], assignments, slotLocals, out var ctorSlot)
                    && homes.TryGetValue(ctorSlot, out var ctorHome)
                    && ctor.Method is { DeclaringType: var declaring }
                    && IsSameOrBufferWrapperType(declaring, ctorHome.Type):
                slot = ctorSlot;
                return true;
            case SemanticExpression.Call { Receiver: { } receiver, Arguments.Length: 0 } instance
                when instance.DisplayName is ".ctor" or "ctor"
                    && TrySlot(receiver, assignments, slotLocals, out var instSlot)
                    && homes.TryGetValue(instSlot, out var instHome)
                    && (instance.Method is not { DeclaringType: var instDecl }
                        || IsSameOrBufferWrapperType(instDecl, instHome.Type)):
                slot = instSlot;
                return true;
            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "box",
                    Arguments.Length: >= 2
                } box
                when box.Operation is RuntimeOperation.Box
                    || IsTypeInfo(box.Arguments[0], assignments):
                return TrySlot(box.Arguments[1], assignments, slotLocals, out slot);
            default:
                return false;
        }
    }

    private static bool IsSameOrBufferWrapperType(TypeKey constructedType, TypeConstraint homeType)
    {
        if (SharedGenericUseFolding.IsTypeParameter(constructedType)
            || FullySharedGenericAbi.IsFullySharedGenericType(constructedType))
        {
            return true;
        }

        var homeKey = homeType switch
        {
            TypeConstraint.ManagedReference { Type: { } r } => r,
            TypeConstraint.ManagedValue { Type: var v } => v,
            TypeConstraint.Enum { Type: var e } => e,
            _ => (TypeKey?)null
        };
        return homeKey is { } expected
            && !string.IsNullOrEmpty(expected.Name)
            && constructedType.Equals(expected);
    }

    private static bool IsSlotInit(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        HashSet<int> slotLocals,
        HashSet<int> sizeLocals,
        long sizeOffset)
    {
        var value = statement switch
        {
            SemanticStatement.Expression { Value: { } expression } => expression,
            SemanticStatement.Assign { Value: { } assigned } => assigned,
            _ => null
        };
        return value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.memset" or "memset",
                Arguments.Length: >= 3
            } memset
            && TrySlot(memset.Arguments[0], assignments, slotLocals, out _)
            && IsSizeOperand(memset.Arguments[2], assignments, sizeLocals, sizeOffset);
    }

    private static int? TryValueTypeSelectJoin(
        SemanticMethod method,
        SemanticStatement.ConditionalBranch branch,
        Dictionary<int, int> phis)
    {
        if (phis.Count == 0)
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
        Dictionary<int, SemanticExpression> values,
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

        if (sourceSlot >= 0 && values.TryGetValue(sourceSlot, out var bound))
        {
            return bound;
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
        for (var depth = 0; depth < 8; depth++)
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
        var current = Unwrap(expression, assignments);
        return current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 2
            } load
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
        for (var depth = 0; depth < 8; depth++)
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
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is SemanticExpression.Local local)
            {
                if (sizeLocals.Contains(local.Id))
                {
                    return true;
                }

                if (assignments.TryGetValue(local.Id, out var definition)
                    && definition is SemanticExpression.Local)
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
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is SemanticExpression.Local local)
            {
                if (slotLocals.Contains(local.Id))
                {
                    slot = local.Id;
                    return true;
                }

                if (assignments.TryGetValue(local.Id, out var definition)
                    && definition is SemanticExpression.Local)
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
            }
            && (loadArgs.Length == 1
                || (SemanticConstants.TryInt64(loadArgs[1], out var zeroOffset) && zeroOffset == 0)))
        {
            return TrySlot(loadArgs[0], assignments, slotLocals, out slot);
        }

        return false;
    }

    private static bool TryMemcpy(
        SemanticStatement statement,
        out SemanticExpression destination,
        out SemanticExpression source,
        out SemanticExpression size)
    {
        destination = default!;
        source = default!;
        size = default!;
        var value = statement switch
        {
            SemanticStatement.Expression { Value: { } expression } => expression,
            SemanticStatement.Assign { Value: { } assigned } => assigned,
            _ => null
        };
        if (value is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.memcpy" or "memcpy",
                Arguments.Length: >= 3
            } memcpy)
        {
            return false;
        }

        destination = memcpy.Arguments[0];
        source = memcpy.Arguments[1];
        size = memcpy.Arguments[2];
        return true;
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
        FullySharedGenericAbi.IsFullySharedGenericMethod(method.Method)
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
        for (var depth = 0; depth < 10; depth++)
        {
            if (current is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound" or "load.compound_part",
                    Arguments.Length: >= 1
                } load)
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
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && (intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
            || intrinsic.Name.StartsWith("typeof:", StringComparison.Ordinal)
            || FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                intrinsic.Name,
                out _,
                out _));

    private static bool IsMethodInfo(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && (intrinsic.Name.StartsWith("runtime.methodinfo", StringComparison.Ordinal)
            || intrinsic.Name.StartsWith("metadata.method:", StringComparison.Ordinal));

    private static SemanticExpression Unwrap(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.Local local
                && assignments.TryGetValue(local.Id, out var definition))
            {
                current = definition;
                continue;
            }

            return current;
        }

        return current;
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
