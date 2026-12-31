using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record StackValueTypeCtorFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把栈上值类型的 <c>.ctor</c> 收成 <c>new T(args)</c>。
///
/// 引用类型走 <see cref="AllocationCtorFolding"/>（<c>object_new</c> + 构造）。
/// 值类型没有那次分配：地址是 <c>sp+N</c>，随后
/// <c>call.unknown(&amp;slot, args, metadata.method:T::.ctor)</c>，再
/// <c>load.compound(sp, N)</c> 读回来。源码就是一次构造。
///
/// 共享泛型常把 this 写成 0，结果落在返回寄存器：
/// <c>x0 = call.unknown(0, runtime.methodinfo, args)</c> 再
/// <c>this.field = x0</c>。T 从字段的值类型上收回来，不能靠 Unknown 的临时局部。
/// </summary>
public static class StackValueTypeCtorFolding
{
    public static StackValueTypeCtorFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var assignedTimes = AssignmentCounts(method);
        var (useCounts, targetOrAddressLocals) = LocalUseSummary(method);
        var cfg = SemanticCfg.Build(method);
        var blocksById = method.Blocks.ToDictionary(b => b.Id);
        var sharedSlots = SharedSlots(method, definitions, lookup);
        var slots = new Dictionary<(int Local, long Offset), SemanticExpression.Local>();
        // 构造之后整颗写回了帧格的槽（地址交出去了）：帧上那格从此有这颗值，比它窄的读留给帧变量恢复按字节认（见 ReplaceSlotUses）。
        var writtenBack = new HashSet<(int Local, long Offset)>();
        var replacements = new Dictionary<int, SemanticExpression>();
        var rewritten = new Dictionary<int, SemanticBlock>();
        var nextLocal = NextLocalId(method);
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            for (var stmtIndex = 0; stmtIndex < block.Statements.Length; stmtIndex++)
            {
                var statement = block.Statements[stmtIndex];
                if (TryFoldCtor(
                        statement,
                        method,
                        definitions,
                        ref nextLocal,
                        out var local,
                        out var slot))
                {
                    var arguments = PeelLeadingAggregate(
                        CtorArguments(statement, definitions),
                        lookup);
                    var constructed = WithArguments(
                        local.Type is TypeConstraint.ManagedValue { Type: { } key }
                            ? key
                            : new TypeKey("", "", "ValueType"),
                        arguments);
                    var typed = local with
                    {
                        Type = new TypeConstraint.ManagedValue(constructed, statement.Evidence)
                    };
                    var created = new SemanticExpression.NewObject(
                        constructed,
                        arguments,
                        typed.Type,
                        statement.Evidence,
                        CtorParameterTypes(statement, arguments.Length));
                    if (statement is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local existing
                        } assigned)
                    {
                        // 整方法替换只在唯一一次定义、至多一处只读使用、且在构造点与使用点之间参数稳定时成立；
                        // 否则保留 `existing = new T(...)` 赋值，避免复制带副作用实参、改写赋值目标或跨修改点移动求值。
                        if (CanInlineSingleUseLocal(block, stmtIndex, existing.Id, created, assignedTimes, useCounts, targetOrAddressLocals, cfg, blocksById))
                        {
                            replacements[existing.Id] = created;
                        }
                        else
                        {
                            statements.Add(assigned with { Value = created });
                        }
                    }
                    else if (statement is SemanticStatement.Return returned)
                    {
                        statements.Add(returned with { Value = created });
                    }
                    else if (slot.Local < 0 && statement is SemanticStatement.Assign assign)
                    {
                        statements.Add(assign with { Value = created });
                    }
                    else if (sharedSlots.Contains(slot)
                        && TryCtorCall(statement, method, out var thisPointer, out _, out _)
                        && FrameBase(thisPointer, slot.Local, definitions) is { } frameBase)
                    {
                        // 同一个栈槽被构造了不止一次（两条分支各 new 一次栈临时）：不做「槽 → 一个局部」的整方法替换——那张表
                        // 只能记一个局部，这个槽上的每次读都会换成最后那次构造（AdnTokenAdsInfo 的 fs 分支 Cpm 读成了 rv 的金额）。
                        // 这次构造写成局部，再原样写回槽里，读由栈槽前递按到达的那次写接上。
                        statements.Add(new SemanticStatement.Assign(typed, created, statement.Evidence));
                        statements.Add(new SemanticStatement.StoreIntrinsic(
                            "store.compound",
                            [
                                typed,
                                frameBase,
                                new SemanticExpression.Constant(
                                    slot.Offset,
                                    new TypeConstraint.Integer(64, Signedness.Signed, statement.Evidence),
                                    statement.Evidence)
                            ],
                            statement.Evidence)
                        {
                            AccessWidth = lookup?.UnboxedInstanceSize(constructed) ?? 0
                        });
                    }
                    else
                    {
                        slots[slot] = typed;
                        statements.Add(new SemanticStatement.Assign(
                            typed,
                            created,
                            statement.Evidence));
                        // 构造写的是那格栈：按槽读的随后换成这颗局部（ReplaceSlotUses），别的读法（memcpy 的源、取址交出去）读的仍是
                        // 那格，不写回就读到构造之前的内容（g3 SplineParser.CreateClosingPoint：`points.Add(new SplinePoint(points[0]))`，
                        // 拷贝构造的结果没人读、被删，Add 进去的是清零的那格）。那时与共享槽那条路一样整颗写回，交给栈槽前递按到达的写接上。
                        // 地址没交出去时不写：多出来的整颗写会和同一段帧区先后装的别种临时量冲突（g2 GlbBuilder.Build 的 sp+240）。
                        if (TryCtorCall(statement, method, out var ownPointer, out _, out _)
                            && AddressEscapes(method, statement, slot, definitions)
                            && FrameBase(ownPointer, slot.Local, definitions) is { } ownBase)
                        {
                            statements.Add(new SemanticStatement.StoreIntrinsic(
                                "store.compound",
                                [
                                    typed,
                                    ownBase,
                                    new SemanticExpression.Constant(
                                        slot.Offset,
                                        new TypeConstraint.Integer(64, Signedness.Signed, statement.Evidence),
                                        statement.Evidence)
                                ],
                                statement.Evidence)
                            {
                                AccessWidth = lookup?.UnboxedInstanceSize(constructed) ?? 0
                            });
                            writtenBack.Add(slot);
                        }
                    }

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

        SemanticMethod current;
        var uses = 0;
        if (folded == 0)
        {
            current = method;
        }
        else
        {
            var withCtors = rewritten.Count == 0
                ? method
                : SemanticReachability.KeepReachable(method, rewritten);
            if (replacements.Count > 0)
            {
                withCtors = ReplaceLocalUses(withCtors, replacements);
            }

            current = ReplaceSlotTails(ReplaceSlotUses(withCtors, slots, writtenBack, definitions, lookup, out uses), slots, writtenBack, definitions, lookup);
        }

        var peeled = PeelConstructedArguments(current, lookup, out var peeledCount);
        return new StackValueTypeCtorFoldingResult(peeled, folded + uses + peeledCount);
    }

    /// <summary>
    /// 经 <see cref="TrySlot"/> 认出的、不能整方法换成一个局部的栈槽：被构造了不止一次，或构造之外还有非零的写落进这一格
    /// （g2 Extensions.ToBigInteger：<c>sp+16</c> 上构造 <c>new BigInteger(0)</c>，循环里 <c>stp x0, x1, [sp, #16]</c> 把累加结果写回同一格，
    /// 下一轮再读）。这一格上的每次读都换成那次构造，循环就不累加了。
    /// </summary>
    private static HashSet<(int Local, long Offset)> SharedSlots(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup)
    {
        var counts = new Dictionary<(int Local, long Offset), int>();
        var sizes = new Dictionary<(int Local, long Offset), long>();
        var ctorSite = new Dictionary<(int Local, long Offset), (int BlockId, int Index)>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (TryCtorCall(statement, method, out var thisPointer, out var type, out _)
                    && !(TryBareValueSlot(thisPointer, definitions, out _)
                        && SemanticDefinitions.Deref(thisPointer, definitions) is SemanticExpression.Local)
                    && TrySlot(thisPointer, definitions, out var slot))
                {
                    counts[slot] = counts.GetValueOrDefault(slot) + 1;
                    sizes[slot] = Math.Max(sizes.GetValueOrDefault(slot), lookup?.UnboxedInstanceSize(type, method.Method.DeclaringType) ?? 1);
                    ctorSite[slot] = (block.Id, index);
                }
            }
        }

        var shared = counts.Where(pair => pair.Value > 1).Select(pair => pair.Key).ToHashSet();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments: { Length: >= 2 } arguments } store)
                {
                    var hasDisp = arguments.Length >= 3 && SemanticConstants.TryInt64(arguments[^1], out _);
                    var displacement = hasDisp && SemanticConstants.TryInt64(arguments[^1], out var d) ? d : 0L;
                    var addrArg = hasDisp ? arguments[^2] : arguments[^1];
                    var valueArgs = hasDisp ? arguments[..^2] : arguments[..^1];
                    var start = TrySlot(addrArg, definitions, out var addressed)
                        ? (addressed.Local, addressed.Offset + displacement)
                        : TryLocal(addrArg, out var written)
                            ? (written, displacement)
                            : ((int Local, long Offset)?)null;
                    if (start is { } storeStart)
                    {
                        var storeWidth = FrameByteIntervals.ConservativeStoreWidth(store);
                        var isZeroInit = valueArgs.Length > 0 && valueArgs.All(IsZero);
                        foreach (var slot in sizes.Keys)
                        {
                            if (slot.Local != storeStart.Local)
                            {
                                continue;
                            }

                            var overlaps = storeStart.Offset < slot.Offset + sizes[slot]
                                && unchecked(storeStart.Offset + storeWidth) > slot.Offset;
                            if (!overlaps)
                            {
                                continue;
                            }

                            // 全零写由 ReplaceSlotUses / ReplaceSlotTails 按程序顺序统一改写为 `local = default(T)` 或槽内零写；
                            // 仅当零写从槽起点之前跨入并只部分覆盖该槽（或无布局元数据无法验证整槽覆盖）时才算共享冲突。
                            if (isZeroInit && storeStart.Offset >= slot.Offset)
                            {
                                continue;
                            }

                            shared.Add(slot);
                        }
                    }
                }

                // 地址当实参或接收者交给了别的调用（`if (!DateTime.TryParse(s, …, out r)) r = new DateTime(0); return r;` 或 `s.Mutate()`）：
                // 调用也写这一格，读不能都换成那次构造。构造调用自己不算。
                if (TryCtorCall(statement, method, out _, out _, out _))
                {
                    continue;
                }

                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    IEnumerable<SemanticExpression> handed = node switch
                    {
                        SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy", Arguments: [var destination, ..] } => [destination],
                        SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic when name.StartsWith("call.", StringComparison.Ordinal) => intrinsic.Arguments,
                        SemanticExpression.Call { Method.Name: not ".ctor" } call =>
                            call.Arguments
                                .Concat(call.Receiver is { } r ? [r] : [])
                                .Concat(call.StructureReturn is { } b ? [b] : []),
                        SemanticExpression.NewObject created => created.Arguments,
                        SemanticExpression.AddressOf addrOf => [addrOf.Target],
                        _ => []
                    };
                    foreach (var argument in handed)
                    {
                        if (TrySlotAddress(argument, definitions, out var handedSlot)
                            && counts.ContainsKey(handedSlot))
                        {
                            shared.Add(handedSlot);
                        }
                    }
                }
            }
        }

        return shared;
    }

    /// <summary>
    /// 仅匹配栈槽**地址**表达式（<c>sp + offset</c>、<c>ptr.add(sp, offset)</c> 等），不把按值加载的 <c>load.compound(sp, offset)</c> 误判成传地址。
    /// </summary>
    private static bool TrySlotAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out (int Local, long Offset) slot)
    {
        slot = default;
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary)
        {
            if (SemanticConstants.TryInt64(binary.Right, out var rightOff) && TryLocal(binary.Left, out var leftLocal))
            {
                slot = (leftLocal, binary.Operator is "-" or "sub" ? -rightOff : rightOff);
                return true;
            }

            if (binary.Operator is "+" or "add" && SemanticConstants.TryInt64(binary.Left, out var leftOff) && TryLocal(binary.Right, out var rightLocal))
            {
                slot = (rightLocal, leftOff);
                return true;
            }
        }

        if (current is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub", Arguments: [var a, var b] } ptr)
        {
            var negate = ptr.Name is "ptr.subtract" or "arm64.sub";
            if (SemanticConstants.TryInt64(b, out var offB) && TryLocal(a, out var locA))
            {
                slot = (locA, negate ? -offB : offB);
                return true;
            }

            if (!negate && SemanticConstants.TryInt64(a, out var offA) && TryLocal(b, out var locB))
            {
                slot = (locB, offA);
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 构造之外，这一格的地址还被交给调用（<c>call.memcpy</c> 的源、普通调用的实参）：那是按槽读（load）以外的读法，
    /// <see cref="ReplaceSlotUses"/> 换不到。
    /// </summary>
    private static bool AddressEscapes(
        SemanticMethod method,
        SemanticStatement ctor,
        (int Local, long Offset) slot,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (ReferenceEquals(statement, ctor))
            {
                continue;
            }

            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                IEnumerable<SemanticExpression> handed = node switch
                {
                    SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic when name.StartsWith("call.", StringComparison.Ordinal) => intrinsic.Arguments,
                    SemanticExpression.Call call => call.Receiver is { } receiver ? call.Arguments.Add(receiver) : call.Arguments,
                    SemanticExpression.NewObject created => created.Arguments,
                    SemanticExpression.AddressOf addrOf => [addrOf.Target],
                    _ => []
                };
                if (handed.Any(argument => TrySlotAddress(argument, definitions, out var addressed)
                    && addressed == slot))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static (Dictionary<int, int> Uses, HashSet<int> TargetOrAddressLocals) LocalUseSummary(SemanticMethod method)
    {
        var uses = new Dictionary<int, int>();
        var targetOrAddress = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local targetLocal, Value: var value }:
                    CountReads(value, uses, targetOrAddress);
                    break;
                case SemanticStatement.Assign assign:
                    MarkTarget(assign.Target, targetOrAddress);
                    CountReads(assign.Target, uses, targetOrAddress);
                    CountReads(assign.Value, uses, targetOrAddress);
                    break;
                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        CountReads(root, uses, targetOrAddress);
                    }

                    break;
            }
        }

        return (uses, targetOrAddress);

        static void MarkTarget(SemanticExpression target, HashSet<int> set)
        {
            var cur = target;
            while (cur is SemanticExpression.Field { Receiver: { } r })
            {
                cur = r;
            }

            if (cur is SemanticExpression.Local l)
            {
                set.Add(l.Id);
            }
        }

        static void CountReads(SemanticExpression root, Dictionary<int, int> counts, HashSet<int> addrSet)
        {
            foreach (var node in SemanticExpressionWalk.All(root))
            {
                if (node is SemanticExpression.Local local)
                {
                    counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
                }
                else if (node is SemanticExpression.AddressOf { Target: var target })
                {
                    MarkTarget(target, addrSet);
                }
                else if (node is SemanticExpression.Call call)
                {
                    if (call.Receiver is { Type: TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef } recv)
                    {
                        MarkTarget(recv, addrSet);
                    }

                    if (!call.ParameterTypes.IsDefaultOrEmpty)
                    {
                        for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                        {
                            if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                            {
                                MarkTarget(call.Arguments[i], addrSet);
                            }
                        }
                    }
                }
                else if (node is SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: false } created)
                {
                    for (var i = 0; i < created.Arguments.Length && i < created.ParameterTypes.Length; i++)
                    {
                        if (created.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                        {
                            MarkTarget(created.Arguments[i], addrSet);
                        }
                    }
                }
            }
        }
    }

    private static bool CanInlineSingleUseLocal(
        SemanticBlock block,
        int defIndex,
        int localId,
        SemanticExpression.NewObject created,
        Dictionary<int, int> assignedTimes,
        Dictionary<int, int> useCounts,
        HashSet<int> targetOrAddressLocals,
        SemanticCfg cfg,
        Dictionary<int, SemanticBlock> blocksById)
    {
        if (assignedTimes.GetValueOrDefault(localId) != 1
            || useCounts.GetValueOrDefault(localId) != 1
            || targetOrAddressLocals.Contains(localId))
        {
            return false;
        }

        var depLocals = SemanticExpressionWalk.All(created).OfType<SemanticExpression.Local>().Select(l => l.Id).ToHashSet();
        var depParams = SemanticExpressionWalk.All(created).OfType<SemanticExpression.Parameter>().Select(p => p.Index).ToHashSet();
        var readsMemory = SemanticExpressionWalk.All(created).Any(node =>
            node is SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference
                or SemanticExpression.RuntimeIntrinsic { Name: ['l', 'o', 'a', 'd', '.', ..] });
        var ctorObservable = EvaluationEffects.AnyObservable(created);

        var current = block;
        var startIndex = defIndex + 1;
        var visited = new HashSet<int> { block.Id };
        for (var hops = 0; hops < 4; hops++)
        {
            for (var i = startIndex; i < current.Statements.Length; i++)
            {
                var stmt = current.Statements[i];
                if (SemanticExpressionWalk.All(stmt).OfType<SemanticExpression.Local>().Any(l => l.Id == localId))
                {
                    return true;
                }

                if (stmt is SemanticStatement.Branch branch)
                {
                    if (blocksById.TryGetValue(branch.TargetBlock, out var nextBlock)
                        && visited.Add(nextBlock.Id)
                        && current.ExceptionSuccessors.SequenceEqual(nextBlock.ExceptionSuccessors)
                        && cfg.PredecessorsOf(nextBlock.Id, includeExceptions: true).Count() == 1)
                    {
                        current = nextBlock;
                        startIndex = 0;
                        goto NextHop;
                    }

                    return false;
                }

                var stmtWritesMemory = stmt is SemanticStatement.MemoryFence or SemanticStatement.StoreIntrinsic
                    || stmt is SemanticStatement.Assign { Target: not SemanticExpression.Local and not SemanticExpression.Parameter }
                    || stmt is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } }
                    || stmt is SemanticStatement.Assign { Target: SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef } }
                    || SemanticExpressionWalk.Roots(stmt).Any(EvaluationEffects.WritesMemory);
                var stmtObservable = stmtWritesMemory || SemanticExpressionWalk.Roots(stmt).Any(EvaluationEffects.AnyObservable);

                if (ctorObservable && stmtObservable)
                {
                    return false;
                }

                if (readsMemory && stmtWritesMemory)
                {
                    return false;
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local wl } && depLocals.Contains(wl.Id))
                {
                    return false;
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Parameter wp } && depParams.Contains(wp.Index))
                {
                    return false;
                }
            }

            return false;
        NextHop:
            ;
        }

        return false;
    }

    /// <summary>this 指针表达式里的那个帧基址局部（槽的基址）。</summary>
    private static SemanticExpression.Local? FrameBase(
        SemanticExpression thisPointer,
        int baseLocal,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SemanticExpressionWalk.All(SemanticDefinitions.Deref(thisPointer, definitions))
            .OfType<SemanticExpression.Local>()
            .FirstOrDefault(local => local.Id == baseLocal);

    /// <summary>每个局部在方法里被赋值了几次。</summary>
    private static Dictionary<int, int> AssignmentCounts(SemanticMethod method)
    {
        var counts = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local })
            {
                counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
            }
        }

        return counts;
    }

    private static bool TryFoldCtor(
        SemanticStatement statement,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int nextLocal,
        out SemanticExpression.Local local,
        out (int Local, long Offset) slot)
    {
        local = null!;
        slot = default;
        if (!TryCtorCall(statement, method, out var thisPointer, out var type, out var evidence))
        {
            return false;
        }

        if (TryBareValueSlot(thisPointer, definitions, type, out slot, out var existingSlot))
        {
            local = existingSlot with
            {
                Type = new TypeConstraint.ManagedValue(type, evidence)
            };
            return true;
        }

        if (TrySlot(thisPointer, definitions, out slot))
        {
            local = new SemanticExpression.Local(
                nextLocal++,
                null,
                new TypeConstraint.ManagedValue(type, evidence),
                evidence);
            return true;
        }

        // 共享泛型 / 值类型返回：this 是空指针或 default(T)，构造结果在返回寄存器里。
        // libil2cpp 的 valuetype .ctor 第一个参数仍是 T*，codegen 常写成 0。
        if (!IsDefaultLike(thisPointer))
        {
            return false;
        }

        slot = (-1, 0);
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local existing
            })
        {
            local = existing with
            {
                Type = new TypeConstraint.ManagedValue(type, evidence)
            };
            return true;
        }

        local = new SemanticExpression.Local(
            nextLocal++,
            null,
            new TypeConstraint.ManagedValue(type, evidence),
            evidence);
        return true;
    }

    private static bool TryCtorCall(
        SemanticStatement statement,
        SemanticMethod method,
        out SemanticExpression thisPointer,
        out TypeKey type,
        out EvidenceSet evidence)
    {
        thisPointer = null!;
        type = default;
        evidence = EvidenceSet.Empty;
        var value = statement switch
        {
            SemanticStatement.Expression expression => expression.Value,
            SemanticStatement.Assign { Value: var assigned } => assigned,
            SemanticStatement.Return { Value: { } returned } => returned,
            _ => null
        };
        if (value is SemanticExpression.Call named
            && IsCtorName(named.DisplayName ?? named.Method?.Name))
        {
            // 发射层的 CallUnknown(".ctor", slot, arg) 没有 Receiver，this 是第一个实参。
            // Nullable&lt;T&gt;(T) / 值类型槽上的 .ctor 都是这个形。
            var receiver = named.Receiver
                ?? (named.Arguments.Length > 0 ? named.Arguments[0] : null);
            if (receiver is null)
            {
                return false;
            }

            thisPointer = receiver;
            TypeKey? declared = named.Method is { DeclaringType: { Name.Length: > 0 } key }
                ? key
                : null;
            // usage 写明了是哪个实例的构造（MethodSpec：`UniTask<T[]>..ctor`）：造的就是那个实例，方法键上只有定义。
            TypeKey? instance = named.UsageInstance is { DeclaringType: { IsConstructed: true } constructed }
                && declared is { } definition
                && TypeKey.SameDefinition(constructed, definition)
                    ? constructed
                    : null;
            // script.json 那侧的方法键把实参写在名字里（`Nullable<DateTimeOffset>`）：拆成带实参的键，体积按实例布局算（24 字节），
            // 不然按定义算成 16，写回帧格的那条整颗写只写了一半，帧变量恢复不认这格（Newtonsoft JsonWriter.WriteValue 的 Nullable 各臂）。
            type = instance
                ?? TypeKeyOf(receiver.Type)
                ?? declared
                ?? TypeKeyOf(named.Type)
                ?? ValueTypeOfCtorResult(statement, method)
                ?? default;
            if (type.Name is { Length: > 0 })
            {
                type = PrintedGenericTypeKeys.Normalize(type);
            }

            if (type.Name.Length == 0)
            {
                return false;
            }

            evidence = named.Evidence;
            return !IsCtorUsage(receiver, out _) && !IsHiddenMethodInfo(receiver);
        }

        if (value is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "call.indirect",
                Arguments.Length: >= 2
            } call)
        {
            return false;
        }

        SemanticExpression? usage = null;
        foreach (var argument in call.Arguments)
        {
            if (IsCtorUsage(argument, out type))
            {
                usage = argument;
                break;
            }
        }

        if (usage is null)
        {
            if (!IsDefaultLike(call.Arguments[0])
                || !call.Arguments.Any(IsHiddenMethodInfo)
                || ValueTypeOfCtorResult(statement, method) is not { } inferred)
            {
                return false;
            }

            type = inferred;
        }

        thisPointer = call.Arguments[0];
        evidence = call.Evidence;
        return !IsCtorUsage(thisPointer, out _) && !IsHiddenMethodInfo(thisPointer);
    }

    /// <summary>
    /// 没有 <c>metadata.method:T::.ctor</c> 时，T 只能从这次构造写进的值类型上收回来：
    /// 直接赋给字段，或先落到临时局部再赋给字段。
    /// </summary>
    private static TypeKey? ValueTypeOfCtorResult(
        SemanticStatement statement,
        SemanticMethod method)
    {
        if (statement is SemanticStatement.Assign
            {
                Target.Type: TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } assigned }
            })
        {
            return assigned;
        }

        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local
            })
        {
            return ValueTypeFromUses(method, local.Id);
        }

        return null;
    }

    private static TypeKey? ValueTypeFromUses(SemanticMethod method, int localId)
    {
        TypeKey? found = null;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Id: var target }
                } && target == localId)
            {
                continue;
            }

            if (UseType(statement, localId) is not { } used || used.Name.Length == 0)
            {
                continue;
            }

            if (found is { } previous && !TypeKey.SameDefinition(previous, used))
            {
                return null;
            }

            found = used;
        }

        return found;
    }

    private static TypeKey? UseType(SemanticStatement statement, int localId) =>
        statement switch
        {
            SemanticStatement.Assign
            {
                Target.Type: TypeConstraint.ManagedValue { Type: { } type },
                Value: var value
            } when RefersToLocal(value, localId) => type,
            SemanticStatement.Return
            {
                Value: { Type: TypeConstraint.ManagedValue { Type: { } type } } value
            } when RefersToLocal(value, localId) => type,
            _ => null
        };

    private static bool RefersToLocal(SemanticExpression expression, int localId) =>
        expression is SemanticExpression.Local local && local.Id == localId;

    private static ImmutableArray<SemanticExpression> CtorArguments(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var value = statement switch
        {
            SemanticStatement.Expression expression => expression.Value,
            SemanticStatement.Assign { Value: var assigned } => assigned,
            SemanticStatement.Return { Value: { } returned } => returned,
            _ => null
        };
        if (value is SemanticExpression.Call named)
        {
            var start = named.Receiver is null && named.Arguments.Length >= 1 ? 1 : 0;
            return FilterCtorArguments(named.Arguments, start, definitions, dropUnknowns: false);
        }

        if (value is not SemanticExpression.RuntimeIntrinsic { Arguments: { } arguments })
        {
            return [];
        }

        return FilterCtorArguments(arguments, 1, definitions, dropUnknowns: true);
    }

    /// <summary>
    /// 构造调用声明的形参类型：实参还与形参一一对上（过滤、合并之后个数相同）时带到 <c>new T(…)</c> 上。
    /// 发射端按它写实参——<c>new AnimId(AnimGroup.WalkCycle, AnimIndex.Idle)</c>，不是编不过的 <c>new AnimId(1, 3)</c>
    /// （AnimId 另有 (string, string) 的重载，裸整数两个都配不上）。对不上就不带，照旧按实参自己的类型写。
    /// </summary>
    private static ImmutableArray<TypeConstraint> CtorParameterTypes(SemanticStatement statement, int arguments) =>
        statement switch
        {
            SemanticStatement.Expression { Value: SemanticExpression.Call call } => call.ParameterTypes,
            SemanticStatement.Assign { Value: SemanticExpression.Call call } => call.ParameterTypes,
            SemanticStatement.Return { Value: SemanticExpression.Call call } => call.ParameterTypes,
            _ => default
        } is { IsDefaultOrEmpty: false } declared && declared.Length == arguments
            ? declared
            : default;

    private static ImmutableArray<SemanticExpression> FilterCtorArguments(
        ImmutableArray<SemanticExpression> arguments,
        int start,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool dropUnknowns)
    {
        if (arguments.IsDefaultOrEmpty || start >= arguments.Length)
        {
            return [];
        }

        var builder = ImmutableArray.CreateBuilder<SemanticExpression>();
        for (var index = start; index < arguments.Length; index++)
        {
            var argument = arguments[index];
            if (IsCtorUsage(argument, out _)
                || IsMetadataUsage(argument)
                || IsHiddenMethodInfo(argument))
            {
                continue;
            }

            builder.Add(argument);
        }

        // 未解析的 call.unknown 尾部可能残留未使用的 ABI 寄存器占位（Unknown）；仅剥离尾部占位，
        // 绝不从已具名 Call 的实参列表中间删掉 Unknown（否则会令后续实参错位到错误形参）。
        if (dropUnknowns)
        {
            while (builder.Count > 0 && SemanticDefinitions.Deref(builder[^1], definitions) is SemanticExpression.Unknown)
            {
                builder.RemoveAt(builder.Count - 1);
            }
        }

        return builder.ToImmutable();
    }

    /// <summary>
    /// 已经收成 <c>new T(aggregate, aggregate.y, …)</c> 的，字段名可能是后一趟
    /// load 才折出来的。构造折叠自己那趟没剥到，这里再走一遍。
    /// </summary>
    private static SemanticMethod PeelConstructedArguments(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        out int peeled)
    {
        peeled = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                var next = PeelInStatement(statement, lookup, ref peeled);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticStatement PeelInStatement(
        SemanticStatement statement,
        IInstanceFieldLookup? lookup,
        ref int peeled) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = PeelInExpression(assign.Target, lookup, ref peeled),
                Value = PeelInExpression(assign.Value, lookup, ref peeled)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = PeelInExpression(expression.Value, lookup, ref peeled)
            },
            SemanticStatement.Return { Value: { } value } returnStatement =>
                returnStatement with
                {
                    Value = PeelInExpression(value, lookup, ref peeled)
                },
            _ => statement
        };

    private static SemanticExpression PeelInExpression(
        SemanticExpression expression,
        IInstanceFieldLookup? lookup,
        ref int peeled)
    {
        switch (expression)
        {
            case SemanticExpression.NewObject created:
                var arguments = PeelLeadingAggregate(
                    PeelAll(created.Arguments, lookup, ref peeled),
                    lookup);
                if (arguments != created.Arguments)
                {
                    peeled++;
                    return created with { Arguments = arguments };
                }

                return created;
            case SemanticExpression.Call call:
                var callArgs = PeelAll(call.Arguments, lookup, ref peeled);
                var receiver = call.Receiver is { } callReceiver
                    ? PeelInExpression(callReceiver, lookup, ref peeled)
                    : null;
                return callArgs == call.Arguments && ReferenceEquals(receiver, call.Receiver)
                    ? call
                    : call with { Arguments = callArgs, Receiver = receiver };
            case SemanticExpression.Field field when field.Receiver is { } fieldReceiver:
                var nextReceiver = PeelInExpression(fieldReceiver, lookup, ref peeled);
                return ReferenceEquals(nextReceiver, fieldReceiver)
                    ? field
                    : field with { Receiver = nextReceiver };
            default:
                return expression;
        }
    }

    private static ImmutableArray<SemanticExpression> PeelAll(
        ImmutableArray<SemanticExpression> arguments,
        IInstanceFieldLookup? lookup,
        ref int peeled)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = arguments.ToBuilder();
        var changed = false;
        for (var index = 0; index < builder.Count; index++)
        {
            var next = PeelInExpression(builder[index], lookup, ref peeled);
            if (ReferenceEquals(next, builder[index]))
            {
                continue;
            }

            builder[index] = next;
            changed = true;
        }

        return changed ? builder.ToImmutable() : arguments;
    }

    private static ImmutableArray<SemanticExpression> PeelLeadingAggregate(
        ImmutableArray<SemanticExpression> arguments,
        IInstanceFieldLookup? lookup) =>
        HfaValuePacking.PeelLeadingHomogeneousArgument(
            arguments,
            lookup,
            lookup as IValueTypePartLookup);

    private static SemanticMethod ReplaceLocalUses(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> replacements)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    } && replacements.ContainsKey(local.Id))
                {
                    changed = true;
                    continue;
                }

                var next = ReplaceInStatement(statement, replacements);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticStatement ReplaceInStatement(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> replacements) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = ReplaceInExpression(assign.Target, replacements),
                Value = ReplaceInExpression(assign.Value, replacements)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = ReplaceInExpression(expression.Value, replacements)
            },
            SemanticStatement.Return { Value: { } value } returned => returned with
            {
                Value = ReplaceInExpression(value, replacements)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments =
                [
                    .. store.Arguments.Select(item => ReplaceInExpression(item, replacements))
                ]
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = ReplaceInExpression(branch.Condition, replacements)
            },
            _ => statement
        };

    private static SemanticExpression ReplaceInExpression(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> replacements)
    {
        if (expression is SemanticExpression.Local local
            && replacements.TryGetValue(local.Id, out var replacement))
        {
            return replacement;
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? ReplaceInExpression(receiver, replacements)
                    : null,
                Arguments =
                [
                    .. call.Arguments.Select(item => ReplaceInExpression(item, replacements))
                ]
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments =
                [
                    .. intrinsic.Arguments.Select(item => ReplaceInExpression(item, replacements))
                ]
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments =
                [
                    .. created.Arguments.Select(item => ReplaceInExpression(item, replacements))
                ]
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = ReplaceInExpression(binary.Left, replacements),
                Right = ReplaceInExpression(binary.Right, replacements)
            },
            SemanticExpression.Field field => field.Receiver is { } receiver
                ? field with { Receiver = ReplaceInExpression(receiver, replacements) }
                : field,
            _ => expression
        };
    }

    private static bool IsCtorUsage(SemanticExpression expression, out TypeKey type)
    {
        type = default;
        var name = expression switch
        {
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Name,
            SemanticExpression.Call { DisplayName: { } display } => display,
            _ => null
        };
        if (name is null
            || !FactDbVirtualDispatchResolver.TryParseUsageName(
                name,
                out var assembly,
                out var fullName,
                out var methodName)
            || methodName is not (".ctor" or "_ctor"))
        {
            return false;
        }

        if (FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName) is not { } parsed)
        {
            return false;
        }

        type = parsed;
        return true;
    }

    private static TypeKey WithArguments(
        TypeKey type,
        ImmutableArray<SemanticExpression> arguments)
    {
        if (type.IsConstructed || arguments.IsDefaultOrEmpty)
        {
            return type;
        }

        var tick = type.Name.LastIndexOf('`');
        if (tick < 0
            || !int.TryParse(type.Name[(tick + 1)..], out var arity)
            || arity <= 0)
        {
            return type;
        }

        var generic = ImmutableArray.CreateBuilder<TypeKey>(arity);
        foreach (var argument in arguments)
        {
            if (TypeKeyOf(argument.Type) is { } key)
            {
                generic.Add(key);
            }
        }

        return generic.Count == arity
            ? new TypeKey(type.Assembly, type.Namespace, type.Name, generic.ToImmutable())
            : type;
    }

    /// <summary>
    /// 构造出来的值里不在开头的读写：整颗搬运（<c>ldur q0, [sp, #0x18]; ldr x8, [sp, #0x28]</c>）的第二段、后面字段的读写也落在这颗局部上。
    /// 只换开头那段的话，后面那段留成对一格再没人写的栈的读，最后成了 0（g2 MeshWelder：<c>vertexKey.z = 0</c>，字典的键错了）。
    /// 不到一格宽的值同样有后面的字段（<c>int?</c>：<c>ldrb w8, [sp, #0x48]</c> 读 hasValue、<c>ldr w9, [sp, #0x4c]</c> 读 value）。
    /// </summary>
    private static SemanticMethod ReplaceSlotTails(
        SemanticMethod method,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression.Local> slots,
        IReadOnlySet<(int Local, long Offset)> writtenBack,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup)
    {
        var spans = slots
            .Select(entry => (entry.Key.Local, entry.Key.Offset, Value: entry.Value, Size: entry.Value.Type is TypeConstraint.ManagedValue { Type: { } type }
                ? lookup?.UnboxedInstanceSize(type, method.Method.DeclaringType) ?? 0
                : 0))
            .Where(span => span.Size > 1)
            .ToArray();
        if (spans.Length == 0)
        {
            return method;
        }

        (SemanticExpression.Local Value, long Relative)? Within(int root, long at, bool allowStart)
        {
            foreach (var span in spans)
            {
                if (span.Local == root
                    && (allowStart ? at >= span.Offset : at > span.Offset)
                    && at < span.Offset + span.Size
                    && !(at == span.Offset && writtenBack.Contains((span.Local, span.Offset))))
                {
                    return (span.Value, at - span.Offset);
                }
            }

            return null;
        }

        // 槽的地址也可能先拷进别的寄存器再加位移（`x21 = sp + 128; ldur q1, [x21, #0x6c]` 读的是 sp+0xe0 那颗 Keyframe 的后 16 字节）：
        // 沿定义剥到同一个根再比，否则那段读成了一格再没人写的栈，构造写进去的 outTangent / 权重成了 0（g3 RFParticles）。
        // 直接以帧基址读/写槽开头（at == span.Offset）已由 ReplaceSlotUses 处理（或因 writtenBack 刻意保留给帧恢复），不再改写。
        (SemanticExpression.Local Value, long Relative)? Inside(SemanticExpression source, SemanticExpression displacement)
        {
            if (!TryLocal(source, out var root) || !SemanticConstants.TryInt64(displacement, out var at))
            {
                return null;
            }

            return Within(root, at, allowStart: false)
                ?? (FrameAddresses.TryFlatten(source, definitions, null, chaseLoads: false, out var flattened, out var shift)
                    && TryLocal(flattened, out var frame)
                    && frame != root
                        ? Within(frame, at + shift, allowStart: true)
                        : null);
        }

        static SemanticExpression Offset(long relative, SemanticExpression displacement) =>
            new SemanticExpression.Constant(relative, displacement.Type, displacement.Evidence);

        var changed = false;
        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            for (var index = 0; index < statements.Count; index++)
            {
                var next = statements[index];
                if (next is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments: [.., var written, var at] } store
                    && Inside(written, at) is var (target, into)
                    && !store.Arguments[..^2].Any(arg => arg is SemanticExpression.Local loc && loc.Id == target.Id))
                {
                    next = store with { Arguments = store.Arguments.SetItem(store.Arguments.Length - 2, target).SetItem(store.Arguments.Length - 1, Offset(into, at)) };
                }

                next = SemanticExpressionRewrite.Statement(next, expression =>
                    expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var source, var displacement] } load
                    && Inside(source, displacement) is var (value, relative)
                        ? load with { Arguments = [value, Offset(relative, displacement)] }
                        : expression);
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;
                }
            }

            blocks.Add(block with { Statements = statements.ToImmutable() });
        }

        return changed ? SemanticReachability.WithBlocks(method, blocks) : method;
    }

    /// <summary>
    /// 一格里构造出来的值：体积，以及开头哪几种读宽正好落在一个字段里（第 k 位 = 读 k 个字节）。
    /// </summary>
    private readonly record struct SlotLayout(int Size, long OneFieldWidths, bool WrittenBack = false)
    {
        public bool ReadsOneField(int width) => width is > 0 and < 64 && (OneFieldWidths & (1L << width)) != 0;
    }

    /// <summary>
    /// 从值类型开头读 w 个字节，读到的正好是一个字段的那些 w：沿首字段一层层往里，每一层嵌套值类型的体积，加上不超过最里面那个叶子的宽度
    /// （读得比叶子窄是这个叶子的低位）。比叶子宽、又不等于哪一层体积的读横跨了好几个字段。
    /// </summary>
    private static long LeadingFieldWidths(TypeKey type, IInstanceFieldLookup lookup, TypeKey context)
    {
        var widths = 0L;
        for (var depth = 0; depth < 6; depth++)
        {
            if (lookup.FindInstanceField(type, 0, context) is not { } leading)
            {
                return widths;
            }

            if (leading.Type is TypeConstraint.ManagedValue { Type: { } nested })
            {
                if (lookup.UnboxedInstanceSize(nested, context) is > 0 and < 64 and var size)
                {
                    widths |= 1L << size;
                }

                type = nested;
                continue;
            }

            var leaf = leading.Type switch
            {
                TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => 8,
                TypeConstraint.Integer { Width: var bits } => Math.Max(1, (bits + 7) / 8),
                TypeConstraint.Float { Width: var bits } => bits / 8,
                TypeConstraint.Enum { Underlying.Width: var bits } => Math.Max(1, (bits + 7) / 8),
                _ => 0
            };
            for (var width = 1; width <= leaf && width < 64; width++)
            {
                widths |= 1L << width;
            }

            return widths;
        }

        return widths;
    }

    private static SemanticMethod ReplaceSlotUses(
        SemanticMethod method,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression.Local> slots,
        IReadOnlySet<(int Local, long Offset)> writtenBack,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        out int replaced)
    {
        replaced = 0;
        var live = new HashSet<(int Local, long Offset)>(slots.Keys);
        // 每格构造出来的值有多少字节、开头哪几种读宽正好落在一个字段里（量不出的不记）。
        var sizes = new Dictionary<(int Local, long Offset), SlotLayout>();
        foreach (var (key, value) in slots)
        {
            if (value.Type is TypeConstraint.ManagedValue { Type: { } type }
                && lookup?.UnboxedInstanceSize(type, method.Method.DeclaringType) is > 0 and var size)
            {
                sizes[key] = new SlotLayout(size, LeadingFieldWidths(type, lookup, method.Method.DeclaringType), writtenBack.Contains(key));
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            for (var position = 0; position < block.Statements.Length; position++)
            {
                var statement = block.Statements[position];
                if (lookup is not null
                    && TryOrderIndependentZeroRun(
                        block.Statements,
                        position,
                        slots,
                        sizes,
                        lookup,
                        method.Method.DeclaringType,
                        definitions,
                        out var zeroedWhole,
                        out var consumedZeros))
                {
                    statements.Add(new SemanticStatement.Assign(
                        zeroedWhole,
                        new SemanticExpression.RuntimeIntrinsic("Default", [], zeroedWhole.Type, statement.Evidence),
                        statement.Evidence));
                    replaced += consumedZeros;
                    changed = true;
                    position += consumedZeros - 1;
                    continue;
                }

                if (IsZeroStore(statement, definitions, slots, out var cleared))
                {
                    replaced++;
                    changed = true;
                    // 整颗清零是 `local = default(T)`（initobj）：紧接着就构造的那条路上它是死写，别的路上它就是这颗值
                    // （GlbBuilder 的 `int? colorAccessor = null; if (colors != null) colorAccessor = new int?(…)`：以前整条删掉，
                    // 没走构造的那条路上 null 丢了，构造被当成唯一的定义代到用处上）。死写留给后面的死局部消除。
                    // 清零常分几条写（20 字节的 Rect?：`stp xzr, xzr` 16 字节 + `str wzr` 4 字节）：紧跟着的几条零写把这颗值的每个字段
                    // 都盖到了，合起来同样是 `local = default(T)`。只删头一条的话没走构造的那条路上这颗值就没有定义
                    // （Mirror ReadRectNullable 的 `reader.ReadBool() ? ReadRect(reader) : default(Rect?)`）。
                    if (cleared is { } whole
                        && statement is SemanticStatement.StoreIntrinsic { AccessWidth: var width } zeroed
                        && whole.Type is TypeConstraint.ManagedValue { Type: { } clearedType }
                        && lookup?.UnboxedInstanceSize(clearedType, method.Method.DeclaringType) is > 0 and var size)
                    {
                        var run = width >= size
                            ? 0
                            : ZeroRunCovering(block.Statements, position, width, clearedType, size, lookup, method.Method.DeclaringType, definitions);
                        if (run >= 0)
                        {
                            statements.Add(new SemanticStatement.Assign(
                                whole,
                                new SemanticExpression.RuntimeIntrinsic("Default", [], whole.Type, statement.Evidence),
                                statement.Evidence));
                            // 一条宽零写（如 16 字节 `stp xzr, xzr` 盖住相邻两个 8 字节 `Nullable<int>` 槽）时，
                            // 其余被整颗覆盖的槽也要同步发出 `local = Default()`，不能只清首槽而把相邻槽的清零静默吃掉。
                            if (run == 0
                                && width > size
                                && ZeroStoreAt(statement, definitions) is var (zeroFrame, zeroOffset, zeroWidth))
                            {
                                foreach (var (otherKey, otherLocal) in slots.OrderBy(entry => entry.Key.Offset))
                                {
                                    if (otherKey.Local == zeroFrame
                                        && otherKey.Offset >= zeroOffset + size
                                        && sizes.TryGetValue(otherKey, out var otherLayout)
                                        && otherLayout.Size > 0
                                        && otherKey.Offset + otherLayout.Size <= zeroOffset + zeroWidth)
                                    {
                                        statements.Add(new SemanticStatement.Assign(
                                            otherLocal,
                                            new SemanticExpression.RuntimeIntrinsic("Default", [], otherLocal.Type, statement.Evidence),
                                            statement.Evidence));
                                    }
                                }
                            }

                            replaced += run;
                            position += run;
                        }
                        else if (width > 0)
                        {
                            // 只清了开头一段、后面也没接着清完：那是对这颗值开头几个字节的一次写（`t.a = null`），不是 initobj。
                            // 留着，写成对这颗局部的写（和落在它后面的写同一种写法），哪几个字段由后面按位移、宽度去认。
                            // 注意无位移的 2 参写 `store.compound(0, slot)` 只有 1 个值实参，不能用 `..^2` 把值 0 切掉。
                            var hasDisplacement = zeroed.Arguments.Length >= 3
                                && SemanticConstants.TryInt64(zeroed.Arguments[^1], out _);
                            var valueCount = hasDisplacement ? zeroed.Arguments.Length - 2 : zeroed.Arguments.Length - 1;
                            var offsetType = hasDisplacement
                                ? zeroed.Arguments[^1].Type
                                : new TypeConstraint.Integer(64, Signedness.Signed, statement.Evidence);
                            var offsetEvidence = hasDisplacement ? zeroed.Arguments[^1].Evidence : statement.Evidence;
                            statements.Add(zeroed with
                            {
                                Arguments =
                                [
                                    .. zeroed.Arguments[..valueCount],
                                    whole,
                                    new SemanticExpression.Constant(0L, offsetType, offsetEvidence)
                                ]
                            });
                        }
                    }

                    continue;
                }

                var next = RewriteStatement(statement, slots, definitions, live, ref replaced, sizes);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }


    /// <summary>
    /// 一格开头那条零写只盖了 <paramref name="covered"/> 个字节（比这颗值窄）：紧跟在后面、写同一个帧基址的零写一条接一条往后盖，
    /// 盖到这颗值的每个字段为止（中间、末尾没盖到的只能是布局里的填充）。给出用掉的后续语句条数；盖不满为 -1。
    /// </summary>
    private static int ZeroRunCovering(
        ImmutableArray<SemanticStatement> statements,
        int head,
        int covered,
        TypeKey type,
        int size,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (ZeroStoreAt(statements[head], definitions) is not var (frame, start, _))
        {
            return -1;
        }

        long end = covered;
        var used = 0;
        while (end < size
            && head + used + 1 < statements.Length
            && ZeroStoreAt(statements[head + used + 1], definitions) is var (nextFrame, nextStart, nextWidth)
            && nextFrame == frame
            && nextStart - start is var at
            && at <= end
            && (at == end || at + nextWidth > end))
        {
            end = Math.Max(end, at + nextWidth);
            used++;
        }

        return end >= size || JointSolver.UnifiedMemoryFacts.IsPaddingRange(type, end, size, lookup, context) ? used : -1;
    }

    /// <summary>
    /// 连续的若干条帧上零写（不要求偏移单调递增：LLVM 常按降序如 +48、+16、+0 发 memset）按区间并集恰好覆盖某个已识别值类型槽的
    /// 全部非填充字节时，整体折叠为一条 <c>slot = Default()</c>（initobj）。
    /// </summary>
    private static bool TryOrderIndependentZeroRun(
        ImmutableArray<SemanticStatement> statements,
        int start,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression.Local> slots,
        IReadOnlyDictionary<(int Local, long Offset), SlotLayout> sizes,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression.Local whole,
        out int count)
    {
        whole = null!;
        count = 0;
        if (ZeroStoreAt(statements[start], definitions) is not var (frame, firstOffset, firstWidth))
        {
            return false;
        }

        // 找到包含 firstOffset 的那个值类型槽（每个帧基址下各槽互不相交）。
        (int Local, long Offset) slotKey = default;
        SlotLayout layout = default;
        SemanticExpression.Local? matched = null;
        foreach (var (key, local) in slots)
        {
            if (key.Local == frame
                && sizes.TryGetValue(key, out var candidateLayout)
                && firstOffset >= key.Offset
                && firstOffset + firstWidth <= key.Offset + candidateLayout.Size)
            {
                slotKey = key;
                layout = candidateLayout;
                matched = local;
                break;
            }
        }

        if (matched is null || matched.Type is not TypeConstraint.ManagedValue { Type: { } clearedType })
        {
            return false;
        }

        var intervals = new List<(long Start, long End)> { (firstOffset - slotKey.Offset, firstOffset - slotKey.Offset + firstWidth) };
        var cursor = start + 1;
        while (cursor < statements.Length
            && ZeroStoreAt(statements[cursor], definitions) is var (nextFrame, nextOffset, nextWidth)
            && nextFrame == frame
            && nextOffset >= slotKey.Offset
            && nextOffset + nextWidth <= slotKey.Offset + layout.Size)
        {
            intervals.Add((nextOffset - slotKey.Offset, nextOffset - slotKey.Offset + nextWidth));
            cursor++;
        }

        intervals.Sort((a, b) => a.Start != b.Start ? a.Start.CompareTo(b.Start) : a.End.CompareTo(b.End));
        long covered = 0;
        foreach (var (segStart, segEnd) in intervals)
        {
            if (segStart > covered && !JointSolver.UnifiedMemoryFacts.IsPaddingRange(clearedType, covered, segStart, lookup, context))
            {
                return false;
            }

            if (segEnd > covered)
            {
                covered = segEnd;
            }
        }

        if (covered < layout.Size && !JointSolver.UnifiedMemoryFacts.IsPaddingRange(clearedType, covered, layout.Size, lookup, context))
        {
            return false;
        }

        whole = matched;
        count = cursor - start;
        return true;
    }

    /// <summary>一条值全是 0 的帧写：写哪个基址局部、从哪个位移起、多宽。</summary>
    private static (int Frame, long Offset, int Width)? ZeroStoreAt(SemanticStatement statement, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (statement is not SemanticStatement.StoreIntrinsic { AccessWidth: > 0 and var width } store)
        {
            return null;
        }

        var (values, destination, displacement, hasDisplacement) = store switch
        {
            { Name: "store.unknown" or "store.compound", Arguments: [var value, var target, var offset] } => (new[] { value }, target, offset, true),
            { Name: "store.unknown" or "store.compound", Arguments: [var value, var target] } => (new[] { value }, target, (SemanticExpression?)null, false),
            { Name: "store.compound", Arguments: [var first, var second, var target, var offset] } => (new[] { first, second }, target, offset, true),
            _ => ([], null!, null, false)
        };
        long relative = 0;
        if (values.Length == 0
            || !values.All(IsZero)
            || hasDisplacement && !SemanticConstants.TryInt64(displacement!, out relative))
        {
            return null;
        }

        if (TryLocal(destination, out var frame))
        {
            return (frame, relative, width);
        }

        return TrySlot(destination, definitions, out var slot) && destination is not SemanticExpression.RuntimeIntrinsic
            ? (slot.Local, slot.Offset + relative, width)
            : null;
    }

    private static bool IsZeroStore(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression.Local> slots,
        out SemanticExpression.Local? cleared)
    {
        cleared = null;
        if (statement is not SemanticStatement.StoreIntrinsic store
            || store.Arguments.Length < 2)
        {
            return false;
        }

        long offset;
        SemanticExpression destination;
        SemanticExpression value;
        SemanticExpression? leftover;
        if (store.Name is "store.unknown" or "store.compound"
            && store.Arguments.Length == 3
            && SemanticConstants.TryInt64(store.Arguments[2], out offset))
        {
            value = store.Arguments[0];
            leftover = null;
            destination = store.Arguments[1];
        }
        else if (store.Name is "store.unknown" or "store.compound"
            && store.Arguments.Length == 2)
        {
            value = store.Arguments[0];
            leftover = null;
            destination = store.Arguments[1];
            offset = 0;
        }
        else if (store.Name == "store.compound"
            && store.Arguments.Length == 4
            && SemanticConstants.TryInt64(store.Arguments[3], out offset))
        {
            value = store.Arguments[0];
            leftover = store.Arguments[1];
            destination = store.Arguments[2];
        }
        else
        {
            return false;
        }

        if (!IsZero(value) || leftover is not null && !IsZero(leftover))
        {
            return false;
        }

        if (TrySlot(destination, definitions, out var slot)
            && slots.TryGetValue((slot.Local, slot.Offset + offset), out var slotLocal))
        {
            cleared = slotLocal;
            return true;
        }

        if (TryLocal(destination, out var local) && slots.TryGetValue((local, offset), out var localSlot))
        {
            cleared = localSlot;
            return true;
        }

        return false;
    }

    private static SemanticStatement RewriteStatement(
        SemanticStatement statement,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression.Local> slots,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<(int Local, long Offset)> live,
        ref int replaced,
        IReadOnlyDictionary<(int Local, long Offset), SlotLayout>? sizes = null) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = Rewrite(assign.Target, slots, definitions, live, ref replaced, sizes),
                Value = Rewrite(assign.Value, slots, definitions, live, ref replaced, sizes)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, slots, definitions, live, ref replaced, sizes)
            },
            SemanticStatement.Return { Value: { } value } returned => returned with
            {
                Value = Rewrite(value, slots, definitions, live, ref replaced, sizes)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = RewriteAll(store.Arguments, slots, definitions, live, ref replaced, sizes)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, slots, definitions, live, ref replaced, sizes)
            },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> RewriteAll(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression.Local> slots,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<(int Local, long Offset)> live,
        ref int replaced,
        IReadOnlyDictionary<(int Local, long Offset), SlotLayout>? sizes = null)
    {
        var builder = arguments.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], slots, definitions, live, ref replaced, sizes);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression.Local> slots,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<(int Local, long Offset)> live,
        ref int replaced,
        IReadOnlyDictionary<(int Local, long Offset), SlotLayout>? sizes = null)
    {
        if (TrySlot(expression, definitions, out var slot)
            && live.Contains(slot)
            && slots.TryGetValue(slot, out var local)
            && expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound"
            } read)
        {
            // 一条成对宽读（如 16 字节 `ldp x9, x8, [sp, #0x18]` 同时读相邻两个 8 字节 `Nullable<int>` 槽）
            // 比首槽宽，绝不能整颗折叠成首槽的局部（会把第二槽的值静默替换成首槽的高半字段）；留给下面的
            // `load.compound_part` 按 lane 偏移各自落回对应槽。
            if (sizes is not null
                && sizes.TryGetValue(slot, out var overread)
                && read.Name == "load.compound"
                && read.AccessWidth > 0
                && overread.Size > 0
                && read.AccessWidth > overread.Size)
            {
                return expression;
            }

            // 构造整颗写回了帧格时，读得比这颗值窄、又不是正好一个字段的读（`ldr q0` 读 24 字节 Nullable<DateTimeOffset> 的头 16 字节，
            // 随后 `ldr x8` 读剩下 8 字节，一起拷去实参区）是那格的一截，不是整颗：留成帧读，交给帧变量恢复按字节接回这颗值
            // （StackSlotForwarding 对只被整颗写过的局部同样不前递，见 WholeStoredLocals）。
            if (sizes is not null
                && sizes.TryGetValue(slot, out var written)
                && written.WrittenBack
                && read.AccessWidth > 0
                && read.AccessWidth < written.Size
                && !(read.Name == "load.unknown" && written.ReadsOneField(read.AccessWidth)))
            {
                return expression;
            }

            replaced++;
            // 读得比这颗值窄（`ldr x9, [sp, #256]` 读 16 字节的 NativeArray<int> 的头 8 个字节）：读的是它开头那一段，不是整颗——
            // 和落在后面的读（ReplaceSlotTails）一样写成对这颗局部的读，哪个字段由后面按位移、宽度去认。
            // 成对读（`ldp s9, s10, [plane]`）不算：它总是一条 lane 一条 lane 用的，「这颗值的第 k 条 lane」就是位移 k·宽处的叶子，
            // 后面各趟认的是这个写法；写成「局部开头的一对」的话，HFA 那趟把这一对当整颗定型、字段读那趟又把它收成首字段，两头对不上。
            // 读宽横跨开头好几个字段的也不算（`ldr x8, [sp, #16]` 读 12 字节 {float, float, float} 的头 8 个字节，随后 `str x8, [this]`
            // 连同下一条 4 字节的一起把整颗搬走；`ldr w8` 读 {short, short, short} 的前两个）：那是整颗值的一截，没有哪个字段是它，
            // 写成对开头的读会被按位移收成首字段，后面那个字段就丢了。
            return read.Name == "load.unknown"
                && sizes is not null
                && sizes.TryGetValue(slot, out var layout)
                && read.AccessWidth < layout.Size
                && layout.ReadsOneField(read.AccessWidth)
                && read.Arguments is [_, var displacement]
                    ? read with { Arguments = [local, new SemanticExpression.Constant(0L, displacement.Type, displacement.Evidence)] }
                    : local;
        }

        // 尾声 `ldp x30, x0, [sp, #0x10]` 或相邻多槽 `ldp x9, x8, [sp, #0x18]` 一次读回两格（ARM ARM LDP：第 k 路读 +k·laneStride）：
        // 无论是内联的 `load.compound` 还是单赋值局部承载的 `load.compound` 令牌，第 k 路落在一个整颗装得下的构造槽上时就是那个局部。
        if (sizes is not null
            && expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                AccessWidth: var partWidth and (0 or 8),
                Arguments: [var pairHost, var index]
            }
            && SemanticDefinitions.Deref(pairHost, definitions) is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } pair
            && SemanticConstants.TryInt64(index, out var lane)
            && TrySlot(pair, definitions, out var pairSlot)
            && (partWidth > 0 ? partWidth : 8) is var laneStride
            && (pairSlot.Local, pairSlot.Offset + (lane * laneStride)) is var laneSlot
            && sizes.TryGetValue(laneSlot, out var laneLayout)
            && laneLayout.Size > 0
            && laneLayout.Size <= laneStride
            && live.Contains(laneSlot)
            && slots.TryGetValue(laneSlot, out var laneLocal))
        {
            replaced++;
            return laneLocal;
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? Rewrite(receiver, slots, definitions, live, ref replaced, sizes)
                    : null,
                Arguments = RewriteAll(call.Arguments, slots, definitions, live, ref replaced, sizes)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = RewriteAll(intrinsic.Arguments, slots, definitions, live, ref replaced, sizes)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = RewriteAll(created.Arguments, slots, definitions, live, ref replaced, sizes)
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, slots, definitions, live, ref replaced, sizes),
                Right = Rewrite(binary.Right, slots, definitions, live, ref replaced, sizes)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(unary.Operand, slots, definitions, live, ref replaced, sizes)
            },
            SemanticExpression.Field field => field.Receiver is { } receiver
                ? field with { Receiver = Rewrite(receiver, slots, definitions, live, ref replaced, sizes) }
                : field,
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, slots, definitions, live, ref replaced, sizes),
                Index = Rewrite(element.Index, slots, definitions, live, ref replaced, sizes),
                Second = element.Second is { } second
                    ? Rewrite(second, slots, definitions, live, ref replaced, sizes)
                    : null,
                ExtraIndices = RewriteList(element.ExtraIndices, slots, definitions, live, ref replaced, sizes)
            },
            SemanticExpression.NewArray array => array with
            {
                Length = Rewrite(array.Length, slots, definitions, live, ref replaced, sizes),
                ExtraLengths = RewriteList(array.ExtraLengths, slots, definitions, live, ref replaced, sizes),
                Elements = RewriteList(array.Elements, slots, definitions, live, ref replaced, sizes)
            },
            _ => expression
        };
    }

    private static ImmutableArray<SemanticExpression> RewriteList(
        ImmutableArray<SemanticExpression> items,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression.Local> slots,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<(int Local, long Offset)> live,
        ref int replaced,
        IReadOnlyDictionary<(int Local, long Offset), SlotLayout>? sizes)
    {
        if (items.IsDefaultOrEmpty)
        {
            return items;
        }

        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var i = 0; i < items.Length; i++)
        {
            var next = Rewrite(items[i], slots, definitions, live, ref replaced, sizes);
            if (!ReferenceEquals(next, items[i]))
            {
                builder ??= items.ToBuilder();
                builder[i] = next;
            }
        }

        return builder is null ? items : builder.MoveToImmutable();
    }

    /// <summary>
    /// 值类型槽本身就是局部：<c>CallUnknown(".ctor", vector3_, Vector3.forward)</c>
    /// 的 this 不是 <c>sp+N</c>，是那颗 <c>val Nullable</c>。
    /// </summary>
    private static bool IsStackFramePointer(int localId, IReadOnlyDictionary<int, SemanticExpression> defs, int depth = 0)
    {
        if (depth > 4 || !defs.TryGetValue(localId, out var def))
        {
            return false;
        }

        if (FramePointerAddressFolding.TryLostStackPointer(def, out _))
        {
            return true;
        }

        return def switch
        {
            SemanticExpression.Unknown { Reason: var r } when r.Contains("sp#", StringComparison.Ordinal) => true,
            SemanticExpression.Binary { Operator: "-" or "+" or "sub" or "add", Left: var l, Right: SemanticExpression.Constant } =>
                l is SemanticExpression.Unknown { Reason: var r1 } && r1.Contains("sp#", StringComparison.Ordinal)
                || l is SemanticExpression.Local ll && IsStackFramePointer(ll.Id, defs, depth + 1),
            SemanticExpression.Local other => IsStackFramePointer(other.Id, defs, depth + 1),
            _ => false
        };
    }

    private static bool TryBareValueSlot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out (int Local, long Offset) slot) =>
        TryBareValueSlot(expression, definitions, null, out slot, out _);

    private static bool TryBareValueSlot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeKey? ctorType,
        out (int Local, long Offset) slot,
        out SemanticExpression.Local bareLocal)
    {
        slot = default;
        bareLocal = null!;
        // 只沿 Local -> Local 拷贝链解包，不把已初始化为 `t = 0` / `t = default(T)` 的帧值局部解包成常量 0。
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.Local step
                && definitions.TryGetValue(step.Id, out var next)
                && next is SemanticExpression.Local)
            {
                current = next;
                continue;
            }

            break;
        }

        if (current is not SemanticExpression.Local local)
        {
            return false;
        }

        if (local.Type is not TypeConstraint.ManagedValue
            && !(local.Type is TypeConstraint.Integer
                && ctorType is { Namespace: "System", Name: "IntPtr" or "UIntPtr" }
                && !IsStackFramePointer(local.Id, definitions)))
        {
            return false;
        }

        slot = (local.Id, 0);
        bareLocal = local;
        return true;
    }

    private static bool TrySlot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out (int Local, long Offset) slot)
    {
        slot = default;
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is SemanticExpression.Local bareFrame
            && IsStackFramePointer(bareFrame.Id, definitions))
        {
            slot = (bareFrame.Id, 0);
            return true;
        }

        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [var source, var displacement]
            }
            && TryLocal(source, out var loaded)
            && SemanticConstants.TryInt64(displacement, out var loadOffset))
        {
            slot = (loaded, loadOffset);
            return true;
        }

        if (current is SemanticExpression.Binary { Operator: "+" or "add" } binary)
        {
            if (SemanticConstants.TryInt64(binary.Left, out var offset)
                && TryLocal(binary.Right, out var right))
            {
                slot = (right, offset);
                return true;
            }

            if (SemanticConstants.TryInt64(binary.Right, out offset)
                && TryLocal(binary.Left, out var left))
            {
                slot = (left, offset);
                return true;
            }
        }

        return false;
    }

    private static bool TryLocal(SemanticExpression expression, out int id)
    {
        if (expression is SemanticExpression.Local local)
        {
            id = local.Id;
            return true;
        }

        id = 0;
        return false;
    }

    private static bool IsCtorName(string? name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return false;
        }

        return name is ".ctor" or "_ctor"
            || name.EndsWith(".ctor", StringComparison.Ordinal)
            || name.EndsWith("._ctor", StringComparison.Ordinal)
            || name.EndsWith("::_ctor", StringComparison.Ordinal);
    }

    private static bool IsDefaultLike(SemanticExpression expression) =>
        IsZero(expression)
        || expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "Default" or "Uninitialized" or "default"
        };

    private static bool IsZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || SemanticConstants.TryInt64(expression, out var integer) && integer == 0
        || expression is SemanticExpression.Constant { Value: float number } && number == 0
        || expression is SemanticExpression.Constant { Value: double real } && real == 0;

    private static bool IsMetadataUsage(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && (intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal)
            || intrinsic.Name.StartsWith("got.", StringComparison.Ordinal)
            || intrinsic.Name.StartsWith("runtime.methodinfo", StringComparison.Ordinal));

    private static bool IsHiddenMethodInfo(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && intrinsic.Name.StartsWith("runtime.methodinfo", StringComparison.Ordinal);

    private static TypeKey? TypeKeyOf(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedValue { Type: { } key } => key,
        TypeConstraint.ManagedReference { Type: { } key } => key,
        TypeConstraint.Enum { Type: { } key } => key,
        _ => null
    };

    /// <summary>
    /// LLVM 栈槽着色 + 尾合并（stack-slot coloring + tail merging）：两条分支各把不同死栈槽地址赋给同一局部
    /// （如 <c>B51: p = sp + 192; B54: p = sp + 208;</c>），汇合块 <c>B</c> 在读 <c>p</c> 之前先无条件
    /// 覆写它（可选零写 <c>store.compound(0, 0, p)</c> + 值类型构造 <c>p..ctor(args)</c>），此后只按该值类型
    /// 读/调其成员且不逃逸、源栈槽也不再被别名读。此时传入的栈槽地址在汇合点已死，直接把该次构造提升为独立值类型局部
    /// <c>T fresh = new T(args)</c>，让死地址 φ 与前序死栈溢出由 DCE / DeadFrameStoreElimination 自然消掉。
    /// </summary>
    public static StackValueTypeCtorFoldingResult PromoteDeadOverwriteStackPhis(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var assignmentsByLocal = new Dictionary<int, List<(int BlockId, int Index, SemanticExpression Value)>>();
        foreach (var block in method.Blocks)
        {
            for (var i = 0; i < block.Statements.Length; i++)
            {
                if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    if (!assignmentsByLocal.TryGetValue(target.Id, out var list))
                    {
                        list = [];
                        assignmentsByLocal[target.Id] = list;
                    }

                    list.Add((block.Id, i, value));
                }
            }
        }

        // 候选局部：多赋值局部（φ），且每一次赋值都是本方法栈帧基址 + 常量偏移。
        var stackPhiSlots = new Dictionary<int, List<(int FrameLocal, long Offset)>>();
        foreach (var (localId, assigns) in assignmentsByLocal)
        {
            if (assigns.Count < 2)
            {
                continue;
            }

            var armSlots = new List<(int FrameLocal, long Offset)>(assigns.Count);
            var allFrameSlots = true;
            foreach (var (_, _, rhs) in assigns)
            {
                if (!TrySlot(rhs, definitions, out var slot) || !IsStackFramePointer(slot.Local, definitions))
                {
                    allFrameSlots = false;
                    break;
                }

                armSlots.Add(slot);
            }

            if (allFrameSlots)
            {
                stackPhiSlots[localId] = armSlots;
            }
        }

        if (stackPhiSlots.Count == 0)
        {
            return new StackValueTypeCtorFoldingResult(method, 0);
        }

        var blocksById = method.Blocks.ToDictionary(b => b.Id);
        var dominators = SemanticDominators.Compute(method);
        var nextLocal = NextLocalId(method);
        var folded = 0;
        var current = method;

        foreach (var (phiId, armSlots) in stackPhiSlots)
        {
            var curBlocks = current.Blocks.ToDictionary(b => b.Id);
            SemanticBlock? ctorBlock = null;
            var ctorIdx = -1;
            TypeKey ctorType = default;
            EvidenceSet ctorEvidence = EvidenceSet.Empty;
            var ambiguous = false;

            foreach (var block in current.Blocks)
            {
                for (var i = 0; i < block.Statements.Length; i++)
                {
                    if (TryCtorCall(block.Statements[i], current, out var thisPointer, out var type, out var ev)
                        && thisPointer is SemanticExpression.Local { Id: var pid }
                        && pid == phiId)
                    {
                        if (ctorBlock is not null)
                        {
                            ambiguous = true;
                            break;
                        }

                        ctorBlock = block;
                        ctorIdx = i;
                        ctorType = type;
                        ctorEvidence = ev;
                    }
                }

                if (ambiguous)
                {
                    break;
                }
            }

            if (ambiguous
                || ctorBlock is null
                || (lookup is not null && lookup.IsValueType(ctorType, current.Method.DeclaringType) != true))
            {
                continue;
            }

            // 收集 ctorBlock 里紧邻 ctorIdx 之前的纯零初始化写，以及校验全方法内 phiId 的全部非定义出现。
            var zeroStoreIndices = new HashSet<int>();
            var safe = true;
            for (var i = 0; i < ctorIdx; i++)
            {
                var stmt = ctorBlock.Statements[i];
                if (!MentionsLocal(stmt, phiId))
                {
                    continue;
                }

                if (IsZeroInitStoreToLocal(stmt, phiId))
                {
                    zeroStoreIndices.Add(i);
                    continue;
                }

                safe = false;
                break;
            }

            if (!safe)
            {
                continue;
            }

            // 确认全方法内所有对 phiId 的读都严格位于 ctorIdx 之后（本块后段或被 ctorBlock 支配且期间无重定义的块），
            // 且只作 ctorType 的安全值接收者/字段访问或整颗 load.compound，绝不以裸指针逃逸。
            var assignBlocks = assignmentsByLocal[phiId].Select(a => a.BlockId).ToHashSet();
            foreach (var block in current.Blocks)
            {
                for (var i = 0; i < block.Statements.Length; i++)
                {
                    var stmt = block.Statements[i];
                    if (block.Id == ctorBlock.Id && (i == ctorIdx || zeroStoreIndices.Contains(i)))
                    {
                        continue;
                    }

                    // phiId 自己的定义语句 `p = sp + off`：右值不应再提到 phiId。
                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: var assignedVal }
                        && assigned.Id == phiId)
                    {
                        if (ExprMentionsLocal(assignedVal, phiId))
                        {
                            safe = false;
                            break;
                        }

                        // 若在 ctorBlock 支配的块里又重定义了 phiId，保守放弃。
                        if (dominators.Dominates(ctorBlock.Id, block.Id))
                        {
                            safe = false;
                            break;
                        }

                        continue;
                    }

                    if (!MentionsLocal(stmt, phiId))
                    {
                        continue;
                    }

                    var afterCtor = (block.Id == ctorBlock.Id && i > ctorIdx)
                        || (block.Id != ctorBlock.Id && dominators.Dominates(ctorBlock.Id, block.Id));
                    if (!afterCtor || !AllUsesOfLocalAreSafeValueReads(stmt, phiId, ctorType))
                    {
                        safe = false;
                        break;
                    }
                }

                if (!safe)
                {
                    break;
                }
            }

            if (!safe)
            {
                continue;
            }

            // 确认从 ctorBlock 的 ctorIdx 之后出发的可达块里没有对源栈槽基址的别名访问。
            var frameBases = armSlots.Select(s => s.FrameLocal).ToHashSet();
            if (FrameBaseMentionedAfter(curBlocks, ctorBlock, ctorIdx, frameBases))
            {
                continue;
            }

            var ctorStmt = ctorBlock.Statements[ctorIdx];
            var arguments = PeelLeadingAggregate(CtorArguments(ctorStmt, definitions), lookup);
            var constructed = WithArguments(ctorType, arguments);
            var fresh = new SemanticExpression.Local(
                nextLocal++,
                null,
                new TypeConstraint.ManagedValue(constructed, ctorEvidence),
                ctorEvidence);
            var created = new SemanticExpression.NewObject(
                constructed,
                arguments,
                fresh.Type,
                ctorEvidence,
                CtorParameterTypes(ctorStmt, arguments.Length));

            var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
            foreach (var block in current.Blocks)
            {
                var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                var blockChanged = false;
                for (var i = 0; i < block.Statements.Length; i++)
                {
                    var stmt = block.Statements[i];
                    if (block.Id == ctorBlock.Id && zeroStoreIndices.Contains(i))
                    {
                        blockChanged = true;
                        continue;
                    }

                    if (block.Id == ctorBlock.Id && i == ctorIdx)
                    {
                        builder.Add(new SemanticStatement.Assign(fresh, created, ctorEvidence));
                        blockChanged = true;
                        continue;
                    }

                    var afterCtor = (block.Id == ctorBlock.Id && i > ctorIdx)
                        || (block.Id != ctorBlock.Id && dominators.Dominates(ctorBlock.Id, block.Id));
                    if (afterCtor && MentionsLocal(stmt, phiId))
                    {
                        var replaced = SemanticExpressionMap.Map(stmt, expr =>
                            expr is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: [SemanticExpression.Local loadTarget] }
                                && loadTarget.Id == phiId
                                    ? fresh
                                    : expr is SemanticExpression.Local loc && loc.Id == phiId
                                        ? fresh
                                        : expr);
                        builder.Add(replaced);
                        blockChanged = true;
                        continue;
                    }

                    builder.Add(stmt);
                }

                if (blockChanged)
                {
                    rewrittenBlocks[block.Id] = new SemanticBlock(block.Id, builder.ToImmutable(), block.ExceptionSuccessors);
                }
            }

            if (rewrittenBlocks.Count > 0)
            {
                current = SemanticReachability.KeepReachable(current, rewrittenBlocks);
                folded++;
            }
        }

        return new StackValueTypeCtorFoldingResult(current, folded);

        static bool IsZeroInitStoreToLocal(SemanticStatement stmt, int localId) =>
            stmt is SemanticStatement.StoreIntrinsic { Name: "store.compound" or "store.unknown", Arguments: { Length: >= 2 } args }
            && args[^1] is SemanticExpression.Local dst
            && dst.Id == localId
            && args[..^1].All(IsZero);

        static bool MentionsLocal(SemanticStatement stmt, int localId) =>
            SemanticExpressionWalk.All(stmt).Any(e => e is SemanticExpression.Local loc && loc.Id == localId);

        static bool ExprMentionsLocal(SemanticExpression expr, int localId) =>
            SemanticExpressionWalk.All(expr).Any(e => e is SemanticExpression.Local loc && loc.Id == localId);

        static bool AllUsesOfLocalAreSafeValueReads(SemanticStatement stmt, int localId, TypeKey expectedType)
        {
            var safeUses = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
            foreach (var expr in SemanticExpressionWalk.All(stmt))
            {
                switch (expr)
                {
                    case SemanticExpression.Call { Receiver: SemanticExpression.Local recv, Method.DeclaringType: var owner }
                        when recv.Id == localId && TypeKey.SameDefinition(owner, expectedType):
                        safeUses.Add(recv);
                        break;
                    case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local recv }
                        when recv.Id == localId:
                        safeUses.Add(recv);
                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: [SemanticExpression.Local loadBase] }
                        when loadBase.Id == localId:
                        safeUses.Add(loadBase);
                        break;
                }
            }

            foreach (var expr in SemanticExpressionWalk.All(stmt))
            {
                if (expr is SemanticExpression.Local loc && loc.Id == localId && !safeUses.Contains(loc))
                {
                    return false;
                }
            }

            return true;
        }

        static bool FrameBaseMentionedAfter(
            IReadOnlyDictionary<int, SemanticBlock> blocks,
            SemanticBlock startBlock,
            int afterIndex,
            HashSet<int> frameBases)
        {
            for (var i = afterIndex + 1; i < startBlock.Statements.Length; i++)
            {
                if (SemanticExpressionWalk.All(startBlock.Statements[i]).Any(e => e is SemanticExpression.Local loc && frameBases.Contains(loc.Id)))
                {
                    return true;
                }
            }

            var seen = new HashSet<int>();
            var work = new Stack<int>();
            foreach (var succ in SemanticReachability.Successors(startBlock))
            {
                work.Push(succ);
            }

            while (work.TryPop(out var bid))
            {
                if (!seen.Add(bid) || !blocks.TryGetValue(bid, out var blk))
                {
                    continue;
                }

                foreach (var stmt in blk.Statements)
                {
                    if (SemanticExpressionWalk.All(stmt).Any(e => e is SemanticExpression.Local loc && frameBases.Contains(loc.Id)))
                    {
                        return true;
                    }
                }

                foreach (var succ in SemanticReachability.Successors(blk))
                {
                    work.Push(succ);
                }
            }

            return false;
        }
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
