using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record EnumeratorUseFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 foreach 降成的两段协议接回用户写法。
///
/// <c>GetEnumerator()</c> 的返回值常被 store 进状态机，随后又被前向代入收成
/// <c>GetEnumerator().MoveNext()</c>。真分支里的 <c>load.unknown(d__, off)</c>
/// 才是 <c>Current</c>。先把枚举器剥回局部，再接 Current。对不上就原样保留。
/// </summary>
public static class EnumeratorUseFolding
{
    public static EnumeratorUseFoldingResult Apply(SemanticMethod method) =>
        Apply(method, lookup: null);

    public static EnumeratorUseFoldingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, lookup);
        var instantiated = InstantiateEnumerators(method);
        var peeled = PeelGetEnumerator(instantiated, out var peeledCount);
        var current = FoldCurrent(peeled, lookup, coreLib, out var currentCount);
        var pairValues = RecoverDiscardedPairValue(current, lookup, coreLib, out var pairCount);
        currentCount += pairCount;
        var definitions = SemanticDefinitions.Collect(pairValues);
        var frameLocals = CollectFrameLocals(pairValues);
        var spills = CollectEnumeratorSpills(pairValues, definitions, frameLocals);
        var recovered = RecoverSpilledEnumeratorUses(
            pairValues,
            spills,
            definitions,
            frameLocals,
            out var recoverCount);
        var orphaned = RecoverOrphanedFrameCookies(
            recovered,
            definitions,
            frameLocals,
            out var orphanCount);
        recoverCount += orphanCount;
        var spilled = DropEnumeratorSpill(orphaned, spills, frameLocals, out var spillCount);
        var exited = FoldMoveNextExitDispose(spilled, out var exitCount);
        var dominated = RecoverDominatingMoveNextDispose(exited, out var dominateCount);
        var disposed = FoldSpilledDispose(dominated, spills, frameLocals, out var disposeCount);
        disposeCount += exitCount + dominateCount;
        var retyped = RetypeEnumeratorLocals(disposed, lookup, coreLib);
        var redirected = RedirectEmbeddedPairCalls(retyped, lookup, coreLib);
        var total = peeledCount + currentCount + recoverCount + spillCount + disposeCount;
        return total == 0 && ReferenceEquals(redirected, method)
            ? new EnumeratorUseFoldingResult(method, 0)
            : new EnumeratorUseFoldingResult(redirected, Math.Max(total, 1));
    }

    private static SemanticMethod PeelGetEnumerator(SemanticMethod method, out int folded)
    {
        folded = 0;
        var assigned = AssignedLocals(method);
        var availableUnused = UnassignedEnumeratorLocals(method, assigned);
        var claimedIds = new HashSet<int>();
        var nextId = NextLocalId(method);

        // 统计方法内所有需要剥离的 GetEnumerator() 站点数量：仅当全方法恰好只有一个站点时，
        // 才允许无类型约束地匹配唯一的未赋值枚举器局部；多站点（嵌套/并列 foreach）必须各自拥有独立枚举器局部，
        // 绝不可像旧实现那样共用同一个 method-wide `shared` 局部导致内层循环覆写外层枚举器！
        var totalGetEnumeratorSites = 0;
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            if (stmt is SemanticStatement.Expression { Value: SemanticExpression.Call c }
                && IsGetEnumerator(c.DisplayName, c.Method?.Name))
            {
                totalGetEnumeratorSites++;
            }
            else if (TryMoveNextCall(stmt, out var mn, out _)
                && Unwrap(mn.Receiver) is SemanticExpression.Call g
                && IsGetEnumerator(g.DisplayName, g.Method?.Name))
            {
                totalGetEnumeratorSites++;
            }
        }

        SemanticExpression.Local? ClaimExistingEnumerator(TypeConstraint callType)
        {
            var callManaged = ManagedType(callType);
            SemanticExpression.Local? match = null;
            var matchCount = 0;
            foreach (var candidate in availableUnused)
            {
                if (claimedIds.Contains(candidate.Id))
                {
                    continue;
                }

                var candManaged = ManagedType(candidate.Type);
                var typeMatches = callManaged is not null && candManaged is not null
                    && (TypeKey.SameDefinition(candManaged.Value, callManaged.Value)
                        || IsWeakerEnumerator(candManaged.Value, callManaged.Value));
                if (typeMatches || (totalGetEnumeratorSites == 1 && availableUnused.Count == 1))
                {
                    match = candidate;
                    matchCount++;
                }
            }

            if (matchCount == 1 && match is not null)
            {
                claimedIds.Add(match.Id);
                availableUnused.Remove(match);
                return match;
            }

            var soleDefault = SoleDefaultEnumerator(method, callType);
            if (soleDefault is not null && claimedIds.Add(soleDefault.Id))
            {
                return soleDefault;
            }

            return null;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call call
                    }
                    && IsGetEnumerator(call.DisplayName, call.Method?.Name))
                {
                    var typedCall = call.Receiver is { } receiver
                        && ManagedType(receiver.Type) is { IsConstructed: true } collection
                            ? InstantiateGetEnumerator(call, collection)
                            : call;
                    var host = ClaimExistingEnumerator(typedCall.Type);
                    if (host is not null)
                    {
                        var typed = host with { Type = typedCall.Type };
                        statements.Add(new SemanticStatement.Assign(typed, typedCall, statement.Evidence));
                        folded++;
                        changed = true;
                        continue;
                    }
                }

                if (TryPeel(statement, ClaimExistingEnumerator, ref nextId, out var peeled, out var assignedEnumerator))
                {
                    statements.Add(assignedEnumerator);
                    statements.Add(peeled);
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

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static bool TryPeel(
        SemanticStatement statement,
        Func<TypeConstraint, SemanticExpression.Local?> claimExisting,
        ref int nextId,
        out SemanticStatement peeled,
        out SemanticStatement assigned)
    {
        peeled = statement;
        assigned = statement;
        if (!TryMoveNextCall(statement, out var call, out var rebuild)
            || Unwrap(call.Receiver) is not SemanticExpression.Call getter
            || !IsGetEnumerator(getter.DisplayName, getter.Method?.Name))
        {
            return false;
        }

        // 接收者是 List<ItemTileSlot> 这种已实例化的集合时，枚举器局部也要带上实参：
        // 否则 `_current` 只能按共享的 Enumerator<object> 定成 object，后面的字段读全断。
        var typedGetter = getter.Receiver is { } collectionReceiver
            && ManagedType(collectionReceiver.Type) is { IsConstructed: true } collection
                ? InstantiateGetEnumerator(getter, collection)
                : getter;
        // 每个 GetEnumerator().MoveNext() 站点必须拥有独立的枚举器局部（最多认领一次对应未赋值局部，
        // 否则总是分配全新局部），防止嵌套 foreach 互相覆写外层枚举器！
        var enumerator = claimExisting(typedGetter.Type) is { } existing
            ? existing with { Type = typedGetter.Type }
            : new SemanticExpression.Local(
                nextId++,
                "enumerator",
                typedGetter.Type,
                getter.Evidence);
        assigned = new SemanticStatement.Assign(enumerator, typedGetter, statement.Evidence);
        peeled = rebuild(call with { Receiver = enumerator });
        return true;
    }

    private static bool TryMoveNextCall(
        SemanticStatement statement,
        out SemanticExpression.Call call,
        out Func<SemanticExpression.Call, SemanticStatement> rebuild)
    {
        call = null!;
        rebuild = _ => statement;
        switch (statement)
        {
            case SemanticStatement.ConditionalBranch branch
                when TryMoveNextCall(branch.Condition, out call):
                rebuild = next => branch with { Condition = ReplaceMoveNext(branch.Condition, next) };
                return true;
            case SemanticStatement.Expression { Value: var value } expression
                when TryMoveNextCall(value, out call):
                rebuild = next => expression with { Value = ReplaceMoveNext(value, next) };
                return true;
            case SemanticStatement.Assign { Value: var value } assign
                when TryMoveNextCall(value, out call):
                rebuild = next => assign with { Value = ReplaceMoveNext(value, next) };
                return true;
            default:
                return false;
        }
    }

    private static SemanticExpression? Unwrap(SemanticExpression? expression)
    {
        var current = expression;
        while (current is SemanticExpression.Unary unary)
        {
            current = unary.Operand;
        }

        return current;
    }

    private static bool TryMoveNextCall(
        SemanticExpression expression,
        out SemanticExpression.Call call)
    {
        call = null!;
        if (expression is SemanticExpression.Call candidate
            && IsMoveNext(candidate.DisplayName, candidate.Method?.Name))
        {
            call = candidate;
            return true;
        }

        if (expression is SemanticExpression.Binary binary)
        {
            return TryMoveNextCall(binary.Left, out call)
                || TryMoveNextCall(binary.Right, out call);
        }

        return expression is SemanticExpression.Unary unary
            && TryMoveNextCall(unary.Operand, out call);
    }

    private static SemanticExpression ReplaceMoveNext(
        SemanticExpression expression,
        SemanticExpression.Call replacement)
    {
        if (expression is SemanticExpression.Call call
            && IsMoveNext(call.DisplayName, call.Method?.Name))
        {
            return replacement;
        }

        return expression switch
        {
            SemanticExpression.Binary binary when TryMoveNextCall(binary.Left, out _) =>
                binary with { Left = ReplaceMoveNext(binary.Left, replacement) },
            SemanticExpression.Binary binary =>
                binary with { Right = ReplaceMoveNext(binary.Right, replacement) },
            SemanticExpression.Unary unary =>
                unary with { Operand = ReplaceMoveNext(unary.Operand, replacement) },
            _ => expression
        };
    }

    private static SemanticMethod FoldCurrent(SemanticMethod method, IInstanceFieldLookup? lookup, string coreLib, out int folded)
    {
        folded = 0;
        var unique = UniqueMoveNextReceiver(method);
        var predecessors = MoveNextTrueBlocks(method);
        var definitions = SemanticDefinitions.Collect(method);
        var pairEnumerator = UniquePairEnumerator(method, definitions, lookup);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var count = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            SemanticExpression? currentEnumerator = unique
                ?? predecessors.GetValueOrDefault(block.Id);
            foreach (var statement in block.Statements)
            {
                if (unique is null
                    && TryMoveNextReceiver(statement, out var receiver)
                    && receiver is SemanticExpression.Local or SemanticExpression.Parameter)
                {
                    currentEnumerator = receiver;
                }

                var next = SemanticExpressionRewrite.Statement(
                    statement,
                    expression =>
                    {
                        if (!TryFoldCurrentExpression(
                            method,
                            expression,
                            currentEnumerator,
                            pairEnumerator,
                            definitions,
                            lookup,
                            coreLib,
                            out var replacement))
                        {
                            return expression;
                        }

                        count++;
                        return replacement;
                    });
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

        folded = count;
        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// <c>KeyValuePair&lt;K,V&gt;</c> 的 Value 在第二枚 GPR 的高 32 位：
    /// <c>Current</c> 被丢掉之后只剩 <c>unbound &gt;&gt;u 32</c>。基于支配关系与已证实的
    /// <c>KeyValuePair&lt;K, V&gt;</c> 枚举器 <c>get_Current()</c> 还原，避免任意 8 跳启发式误改普通右移。
    /// </summary>
    private static SemanticMethod RecoverDiscardedPairValue(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        string coreLib,
        out int folded)
    {
        folded = 0;
        var definitions = SemanticDefinitions.Collect(method);
        var dominators = SemanticDominators.Compute(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var discardedByBlock = new Dictionary<int, List<(int Index, SemanticExpression Enumerator)>>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (TryDiscardedCurrent(block.Statements[index], definitions, lookup, out var enumerator))
                {
                    if (!discardedByBlock.TryGetValue(block.Id, out var list))
                    {
                        list = [];
                        discardedByBlock[block.Id] = list;
                    }

                    list.Add((index, enumerator));
                }
            }
        }

        if (discardedByBlock.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var stmtIndex = 0; stmtIndex < block.Statements.Length; stmtIndex++)
            {
                var statement = block.Statements[stmtIndex];
                if (statement is SemanticStatement.Assign assign
                    && IsLostWordShift(PeelConversion(assign.Value))
                    && DominatingDiscardedCurrent(block.Id, stmtIndex, block, dominators, discardedByBlock) is { } enumerator)
                {
                    statements.Add(assign with
                    {
                        Value = PairMember(
                            Current(
                                enumerator,
                                PairCurrentType(enumerator, definitions, coreLib, assign.Evidence),
                                assign.Evidence),
                            "Value",
                            assign.Target.Type,
                            coreLib,
                            assign.Evidence)
                    });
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

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticExpression? DominatingDiscardedCurrent(
        int blockId,
        int beforeIndex,
        SemanticBlock currentBlock,
        SemanticDominators dominators,
        IReadOnlyDictionary<int, List<(int Index, SemanticExpression Enumerator)>> discardedByBlock)
    {
        if (discardedByBlock.TryGetValue(blockId, out var inSame))
        {
            for (var i = inSame.Count - 1; i >= 0; i--)
            {
                if (inSame[i].Index < beforeIndex)
                {
                    var cand = inSame[i].Enumerator;
                    if (!WritesEnumeratorBetween(currentBlock.Statements, inSame[i].Index + 1, beforeIndex, cand))
                    {
                        return cand;
                    }
                }
            }
        }

        var domCandidates = new List<int>();
        foreach (var candBlock in discardedByBlock.Keys)
        {
            if (candBlock != blockId && dominators.Dominates(candBlock, blockId))
            {
                domCandidates.Add(candBlock);
            }
        }

        if (domCandidates.Count == 0)
        {
            return null;
        }

        // 最深支配者：不被其他任何候选支配的候选块（或支配顺序最靠后的）。
        var deepest = domCandidates[0];
        for (var i = 1; i < domCandidates.Count; i++)
        {
            if (dominators.Dominates(deepest, domCandidates[i]))
            {
                deepest = domCandidates[i];
            }
        }

        var chosen = discardedByBlock[deepest][^1].Enumerator;
        return WritesEnumeratorBetween(currentBlock.Statements, 0, beforeIndex, chosen) ? null : chosen;
    }

    private static bool WritesEnumeratorBetween(
        ImmutableArray<SemanticStatement> statements,
        int from,
        int to,
        SemanticExpression enumerator)
    {
        for (var i = from; i < to; i++)
        {
            if (statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                && enumerator is SemanticExpression.Local enumLocal
                && target.Id == enumLocal.Id)
            {
                return true;
            }
        }

        return false;
    }

    private static bool TryDiscardedCurrent(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        out SemanticExpression enumerator)
    {
        enumerator = null!;
        var value = statement switch
        {
            SemanticStatement.Expression { Value: var expression } => PeelConversion(expression),
            SemanticStatement.Assign { Value: var assigned } => PeelConversion(assigned),
            _ => null
        };
        if (value is not SemanticExpression.Call { DisplayName: "get_Current", Receiver: { } receiver })
        {
            return false;
        }

        enumerator = PeelEnumerator(receiver);
        return IsPairValueEnumerator(enumerator, definitions, lookup);
    }

    private static bool IsLostWordShift(SemanticExpression expression) =>
        expression is SemanticExpression.Binary
        {
            Operator: ">>u" or ">>" or "lsr" or "ushr" or "logical_shift_right"
        } shift
        && SemanticConstants.TryInt64(shift.Right, out var bits)
        && bits == 32
        && (SemanticAbi.IsPlaceholder(shift.Left)
            || shift.Left is SemanticExpression.Unknown
            || shift.Left is SemanticExpression.RuntimeIntrinsic
            {
                Name: "Default" or "Uninitialized"
            });

    private static bool IsPairValueEnumerator(
        SemanticExpression enumerator,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup = null)
    {
        if (IsDictionaryPairEnumerator(enumerator, definitions, lookup))
        {
            return true;
        }

        if (ManagedType(enumerator.Type) is { } type
            && type.Arguments.Length == 1
            && WellKnownBclMembers.IsKeyValuePair(type.Arguments[0]))
        {
            return true;
        }

        var source = SemanticDefinitions.Deref(enumerator, definitions);
        if (source is SemanticExpression.Call getter
            && IsGetEnumerator(getter.DisplayName, getter.Method?.Name)
            && getter.Receiver is { } receiver
            && CollectionType(receiver, definitions) is { } collection)
        {
            if (collection.Arguments.Length == 2
                && WellKnownBclMembers.IsKeyValuePair(collection.Arguments[1]))
            {
                return true;
            }

            if (collection.Arguments.Length == 1
                && WellKnownBclMembers.IsKeyValuePair(collection.Arguments[0]))
            {
                return true;
            }
        }

        return CurrentType(enumerator, enumerator.Type, definitions, lookup: null) is TypeConstraint.ManagedValue
            {
                Type: { } current
            }
            && WellKnownBclMembers.IsKeyValuePair(current);
    }

    private static bool IsCurrentExtract(SemanticExpression expression)
    {
        var value = PeelConversion(expression);
        return value switch
        {
            SemanticExpression.Call { DisplayName: "get_Current" } => true,
            SemanticExpression.Call
            {
                DisplayName: "get_Key" or "get_Value",
                Receiver: { } receiver
            } => IsCurrentExtract(receiver),
            SemanticExpression.Field { Key.Name: "Current" or "Key" or "Value" } field =>
                field.Key.Name == "Current"
                || field.Receiver is { } host && IsCurrentExtract(host),
            _ => false
        };
    }

    /// <summary>
    /// 值类型 enumerator 会被 il2cpp 再 store 一份到栈上，给 finally 的
    /// <c>Dispose</c> 用。源码 foreach 已经有那颗局部，栈副本是 EH 记账。
    /// 嵌套 foreach 会溅出多份：按 <c>fp+off</c> 各记各的，不再要求全方法只有一个
    /// MoveNext 接收者。
    /// </summary>
    private static SemanticMethod DropEnumeratorSpill(
        SemanticMethod method,
        IReadOnlyList<EnumeratorSpill> spills,
        IReadOnlySet<int> frameLocals,
        out int folded)
    {
        folded = 0;
        var enumerators = MoveNextReceivers(method);
        var getterLocals = GetEnumeratorLocalIds(method);
        if (enumerators.Count == 0 && spills.Count == 0 && getterLocals.Count == 0)
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var kept = block.Statements
                .Where(statement => !IsEnumeratorStackSpill(statement, enumerators, definitions, frameLocals)
                    && !IsEnumeratorCookieStore(statement, spills, definitions, frameLocals)
                    && !IsRedundantEnumeratorSretCopy(statement, definitions, frameLocals, getterLocals)
                    && !IsEnumeratorSelfPairStore(statement, getterLocals)
                    && !IsRethrownExceptionSpill(statement, method, getterLocals)
                    && !IsDiscardedCurrentProbe(statement, getterLocals))
                .ToImmutableArray();
            if (kept.Length == block.Statements.Length)
            {
                continue;
            }

            folded += block.Statements.Length - kept.Length;
            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                kept,
                block.ExceptionSuccessors);
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// <c>enumerator = collection.GetEnumerator()</c> 已经是整颗返回值。
    /// 后面把 sret 缓冲再 <c>stp</c> 进 <c>enumerator._dictionary</c> /
    /// <c>_getEnumeratorRetType</c> 只是同一份拷贝。2020–6000 的值类型
    /// 枚举器都这样从栈上再抄一次。
    /// </summary>
    private static bool IsRedundantEnumeratorSretCopy(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals,
        IReadOnlySet<int> getterLocals)
    {
        if (statement is SemanticStatement.StoreIntrinsic store
            && TryStoredDestination(store, out var destination, out var values)
            && EnumeratorRoot(destination) is SemanticExpression.Local storedRoot
            && getterLocals.Contains(storedRoot.Id)
            && values.Any(value => IsFrameDerivedValue(value, definitions, frameLocals)))
        {
            return true;
        }

        return statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Field field,
            Value: { } assigned
        }
            && EnumeratorRoot(field) is SemanticExpression.Local assignedRoot
            && getterLocals.Contains(assignedRoot.Id)
            && IsFrameDerivedValue(assigned, definitions, frameLocals);
    }

    /// <summary>
    /// <c>stp xzr, &amp;enumerator, [sp]</c> 被收成写进枚举器自己的字段。
    /// 一路是 0、一路是这颗枚举器，源码没有这种自赋值。2020–6000 的
    /// foreach finally cookie 都是这一对。
    /// </summary>
    private static bool IsEnumeratorSelfPairStore(
        SemanticStatement statement,
        IReadOnlySet<int> getterLocals)
    {
        if (statement is not SemanticStatement.StoreIntrinsic store
            || !TryStoredDestination(store, out var destination, out var values)
            || EnumeratorRoot(destination) is not SemanticExpression.Local root
            || !getterLocals.Contains(root.Id))
        {
            return false;
        }

        var sawSelf = false;
        foreach (var value in values)
        {
            if (IsIntegerZero(value))
            {
                continue;
            }

            if (EnumeratorRoot(value) is SemanticExpression.Local other && other.Id == root.Id)
            {
                sawSelf = true;
                continue;
            }

            return false;
        }

        return sawSelf;
    }

    /// <summary>
    /// catch 里把异常对象写进枚举器字段再 <c>throw</c> 同一个对象。
    /// 那是 personality 把异常溅到和枚举器重叠的栈槽上，不是用户赋值。
    /// </summary>
    private static bool IsRethrownExceptionSpill(
        SemanticStatement statement,
        SemanticMethod method,
        IReadOnlySet<int> getterLocals)
    {
        if (statement is not SemanticStatement.StoreIntrinsic store
            || !TryStoredDestination(store, out var destination, out var values)
            || values.Count != 1
            || values[0] is not SemanticExpression.Local thrown
            || EnumeratorRoot(destination) is not SemanticExpression.Local root
            || root.Id == thrown.Id
            || !getterLocals.Contains(root.Id)
            || destination is not SemanticExpression.Field)
        {
            return false;
        }

        return method.Blocks
            .SelectMany(block => block.Statements)
            .Any(item => item is SemanticStatement.Throw { Value: SemanticExpression.Local local }
                && local.Id == thrown.Id);
    }

    /// <summary>
    /// <c>GetEnumerator</c> 之后丢掉的 <c>get_Current()</c> 是 sret 拷贝被看成取值。
    /// 结果没人读，源码的 foreach 不会先取一次 Current。
    /// </summary>
    private static bool IsDiscardedCurrentProbe(
        SemanticStatement statement,
        IReadOnlySet<int> getterLocals) =>
        statement is SemanticStatement.Expression
        {
            Value: SemanticExpression.Call
            {
                DisplayName: "get_Current",
                Receiver: SemanticExpression.Local receiver,
                StructureReturn: null
            }
        }
        && getterLocals.Contains(receiver.Id);

    private static bool IsIntegerZero(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value) && value == 0;

    private static HashSet<int> GetEnumeratorLocalIds(SemanticMethod method)
    {
        var ids = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: { } value
                }
                && PeelConversion(value) is SemanticExpression.Call getter
                && IsGetEnumerator(getter.DisplayName, getter.Method?.Name))
            {
                ids.Add(local.Id);
            }
        }

        return ids;
    }

    private static bool TryStoredDestination(
        SemanticStatement.StoreIntrinsic store,
        out SemanticExpression destination,
        out IReadOnlyList<SemanticExpression> values)
    {
        destination = null!;
        values = [];
        if (store.Arguments.Length < 2)
        {
            return false;
        }

        if (SemanticConstants.TryInt64(store.Arguments[^1], out _) && store.Arguments.Length >= 3)
        {
            destination = store.Arguments[^2];
            values = store.Arguments.Take(store.Arguments.Length - 2).ToArray();
            return true;
        }

        destination = store.Arguments[^1];
        values = store.Arguments.Take(store.Arguments.Length - 1).ToArray();
        return true;
    }

    private static SemanticExpression? EnumeratorRoot(SemanticExpression expression)
    {
        var current = expression;
        for (var depth = 0; depth < 6; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Field { Receiver: { } receiver }:
                    current = receiver;
                    continue;
                case SemanticExpression.Local or SemanticExpression.Parameter:
                    return current;
                default:
                    return null;
            }
        }

        return null;
    }

    private static bool IsFrameDerivedValue(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals)
    {
        var current = expression;
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Unary unary)
            {
                current = unary.Operand;
                continue;
            }

            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: >= 1
                } load
                && IsFrameSlot(load.Arguments[0], definitions, frameLocals))
            {
                return true;
            }

            if (IsFrameSlot(current, definitions, frameLocals))
            {
                return true;
            }

            if (current is SemanticExpression.Local local
                && definitions.TryGetValue(local.Id, out var defined)
                && !ReferenceEquals(defined, current))
            {
                current = defined;
                continue;
            }

            return false;
        }

        return false;
    }

    private static bool IsEnumeratorStackSpill(
        SemanticStatement statement,
        IReadOnlyList<SemanticExpression> enumerators,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals) =>
        statement is SemanticStatement.StoreIntrinsic
        {
            Name: "store.compound" or "store.unknown",
            Arguments: { Length: >= 2 } arguments
        }
        && arguments.Any(argument => IsTrackedEnumerator(argument, enumerators, definitions))
        && arguments.Any(argument => IsFrameSlot(argument, definitions, frameLocals));

    private static bool IsEnumeratorCookieStore(
        SemanticStatement statement,
        IReadOnlyList<EnumeratorSpill> spills,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals) =>
        statement is SemanticStatement.StoreIntrinsic store
        && TryParseFrameStore(store, out var value, out var leftover, out var destination, out var offset)
        && TryFrameSlot(destination, definitions, frameLocals, out var frameId, out var extra)
        && TryEnumeratorCookie(
            value,
            leftover,
            frameId,
            extra + offset,
            definitions,
            frameLocals,
            out var innerOffset,
            out _)
        && spills.Any(spill =>
            !spill.Cookie
            && spill.FrameId == frameId
            && spill.Offset == innerOffset);

    /// <summary>
    /// AAPCS64 <c>stp Xt1, Xt2, [fp, #imm]</c> 第二路在 <c>imm+8</c>。
    /// 2020–6000 的 Android/iOS il2cpp 几乎都是 ARM64；32 位的成对 <c>str</c>
    /// 走 3 参数 <c>store.unknown(enumerator, fp, off)</c>，不走这条 stride。
    /// </summary>
    private const long Arm64PairStride = 8;

    /// <param name="Block">写这一格的语句所在块；不知道时为 -1。</param>
    /// <param name="Index">那条语句在块里的下标。</param>
    private readonly record struct EnumeratorSpill(
        int FrameId,
        long Offset,
        SemanticExpression Enumerator,
        bool Cookie = false,
        int Block = -1,
        int Index = -1);

    /// <summary>一次读所在的位置，以及判到达定义要用的支配集与块表（与收集溅槽时是同一份方法）。</summary>
    private sealed record SpillReadSite(
        int Block,
        int Index,
        Dictionary<int, HashSet<int>> Dominators,
        Dictionary<int, SemanticBlock> Blocks);

    private static List<EnumeratorSpill> CollectEnumeratorSpills(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals)
    {
        var enumerators = MoveNextReceivers(method);
        AddGetEnumeratorTargets(method, enumerators);
        var spills = new List<EnumeratorSpill>();
        if (enumerators.Count == 0)
        {
            return spills;
        }

        foreach (var block in method.Blocks)
        {
            SemanticExpression? lastEnumerator = null;
            for (var position = 0; position < block.Statements.Length; position++)
            {
                var statement = block.Statements[position];
                if (TryAssignedEnumerator(statement, enumerators, definitions, out var assigned))
                {
                    lastEnumerator = assigned;
                }
                else if (TryMoveNextReceiver(statement, out var moving)
                    && moving is SemanticExpression.Local or SemanticExpression.Parameter)
                {
                    lastEnumerator = PeelEnumerator(moving);
                }

                if (statement is not SemanticStatement.StoreIntrinsic store
                    || !TryParseFrameStore(store, out var value, out var leftover, out var destination, out var offset)
                    || !TryFrameSlot(destination, definitions, frameLocals, out var frameId, out var extra))
                {
                    continue;
                }

                var slot = extra + offset;
                if (IsTrackedEnumerator(value, enumerators, definitions))
                {
                    spills.Add(new EnumeratorSpill(frameId, slot, PeelEnumerator(value), Block: block.Id, Index: position));
                }

                if (leftover is not null
                    && IsTrackedEnumerator(leftover, enumerators, definitions))
                {
                    spills.Add(new EnumeratorSpill(
                        frameId,
                        slot + Arm64PairStride,
                        PeelEnumerator(leftover),
                        Block: block.Id,
                        Index: position));
                }

                // finally cookie：`stp xzr, &slot, [fp, #off]`。槽里才是 enumerator，
                // cookie 那一格是槽地址。只认本块里刚拿到的 GetEnumerator，
                // 免得把 catch 里 fp+8 的 personality 当成 Dispose。
                if (lastEnumerator is { } enumerator
                    && TryEnumeratorCookie(
                        value,
                        leftover,
                        frameId,
                        slot,
                        definitions,
                        frameLocals,
                        out var innerOffset,
                        out var cookieOffset))
                {
                    spills.Add(new EnumeratorSpill(frameId, innerOffset, enumerator, Block: block.Id, Index: position));
                    spills.Add(new EnumeratorSpill(frameId, cookieOffset, enumerator, Cookie: true, Block: block.Id, Index: position));
                }
            }
        }

        return spills;
    }

    private static bool TryAssignedEnumerator(
        SemanticStatement statement,
        IReadOnlyList<SemanticExpression> enumerators,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression enumerator)
    {
        enumerator = null!;
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local or SemanticExpression.Parameter,
                Value: { } value
            })
        {
            return false;
        }

        var target = PeelEnumerator(((SemanticStatement.Assign)statement).Target);
        if (IsTrackedEnumerator(target, enumerators, definitions)
            || IsTrackedEnumerator(value, enumerators, definitions)
            || PeelConversion(value) is SemanticExpression.Call getter
                && IsGetEnumerator(getter.DisplayName, getter.Method?.Name))
        {
            enumerator = target;
            return true;
        }

        return false;
    }

    private static bool TryEnumeratorCookie(
        SemanticExpression value,
        SemanticExpression? leftover,
        int frameId,
        long storeOffset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals,
        out long innerOffset,
        out long cookieOffset)
    {
        innerOffset = 0;
        cookieOffset = 0;
        if (leftover is not null
            && TryFrameSlot(leftover, definitions, frameLocals, out var leftoverFrame, out innerOffset)
            && leftoverFrame == frameId
            && IsZeroLike(value))
        {
            cookieOffset = storeOffset + Arm64PairStride;
            return innerOffset != cookieOffset;
        }

        if (TryFrameSlot(value, definitions, frameLocals, out var valueFrame, out innerOffset)
            && valueFrame == frameId)
        {
            cookieOffset = storeOffset;
            return innerOffset != cookieOffset;
        }

        return false;
    }

    private static bool IsZeroLike(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value) && value == 0
        || FramePointerAddressFolding.IsZeroLikeBase(expression);

    /// <summary>
    /// finally / catch 里的 <c>load.unknown(fp, off)</c> 就是溅出去的那份 enumerator。
    /// <c>store.compound(0, en, fp, 24)</c> 是 <c>stp xzr, en, [fp, #24]</c>，
    /// 指针在 <c>fp+32</c>。再套一层无偏移 <c>load.unknown</c> 是引用类型走
    /// <c>IDisposable</c> 的剥指针，不是 Current。
    /// </summary>
    private static SemanticMethod RecoverSpilledEnumeratorUses(
        SemanticMethod method,
        IReadOnlyList<EnumeratorSpill> spills,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals,
        out int folded)
    {
        folded = 0;
        if (spills.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var count = 0;
        var dominators = SemanticDominators.WithExceptionEdges(method);
        var blocks = method.Blocks.ToDictionary(item => item.Id);
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var position = 0; position < block.Statements.Length; position++)
            {
                var statement = block.Statements[position];
                var site = new SpillReadSite(block.Id, position, dominators, blocks);
                var next = SemanticExpressionRewrite.Statement(
                    statement,
                    expression =>
                    {
                        if (!TryRecoverSpilledEnumerator(
                            expression,
                            spills,
                            definitions,
                            frameLocals,
                            out var recovered,
                            site))
                        {
                            return expression;
                        }

                        count++;
                        return recovered;
                    });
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

        folded = count;
        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// cookie store 可能在上一轮已经被删掉，catch 里只剩
    /// <c>load.unknown(load.unknown(fp, off))</c>。这是 finally 用槽地址再读 enumerator，
    /// 不是 Current。有多个 foreach 时认最先拿到的那份（外层）。
    /// </summary>
    private static SemanticMethod RecoverOrphanedFrameCookies(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals,
        out int folded)
    {
        folded = 0;
        if (FirstReferenceEnumerator(method) is not { } enumerator)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var count = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = SemanticExpressionRewrite.Statement(
                    statement,
                    expression =>
                    {
                        if (expression is not SemanticExpression.RuntimeIntrinsic
                            {
                                Name: "load.unknown" or "load.compound",
                                Arguments.Length: >= 1
                            } load
                            || !IsZeroOffsetLoad(load)
                            || !IsFrameCookieLoad(load.Arguments[0], definitions, frameLocals))
                        {
                            return expression;
                        }

                        count++;
                        return enumerator;
                    });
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

        folded = count;
        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticExpression? FirstReferenceEnumerator(SemanticMethod method)
    {
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local or SemanticExpression.Parameter,
                    Value: { } value
                }
                && PeelConversion(value) is SemanticExpression.Call getter
                && IsGetEnumerator(getter.DisplayName, getter.Method?.Name)
                && PeelEnumerator(((SemanticStatement.Assign)statement).Target).Type
                    is TypeConstraint.ManagedReference)
            {
                return PeelEnumerator(((SemanticStatement.Assign)statement).Target);
            }
        }

        SemanticExpression? found = null;
        foreach (var receiver in MoveNextReceivers(method))
        {
            if (receiver.Type is not TypeConstraint.ManagedReference)
            {
                continue;
            }

            if (found is null)
            {
                found = receiver;
                continue;
            }

            if (!SameEnumerator(found, receiver))
            {
                return found;
            }
        }

        return found;
    }

    /// <summary>
    /// foreach 结束臂：<c>if (!en.MoveNext()) { d = load.unknown(fp+off); d.Dispose(); }</c>。
    /// 槽地址常是拷贝局部，store 可能已被上一轮删掉；Dispose 的接收者就是刚刚
    /// MoveNext 的那份 enumerator。2020–6000 的 foreach finally 都是这个形状。
    /// </summary>
    private static SemanticMethod FoldMoveNextExitDispose(
        SemanticMethod method,
        out int folded)
    {
        folded = 0;
        var definitions = SemanticDefinitions.Collect(method);
        var frameLocals = CollectFrameLocals(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                || !TryMoveNextPolarity(branch.Condition, definitions, out var enumerator, out var trueWhenMoving))
            {
                continue;
            }

            var done = trueWhenMoving ? branch.FalseBlock : branch.TrueBlock;
            foreach (var arm in GotoChain(done, blocks, 8))
            {
                var current = rewritten.GetValueOrDefault(arm.Id, arm);
                var next = RewriteIDisposableFrameLoads(
                    current,
                    enumerator,
                    definitions,
                    frameLocals,
                    blocks,
                    SemanticLayoutHelper.CoreLibAssembly(method),
                    out var count);
                if (count == 0)
                {
                    continue;
                }

                folded += count;
                rewritten[arm.Id] = next;
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// catch / finally 里的 <c>load.unknown(fp+off).Dispose()</c> 常常不在
    /// MoveNext 的假臂上（Itanium 落地点是普通调用，没有异常边）。沿前驱找
    /// 最近一次 MoveNext，那就是这份 enumerator。
    /// </summary>
    private static SemanticMethod RecoverDominatingMoveNextDispose(
        SemanticMethod method,
        out int folded)
    {
        folded = 0;
        var definitions = SemanticDefinitions.Collect(method);
        var frameLocals = CollectFrameLocals(method);
        var predecessors = AllPredecessors(method);
        var blocks = method.Blocks.ToDictionary(item => item.Id);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (NearestMoveNextReceiver(block, method, predecessors, definitions) is not { } enumerator)
            {
                continue;
            }

            var next = RewriteIDisposableFrameLoads(
                block,
                enumerator,
                definitions,
                frameLocals,
                blocks,
                SemanticLayoutHelper.CoreLibAssembly(method),
                out var count);
            if (count == 0)
            {
                continue;
            }

            folded += count;
            rewritten[block.Id] = next;
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static IEnumerable<SemanticBlock> GotoChain(
        int start,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int hops)
    {
        var seen = new HashSet<int>();
        var current = start;
        for (var hop = 0; hop < hops && seen.Add(current) && blocks.TryGetValue(current, out var block); hop++)
        {
            yield return block;
            if (block.Statements.LastOrDefault() is not SemanticStatement.Branch branch)
            {
                yield break;
            }

            current = branch.TargetBlock;
        }
    }

    private static Dictionary<int, HashSet<int>> NormalPredecessors(SemanticMethod method)
    {
        var predecessors = new Dictionary<int, HashSet<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (!predecessors.TryGetValue(successor, out var set))
                {
                    set = [];
                    predecessors[successor] = set;
                }

                set.Add(block.Id);
            }
        }

        return predecessors;
    }

    /// <summary>
    /// Itanium 落地点常只有 <c>exc B*</c>，没有语句边。catch 里的 cookie
    /// Dispose 要沿着异常前驱才能找到刚做过的 MoveNext。
    /// </summary>
    private static Dictionary<int, HashSet<int>> AllPredecessors(SemanticMethod method)
    {
        var predecessors = NormalPredecessors(method);
        foreach (var block in method.Blocks)
        {
            if (block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                continue;
            }

            foreach (var successor in block.ExceptionSuccessors)
            {
                if (!predecessors.TryGetValue(successor, out var set))
                {
                    set = [];
                    predecessors[successor] = set;
                }

                set.Add(block.Id);
            }
        }

        return predecessors;
    }

    private static bool ReachingDefIsFrameLoad(
        SemanticExpression.Local local,
        SemanticBlock start,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals)
    {
        if (LastAssignTo(start, local.Id) is { } here)
        {
            return IsFramePointerLoad(PeelConversion(here), definitions, frameLocals, start, blocks);
        }

        return TryReachingFrameAddress(local, start, blocks, definitions, frameLocals, out _);
    }

    private static bool ReachingDefIsEnumerator(
        SemanticExpression.Local local,
        SemanticExpression enumerator,
        SemanticBlock start,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        if (LastAssignTo(start, local.Id) is { } here)
        {
            return SameEnumerator(PeelEnumerator(here), PeelEnumerator(enumerator)) && !IsAsCast(here);
        }

        var predecessors = new Dictionary<int, List<int>>();
        foreach (var block in blocks.Values)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (!predecessors.TryGetValue(successor, out var incoming))
                {
                    incoming = [];
                    predecessors[successor] = incoming;
                }

                incoming.Add(block.Id);
            }
        }

        var pending = new Queue<int>();
        var seen = new HashSet<int> { start.Id };
        if (predecessors.TryGetValue(start.Id, out var roots))
        {
            foreach (var id in roots)
            {
                pending.Enqueue(id);
            }
        }

        // 所有前驱路径到达的定义必须一致指向同一份 enumerator：
        // 若共享 Dispose 块同时汇合了两个不同 foreach 的枚举器（如 JsonValidatingReader.get_CurrentMemberSchemas 的
        // B540: x21 = x0#6249 与 B615: x21 = x0#1763），只看 BFS 第一个命中的前驱会错把多态 Dispose 改写死成单份枚举器，
        // 既造成静默错码又在另一臂产生未定义局部。
        var foundAny = false;
        var expanded = 0;
        while (pending.Count > 0)
        {
            var id = pending.Dequeue();
            if (!seen.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            if (LastAssignTo(block, local.Id) is { } value)
            {
                if (!SameEnumerator(PeelEnumerator(value), PeelEnumerator(enumerator)) || IsAsCast(value))
                {
                    return false;
                }

                foundAny = true;
                continue;
            }

            if (++expanded > 16 || !predecessors.TryGetValue(id, out var next) || next.Count == 0)
            {
                return false;
            }

            foreach (var predecessor in next)
            {
                pending.Enqueue(predecessor);
            }
        }

        return foundAny;
    }

    /// <summary>
    /// 接收者已经是 <c>en as IDisposable</c>：非泛型 foreach 的 C# 展开就是这个形状
    /// （<c>IDisposable d = e as IDisposable; if (d != null) d.Dispose();</c>），不是帧槽残留，
    /// 不能再改写成 <c>en.Dispose()</c>——非泛型枚举器的静态类型上没有 Dispose。
    /// </summary>
    private static bool IsAsCast(SemanticExpression value) =>
        PeelConversion(value) is SemanticExpression.Unary { Operator: "as" };

    private static SemanticExpression? NearestMoveNextReceiver(
        SemanticBlock block,
        SemanticMethod method,
        IReadOnlyDictionary<int, HashSet<int>> predecessors,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (LastMoveNextInBlock(block, definitions) is { } local)
        {
            return local;
        }

        var pending = new Queue<int>();
        var seen = new HashSet<int> { block.Id };
        if (predecessors.TryGetValue(block.Id, out var incoming))
        {
            foreach (var id in incoming)
            {
                pending.Enqueue(id);
            }
        }

        var blocks = method.Blocks.ToDictionary(item => item.Id);
        // 必须检查所有可达前驱路径上的最近 MoveNext 接收者是否唯一；
        // 若两条前驱路径各自来自不同 foreach 的枚举器（尾部合并的共享 Dispose），绝不能按 BFS 顺序任选其一。
        SemanticExpression? agreed = null;
        for (var hop = 0; hop < 32 && pending.Count > 0; hop++)
        {
            var id = pending.Dequeue();
            if (!seen.Add(id) || !blocks.TryGetValue(id, out var predecessor))
            {
                continue;
            }

            if (LastMoveNextInBlock(predecessor, definitions) is { } receiver)
            {
                if (agreed is null)
                {
                    agreed = receiver;
                }
                else if (!SameEnumerator(agreed, receiver))
                {
                    return null;
                }

                continue;
            }

            if (predecessors.TryGetValue(id, out var next))
            {
                foreach (var predecessorId in next)
                {
                    pending.Enqueue(predecessorId);
                }
            }
        }

        return agreed;
    }

    private static SemanticExpression? LastMoveNextInBlock(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        SemanticExpression? found = null;
        foreach (var statement in block.Statements)
        {
            if (TryMoveNextReceiver(statement, definitions, out var receiver)
                && receiver is SemanticExpression.Local or SemanticExpression.Parameter)
            {
                found = PeelEnumerator(receiver);
            }
        }

        return found;
    }

    private static bool TryMoveNextPolarity(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression enumerator,
        out bool trueWhenMoving)
    {
        enumerator = null!;
        trueWhenMoving = true;
        var value = PeelConversion(condition);
        if (value is SemanticExpression.Unary { Operator: "!" or "not" or "lnot" } negated
            && TryMoveNextReceiver(negated.Operand, definitions, out enumerator))
        {
            trueWhenMoving = false;
            return true;
        }

        if (value is SemanticExpression.Binary { Operator: "==" or "eq" or "!=" or "ne" } comparison
            && TryMoveNextReceiver(comparison.Left, definitions, out enumerator)
            && SemanticConstants.TryInt64(comparison.Right, out var right))
        {
            var equalsZero = right == 0;
            trueWhenMoving = comparison.Operator is "!=" or "ne" ? equalsZero : !equalsZero;
            return true;
        }

        if (value is SemanticExpression.Binary { Operator: "==" or "eq" or "!=" or "ne" } swapped
            && TryMoveNextReceiver(swapped.Right, definitions, out enumerator)
            && SemanticConstants.TryInt64(swapped.Left, out var left))
        {
            var equalsZero = left == 0;
            trueWhenMoving = swapped.Operator is "!=" or "ne" ? equalsZero : !equalsZero;
            return true;
        }

        if (TryMoveNextReceiver(value, definitions, out enumerator))
        {
            trueWhenMoving = true;
            return true;
        }

        return false;
    }

    private static SemanticBlock RewriteIDisposableFrameLoads(
        SemanticBlock block,
        SemanticExpression enumerator,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        string coreLib,
        out int folded)
    {
        folded = 0;
        var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
        var rebound = new HashSet<int>();
        var changed = false;
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Assign assign
                && IsFramePointerLoad(
                    PeelConversion(assign.Value),
                    definitions,
                    frameLocals,
                    block,
                    blocks)
                && (IsIDisposableBinding(assign)
                    || LocalUsedAsDispose(block, assign.Target)
                    || LocalDisposedAfterNullCheck(block, assign.Target, blocks)))
            {
                statements.Add(assign with { Value = enumerator });
                if (assign.Target is SemanticExpression.Local local)
                {
                    rebound.Add(local.Id);
                }

                folded++;
                changed = true;
                continue;
            }

            if (statement is SemanticStatement.Expression expression
                && expression.Value is SemanticExpression.Call call
                && IsDisposeName(call.DisplayName, call.Method?.Name)
                && call.Receiver is { } receiver
                && (IsFramePointerLoad(PeelConversion(receiver), definitions, frameLocals)
                    || receiver is SemanticExpression.Local disposed
                        && (rebound.Contains(disposed.Id)
                            || ReachingDefIsFrameLoad(
                                disposed,
                                block,
                                blocks,
                                definitions,
                                frameLocals)
                            || ReachingDefIsEnumerator(
                                disposed,
                                enumerator,
                                block,
                                blocks))))
            {
                statements.Add(expression with
                {
                    Value = DisposeCall(enumerator, coreLib, expression.Evidence)
                });
                folded++;
                changed = true;
                continue;
            }

            statements.Add(statement);
        }

        return changed
            ? new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors)
            : block;
    }

    private static bool IsIDisposableBinding(SemanticStatement.Assign assign)
    {
        if (IsIDisposableType(assign.Target.Type) || IsIDisposableType(assign.Value.Type))
        {
            return true;
        }

        var value = assign.Value;
        return value is SemanticExpression.Unary { Operator: "cast" or "as" or "conv" } unary
                && IsIDisposableType(unary.Type)
            || PeelConversion(value) is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "castclass" or "isinst" or "abi.return_cast"
                } cast
                && IsIDisposableType(cast.Type);
    }

    private static bool IsIDisposableType(TypeConstraint type) =>
        ManagedType(type) is { } key
        && (key.Name is "IDisposable" or "IEnumerator" or "IEnumerator`1"
            || key.Name.Contains("IEnumerator", StringComparison.Ordinal));

    private static bool IsDisposeName(string? display, string? method) =>
        string.Equals(display, "Dispose", StringComparison.Ordinal)
        || string.Equals(method, "Dispose", StringComparison.Ordinal)
        || display is { } name && name.EndsWith(".Dispose", StringComparison.Ordinal);

    private static bool IsFramePointerLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals) =>
        IsFramePointerLoad(expression, definitions, frameLocals, block: null, blocks: null);

    private static bool IsFramePointerLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals,
        SemanticBlock? block,
        IReadOnlyDictionary<int, SemanticBlock>? blocks) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.unknown" or "load.compound",
            Arguments.Length: >= 1
        } load
        && (IsFrameCookieLoad(load.Arguments[0], definitions, frameLocals)
            || TryFrameSlotFromLoad(load, definitions, frameLocals, out _, out var offset)
                && offset != 0
            || TryFrameSlot(load.Arguments[0], definitions, frameLocals, out _, out offset)
                && offset != 0
            || block is { }
                && blocks is { }
                && TryReachingFrameAddress(
                    load.Arguments[0],
                    block,
                    blocks,
                    definitions,
                    frameLocals,
                    out offset)
                && offset != 0);

    private static bool LocalUsedAsDispose(SemanticBlock block, SemanticExpression target)
    {
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call call
                }
                && IsDisposeName(call.DisplayName, call.Method?.Name)
                && call.Receiver is { } receiver
                && SameEnumerator(PeelEnumerator(receiver), PeelEnumerator(target)))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// foreach finally 的标准拆块：<c>x = load(slot); if (x == null) skip; x.Dispose()</c>。
    /// Dispose 在后继块，源码没有这颗帧负载。
    /// </summary>
    private static bool LocalDisposedAfterNullCheck(
        SemanticBlock block,
        SemanticExpression target,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        if (block.Statements.LastOrDefault() is SemanticStatement.Branch jump)
        {
            return GotoChain(jump.TargetBlock, blocks, 4).Any(item => LocalUsedAsDispose(item, target));
        }

        if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
            || !IsNullCheck(branch.Condition, target, out var nullIsTrue))
        {
            return false;
        }

        var disposeArm = nullIsTrue ? branch.FalseBlock : branch.TrueBlock;
        return blocks.TryGetValue(disposeArm, out var arm)
            && (LocalUsedAsDispose(arm, target)
                || GotoChain(disposeArm, blocks, 3).Any(item => LocalUsedAsDispose(item, target)));
    }

    private static bool IsNullCheck(
        SemanticExpression condition,
        SemanticExpression target,
        out bool nullIsTrue)
    {
        nullIsTrue = false;
        if (condition is not SemanticExpression.Binary
            {
                Operator: "==" or "!=" or "eq" or "ne"
            } comparison)
        {
            return false;
        }

        var peeled = PeelEnumerator(target);
        SemanticExpression other;
        if (SameEnumerator(PeelEnumerator(comparison.Left), peeled))
        {
            other = comparison.Right;
        }
        else if (SameEnumerator(PeelEnumerator(comparison.Right), peeled))
        {
            other = comparison.Left;
        }
        else
        {
            return false;
        }

        if (!IsNullLike(other))
        {
            return false;
        }

        nullIsTrue = comparison.Operator is "==" or "eq";
        return true;
    }

    private static bool IsNullLike(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null or 0 or 0L or 0UL or 0U }
        || expression is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" };

    private static bool IsFrameCookieLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.unknown" or "load.compound"
        } load
        && TryFrameSlotFromLoad(load, definitions, frameLocals, out _, out var offset)
        && offset != 0
        && offset % Arm64PairStride == 0;

    private static bool TryRecoverSpilledEnumerator(
        SemanticExpression expression,
        IReadOnlyList<EnumeratorSpill> spills,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals,
        out SemanticExpression recovered,
        SpillReadSite? site = null)
    {
        recovered = null!;
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 1
            } load)
        {
            if (TryFrameSlotFromLoad(load, definitions, frameLocals, out var frameId, out var offset)
                && TrySpillAt(spills, frameId, offset, cookie: false, out recovered, site))
            {
                return true;
            }

            // load.unknown(load(fp, cookie)) / load.unknown(fp+inner)：cookie 是槽地址，
            // 再读一次才是 enumerator。内层 load 的类型还是 unknown，不能先要求
            // ManagedReference。
            if (IsZeroOffsetLoad(load)
                && TryCookiePeel(load.Arguments[0], spills, definitions, frameLocals, out recovered))
            {
                return true;
            }

            if (IsReferenceEnumeratorPeel(load)
                && IsTrackedEnumerator(
                    load.Arguments[0],
                    [.. spills.Select(spill => spill.Enumerator)],
                    definitions))
            {
                recovered = PeelEnumerator(load.Arguments[0]);
                return true;
            }
        }

        return false;
    }

    private static bool IsZeroOffsetLoad(SemanticExpression.RuntimeIntrinsic load) =>
        load.Arguments.Length < 2
        || !SemanticConstants.TryInt64(load.Arguments[1], out var offset)
        || offset == 0;

    private static bool IsReferenceEnumeratorPeel(SemanticExpression.RuntimeIntrinsic load) =>
        IsZeroOffsetLoad(load)
        && PeelEnumerator(load.Arguments[0]).Type is TypeConstraint.ManagedReference;

    private static bool TrySpillAt(
        IReadOnlyList<EnumeratorSpill> spills,
        int frameId,
        long offset,
        out SemanticExpression enumerator) =>
        TrySpillAt(spills, frameId, offset, cookie: false, out enumerator)
        || TrySpillAt(spills, frameId, offset, cookie: true, out enumerator);

    /// <summary>
    /// 这一格里存的 enumerator。几个 foreach 共用一格（栈着色）、存过不止一个 enumerator 时，按读的位置取到达的那一次：
    /// 支配这次读的那几次写里最近的一次，且别的写都绕不过它到达这次读；不知道读在哪、或判不出来时不收。
    /// </summary>
    private static bool TrySpillAt(
        IReadOnlyList<EnumeratorSpill> spills,
        int frameId,
        long offset,
        bool cookie,
        out SemanticExpression enumerator,
        SpillReadSite? site = null)
    {
        enumerator = null!;
        var matching = spills
            .Where(spill => spill.FrameId == frameId && spill.Offset == offset && spill.Cookie == cookie)
            .ToList();
        if (matching.Count == 0)
        {
            return false;
        }

        if (matching.All(spill => ReferenceEquals(spill.Enumerator, matching[0].Enumerator)
            || SameEnumerator(spill.Enumerator, matching[0].Enumerator)))
        {
            enumerator = matching[0].Enumerator;
            return true;
        }

        if (site is null || matching.Any(spill => spill.Block < 0))
        {
            return false;
        }

        bool Dominates(EnumeratorSpill spill, int block, int index) =>
            spill.Block == block
                ? spill.Index < index
                : site.Dominators.TryGetValue(block, out var owners) && owners.Contains(spill.Block);
        var dominating = matching.Where(spill => Dominates(spill, site.Block, site.Index)).ToList();
        var nearest = dominating.FirstOrDefault(candidate =>
            dominating.All(other => other == candidate || Dominates(other, candidate.Block, candidate.Index)));
        if (nearest.Block < 0 || dominating.Count == 0)
        {
            return false;
        }

        foreach (var other in matching)
        {
            if (other != nearest
                && !SameEnumerator(other.Enumerator, nearest.Enumerator)
                && ReachesAvoiding(other, site, nearest))
            {
                return false;
            }
        }

        enumerator = nearest.Enumerator;
        return true;
    }

    /// <summary>从 <paramref name="from"/> 那次写出发、不经过 <paramref name="barrier"/> 那次写，能否走到读的位置。</summary>
    private static bool ReachesAvoiding(EnumeratorSpill from, SpillReadSite site, EnumeratorSpill barrier)
    {
        if (from.Block == site.Block && from.Index < site.Index)
        {
            return !(barrier.Block == site.Block && from.Index < barrier.Index && barrier.Index < site.Index);
        }

        if (from.Block == barrier.Block && from.Index < barrier.Index)
        {
            // 同块里那次写之后就是屏障：出块之前必经它。
            return false;
        }

        var seen = new HashSet<int>();
        var pending = new Stack<int>(Successors(site.Blocks, from.Block));
        while (pending.TryPop(out var id))
        {
            if (!seen.Add(id))
            {
                continue;
            }

            if (id == barrier.Block)
            {
                continue;
            }

            if (id == site.Block)
            {
                return true;
            }

            foreach (var next in Successors(site.Blocks, id))
            {
                pending.Push(next);
            }
        }

        return false;
    }

    private static IEnumerable<int> Successors(Dictionary<int, SemanticBlock> blocks, int id) =>
        blocks.TryGetValue(id, out var block)
            ? SemanticReachability.StatementSuccessors(block)
                .Concat(block.ExceptionSuccessors.IsDefaultOrEmpty ? [] : block.ExceptionSuccessors)
            : [];

    private static bool TryCookiePeel(
        SemanticExpression expression,
        IReadOnlyList<EnumeratorSpill> spills,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals,
        out SemanticExpression enumerator)
    {
        enumerator = null!;
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound"
            } load
            && TryFrameSlotFromLoad(load, definitions, frameLocals, out var frameId, out var offset)
            && TrySpillAt(spills, frameId, offset, cookie: true, out enumerator))
        {
            return true;
        }

        return TryFrameSlot(expression, definitions, frameLocals, out frameId, out offset)
            && TrySpillAt(spills, frameId, offset, cookie: false, out enumerator);
    }

    private static bool IsFrameSlot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals) =>
        TryFrameSlot(expression, definitions, frameLocals, out _, out _);

    private static bool IsStackSlot(SemanticExpression expression) =>
        IsNamedStackPointer(expression)
        || FramePointerAddressFolding.IsLostStackAllocation(expression)
        || FramePointerAddressFolding.IsFrameAddress(expression)
        || expression is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary
            && (IsStackSlot(binary.Left) || IsStackSlot(binary.Right));

    private static bool IsNamedStackPointer(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local { PreferredName: { } name }
                when name.Equals("sp", StringComparison.OrdinalIgnoreCase)
                    || name.Equals("wsp", StringComparison.OrdinalIgnoreCase)
                    || name.Equals("fp", StringComparison.OrdinalIgnoreCase)
                    || name.Equals("x29", StringComparison.OrdinalIgnoreCase) => true,
            SemanticExpression.Unknown { Reason: { } reason }
                when reason.Contains("sp", StringComparison.OrdinalIgnoreCase)
                    || reason.Contains("x29", StringComparison.OrdinalIgnoreCase) => true,
            _ => false
        };

    /// <summary>
    /// foreach 的 finally 会对栈上那份 enumerator 调 <c>Dispose</c>。helper 对不上时
    /// 落成 <c>call.unknown(fp+off, …)</c>，源码 foreach 里看不见这句。前面几轮循环
    /// 已经收成 <c>enumerator.Dispose()</c> 时，最后一轮不该留下 invoke。
    /// </summary>
    private static SemanticMethod FoldSpilledDispose(
        SemanticMethod method,
        IReadOnlyList<EnumeratorSpill> spills,
        IReadOnlySet<int> frameLocals,
        out int folded)
    {
        folded = 0;
        var unique = UniqueMoveNextReceiver(method);
        if (unique is null && spills.Count == 0)
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Expression expression
                    && TrySpilledDispose(
                        expression.Value,
                        unique,
                        spills,
                        definitions,
                        frameLocals,
                        out var enumerator))
                {
                    statements.Add(expression with
                    {
                        Value = DisposeCall(enumerator, SemanticLayoutHelper.CoreLibAssembly(method), expression.Evidence)
                    });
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

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static bool TrySpilledDispose(
        SemanticExpression expression,
        SemanticExpression? unique,
        IReadOnlyList<EnumeratorSpill> spills,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals,
        out SemanticExpression enumerator)
    {
        enumerator = null!;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "call.indirect",
                Arguments.Length: >= 1 and <= 3
            } intrinsic)
        {
            return false;
        }

        if (intrinsic.Arguments.Any(argument =>
            argument is SemanticExpression.RuntimeIntrinsic { Name: var name }
            && (name.StartsWith("metadata.method:", StringComparison.Ordinal)
                || name.StartsWith("metadata.candidate:", StringComparison.Ordinal))))
        {
            return false;
        }

        var address = intrinsic.Arguments[0];
        if (TryFrameSlot(address, definitions, frameLocals, out var frameId, out var offset)
            && TrySpillAt(spills, frameId, offset, cookie: false, out enumerator))
        {
            return true;
        }

        if (address is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound"
            } load
            && TryFrameSlotFromLoad(load, definitions, frameLocals, out frameId, out offset)
            && TrySpillAt(spills, frameId, offset, cookie: false, out enumerator))
        {
            return true;
        }

        // 没有记到 store 时保持原来的「唯一 enumerator + 帧地址」启发式，
        // 有多份溅槽就只认对得上的 off，避免把 catch 里 fp+8 的 personality
        // 收成 Dispose。
        if (unique is not null
            && spills.Count == 0
            && IsEnumeratorSpillAddress(address, unique))
        {
            enumerator = unique;
            return true;
        }

        return false;
    }

    private static bool IsEnumeratorSpillAddress(
        SemanticExpression expression,
        SemanticExpression enumerator) =>
        IsStackSlot(expression)
        || expression is SemanticExpression.Binary
            {
                Operator: "+" or "add" or "-" or "sub"
            } binary
            && (SemanticConstants.TryInt64(binary.Left, out _)
                && binary.Right is SemanticExpression.Local right
                && !SameEnumerator(right, enumerator)
                || SemanticConstants.TryInt64(binary.Right, out _)
                    && binary.Left is SemanticExpression.Local left
                    && !SameEnumerator(left, enumerator));

    private static SemanticExpression DisposeCall(
        SemanticExpression enumerator,
        string coreLib,
        EvidenceSet evidence)
    {
        var type = enumerator.Type switch
        {
            TypeConstraint.ManagedValue { Type: { } key } => key,
            TypeConstraint.ManagedReference { Type: { } key } => key,
            _ => new TypeKey(coreLib, "System", "IDisposable")
        };
        return new SemanticExpression.Call(
            new MethodKey(type, "Dispose"),
            "Dispose",
            enumerator,
            [],
            CallDispatch.Direct,
            new TypeConstraint.ManagedValue(
                new TypeKey(coreLib, "System", "Void"),
                evidence),
            evidence);
    }

    private static SemanticExpression? UniqueMoveNextReceiver(SemanticMethod method)
    {
        var receivers = MoveNextReceivers(method);
        return receivers.Count == 1 ? receivers[0] : null;
    }

    private static List<SemanticExpression> MoveNextReceivers(SemanticMethod method)
    {
        var found = new List<SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (!TryMoveNextReceiver(statement, out var receiver)
                || receiver is not SemanticExpression.Local
                    and not SemanticExpression.Parameter)
            {
                continue;
            }

            if (found.Any(existing => SameEnumerator(existing, receiver)))
            {
                continue;
            }

            found.Add(PeelEnumerator(receiver));
        }

        return found;
    }

    private static void AddGetEnumeratorTargets(
        SemanticMethod method,
        List<SemanticExpression> enumerators)
    {
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: var target,
                    Value: { } value
                }
                || target is not (SemanticExpression.Local or SemanticExpression.Parameter)
                || PeelConversion(value) is not SemanticExpression.Call getter
                || !IsGetEnumerator(getter.DisplayName, getter.Method?.Name))
            {
                continue;
            }

            var peeled = PeelEnumerator(target);
            if (!enumerators.Any(existing => SameEnumerator(existing, peeled)))
            {
                enumerators.Add(peeled);
            }
        }
    }

    private static SemanticExpression PeelEnumerator(SemanticExpression expression) =>
        PeelConversion(expression) switch
        {
            SemanticExpression.Unary unary => PeelEnumerator(unary.Operand),
            var peeled => peeled
        };

    private static bool IsTrackedEnumerator(
        SemanticExpression expression,
        IReadOnlyList<SemanticExpression> enumerators,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth = 0)
    {
        if (depth > 6)
        {
            return false;
        }

        var value = PeelEnumerator(expression);
        if (enumerators.Any(enumerator => SameEnumerator(enumerator, value)))
        {
            return true;
        }

        var defined = SemanticDefinitions.Deref(value, definitions);
        if (!ReferenceEquals(defined, value)
            && IsTrackedEnumerator(defined, enumerators, definitions, depth + 1))
        {
            return true;
        }

        return defined is SemanticExpression.Call getter
            && IsGetEnumerator(getter.DisplayName, getter.Method?.Name);
    }

    private static bool TryParseFrameStore(
        SemanticStatement.StoreIntrinsic store,
        out SemanticExpression value,
        out SemanticExpression? leftover,
        out SemanticExpression destination,
        out long offset)
    {
        value = null!;
        leftover = null;
        destination = null!;
        offset = 0;
        switch (store.Name, store.Arguments.Length)
        {
            case ("store.unknown", 3) when SemanticConstants.TryInt64(store.Arguments[2], out offset):
                value = store.Arguments[0];
                destination = store.Arguments[1];
                return true;
            case ("store.unknown", 2):
                value = store.Arguments[0];
                destination = store.Arguments[1];
                return true;
            case ("store.compound", 4) when SemanticConstants.TryInt64(store.Arguments[3], out offset):
                value = store.Arguments[0];
                leftover = store.Arguments[1];
                destination = store.Arguments[2];
                return true;
            case ("store.compound", 3) when SemanticConstants.TryInt64(store.Arguments[2], out offset)
                && !SemanticConstants.TryInt64(store.Arguments[1], out _):
                value = store.Arguments[0];
                destination = store.Arguments[1];
                return true;
            case ("store.compound", 3):
                value = store.Arguments[0];
                leftover = store.Arguments[1];
                destination = store.Arguments[2];
                return true;
            default:
                return false;
        }
    }

    /// <summary>
    /// 寄存器复用时 Collect 没有唯一定义：<c>x8 = fp+40</c> 和
    /// <c>x8 = load(fp,16)</c> 各写一次。按到达定义看当前这块之前最后一次
    /// 地址赋值，各前驱必须一致。
    /// </summary>
    private static bool TryReachingFrameAddress(
        SemanticExpression address,
        SemanticBlock start,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals,
        out long offset)
    {
        offset = 0;
        if (address is not SemanticExpression.Local local)
        {
            return false;
        }

        var predecessors = new Dictionary<int, List<int>>();
        foreach (var block in blocks.Values)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (!predecessors.TryGetValue(successor, out var incoming))
                {
                    incoming = [];
                    predecessors[successor] = incoming;
                }

                incoming.Add(block.Id);
            }
        }

        long? unique = null;
        var pending = new Queue<int>();
        var seen = new HashSet<int> { start.Id };
        if (predecessors.TryGetValue(start.Id, out var roots))
        {
            foreach (var id in roots)
            {
                pending.Enqueue(id);
            }
        }

        for (var hop = 0; hop < 24 && pending.Count > 0; hop++)
        {
            var id = pending.Dequeue();
            if (!seen.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            if (LastAssignTo(block, local.Id) is { } value)
            {
                if (!TryFrameOffset(value, definitions, frameLocals, out var reached))
                {
                    return false;
                }

                // 正常出口是 fp+slot，catch 是 cookie load(fp,16)：都是同一份 enumerator。
                unique ??= reached;
                continue;
            }

            if (!predecessors.TryGetValue(id, out var next))
            {
                continue;
            }

            foreach (var predecessor in next)
            {
                pending.Enqueue(predecessor);
            }
        }

        if (unique is not { } slot || slot == 0)
        {
            return false;
        }

        offset = slot;
        return true;
    }

    private static SemanticExpression? LastAssignTo(SemanticBlock block, int localId)
    {
        SemanticExpression? found = null;
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: { } value
                }
                && target.Id == localId)
            {
                found = value;
            }
        }

        return found;
    }

    private static bool TryFrameOffset(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals,
        out long offset)
    {
        HashSet<int>? visited = null;
        var current = expression;
        for (var hops = 0; hops < 16; hops++)
        {
            if (TryFrameSlot(current, definitions, frameLocals, out _, out offset) && offset != 0)
            {
                return true;
            }

            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound"
                } load
                && TryFrameSlotFromLoad(load, definitions, frameLocals, out _, out offset)
                && offset != 0)
            {
                return true;
            }

            // cookie 拆块：`x = load(fp,16); y = load(x)`，y 的到达定义仍是帧槽。
            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments: [SemanticExpression.Local inner, ..]
                }
                && (visited ??= []).Add(inner.Id)
                && definitions.TryGetValue(inner.Id, out var defined))
            {
                current = defined;
                continue;
            }

            break;
        }

        offset = 0;
        return false;
    }

    private static HashSet<int> CollectFrameLocals(SemanticMethod method)
    {
        var frames = new HashSet<int>();
        var copies = new List<(int Target, int Source)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target
                } assign)
            {
                continue;
            }

            if (IsNamedStackPointer(assign.Value)
                || FramePointerAddressFolding.IsLostStackAllocation(assign.Value)
                || FramePointerAddressFolding.IsFrameAddress(assign.Value)
                || IsNamedStackPointer(target))
            {
                frames.Add(target.Id);
            }

            if (assign.Value is SemanticExpression.Local source)
            {
                copies.Add((target.Id, source.Id));
            }
        }

        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var (target, source) in copies)
            {
                if (frames.Contains(source) && frames.Add(target))
                {
                    changed = true;
                }
            }
        }

        return frames;
    }

    private static int CanonicalFrame(
        int localId,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals)
    {
        var current = localId;
        for (var depth = 0; depth < 8; depth++)
        {
            if (!definitions.TryGetValue(current, out var defined)
                || defined is not SemanticExpression.Local source
                || !frameLocals.Contains(source.Id)
                || source.Id == current)
            {
                return current;
            }

            current = source.Id;
        }

        return current;
    }

    private static bool TryFrameSlotFromLoad(
        SemanticExpression.RuntimeIntrinsic load,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals,
        out int frameId,
        out long offset)
    {
        frameId = 0;
        offset = 0;
        if (load.Arguments.Length >= 2
            && SemanticConstants.TryInt64(load.Arguments[1], out var displacement)
            && TryFrameSlot(load.Arguments[0], definitions, frameLocals, out frameId, out var extra))
        {
            offset = extra + displacement;
            return true;
        }

        return load.Arguments.Length >= 1
            && TryFrameSlot(load.Arguments[0], definitions, frameLocals, out frameId, out offset);
    }

    private static bool TryFrameSlot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals,
        out int frameId,
        out long offset) =>
        TryFrameSlot(expression, definitions, frameLocals, [], out frameId, out offset);

    private static bool TryFrameSlot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> frameLocals,
        HashSet<int> visited,
        out int frameId,
        out long offset)
    {
        frameId = 0;
        offset = 0;
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary
                && TrySplitOffset(binary, out var basis, out var displacement)
                && TryFrameSlot(basis, definitions, frameLocals, visited, out frameId, out var inner))
            {
                offset = inner + displacement;
                return true;
            }

            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub",
                    Arguments.Length: 2
                } add
                && SemanticConstants.TryInt64(add.Arguments[1], out var added)
                && TryFrameSlot(add.Arguments[0], definitions, frameLocals, visited, out frameId, out inner))
            {
                offset = inner + (add.Name is "ptr.subtract" or "arm64.sub" ? -added : added);
                return true;
            }

            if (IsNamedStackPointer(current)
                || FramePointerAddressFolding.IsLostStackAllocation(current)
                || FramePointerAddressFolding.IsFrameAddress(current))
            {
                frameId = current is SemanticExpression.Local named
                    ? CanonicalFrame(named.Id, definitions, frameLocals)
                    : -1;
                offset = 0;
                return true;
            }

            if (current is not SemanticExpression.Local local || !visited.Add(local.Id))
            {
                return false;
            }

            if (!definitions.TryGetValue(local.Id, out var defined))
            {
                if (IsNamedStackPointer(local) || frameLocals.Contains(local.Id))
                {
                    frameId = CanonicalFrame(local.Id, definitions, frameLocals);
                    offset = 0;
                    return true;
                }

                return false;
            }

            // fp+N 的派生局部仍在 frameLocals 里，不能当新的帧基（偏移 0），
            // 否则 `addr = fp+40; load.unknown(addr)` 认不出槽。
            if (IsAddressArithmetic(defined))
            {
                current = defined;
                continue;
            }

            if (FramePointerAddressFolding.IsLostStackAllocation(defined)
                || IsNamedStackPointer(defined)
                || IsNamedStackPointer(local)
                || frameLocals.Contains(local.Id))
            {
                frameId = CanonicalFrame(local.Id, definitions, frameLocals);
                offset = 0;
                return true;
            }

            current = defined;
        }

        return false;
    }

    private static bool TrySplitOffset(
        SemanticExpression.Binary binary,
        out SemanticExpression basis,
        out long offset)
    {
        basis = null!;
        offset = 0;
        if (SemanticConstants.TryInt64(binary.Right, out offset))
        {
            basis = binary.Left;
            if (binary.Operator is "-" or "sub")
            {
                offset = -offset;
            }

            return true;
        }

        if (SemanticConstants.TryInt64(binary.Left, out offset)
            && binary.Operator is "+" or "add")
        {
            basis = binary.Right;
            return true;
        }

        return false;
    }

    private static bool IsAddressArithmetic(SemanticExpression expression) =>
        expression is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary
            && TrySplitOffset(binary, out _, out _)
        || expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub",
            Arguments.Length: 2
        };

    private static bool SameEnumerator(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) =>
                a.Index == b.Index,
            _ => false
        };

    private static TypeKey KeyValuePairFor(string coreLib) =>
        new(coreLib, "System.Collections.Generic", "KeyValuePair`2");

    private static bool TryFoldCurrentExpression(
        SemanticMethod method,
        SemanticExpression expression,
        SemanticExpression? enumerator,
        SemanticExpression? pairEnumerator,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        string coreLib,
        out SemanticExpression folded)
    {
        folded = null!;
        var value = PeelConversion(expression);
        if (TryPairLane(value, out var inner, out var lane)
            && PairEnumerator(enumerator, pairEnumerator, definitions, lookup) is { } pair
            && (IsStateMachineSlot(method, inner.Arguments[0])
                || IsEnumeratorCurrentLoad(inner, pair, lookup)
                || IsLoopPairLoad(inner, pair, definitions, lookup)))
        {
            var current = Current(
                pair,
                PairCurrentType(pair, definitions, coreLib, expression.Evidence),
                expression.Evidence);
            folded = PairMember(
                current,
                lane == 0 ? "Key" : "Value",
                expression.Type,
                coreLib,
                expression.Evidence);
            return true;
        }

        if (enumerator is null
            || value is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 1
            } load)
        {
            return false;
        }

        // foreach 协议：MoveNext 为真之后，从枚举器读出的那个值就是 Current。
        // 状态机把 Current 先 store 进 d__ 字段，再 load.unknown(d__, off) 读回来；
        // 普通方法则是 load.unknown(enumerator, _current)。_list/_set 在偏移 0，
        // 不把它当成 Current。
        // Dictionary 的 Current 是 KeyValuePair：ldp 拆成 compound_part 0/1，
        // 寄存器常被前一个 out 槽偷走，宿主不必仍是枚举器局部。
        if (IsStateMachineSlot(method, load.Arguments[0])
            || IsEnumeratorCurrentLoad(load, enumerator, lookup))
        {
            folded = Current(
                enumerator,
                CurrentType(enumerator, expression.Type, definitions, lookup),
                expression.Evidence);
            return true;
        }

        return false;
    }

    private static SemanticExpression? PairEnumerator(
        SemanticExpression? enumerator,
        SemanticExpression? pairFallback,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup = null)
    {
        if (enumerator is not null && IsDictionaryPairEnumerator(enumerator, definitions, lookup))
        {
            return enumerator;
        }

        return pairFallback is not null && IsDictionaryPairEnumerator(pairFallback, definitions, lookup)
            ? pairFallback
            : null;
    }

    private static SemanticExpression? UniquePairEnumerator(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup = null)
    {
        SemanticExpression? found = null;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (!TryMoveNextReceiver(statement, out var receiver)
                || receiver is not SemanticExpression.Local
                    and not SemanticExpression.Parameter
                || !IsDictionaryPairEnumerator(receiver, definitions, lookup))
            {
                continue;
            }

            if (found is null)
            {
                found = receiver;
                continue;
            }

            if (!SameEnumerator(found, receiver))
            {
                return null;
            }
        }

        return found;
    }

    /// <summary>
    /// <c>load.compound_part(load.compound(x, off), 0/1)</c> 是 16 字节对的两路指针。
    /// Dictionary.Enumerator.Current 就是这颗 KVP。
    /// </summary>
    private static bool TryPairLane(
        SemanticExpression expression,
        out SemanticExpression.RuntimeIntrinsic inner,
        out long lane)
    {
        inner = null!;
        lane = -1;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var host, var index]
            }
            || !SemanticConstants.TryInt64(index, out lane)
            || lane is not (0 or 1)
            || PeelConversion(host) is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound" or "load.unknown",
                Arguments.Length: >= 1
            } load)
        {
            return false;
        }

        inner = load;
        return true;
    }

    private static bool IsLoopPairLoad(
        SemanticExpression.RuntimeIntrinsic load,
        SemanticExpression pair,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup)
    {
        if (load.Arguments[0] is not (SemanticExpression.Local or SemanticExpression.Parameter)
            || IsCurrentExtract(load.Arguments[0]))
        {
            return false;
        }

        if (load.Arguments.Length >= 2)
        {
            if (!SemanticConstants.TryInt64(load.Arguments[1], out var offset))
            {
                return false;
            }

            if (offset == 0 && !IsKeyValuePairSlot(load.Arguments[0], pair, definitions))
            {
                return false;
            }
        }
        else if (!IsKeyValuePairSlot(load.Arguments[0], pair, definitions))
        {
            return false;
        }

        if (load.Arguments[0].Type is TypeConstraint.ManagedValue { Type: var valueType }
            && !WellKnownBclMembers.IsKeyValuePair(valueType)
            && !IsDictionaryEnumeratorType(valueType, lookup))
        {
            return false;
        }

        return true;
    }

    private static bool IsKeyValuePairSlot(
        SemanticExpression slot,
        SemanticExpression pair,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (SameEnumerator(slot, pair))
        {
            return true;
        }

        if (ManagedType(slot.Type) is { } type && WellKnownBclMembers.IsKeyValuePair(type))
        {
            return true;
        }

        return SemanticDefinitions.Deref(slot, definitions) is SemanticExpression.Call
        {
            DisplayName: "get_Current",
            Receiver: { } receiver
        }
        && SameEnumerator(PeelEnumerator(receiver), pair);
    }

    private static bool IsDictionaryPairEnumerator(
        SemanticExpression enumerator,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup = null)
    {
        if (ManagedType(enumerator.Type) is { } type
            && IsDictionaryEnumeratorType(type, lookup))
        {
            return true;
        }

        var source = SemanticDefinitions.Deref(enumerator, definitions);
        if (source is not SemanticExpression.Call getter
            || !IsGetEnumerator(getter.DisplayName, getter.Method?.Name))
        {
            return false;
        }

        if (ManagedType(getter.Type) is { } retType && IsDictionaryEnumeratorType(retType, lookup))
        {
            return true;
        }

        return getter.Receiver is { } receiver
            && CollectionType(receiver, definitions) is { } col
            && (WellKnownBclMembers.IsDictionary(col) || col.Name.Contains("Dictionary", StringComparison.Ordinal));
    }

    private static bool IsDictionaryEnumeratorType(TypeKey type, IInstanceFieldLookup? lookup = null)
    {
        if (WellKnownBclMembers.IsDictionary(type)
            || type.Name.Contains("Dictionary", StringComparison.Ordinal)
            || NestedIn(type, "Dictionary")
            || NestedIn(type, "SortedDictionary")
            || NestedIn(type, "ConcurrentDictionary")
            || NestedIn(type, "ImmutableDictionary")
            || NestedIn(type, "ReadOnlyDictionary")
            || NestedIn(type, "IDictionary"))
        {
            return !NestedIn(type, "KeyCollection") && !NestedIn(type, "ValueCollection");
        }

        if (type.Arguments.Length == 1 && WellKnownBclMembers.IsKeyValuePair(type.Arguments[0]))
        {
            return true;
        }

        if (type.Namespace is "System.Collections.Generic" or "System.Collections.Concurrent" or "System.Collections.Immutable" or "System.Collections.ObjectModel"
            && type.Arguments.Length == 2
            && (type.Name == "Enumerator" || type.Name.StartsWith("Enumerator`", StringComparison.Ordinal))
            && !NestedIn(type, "KeyCollection")
            && !NestedIn(type, "ValueCollection"))
        {
            return true;
        }

        return lookup?.ValueTypeInstanceFields(type) is { } fields
            && fields.Any(field =>
                field.Key.Name.Contains("current", StringComparison.OrdinalIgnoreCase)
                && field.Type is TypeConstraint.ManagedValue { Type: var currentType }
                && WellKnownBclMembers.IsKeyValuePair(currentType));
    }

    private static SemanticExpression PeelConversion(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "abi.return_cast" or "castclass" or "isinst" or "unbox",
                Arguments.Length: >= 1
            } intrinsic => PeelConversion(intrinsic.Arguments[0]),
            SemanticExpression.Call { DisplayName: "Cast" or "Castclass", Arguments.Length: 1 } call =>
                PeelConversion(call.Arguments[0]),
            _ => expression
        };

    private static TypeConstraint PairCurrentType(
        SemanticExpression enumerator,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        string coreLib,
        EvidenceSet evidence)
    {
        var kvp = KeyValuePairFor(coreLib);
        var args = ManagedType(enumerator.Type)?.Arguments ?? default;
        if (args.IsDefaultOrEmpty
            && SemanticDefinitions.Deref(enumerator, definitions) is SemanticExpression.Call getter
            && getter.Receiver is { } receiver
            && CollectionType(receiver, definitions) is { Arguments: { Length: 2 } collection })
        {
            args = collection;
        }

        return new TypeConstraint.ManagedValue(
            !args.IsDefault && args.Length == 2
                ? kvp with { GenericArguments = args }
                : kvp,
            evidence);
    }

    private static SemanticExpression PairMember(
        SemanticExpression current,
        string member,
        TypeConstraint type,
        string coreLib,
        EvidenceSet evidence) =>
        new SemanticExpression.Call(
            new MethodKey(
                ManagedType(current.Type) ?? KeyValuePairFor(coreLib),
                "get_" + member),
            "get_" + member,
            current,
            [],
            CallDispatch.Direct,
            type,
            evidence);

    private static bool IsEnumeratorCurrentLoad(
        SemanticExpression.RuntimeIntrinsic load,
        SemanticExpression enumerator,
        IInstanceFieldLookup? lookup)
    {
        if (SameEnumerator(load.Arguments[0], enumerator))
        {
            // 对枚举器自身的整颗解引用（如 constrained call `IDisposable.Dispose` 的 `load.unknown(en):val Enumerator`）
            // 绝不是读 `_current`。
            if (load.Type is TypeConstraint.ManagedValue { Type: var loadKey }
                && enumerator.Type is TypeConstraint.ManagedValue { Type: var enumKey }
                && TypeKey.SameDefinition(loadKey, enumKey))
            {
                return false;
            }

            if (load.Arguments.Length < 2)
            {
                // 无位移的 1 参读等价于偏移 0（List / Dictionary / HashSet 枚举器偏移 0 是集合字段或整颗值指针解引用，不是 _current）。
                return CurrentFieldOffset(enumerator, lookup) == 0;
            }

            if (!SemanticConstants.TryInt64(load.Arguments[1], out var offset))
            {
                return false;
            }

            // 布局算得出时按 _current 的位移认：Dictionary 枚举器的 Current 是一对，读 Value 开头的字段（`ldp x23, x22, [e, #24]`）不是读 Current。
            return CurrentFieldOffset(enumerator, lookup) is { } current ? offset == current : offset != 0;
        }

        return load.Arguments[0] is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: 2
            } add
            && SameEnumerator(add.Arguments[0], enumerator)
            && SemanticConstants.TryInt64(add.Arguments[1], out var displacement)
            && displacement != 0;
    }

    private static long? CurrentFieldOffset(SemanticExpression enumerator, IInstanceFieldLookup? lookup) =>
        enumerator.Type is TypeConstraint.ManagedValue { Type: var type }
        && lookup?.ValueTypeInstanceFields(type) is { } fields
        && fields.FirstOrDefault(field => field.Key.Name.Contains("current", StringComparison.OrdinalIgnoreCase)) is { } current
            ? current.Offset
            : null;

    private static SemanticExpression Current(
        SemanticExpression enumerator,
        TypeConstraint type,
        EvidenceSet evidence) =>
        new SemanticExpression.Call(
            enumerator.Type is TypeConstraint.ManagedValue { Type: { } valueType }
                ? new MethodKey(valueType, "get_Current")
                : enumerator.Type is TypeConstraint.ManagedReference { Type: { } referenceType }
                    ? new MethodKey(referenceType, "get_Current")
                    : null,
            "get_Current",
            enumerator,
            [],
            CallDispatch.Direct,
            type,
            evidence);

    /// <summary>
    /// <c>List&lt;T&gt;.GetEnumerator()</c> 的返回值是 <c>List&lt;T&gt;.Enumerator</c>，
    /// Current 是 T。共享泛型实例常把声明类型留在裸 <c>List`1</c> 上，T 要从接收者恢复。
    /// </summary>
    private static SemanticMethod InstantiateEnumerators(SemanticMethod method)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = RewriteEnumeratorStatement(statement, definitions);
                statements.Add(next);
                changed |= !ReferenceEquals(next, statement);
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

    private static SemanticStatement RewriteEnumeratorAssign(
        SemanticStatement.Assign assign,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var value = RewriteEnumeratorExpression(assign.Value, definitions);
        if (assign.Target is SemanticExpression.Local local
            && value is SemanticExpression.Call getter
            && IsGetEnumerator(getter.DisplayName, getter.Method?.Name))
        {
            return assign with
            {
                Target = local with { Type = getter.Type },
                Value = value
            };
        }

        return assign with
        {
            Target = RewriteEnumeratorExpression(assign.Target, definitions),
            Value = value
        };
    }

    /// <summary>
    /// GetEnumerator 的类型更新之后，按 def-use 网把受该 GetEnumerator() 定义到达的局部使用改回带 T 的枚举器类型，
    /// 绝不越过无关赋值跨生命周期污染复用同一寄存器 ID 的其他变量。
    /// </summary>
    private static SemanticMethod RetypeEnumeratorLocals(SemanticMethod method, IInstanceFieldLookup? lookup, string coreLib)
    {
        var candidateIds = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: SemanticExpression.Call getter
                }
                && IsGetEnumerator(getter.DisplayName, getter.Method?.Name)
                && ManagedType(getter.Type) is { IsConstructed: true })
            {
                candidateIds.Add(local.Id);
            }
        }

        if (candidateIds.Count == 0)
        {
            return method;
        }

        var defs = new List<(int LocalId, TypeConstraint? EnumeratorType)>();
        var defIndexAt = new Dictionary<(int BlockId, int StmtIndex), int>();
        foreach (var block in method.Blocks)
        {
            for (var i = 0; i < block.Statements.Length; i++)
            {
                if (block.Statements[i] is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                    || !candidateIds.Contains(target.Id))
                {
                    continue;
                }

                TypeConstraint? enumType = value is SemanticExpression.Call getter
                    && IsGetEnumerator(getter.DisplayName, getter.Method?.Name)
                    && ManagedType(getter.Type) is { IsConstructed: true }
                        ? getter.Type
                        : null;
                defIndexAt[(block.Id, i)] = defs.Count;
                defs.Add((target.Id, enumType));
            }
        }

        const int UndefinedDef = -1;
        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var inDefs = method.Blocks.ToDictionary(b => b.Id, _ => new Dictionary<int, HashSet<int>>());
        var outDefs = method.Blocks.ToDictionary(b => b.Id, _ => new Dictionary<int, HashSet<int>>());
        if (inDefs.TryGetValue(method.EntryBlockId, out var entryIn))
        {
            foreach (var id in candidateIds)
            {
                entryIn[id] = [UndefinedDef];
            }
        }

        var indirectTargets = SemanticReachability.IndirectTargets(method);
        var preds = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            var succs = SemanticReachability.Successors(block);
            if (indirectTargets.Count > 0 && block.Statements.Any(s => s is SemanticStatement.IndirectBranch))
            {
                succs = succs.Concat(indirectTargets);
            }

            foreach (var succ in succs.Distinct())
            {
                if (blocks.ContainsKey(succ))
                {
                    (preds.TryGetValue(succ, out var list) ? list : preds[succ] = []).Add(block.Id);
                }
            }
        }

        var changedFlow = true;
        while (changedFlow)
        {
            changedFlow = false;
            foreach (var block in method.Blocks)
            {
                var incoming = inDefs[block.Id];
                var inChanged = false;
                if (preds.TryGetValue(block.Id, out var predList))
                {
                    foreach (var predId in predList)
                    {
                        foreach (var (locId, defSet) in outDefs[predId])
                        {
                            if (!incoming.TryGetValue(locId, out var targetSet))
                            {
                                incoming[locId] = [.. defSet];
                                inChanged = true;
                            }
                            else
                            {
                                var before = targetSet.Count;
                                targetSet.UnionWith(defSet);
                                inChanged |= targetSet.Count != before;
                            }
                        }
                    }
                }

                var current = new Dictionary<int, HashSet<int>>(incoming.Count);
                foreach (var (locId, defSet) in incoming)
                {
                    current[locId] = [.. defSet];
                }

                for (var i = 0; i < block.Statements.Length; i++)
                {
                    if (defIndexAt.TryGetValue((block.Id, i), out var defIdx))
                    {
                        current[defs[defIdx].LocalId] = [defIdx];
                    }
                }

                var outgoing = outDefs[block.Id];
                var outChanged = outgoing.Count != current.Count;
                if (!outChanged)
                {
                    foreach (var (locId, defSet) in current)
                    {
                        if (!outgoing.TryGetValue(locId, out var prev) || !prev.SetEquals(defSet))
                        {
                            outChanged = true;
                            break;
                        }
                    }
                }

                if (outChanged || inChanged)
                {
                    outDefs[block.Id] = current;
                    changedFlow |= outChanged;
                }
            }
        }

        TypeConstraint? ReachingEnumeratorType(IReadOnlyDictionary<int, HashSet<int>> current, int localId)
        {
            if (!current.TryGetValue(localId, out var reaching) || reaching.Count == 0)
            {
                return null;
            }

            TypeConstraint? agreed = null;
            foreach (var defIdx in reaching)
            {
                if (defIdx < 0 || defs[defIdx].EnumeratorType is not { } defType)
                {
                    return null;
                }

                if (agreed is null)
                {
                    agreed = defType;
                }
                else if (!Equals(agreed, defType))
                {
                    return null;
                }
            }

            return agreed;
        }

        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var current = new Dictionary<int, HashSet<int>>(inDefs[block.Id].Count);
            foreach (var (locId, defSet) in inDefs[block.Id])
            {
                current[locId] = [.. defSet];
            }

            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var blockChanged = false;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var statement = block.Statements[i];
                var hasDefHere = defIndexAt.TryGetValue((block.Id, i), out var defIdxHere);
                var readTypes = new Dictionary<int, TypeConstraint>();
                foreach (var id in candidateIds)
                {
                    if (ReachingEnumeratorType(current, id) is { } rt)
                    {
                        readTypes[id] = rt;
                    }
                }

                SemanticExpression MapExpr(SemanticExpression expr) => expr switch
                {
                    SemanticExpression.Local local when readTypes.TryGetValue(local.Id, out var type) && !Equals(local.Type, type) =>
                        local with { Type = type },
                    SemanticExpression.Call call => RedirectPairFieldCall(SpecializeEnumeratorMember(call, lookup, coreLib), lookup, coreLib),
                    _ => expr
                };

                SemanticStatement nextStmt;
                if (hasDefHere && statement is SemanticStatement.Assign { Target: SemanticExpression.Local wholeTarget, Value: var rhs } assign)
                {
                    var mappedRhs = SemanticExpressionMap.Map(rhs, MapExpr);
                    var defEnumType = defs[defIdxHere].EnumeratorType;
                    var mappedTarget = defEnumType is not null && !Equals(wholeTarget.Type, defEnumType)
                        ? wholeTarget with { Type = defEnumType }
                        : wholeTarget;
                    nextStmt = ReferenceEquals(mappedRhs, rhs) && ReferenceEquals(mappedTarget, wholeTarget)
                        ? assign
                        : assign with { Target = mappedTarget, Value = mappedRhs };
                }
                else
                {
                    nextStmt = SemanticExpressionMap.Map(statement, MapExpr);
                }

                blockChanged |= !ReferenceEquals(nextStmt, statement);
                statements.Add(nextStmt);

                if (hasDefHere)
                {
                    current[defs[defIdxHere].LocalId] = [defIdxHere];
                }
            }

            if (blockChanged)
            {
                rewrittenBlocks[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewrittenBlocks.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewrittenBlocks);
    }

    private static SemanticStatement RewriteEnumeratorStatement(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        statement switch
        {
            SemanticStatement.Assign assign => RewriteEnumeratorAssign(assign, definitions),
            SemanticStatement.Expression expression => expression with
            {
                Value = RewriteEnumeratorExpression(expression.Value, definitions)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = RewriteEnumeratorExpression(value, definitions) },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = RewriteEnumeratorExpression(thrown.Value, definitions)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = RewriteEnumeratorExpression(branch.Condition, definitions)
            },
            SemanticStatement.IndirectBranch indirect => indirect with
            {
                Target = RewriteEnumeratorExpression(indirect.Target, definitions)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = RewriteEnumeratorArguments(store.Arguments, definitions)
            },
            _ => statement
        };

    private static SemanticMethod RewriteEnumeratorGraph(
        SemanticMethod graph,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var rebuilt = new SemanticMethod(graph.Method, graph.IsStatic, graph.ReturnType, graph.Parameters)
        {
            EntryBlockId = graph.EntryBlockId
        };
        foreach (var block in graph.Blocks)
        {
            rebuilt.AddBlock(new SemanticBlock(
                block.Id,
                [.. block.Statements.Select(item => RewriteEnumeratorStatement(item, definitions))],
                block.ExceptionSuccessors));
        }

        foreach (var diagnostic in graph.Diagnostics.Items)
        {
            rebuilt.Diagnostics.Add(diagnostic);
        }

        return rebuilt;
    }

    private static ImmutableArray<SemanticExpression> RewriteEnumeratorArguments(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = arguments.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = RewriteEnumeratorExpression(builder[index], definitions);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression RewriteEnumeratorExpression(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } nested
                    ? RewriteEnumeratorExpression(nested, definitions)
                    : null,
                Arguments = RewriteEnumeratorArguments(call.Arguments, definitions),
                StructureReturn = call.StructureReturn is { } sret ? RewriteEnumeratorExpression(sret, definitions) : null,
                HiddenMethodInfo = call.HiddenMethodInfo is { } hidden ? RewriteEnumeratorExpression(hidden, definitions) : null
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = RewriteEnumeratorArguments(created.Arguments, definitions)
            },
            SemanticExpression.NewArray array => array with
            {
                Length = RewriteEnumeratorExpression(array.Length, definitions),
                ExtraLengths = RewriteEnumeratorArguments(array.ExtraLengths, definitions),
                Elements = RewriteEnumeratorArguments(array.Elements, definitions)
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = RewriteEnumeratorExpression(binary.Left, definitions),
                Right = RewriteEnumeratorExpression(binary.Right, definitions)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = RewriteEnumeratorExpression(unary.Operand, definitions)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } nestedReceiver
                    ? RewriteEnumeratorExpression(nestedReceiver, definitions)
                    : null
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = RewriteEnumeratorArguments(intrinsic.Arguments, definitions),
                StructureReturn = intrinsic.StructureReturn is { } sret ? RewriteEnumeratorExpression(sret, definitions) : null,
                FloatRegisters = RewriteEnumeratorArguments(intrinsic.FloatRegisters, definitions)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = RewriteEnumeratorExpression(element.Array, definitions),
                Index = RewriteEnumeratorExpression(element.Index, definitions),
                Second = element.Second is { } trailing ? RewriteEnumeratorExpression(trailing, definitions) : null,
                ExtraIndices = RewriteEnumeratorArguments(element.ExtraIndices, definitions)
            },
            SemanticExpression.Await awaited => awaited with
            {
                Expression = RewriteEnumeratorExpression(awaited.Expression, definitions)
            },
            SemanticExpression.StackAlloc stackAlloc => stackAlloc with
            {
                Count = RewriteEnumeratorExpression(stackAlloc.Count, definitions)
            },
            SemanticExpression.Dereference deref => deref with
            {
                Pointer = RewriteEnumeratorExpression(deref.Pointer, definitions)
            },
            SemanticExpression.AddressOf addrOf => addrOf with
            {
                Target = RewriteEnumeratorExpression(addrOf.Target, definitions)
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = lambda.Body.IsDefaultOrEmpty
                    ? lambda.Body
                    : [.. lambda.Body.Select(item => RewriteEnumeratorStatement(item, definitions))],
                Graph = lambda.Graph is { } graph ? RewriteEnumeratorGraph(graph, definitions) : null,
                StructuredBody = lambda.StructuredBody is { } structured
                    ? Structuring.StructuredExpressionMap.Map(
                        structured,
                        expr => RewriteEnumeratorExpression(expr, definitions),
                        stmt => RewriteEnumeratorStatement(stmt, definitions))
                    : null
            },
            _ => expression
        };

        return current is SemanticExpression.Call getter
            && IsGetEnumerator(getter.DisplayName, getter.Method?.Name)
            && getter.Receiver is { } collectionReceiver
            && CollectionType(collectionReceiver, definitions) is { IsConstructed: true } collection
                ? InstantiateGetEnumerator(getter, collection)
                : current;
    }

    private static SemanticExpression.Call InstantiateGetEnumerator(
        SemanticExpression.Call getter,
        TypeKey collection)
    {
        var method = getter.Method is { } key && TypeKey.SameDefinition(key.DeclaringType, collection)
            ? key with { DeclaringType = collection }
            : getter.Method;
        return getter with
        {
            Method = method,
            Type = EnumeratorType(getter, collection)
        };
    }

    private static TypeConstraint EnumeratorType(
        SemanticExpression.Call getter,
        TypeKey collection)
    {
        var existing = ManagedType(getter.Type);
        // 集合的实参只在枚举器与集合同元数时照抄（`List<T>.Enumerator`、`Dictionary<K, V>.Enumerator`）。接口枚举器的元数
        // 跟集合无关：`IGrouping<K, E>.GetEnumerator()` 是 `IEnumerator<E>`，抄成 `IEnumerator<K, E>` 会把 Current 代换成 K。
        if (existing is { } declared
            && LooksLikeEnumeratorName(declared.Name)
            && GenericArity(declared.Name) is { } arity
            && arity != collection.Arguments.Length)
        {
            return getter.Type;
        }

        var key = existing is { } found && LooksLikeEnumeratorName(found.Name)
            ? found with { GenericArguments = collection.Arguments }
            : new TypeKey(
                collection.Assembly,
                collection.Namespace,
                EnumeratorTypeName(collection.Name),
                collection.Arguments);
        return getter.Type is TypeConstraint.ManagedReference
            ? new TypeConstraint.ManagedReference(key, getter.Evidence)
            : new TypeConstraint.ManagedValue(key, getter.Evidence);
    }

    /// <summary>名字里写着的元数（<c>IEnumerator`1</c> → 1）；没写反引号时为空。</summary>
    private static int? GenericArity(string name)
    {
        var tick = name.LastIndexOf('`');
        return tick > 0 && int.TryParse(name[(tick + 1)..], out var arity) ? arity : null;
    }

    private static string EnumeratorTypeName(string collectionName)
    {
        var tick = collectionName.IndexOf('`');
        var stem = tick >= 0 ? collectionName[..tick] : collectionName;
        return $"{stem}.Enumerator";
    }

    private static bool LooksLikeEnumeratorName(string name) =>
        name.Contains("Enumerator", StringComparison.Ordinal);

    private static TypeConstraint CurrentType(
        SemanticExpression enumerator,
        TypeConstraint fallback,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup)
    {
        if (CollectionElement(enumerator.Type) is { } fromEnumerator)
        {
            return ElementConstraint(fromEnumerator, enumerator.Evidence, lookup);
        }

        var source = SemanticDefinitions.Deref(enumerator, definitions);
        if (source is SemanticExpression.Call getter
            && IsGetEnumerator(getter.DisplayName, getter.Method?.Name)
            && getter.Receiver is { } receiver
            && CollectionType(receiver, definitions) is { } collection
            && CollectionElement(collection) is { } fromCollection)
        {
            return ElementConstraint(fromCollection, enumerator.Evidence, lookup);
        }

        return fallback;
    }

    private static TypeKey? CollectionType(
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(receiver, definitions);
        return current switch
        {
            SemanticExpression.NewObject created when created.ObjectType.IsConstructed =>
                created.ObjectType,
            { Type: TypeConstraint.ManagedReference { Type: { } key } } when key.IsConstructed =>
                key,
            { Type: TypeConstraint.ManagedValue { Type: var value } } when value.IsConstructed =>
                value,
            _ => null
        };
    }

    private static TypeKey? CollectionElement(TypeConstraint type)
    {
        if (ManagedArrayType.TryElement(type, out var element))
        {
            return ManagedType(element);
        }

        return ManagedType(type) is { Arguments.Length: 1 } key
            ? key.Arguments[0]
            : null;
    }

    private static TypeKey? CollectionElement(TypeKey type) =>
        type.Name.EndsWith("[]", StringComparison.Ordinal) && type.Name.Length > 2
            ? type with { Name = type.Name[..^2], GenericArguments = default }
            : type.Arguments.Length == 1
                ? type.Arguments[0]
                : null;

    private static TypeKey? ManagedType(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference { Type: { } key } => key,
        TypeConstraint.ManagedValue managed => managed.Type,
        _ => null
    };

    /// <summary>
    /// 元素类型的约束。值类型元素（<c>List&lt;CrashReporterProviderBucket&gt;</c> 的结构体）是值本身：当成引用的话，
    /// 后面拿 <c>Current</c> 去比较（AAPCS64 把 {double, ref} 放在 x0:x1，比的是 0 号字段）就只能写成指针转整数。
    /// </summary>
    private static TypeConstraint ElementConstraint(TypeKey element, EvidenceSet evidence, IInstanceFieldLookup? lookup) =>
        lookup?.IsValueType(element) == true
            ? new TypeConstraint.ManagedValue(element, evidence)
            : new TypeConstraint.ManagedReference(element, evidence);

    private static Dictionary<int, SemanticExpression> MoveNextTrueBlocks(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var targets = new Dictionary<int, SemanticExpression>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                || !TryMoveNextReceiver(branch, out var receiver)
                || receiver is not SemanticExpression.Local
                    and not SemanticExpression.Parameter)
            {
                continue;
            }

            targets[Follow(branch.TrueBlock, blocks)] = receiver;
        }

        return targets;
    }

    private static int Follow(int start, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var current = start;
        var seen = new HashSet<int>();
        while (seen.Add(current) && blocks.TryGetValue(current, out var block))
        {
            var statements = block.Statements
                .Where(statement => statement is not SemanticStatement.Branch)
                .ToArray();
            if (statements.Length > 0
                || block.Statements.LastOrDefault() is not SemanticStatement.Branch jump)
            {
                return current;
            }

            current = jump.TargetBlock;
        }

        return start;
    }

    private static bool TryMoveNextReceiver(
        SemanticStatement statement,
        out SemanticExpression receiver) =>
        TryMoveNextReceiver(statement, null, out receiver);

    private static bool TryMoveNextReceiver(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        out SemanticExpression receiver)
    {
        receiver = null!;
        var condition = statement switch
        {
            SemanticStatement.ConditionalBranch branch => branch.Condition,
            SemanticStatement.Expression { Value: var value } => value,
            SemanticStatement.Assign { Value: var value } => value,
            _ => null
        };
        return condition is not null && TryMoveNextReceiver(condition, definitions, out receiver);
    }

    private static bool TryMoveNextReceiver(
        SemanticExpression expression,
        out SemanticExpression receiver) =>
        TryMoveNextReceiver(expression, null, out receiver);

    private static bool TryMoveNextReceiver(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        out SemanticExpression receiver) =>
        TryMoveNextReceiver(expression, definitions, [], out receiver);

    private static bool TryMoveNextReceiver(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        HashSet<int> visited,
        out SemanticExpression receiver)
    {
        receiver = null!;
        if (expression is SemanticExpression.Call call
            && IsMoveNext(call.DisplayName, call.Method?.Name)
            && call.Receiver is { } direct)
        {
            receiver = direct;
            return true;
        }

        if (expression is SemanticExpression.Binary binary)
        {
            return TryMoveNextReceiver(binary.Left, definitions, visited, out receiver)
                || TryMoveNextReceiver(binary.Right, definitions, visited, out receiver);
        }

        if (expression is SemanticExpression.Unary unary)
        {
            return TryMoveNextReceiver(unary.Operand, definitions, visited, out receiver);
        }

        return expression is SemanticExpression.Local local
            && visited.Add(local.Id)
            && definitions is not null
            && definitions.TryGetValue(local.Id, out var defined)
            && TryMoveNextReceiver(defined, definitions, visited, out receiver);
    }

    /// <summary>
    /// 只被 <c>default</c> 过的枚举器局部。共享泛型把实参留成 <c>object</c>，
    /// 旁边那次没人接的 <c>GetEnumerator()</c> 才带着真类型。
    /// 全方法恰好一颗，且比调用的返回类型更弱，才接上。
    /// </summary>
    private static SemanticExpression.Local? SoleDefaultEnumerator(
        SemanticMethod method,
        TypeConstraint enumeratorType)
    {
        if (ManagedType(enumeratorType) is not { IsConstructed: true } concrete)
        {
            return null;
        }

        var defaults = new Dictionary<int, SemanticExpression.Local>();
        var rejected = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign
                || !LooksLikeEnumerator(local.Type)
                || ManagedType(local.Type) is not { } current
                || !IsWeakerEnumerator(current, concrete))
            {
                continue;
            }

            if (!IsDefaultValue(assign.Value))
            {
                rejected.Add(local.Id);
                defaults.Remove(local.Id);
                continue;
            }

            if (!rejected.Contains(local.Id))
            {
                defaults.TryAdd(local.Id, local);
            }
        }

        return defaults.Count == 1 ? defaults.Values.First() : null;
    }

    private static bool IsDefaultValue(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" };

    private static bool IsWeakerEnumerator(TypeKey local, TypeKey concrete)
    {
        if (!TypeKey.SameDefinition(local, concrete)
            || !concrete.IsConstructed
            || concrete.Arguments.Length == 0)
        {
            return false;
        }

        if (!local.IsConstructed)
        {
            return true;
        }

        if (local.Arguments.Length != concrete.Arguments.Length)
        {
            return false;
        }

        var upgraded = false;
        for (var index = 0; index < local.Arguments.Length; index++)
        {
            var weaker = local.Arguments[index];
            var specific = concrete.Arguments[index];
            if (TypeKey.SameDefinition(weaker, specific) && weaker.Arguments.Length == specific.Arguments.Length)
            {
                continue;
            }

            if (IsObjectType(weaker) && !IsObjectType(specific))
            {
                upgraded = true;
                continue;
            }

            return false;
        }

        return upgraded;
    }

    private static bool IsObjectType(TypeKey type) =>
        type.Namespace == "System"
        && type.Name == "Object"
        && !type.IsConstructed;

    /// <summary>嵌套类型的两种拼法：外层在命名空间里（<c>…Dictionary.KeyCollection | Enumerator</c>）或名字里（<c>…Dictionary`2 | KeyCollection.Enumerator</c>）。</summary>
    private static bool NestedIn(TypeKey type, string outer) =>
        type.Namespace.EndsWith("." + outer, StringComparison.Ordinal)
        || type.Name.StartsWith(outer + ".", StringComparison.Ordinal);

    /// <summary>
    /// 枚举器局部换成带实参的类型之后，<c>get_Value</c> 还停在 <c>object</c>。
    /// 共享实例把引用类型实参收成 <c>object</c>，所以这里按引用类型写回。
    /// </summary>
    private static SemanticExpression SpecializeEnumeratorMember(SemanticExpression.Call call, IInstanceFieldLookup? lookup, string coreLib)
    {
        if (call.Receiver is null
            || ManagedType(call.Receiver.Type) is not { IsConstructed: true, Arguments.Length: > 0 } owner)
        {
            return call;
        }

        var name = call.Method?.Name ?? call.DisplayName;
        // Dictionary 的 ValueCollection / KeyCollection 枚举器也叫 Enumerator、也带两个实参，但 Current 是值 / 键，不是一对。
        if (name == "get_Current"
            && owner.Arguments.Length == 2
            && NestedIn(owner, "ValueCollection"))
        {
            return IsObjectType(owner.Arguments[1]) ? call : call with { Type = ElementConstraint(owner.Arguments[1], call.Evidence, lookup) };
        }

        if (name == "get_Current"
            && owner.Arguments.Length == 2
            && NestedIn(owner, "KeyCollection"))
        {
            return IsObjectType(owner.Arguments[0]) ? call : call with { Type = ElementConstraint(owner.Arguments[0], call.Evidence, lookup) };
        }

        if (name == "get_Current"
            && owner.Arguments.Length >= 2
            && owner.Name.Contains("Enumerator", StringComparison.Ordinal)
            && (IsDictionaryEnumeratorType(owner, lookup)
                || (ManagedType(call.Type) is { } ret && WellKnownBclMembers.IsKeyValuePair(ret))))
        {
            var pair = new TypeConstraint.ManagedValue(
                new TypeKey(
                    coreLib,
                    "System.Collections.Generic",
                    "KeyValuePair`2",
                    owner.Arguments),
                call.Evidence);
            return call.Type.Equals(pair) ? call : call with { Type = pair };
        }

        TypeKey? element = name switch
        {
            "get_Key" when owner.Arguments.Length >= 2 && (IsDictionaryEnumeratorType(owner, lookup) || WellKnownBclMembers.IsKeyValuePair(owner)) => owner.Arguments[0],
            "get_Value" when owner.Arguments.Length >= 2 && (IsDictionaryEnumeratorType(owner, lookup) || WellKnownBclMembers.IsKeyValuePair(owner)) => owner.Arguments[^1],
            "get_Current" when owner.Arguments.Length == 1
                && owner.Name.Contains("Enumerator", StringComparison.Ordinal) => owner.Arguments[0],
            _ => null
        };
        if (element is not { } member || IsObjectType(member))
        {
            return call;
        }

        var type = ElementConstraint(member, call.Evidence, lookup);
        return call.Type.Equals(type) ? call : call with { Type = type };
    }

    private static SemanticMethod RedirectEmbeddedPairCalls(SemanticMethod method, IInstanceFieldLookup? lookup, string coreLib) =>
        SemanticExpressionMap.Map(
            method,
            expression => expression is SemanticExpression.Call call ? RedirectPairFieldCall(call, lookup, coreLib) : expression);

    /// <summary>
    /// 值类型当 <c>this</c> 传的是字段地址。Key 在
    /// <c>KeyValuePair</c> 的 0 偏移，所以 <c>Int32.ToString(&amp;pair)</c>
    /// 和 <c>pair</c> 的地址相同。方法声明类型对得上 Key 才收成
    /// <c>pair.Key.ToString()</c>。2020–6000 的 KeyValuePair 布局都是先 Key。
    /// </summary>
    private static SemanticExpression RedirectPairFieldCall(SemanticExpression expression, IInstanceFieldLookup? lookup, string coreLib)
    {
        if (expression is not SemanticExpression.Call call)
        {
            return expression;
        }

        if (call.Receiver is null
            || call.Method is not { } method
            || method.Name is "get_Key" or "get_Value"
            || ManagedType(call.Receiver.Type) is not { Name: "KeyValuePair`2", Arguments: { Length: 2 } args }
            || !TypeKey.SameDefinition(method.DeclaringType, args[0]))
        {
            return call;
        }

        var key = new SemanticExpression.Call(
            new MethodKey(ManagedType(call.Receiver.Type) ?? KeyValuePairFor(coreLib), "get_Key"),
            "get_Key",
            call.Receiver,
            [],
            CallDispatch.Direct,
            PrimitiveOrReference(args[0], call.Evidence, lookup),
            call.Evidence);
        return call with { Receiver = key };
    }

    private static TypeConstraint PrimitiveOrReference(TypeKey type, EvidenceSet evidence, IInstanceFieldLookup? lookup)
    {
        var primitive = type.Namespace == "System"
            ? type.Name switch
            {
                "Boolean" => new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
                "Byte" => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
                "SByte" => new TypeConstraint.Integer(8, Signedness.Signed, evidence),
                "Int16" => new TypeConstraint.Integer(16, Signedness.Signed, evidence),
                "UInt16" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence),
                "Int32" => new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                "UInt32" => new TypeConstraint.Integer(32, Signedness.Unsigned, evidence),
                "Int64" => new TypeConstraint.Integer(64, Signedness.Signed, evidence),
                "UInt64" => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence),
                "Single" => new TypeConstraint.Float(32, evidence),
                "Double" => new TypeConstraint.Float(64, evidence),
                "Char" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, true),
                _ => (TypeConstraint?)null
            }
            : null;
        return primitive ?? ElementConstraint(type, evidence, lookup);
    }

    private static List<SemanticExpression.Local> UnassignedEnumeratorLocals(
        SemanticMethod method,
        IReadOnlySet<int> assigned)
    {
        var locals = new Dictionary<int, SemanticExpression.Local>();
        foreach (var expression in method.Blocks
                     .SelectMany(block => block.Statements)
                     .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Local local
                && !assigned.Contains(local.Id)
                && LooksLikeEnumerator(local.Type))
            {
                locals.TryAdd(local.Id, local);
            }
        }

        return [.. locals.Values];
    }

    private static bool LooksLikeEnumerator(TypeConstraint type)
    {
        var name = type switch
        {
            TypeConstraint.ManagedValue { Type.Name: { } value } => value,
            TypeConstraint.ManagedReference { Type.Name: { } reference } => reference,
            _ => null
        };
        return !string.IsNullOrEmpty(name)
            && name.Contains("Enumerator", StringComparison.Ordinal);
    }

    private static HashSet<int> AssignedLocals(SemanticMethod method)
    {
        var assigned = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                })
            {
                assigned.Add(local.Id);
            }
        }

        return assigned;
    }

    private static int NextLocalId(SemanticMethod method)
    {
        var max = -1;
        foreach (var expression in method.Blocks
                     .SelectMany(block => block.Statements)
                     .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Local local && local.Id > max)
            {
                max = local.Id;
            }
        }

        return max + 1;
    }

    private static bool IsStateMachineSlot(SemanticMethod method, SemanticExpression expression)
    {
        if (expression is SemanticExpression.Unknown { Reason: { } reason }
            && reason.Contains("未声明参数索引 -1", StringComparison.Ordinal))
        {
            return true;
        }

        // 静态宿主没有 this。折回之后还在且尚未定型（或明确为状态机类型）的 Parameter(-1) 才是状态机实例，
        // 若已有明确的非状态机具体类型则绝不误认。
        // 类型元数据、其他实例甚至构造调用也能带着同一状态机类型，类型相符不能证明是本次迭代的存储。
        return expression is SemanticExpression.Parameter { Index: -1 }
            && (IsStateMachineTyped(expression.Type)
                || (method.IsStatic && expression.Type is TypeConstraint.Unknown));
    }

    private static bool IsStateMachineTyped(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type.Name: { } name }
        && DisplayClassLambdaFolding.IsStateMachineName(name);

    private static bool IsMoveNext(string? display, string? method) =>
        NameIs(display, "MoveNext") || NameIs(method, "MoveNext");

    private static bool IsGetEnumerator(string? display, string? method) =>
        NameIs(display, "GetEnumerator") || NameIs(method, "GetEnumerator");

    private static bool NameIs(string? name, string expected)
    {
        if (string.IsNullOrEmpty(name))
        {
            return false;
        }

        var simple = CompilerGeneratedNames.NestedSimpleName(name);
        return simple.Equals(expected, StringComparison.Ordinal)
            || simple.EndsWith("." + expected, StringComparison.Ordinal)
            || simple.EndsWith("::" + expected, StringComparison.Ordinal);
    }
}
