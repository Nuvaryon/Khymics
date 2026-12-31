using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>使用块摘要求解死定义与只写对象，最终再按控制流区分同一局部的多次定义。</summary>
public static class JointDeadCodeSolver
{
    private const string SolverCursorKey = "joint.dead_code";

    // 从指定的零读定义反向传播。每条使用边只扣一次，环、活读者和不允许删除的定义自然截断传播。
    internal static void DrainUnused(
        HashSet<int> dead,
        Func<int, int> reads,
        Func<int, bool> eligible,
        Func<int, IEnumerable<int>> inputs)
    {
        var remaining = new Dictionary<int, int>();
        var frontier = new Queue<int>(dead.Where(eligible));
        while (frontier.TryDequeue(out var target))
        {
            DecompilerCancellation.Current.ThrowIfCancellationRequested();
            foreach (var source in inputs(target))
            {
                if (dead.Contains(source) || !eligible(source)) continue;
                if (!remaining.TryGetValue(source, out var count)) count = reads(source);
                remaining[source] = --count;
                if (count == 0 && dead.Add(source)) frontier.Enqueue(source);
            }
        }
    }

    /// <summary>
    /// 在 <see cref="IncrementalJointWorklist"/> 上执行增量脏块与 Def-Use 定向死代码消除（管线各中间阶段统一使用）。
    /// </summary>
    public static int SweepIncremental(
        IncrementalJointWorklist worklist,
        int maxCascadeRounds = int.MaxValue,
        bool includeCyclePruning = true)
    {
        ArgumentNullException.ThrowIfNull(worklist);
        if (IncrementalJointWorklist.IsDeadCodeSuppressed(worklist.Current))
        {
            return 0;
        }
        var key = includeCyclePruning ? SolverCursorKey : SolverCursorKey + ":acyclic";
        var totalRemoved = 0;
        var drain = maxCascadeRounds == int.MaxValue;
        Dictionary<int, SemanticBlock>? blockMapCache = null;

        while (maxCascadeRounds-- > 0 && worklist.TryBeginStep(key, out var window))
        {
            DecompilerCancellation.Current.ThrowIfCancellationRequested();
            var sinceEpoch = window.SinceEpoch;
            var deadCandidateLocals = new HashSet<int>();
            var blocksToVisit = new HashSet<int>();
            foreach (var localId in worklist.TrackedDefinedLocals)
            {
                if (worklist.GetExternalReadCount(localId) == 0
                    && !(worklist.Current.Locals.TryGet(localId, out var capSym) && capSym.IsCaptured))
                {
                    deadCandidateLocals.Add(localId);
                }
            }

            // 自读的计数与是否可删除无关。带副作用的 x = F(x) 必须保留到达这里的定义。
            if (deadCandidateLocals.Count > 0)
            {
                foreach (var summary in worklist.BlockSummaries)
                {
                    foreach (var (id, _, _, removable, _) in summary.Definitions)
                    {
                        if (!removable && worklist.GetSelfReadCount(id) != 0)
                        {
                            deadCandidateLocals.Remove(id);
                        }
                    }
                }
            }
            // 显式步进先消费零读定义，等直接死链耗尽后再解纯环。
            if (drain || includeCyclePruning && deadCandidateLocals.Count == 0)
            {
                ExpandDeadDefinitions(worklist, deadCandidateLocals, includeCyclePruning);
            }
            foreach (var id in deadCandidateLocals)
            {
                blocksToVisit.UnionWith(worklist.GetDefiningBlockIds(id));
            }

            // 2. O(1) 收集只写未逃逸临时编译器对象（DisplayClass / StateMachine），仅访问带 HasCompilerFieldStore 的基本块
            HashSet<int>? writeOnlyCompilerLocals = null;
            if (worklist.HasAnyBlockWithCompilerFieldStore)
            {
                foreach (var compLocalId in worklist.TrackedCompilerWriteLocals)
                {
                    if (worklist.IsIsolatedEphemeralCompilerObject(compLocalId))
                    {
                        (writeOnlyCompilerLocals ??= []).Add(compLocalId);
                    }
                }

                if (writeOnlyCompilerLocals is { Count: > 0 })
                {
                    foreach (var summary in worklist.BlockSummaries)
                    {
                        if ((summary.MemoryMask & BlockMemoryMask.HasCompilerFieldStore) != 0)
                        {
                            blocksToVisit.Add(summary.BlockId);
                        }
                    }
                }
            }

            foreach (var summary in worklist.BlockSummaries)
            {
                if (worklist.IsBlockDirtySince(summary.BlockId, sinceEpoch))
                {
                    blocksToVisit.Add(summary.BlockId);
                }
            }

            blockMapCache ??= BuildBlockDictionary(worklist.Current);
            var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
            var roundRemoved = 0;
            Dictionary<(string Name, int Arity), List<SemanticExpression.Call>>? lazyLiveCalls = null;
            Dictionary<SemanticStatement, SemanticStatement.StoreIntrinsic?>? directSaves = null;

            foreach (var blockId in blocksToVisit)
            {
                if (!blockMapCache.TryGetValue(blockId, out var block))
                {
                    continue;
                }

                ImmutableArray<SemanticStatement>.Builder? builder = null;
                for (var i = 0; i < block.Statements.Length; i++)
                {
                    var stmt = block.Statements[i];
                    var action = ClassifyStatementAction(
                        stmt,
                        deadCandidateLocals,
                        writeOnlyCompilerLocals,
                        worklist,
                        ref lazyLiveCalls,
                        ref directSaves,
                        out var replacement);
                    if (action == DeadAction.Keep)
                    {
                        var nestedRewritten = RewriteNestedLambdaVoidCalls(stmt, worklist, out var lambdaChanged);
                        if (lambdaChanged)
                        {
                            builder ??= CreatePrefixBuilder(block.Statements, i);
                            roundRemoved++;
                            stmt = nestedRewritten;
                        }

                        if (builder is { Count: > 0 } && IsAdjacentDuplicateFieldStore(builder[^1], stmt))
                        {
                            roundRemoved++;
                            continue;
                        }

                        if (i > 0 && builder is null && IsAdjacentDuplicateFieldStore(block.Statements[i - 1], stmt))
                        {
                            builder = CreatePrefixBuilder(block.Statements, i);
                            roundRemoved++;
                            continue;
                        }

                        builder?.Add(stmt);
                        continue;
                    }

                    builder ??= CreatePrefixBuilder(block.Statements, i);
                    roundRemoved++;
                    if (action == DeadAction.Replace && replacement is not null)
                    {
                        builder.Add(replacement);
                    }
                }

                if (builder is not null)
                {
                    var updatedBlock = block with { Statements = builder.ToImmutable() };
                    rewrittenBlocks[blockId] = updatedBlock;
                    blockMapCache[blockId] = updatedBlock;
                }
            }

            worklist.CompleteStep(window);
            if (roundRemoved > 0)
            {
                var nextMethod = IncrementalJointWorklist.ReplaceBlocksPreservingMetadata(worklist.Current, rewrittenBlocks);
                if (worklist.Commit(nextMethod, roundRemoved))
                {
                    totalRemoved += roundRemoved;
                    continue;
                }
            }

            if (worklist.HasAnyBlockWithFrameOp && worklist.HasAnyDirtyBlockWithMaskSince(
                sinceEpoch, BlockMemoryMask.HasFrameOp | BlockMemoryMask.HasUnresolvedStore | BlockMemoryMask.HasCall))
            {
                var after = DeadLocalElimination.SweepLostFramesAndSpZeroStores(worklist.Current, out var dropped);
                if (dropped > 0 && worklist.Commit(after, dropped))
                {
                    totalRemoved += dropped;
                    blockMapCache = null;
                    continue;
                }
            }

            if (includeCyclePruning)
            {
                var afterDefs = DeadLocalElimination.EliminateDeadDefinitions(worklist.Current, out var defDropped);
                if (defDropped > 0 && worklist.Commit(afterDefs, defDropped))
                {
                    totalRemoved += defDropped;
                    blockMapCache = null;
                }
            }
        }

        return totalRemoved;
    }

    public static int SweepFinal(IncrementalJointWorklist worklist)
    {
        ArgumentNullException.ThrowIfNull(worklist);
        var totalRemoved = 0;
        while (true)
        {
            totalRemoved += SweepIncremental(worklist);
            if (!worklist.TryBeginStep("joint.dead_code.final", out var window))
            {
                return totalRemoved;
            }

            var next = DeadLocalElimination.SweepCfgLivenessAndDefinitionsOnce(worklist.Current, out var cfgDropped);
            worklist.CompleteStep(window);
            if (cfgDropped > 0 && worklist.Commit(next, cfgDropped))
            {
                totalRemoved += cfgDropped;
                continue;
            }

            var (after, cleaned) = JointMemoryAndFrameSolver.DropDeadPromotedFrameAddressScaffolding(worklist.Current);
            if (cleaned == 0 || !worklist.Commit(after, cleaned))
            {
                return totalRemoved;
            }
            totalRemoved += cleaned;
        }
    }

    private enum DeadAction : byte
    {
        Keep = 0,
        Drop = 1,
        Replace = 2
    }

    private static DeadAction ClassifyStatementAction(
        SemanticStatement stmt,
        HashSet<int> deadCandidateLocals,
        HashSet<int>? writeOnlyCompilerLocals,
        IncrementalJointWorklist worklist,
        ref Dictionary<(string Name, int Arity), List<SemanticExpression.Call>>? lazyLiveCalls,
        ref Dictionary<SemanticStatement, SemanticStatement.StoreIntrinsic?>? directSaves,
        out SemanticStatement? replacement)
    {
        replacement = null;

        switch (stmt)
        {
            case SemanticStatement.Assign
            {
                Target: SemanticExpression.Local target,
                WritesThroughLocal: false,
                Value: var rhs
            } assign when deadCandidateLocals.Contains(target.Id):
            {
                var totalReads = worklist.GetTotalReadCount(target.Id);
                if (!ContainsFieldDataWriteIntrinsic(rhs)
                    && (IncrementalJointWorklist.IsStrictlyPureExpression(rhs)
                        || DeadLocalElimination.IsRemovableValue(rhs)))
                {
                    return DeadAction.Drop;
                }

                // HFA / 属性 getter 重物化去重：同一机器调用点已有活跃赋值时整句删除
                if (totalReads == 0
                    && rhs is SemanticExpression.Call unusedDupCall
                    && MayBeRematerializedDuplicateCall(unusedDupCall))
                {
                    lazyLiveCalls ??= DeadLocalElimination.BuildLiveCallsByShape(worklist.Current, worklist);
                    if (DeadLocalElimination.IsDuplicateOfLiveCall(unusedDupCall, lazyLiveCalls))
                    {
                        return DeadAction.Drop;
                    }
                }

                // 完全零读取的泛型虚表/接口槽查找原语无任何可见副作用，直接整句删除
                if (totalReads == 0
                    && (rhs is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.GenericVirtualMethodLookup }
                        || (rhs is SemanticExpression.RuntimeIntrinsic lookupInt
                            && (DeadLocalElimination.IsInterfaceInvokeDataLookup(lookupInt)
                                || lookupInt.Name is "il2cpp.virtual" or "il2cpp.interface"
                                || (lookupInt.Name == "call.unknown"
                                    && lookupInt.Arguments.Length >= 2
                                    && MethodInfoCallFolding.IsGenericVirtualLookup(lookupInt, worklist.SingleDefinitions))))))
                {
                    return DeadAction.Drop;
                }

                // 完全零读取的有副作用调用：把 `unused = Call(...)` 降级为 `Call(...)` 表达式语句（融合 VoidCallResultFolding）
                if (totalReads == 0
                    && (rhs is SemanticExpression.Call
                        || rhs is SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] }
                        || IsFieldDataWriteIntrinsic(rhs)))
                {
                    replacement = new SemanticStatement.Expression(rhs, assign.Evidence);
                    return DeadAction.Replace;
                }

                return DeadAction.Keep;
            }

            // 只写未逃逸临时编译器对象字段写（display.field = pure -> 删除，随后 display = new DisplayClass() 自动级联归零）
            case SemanticStatement.Assign
            {
                Target: SemanticExpression.Field
                {
                    Receiver: SemanticExpression.Local recvLocal,
                    Key.DeclaringType.Name: { } declaringName
                },
                Value: var compStoreVal
            } when writeOnlyCompilerLocals is not null
                && writeOnlyCompilerLocals.Contains(recvLocal.Id)
                && DeadLocalElimination.IsCompilerGeneratedTypeName(declaringName, recvLocal.Type)
                && !ContainsFieldDataWriteIntrinsic(compStoreVal)
                && (IncrementalJointWorklist.IsStrictlyPureExpression(compStoreVal)
                    || DeadLocalElimination.IsRemovableValue(compStoreVal)):
                return DeadAction.Drop;

            case SemanticStatement.Expression { Value: var expr }:
            {
                if (expr is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.GenericVirtualMethodLookup })
                {
                    return DeadAction.Drop;
                }

                if (expr is SemanticExpression.RuntimeIntrinsic { Operation: not null } pureQuery
                    && !IsFieldDataWriteIntrinsic(pureQuery)
                    && !EvaluationEffects.IsObservable(pureQuery)
                    && DeadLocalElimination.IsRemovableValue(pureQuery))
                {
                    return DeadAction.Drop;
                }

                if (expr is SemanticExpression.Call { StructureReturn: null } unusedCall)
                {
                    if (DeadLocalElimination.IsRemovableValue(unusedCall))
                    {
                        return DeadAction.Drop;
                    }

                    if (MayBeRematerializedDuplicateCall(unusedCall))
                    {
                        lazyLiveCalls ??= DeadLocalElimination.BuildLiveCallsByShape(worklist.Current, worklist);
                        if (DeadLocalElimination.IsDuplicateOfLiveCall(unusedCall, lazyLiveCalls))
                        {
                            return DeadAction.Drop;
                        }
                    }
                }

                if (expr is SemanticExpression.Field field
                    && (field.IsStatic || field.Receiver?.Type is TypeConstraint.ManagedValue)
                    && (field.Receiver is null || DeadLocalElimination.IsRemovableValue(field.Receiver)))
                {
                    return DeadAction.Drop;
                }

                return DeadAction.Keep;
            }

            case SemanticStatement.StoreIntrinsic store when Arm64RegisterSave.IsCandidate(
                store, TargetAbiDescriptor.For(worklist.Current.Abi), directOnly: false)
                && (directSaves ??= Arm64RegisterSave.Analyze(worklist.Current,
                    TargetAbiDescriptor.For(worklist.Current.Abi), directOnly: false)).TryGetValue(stmt, out var keptSave):
                if (keptSave is not null)
                {
                    replacement = keptSave;
                    return DeadAction.Replace;
                }

                return DeadAction.Drop;

            case SemanticStatement.Assign when DeadLocalElimination.IsDefaultInstanceFieldStore(stmt):
                return DeadAction.Drop;

            default:
                return DeadAction.Keep;
        }
    }

    private static bool MayBeRematerializedDuplicateCall(SemanticExpression.Call call)
    {
        if (call.Type is TypeConstraint.ManagedValue { Type.Name: "Void" })
        {
            return false;
        }

        var name = call.Method?.Name ?? call.DisplayName;
        return name.StartsWith("get_", StringComparison.Ordinal) || call.Type is TypeConstraint.ManagedValue;
    }

    private static void ExpandDeadDefinitions(
        IncrementalJointWorklist worklist, HashSet<int> dead, bool includeCyclePruning)
    {
        var nonPureDefinedLocals = new HashSet<int>();
        var pureCandidateLocals = new HashSet<int>();
        var feeds = new Dictionary<int, List<int>>();

        foreach (var summary in worklist.BlockSummaries)
        {
            foreach (var (localId, rhs, isPure, isRemovable, _) in summary.Definitions)
            {
                if ((!isPure && !isRemovable)
                    || (worklist.Current.Locals.TryGet(localId, out var capSym) && capSym.IsCaptured))
                {
                    nonPureDefinedLocals.Add(localId);
                    pureCandidateLocals.Remove(localId);
                    feeds.Remove(localId);
                    continue;
                }

                if (nonPureDefinedLocals.Contains(localId))
                {
                    continue;
                }

                pureCandidateLocals.Add(localId);
                if (!feeds.TryGetValue(localId, out var list))
                {
                    list = [];
                    feeds[localId] = list;
                }

                foreach (var node in SemanticExpressionWalk.All(rhs))
                {
                    if (node is SemanticExpression.Local readLoc && readLoc.Id != localId)
                    {
                        list.Add(readLoc.Id);
                    }
                }
            }
        }

        if (pureCandidateLocals.Count < 2)
        {
            return;
        }

        // 仅去无环链时，反向扣除随死赋值消失的读。保留所有仍被环引用的定义。
        if (!includeCyclePruning)
        {
            DrainUnused(dead, worklist.GetExternalReadCount, pureCandidateLocals.Contains, id => feeds[id]);
            return;
        }

        var pureInternalReads = new Dictionary<int, int>();
        foreach (var (targetId, sources) in feeds)
        {
            if (!pureCandidateLocals.Contains(targetId))
            {
                continue;
            }

            foreach (var srcId in sources)
            {
                if (pureCandidateLocals.Contains(srcId))
                {
                    pureInternalReads[srcId] = pureInternalReads.GetValueOrDefault(srcId) + 1;
                }
            }
        }

        var needed = new HashSet<int>();
        var queue = new Queue<int>();
        foreach (var id in pureCandidateLocals)
        {
            var externalNonSelfReads = worklist.GetExternalReadCount(id);
            var internalPureReads = pureInternalReads.GetValueOrDefault(id);
            if (externalNonSelfReads > internalPureReads && needed.Add(id))
            {
                queue.Enqueue(id);
            }
        }

        while (queue.TryDequeue(out var liveId))
        {
            if (!feeds.TryGetValue(liveId, out var sources))
            {
                continue;
            }

            foreach (var src in sources)
            {
                if (pureCandidateLocals.Contains(src) && needed.Add(src))
                {
                    queue.Enqueue(src);
                }
            }
        }

        pureCandidateLocals.ExceptWith(needed);
        dead.UnionWith(pureCandidateLocals);
    }

    private static bool IsAdjacentDuplicateFieldStore(SemanticStatement prev, SemanticStatement current)
    {
        if (prev is not SemanticStatement.Assign { Target: SemanticExpression.Field prevField, Value: var prevVal }
            || current is not SemanticStatement.Assign { Target: SemanticExpression.Field currField, Value: var currVal })
        {
            return false;
        }

        if (prevField.IsStatic != currField.IsStatic
            || !string.Equals(prevField.Key.Name, currField.Key.Name, StringComparison.Ordinal)
            || !TypeKey.SameDefinition(prevField.Key.DeclaringType, currField.Key.DeclaringType))
        {
            return false;
        }

        if (!IncrementalJointWorklist.IsStrictlyPureExpression(currVal)
            || (currField.Receiver is not null && !IncrementalJointWorklist.IsStrictlyPureExpression(currField.Receiver)))
        {
            return false;
        }

        return SameSimpleAtom(prevField.Receiver, currField.Receiver)
            && SameSimpleAtom(prevVal, currVal)
            && !HasOrderedEvidence(prev.Evidence)
            && !HasOrderedEvidence(current.Evidence);
    }

    private static bool SameSimpleAtom(SemanticExpression? a, SemanticExpression? b) =>
        (a, b) switch
        {
            (null, null) => true,
            (SemanticExpression.Local la, SemanticExpression.Local lb) => la.Id == lb.Id,
            (SemanticExpression.Parameter pa, SemanticExpression.Parameter pb) => pa.Index == pb.Index,
            (SemanticExpression.Constant ca, SemanticExpression.Constant cb) => Equals(ca.Value, cb.Value),
            _ => false
        };

    private static bool HasOrderedEvidence(Evidence.EvidenceSet evidence)
    {
        foreach (var item in evidence.Items)
        {
            if (item.RuleId.Contains("volatile", StringComparison.OrdinalIgnoreCase)
                || item.RuleId.Contains("release", StringComparison.OrdinalIgnoreCase)
                || item.RuleId.Contains("atomic", StringComparison.OrdinalIgnoreCase)
                || item.Note.Contains("stlr", StringComparison.OrdinalIgnoreCase)
                || item.Note.Contains("volatile", StringComparison.OrdinalIgnoreCase))
            {
                return true;
            }
        }

        return false;
    }

    private static ImmutableArray<SemanticStatement>.Builder CreatePrefixBuilder(
        ImmutableArray<SemanticStatement> statements,
        int firstSkippedIndex)
    {
        var builder = ImmutableArray.CreateBuilder<SemanticStatement>(Math.Max(0, statements.Length - 1));
        for (var k = 0; k < firstSkippedIndex; k++)
        {
            builder.Add(statements[k]);
        }

        return builder;
    }

    private static SemanticStatement RewriteNestedLambdaVoidCalls(
        SemanticStatement statement,
        IncrementalJointWorklist worklist,
        out bool changed)
    {
        var anyChanged = false;
        var next = SemanticExpressionRewrite.Statement(statement, expr =>
        {
            if (expr is not SemanticExpression.Lambda lambda)
            {
                return expr;
            }

            var updatedBody = lambda.Body;
            var bodyChanged = false;
            if (!lambda.Body.IsDefaultOrEmpty)
            {
                var bodyBuilder = ImmutableArray.CreateBuilder<SemanticStatement>(lambda.Body.Length);
                foreach (var innerStmt in lambda.Body)
                {
                    var rewrittenInner = RewriteNestedLambdaVoidCalls(innerStmt, worklist, out var innerLambdaChanged);
                    if (rewrittenInner is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local targetLoc,
                            Value: var rhs
                        } innerAssign
                        && !(worklist.Current.Locals.TryGet(targetLoc.Id, out var innerCap) && innerCap.IsCaptured)
                        && (worklist.GetTotalReadCount(targetLoc.Id) == 0
                            || rhs.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } }))
                    {
                        if (rhs is SemanticExpression.Call
                            || rhs is SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] }
                            || IsFieldDataWriteIntrinsic(rhs))
                        {
                            bodyBuilder.Add(new SemanticStatement.Expression(rhs, innerAssign.Evidence));
                            bodyChanged = true;
                            continue;
                        }

                        if (!ContainsFieldDataWriteIntrinsic(rhs)
                            && IncrementalJointWorklist.IsStrictlyPureExpression(rhs))
                        {
                            bodyChanged = true;
                            continue;
                        }
                    }

                    bodyChanged |= innerLambdaChanged;
                    bodyBuilder.Add(rewrittenInner);
                }

                if (bodyChanged)
                {
                    updatedBody = bodyBuilder.ToImmutable();
                }
            }

            var updatedGraph = lambda.Graph;
            var graphChanged = false;
            if (lambda.Graph is { } graph)
            {
                var graphWorklist = new IncrementalJointWorklist(graph);
                if (SweepIncremental(graphWorklist) > 0)
                {
                    updatedGraph = graphWorklist.Current;
                    graphChanged = true;
                }
            }

            if (!bodyChanged && !graphChanged)
            {
                return expr;
            }

            anyChanged = true;
            return lambda with { Body = updatedBody, Graph = updatedGraph };
        });

        changed = anyChanged;
        return next;
    }

    private static Dictionary<int, SemanticBlock> BuildBlockDictionary(SemanticMethod method)
    {
        var map = new Dictionary<int, SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            map[block.Id] = block;
        }

        return map;
    }

    internal static bool IsFieldDataWriteIntrinsic(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Operation: RuntimeOperation.FieldData,
            Arguments.Length: >= 3
        }
        || expression is SemanticExpression.RuntimeIntrinsic { Name: "il2cpp.set_field_value" };

    internal static bool ContainsFieldDataWriteIntrinsic(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(IsFieldDataWriteIntrinsic);
}
