using System.Collections.Immutable;
using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static partial class JointMemoryAndFrameSolver
{
    /// <summary>
    /// 基于 <see cref="PartitionByteStoreMap"/> 执行跨块（前向必经存储交集）+ 块内字节精确前递，
    /// 涵盖 <c>store.unknown</c>、<c>Unsafe.CopyBlock*</c>/<c>memcpy</c>、<c>Unsafe.InitBlock*</c>/<c>memset</c>，
    /// 并在全部读者已被精确前递后清理完全无逃逸读者的死临时栈帧拷贝。
    /// </summary>
    private static (SemanticMethod Method, int Folded) ForwardByteSpanStoresAndCleanScratch(JointAnalysisState state)
    {
        var method = state.Method;
        if (method.Blocks.Count == 0)
        {
            return (method, 0);
        }

        var fields = state.Fields;
        var context = method.Method.DeclaringType;
        var pointerSize = state.AbiDescriptor.PointerSize;

        var currentState = state;
        var totalForwardFolded = 0;

        // 0) 对即将被 `StaticFrame` `load.compound` 聚合读取的非可重入存储右值（如 `new byte[] {...}`、`() => ...`、单次方法调用），
        // 在原存储位点前提升为单次求值的临时 Local，保持严格求值次序与对象唯一性的同时使其可参与字节切片前递。
        var (hoistedMethod, hoistedCount) = PreHoistNonRepeatableCompoundFrameStores(currentState.Method, currentState);
        if (hoistedCount > 0)
        {
            currentState = JointAnalysisState.Build(hoistedMethod, fields, state.Abi, state.MemorySsa);
        }

        // 快速预扫描：收集全方法实际存在 `load.unknown`/`load.compound` 读取的非栈帧分区 `readNonFramePartitions`；
        // 在 `MonsterArmedCustomSet::.cctor` 等包含数万条只写不读数组存储的方法中，跳过未读堆分区的条目克隆（将 15.4s 降至 < 20ms）！
        static (bool HasAnyForwardCandidate, HashSet<(LinearAddressKind Kind, int RootId)> ReadNonFramePartitions) ScanReadPartitions(JointAnalysisState st)
        {
            var readParts = new HashSet<(LinearAddressKind Kind, int RootId)>();
            var anyLoadOrFrame = false;
            foreach (var blk in st.Method.Blocks)
            {
                foreach (var s in blk.Statements)
                {
                    if (s is SemanticStatement.StoreIntrinsic si && si.Arguments.Length >= 2)
                    {
                        var vc = FrameByteIntervals.ValueOperandCount(si);
                        var bIdx = vc > 0 && vc < si.Arguments.Length ? vc : 1;
                        if (st.TryResolveAddress(si.Arguments[bIdx], out var sLin)
                            && sLin.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca)
                        {
                            anyLoadOrFrame = true;
                        }
                    }

                    foreach (var expr in SemanticExpressionWalk.All(s))
                    {
                        if (expr is SemanticExpression.RuntimeIntrinsic
                            {
                                Kind: SemanticIntrinsicKind.LoadUnknown or SemanticIntrinsicKind.LoadCompound,
                                Arguments: var lArgs
                            })
                        {
                            anyLoadOrFrame = true;
                            if (TrySplitLoadAddressOperands(lArgs, st.SingleDefinitions, out var lb, out _)
                                && st.TryResolveAddress(lb, out var lLin)
                                && lLin.Kind is not (LinearAddressKind.Unknown or LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca))
                            {
                                readParts.Add((lLin.Kind, lLin.RootId));
                            }
                        }
                        else if (expr is SemanticExpression.Call { Method.Name: "CopyBlock" or "CopyBlockUnaligned" or "InitBlock" or "InitBlockUnaligned" or "Memcpy" or "Memset" }
                            || expr is SemanticExpression.RuntimeIntrinsic { Name: "memcpy" or "memmove" or "memset" or "call.memcpy" or "call.memmove" or "call.memset" or "il2cpp.memcpy" or "il2cpp.memset" })
                        {
                            anyLoadOrFrame = true;
                        }
                    }
                }
            }

            return (anyLoadOrFrame, readParts);
        }

        for (var round = 0; round < 3; round++)
        {
            var (hasCandidate, readNonFramePartitions) = ScanReadPartitions(currentState);
            if (!hasCandidate && hoistedCount == 0 && totalForwardFolded == 0)
            {
                return (method, 0);
            }

            var curMethod = currentState.Method;
            var escapedFrameIntervals = CollectEscapedFrameIntervals(currentState);
            var allStaticFrameWrites = CollectAllStaticFrameWriteSpans(curMethod, currentState, fields, context, pointerSize);
            var inMaps = SolveEntryStores(currentState, escapedFrameIntervals, readNonFramePartitions);

            var folded = 0;
            var rewrittenBlocks = new Dictionary<int, SemanticBlock>();

            foreach (var block in curMethod.Blocks)
            {
                if (!inMaps.TryGetValue(block.Id, out var activeMap)) continue;
                var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                var blockChanged = false;

                foreach (var stmt in block.Statements)
                {
                    if (TryReplayCompoundSliceToNonFrameDestination(
                        stmt,
                        activeMap,
                        currentState,
                        escapedFrameIntervals,
                        allStaticFrameWrites,
                        out var preReplayedStmts))
                    {
                        blockChanged = true;
                        folded += preReplayedStmts.Length;
                        foreach (var replayedStmt in preReplayedStmts)
                        {
                            stmts.Add(replayedStmt);
                            StepStoreMap(replayedStmt, activeMap, currentState, escapedFrameIntervals, fields, context, pointerSize, readNonFramePartitions);
                        }

                        continue;
                    }

                    var before = folded;
                    var nextStmt = SemanticExpressionRewrite.Statement(stmt, expr =>
                    {
                        if (expr is SemanticExpression.RuntimeIntrinsic
                            {
                                Kind: SemanticIntrinsicKind.LoadUnknown or SemanticIntrinsicKind.LoadCompound,
                                Arguments: var loadArgs
                            } load
                            && !FrameByteIntervals.IsVolatileOrAcquireLoad(load)
                            && TrySplitLoadAddressOperands(loadArgs, currentState.SingleDefinitions, out var baseExpr, out var disp)
                            && currentState.TryResolveAddress(baseExpr, out var linear)
                            && linear.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca or LinearAddressKind.HeapObject)
                        {
                            var targetAddr = linear with { Offset = linear.Offset + disp };
                            var readWidth = InferReadWidth(load, fields, context, pointerSize);
                            if ((targetAddr.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca)
                                && OverlapsEscapedFrameInterval(escapedFrameIntervals, targetAddr, readWidth))
                            {
                                return expr;
                            }
                            if (readWidth > 0
                                && activeMap.TryQueryLoad(
                                    targetAddr,
                                    readWidth,
                                    load.Type,
                                    load.Evidence,
                                    currentState.SingleDefinitions,
                                    fields,
                                    context,
                                    pointerSize,
                                    out var forwarded))
                            {
                                folded++;
                                return forwarded;
                            }
                        }

                        if (expr is SemanticExpression.Call callExpr && !callExpr.Arguments.IsEmpty && fields is not null)
                        {
                            ImmutableArray<SemanticExpression>.Builder? argBuilder = null;
                            for (var ai = 0; ai < callExpr.Arguments.Length; ai++)
                            {
                                var pType = !callExpr.ParameterTypes.IsDefaultOrEmpty && ai < callExpr.ParameterTypes.Length
                                    ? callExpr.ParameterTypes[ai]
                                    : null;
                                if (pType is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer)
                                {
                                    argBuilder?.Add(callExpr.Arguments[ai]);
                                    continue;
                                }

                                var argExpr = callExpr.Arguments[ai];
                                TypeConstraint.ManagedValue? targetMvType = null;
                                SemanticExpression? ptrOp = null;
                                if (argExpr is SemanticExpression.Unary
                                    {
                                        Operator: "cast" or "from_pointer",
                                        Type: TypeConstraint.ManagedValue mvCast,
                                        Operand: var castPtr
                                    })
                                {
                                    targetMvType = mvCast;
                                    ptrOp = castPtr;
                                }
                                else if (pType is TypeConstraint.ManagedValue { Type: var pVt } pMv
                                    && !BitSliceAlgebra.IsPrimitiveSystemValueType(pVt)
                                    && argExpr.Type is TypeConstraint.Integer or TypeConstraint.NativePointer)
                                {
                                    targetMvType = pMv;
                                    ptrOp = argExpr;
                                }

                                if (targetMvType is { Type: var byValVt } mvType
                                    && ptrOp is not null
                                    && fields.UnboxedInstanceSize(byValVt, context) is > 0 and var mvBytes
                                    && currentState.TryResolveAddress(ptrOp, out var argLin)
                                    && argLin.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca
                                    && !OverlapsEscapedFrameInterval(escapedFrameIntervals, argLin, mvBytes)
                                    && activeMap.TryQueryLoad(argLin, mvBytes, mvType, argExpr.Evidence, currentState.SingleDefinitions, fields, context, pointerSize, out var forwardedMv))
                                {
                                    if (argBuilder is null)
                                    {
                                        argBuilder = ImmutableArray.CreateBuilder<SemanticExpression>(callExpr.Arguments.Length);
                                        for (var k = 0; k < ai; k++) argBuilder.Add(callExpr.Arguments[k]);
                                    }

                                    argBuilder.Add(forwardedMv);
                                    folded++;
                                    continue;
                                }

                                argBuilder?.Add(argExpr);
                            }

                            if (argBuilder is not null)
                            {
                                return callExpr with { Arguments = argBuilder.ToImmutable() };
                            }
                        }

                        if (expr is SemanticExpression.RuntimeIntrinsic
                            {
                                Name: "call.memcpy" or "memcpy" or "call.memmove" or "memmove",
                                Arguments: [var mcDst, var mcSrc, var mcLen]
                            } mcIntr
                            && fields is not null
                            && SemanticConstants.TryInt64(mcLen, out var mcBytes) && mcBytes is > 0 and <= 1024
                            && currentState.TryResolveAddress(mcSrc, out var mcSrcLin)
                            && mcSrcLin.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca
                            && !OverlapsEscapedFrameInterval(escapedFrameIntervals, mcSrcLin, (int)mcBytes)
                            && (!currentState.TryResolveAddress(mcDst, out var mcDstLin) || mcDstLin.Kind is not (LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca))
                            && activeMap.TryQueryLoad(mcSrcLin, (int)mcBytes, new TypeConstraint.Unknown(mcIntr.Evidence), mcIntr.Evidence, currentState.SingleDefinitions, fields, context, pointerSize, out var forwardedBlockSrc)
                            && forwardedBlockSrc.Type is TypeConstraint.ManagedValue)
                        {
                            folded++;
                            return mcIntr with { Arguments = [mcDst, forwardedBlockSrc, mcLen] };
                        }

                        return expr;
                    }, descendIntoLambdas: false);

                    if (folded != before || !ReferenceEquals(nextStmt, stmt))
                    {
                        blockChanged = true;
                    }

                    stmts.Add(nextStmt);
                    StepStoreMap(nextStmt, activeMap, currentState, escapedFrameIntervals, fields, context, pointerSize, readNonFramePartitions);
                }

                if (blockChanged)
                {
                    rewrittenBlocks[block.Id] = block with { Statements = stmts.ToImmutable() };
                }
            }

            if (folded == 0)
            {
                break;
            }

            totalForwardFolded += folded;
            var afterRound = IncrementalJointWorklist.ReplaceBlocksPreservingMetadata(curMethod, rewrittenBlocks);
            var prunedRound = IncrementalJointWorklist.PruneDeadPureLocalsIncremental(afterRound).Method;
            currentState = JointAnalysisState.Build(prunedRound, fields, state.Abi, state.MemorySsa);
        }

        // 3. 若某个非逃逸 StaticFrame / DynamicAlloca 槽在全部加载前递完成后不再有任何读取/逃逸引用，
        // 清理其纯无副作用的死 CopyBlock / InitBlock / store.unknown / store.compound 写入（消除残留栈拷贝与死枚举器脚手架）。
        var (afterDeadFrameClean, cleanedCount) = DropUnreadNonEscapingFrameBlockStores(currentState, totalForwardFolded > 0);
        if (totalForwardFolded == 0 && cleanedCount == 0)
        {
            return (method, 0);
        }

        return (afterDeadFrameClean, totalForwardFolded + cleanedCount);
    }

    private static Dictionary<int, PartitionByteStoreMap> SolveEntryStores(
        JointAnalysisState state,
        Dictionary<(LinearAddressKind Kind, int RootId), List<ByteInterval>> escapedRoots,
        HashSet<(LinearAddressKind Kind, int RootId)> readNonFramePartitions)
    {
        var cfg = SemanticCfg.Build(state.Method);
        // 未解析的间接跳转可能进入任意块。只用该块内已知的写入。
        if (cfg.HasUnresolvedIndirectBranch)
            return cfg.Blocks.Keys.ToDictionary(id => id, _ => new PartitionByteStoreMap());

        var pending = new Queue<int>(cfg.ReversePostOrder());
        var queued = new HashSet<int>(pending);
        var entries = new Dictionary<int, PartitionByteStoreMap>(pending.Count);
        var exits = new Dictionary<int, PartitionByteStoreMap>(pending.Count);
        var incoming = new List<PartitionByteStoreMap>();
        while (pending.TryDequeue(out var id))
        {
            DecompilerCancellation.Current.ThrowIfCancellationRequested();
            queued.Remove(id);
            incoming.Clear();
            if (id != cfg.EntryBlockId)
            {
                foreach (var pred in cfg.PredecessorsOf(id))
                {
                    // 缺席的出口尚未到达。已到达但没有写入的空表必须参加交集。
                    if (!exits.TryGetValue(pred, out var exit)) continue;
                    if (cfg.Blocks[pred].ExceptionSuccessors.Contains(id))
                    {
                        // 抛出可能先于块末写入，同一目标还有普通边时也不能沿用出口事实。
                        incoming.Clear();
                        break;
                    }
                    incoming.Add(exit);
                }
            }

            var entry = PartitionByteStoreMap.Intersect(incoming);
            if (incoming.Count == 2)
            {
                AugmentCleanDiamondFrameSelects(id, entry, cfg, exits, state);
            }
            if (entries.TryGetValue(id, out var oldEntry) && oldEntry.ContentEquals(entry)) continue;
            entries[id] = entry;
            var next = entry.Clone();
            foreach (var stmt in cfg.Blocks[id].Statements)
                StepStoreMap(stmt, next, state, escapedRoots, state.Fields,
                    state.Method.Method.DeclaringType, state.AbiDescriptor.PointerSize, readNonFramePartitions);

            if (exits.TryGetValue(id, out var previous) && previous.ContentEquals(next)) continue;
            exits[id] = next;
            foreach (var successor in cfg.SuccessorsOf(id))
                if (queued.Add(successor)) pending.Enqueue(successor);
        }
        return entries;
    }

    private static void AugmentCleanDiamondFrameSelects(
        int joinBlockId,
        PartitionByteStoreMap entry,
        SemanticCfg cfg,
        IReadOnlyDictionary<int, PartitionByteStoreMap> exits,
        JointAnalysisState state)
    {
        var normalPreds = cfg.PredecessorsOf(joinBlockId, includeExceptions: false).ToList();
        var allPreds = cfg.PredecessorsOf(joinBlockId, includeExceptions: true).ToList();
        if (normalPreds.Count != 2 || allPreds.Count != 2)
        {
            return;
        }

        var pA = normalPreds[0];
        var pB = normalPreds[1];
        var predsA = cfg.PredecessorsOf(pA, includeExceptions: true).ToList();
        var predsB = cfg.PredecessorsOf(pB, includeExceptions: true).ToList();
        if (predsA.Count != 1 || predsB.Count != 1 || predsA[0] != predsB[0])
        {
            return;
        }

        var headId = predsA[0];
        if (!cfg.Blocks.TryGetValue(headId, out var headBlk)
            || !headBlk.ExceptionSuccessors.IsDefaultOrEmpty
            || headBlk.Statements.IsDefaultOrEmpty
            || headBlk.Statements[^1] is not SemanticStatement.ConditionalBranch { Condition: var cond, TrueBlock: var tId, FalseBlock: var fId }
            || !((tId == pA && fId == pB) || (tId == pB && fId == pA)))
        {
            return;
        }

        if (cfg.SuccessorsOf(tId, includeExceptions: true).Count() != 1
            || cfg.SuccessorsOf(fId, includeExceptions: true).Count() != 1
            || !exits.TryGetValue(tId, out var tExit)
            || !exits.TryGetValue(fId, out var fExit)
            || !PartitionByteStoreMap.IsRepeatableForwardExpression(cond)
            || EvaluationEffects.AnyObservable(cond))
        {
            return;
        }

        // 校验两臂均未改写 `cond` 所依赖的任何局部、形参或堆字段（`ABranchConditionIsNotReevaluatedAtTheJoinAfterAnArmChangedIt`）
        var condLocals = SemanticExpressionWalk.All(cond).OfType<SemanticExpression.Local>().Select(l => l.Id).ToHashSet();
        var condParams = SemanticExpressionWalk.All(cond).OfType<SemanticExpression.Parameter>().Select(p => p.Index).ToHashSet();
        var condReadsHeapField = SemanticExpressionWalk.All(cond).Any(n =>
            n is SemanticExpression.Field { IsStatic: false, Receiver: var r } && (r is null || r.Type is not TypeConstraint.ManagedValue)
            || n is SemanticExpression.Field { IsStatic: true }
            || n is SemanticExpression.ArrayElement or SemanticExpression.Dereference
            || n is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" });

        bool ArmPreservesCondition(int armId)
        {
            var armBlk = cfg.Blocks[armId];
            foreach (var st in armBlk.Statements)
            {
                var wr = SemanticVariableWrites.Of(st);
                if (wr.Locals.Overlaps(condLocals) || wr.Parameters.Overlaps(condParams))
                {
                    return false;
                }

                if (condReadsHeapField)
                {
                    if (StatementHasAnyCall(st) || st is SemanticStatement.MemoryFence
                        || st is SemanticStatement.Assign { Target: not (SemanticExpression.Local or SemanticExpression.Parameter) })
                    {
                        return false;
                    }

                    if (st is SemanticStatement.StoreIntrinsic armStore)
                    {
                        var vc = FrameByteIntervals.ValueOperandCount(armStore);
                        var bIdx = vc > 0 && vc < armStore.Arguments.Length ? vc : 1;
                        if (bIdx >= armStore.Arguments.Length
                            || !state.TryResolveAddress(armStore.Arguments[bIdx], out var sLin)
                            || sLin.Kind is not (LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca))
                        {
                            return false;
                        }
                    }
                }
            }

            return true;
        }

        if (!ArmPreservesCondition(tId) || !ArmPreservesCondition(fId))
        {
            return;
        }

        // 同时仅当合并块内确实存在从该栈槽读取的消费者时才构建 `ssa.select`（避免在无人读取槽上凭空膨胀表达式树）
        var joinHasFrameLoad = cfg.Blocks[joinBlockId].Statements
            .SelectMany(SemanticExpressionWalk.All)
            .Any(n => n is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" });
        if (!joinHasFrameLoad)
        {
            return;
        }

        foreach (var (partKey, tList) in tExit.Partitions)
        {
            if (partKey.Kind is not (LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca)
                || !fExit.Partitions.TryGetValue(partKey, out var fList))
            {
                continue;
            }

            foreach (var te in tList)
            {
                if (te.IsZeroFill
                    || te.ValueSliceOffset != 0
                    || !PartitionByteStoreMap.IsRepeatableForwardExpression(te.Value)
                    || SemanticExpressionWalk.All(te.Value).Any(n => n is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" }))
                {
                    continue;
                }

                foreach (var fe in fList)
                {
                    if (!fe.Span.ExactMatch(te.Span))
                    {
                        continue;
                    }

                    if (fe.IsZeroFill
                        || fe.ValueSliceOffset != 0
                        || !PartitionByteStoreMap.IsRepeatableForwardExpression(fe.Value)
                        || SemanticExpressionWalk.All(fe.Value).Any(n => n is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" }))
                    {
                        break;
                    }

                    if (JointBlockEquality.SameOperations(te.Value, fe.Value))
                    {
                        break;
                    }

                    var selType = TypeConstraintShape.Same(te.Value.Type, fe.Value.Type)
                        ? te.Value.Type
                        : new TypeConstraint.Unknown(cond.Evidence);
                    var selectExpr = new SemanticExpression.RuntimeIntrinsic("ssa.select", [cond, te.Value, fe.Value], selType, cond.Evidence);
                    entry.RecordStore(new LinearAddress(partKey.Kind, partKey.RootId, te.Span.Start), te.Span.Length, selectExpr, isZeroFill: false);
                    break;
                }
            }
        }
    }

    private static void StepStoreMap(
        SemanticStatement stmt,
        PartitionByteStoreMap map,
        JointAnalysisState state,
        Dictionary<(LinearAddressKind Kind, int RootId), List<ByteInterval>> escapedRoots,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize,
        HashSet<(LinearAddressKind Kind, int RootId)>? readNonFramePartitions = null)
    {
        bool ShouldRecordPartition(LinearAddress addr) =>
            addr.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca
            || readNonFramePartitions is null
            || readNonFramePartitions.Contains((addr.Kind, addr.RootId));

        if (stmt is SemanticStatement.MemoryFence)
        {
            map.Clear();
            return;
        }

        // 1) 识别块内存拷贝 / 清零（Unsafe.CopyBlock* / Unsafe.InitBlock* / call.memcpy / call.memset）
        if (TryMatchBlockMemoryWrite(stmt, state, fields, context, pointerSize, out var blockDst, out var blockBytes, out var srcVal, out var isZero, map))
        {
            if (blockDst.Kind is not (LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca))
            {
                map.InvalidateHeapFieldDependentEntries();
            }

            if (!ShouldRecordPartition(blockDst))
            {
                return;
            }

            if (blockBytes > 0)
            {
                if (isZero)
                {
                    map.RecordStore(blockDst, blockBytes, srcVal!, isZeroFill: true);
                }
                else if (srcVal is not null)
                {
                    map.RecordStore(blockDst, blockBytes, srcVal, isZeroFill: false);
                }
                else
                {
                    map.ClobberPartition(blockDst.Kind, blockDst.RootId, new ByteInterval(blockDst.Offset, blockBytes));
                }
            }
            else
            {
                map.ClobberPartition(blockDst.Kind, blockDst.RootId, ByteInterval.Any);
            }

            return;
        }

        // 2) 识别单值原始存储 store.unknown / 单值 store.compound(val, base[, disp])
        if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
            && TrySplitSingleValueStoreOperands(store, state.SingleDefinitions, out var storedVal, out var addrBase, out var disp))
        {
            if (state.TryResolveAddress(addrBase, out var linear) && linear.Kind != LinearAddressKind.Unknown)
            {
                if (linear.Kind == LinearAddressKind.HeapObject)
                {
                    map.ClobberOtherHeapObjects(linear.RootId);
                    map.InvalidateHeapFieldDependentEntries();
                }
                else if (linear.Kind is not (LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca))
                {
                    map.InvalidateHeapFieldDependentEntries();
                }

                var targetAddr = linear with { Offset = linear.Offset + disp };
                if (!ShouldRecordPartition(targetAddr))
                {
                    return;
                }

                var defaultSingleBytes = store.Name == "store.compound" ? pointerSize * 2 : pointerSize;
                var storeBytes = store.AccessWidth > 0
                    ? store.AccessWidth
                    : BitSliceAlgebra.EstimateByteWidth(storedVal.Type, fields, context, pointerSize) ?? defaultSingleBytes;
                if (store.Name == "store.compound" && store.AccessWidth == 0 && storedVal.Type is not TypeConstraint.ManagedValue)
                {
                    storeBytes = Math.Max(storeBytes, defaultSingleBytes);
                }

                // 帧槽间 16B/32B `load.compound` -> `store.compound` 原样字节切片重放（如 `InitightRange` 的 `PlayAbility` 结构体分块栈拷贝）
                if (store.Name == "store.compound"
                    && targetAddr.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca)
                {
                    if (storedVal is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: var ilcArgs } ilc
                        && !FrameByteIntervals.IsVolatileOrAcquireLoad(ilc)
                        && TrySplitLoadAddressOperands(ilcArgs, state.SingleDefinitions, out var ilcBase, out var ilcDisp)
                        && state.TryResolveAddress(ilcBase, out var ilcLin)
                        && ilcLin.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca
                        && map.CaptureRelativeSlice(ilcLin with { Offset = ilcLin.Offset + ilcDisp }, storeBytes) is { } inlineSlice)
                    {
                        map.ReplayRelativeSlice(targetAddr, storeBytes, inlineSlice);
                        return;
                    }

                    if (storedVal is SemanticExpression.Local svLoc
                        && map.TryGetCompoundLocalSlice(svLoc.Id, out var snapW, out var savedSlice)
                        && snapW == storeBytes)
                    {
                        map.ReplayRelativeSlice(targetAddr, storeBytes, savedSlice);
                        return;
                    }
                }

                var unwrappedStored = storedVal is SemanticExpression.Local tlsLoc && state.SingleDefinitions.TryGetValue(tlsLoc.Id, out var tlsDef)
                    ? tlsDef
                    : storedVal;
                var isTlsCanaryStore = targetAddr.Kind == LinearAddressKind.StaticFrame
                    && unwrappedStored is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown",
                        Arguments: [var tlsBase, ..]
                    }
                    && SemanticExpressionWalk.All(tlsBase is SemanticExpression.Local tbLoc && state.SingleDefinitions.TryGetValue(tbLoc.Id, out var tbDef) ? tbDef : tlsBase)
                        .Any(n => n is SemanticExpression.RuntimeIntrinsic ri && (ri.Name == "arm64.mrs" || ri.Name.StartsWith("arm64.mrs.", StringComparison.Ordinal)));

                if (!isTlsCanaryStore && PartitionByteStoreMap.IsRepeatableForwardExpression(storedVal))
                {
                    var effectiveStored = TruncateWideIntegerForNarrowLane(storedVal, storeBytes, store.Evidence);
                    var isZeroConst = SemanticConstants.TryInt64(effectiveStored, out var cVal) && cVal == 0;
                    map.RecordStore(targetAddr, storeBytes, effectiveStored, isZeroFill: isZeroConst);
                    if (store.Name == "store.compound" && store.AccessWidth == 0 && storeBytes > pointerSize && storeBytes < defaultSingleBytes)
                    {
                        var padZero = new SemanticExpression.Constant(0, new TypeConstraint.Integer(32, Signedness.Signed, store.Evidence), store.Evidence);
                        map.RecordStore(targetAddr with { Offset = targetAddr.Offset + storeBytes }, defaultSingleBytes - storeBytes, padZero, isZeroFill: true);
                    }
                }
                else
                {
                    map.ClobberPartition(targetAddr.Kind, targetAddr.RootId, new ByteInterval(targetAddr.Offset, storeBytes));
                }
            }
            else
            {
                map.ClobberAllMutableExceptNonEscapingFrames(state);
                map.InvalidateHeapFieldDependentEntries();
            }

            return;
        }

        // 2b) 识别双寄存器复合存储 store.compound(v0, v1, base[, disp])（含 8B `stp w0, w1`、16B `stp x0, x1` 与 32B SIMD `stp q0, q1`）
        if (pointerSize == 8
            && stmt is SemanticStatement.StoreIntrinsic compoundStore
            && TrySplitTwoValueCompoundStoreOperands(compoundStore, state.SingleDefinitions, out var cVal0, out var cVal1, out var cBase, out var cDisp, allow32ByteSimdPair: true))
        {
            if (state.TryResolveAddress(cBase, out var cLinear)
                && cLinear.Kind != LinearAddressKind.Unknown)
            {
                if (cLinear.Kind == LinearAddressKind.HeapObject)
                {
                    map.ClobberOtherHeapObjects(cLinear.RootId);
                    map.InvalidateHeapFieldDependentEntries();
                }
                else if (cLinear.Kind is not (LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca))
                {
                    map.InvalidateHeapFieldDependentEntries();
                }

                if (!ShouldRecordPartition(cLinear))
                {
                    return;
                }

                var laneBytes = InferTwoValueCompoundLaneWidth(compoundStore, cVal0, cVal1, state.SingleDefinitions, fields, context, pointerSize);
                if (laneBytes is 4 or 8 or 16
                    && (laneBytes == 4 || (BitSliceAlgebra.EstimateByteWidth(cVal0.Type, fields, context, pointerSize) ?? laneBytes) <= laneBytes)
                    && (laneBytes == 4 || (BitSliceAlgebra.EstimateByteWidth(cVal1.Type, fields, context, pointerSize) ?? laneBytes) <= laneBytes))
                {
                    var lowAddr = cLinear with { Offset = cLinear.Offset + cDisp };
                    var highAddr = cLinear with { Offset = cLinear.Offset + cDisp + laneBytes };
                    if (PartitionByteStoreMap.IsRepeatableForwardExpression(cVal0))
                    {
                        var eff0 = TruncateWideIntegerForNarrowLane(cVal0, laneBytes, compoundStore.Evidence);
                        var z0 = SemanticConstants.TryInt64(eff0, out var cv0) && cv0 == 0;
                        map.RecordStore(lowAddr, laneBytes, eff0, isZeroFill: z0);
                    }
                    else
                    {
                        map.ClobberPartition(lowAddr.Kind, lowAddr.RootId, new ByteInterval(lowAddr.Offset, laneBytes));
                    }

                    if (PartitionByteStoreMap.IsRepeatableForwardExpression(cVal1))
                    {
                        var eff1 = TruncateWideIntegerForNarrowLane(cVal1, laneBytes, compoundStore.Evidence);
                        var z1 = SemanticConstants.TryInt64(eff1, out var cv1) && cv1 == 0;
                        map.RecordStore(highAddr, laneBytes, eff1, isZeroFill: z1);
                    }
                    else
                    {
                        map.ClobberPartition(highAddr.Kind, highAddr.RootId, new ByteInterval(highAddr.Offset, laneBytes));
                    }

                    return;
                }
            }
        }

        if (stmt is SemanticStatement.StoreIntrinsic otherStore)
        {
            if (otherStore.Arguments.Length >= 2)
            {
                var valueCount = FrameByteIntervals.ValueOperandCount(otherStore);
                var addrIdx = valueCount > 0 && valueCount < otherStore.Arguments.Length ? valueCount : 1;
                if (state.TryResolveAddress(otherStore.Arguments[addrIdx], out var clobberLinear))
                {
                    map.ClobberPartition(clobberLinear.Kind, clobberLinear.RootId, ByteInterval.Any);
                    return;
                }
            }

            map.ClobberAllMutableExceptNonEscapingFrames(state);
            return;
        }

        // 被改写的变量既可能出现在存入的值中，也可能是堆地址的根。
        if (stmt is SemanticStatement.Assign { Target: var target, Value: var assignRhs }
            && target is SemanticExpression.Local or SemanticExpression.Parameter)
        {
            if (target is SemanticExpression.Local local)
            {
                map.RemoveEntriesMentioningLocal(local.Id);
                if (assignRhs is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: var lcArgs } lcIntr
                    && !FrameByteIntervals.IsVolatileOrAcquireLoad(lcIntr)
                    && TrySplitLoadAddressOperands(lcArgs, state.SingleDefinitions, out var lcBase, out var lcDisp)
                    && state.TryResolveAddress(lcBase, out var lcLin)
                    && lcLin.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca)
                {
                    var lcW = lcIntr.AccessWidth > 0 ? lcIntr.AccessWidth : pointerSize * 2;
                    map.RecordCompoundLocalSlice(local.Id, lcW, map.CaptureRelativeSlice(lcLin with { Offset = lcLin.Offset + lcDisp }, lcW));
                }
            }
            else
            {
                map.RemoveEntriesMentioningVariable(((SemanticExpression.Parameter)target).Index, parameter: true);
            }
            if (target.Type is TypeConstraint.ManagedReference && state.TryResolveAddress(target, out var root)
                && root.Kind == LinearAddressKind.HeapObject)
                map.ClobberPartition(root.Kind, root.RootId, ByteInterval.Any);
        }

        if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Field { Key: var mutatedFk, Receiver: var fieldRecv } })
        {
            if (fieldRecv is null || fieldRecv.Type is not TypeConstraint.ManagedValue)
            {
                map.InvalidateHeapFieldDependentEntries(mutatedFk);
            }

            if (fieldRecv is not null && state.TryResolveAddress(fieldRecv, out var recvAddr))
            {
                map.ClobberPartition(recvAddr.Kind, recvAddr.RootId, ByteInterval.Any);
            }
        }

        if (StatementHasAnyCall(stmt))
        {
            map.ClobberAllMutableExceptNonEscapingFrames(state);
            map.InvalidateHeapFieldDependentEntries();
            foreach (var ((kind, rootId), intervals) in escapedRoots)
            {
                foreach (var interval in intervals)
                {
                    map.ClobberPartition(kind, rootId, interval);
                }
            }

            // AAPCS64 §6.5：`StructureReturn`（`x8`）仅在当前调用指令处覆写目标缓冲区 `[sret, sret + sizeof(R))`，绝不跨语句逃逸指针别名！
            foreach (var expr in SemanticExpressionWalk.All(stmt))
            {
                var (sretExpr, retType) = expr switch
                {
                    SemanticExpression.Call { StructureReturn: { } sr, Type: var ct } => (sr, ct),
                    SemanticExpression.RuntimeIntrinsic { StructureReturn: { } isr, Type: var it } => (isr, it),
                    _ => ((SemanticExpression?)null, (TypeConstraint?)null)
                };
                if (sretExpr is not null && state.TryResolveAddress(sretExpr, out var sretLinear) && sretLinear.Kind != LinearAddressKind.Unknown)
                {
                    var sretBytes = BitSliceAlgebra.EstimateByteWidth(retType, fields, context, pointerSize);
                    var sretInterval = sretBytes is > 0
                        ? new ByteInterval(sretLinear.Offset, sretBytes.Value)
                        : ByteInterval.Any;
                    map.ClobberPartition(sretLinear.Kind, sretLinear.RootId, sretInterval);
                }
            }
        }
    }

    private static bool TryMatchBlockMemoryWrite(
        SemanticStatement stmt,
        JointAnalysisState state,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize,
        out LinearAddress dstAddress,
        out int byteLength,
        out SemanticExpression? sourceValue,
        out bool isZeroFill,
        PartitionByteStoreMap? activeMap = null)
    {
        dstAddress = default;
        byteLength = 0;
        sourceValue = null;
        isZeroFill = false;

        if (stmt is not SemanticStatement.Expression { Value: var expr })
        {
            return false;
        }

        SemanticExpression? dstPtr = null;
        SemanticExpression? srcOrVal = null;
        SemanticExpression? lenExpr = null;
        var isMemset = false;

        switch (expr)
        {
            case SemanticExpression.Call
            {
                Method: { } callee,
                Arguments: [var a0, var a1, var a2]
            } when callee.Name is "CopyBlock" or "CopyBlockUnaligned" or "Memcpy":
                dstPtr = a0;
                srcOrVal = a1;
                lenExpr = a2;
                break;

            case SemanticExpression.Call
            {
                Method: { } callee,
                Arguments: [var a0, var a1, var a2]
            } when callee.Name is "InitBlock" or "InitBlockUnaligned" or "Memset":
                dstPtr = a0;
                srcOrVal = a1;
                lenExpr = a2;
                isMemset = true;
                break;

            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "memcpy" or "memmove" or "il2cpp.memcpy" or "call.memcpy" or "call.memmove" or "il2cpp.memmove",
                MarksReference: false,
                StructureReturn: null,
                IsTailCall: false,
                Arguments: [var m0, var m1, var m2, ..]
            }:
                dstPtr = m0;
                srcOrVal = m1;
                lenExpr = m2;
                break;

            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "memset" or "il2cpp.memset" or "call.memset",
                MarksReference: false,
                StructureReturn: null,
                IsTailCall: false,
                Arguments: [var s0, var s1, var s2, ..]
            }:
                dstPtr = s0;
                srcOrVal = s1;
                lenExpr = s2;
                isMemset = true;
                break;
        }

        if (dstPtr is null || srcOrVal is null || lenExpr is null)
        {
            return false;
        }

        if (!state.TryResolveAddress(dstPtr, out dstAddress) || dstAddress.Kind == LinearAddressKind.Unknown)
        {
            return false;
        }

        var fromSizeOf = false;
        if (SemanticConstants.TryInt64(lenExpr, out var constLen) && constLen is > 0 and <= 1024)
        {
            byteLength = (int)constLen;
        }
        else if (state.TryExtractRawSizeOf(lenExpr, out var sizedType, out _))
        {
            fromSizeOf = true;
            if (fields?.UnboxedInstanceSize(sizedType, context) is > 0 and var resolvedSize)
            {
                byteLength = resolvedSize;
            }
            else if (fields?.IsValueType(sizedType, context) == false)
            {
                byteLength = pointerSize;
            }
        }

        if (isMemset)
        {
            if (SemanticConstants.TryInt64(srcOrVal, out var fillByte) && fillByte == 0)
            {
                isZeroFill = true;
                sourceValue = new SemanticExpression.Constant(
                    0,
                    new TypeConstraint.Integer(8, Signedness.Unsigned, stmt.Evidence, IsZeroLiteral: true),
                    stmt.Evidence);
            }

            return true;
        }

        if (UnifiedMemoryFacts.IsZeroOrDefaultExpression(JointAnalysisState.PeelAddressCasts(srcOrVal)))
        {
            isZeroFill = true;
            sourceValue = new SemanticExpression.Constant(
                0,
                new TypeConstraint.Integer(8, Signedness.Unsigned, stmt.Evidence, IsZeroLiteral: true),
                stmt.Evidence);
            return true;
        }

        // CopyBlockUnaligned((byte*)dstSlot, (byte*)valueExpr, sizeof(T))：
        // 在 IL2CPP / FGS 部分共享泛型语义 IR 中，当源操作数已经被解包为按值或托管引用右值表达式（如 `(byte*)item.Value` 或 `&localVal`），直接提取其承载的值。
        var unwrappedSrc = UnwrapCopyBlockValueSource(srcOrVal, byteLength, fromSizeOf, state, fields, context, pointerSize);
        if (unwrappedSrc is null
            && activeMap is not null
            && byteLength > 0
            && state.TryResolveAddress(srcOrVal, out var srcFrameAddr)
            && srcFrameAddr.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca
            && activeMap.TryQueryLoad(srcFrameAddr, byteLength, new TypeConstraint.Unknown(stmt.Evidence), stmt.Evidence, state.SingleDefinitions, fields, context, pointerSize, out var mapSrcVal))
        {
            unwrappedSrc = mapSrcVal;
        }

        if (unwrappedSrc is not null && PartitionByteStoreMap.IsRepeatableForwardExpression(unwrappedSrc))
        {
            // PartitionByteStoreMap 在每次 Assign 时已经精确调用 InvalidateReferencingLocal 并在多前驱汇合时取交集，
            // 只要被引用的局部变量未发生按引用隐藏写（_byRefWrites），即便它在方法入口带死 default 初值也可安全前向转发。
            if (SemanticExpressionWalk.All(unwrappedSrc).OfType<SemanticExpression.Local>().All(l => !state.IsByRefWritten(l.Id)))
            {
                sourceValue = unwrappedSrc;
            }
        }

        return true;
    }

    private static SemanticExpression? UnwrapCopyBlockValueSource(
        SemanticExpression srcArg,
        int expectedBytes,
        bool fromSizeOf,
        JointAnalysisState state,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize)
    {
        if (expectedBytes <= 0)
        {
            return null;
        }

        var peeled = JointAnalysisState.PeelAddressCasts(srcArg);
        while (peeled is SemanticExpression.Call { Method.Name: "AsPointer", Arguments: [var asPtrArg] })
        {
            peeled = JointAnalysisState.PeelAddressCasts(asPtrArg);
        }

        if (peeled is SemanticExpression.AddressOf { Target: var target })
        {
            var targetBytes = BitSliceAlgebra.EstimateByteWidth(target.Type, fields, context, pointerSize);
            return targetBytes == expectedBytes ? target : null;
        }

        if (state.TryResolveAddress(peeled, out var srcLin))
        {
            if (srcLin.Kind == LinearAddressKind.HeapObject
                && fields is not null
                && SymbolicAddressLattice.TryEvaluate(peeled, state, out var symSrc)
                && symSrc.IsConstantOffsetFromRoot
                && symSrc.Root is { Kind: SymRootKind.Param or SymRootKind.LocalObject, Type: { } heapClsKey, Anchor: { } heapOwnerExpr }
                && InstanceOffsetFields.Resolve(heapClsKey, symSrc.Displacement, heapOwnerExpr, fields, context, srcArg.Evidence) is { } resolvedField
                && BitSliceAlgebra.EstimateByteWidth(resolvedField.Type, fields, context, pointerSize) == expectedBytes)
            {
                return resolvedField;
            }

            return null;
        }

        // 若 srcArg 不是指向栈/堆槽位的线性地址，而是直接被强转成 `(byte*)val` 的标量/结构体，
        // 或在 FGS `sizeof(TRef)` 协议下被解包为 8 字节托管引用右值（例如 `(byte*)item.Value` 其中 `item.Value : IBinding`）。
        if (peeled.Type is not (TypeConstraint.NativePointer or TypeConstraint.ManagedByRef))
        {
            if (peeled.Type is TypeConstraint.ManagedReference)
            {
                return fromSizeOf && expectedBytes == pointerSize ? peeled : null;
            }

            var valBytes = BitSliceAlgebra.EstimateByteWidth(peeled.Type, fields, context, pointerSize);
            if (valBytes == expectedBytes)
            {
                return peeled;
            }
        }

        return null;
    }

    private static (SemanticMethod Method, int Cleaned) DropUnreadNonEscapingFrameBlockStores(
        JointAnalysisState state,
        bool anyLoadsForwarded = false)
    {
        var method = state.Method;
        if (IncrementalJointWorklist.IsDeadCodeSuppressed(method) && !anyLoadsForwarded)
        {
            return (method, 0);
        }

        var fields = state.Fields;
        var context = method.Method.DeclaringType;
        var pointerSize = state.AbiDescriptor.PointerSize;

        static bool IsPureOrStackFrameLoadExpr(SemanticExpression expr, JointAnalysisState st) =>
            !SemanticExpressionWalk.All(expr).Any(node => node switch
            {
                SemanticExpression.Call call => !KnownPureCalls.IsPure(call),
                SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Await or SemanticExpression.Lambda or SemanticExpression.Dereference => true,
                SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: var la } ld =>
                    FrameByteIntervals.IsVolatileOrAcquireLoad(ld)
                    || !TrySplitLoadAddressOperands(la, st.SingleDefinitions, out var lb, out _)
                    || !st.TryResolveAddress(lb, out var ll)
                    || ll.Kind is not (LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca),
                SemanticExpression.RuntimeIntrinsic ri => ri.Name.StartsWith("load.", StringComparison.Ordinal)
                    && ri.Name != "load.compound_part"
                    && ri.Name != RegisterLanes.Load,
                SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "sdiv" or "srem" or "div.un" or "rem.un" } => true,
                SemanticExpression.Unary { Operator: "unbox" or "unbox_any" or "checked_cast" or "*" or "deref" or "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec" or "&" or "addr_of" } => true,
                _ => false
            });

        // 迭代排除无人读取的纯/栈加载局部赋值（如 `num = num2 + 72` 或已切片重放完毕的 `obj = load.compound(num, 4704L)`）
        var liveReadLocals = new HashSet<int>();
        for (var livenessRound = 0; livenessRound < 4; livenessRound++)
        {
            var nextLive = new HashSet<int>();
            foreach (var blk in method.Blocks)
            {
                foreach (var st in blk.Statements)
                {
                    if (st is SemanticStatement.Assign { Target: SemanticExpression.Local lhsLoc, Value: var rhsExpr })
                    {
                        if (livenessRound > 0 && !liveReadLocals.Contains(lhsLoc.Id) && IsPureOrStackFrameLoadExpr(rhsExpr, state))
                        {
                            continue;
                        }

                        foreach (var n in SemanticExpressionWalk.All(rhsExpr))
                        {
                            if (n is SemanticExpression.Local rl) nextLive.Add(rl.Id);
                        }
                    }
                    else
                    {
                        foreach (var n in SemanticExpressionWalk.All(st))
                        {
                            if (n is SemanticExpression.Local rl) nextLive.Add(rl.Id);
                        }
                    }
                }
            }

            if (livenessRound > 0 && nextLive.SetEquals(liveReadLocals))
            {
                break;
            }

            liveReadLocals = nextLive;
        }

        // 统计每个 (LinearAddressKind, RootId) 是否存在逃逸/动态地址使用（wholeRootLive），
        // 以及固定偏移 load.unknown 所读取的精确字节区间（liveIntervals）。
        var wholeRootLive = new HashSet<(LinearAddressKind Kind, int RootId)>();
        var liveIntervals = new Dictionary<(LinearAddressKind Kind, int RootId), List<ByteInterval>>();

        // 若全方法既无显式栈帧局部绑定（`sp = sp#0 - N`）、又无入口寄存器 `sp#0` 且本趟未发生任何栈槽加载前递，
        // 则未定义外部局部 `Local(_, "sp")` 属于合成测试外部指针根（`TwoDestinationsFromTheSamePiecesBothFold`），保留其存储。
        if (!anyLoadsForwarded
            && !state.LocalAddresses.Values.Any(a => a.Kind == LinearAddressKind.StaticFrame && a.RootId == 0)
            && !SemanticMethodWalk.AllExpressions(method).Any(e =>
                (e is SemanticExpression.Unknown u && SemanticAbi.TryGetEntryRegister(u, out _))
                || (e is SemanticExpression.RuntimeIntrinsic ri && ri.Name.EndsWith("#0", StringComparison.Ordinal))))
        {
            wholeRootLive.Add((LinearAddressKind.StaticFrame, 0));
        }

        void AddLiveInterval(LinearAddressKind kind, int rootId, long offset, int width)
        {
            var key = (kind, rootId);
            if (!liveIntervals.TryGetValue(key, out var list))
            {
                liveIntervals[key] = list = [];
            }

            list.Add(new ByteInterval(offset, Math.Max(width, 1)));
        }

        var currentEscaped = CollectEscapedFrameIntervals(state);
        foreach (var (escKey, escList) in currentEscaped)
        {
            foreach (var iv in escList)
            {
                if (iv.IsUnknown)
                {
                    wholeRootLive.Add(escKey);
                }
                else
                {
                    AddLiveInterval(escKey.Kind, escKey.RootId, iv.Start, iv.Length);
                }
            }
        }

        long? lazyBodySp = null;
        var lazyBodySpComputed = false;
        long? GetBodyStackPointer()
        {
            if (!lazyBodySpComputed)
            {
                lazyBodySp = FramePointerAddressFolding.BodyStackPointer(state.SingleDefinitions);
                lazyBodySpComputed = true;
            }

            return lazyBodySp;
        }

        foreach (var (outStart, outEnd) in StackArgumentBinding.OutgoingReads(method, state.SingleDefinitions))
        {
            if (outEnd > outStart)
            {
                var clampedLen = outEnd == long.MaxValue || outEnd - outStart > 1_048_576L
                    ? 1_048_576
                    : (int)(outEnd - outStart);
                AddLiveInterval(LinearAddressKind.StaticFrame, 0, outStart, clampedLen);
            }
        }

        void MarkExpressionReferences(SemanticExpression expr)
        {
            if (StackArgumentBinding.IsPlaceholder(expr, out var phOff, out var phSize, out var phTail)
                && StackArgumentBinding.CallStackPointer(phTail, phTail ? null : GetBodyStackPointer()) is { } phSp)
            {
                AddLiveInterval(LinearAddressKind.StaticFrame, 0, phSp + phOff, Math.Max(phSize, 1));
                return;
            }

            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: var loadIntrName,
                    Arguments: var loadArgs
                } load
                && (load.Kind is SemanticIntrinsicKind.LoadUnknown or SemanticIntrinsicKind.LoadCompound
                    || loadIntrName is "load.acquire" or "load.volatile")
                && TrySplitLoadAddressOperands(loadArgs, state.SingleDefinitions, out var loadBase, out var loadDisp)
                && state.TryResolveAddress(loadBase, out var loadLinear)
                && loadLinear.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca)
            {
                var readW = InferReadWidth(load, fields, context, pointerSize);
                AddLiveInterval(loadLinear.Kind, loadLinear.RootId, loadLinear.Offset + loadDisp, readW > 0 ? readW : Math.Max(pointerSize, 16));
                if (loadArgs.Length > 1 && !ReferenceEquals(loadArgs[0], loadBase))
                {
                    MarkExpressionReferences(loadArgs[0]);
                }

                return;
            }

            if (expr is SemanticExpression.Call callNode)
            {
                // `call.StructureReturn` 是被调方只写输出缓冲区（AAPCS64 `x8`），被调方绝不读取调用前的旧字节；仅当后续仍有 `load.unknown` 读取该缓冲区时才由 `LoadUnknown` 分支标记存活！
                if (callNode.Receiver is not null)
                {
                    MarkExpressionReferences(callNode.Receiver);
                }

                foreach (var cArg in callNode.Arguments)
                {
                    MarkExpressionReferences(cArg);
                }

                if (callNode.HiddenMethodInfo is not null)
                {
                    MarkExpressionReferences(callNode.HiddenMethodInfo);
                }

                return;
            }

            if (state.TryResolveAddress(expr, out var addr)
                && addr.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca)
            {
                wholeRootLive.Add((addr.Kind, addr.RootId));
            }

            foreach (var child in SemanticExpressionWalk.Children(expr))
            {
                MarkExpressionReferences(child);
            }
        }

        var deferredFrameWrites = new List<(LinearAddress Target, int Width, ImmutableArray<SemanticExpression> ValueOps)>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                // 若是写进非逃逸帧槽的纯 CopyBlock / InitBlock / store.unknown / store.compound 语句，
                // 仅当其目标帧区间本身存活（存在读取或逃逸）时，其值操作数才存活（不动点需求传播，彻底清除 `store.compound(0, num + 32, num, 8)` 死链！）
                if (TryGetPureNonThrowingFrameWriteTarget(stmt, state, fields, context, pointerSize, out var fwTarget, out var fwWidth, out var valueOperands))
                {
                    deferredFrameWrites.Add((fwTarget, fwWidth, valueOperands));
                    continue;
                }

                if (TryGetImpureValueFrameStoreTarget(stmt, state, fields, context, pointerSize, out _, out _, out var impureValOps))
                {
                    foreach (var vOp in impureValOps)
                    {
                        MarkExpressionReferences(vOp);
                    }

                    continue;
                }

                // 帧基址局部自己的纯线性地址定义（如 `num = sp - 32`）或无人读取的纯/栈加载局部赋值（如 `num = num2 + 72`、`obj = load.compound(num, off)`）不算读取或逃逸该帧槽！
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local targetLoc, Value: var rhs }
                    && ((state.LocalAddresses.TryGetValue(targetLoc.Id, out var defLinear)
                            && defLinear.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca)
                        || (!liveReadLocals.Contains(targetLoc.Id) && IsPureOrStackFrameLoadExpr(rhs, state))))
                {
                    continue;
                }

                foreach (var root in SemanticExpressionWalk.Roots(stmt))
                {
                    MarkExpressionReferences(root);
                }
            }
        }

        bool IsFrameWriteIntervalLive(LinearAddress targetLinear, int writeWidth)
        {
            var key = (targetLinear.Kind, targetLinear.RootId);
            if (wholeRootLive.Contains(key))
            {
                return true;
            }

            if (liveIntervals.TryGetValue(key, out var intervals))
            {
                var writeSpan = new ByteInterval(targetLinear.Offset, Math.Max(writeWidth, 1));
                foreach (var live in intervals)
                {
                    if (live.Overlaps(writeSpan))
                    {
                        return true;
                    }
                }
            }

            return false;
        }

        for (var progressed = true; progressed;)
        {
            progressed = false;
            for (var wi = deferredFrameWrites.Count - 1; wi >= 0; wi--)
            {
                var fw = deferredFrameWrites[wi];
                if (IsFrameWriteIntervalLive(fw.Target, fw.Width))
                {
                    foreach (var valOp in fw.ValueOps)
                    {
                        MarkExpressionReferences(valOp);
                    }

                    deferredFrameWrites.RemoveAt(wi);
                    progressed = true;
                }
            }
        }

        var cleaned = 0;
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? builder = null;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                if (TryGetPureNonThrowingFrameWriteTarget(stmt, state, fields, context, pointerSize, out var targetLinear, out var writeWidth, out _)
                    && targetLinear.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca
                    && !IsFrameWriteIntervalLive(targetLinear, writeWidth))
                {
                    if (builder is null)
                    {
                        builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length - 1);
                        for (var k = 0; k < i; k++)
                        {
                            builder.Add(block.Statements[k]);
                        }
                    }

                    cleaned++;
                    continue;
                }

                if (TryGetImpureValueFrameStoreTarget(stmt, state, fields, context, pointerSize, out var impLinear, out var impWidth, out var impVals)
                    && impLinear.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca
                    && !IsFrameWriteIntervalLive(impLinear, impWidth))
                {
                    builder ??= InitBuilderUpTo(block, i);
                    foreach (var vOp in impVals)
                    {
                        if (!IsPureNonThrowingValueOperand(vOp))
                        {
                            builder.Add(new SemanticStatement.Expression(vOp, stmt.Evidence));
                        }
                    }

                    cleaned++;
                    continue;
                }

                if (!IncrementalJointWorklist.IsDeadCodeSuppressed(method)
                    && stmt is SemanticStatement.Assign { Target: SemanticExpression.Local deadTargetLoc, Value: var deadRhs }
                    && !liveReadLocals.Contains(deadTargetLoc.Id)
                    && IsPureOrStackFrameLoadExpr(deadRhs, state)
                    && SemanticExpressionWalk.All(deadRhs).Any(e =>
                        (state.TryResolveAddress(e, out var da) && da.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca)
                        || (e is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: var dla }
                            && TrySplitLoadAddressOperands(dla, state.SingleDefinitions, out var dlb, out _)
                            && state.TryResolveAddress(dlb, out var dll)
                            && dll.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca)))
                {
                    builder ??= InitBuilderUpTo(block, i);
                    cleaned++;
                    continue;
                }

                if (stmt is SemanticStatement.Assign
                    {
                        Value: SemanticExpression.Call { StructureReturn: { } staleSret } promotedCall
                    } promotedAssign
                    && state.TryResolveAddress(staleSret, out var staleLinear)
                    && staleLinear.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca
                    && !IsFrameWriteIntervalLive(
                        staleLinear,
                        BitSliceAlgebra.EstimateByteWidth(promotedCall.Type, fields, context, pointerSize) ?? 64))
                {
                    // 已提升为直接值赋值的调用（`x = Foo(...)`）上残留的 `StructureReturn` 无人再读，清理幽灵帧指针引用以便连带消解死 `sp` 局部！
                    builder ??= InitBuilderUpTo(block, i);
                    stmt = promotedAssign with { Value = promotedCall with { StructureReturn = null } };
                    cleaned++;
                }

                builder?.Add(stmt);
            }

            if (builder is not null)
            {
                rewrittenBlocks[block.Id] = block with { Statements = builder.ToImmutable() };
            }
        }

        static ImmutableArray<SemanticStatement>.Builder InitBuilderUpTo(SemanticBlock blk, int stopExclusive)
        {
            var b = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
            for (var k = 0; k < stopExclusive; k++)
            {
                b.Add(blk.Statements[k]);
            }

            return b;
        }

        return cleaned == 0
            ? (method, 0)
            : (IncrementalJointWorklist.ReplaceBlocksPreservingMetadata(method, rewrittenBlocks), cleaned);
    }

    private static bool IsPureNonThrowingValueOperand(SemanticExpression expr) =>
        !SemanticExpressionWalk.All(expr).Any(node => node switch
        {
            SemanticExpression.Call call => !KnownPureCalls.IsPure(call)
                && !((call.InlinedAccessor == InlinedAccessorKind.Getter
                        && call.Arguments.IsEmpty
                        && (call.Receiver is { Type: TypeConstraint.ManagedValue }
                            || call.Method?.DeclaringType.Name is "KeyValuePair`2" or "Nullable`1"))
                    || (call.Arguments.IsEmpty
                        && call.Method is { DeclaringType.Name: "KeyValuePair`2", Name: "get_Key" or "get_Value" })
                    || (call.Arguments.IsEmpty
                        && call.Method is { DeclaringType.Name: "Nullable`1", Name: "get_HasValue" or "GetValueOrDefault" })),
            SemanticExpression.NewObject
                or SemanticExpression.NewArray
                or SemanticExpression.Await
                or SemanticExpression.Lambda
                or SemanticExpression.Dereference => true,
            SemanticExpression.RuntimeIntrinsic ri => ri.Name.StartsWith("load.", StringComparison.Ordinal)
                && ri.Name != "load.compound_part"
                && ri.Name != RegisterLanes.Load,
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "sdiv" or "srem" or "div.un" or "rem.un" } => true,
            SemanticExpression.Unary { Operator: "unbox" or "unbox_any" or "checked_cast" or "*" or "deref" or "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec" or "&" or "addr_of" } => true,
            _ => false
        });

    private static bool TrySplitTwoValueCompoundStoreOperands(
        SemanticStatement.StoreIntrinsic store,
        out SemanticExpression val0,
        out SemanticExpression val1,
        out SemanticExpression addrBase,
        out long disp,
        bool allow32ByteSimdPair = false) =>
        TrySplitTwoValueCompoundStoreOperands(store, null, out val0, out val1, out addrBase, out disp, allow32ByteSimdPair);

    private static bool TrySplitTwoValueCompoundStoreOperands(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression>? singleDefs,
        out SemanticExpression val0,
        out SemanticExpression val1,
        out SemanticExpression addrBase,
        out long disp,
        bool allow32ByteSimdPair = false)
    {
        val0 = null!;
        val1 = null!;
        addrBase = null!;
        disp = 0;

        if (store.Name != "store.compound"
            || FrameByteIntervals.ValueOperandCount(store) != 2
            || (allow32ByteSimdPair ? store.AccessWidth is not (0 or 8 or 16 or 32) : store.AccessWidth is not (0 or 8 or 16))
            || store.Arguments.Length is not (3 or 4))
        {
            return false;
        }

        if (store.Arguments.Length == 4)
        {
            if (!SymbolicAddressLattice.TryEvaluateConstantInt64(store.Arguments[3], singleDefs, out disp))
            {
                return false;
            }
        }

        val0 = store.Arguments[0];
        val1 = store.Arguments[1];
        addrBase = store.Arguments[2];
        return true;
    }

    private static bool TryGetPureNonThrowingFrameWriteTarget(
        SemanticStatement stmt,
        JointAnalysisState state,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize,
        out LinearAddress dstAddr,
        out int writeWidth,
        out ImmutableArray<SemanticExpression> valueOperands)
    {
        dstAddr = default;
        writeWidth = 0;
        valueOperands = [];

        if (TryMatchBlockMemoryWrite(stmt, state, fields, context, pointerSize, out var blockDst, out var blockBytes, out var srcVal, out var isZero)
            && blockBytes > 0
            && blockDst.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca
            && IsPureNonThrowingBlockCopyOperands(stmt, isZero, srcVal))
        {
            dstAddr = blockDst;
            writeWidth = blockBytes;
            valueOperands = srcVal is not null ? [srcVal] : ExtractRawBlockCopySourceOperand(stmt);
            return true;
        }

        if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } singleStore
            && TrySplitSingleValueStoreOperands(singleStore, state.SingleDefinitions, out var storedVal, out var addrBase, out var disp)
            && state.TryResolveAddress(addrBase, out var singleLinear)
            && singleLinear.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca
            && IsPureNonThrowingValueOperand(storedVal))
        {
            dstAddr = singleLinear with { Offset = singleLinear.Offset + disp };
            var defBytes = singleStore.Name == "store.compound" ? pointerSize * 2 : pointerSize;
            writeWidth = singleStore.AccessWidth > 0
                ? singleStore.AccessWidth
                : BitSliceAlgebra.EstimateByteWidth(storedVal.Type, fields, context, pointerSize) ?? defBytes;
            if (singleStore.Name == "store.compound" && singleStore.AccessWidth == 0 && storedVal.Type is not TypeConstraint.ManagedValue)
            {
                writeWidth = Math.Max(writeWidth, defBytes);
            }
            valueOperands = [storedVal];
            return true;
        }

        if (pointerSize == 8
            && stmt is SemanticStatement.StoreIntrinsic compoundStore
            && TrySplitTwoValueCompoundStoreOperands(compoundStore, state.SingleDefinitions, out var v0, out var v1, out var cBase, out var cDisp, allow32ByteSimdPair: true)
            && state.TryResolveAddress(cBase, out var compoundLinear)
            && compoundLinear.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca
            && IsPureNonThrowingValueOperand(v0)
            && IsPureNonThrowingValueOperand(v1))
        {
            var laneBytes = InferTwoValueCompoundLaneWidth(compoundStore, v0, v1, state.SingleDefinitions, fields, context, pointerSize);
            if (laneBytes is 4 or 8 or 16
                && (laneBytes == 4 || (BitSliceAlgebra.EstimateByteWidth(v0.Type, fields, context, pointerSize) ?? laneBytes) <= laneBytes)
                && (laneBytes == 4 || (BitSliceAlgebra.EstimateByteWidth(v1.Type, fields, context, pointerSize) ?? laneBytes) <= laneBytes))
            {
                dstAddr = compoundLinear with { Offset = compoundLinear.Offset + cDisp };
                writeWidth = laneBytes * 2;
                valueOperands = [v0, v1];
                return true;
            }
        }

        return false;
    }

    private static bool TryGetImpureValueFrameStoreTarget(
        SemanticStatement stmt,
        JointAnalysisState state,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize,
        out LinearAddress dstAddr,
        out int writeWidth,
        out ImmutableArray<SemanticExpression> valueOperands)
    {
        dstAddr = default;
        writeWidth = 0;
        valueOperands = [];

        if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } singleStore
            && TrySplitSingleValueStoreOperands(singleStore, state.SingleDefinitions, out var storedVal, out var addrBase, out var disp)
            && IsPureNonThrowingValueOperand(addrBase)
            && state.TryResolveAddress(addrBase, out var singleLinear)
            && singleLinear.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca
            && !IsPureNonThrowingValueOperand(storedVal))
        {
            dstAddr = singleLinear with { Offset = singleLinear.Offset + disp };
            var defBytes = singleStore.Name == "store.compound" ? pointerSize * 2 : pointerSize;
            writeWidth = singleStore.AccessWidth > 0
                ? singleStore.AccessWidth
                : BitSliceAlgebra.EstimateByteWidth(storedVal.Type, fields, context, pointerSize) ?? defBytes;
            if (singleStore.Name == "store.compound" && singleStore.AccessWidth == 0 && storedVal.Type is not TypeConstraint.ManagedValue)
            {
                writeWidth = Math.Max(writeWidth, defBytes);
            }
            valueOperands = [storedVal];
            return true;
        }

        if (pointerSize == 8
            && stmt is SemanticStatement.StoreIntrinsic compoundStore
            && TrySplitTwoValueCompoundStoreOperands(compoundStore, state.SingleDefinitions, out var v0, out var v1, out var cBase, out var cDisp, allow32ByteSimdPair: true)
            && IsPureNonThrowingValueOperand(cBase)
            && state.TryResolveAddress(cBase, out var compoundLinear)
            && compoundLinear.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca
            && (!IsPureNonThrowingValueOperand(v0) || !IsPureNonThrowingValueOperand(v1)))
        {
            var laneBytes = InferTwoValueCompoundLaneWidth(compoundStore, v0, v1, state.SingleDefinitions, fields, context, pointerSize);
            if (laneBytes is 4 or 8 or 16)
            {
                dstAddr = compoundLinear with { Offset = compoundLinear.Offset + cDisp };
                writeWidth = laneBytes * 2;
                valueOperands = [v0, v1];
                return true;
            }
        }

        return false;
    }

    private static SemanticExpression TruncateWideIntegerForNarrowLane(
        SemanticExpression value,
        int laneBytes,
        EvidenceSet evidence)
    {
        if (laneBytes is not (1 or 2 or 4))
        {
            return value;
        }

        var targetBits = laneBytes * 8;
        if (value is SemanticExpression.Constant c && SemanticConstants.TryInt64(c, out var cv))
        {
            var masked = BitSliceAlgebra.MaskBits(unchecked((ulong)cv), laneBytes);
            var constVal = targetBits == 32 ? (object)unchecked((int)masked) : unchecked((long)masked);
            var sign = c.Type is TypeConstraint.Integer { Signedness: var s } ? s : Signedness.Signed;
            return new SemanticExpression.Constant(constVal, new TypeConstraint.Integer(targetBits, sign, evidence, IsZeroLiteral: masked == 0), evidence);
        }

        if (value.Type is TypeConstraint.Integer { Width: var w, Signedness: var sign2 } && w > targetBits)
        {
            return new SemanticExpression.Unary("truncate", value, new TypeConstraint.Integer(targetBits, sign2, evidence), evidence);
        }

        return value;
    }

    private static int InferTwoValueCompoundLaneWidth(
        SemanticStatement.StoreIntrinsic compoundStore,
        SemanticExpression v0,
        SemanticExpression v1,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize)
    {
        if (compoundStore.AccessWidth == 8
            || (!compoundStore.Evidence.Items.IsDefaultOrEmpty
                && compoundStore.Evidence.Items.Any(e => (e.RuleId == "abi.pair-stride" && e.Note == "4") || e.PairElementBytes == 4)))
        {
            return 4;
        }

        if (compoundStore.AccessWidth == 32)
        {
            return 16;
        }

        if (compoundStore.AccessWidth == 16)
        {
            return 8;
        }

        static bool IsSimd16Lane(SemanticExpression v, IReadOnlyDictionary<int, SemanticExpression> defs, IInstanceFieldLookup? f, TypeKey ctx, int ptrSize)
        {
            var d = v is SemanticExpression.Local l && defs.TryGetValue(l.Id, out var def) ? def : v;
            if (d is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } lc && (lc.AccessWidth == 0 || lc.AccessWidth == 16))
            {
                return true;
            }

            return BitSliceAlgebra.EstimateByteWidth(d.Type, f, ctx, ptrSize) == 16;
        }

        return IsSimd16Lane(v0, singleDefs, fields, context, pointerSize)
            || IsSimd16Lane(v1, singleDefs, fields, context, pointerSize)
            ? 16
            : 8;
    }

    private static void MarkReferencedFramePartitions(
        SemanticExpression root,
        JointAnalysisState state,
        HashSet<(LinearAddressKind Kind, int RootId)> live)
    {
        foreach (var expr in SemanticExpressionWalk.All(root))
        {
            if (state.TryResolveAddress(expr, out var addr)
                && addr.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca)
            {
                live.Add((addr.Kind, addr.RootId));
            }
        }
    }

    private static Dictionary<(LinearAddressKind Kind, int RootId), List<ByteInterval>> CollectEscapedFrameIntervals(JointAnalysisState state)
    {
        var escaped = new Dictionary<(LinearAddressKind Kind, int RootId), List<ByteInterval>>();
        var fields = state.Fields;
        var context = state.Method.Method.DeclaringType;
        var ptrBytes = state.AbiDescriptor.PointerSize;

        void AddEscapedInterval((LinearAddressKind Kind, int RootId) key, ByteInterval interval)
        {
            if (!escaped.TryGetValue(key, out var list))
            {
                escaped[key] = [interval];
                return;
            }

            if (list.Count == 1 && list[0].IsUnknown)
            {
                return;
            }

            if (interval.IsUnknown)
            {
                list.Clear();
                list.Add(ByteInterval.Any);
                return;
            }

            if (!list.Contains(interval))
            {
                list.Add(interval);
            }
        }

        void MarkEscapedOperand(SemanticExpression operand, int? knownBytes)
        {
            if (state.TryResolveAddress(operand, out var direct)
                && direct.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca)
            {
                var interval = knownBytes is > 0 && direct.Kind == LinearAddressKind.StaticFrame
                    ? new ByteInterval(direct.Offset, knownBytes.Value)
                    : ByteInterval.Any;
                AddEscapedInterval((direct.Kind, direct.RootId), interval);
                return;
            }

            void WalkSubExpression(SemanticExpression cur)
            {
                if (cur is SemanticExpression.RuntimeIntrinsic { Name: var curIntrName } curRi
                    && (curRi.Kind is SemanticIntrinsicKind.LoadUnknown or SemanticIntrinsicKind.LoadCompound
                        || curIntrName is "load.acquire" or "load.volatile"))
                {
                    // `load.unknown/load.acquire(frame, disp)` 加载的是槽内的值而非把帧指针本身传出；其读取区间已记入 `frameReadIntervals`，不递归进地址实参！
                    return;
                }

                if (state.TryResolveAddress(cur, out var subAddr)
                    && subAddr.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca)
                {
                    AddEscapedInterval((subAddr.Kind, subAddr.RootId), ByteInterval.Any);
                    return;
                }

                foreach (var child in SemanticExpressionWalk.Children(cur))
                {
                    WalkSubExpression(child);
                }
            }

            WalkSubExpression(operand);
        }

        var frameReadIntervals = new Dictionary<(LinearAddressKind Kind, int RootId), List<ByteInterval>>();
        var dynamicFrameReads = new HashSet<(LinearAddressKind Kind, int RootId)>();
        var deferredFrameStores = new List<(LinearAddress Dst, int Width, ImmutableArray<SemanticExpression> ValOps)>();

        foreach (var block in state.Method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                foreach (var node in SemanticExpressionWalk.All(stmt))
                {
                    if (node is SemanticExpression.RuntimeIntrinsic { Name: var nodeIntrName, Arguments: var lArgs } ld
                        && (ld.Kind is SemanticIntrinsicKind.LoadUnknown or SemanticIntrinsicKind.LoadCompound
                            || nodeIntrName is "load.acquire" or "load.volatile"))
                    {
                        if (TrySplitLoadAddressOperands(lArgs, state.SingleDefinitions, out var lBase, out var lDisp)
                            && state.TryResolveAddress(lBase, out var lLin)
                            && lLin.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca)
                        {
                            var rw = InferReadWidth(ld, fields, context, ptrBytes);
                            var rk = (lLin.Kind, lLin.RootId);
                            if (!frameReadIntervals.TryGetValue(rk, out var rl))
                            {
                                frameReadIntervals[rk] = rl = [];
                            }

                            rl.Add(new ByteInterval(lLin.Offset + lDisp, Math.Max(rw, 1)));
                        }
                        else if (lArgs.Any(a => SemanticExpressionWalk.All(a).Any(sub =>
                            state.TryResolveAddress(sub, out var sa) && sa.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca)))
                        {
                            foreach (var sub in lArgs.SelectMany(SemanticExpressionWalk.All))
                            {
                                if (state.TryResolveAddress(sub, out var sa) && sa.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca)
                                {
                                    dynamicFrameReads.Add((sa.Kind, sa.RootId));
                                }
                            }
                        }
                    }
                }

                if (stmt is SemanticStatement.StoreIntrinsic store)
                {
                    if (TryGetPureNonThrowingFrameWriteTarget(stmt, state, fields, context, ptrBytes, out var fDst, out var fWidth, out var fValOps))
                    {
                        deferredFrameStores.Add((fDst, fWidth, fValOps));
                        continue;
                    }

                    var valCount = FrameByteIntervals.ValueOperandCount(store);
                    var limit = valCount > 0 && valCount <= store.Arguments.Length ? valCount : 1;
                    for (var i = 0; i < limit && i < store.Arguments.Length; i++)
                    {
                        MarkEscapedOperand(store.Arguments[i], knownBytes: null);
                    }

                    continue;
                }

                if (stmt is SemanticStatement.Return { Value: { } retVal })
                {
                    MarkEscapedOperand(retVal, knownBytes: null);
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    switch (expr)
                    {
                        case SemanticExpression.Call call:
                            if ((call.Method is { Name: "CopyBlock" or "CopyBlockUnaligned" or "InitBlock" or "InitBlockUnaligned" or "memcpy" or "memmove" or "memset" }
                                    || call.DisplayName is "memcpy" or "memmove" or "memset")
                                && call.Arguments.Length == 3)
                            {
                                continue;
                            }

                            if (call.Receiver is not null)
                            {
                                MarkEscapedOperand(call.Receiver, TryKnownStructReceiverBytes(call.Method?.DeclaringType, fields, context));
                            }

                            // AAPCS64 §6.5：`call.StructureReturn`（`x8`）仅在当次调用期间写入返回值，绝不逃逸指针别名到其它语句（其调用点覆写已由 `StepStoreMap` 精确建模）！

                            for (var i = 0; i < call.Arguments.Length; i++)
                            {
                                var pType = !call.ParameterTypes.IsDefaultOrEmpty && i < call.ParameterTypes.Length
                                    ? call.ParameterTypes[i]
                                    : null;
                                // AAPCS64 §6.4.2 C.4：按值传递的大结构体（`pType is ManagedValue` 或实参自身为 `cast(frameAddr, ManagedValue)` 且形参非 `ref`/`out`）
                                // 是当次调用私有的只读副本，仅读取 `[off, off + sizeof(T))`，绝不向后续语句逃逸可变指针别名！
                                var effectiveValType = pType is TypeConstraint.ManagedValue
                                    ? pType
                                    : (pType is null or TypeConstraint.Unknown && call.Arguments[i].Type is TypeConstraint.ManagedValue mvArgT ? mvArgT : null);
                                SemanticExpression? byValPtr = null;
                                if (call.Arguments[i] is SemanticExpression.Unary { Operator: "cast" or "from_pointer", Operand: var castByValPtr })
                                {
                                    byValPtr = castByValPtr;
                                }
                                else if (pType is TypeConstraint.ManagedValue { Type: var pByValVt }
                                    && !BitSliceAlgebra.IsPrimitiveSystemValueType(pByValVt)
                                    && call.Arguments[i].Type is TypeConstraint.Integer or TypeConstraint.NativePointer)
                                {
                                    byValPtr = call.Arguments[i];
                                }

                                if (effectiveValType is TypeConstraint.ManagedValue { Type: var byValKey }
                                    && byValPtr is not null
                                    && fields?.UnboxedInstanceSize(byValKey, context) is > 0 and var byValBytes
                                    && state.TryResolveAddress(byValPtr, out var byValLin)
                                    && byValLin.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca)
                                {
                                    var rk = (byValLin.Kind, byValLin.RootId);
                                    (frameReadIntervals.TryGetValue(rk, out var rl) ? rl : frameReadIntervals[rk] = [])
                                        .Add(new ByteInterval(byValLin.Offset, byValBytes));
                                    continue;
                                }

                                MarkEscapedOperand(call.Arguments[i], TryKnownByRefParameterBytes(pType, fields, context));
                            }

                            break;

                        case SemanticExpression.RuntimeIntrinsic intrinsic
                            when intrinsic.Name.StartsWith("call.", StringComparison.Ordinal)
                                || intrinsic.Name.StartsWith("il2cpp.", StringComparison.Ordinal)
                                || intrinsic.Name is "memcpy" or "memmove" or "memset":
                            if ((intrinsic.Name is "memcpy" or "memmove" or "memset"
                                    or "call.memcpy" or "il2cpp.memcpy" or "call.memmove" or "il2cpp.memmove"
                                    or "call.memset" or "il2cpp.memset")
                                && !intrinsic.MarksReference
                                && intrinsic.StructureReturn is null
                                && !intrinsic.IsTailCall)
                            {
                                continue;
                            }

                            // `intrinsic.StructureReturn` 同理仅由 `StepStoreMap` 在调用点覆写，不跨语句逃逸别名

                            foreach (var arg in intrinsic.Arguments)
                            {
                                MarkEscapedOperand(arg, knownBytes: null);
                            }

                            break;
                    }
                }
            }
        }

        // 不动点传播：仅当目标帧写区间自身发生逃逸或被读取时，写入其中的栈指针操作数才会逃逸！
        for (var changed = true; changed;)
        {
            changed = false;
            for (var si = deferredFrameStores.Count - 1; si >= 0; si--)
            {
                var fs = deferredFrameStores[si];
                var key = (fs.Dst.Kind, fs.Dst.RootId);
                var span = new ByteInterval(fs.Dst.Offset, Math.Max(fs.Width, 1));
                var isReadOrEscaped = dynamicFrameReads.Contains(key)
                    || OverlapsEscapedFrameInterval(escaped, fs.Dst, fs.Width)
                    || (frameReadIntervals.TryGetValue(key, out var reads) && reads.Any(r => r.Overlaps(span)));
                if (isReadOrEscaped)
                {
                    foreach (var vOp in fs.ValOps)
                    {
                        MarkEscapedOperand(vOp, knownBytes: null);
                    }

                    deferredFrameStores.RemoveAt(si);
                    changed = true;
                }
            }
        }

        return escaped;
    }

    private static bool OverlapsEscapedFrameInterval(
        Dictionary<(LinearAddressKind Kind, int RootId), List<ByteInterval>> escaped,
        LinearAddress targetAddr,
        int width)
    {
        if (!escaped.TryGetValue((targetAddr.Kind, targetAddr.RootId), out var intervals))
        {
            return false;
        }

        var probe = new ByteInterval(targetAddr.Offset, Math.Max(width, 1));
        foreach (var interval in intervals)
        {
            if (interval.IsUnknown || interval.Overlaps(probe))
            {
                return true;
            }
        }

        return false;
    }

    private static bool StatementHasAnyCall(SemanticStatement stmt)
    {
        foreach (var expr in SemanticExpressionWalk.Evaluated(stmt))
        {
            if (expr is SemanticExpression.Call
                || expr is SemanticExpression.NewObject
                || (expr is SemanticExpression.RuntimeIntrinsic { Name: var name }
                    && (name.StartsWith("call.", StringComparison.Ordinal)
                        || name.StartsWith("il2cpp.", StringComparison.Ordinal))))
            {
                return true;
            }
        }

        return false;
    }

    private static bool TrySplitSingleValueStoreOperands(
        SemanticStatement.StoreIntrinsic store,
        out SemanticExpression value,
        out SemanticExpression baseAddress,
        out long displacement) =>
        TrySplitSingleValueStoreOperands(store, null, out value, out baseAddress, out displacement);

    private static bool TrySplitSingleValueStoreOperands(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression>? singleDefs,
        out SemanticExpression value,
        out SemanticExpression baseAddress,
        out long displacement)
    {
        value = default!;
        baseAddress = default!;
        displacement = 0;

        var args = store.Arguments;
        if (args.Length < 2)
        {
            return false;
        }

        var valCount = store.ValueCount > 0
            ? store.ValueCount
            : (store.Name == "store.compound" ? (UnifiedMemoryFacts.StoreBaseIndex(store) ?? 2) : 1);
        if (valCount != 1)
        {
            return false;
        }

        value = args[0];
        if (args.Length == 2)
        {
            baseAddress = args[1];
            return true;
        }

        if (args.Length == 3 && SymbolicAddressLattice.TryEvaluateConstantInt64(args[2], singleDefs, out displacement))
        {
            baseAddress = args[1];
            return true;
        }

        return false;
    }

    private static bool TrySplitLoadAddressOperands(
        ImmutableArray<SemanticExpression> args,
        out SemanticExpression baseAddress,
        out long displacement) =>
        TrySplitLoadAddressOperands(args, null, out baseAddress, out displacement);

    private static bool TrySplitLoadAddressOperands(
        ImmutableArray<SemanticExpression> args,
        IReadOnlyDictionary<int, SemanticExpression>? singleDefs,
        out SemanticExpression baseAddress,
        out long displacement)
    {
        baseAddress = default!;
        displacement = 0;
        if (args.Length == 1)
        {
            baseAddress = args[0];
            return true;
        }

        if (args.Length == 2 && SymbolicAddressLattice.TryEvaluateConstantInt64(args[1], singleDefs, out displacement))
        {
            baseAddress = args[0];
            return true;
        }

        return false;
    }

    private static int InferReadWidth(
        SemanticExpression.RuntimeIntrinsic load,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize)
    {
        if (load.AccessWidth > 0)
        {
            return load.AccessWidth;
        }

        var fallback = load.Name == "load.compound" ? pointerSize * 2 : pointerSize;
        var estimated = BitSliceAlgebra.EstimateByteWidth(load.Type, fields, context, pointerSize);
        if (load.Name == "load.compound" && load.Type is not TypeConstraint.ManagedValue)
        {
            return Math.Max(fallback, estimated ?? fallback);
        }

        return estimated ?? fallback;
    }

    private static bool TryInferSpanKeyFromCompoundLanes(
        SemanticExpression ptrLane,
        SemanticExpression lenLane,
        JointAnalysisState state,
        out TypeKey spanKey)
    {
        spanKey = default;
        if (!IsThirtyTwoBitLengthLane(lenLane, state, 0))
        {
            return false;
        }

        return TryExtractSpanKeyFromPointerLane(ptrLane, state, 0, out spanKey);

        static bool IsThirtyTwoBitLengthLane(SemanticExpression expr, JointAnalysisState st, int depth)
        {
            if (depth > 6)
            {
                return false;
            }

            var cur = SemanticDefinitions.Deref(expr, st.SingleDefinitions);
            if (cur.Type is TypeConstraint.Integer { Width: 32 })
            {
                return true;
            }

            if (cur is SemanticExpression.Constant c && SemanticConstants.TryInt64(c, out var v) && v is >= 0 and <= int.MaxValue)
            {
                return true;
            }

            if (cur is SemanticExpression.Unary
                {
                    Operator: "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "cast" or "copy",
                    Operand: var inner
                })
            {
                return inner.Type is TypeConstraint.Integer { Width: 32 } || IsThirtyTwoBitLengthLane(inner, st, depth + 1);
            }

            if (cur is SemanticExpression.Local loc
                && st.AllDefinitions.TryGetValue(loc.Id, out var multi)
                && multi.Count > 1)
            {
                var any = false;
                foreach (var arm in multi)
                {
                    if (arm is SemanticExpression.Local self && self.Id == loc.Id)
                    {
                        continue;
                    }

                    if (!IsThirtyTwoBitLengthLane(arm, st, depth + 1))
                    {
                        return false;
                    }

                    any = true;
                }

                return any;
            }

            return false;
        }

        static bool TryExtractSpanKeyFromPointerLane(
            SemanticExpression expr,
            JointAnalysisState st,
            int depth,
            out TypeKey found)
        {
            found = default;
            if (depth > 6)
            {
                return false;
            }

            var cur = SemanticDefinitions.Deref(expr, st.SingleDefinitions);
            while (cur is SemanticExpression.Unary { Operator: "cast" or "copy" or "int_convert" or "uint_convert", Operand: var u })
            {
                cur = SemanticDefinitions.Deref(u, st.SingleDefinitions);
            }

            if (cur is SemanticExpression.Local loc
                && st.AllDefinitions.TryGetValue(loc.Id, out var multi)
                && multi.Count > 1)
            {
                TypeKey? agreed = null;
                foreach (var arm in multi)
                {
                    if (arm is SemanticExpression.Local self && self.Id == loc.Id)
                    {
                        continue;
                    }

                    if (TryExtractSpanKeyFromPointerLane(arm, st, depth + 1, out var armKey))
                    {
                        if (agreed is null)
                        {
                            agreed = armKey;
                        }
                        else if (!agreed.Value.Arguments[0].Equals(armKey.Arguments[0]))
                        {
                            return false;
                        }
                    }
                }

                if (agreed is { } ok)
                {
                    found = ok;
                    return true;
                }

                return false;
            }

            if (cur is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var host, var laneIdx] }
                && SemanticConstants.TryInt64(laneIdx, out var idx) && idx == 0)
            {
                var derefHost = SemanticDefinitions.Deref(host, st.SingleDefinitions);
                if (derefHost.Type is TypeConstraint.ManagedValue { Type: var hostKey }
                    && ArrayAddressing.IsSpanType(hostKey)
                    && hostKey.Arguments.Length == 1
                    && AbiTypeKeys.IsFullyBound(hostKey.Arguments[0]))
                {
                    found = hostKey;
                    return true;
                }
            }

            if (cur is SemanticExpression.Field { Receiver: var fRecv, Key: { DeclaringType: var fDecl, Name: "_reference" or "_pointer" or "_value" } })
            {
                if (ArrayAddressing.IsSpanType(fDecl) && fDecl.Arguments.Length == 1 && AbiTypeKeys.IsFullyBound(fDecl.Arguments[0]))
                {
                    found = fDecl;
                    return true;
                }

                if (fDecl is { Namespace: "System", Name: "ByReference`1", Arguments: [var brElem] } && AbiTypeKeys.IsFullyBound(brElem))
                {
                    found = new TypeKey("mscorlib.dll", "System", "Span`1", [brElem]);
                    return true;
                }

                if (fRecv is not null && TryExtractSpanKeyFromPointerLane(fRecv, st, depth + 1, out found))
                {
                    return true;
                }
            }

            if (cur.Type is TypeConstraint.ManagedByRef { Type: { } byRefElem }
                && AbiTypeKeys.IsFullyBound(byRefElem)
                && !(byRefElem.Namespace == "System" && byRefElem.Name == "Object")
                && !ArrayAddressing.IsSpanType(byRefElem))
            {
                found = new TypeKey("mscorlib.dll", "System", "Span`1", [byRefElem]);
                return true;
            }

            if (cur.Type is TypeConstraint.NativePointer { Pointee: { } pointee }
                && TryMapPointeeToTypeKey(pointee, out var ptrElem))
            {
                found = new TypeKey("mscorlib.dll", "System", "Span`1", [ptrElem]);
                return true;
            }

            if (cur is SemanticExpression.Binary { Operator: "+" or "-", Left: var lhs, Right: var rhs })
            {
                if (TryExtractSpanKeyFromPointerLane(lhs, st, depth + 1, out found))
                {
                    return true;
                }

                if (((SemanticExpression.Binary)cur).Operator == "+" && TryExtractSpanKeyFromPointerLane(rhs, st, depth + 1, out found))
                {
                    return true;
                }
            }

            if (cur is SemanticExpression.AddressOf { Target: { Type: TypeConstraint.ManagedValue { Type: var elemVal } } }
                && AbiTypeKeys.IsFullyBound(elemVal))
            {
                found = new TypeKey("mscorlib.dll", "System", "Span`1", [elemVal]);
                return true;
            }

            return false;
        }

        static bool TryMapPointeeToTypeKey(TypeConstraint pointee, out TypeKey elemKey)
        {
            elemKey = pointee switch
            {
                TypeConstraint.Integer { Width: 8, Signedness: Signedness.Unsigned } => new TypeKey("mscorlib.dll", "System", "Byte"),
                TypeConstraint.Integer { Width: 8, Signedness: Signedness.Signed } => new TypeKey("mscorlib.dll", "System", "SByte"),
                TypeConstraint.Integer { Width: 16, Signedness: Signedness.Unsigned } => new TypeKey("mscorlib.dll", "System", "UInt16"),
                TypeConstraint.Integer { Width: 16, Signedness: Signedness.Signed } => new TypeKey("mscorlib.dll", "System", "Int16"),
                TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned } => new TypeKey("mscorlib.dll", "System", "UInt32"),
                TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed } => new TypeKey("mscorlib.dll", "System", "Int32"),
                TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned } => new TypeKey("mscorlib.dll", "System", "UInt64"),
                TypeConstraint.Integer { Width: 64, Signedness: Signedness.Signed } => new TypeKey("mscorlib.dll", "System", "Int64"),
                TypeConstraint.Float { Width: 32 } => new TypeKey("mscorlib.dll", "System", "Single"),
                TypeConstraint.Float { Width: 64 } => new TypeKey("mscorlib.dll", "System", "Double"),
                TypeConstraint.ManagedValue { Type: var mv } when AbiTypeKeys.IsFullyBound(mv) => mv,
                _ => default
            };
            return !string.IsNullOrEmpty(elemKey.Name);
        }
    }

    private static bool TryInferClosedSpanFromPeerCallArguments(
        SemanticExpression.Call call,
        TypeKey openSpanDecl,
        out TypeKey closedSpanDecl)
    {
        closedSpanDecl = default;
        if (call.Method is not { Name: "CopyTo" or "TryCopyTo" or "Overlaps" or "SequenceEqual" }
            || call.Arguments.Length < 1)
        {
            return false;
        }

        if (TryExtractSpanElement(call.Arguments[0].Type, out var elem)
            || (!call.ParameterTypes.IsDefaultOrEmpty && TryExtractSpanElement(call.ParameterTypes[0], out elem)))
        {
            closedSpanDecl = new TypeKey(openSpanDecl.Assembly, openSpanDecl.Namespace, openSpanDecl.Name, [elem]);
            return true;
        }

        return false;

        static bool TryExtractSpanElement(TypeConstraint tc, out TypeKey elemKey)
        {
            elemKey = default;
            var maybeKey = tc switch
            {
                TypeConstraint.ManagedValue { Type: var v } => (TypeKey?)v,
                TypeConstraint.ManagedByRef { Type: { } r } => r,
                _ => null
            };
            if (maybeKey is { } key
                && ArrayAddressing.IsSpanType(key)
                && key.Arguments.Length == 1
                && AbiTypeKeys.IsFullyBound(key.Arguments[0])
                && !(key.Arguments[0].Namespace == "System" && key.Arguments[0].Name == "Object"))
            {
                elemKey = key.Arguments[0];
                return true;
            }

            return false;
        }
    }

    private static int? TryKnownStructReceiverBytes(
        TypeKey? declaringType,
        IInstanceFieldLookup? fields,
        TypeKey context)
    {
        if (declaringType is not { } decl || string.IsNullOrEmpty(decl.Name))
        {
            return null;
        }

        if (ArrayAddressing.IsSpanType(decl))
        {
            return 16;
        }

        if (decl is { Namespace: "System", Name: "ByReference`1" })
        {
            return 8;
        }

        return fields?.UnboxedInstanceSize(decl, context) is > 0 and var size ? size : null;
    }

    private static int? TryKnownByRefParameterBytes(
        TypeConstraint? parameterType,
        IInstanceFieldLookup? fields,
        TypeKey context)
    {
        if (parameterType is TypeConstraint.ManagedByRef { Type: { Namespace: "System", Name: "Byte" } })
        {
            return null;
        }

        var targetKeyOpt = parameterType switch
        {
            TypeConstraint.ManagedByRef { Type: { } brKey } => (TypeKey?)brKey,
            // AAPCS64 大结构体按值形参（>16B）在底层通过调用方栈拷贝指针隐式传参，其托管签名仍为 `ManagedValue(S)`，读取区间精确受限于 `sizeof(S)`！
            TypeConstraint.ManagedValue { Type: var mvKey } => mvKey,
            _ => null
        };
        if (targetKeyOpt is not { } targetKey || string.IsNullOrEmpty(targetKey.Name))
        {
            return null;
        }

        if (ArrayAddressing.IsSpanType(targetKey))
        {
            return 16;
        }

        var inner = BitSliceAlgebra.EstimateByteWidth(new TypeConstraint.ManagedValue(targetKey, parameterType!.Evidence), fields, context, 8);
        if (inner is > 0)
        {
            return inner;
        }

        return fields?.IsValueType(targetKey, context) == false ? 8 : null;
    }

    private static HashSet<int> CollectWideStoreOnlyConsumedLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs)
    {
        var totalReads = new Dictionary<int, int>();
        var wideSinkReads = new Dictionary<int, int>();

        foreach (var blk in method.Blocks)
        {
            foreach (var stmt in blk.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local defTgt, Value: var defVal })
                {
                    _ = defTgt;
                    foreach (var n in SemanticExpressionWalk.All(defVal))
                    {
                        if (n is SemanticExpression.Local l)
                        {
                            totalReads[l.Id] = totalReads.GetValueOrDefault(l.Id) + 1;
                        }
                    }

                    if (defVal is SemanticExpression.RuntimeIntrinsic { Name: "arm64.ext", Arguments: [var extA, var extB, ..] })
                    {
                        if (extA is SemanticExpression.Local la) wideSinkReads[la.Id] = wideSinkReads.GetValueOrDefault(la.Id) + 1;
                        if (extB is SemanticExpression.Local lb) wideSinkReads[lb.Id] = wideSinkReads.GetValueOrDefault(lb.Id) + 1;
                    }

                    continue;
                }

                foreach (var root in SemanticExpressionWalk.Roots(stmt))
                {
                    foreach (var n in SemanticExpressionWalk.All(root))
                    {
                        if (n is SemanticExpression.Local l)
                        {
                            totalReads[l.Id] = totalReads.GetValueOrDefault(l.Id) + 1;
                        }
                    }
                }

                if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.compound" or "store.unknown", Arguments: var sArgs } store
                    && UnifiedMemoryFacts.StoreBaseIndex(store) is { } addrIdx
                    && addrIdx is 1 or 2)
                {
                    for (var vi = 0; vi < addrIdx; vi++)
                    {
                        if (sArgs[vi] is SemanticExpression.Local vl)
                        {
                            wideSinkReads[vl.Id] = wideSinkReads.GetValueOrDefault(vl.Id) + 1;
                        }
                        else if (sArgs[vi] is SemanticExpression.RuntimeIntrinsic { Name: "arm64.ext", Arguments: [var ea, var eb, ..] })
                        {
                            if (ea is SemanticExpression.Local la) wideSinkReads[la.Id] = wideSinkReads.GetValueOrDefault(la.Id) + 1;
                            if (eb is SemanticExpression.Local lb) wideSinkReads[lb.Id] = wideSinkReads.GetValueOrDefault(lb.Id) + 1;
                        }
                    }
                }
            }
        }

        var result = new HashSet<int>();
        foreach (var (id, cnt) in totalReads)
        {
            if (cnt > 0 && singleDefs.ContainsKey(id) && wideSinkReads.GetValueOrDefault(id) == cnt)
            {
                result.Add(id);
            }
        }

        return result;
    }

    private static bool TryMaterializeStaticCompoundLoad(
        SemanticExpression loadBase,
        long loadDisp,
        EvidenceSet evidence,
        JointAnalysisState state,
        IInstanceFieldLookup fields,
        IStaticFieldLookup staticLookup,
        TypeKey context,
        int pointerSize,
        out SemanticExpression packed)
    {
        packed = default!;
        if (!state.TryResolveAddress(loadBase, out var staticLin)
            || staticLin.Kind != LinearAddressKind.StaticFields
            || staticLin.ElementType is not { } staticOwner)
        {
            return false;
        }

        var totalOff = staticLin.Offset + loadDisp;
        if (totalOff < 0)
        {
            return false;
        }

        var totalBytes = pointerSize * 2;
        // 若恰好是一整颗 16B 值类型静态字段（如 `Color` / `Vector4` / `Quaternion`），直接返回该整值静态字段！
        if (staticLookup.FindStaticField(staticOwner, totalOff, context) is { Type: TypeConstraint.ManagedValue { Type: var wholeVt } } wholeSf
            && !BitSliceAlgebra.IsPrimitiveSystemValueType(wholeVt)
            && fields.UnboxedInstanceSize(wholeVt, context) == totalBytes)
        {
            packed = new SemanticExpression.Field(wholeSf.Key, null, IsStatic: true, wholeSf.Type, evidence);
            return true;
        }

        foreach (var laneCount in new[] { 4, 2 })
        {
            var laneBytes = totalBytes / laneCount;
            var laneExprs = new SemanticExpression[laneCount];
            var allResolved = true;
            var allFloat = true;

            for (var k = 0; k < laneCount; k++)
            {
                if (!TryResolveStaticLeafAtByteOffset(staticOwner, totalOff + k * laneBytes, laneBytes, evidence, fields, staticLookup, context, pointerSize, out var laneField))
                {
                    allResolved = false;
                    break;
                }

                laneExprs[k] = laneField;
                if (laneField.Type is not TypeConstraint.Float)
                {
                    allFloat = false;
                }
            }

            if (!allResolved)
            {
                continue;
            }

            TypeConstraint vecType = allFloat
                ? new TypeConstraint.Float(totalBytes * 8, evidence)
                : new TypeConstraint.Integer(totalBytes * 8, Signedness.Unsigned, evidence);
            var i32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
            SemanticExpression acc = new SemanticExpression.Constant(0UL, vecType, evidence);
            for (var k = 0; k < laneCount; k++)
            {
                acc = new SemanticExpression.RuntimeIntrinsic(
                    "insert.compound_part",
                    [acc, new SemanticExpression.Constant((long)k, i32, evidence), laneExprs[k]],
                    vecType,
                    evidence)
                {
                    AccessWidth = laneBytes
                };
            }

            packed = acc;
            return true;
        }

        return false;
    }

    private static bool TryResolveStaticLeafAtByteOffset(
        TypeKey staticOwner,
        long staticOffset,
        int laneBytes,
        EvidenceSet evidence,
        IInstanceFieldLookup fields,
        IStaticFieldLookup staticLookup,
        TypeKey context,
        int pointerSize,
        out SemanticExpression leafExpr)
    {
        leafExpr = default!;
        if (staticLookup.FindStaticField(staticOwner, staticOffset, context) is { } directSf)
        {
            var sfExpr = new SemanticExpression.Field(directSf.Key, null, IsStatic: true, directSf.Type, evidence);
            if (UnifiedMemoryFacts.FieldByteWidth(directSf.Type, fields, context, pointerSize) == laneBytes)
            {
                leafExpr = sfExpr;
                return true;
            }

            if (directSf.Type is TypeConstraint.ManagedValue { Type: var nestedVt }
                && fields.UnboxedInstanceSize(nestedVt, context) is > 0 and var nestedSz
                && nestedSz > laneBytes
                && TryProjectInstanceLeafField(sfExpr, nestedVt, 0, laneBytes, evidence, fields, context, pointerSize, out leafExpr))
            {
                return true;
            }
        }

        for (var back = 1; back <= 128 && staticOffset - back >= 0; back++)
        {
            if (staticLookup.FindStaticField(staticOwner, staticOffset - back, context) is { Type: TypeConstraint.ManagedValue { Type: var holderVt } } holderSf
                && fields.UnboxedInstanceSize(holderVt, context) is > 0 and var holderSz
                && back + laneBytes <= holderSz)
            {
                var holderExpr = new SemanticExpression.Field(holderSf.Key, null, IsStatic: true, holderSf.Type, evidence);
                if (TryProjectInstanceLeafField(holderExpr, holderVt, back, laneBytes, evidence, fields, context, pointerSize, out leafExpr))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool TryProjectInstanceLeafField(
        SemanticExpression receiver,
        TypeKey ownerVt,
        long relOffset,
        int reqBytes,
        EvidenceSet evidence,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize,
        out SemanticExpression leafExpr,
        int depth = 0)
    {
        leafExpr = default!;
        if (depth > 6 || relOffset < 0 || lookup.InstanceFieldsAt(ownerVt, relOffset, context).Count > 1)
        {
            return false;
        }

        if (lookup.FindInstanceField(ownerVt, relOffset, context) is { } direct)
        {
            var fExpr = new SemanticExpression.Field(direct.Key, receiver, IsStatic: false, direct.Type, evidence);
            if (UnifiedMemoryFacts.FieldByteWidth(direct.Type, lookup, context, pointerSize) == reqBytes)
            {
                leafExpr = fExpr;
                return true;
            }

            if (direct.Type is TypeConstraint.ManagedValue { Type: var subVt }
                && lookup.UnboxedInstanceSize(subVt, context) is > 0 and var subSz
                && subSz > reqBytes)
            {
                return TryProjectInstanceLeafField(fExpr, subVt, 0, reqBytes, evidence, lookup, context, pointerSize, out leafExpr, depth + 1);
            }
        }

        for (var back = 1; back <= 128 && relOffset - back >= 0; back++)
        {
            if (lookup.FindInstanceField(ownerVt, relOffset - back, context) is { Type: TypeConstraint.ManagedValue { Type: var encVt } } enc
                && lookup.UnboxedInstanceSize(encVt, context) is > 0 and var encSz
                && back + reqBytes <= encSz)
            {
                var encExpr = new SemanticExpression.Field(enc.Key, receiver, IsStatic: false, enc.Type, evidence);
                if (TryProjectInstanceLeafField(encExpr, encVt, back, reqBytes, evidence, lookup, context, pointerSize, out leafExpr, depth + 1))
                {
                    return true;
                }
            }
        }

        return false;
    }
}
