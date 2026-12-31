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
    private static partial class SharedCallerSolver
    {
    public static (SemanticMethod Method, int Folded) Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var worklist = new IncrementalJointWorklist(method);
        var options = new JointConvergenceOptions(Fields: lookup, Abi: lookup as IAbiLayoutClassifier,
            IncludeDispatchAndFgs: false, CancellationToken: DecompilerCancellation.Current);
        var result = UnifiedJointSolver.SolveDomains(method, options, worklist, JointDomain.Caller);
        if (result.Termination != JointSolveTermination.FixedPoint)
        {
            result.Method.Diagnostics.Add(new DecompilerDiagnostic(result.DiagnosticCode, DiagnosticSeverity.Warning,
                $"共享泛型调用约定未收敛，终止原因 {result.Termination}，轮次 {result.Rounds}。"));
        }
        return (result.Method, worklist.SharedCallerFolds);
    }

    internal static (SemanticMethod Method, int Folded) Step(
        SemanticMethod method, IInstanceFieldLookup? lookup, JointDomain domain)
    {
        if (domain == JointDomain.CopiedReturns && method.Abi.Architecture != TargetArchitecture.Arm64
            || domain != JointDomain.CopiedReturns && !HasCandidateCalls(method, domain))
            return (method, 0);

        var descriptor = (lookup as IAbiLayoutClassifier)?.AbiDescriptor ?? TargetAbiDescriptor.For(method.Abi);
        var folded = 0;
        var current = domain switch
        {
            JointDomain.CopiedReturns => UnwrapCopiedReturns(method, lookup, descriptor, ref folded),
            JointDomain.PointerArguments => UnwrapPointerValueArguments(method, lookup, descriptor, ref folded),
            JointDomain.ReturnBuffers => UnwrapSharedReturnBuffers(method, lookup, descriptor, ref folded),
            _ => throw new ArgumentOutOfRangeException(nameof(domain))
        };

        if (folded == 0)
        {
            return (method, 0);
        }

        var guarded = SemanticDefUse.Guard(method, current, "JointSharedCaller");
        return ReferenceEquals(guarded, method) && !ReferenceEquals(current, method)
            ? (method, 0)
            : (guarded, folded);
    }

    private static bool HasCandidateCalls(SemanticMethod method, JointDomain domain)
    {
        foreach (var block in method.Blocks)
        foreach (var statement in block.Statements)
        {
            if (domain == JointDomain.PointerArguments
                ? TryExtractCall(statement, out var call) && call.HasSharedGenericPointerParams
                : TryExtractCall(statement, out var returning) && returning.StructureReturn is not null)
                return true;
        }
        return false;
    }

    private static SemanticMethod UnwrapPointerValueArguments(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        TargetAbiDescriptor descriptor,
        ref int folded)
    {
        var pointerSize = descriptor.PointerSize;
        var definitions = SemanticDefinitions.Collect(method);
        var cfg = SemanticCfg.Build(method);
        var blockMap = new Dictionary<int, List<SemanticStatement>>();
        var deadStoreCandidates = new List<(int StoreBlock, int StoreIndex, SemanticExpression Root, long Offset, int Size)>();
        var changed = false;

        foreach (var block in method.Blocks)
        {
            var blockDefs = new Dictionary<int, SemanticExpression>();
            for (var stmtIndex = 0; stmtIndex < block.Statements.Length; stmtIndex++)
            {
                var stmt = block.Statements[stmtIndex];
                if (TryExtractCall(stmt, out var call)
                    && call.HasSharedGenericPointerParams
                    && !call.ParameterTypes.IsDefaultOrEmpty)
                {
                    var args = call.Arguments;
                    var mask = call.SharedGenericPointerParamBits;
                    var callChanged = false;
                    for (var i = 0; i < args.Length && i < call.ParameterTypes.Length; i++)
                    {
                        if (!call.IsSharedGenericPointerParam(i))
                        {
                            continue;
                        }

                        var paramType = call.ParameterTypes[i];
                        if (!TryUnwrappableValueType(paramType, lookup, method.Method.DeclaringType, out var expectedSize))
                        {
                            continue;
                        }

                        if (!TryFlattenFrameSlot(args[i], definitions, blockDefs, descriptor, out var root, out var argOff))
                        {
                            continue;
                        }

                        if (expectedSize > pointerSize && expectedSize <= pointerSize * 2
                            && paramType is TypeConstraint.ManagedValue wideManaged
                            && lookup is not null)
                        {
                            if (TryFindPrecedingTwoWordSlotStores(
                                    cfg,
                                    block.Id,
                                    stmtIndex,
                                    root,
                                    argOff,
                                    expectedSize,
                                    pointerSize,
                                    descriptor,
                                    definitions,
                                    out var lowBlock,
                                    out var lowIdx,
                                    out var lowVal,
                                    out var lowWidth,
                                    out var highBlock,
                                    out var highIdx,
                                    out var highVal,
                                    out var highWidth)
                                && IntegerAggregateArgumentPacking.TryPack(
                                    wideManaged,
                                    expectedSize,
                                    lowVal,
                                    highVal,
                                    lookup,
                                    call.Evidence) is { } packedWide)
                            {
                                args = args.SetItem(i, packedWide);
                                mask &= ~(System.Numerics.BigInteger.One << i);
                                callChanged = true;
                                if (highBlock == lowBlock && highIdx == lowIdx)
                                {
                                    deadStoreCandidates.Add((lowBlock, lowIdx, root, argOff, lowWidth + highWidth));
                                }
                                else
                                {
                                    deadStoreCandidates.Add((lowBlock, lowIdx, root, argOff, lowWidth));
                                    deadStoreCandidates.Add((highBlock, highIdx, root, argOff + pointerSize, highWidth));
                                }
                            }

                            continue;
                        }

                        if (!TryFindPrecedingSlotStore(
                                cfg,
                                block.Id,
                                stmtIndex,
                                root,
                                argOff,
                                expectedSize,
                                descriptor,
                                definitions,
                                out var storeBlockId,
                                out var storeIndex,
                                out var storedValue,
                                out var storeWidth))
                        {
                            continue;
                        }

                        var materialized = MaterializeValue(
                            storedValue,
                            storeWidth,
                            paramType,
                            expectedSize,
                            lookup,
                            call.Evidence);
                        if (materialized is null)
                        {
                            continue;
                        }

                        args = args.SetItem(i, materialized);
                        mask &= ~(System.Numerics.BigInteger.One << i);
                        callChanged = true;
                        deadStoreCandidates.Add((storeBlockId, storeIndex, root, argOff, storeWidth));
                    }

                    if (callChanged)
                    {
                        var updatedCall = call with
                        {
                            Arguments = args,
                            SharedGenericPointerParamBits = mask
                        };
                        var list = GetMutableStatements(blockMap, block);
                        list[stmtIndex] = ReplaceCallInStatement(stmt, updatedCall);
                        changed = true;
                        folded++;
                    }
                }

                UpdateBlockDefs(blockDefs, stmt);
            }
        }

        if (!changed)
        {
            return method;
        }

        // 先构造已解包调用后的视图，再判断临时栈槽的 store 在调用后是否死写（避免把刚才已经替换掉的调用实参算成槽读取）。
        var updatedMethod = ApplyBlockEdits(method, blockMap);
        if (deadStoreCandidates.Count == 0)
        {
            return updatedMethod;
        }

        var updatedCfg = SemanticCfg.Build(updatedMethod);
        var updatedDefs = SemanticDefinitions.Collect(updatedMethod);
        var toDelete = new HashSet<(int BlockId, int StmtIndex)>();
        foreach (var cand in deadStoreCandidates)
        {
            // A branch may observe the slot without ever reaching the rewritten call.
            if (IsSlotDeadAfterCall(
                    updatedMethod,
                    updatedCfg.Blocks,
                    cand.StoreBlock,
                    cand.StoreIndex,
                    cand.Root,
                    cand.Offset,
                    cand.Size,
                    lookup,
                    descriptor,
                    updatedDefs,
                    cfg: updatedCfg))
            {
                toDelete.Add((cand.StoreBlock, cand.StoreIndex));
            }
        }

        if (toDelete.Count == 0)
        {
            return updatedMethod;
        }

        var cleaned = new Dictionary<int, SemanticBlock>();
        foreach (var block in updatedMethod.Blocks)
        {
            if (!toDelete.Any(d => d.BlockId == block.Id))
            {
                continue;
            }

            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var i = 0; i < block.Statements.Length; i++)
            {
                if (!toDelete.Contains((block.Id, i)))
                {
                    builder.Add(block.Statements[i]);
                }
            }

            cleaned[block.Id] = block with { Statements = builder.ToImmutable() };
        }

        return cleaned.Count == 0 ? updatedMethod : SemanticReachability.KeepReachable(updatedMethod, cleaned);
    }

    private static SemanticMethod UnwrapSharedReturnBuffers(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        TargetAbiDescriptor descriptor,
        ref int folded)
    {
        var pointerSize = descriptor.PointerSize;
        var definitions = SemanticDefinitions.Collect(method);
        var cfg = SemanticCfg.Build(method);
        if (cfg.HasUnresolvedIndirectBranch)
        {
            return method;
        }
        var readLocals = CollectReadLocals(method);
        var nextLocalId = NextLocalId(method);

        var blockMap = new Dictionary<int, List<SemanticStatement>>();
        var changed = false;

        foreach (var block in method.Blocks)
        {
            var blockDefs = new Dictionary<int, SemanticExpression>();
            for (var stmtIndex = 0; stmtIndex < block.Statements.Length; stmtIndex++)
            {
                var stmt = blockMap.TryGetValue(block.Id, out var currentList)
                    ? currentList[stmtIndex]
                    : block.Statements[stmtIndex];
                if (!TryExtractReturnBufferCall(stmt, readLocals, out var call, out var existingDeadLocal)
                    || call.StructureReturn is not { } retBuf)
                {
                    UpdateBlockDefs(blockDefs, stmt);
                    continue;
                }

                // 只对 FGS 被调方，或明确非 sret 的标量/枚举/引用/固定布局双字值类型解包；
                // 未闭合的擦除返回类型（如未实例化接收者上的 :T）尺寸未知，绝不能按单指针宽度截断。
                if (SharedGenericUseFolding.IsErasedResult(call.Type))
                {
                    UpdateBlockDefs(blockDefs, stmt);
                    continue;
                }

                var isTwoWordFixedValue = call.Type is TypeConstraint.ManagedValue { Type: var twoWordVt }
                    && lookup?.IsValueType(twoWordVt, method.Method.DeclaringType) == true
                    && !FullySharedGenericAbi.LayoutVariesWithShared(twoWordVt, lookup, method.Method.DeclaringType)
                    && lookup.UnboxedInstanceSize(twoWordVt, method.Method.DeclaringType) is var twoWordBytes
                    && twoWordBytes > pointerSize && twoWordBytes <= pointerSize * 2;
                var isFgsReturn = call.IsFullySharedCallee
                    || (call.Method is { } m && FullySharedGenericAbi.IsFullySharedGenericMethod(m))
                    || IsScalarOrRefType(call.Type)
                    || isTwoWordFixedValue;
                if (!isFgsReturn
                    || !TryFlattenFrameSlot(retBuf, definitions, blockDefs, descriptor, out var root, out var retOff))
                {
                    UpdateBlockDefs(blockDefs, stmt);
                    continue;
                }

                if (isTwoWordFixedValue)
                {
                    var pairWidth = lookup!.UnboxedInstanceSize(((TypeConstraint.ManagedValue)call.Type).Type, method.Method.DeclaringType)!.Value;
                    if (!TryCollectDominatedTwoWordReturnLoads(
                            method,
                            cfg,
                            blockMap,
                            block.Id,
                            stmtIndex,
                            root,
                            retOff,
                            pairWidth,
                            lookup,
                            descriptor,
                            definitions,
                            out var laneLoads))
                    {
                        UpdateBlockDefs(blockDefs, stmt);
                        continue;
                    }

                    var pairRetLocal = existingDeadLocal is not null
                        ? existingDeadLocal with { Type = call.Type }
                        : new SemanticExpression.Local(nextLocalId++, null, call.Type, call.Evidence);
                    var cleanedPairCall = call with { StructureReturn = null };
                    var pairCallBlockList = GetMutableStatements(blockMap, block);
                    pairCallBlockList[stmtIndex] = new SemanticStatement.Assign(pairRetLocal, cleanedPairCall, stmt.Evidence);

                    foreach (var group in laneLoads.GroupBy(item => (item.BlockId, item.StmtIndex)))
                    {
                        var targetBlock = cfg.Blocks[group.Key.BlockId];
                        var targetList = GetMutableStatements(blockMap, targetBlock);
                        var laneMap = group.ToDictionary(g => (SemanticExpression)g.Load, g => g.Lane, ReferenceEqualityComparer.Instance);
                        targetList[group.Key.StmtIndex] = SemanticExpressionRewrite.Statement(
                            targetList[group.Key.StmtIndex],
                            expr => laneMap.TryGetValue(expr, out var lane)
                                ? lane < 0 ? pairRetLocal : RegisterLanes.LoadLane(pairRetLocal, lane, expr.Evidence)
                                : expr);
                    }

                    changed = true;
                    folded++;
                    UpdateBlockDefs(blockDefs, pairCallBlockList[stmtIndex]);
                    continue;
                }

                if (!TryReturnSlotWidth(call.Type, lookup, method.Method.DeclaringType, pointerSize, call.IsFullySharedCallee, out var retWidth)
                    || retWidth < 1 || retWidth > pointerSize)
                {
                    UpdateBlockDefs(blockDefs, stmt);
                    continue;
                }

                // 收集受当前调用严格支配、且在 [retOff, retOff + retWidth) 未被覆盖/逃逸之前出现的全部精确 load.unknown。
                if (!TryCollectDominatedReturnLoads(
                        method,
                        cfg,
                        blockMap,
                        block.Id,
                        stmtIndex,
                        root,
                        retOff,
                        retWidth,
                        lookup,
                        descriptor,
                        definitions,
                        out var matchedLoads))
                {
                    UpdateBlockDefs(blockDefs, stmt);
                    continue;
                }

                var retLocal = existingDeadLocal is not null
                    ? existingDeadLocal with { Type = call.Type }
                    : new SemanticExpression.Local(nextLocalId++, null, call.Type, call.Evidence);
                var cleanedCall = call with { StructureReturn = null };
                var callBlockList = GetMutableStatements(blockMap, block);
                callBlockList[stmtIndex] = new SemanticStatement.Assign(retLocal, cleanedCall, stmt.Evidence);

                // 按 (BlockId, StmtIndex) 替换对应语句内的精确 load.unknown 表达式为 retLocal。
                var byStmt = matchedLoads.GroupBy(item => (item.BlockId, item.StmtIndex));
                foreach (var group in byStmt)
                {
                    var targetBlock = cfg.Blocks[group.Key.BlockId];
                    var targetList = GetMutableStatements(blockMap, targetBlock);
                    var targets = group.Select(g => g.Load).ToHashSet(ReferenceEqualityComparer.Instance);
                    targetList[group.Key.StmtIndex] = SemanticExpressionRewrite.Statement(
                        targetList[group.Key.StmtIndex],
                        expr => targets.Contains(expr) ? retLocal : expr);
                }

                changed = true;
                folded++;
                UpdateBlockDefs(blockDefs, callBlockList[stmtIndex]);
            }
        }

        return changed ? ApplyBlockEdits(method, blockMap) : method;
    }

    private static bool TryCollectDominatedReturnLoads(
        SemanticMethod method,
        SemanticCfg cfg,
        IReadOnlyDictionary<int, List<SemanticStatement>> edits,
        int callBlockId,
        int callStmtIndex,
        SemanticExpression root,
        long retOff,
        int retWidth,
        IInstanceFieldLookup? lookup,
        TargetAbiDescriptor descriptor,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out List<(int BlockId, int StmtIndex, SemanticExpression.RuntimeIntrinsic Load)> loads)
    {
        var pointerSize = descriptor.PointerSize;
        loads = [];
        var endOff = retOff + retWidth;
        var visited = new HashSet<int>();
        var liveOut = new HashSet<int>();
        var queue = new Queue<(int BlockId, int StartIndex)>();
        queue.Enqueue((callBlockId, callStmtIndex + 1));

        while (queue.Count > 0)
        {
            var (bid, startIdx) = queue.Dequeue();
            if (startIdx == 0 && !visited.Add(bid))
            {
                continue;
            }

            if (!cfg.Blocks.TryGetValue(bid, out var block))
            {
                continue;
            }

            var stmts = edits.TryGetValue(bid, out var edited) ? (IReadOnlyList<SemanticStatement>)edited : block.Statements;
            var blockDefs = new Dictionary<int, SemanticExpression>();
            for (var pre = 0; pre < startIdx && pre < stmts.Count; pre++)
            {
                UpdateBlockDefs(blockDefs, stmts[pre]);
            }

            var killed = false;
            for (var i = startIdx; i < stmts.Count; i++)
            {
                var s = stmts[i];
                if (bid == callBlockId && i == callStmtIndex)
                {
                    // Re-entry executes a fresh call. Its normal continuation was already scanned.
                    killed = true;
                    break;
                }

                // 先检查语句内部是否读到了该槽（包括精确读、不对齐/部分重叠读，以及把该槽地址交给其他调用）。
                foreach (var node in SemanticExpressionWalk.All(s))
                {
                    if (node is SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments.Length: >= 1 } intrinsic
                        && name.StartsWith("load.", StringComparison.Ordinal))
                    {
                        if (TryLoadFrameRange(intrinsic, definitions, blockDefs, descriptor, out var lRoot, out var lOff, out var lWidth)
                            && FrameAddresses.SameRoot(lRoot, root)
                            && RangesOverlap(lOff, lOff + lWidth, retOff, endOff))
                        {
                            if (name == "load.unknown" && lOff == retOff
                                && (lWidth == retWidth || intrinsic.AccessWidth == 0 && intrinsic.Type is TypeConstraint.Unknown))
                            {
                                if (bid == callBlockId && i <= callStmtIndex)
                                {
                                    return false;
                                }

                                loads.Add((bid, i, intrinsic));
                            }
                            else
                            {
                                // 部分字段读或 compound 宽读：交给 FrameVariableRecovery 处理整颗结构体，不硬拆。
                                return false;
                            }
                        }

                        continue;
                    }

                    // 任何逃逸到调用/内建的该区间地址均中止，避免丢掉真实的 sret/byref 语义。
                    if (node is SemanticExpression.Call nestedCall)
                    {
                        if (ReceiverUsesSlot(nestedCall, root, retOff, endOff, definitions, blockDefs, descriptor))
                        {
                            return false;
                        }

                        if (nestedCall.StructureReturn is { } nestedSret
                            && TryFlattenFrameSlot(nestedSret, definitions, blockDefs, descriptor, out var srRoot, out var srOff)
                            && FrameAddresses.SameRoot(srRoot, root) && srOff < endOff)
                        {
                            if (!TryReturnSlotWidth(nestedCall.Type, lookup, method.Method.DeclaringType,
                                    pointerSize, nestedCall.IsFullySharedCallee, out var nestedWidth))
                            {
                                return false;
                            }

                            if (RangesOverlap(srOff, srOff + nestedWidth, retOff, endOff))
                            {
                                if (srOff > retOff || srOff + nestedWidth < endOff)
                                {
                                    return false;
                                }

                                // The arguments may still read the old value.
                                killed = true;
                            }
                        }

                        foreach (var arg in nestedCall.Arguments)
                        {
                            if (TryFlattenFrameSlot(arg, definitions, blockDefs, descriptor, out var aRoot, out var aOff)
                                && FrameAddresses.SameRoot(aRoot, root)
                                && RangesOverlap(aOff, aOff + pointerSize, retOff, endOff))
                            {
                                return false;
                            }
                        }
                    }
                    else if (node is SemanticExpression.RuntimeIntrinsic { Name: var cName } callInt
                        && cName.StartsWith("call.", StringComparison.Ordinal))
                    {
                        foreach (var arg in callInt.Arguments)
                        {
                            if (TryFlattenFrameSlot(arg, definitions, blockDefs, descriptor, out var aRoot, out var aOff)
                                && FrameAddresses.SameRoot(aRoot, root)
                                && RangesOverlap(aOff, aOff + pointerSize, retOff, endOff))
                            {
                                return false;
                            }
                        }
                    }
                }

                if (killed)
                {
                    break;
                }

                // A narrower reuse is safe only if no subsequent path observes the surviving bytes.
                if (s is SemanticStatement.StoreIntrinsic store)
                {
                    if (TryStoreFrameRange(store, definitions, blockDefs, descriptor, out var sRoot, out var sOff, out var sWidth, out _)
                        && FrameAddresses.SameRoot(sRoot, root)
                        && RangesOverlap(sOff, sOff + sWidth, retOff, endOff))
                    {
                        if (sOff > retOff && !IsSlotDeadAfterCall(method, cfg.Blocks, bid, i, root, retOff,
                                (int)(sOff - retOff), lookup, descriptor, definitions, cfg: cfg)
                            || sOff + sWidth < endOff && !IsSlotDeadAfterCall(method, cfg.Blocks, bid, i, root,
                                sOff + sWidth, (int)(endOff - sOff - sWidth), lookup, descriptor, definitions, cfg: cfg))
                        {
                            return false;
                        }

                        killed = true;
                        break;
                    }
                }

                UpdateBlockDefs(blockDefs, s);
            }

            if (!killed)
            {
                liveOut.Add(bid);
            }

            foreach (var succ in cfg.SuccessorsOf(bid))
            {
                if ((!killed || block.ExceptionSuccessors.Contains(succ)) && !visited.Contains(succ))
                {
                    queue.Enqueue((succ, 0));
                }
            }
        }

        return loads.Count > 0 && AllIncomingPathsCarryResult(cfg, callBlockId, liveOut, loads.Select(item => item.BlockId));
    }

    private static bool TryCollectDominatedTwoWordReturnLoads(
        SemanticMethod method,
        SemanticCfg cfg,
        IReadOnlyDictionary<int, List<SemanticStatement>> edits,
        int callBlockId,
        int callStmtIndex,
        SemanticExpression root,
        long retOff,
        int retWidth,
        IInstanceFieldLookup? lookup,
        TargetAbiDescriptor descriptor,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out List<(int BlockId, int StmtIndex, SemanticExpression.RuntimeIntrinsic Load, int Lane)> loads)
    {
        var pointerSize = descriptor.PointerSize;
        loads = [];
        var endOff = retOff + retWidth;
        var highNeed = retWidth - pointerSize;
        var visited = new HashSet<int>();
        var liveOut = new HashSet<int>();
        var queue = new Queue<(int BlockId, int StartIndex)>();
        queue.Enqueue((callBlockId, callStmtIndex + 1));

        while (queue.Count > 0)
        {
            var (bid, startIdx) = queue.Dequeue();
            if (startIdx == 0 && !visited.Add(bid))
            {
                continue;
            }

            if (!cfg.Blocks.TryGetValue(bid, out var block))
            {
                continue;
            }

            var stmts = edits.TryGetValue(bid, out var edited) ? (IReadOnlyList<SemanticStatement>)edited : block.Statements;
            var blockDefs = new Dictionary<int, SemanticExpression>();
            for (var pre = 0; pre < startIdx && pre < stmts.Count; pre++)
            {
                UpdateBlockDefs(blockDefs, stmts[pre]);
            }

            var killed = false;
            for (var i = startIdx; i < stmts.Count; i++)
            {
                var s = stmts[i];
                if (bid == callBlockId && i == callStmtIndex)
                {
                    killed = true;
                    break;
                }

                foreach (var node in SemanticExpressionWalk.All(s))
                {
                    if (node is SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments.Length: >= 1 } intrinsic
                        && name.StartsWith("load.", StringComparison.Ordinal))
                    {
                        if (TryLoadFrameRange(intrinsic, definitions, blockDefs, descriptor, out var lRoot, out var lOff, out var lWidth)
                            && FrameAddresses.SameRoot(lRoot, root)
                            && RangesOverlap(lOff, lOff + lWidth, retOff, endOff))
                        {
                            if (bid == callBlockId && i <= callStmtIndex)
                            {
                                return false;
                            }

                            if (name == "load.unknown" && lOff == retOff
                                && (lWidth == pointerSize || intrinsic.AccessWidth == 0 && intrinsic.Type is TypeConstraint.Unknown))
                            {
                                loads.Add((bid, i, intrinsic, 0));
                            }
                            else if (name == "load.unknown" && lOff == retOff + pointerSize
                                && ((lWidth >= highNeed && lWidth <= pointerSize) || intrinsic.AccessWidth == 0 && intrinsic.Type is TypeConstraint.Unknown))
                            {
                                loads.Add((bid, i, intrinsic, 1));
                            }
                            else if (name == "load.compound" && lOff == retOff && lWidth == pointerSize * 2)
                            {
                                loads.Add((bid, i, intrinsic, -1));
                            }
                            else
                            {
                                return false;
                            }
                        }

                        continue;
                    }

                    if (node is SemanticExpression.Call nestedCall)
                    {
                        if (ReceiverUsesSlot(nestedCall, root, retOff, endOff, definitions, blockDefs, descriptor))
                        {
                            return false;
                        }

                        if (nestedCall.StructureReturn is { } nestedSret
                            && TryFlattenFrameSlot(nestedSret, definitions, blockDefs, descriptor, out var srRoot, out var srOff)
                            && FrameAddresses.SameRoot(srRoot, root) && srOff < endOff)
                        {
                            var nestedWidth = nestedCall.Type is TypeConstraint.ManagedValue { Type: var nvt }
                                && lookup?.UnboxedInstanceSize(nvt, method.Method.DeclaringType) is { } ns
                                    ? ns
                                    : TryReturnSlotWidth(nestedCall.Type, lookup, method.Method.DeclaringType, pointerSize, nestedCall.IsFullySharedCallee, out var sw) ? sw : -1;
                            if (nestedWidth <= 0)
                            {
                                return false;
                            }

                            if (RangesOverlap(srOff, srOff + nestedWidth, retOff, endOff))
                            {
                                if (srOff > retOff || srOff + nestedWidth < endOff)
                                {
                                    return false;
                                }

                                killed = true;
                            }
                        }

                        foreach (var arg in nestedCall.Arguments)
                        {
                            if (TryFlattenFrameSlot(arg, definitions, blockDefs, descriptor, out var aRoot, out var aOff)
                                && FrameAddresses.SameRoot(aRoot, root)
                                && RangesOverlap(aOff, aOff + pointerSize, retOff, endOff))
                            {
                                return false;
                            }
                        }
                    }
                    else if (node is SemanticExpression.RuntimeIntrinsic { Name: var cName } callInt
                        && cName.StartsWith("call.", StringComparison.Ordinal))
                    {
                        foreach (var arg in callInt.Arguments)
                        {
                            if (TryFlattenFrameSlot(arg, definitions, blockDefs, descriptor, out var aRoot, out var aOff)
                                && FrameAddresses.SameRoot(aRoot, root)
                                && RangesOverlap(aOff, aOff + pointerSize, retOff, endOff))
                            {
                                return false;
                            }
                        }
                    }
                }

                if (killed)
                {
                    break;
                }

                if (s is SemanticStatement.StoreIntrinsic store)
                {
                    if (TryStoreFrameRange(store, definitions, blockDefs, descriptor, out var sRoot, out var sOff, out var sWidth, out _)
                        && FrameAddresses.SameRoot(sRoot, root)
                        && RangesOverlap(sOff, sOff + sWidth, retOff, endOff))
                    {
                        if (sOff > retOff && !IsSlotDeadAfterCall(method, cfg.Blocks, bid, i, root, retOff,
                                (int)(sOff - retOff), lookup, descriptor, definitions, cfg: cfg)
                            || sOff + sWidth < endOff && !IsSlotDeadAfterCall(method, cfg.Blocks, bid, i, root,
                                sOff + sWidth, (int)(endOff - sOff - sWidth), lookup, descriptor, definitions, cfg: cfg))
                        {
                            return false;
                        }

                        killed = true;
                        break;
                    }
                }

                UpdateBlockDefs(blockDefs, s);
            }

            if (!killed)
            {
                liveOut.Add(bid);
            }

            foreach (var succ in cfg.SuccessorsOf(bid))
            {
                if ((!killed || block.ExceptionSuccessors.Contains(succ)) && !visited.Contains(succ))
                {
                    queue.Enqueue((succ, 0));
                }
            }
        }

        return loads.Count > 0 && AllIncomingPathsCarryResult(cfg, callBlockId, liveOut, loads.Select(item => item.BlockId));
    }

    // A caller dominating a join does not imply its result still reaches the join.
    // Check every incoming edge on paths to the actual reads, including backedges.
    private static bool AllIncomingPathsCarryResult(
        SemanticCfg cfg, int callBlockId, HashSet<int> liveOut, IEnumerable<int> reads)
    {
        var seen = new HashSet<int> { callBlockId };
        var pending = new Stack<int>(reads);
        while (pending.TryPop(out var id))
        {
            if (!seen.Add(id))
            {
                continue;
            }

            if (id == cfg.EntryBlockId || cfg.PredecessorsOf(id) is not { Length: > 0 } predecessors)
            {
                return false;
            }

            foreach (var from in predecessors)
            {
                if (!liveOut.Contains(from)
                    || from == callBlockId && cfg.Blocks[from].ExceptionSuccessors.Contains(id))
                {
                    return false;
                }

                pending.Push(from);
            }
        }

        return true;
    }

    private static bool TryFindPrecedingSlotStore(
        SemanticCfg cfg,
        int callBlockId,
        int callStmtIndex,
        SemanticExpression root,
        long argOff,
        int expectedSize,
        TargetAbiDescriptor descriptor,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int storeBlockId,
        out int storeIndex,
        out SemanticExpression storedValue,
        out int storeWidth)
    {
        storeBlockId = -1;
        storeIndex = -1;
        storedValue = null!;
        storeWidth = 0;

        var endOff = argOff + expectedSize;
        var currentBlockId = callBlockId;
        var startIdx = callStmtIndex - 1;
        var visited = new HashSet<int>();
        var overwritten = new HashSet<(bool Parameter, int Id)>();

        while (visited.Add(currentBlockId))
        {
            if (!cfg.Blocks.TryGetValue(currentBlockId, out var block))
            {
                return false;
            }

            // 预建当前块内每个语句之前的 blockDefs 快照（仅需到 startIdx）。
            var blockDefsAt = new Dictionary<int, SemanticExpression>[Math.Max(0, startIdx + 1)];
            var runningDefs = new Dictionary<int, SemanticExpression>();
            for (var k = 0; k <= startIdx && k < block.Statements.Length; k++)
            {
                blockDefsAt[k] = new Dictionary<int, SemanticExpression>(runningDefs);
                UpdateBlockDefs(runningDefs, block.Statements[k]);
            }

            for (var i = startIdx; i >= 0; i--)
            {
                var s = block.Statements[i];
                if (s is SemanticStatement.StoreIntrinsic store)
                {
                    if (!TryStoreFrameRange(store, definitions, blockDefsAt[i], descriptor, out var sRoot, out var sOff, out var sWidth, out var sVal))
                    {
                        // 未知地址写：可能别名同一栈槽，保守中止。
                        return false;
                    }

                    if (FrameAddresses.SameRoot(sRoot, root) && RangesOverlap(sOff, sOff + sWidth, argOff, endOff))
                    {
                        if (sVal is null || sOff != argOff || sWidth < expectedSize)
                        {
                            return false;
                        }

                        // 被存的值若依赖了在 store 和 call 之间被改写的局部，不可直接挪到 call 处求值。
                        if (!CanForwardStoredValue(sVal, overwritten))
                        {
                            return false;
                        }

                        storeBlockId = currentBlockId;
                        storeIndex = i;
                        storedValue = sVal;
                        storeWidth = sWidth;
                        return true;
                    }

                    continue;
                }

                if (s is SemanticStatement.MemoryFence or SemanticStatement.Throw)
                {
                    return false;
                }

                // 跨过普通纯赋值或元数据初始化；遇到其他托管/未知调用则中止（可能修改槽或有副作用顺序问题）。
                if (ContainsPotentialClobberCall(s))
                {
                    return false;
                }

                if (RecordsFrameOrValueWrite(s, root, overwritten))
                {
                    return false;
                }
            }

            if (!TryUniqueNormalPredecessor(cfg, currentBlockId, out var predecessor))
            {
                return false;
            }

            currentBlockId = predecessor.Id;
            startIdx = predecessor.Statements.Length - 1;
        }

        return false;
    }

    /// <summary>
    /// 面向 9–16 字节托管值类型（如 <c>Vector3Int</c>、<c>Vector3</c>、<c>Quaternion</c>、<c>Color</c>、<c>Nullable&lt;long&gt;</c>）的
    /// FGS 栈槽双字覆盖写采集：回溯覆盖 <c>[argOff, argOff + 8)</c> 与 <c>[argOff + 8, argOff + expectedSize)</c> 的
    /// 一对 <c>store.unknown</c>（或一条 16B <c>store.compound</c>），交由 <see cref="IntegerAggregateArgumentPacking.TryPack"/> 重建值构造。
    /// </summary>
    private static bool TryFindPrecedingTwoWordSlotStores(
        SemanticCfg cfg,
        int callBlockId,
        int callStmtIndex,
        SemanticExpression root,
        long argOff,
        int expectedSize,
        int pointerSize,
        TargetAbiDescriptor descriptor,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int lowBlockId,
        out int lowIndex,
        out SemanticExpression lowVal,
        out int lowWidth,
        out int highBlockId,
        out int highIndex,
        out SemanticExpression highVal,
        out int highWidth)
    {
        lowBlockId = -1;
        lowIndex = -1;
        lowVal = null!;
        lowWidth = 0;
        highBlockId = -1;
        highIndex = -1;
        highVal = null!;
        highWidth = 0;

        var endOff = argOff + expectedSize;
        var highNeed = expectedSize - pointerSize;
        var currentBlockId = callBlockId;
        var startIdx = callStmtIndex - 1;
        var visited = new HashSet<int>();
        var overwritten = new HashSet<(bool Parameter, int Id)>();

        while (visited.Add(currentBlockId))
        {
            if (!cfg.Blocks.TryGetValue(currentBlockId, out var block))
            {
                return false;
            }

            var blockDefsAt = new Dictionary<int, SemanticExpression>[Math.Max(0, startIdx + 1)];
            var runningDefs = new Dictionary<int, SemanticExpression>();
            for (var k = 0; k <= startIdx && k < block.Statements.Length; k++)
            {
                blockDefsAt[k] = new Dictionary<int, SemanticExpression>(runningDefs);
                UpdateBlockDefs(runningDefs, block.Statements[k]);
            }

            for (var i = startIdx; i >= 0; i--)
            {
                var s = block.Statements[i];
                if (s is SemanticStatement.StoreIntrinsic store)
                {
                    // 优先支持单条双字 store.compound(lo, hi, base, off)
                    if (store.Name == "store.compound"
                        && store.Arguments.Length is 3 or 4
                        && TryCompoundPairStoreRange(store, definitions, blockDefsAt[i], descriptor, out var cRoot, out var cOff, out var cLo, out var cHi))
                    {
                        var pairBytes = store.AccessWidth > 0 ? store.AccessWidth : pointerSize * 2;
                        if (FrameAddresses.SameRoot(cRoot, root) && RangesOverlap(cOff, cOff + pairBytes, argOff, endOff))
                        {
                            if (cOff != argOff || pairBytes != pointerSize * 2 || lowBlockId >= 0 || highBlockId >= 0
                                || !CanForwardStoredValue(cLo, overwritten) || !CanForwardStoredValue(cHi, overwritten))
                            {
                                return false;
                            }

                            lowBlockId = highBlockId = currentBlockId;
                            lowIndex = highIndex = i;
                            lowVal = cLo;
                            highVal = cHi;
                            lowWidth = highWidth = pointerSize;

                            return true;
                        }

                        continue;
                    }

                    if (!TryStoreFrameRange(store, definitions, blockDefsAt[i], descriptor, out var sRoot, out var sOff, out var sWidth, out var sVal))
                    {
                        return false;
                    }

                    if (FrameAddresses.SameRoot(sRoot, root) && RangesOverlap(sOff, sOff + sWidth, argOff, endOff))
                    {
                        if (sVal is null || !CanForwardStoredValue(sVal, overwritten))
                        {
                            return false;
                        }

                        if (sOff == argOff && sWidth == pointerSize && lowBlockId < 0)
                        {
                            lowBlockId = currentBlockId;
                            lowIndex = i;
                            lowVal = sVal;
                            lowWidth = sWidth;
                        }
                        else if (sOff == argOff + pointerSize && sWidth >= highNeed && highBlockId < 0)
                        {
                            highBlockId = currentBlockId;
                            highIndex = i;
                            highVal = sVal;
                            highWidth = sWidth;
                        }
                        else if (!(sOff == argOff && lowBlockId >= 0) && !(sOff == argOff + pointerSize && highBlockId >= 0))
                        {
                            // 部分/交错重叠写，保守中止
                            return false;
                        }

                        if (lowBlockId >= 0 && highBlockId >= 0)
                        {
                            return true;
                        }
                    }

                    continue;
                }

                if (s is SemanticStatement.MemoryFence or SemanticStatement.Throw || ContainsPotentialClobberCall(s))
                {
                    return false;
                }

                if (RecordsFrameOrValueWrite(s, root, overwritten))
                {
                    return false;
                }
            }

            if (!TryUniqueNormalPredecessor(cfg, currentBlockId, out var predecessor))
            {
                return false;
            }

            currentBlockId = predecessor.Id;
            startIdx = predecessor.Statements.Length - 1;
        }

        return false;
    }

    private static bool TryCompoundPairStoreRange(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression> blockDefs,
        TargetAbiDescriptor descriptor,
        out SemanticExpression root,
        out long offset,
        out SemanticExpression lo,
        out SemanticExpression hi)
    {
        root = null!;
        offset = 0;
        lo = null!;
        hi = null!;
        if (store.ValueCount != 2 && store.Arguments.Length != 4)
        {
            return false;
        }

        lo = store.Arguments[0];
        hi = store.Arguments[1];
        if (store.Arguments.Length == 3)
        {
            return TryFlattenFrameSlot(store.Arguments[2], definitions, blockDefs, descriptor, out root, out offset);
        }

        if (store.Arguments.Length == 4
            && SemanticConstants.TryInt64(store.Arguments[3], out var disp)
            && TryFlattenFrameSlot(store.Arguments[2], definitions, blockDefs, descriptor, out root, out var baseOff))
        {
            offset = baseOff + disp;
            return true;
        }

        return false;
    }

    private static bool IsSlotDeadAfterCall(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int callBlockId,
        int callStmtIndex,
        SemanticExpression root,
        long slotOff,
        int slotSize,
        IInstanceFieldLookup? lookup,
        TargetAbiDescriptor descriptor,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        SemanticStatement? repeatedCopy = null,
        SemanticCfg? cfg = null)
    {
        cfg ??= SemanticCfg.Build(method);
        if (cfg.HasUnresolvedIndirectBranch)
        {
            return false;
        }

        var pointerSize = descriptor.PointerSize;
        var endOff = slotOff + slotSize;
        var visited = new HashSet<int>();
        var queue = new Queue<(int BlockId, int StartIndex)>();
        queue.Enqueue((callBlockId, callStmtIndex + 1));

        while (queue.Count > 0)
        {
            var (bid, startIdx) = queue.Dequeue();
            if (startIdx == 0 && !visited.Add(bid))
            {
                continue;
            }

            if (!blocks.TryGetValue(bid, out var block))
            {
                continue;
            }

            var blockDefs = new Dictionary<int, SemanticExpression>();
            for (var pre = 0; pre < startIdx && pre < block.Statements.Length; pre++)
            {
                UpdateBlockDefs(blockDefs, block.Statements[pre]);
            }

            var killed = false;
            for (var i = startIdx; i < block.Statements.Length; i++)
            {
                var s = block.Statements[i];
                // A new iteration overwrites exactly this slot. Walk the source and length
                // below as usual, since either may still read the previous iteration.
                var overwrite = ReferenceEquals(s, repeatedCopy);
                foreach (var node in SemanticExpressionWalk.All(s))
                {
                    if (node is SemanticExpression.RuntimeIntrinsic { Name: var name } load
                        && name.StartsWith("load.", StringComparison.Ordinal)
                        && TryLoadFrameRange(load, definitions, blockDefs, descriptor, out var lRoot, out var lOff, out var lWidth)
                        && FrameAddresses.SameRoot(lRoot, root)
                        && RangesOverlap(lOff, lOff + lWidth, slotOff, endOff))
                    {
                        return false;
                    }

                    if (node is SemanticExpression.Call nextCall)
                    {
                        if (ReceiverUsesSlot(nextCall, root, slotOff, endOff, definitions, blockDefs, descriptor))
                        {
                            return false;
                        }

                        for (var argIndex = 0; argIndex < nextCall.Arguments.Length; argIndex++)
                        {
                            var arg = nextCall.Arguments[argIndex];
                            if (TryFlattenFrameSlot(arg, definitions, blockDefs, descriptor, out var aRoot, out var aOff)
                                && FrameAddresses.SameRoot(aRoot, root))
                            {
                                var argSpan = pointerSize;
                                if (!nextCall.ParameterTypes.IsDefaultOrEmpty
                                    && argIndex < nextCall.ParameterTypes.Length
                                    && TryUnwrappableValueType(nextCall.ParameterTypes[argIndex], lookup, method.Method.DeclaringType, out var paramSize))
                                {
                                    argSpan = Math.Max(pointerSize, paramSize);
                                }

                                if (RangesOverlap(aOff, aOff + argSpan, slotOff, endOff))
                                {
                                    return false;
                                }
                            }
                        }

                        if (nextCall.StructureReturn is { } sret
                            && TryFlattenFrameSlot(sret, definitions, blockDefs, descriptor, out var srRoot, out var srOff)
                            && FrameAddresses.SameRoot(srRoot, root))
                        {
                            if (TryReturnSlotWidth(nextCall.Type, lookup, method.Method.DeclaringType, pointerSize,
                                    nextCall.IsFullySharedCallee, out var srSpan)
                                && srOff <= slotOff && srOff + srSpan >= endOff)
                            {
                                killed = true;
                            }
                        }
                    }
                    else if (node is SemanticExpression.RuntimeIntrinsic { Name: var cName } callInt
                        && cName.StartsWith("call.", StringComparison.Ordinal))
                    {
                        var destinationOnly = overwrite && s is SemanticStatement.Expression expr
                            && ReferenceEquals(expr.Value, callInt);
                        for (var argIndex = destinationOnly ? 1 : 0; argIndex < callInt.Arguments.Length; argIndex++)
                        {
                            var arg = callInt.Arguments[argIndex];
                            if (TryFlattenFrameSlot(arg, definitions, blockDefs, descriptor, out var aRoot, out var aOff)
                                && FrameAddresses.SameRoot(aRoot, root)
                                && RangesOverlap(aOff, aOff + pointerSize, slotOff, endOff))
                            {
                                return false;
                            }
                        }
                    }
                }

                if (overwrite)
                {
                    killed = true;
                }

                if (killed)
                {
                    break;
                }

                if (s is SemanticStatement.StoreIntrinsic store
                    && TryStoreFrameRange(store, definitions, blockDefs, descriptor, out var sRoot, out var sOff, out var sWidth, out _)
                    && FrameAddresses.SameRoot(sRoot, root)
                    && sOff <= slotOff
                    && sOff + sWidth >= endOff)
                {
                    killed = true;
                    break;
                }

                UpdateBlockDefs(blockDefs, s);
            }

            // A throwing operation can leave the block before a subsequent overwrite.
            foreach (var succ in cfg.SuccessorsOf(bid))
            {
                if ((!killed || block.ExceptionSuccessors.Contains(succ)) && !visited.Contains(succ))
                {
                    queue.Enqueue((succ, 0));
                }
            }
        }

        return true;
    }

    private static SemanticExpression? MaterializeValue(
        SemanticExpression storedValue,
        int storeWidth,
        TypeConstraint paramType,
        int expectedSize,
        IInstanceFieldLookup? lookup,
        EvidenceSet evidence)
    {
        switch (paramType)
        {
            case TypeConstraint.Integer intType:
                if (storedValue is SemanticExpression.Constant c && SemanticConstants.TryInt64(c, out var iv))
                {
                    return intType.Width == 1
                        ? new SemanticExpression.Constant(iv != 0 ? 1L : 0L, intType, storedValue.Evidence)
                        : new SemanticExpression.Constant(iv, intType, storedValue.Evidence);
                }

                return storedValue;

            case TypeConstraint.Enum:
                return storedValue;

            case TypeConstraint.Float { Width: (32 or 64) and var fBits } floatType:
                if (storedValue.Type is TypeConstraint.Float { Width: var existingBits } && existingBits == fBits)
                {
                    return storedValue;
                }

                if (storedValue is SemanticExpression.Constant fc && SemanticConstants.TryInt64(fc, out var rawBits))
                {
                    if (fBits == 32)
                    {
                        var f = BitConverter.Int32BitsToSingle(unchecked((int)rawBits));
                        if (!float.IsNaN(f))
                        {
                            return new SemanticExpression.Constant(f, floatType, storedValue.Evidence);
                        }
                    }
                    else
                    {
                        var d = BitConverter.Int64BitsToDouble(rawBits);
                        if (!double.IsNaN(d))
                        {
                            return new SemanticExpression.Constant(d, floatType, storedValue.Evidence);
                        }
                    }
                }

                var intParam = new TypeConstraint.Integer(fBits, Signedness.Signed, evidence);
                var intVal = storedValue.Type is TypeConstraint.Integer { Width: var vw } && vw == fBits
                    ? storedValue
                    : new SemanticExpression.Unary("truncate", storedValue, intParam, evidence);
                return new SemanticExpression.Unary("bit_cast", intVal, floatType, evidence);

            case TypeConstraint.ManagedValue managedValue:
                if (storedValue.Type is TypeConstraint.ManagedValue { Type: var stKey }
                    && TypeKey.SameDefinition(stKey, managedValue.Type))
                {
                    return storedValue;
                }

                if (expectedSize is >= 1 and <= 8 && lookup is not null)
                {
                    if (storedValue is SemanticExpression.Constant zc
                        && SemanticConstants.TryInt64(zc, out var zeroBits)
                        && zeroBits == 0)
                    {
                        return new SemanticExpression.RuntimeIntrinsic("Default", [], managedValue, evidence);
                    }

                    return IntegerAggregateArgumentPacking.TryPackSingleRegister(
                        managedValue,
                        expectedSize,
                        storedValue,
                        lookup,
                        evidence);
                }

                return null;

            default:
                return null;
        }
    }

    private static bool TryUnwrappableValueType(
        TypeConstraint type,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        out int size)
    {
        size = 0;
        if (SharedGenericUseFolding.MayHoldSharedArgument(type))
        {
            return false;
        }

        switch (type)
        {
            case TypeConstraint.Integer { Width: var bits }:
                size = Math.Max(1, bits / 8);
                return size is 1 or 2 or 4 or 8;
            case TypeConstraint.Float { Width: var bits }:
                size = bits / 8;
                return size is 4 or 8;
            case TypeConstraint.Enum { Underlying: { } u }:
                return TryUnwrappableValueType(u, lookup, context, out size);
            case TypeConstraint.Enum:
                size = 4;
                return true;
            case TypeConstraint.ManagedValue { Type: var vt } when lookup?.IsValueType(vt, context) == true:
                if (lookup.UnboxedInstanceSize(vt, context) is >= 1 and <= 16 and var unboxed)
                {
                    size = unboxed;
                    return true;
                }

                return false;
            default:
                return false;
        }
    }

    private static bool TryReturnSlotWidth(
        TypeConstraint type,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        int pointerSize,
        out int width) =>
        TryReturnSlotWidth(type, lookup, context, pointerSize, isFullySharedCallee: false, out width);

    private static bool TryReturnSlotWidth(
        TypeConstraint type,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        int pointerSize,
        bool isFullySharedCallee,
        out int width)
    {
        width = 0;
        if (type is TypeConstraint.Unknown or TypeConstraint.Conflict
            || type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } }
            || (!isFullySharedCallee && SharedGenericUseFolding.IsErasedResult(type)))
        {
            return false;
        }

        switch (type)
        {
            case TypeConstraint.ManagedReference:
            case TypeConstraint.NativePointer:
            case TypeConstraint.ManagedByRef:
                width = pointerSize;
                return true;
            case TypeConstraint.Integer { Width: var bits }:
                width = Math.Max(1, bits / 8);
                return width is 1 or 2 or 4 or 8;
            case TypeConstraint.Float { Width: var bits }:
                width = bits / 8;
                return width is 4 or 8;
            case TypeConstraint.Enum { Underlying: { } u }:
                return TryReturnSlotWidth(u, lookup, context, pointerSize, isFullySharedCallee, out width);
            case TypeConstraint.Enum:
                width = 4;
                return true;
            case TypeConstraint.ManagedValue { Type: var vt }:
                if (lookup?.UnboxedInstanceSize(vt, context) is >= 1 and var unboxed && unboxed <= pointerSize)
                {
                    width = unboxed;
                    return true;
                }

                return false;
            default:
                return false;
        }
    }

    private static bool IsScalarOrRefType(TypeConstraint type) =>
        type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum or TypeConstraint.ManagedReference;

    private static bool TryExtractCall(SemanticStatement stmt, out SemanticExpression.Call call)
    {
        switch (stmt)
        {
            case SemanticStatement.Expression { Value: SemanticExpression.Call c }:
                call = c;
                return true;
            case SemanticStatement.Assign { Value: SemanticExpression.Call c }:
                call = c;
                return true;
            case SemanticStatement.Return { Value: SemanticExpression.Call c }:
                call = c;
                return true;
            default:
                call = null!;
                return false;
        }
    }

    private static bool TryExtractReturnBufferCall(
        SemanticStatement stmt,
        HashSet<int> readLocals,
        out SemanticExpression.Call call,
        out SemanticExpression.Local? deadLocal)
    {
        deadLocal = null;
        switch (stmt)
        {
            case SemanticStatement.Expression { Value: SemanticExpression.Call { StructureReturn: not null } c }:
                call = c;
                return true;
            case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Call { StructureReturn: not null } c }
                when !readLocals.Contains(target.Id):
                call = c;
                deadLocal = target;
                return true;
            default:
                call = null!;
                return false;
        }
    }

    private static SemanticStatement ReplaceCallInStatement(SemanticStatement stmt, SemanticExpression.Call updated) => stmt switch
    {
        SemanticStatement.Expression e => e with { Value = updated },
        SemanticStatement.Assign a => a with { Value = updated },
        SemanticStatement.Return r => r with { Value = updated },
        _ => stmt
    };

    private static bool TryFlattenFrameSlot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression>? blockDefs,
        TargetAbiDescriptor descriptor,
        out SemanticExpression root,
        out long offset)
    {
        if (!FrameAddresses.TryFlatten(expression, definitions, blockDefs, chaseLoads: false, out root, out offset))
        {
            return false;
        }

        if (IsFrameRoot(root, offset, descriptor))
        {
            return true;
        }

        // FrameAddresses.TryFlatten 会在丢失入口 sp 的帧分配局部（`num = 0 - 128` / `num = Default() - 128`）处停住，
        // 此时该局部本身即是合法帧根（FGS 委托隐藏 il2cppRetVal 缓冲与特化后栈槽）。
        if (root is SemanticExpression.Local rootLocal)
        {
            if (blockDefs is not null && blockDefs.TryGetValue(rootLocal.Id, out var blockDef)
                && FramePointerAddressFolding.IsLostStackAllocation(blockDef))
            {
                return true;
            }

            if (definitions.TryGetValue(rootLocal.Id, out var globalDef)
                && FramePointerAddressFolding.IsLostStackAllocation(globalDef))
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsFrameRoot(SemanticExpression root, long offset, TargetAbiDescriptor descriptor) => root switch
    {
        SemanticExpression.Local { PreferredName: { } name } => IsStackOrFrameRegister(name, descriptor),
        SemanticExpression.Unknown { Reason: { } reason } =>
            ContainsStackOrFrameRegister(reason, descriptor),
        SemanticExpression.RuntimeIntrinsic { Name: "Default" } when offset < 0 => true,
        SemanticExpression.Constant c when offset < 0 && SemanticConstants.TryInt64(c, out var v) && v == 0 => true,
        _ => false
    };

    private static bool IsStackOrFrameRegister(string name, TargetAbiDescriptor descriptor)
    {
        var hash = name.IndexOf('#');
        var reg = hash >= 0 ? name[..hash] : name;
        return descriptor.IsStackPointerRegister(reg)
            || string.Equals(reg, descriptor.FramePointerRegister, StringComparison.Ordinal)
            || reg is "sp" or "fp" or "x29";
    }

    private static bool ContainsStackOrFrameRegister(string reason, TargetAbiDescriptor descriptor) =>
        reason.Contains("sp#0", StringComparison.Ordinal)
        || reason.Contains("x29#0", StringComparison.Ordinal)
        || reason.Contains(descriptor.StackPointerRegister + "#0", StringComparison.Ordinal)
        || reason.Contains(descriptor.FramePointerRegister + "#0", StringComparison.Ordinal);

    private static bool TryStoreFrameRange(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression>? blockDefs,
        TargetAbiDescriptor descriptor,
        out SemanticExpression root,
        out long offset,
        out int width,
        out SemanticExpression? value)
    {
        var pointerSize = descriptor.PointerSize;
        root = null!;
        offset = 0;
        width = 0;
        value = null;

        if (store.Name is not ("store.unknown" or "store.compound") || store.Arguments.Length < 2)
        {
            return false;
        }

        SemanticExpression addrExpr;
        long extraOffset = 0;
        if (store.Name == "store.unknown")
        {
            value = store.Arguments[0];
            addrExpr = store.Arguments[1];
            if (store.Arguments.Length >= 3)
            {
                if (!SemanticConstants.TryInt64(store.Arguments[2], out extraOffset))
                {
                    return false;
                }
            }

            width = store.AccessWidth > 0 ? store.AccessWidth : InferExpressionWidth(value, pointerSize);
        }
        else
        {
            // store.compound(v0, v1, base [, off])
            if (store.Arguments.Length < 3)
            {
                return false;
            }

            if (store.Arguments.Length >= 4 && SemanticConstants.TryInt64(store.Arguments[3], out var compoundOff))
            {
                addrExpr = store.Arguments[2];
                extraOffset = compoundOff;
            }
            else if (store.Arguments.Length == 3)
            {
                addrExpr = store.Arguments[2];
            }
            else
            {
                return false;
            }

            width = store.AccessWidth > 0 ? store.AccessWidth : pointerSize * 2;
        }

        if (!TryFlattenFrameSlot(addrExpr, definitions, blockDefs, descriptor, out root, out var baseOff))
        {
            return false;
        }

        offset = baseOff + extraOffset;
        return width > 0;
    }

    private static bool TryLoadFrameRange(
        SemanticExpression.RuntimeIntrinsic load,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression>? blockDefs,
        TargetAbiDescriptor descriptor,
        out SemanticExpression root,
        out long offset,
        out int width)
    {
        var pointerSize = descriptor.PointerSize;
        root = null!;
        offset = 0;
        width = 0;

        if (load.Arguments.Length < 1)
        {
            return false;
        }

        long extra = 0;
        if (load.Arguments.Length >= 2)
        {
            if (!SemanticConstants.TryInt64(load.Arguments[1], out extra))
            {
                return false;
            }
        }

        if (!TryFlattenFrameSlot(load.Arguments[0], definitions, blockDefs, descriptor, out root, out var baseOff))
        {
            return false;
        }

        offset = baseOff + extra;
        width = load.AccessWidth > 0
            ? load.AccessWidth
            : load.Name == "load.compound"
                ? pointerSize * 2
                : InferExpressionWidth(load, pointerSize);
        return width > 0;
    }

    private static int InferExpressionWidth(SemanticExpression expr, int pointerSize = 8) => expr.Type switch
    {
        TypeConstraint.Integer { Width: var b } => Math.Max(1, b / 8),
        TypeConstraint.Float { Width: var b } => Math.Max(4, b / 8),
        TypeConstraint.Enum { Underlying: { } u } => u switch
        {
            TypeConstraint.Integer { Width: var eb } => Math.Max(1, eb / 8),
            _ => 4
        },
        TypeConstraint.Enum => 4,
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => pointerSize,
        _ => pointerSize
    };

    private static bool RangesOverlap(long aStart, long aEnd, long bStart, long bEnd) =>
        aStart < bEnd && bStart < aEnd;

    private static bool ReceiverUsesSlot(
        SemanticExpression.Call call, SemanticExpression root, long start, long end,
        IReadOnlyDictionary<int, SemanticExpression> definitions, IReadOnlyDictionary<int, SemanticExpression> blockDefs,
        TargetAbiDescriptor descriptor) =>
        call.Receiver is { } receiver
        && TryFlattenFrameSlot(receiver, definitions, blockDefs, descriptor, out var receiverRoot, out var offset)
        && FrameAddresses.SameRoot(receiverRoot, root)
        && RangesOverlap(offset, offset + descriptor.PointerSize, start, end);

    private static bool ContainsPotentialClobberCall(SemanticStatement stmt)
    {
        foreach (var node in SemanticExpressionWalk.All(stmt))
        {
            if (node is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray)
            {
                return true;
            }

            if (node is SemanticExpression.RuntimeIntrinsic { Name: var name, Operation: var op }
                && name.StartsWith("call.", StringComparison.Ordinal)
                && op != RuntimeOperation.MetadataInit)
            {
                return true;
            }
        }

        return false;
    }

    private static bool RecordsFrameOrValueWrite(
        SemanticStatement statement, SemanticExpression root, HashSet<(bool Parameter, int Id)> overwritten)
    {
        if (statement is not SemanticStatement.Assign { Target: var target })
        {
            return false;
        }

        while (target is SemanticExpression.Field { Receiver: { Type: TypeConstraint.ManagedValue } receiver })
        {
            target = receiver;
        }
        if (target is SemanticExpression.Local local)
        {
            overwritten.Add((false, local.Id));
            return root is SemanticExpression.Local frame && frame.Id == local.Id;
        }
        if (target is SemanticExpression.Parameter parameter)
        {
            overwritten.Add((true, parameter.Index));
        }

        return false;
    }

    private static void UpdateBlockDefs(Dictionary<int, SemanticExpression> blockDefs, SemanticStatement stmt)
    {
        if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
        {
            blockDefs[target.Id] = assign.Value;
        }
    }

    private static bool TryUniqueNormalPredecessor(SemanticCfg cfg, int id, out SemanticBlock predecessor)
    {
        // Entry also has an implicit incoming edge. A landing pad can run before
        // the last store in its predecessor, even when it has only one predecessor.
        predecessor = null!;
        if (id == cfg.EntryBlockId || cfg.HasUnresolvedIndirectBranch
            || cfg.PredecessorsOf(id) is not [var from]
            || !cfg.Blocks.TryGetValue(from, out var block) || block.ExceptionSuccessors.Contains(id))
        {
            return false;
        }

        predecessor = block;
        return true;
    }

    private static bool CanForwardStoredValue(SemanticExpression value, HashSet<(bool Parameter, int Id)> overwritten) =>
        !EvaluationEffects.AnyObservable(value)
        && !SemanticExpressionWalk.All(value).Any(node => node switch
        {
            SemanticExpression.Local local => overwritten.Contains((false, local.Id)),
            SemanticExpression.Parameter parameter => overwritten.Contains((true, parameter.Index)),
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Name.StartsWith("load.", StringComparison.Ordinal),
            SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Call => true,
            _ => false
        });

    private static HashSet<int> CollectReadLocals(SemanticMethod method)
    {
        var reads = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                var roots = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                    ? [assign.Value]
                    : SemanticExpressionWalk.Roots(stmt);
                foreach (var root in roots)
                {
                    foreach (var node in SemanticExpressionWalk.All(root))
                    {
                        if (node is SemanticExpression.Local local)
                        {
                            reads.Add(local.Id);
                        }
                    }
                }
            }
        }

        return reads;
    }

    private static int NextLocalId(SemanticMethod method)
    {
        var max = 0;
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                foreach (var node in SemanticExpressionWalk.All(stmt))
                {
                    if (node is SemanticExpression.Local local && local.Id > max)
                    {
                        max = local.Id;
                    }
                }
            }
        }

        return max + 1;
    }

    private static List<SemanticStatement> GetMutableStatements(
        Dictionary<int, List<SemanticStatement>> blockMap,
        SemanticBlock block)
    {
        if (!blockMap.TryGetValue(block.Id, out var list))
        {
            list = [.. block.Statements];
            blockMap[block.Id] = list;
        }

        return list;
    }

    private static SemanticMethod ApplyBlockEdits(
        SemanticMethod method,
        Dictionary<int, List<SemanticStatement>> blockMap)
    {
        if (blockMap.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>(blockMap.Count);
        foreach (var block in method.Blocks)
        {
            if (blockMap.TryGetValue(block.Id, out var list))
            {
                rewritten[block.Id] = block with { Statements = [.. list] };
            }
        }

        return SemanticReachability.KeepReachable(method, rewritten);
    }


    private static bool IsResultCopy(SemanticStatement statement) =>
        statement is SemanticStatement.Expression
        {
            Value: SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.memcpy" or "call.memmove",
                Arguments: [_, SemanticExpression.Call { Method: not null, StructureReturn: null } call, _]
            }
        } && FullySharedGenericAbi.IsOpenSharedReturn(call.Type);

    // Fully shared calls may return a data pointer. After RGCTX resolution a complete
    // memcpy(tmp, call(), sizeof(T)) and its immediate typed reload are a single value.
    private static SemanticMethod UnwrapCopiedReturns(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        TargetAbiDescriptor descriptor,
        ref int folded)
    {
        if (!method.Blocks.Any(block => block.Statements.Any(IsResultCopy)))
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = SemanticFlow.Predecessors(method);
        var edits = new Dictionary<int, List<SemanticStatement>>();
        var typed = new Dictionary<int, TypeConstraint>();
        var nextId = NextLocalId(method);
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is not SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "call.memcpy" or "call.memmove",
                            Arguments: [var address, SemanticExpression.Call { Method: not null, StructureReturn: null } call, var size]
                        }
                    }
                    || !FullySharedGenericAbi.IsOpenSharedReturn(call.Type)
                    || CopiedType(size, definitions) is not { } type
                    || !TryFlattenFrameSlot(address, definitions, null, descriptor, out var root, out var offset)
                    || !TryNext(block, index, out var next, out var position)
                    || next.Statements[position] is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments.Length: 1 or 2 } load
                    } reload
                    || !definitions.TryGetValue(target.Id, out var definition) || !ReferenceEquals(definition, load)
                    || !TryLoadFrameRange(load, definitions, null, descriptor, out var readRoot, out var readOffset, out var width)
                    || !FrameAddresses.SameRoot(readRoot, root) || readOffset != offset
                    || !MatchesResult(type, target.Type, call.Type, out var resultType)
                    || !HasExpectedWidth(resultType, load, width)
                    || !IsSlotDeadAfterCall(method, blocks, next.Id, position, root, offset, width, lookup, descriptor, definitions, statement))
                {
                    continue;
                }

                var result = new SemanticExpression.Local(nextId++, null, resultType, statement.Evidence);
                GetMutableStatements(edits, block)[index] = new SemanticStatement.Assign(
                    result, call with { Type = resultType }, statement.Evidence);
                GetMutableStatements(edits, next)[position] = reload with { Value = result };
                typed.Add(target.Id, resultType);
                folded++;
            }
        }

        if (edits.Count == 0)
        {
            return method;
        }

        return SemanticExpressionMap.Map(ApplyBlockEdits(method, edits), expression =>
            expression is SemanticExpression.Local local && typed.TryGetValue(local.Id, out var type)
                ? local with { Type = type }
                : expression);

        bool HasExpectedWidth(TypeConstraint result, SemanticExpression.RuntimeIntrinsic load, int width)
        {
            if (result is TypeConstraint.ManagedReference)
            {
                return width == descriptor.PointerSize;
            }

            if (result is not TypeConstraint.ManagedValue value || load.Type is not TypeConstraint.ManagedValue loaded
                || !TypeKey.SameDefinition(loaded.Type, value.Type))
            {
                return false;
            }

            var size = lookup?.UnboxedInstanceSize(value.Type, method.Method.DeclaringType)
                ?? (lookup as FactDbSemanticAdapters)?.UnboxedInstanceSizeForSpecialization(value.Type);
            return size is > 0 && width == size;
        }

        bool TryNext(SemanticBlock block, int index, out SemanticBlock next, out int position)
        {
            next = block;
            position = index + 1;
            if (position >= block.Statements.Length)
            {
                return false;
            }
            if (block.Statements[position] is SemanticStatement.Branch branch)
            {
                if (branch.TargetBlock == block.Id || branch.TargetBlock == method.EntryBlockId
                    || !blocks.TryGetValue(branch.TargetBlock, out var successor)
                    || predecessors[successor.Id] is not [var from] || from != block.Id
                    || block.ExceptionSuccessors.Contains(branch.TargetBlock))
                {
                    return false;
                }

                next = successor;
                position = 0;
            }

            return position < next.Statements.Length;
        }
    }

    private static TypeKey? CopiedType(SemanticExpression size, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        for (var depth = 0; depth < 8; depth++)
        {
            size = SemanticDefinitions.Deref(size, definitions);
            if (size is SemanticExpression.Unary { Operator: "zero_extend" or "sign_extend" } extended)
            {
                size = extended.Operand;
                continue;
            }

            if (size is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "sizeof",
                    Arguments: [SemanticExpression.RuntimeIntrinsic token]
                } && token.Name.StartsWith("metadata.type:", StringComparison.Ordinal))
            {
                return token.Type switch
                {
                    TypeConstraint.ManagedReference { Type: { } reference } => reference,
                    TypeConstraint.ManagedValue value => value.Type,
                    _ => null
                };
            }

            break;
        }

        return null;
    }

    private static bool MatchesResult(TypeKey type, TypeConstraint target, TypeConstraint returned,
        out TypeConstraint result)
    {
        result = target;
        switch (target)
        {
            case TypeConstraint.ManagedValue value when returned is TypeConstraint.ManagedValue produced
                && Compatible(value.Type, type) && Compatible(produced.Type, type):
                result = value with { Type = type };
                return true;
            case TypeConstraint.ManagedReference { Type: { } key } reference when returned is TypeConstraint.ManagedReference
                && Compatible(key, type):
                result = reference with { Type = type };
                return true;
            default:
                return false;
        }

        static bool Compatible(TypeKey key, TypeKey expected) =>
            key == expected || TypeKey.SameDefinition(key, expected)
                && (key.Arguments.Length == 0 || key.Arguments.Length == expected.Arguments.Length
                    && key.Arguments.Zip(expected.Arguments).All(pair =>
                        FullySharedGenericAbi.IsFullySharedGenericType(pair.First)
                        || Compatible(pair.First, pair.Second)));
    }

    }
}
