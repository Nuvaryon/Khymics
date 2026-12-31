using System.Collections.Immutable;
using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

public static partial class FrameAndByteIntervalLattice
{
    private sealed record FrameWebAccess(
        int Id,
        int BlockId,
        int StmtIndex,
        long Start,
        long Size,
        bool IsRead,
        bool IsWrite,
        TypeKey? CandidateType,
        int Rank,
        EvidenceSet Evidence,
        SemanticExpression.Call? SretCall = null);

    private static (SemanticMethod Method, int Folded) RecoverTypedFrameLifetimeWebs(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize,
        bool passedByValueOnly)
    {
        var accesses = new List<FrameWebAccess>();
        var unspecializedEscapes = new List<(long Start, long End)>();
        var abi = lookup as IAbiLayoutClassifier;
        var localFrameLoadSites = new Dictionary<int, (int BlockId, int StmtIdx, long Offset, int Width)>();
        foreach (var preBlk in method.Blocks)
        {
            for (var preIdx = 0; preIdx < preBlk.Statements.Length; preIdx++)
            {
                if (preBlk.Statements[preIdx] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local lfTgt,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown", Arguments: var lfArgs } lfLoad
                    }
                    && definitions.ContainsKey(lfTgt.Id)
                    && lfArgs.Length is 1 or 2
                    && TryCanonicalFrameOffset(lfArgs, definitions, pointerSize, out var lfOff))
                {
                    var lfw = lfLoad.AccessWidth > 0
                        ? lfLoad.AccessWidth
                        : (lfLoad.Name == "load.compound" ? pointerSize * 2 : pointerSize);
                    localFrameLoadSites[lfTgt.Id] = (preBlk.Id, preIdx, lfOff, lfw);
                }
            }
        }

        void AddAccess(
            int blockId,
            int stmtIdx,
            long start,
            long size,
            bool isRead,
            bool isWrite,
            TypeKey? type,
            int rank,
            EvidenceSet ev,
            SemanticExpression.Call? sret = null)
        {
            if (size <= 0 || size > 4096)
            {
                return;
            }

            accesses.Add(new FrameWebAccess(accesses.Count, blockId, stmtIdx, start, size, isRead, isWrite, type, rank, ev, sret));
        }

        var explicitWriteRanges = new List<(long Start, long End)>();
        foreach (var scanBlk in method.Blocks)
        {
            foreach (var scanStmt in scanBlk.Statements)
            {
                if (scanStmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments: var swArgs } swStore
                    && UnifiedMemoryFacts.StoreBaseIndex(swStore) is { } swIdx
                    && swIdx >= 1 && swIdx < swArgs.Length
                    && TryCanonicalFrameOffset(swArgs[swIdx..], definitions, pointerSize, out var swOff))
                {
                    var swW = swStore.AccessWidth > 0 ? swStore.AccessWidth : (swIdx == 2 ? pointerSize * 2 : pointerSize);
                    explicitWriteRanges.Add((swOff, swOff + swW));
                }
                else if (TryExtractBlockFillOrCopy(scanStmt, out _, out var bDst, out _, out var bLen, out _)
                    && SymbolicAddressLattice.TryEvaluateConstantInt64(bLen, definitions, out var bBytes) && bBytes > 0
                    && TrySingleExprFrameOffset(bDst, definitions, pointerSize, out var bOff))
                {
                    explicitWriteRanges.Add((bOff, bOff + bBytes));
                }
            }
        }

        var uninitializedFpAccessIds = new HashSet<int>();

        foreach (var block in method.Blocks)
        {
            for (var idx = 0; idx < block.Statements.Length; idx++)
            {
                var stmt = block.Statements[idx];
                if (stmt is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.unknown" or "store.compound",
                        Arguments: var sArgs
                    } store
                    && UnifiedMemoryFacts.StoreBaseIndex(store) is { } addrStart
                    && addrStart >= 1
                    && addrStart < sArgs.Length
                    && TryCanonicalFrameOffset(sArgs[addrStart..], definitions, pointerSize, out var wOff))
                {
                    var val = sArgs[0];
                    var w = store.AccessWidth > 0
                        ? store.AccessWidth
                        : (addrStart == 2
                            ? pointerSize * 2
                            : (UnifiedMemoryFacts.FieldByteWidth(val.Type, lookup, context, pointerSize) ?? pointerSize));
                    TypeKey? vt = addrStart == 1
                        && !passedByValueOnly
                        && val.Type is TypeConstraint.ManagedValue { Type: var vKey }
                        && !BitSliceAlgebra.IsPrimitiveSystemValueType(vKey)
                        && lookup.UnboxedInstanceSize(vKey, context) == w
                            ? vKey
                            : null;
                    AddAccess(block.Id, idx, wOff, w, isRead: false, isWrite: true, vt, vt is not null ? 6 : 1, store.Evidence);
                }

                if (stmt is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var fpVt } },
                        Value: SemanticExpression.Unary { Operator: "from_pointer", Operand: var fpOp }
                    } fpAssign
                    && !passedByValueOnly
                    && !BitSliceAlgebra.IsPrimitiveSystemValueType(fpVt)
                    && lookup.IsValueType(fpVt, context) == true
                    && lookup.UnboxedInstanceSize(fpVt, context) is > 0 and var fpSz
                    && TrySingleExprFrameOffset(fpOp, definitions, pointerSize, out var fpOff))
                {
                    var hasExplicitWrite = explicitWriteRanges.Any(r => fpOff < r.End && r.Start < fpOff + fpSz);
                    if (!hasExplicitWrite)
                    {
                        uninitializedFpAccessIds.Add(accesses.Count);
                        AddAccess(block.Id, idx, fpOff, fpSz, isRead: false, isWrite: true, fpVt, 11, fpAssign.Evidence);
                    }
                    else
                    {
                        AddAccess(block.Id, idx, fpOff, fpSz, isRead: true, isWrite: false, fpVt, 11, fpAssign.Evidence);
                    }
                }

                if (TryExtractBlockFillOrCopy(stmt, out var isWebCopy, out var webDst, out var webSrcOrFill, out var webLen, out var webEv)
                    && SymbolicAddressLattice.TryEvaluateConstantInt64(webLen, definitions, out var webBytes)
                    && webBytes > 0)
                {
                    if (TrySingleExprFrameOffset(webDst, definitions, pointerSize, out var webDstOff))
                    {
                        TypeKey? dstCandVt = null;
                        if (isWebCopy
                            && TryResolveBlockCopyLvalue(webSrcOrFill, (int)webBytes, definitions, new Dictionary<int, ArrayByteCursor>(), lookup, context, pointerSize, webEv, out var srcLv)
                            && srcLv.Type is TypeConstraint.ManagedValue { Type: var sVt }
                            && lookup.UnboxedInstanceSize(sVt, context) == webBytes)
                        {
                            dstCandVt = sVt;
                        }

                        AddAccess(block.Id, idx, webDstOff, webBytes, isRead: false, isWrite: true, dstCandVt, dstCandVt is not null ? 10 : 2, webEv);
                    }

                    if (isWebCopy && TrySingleExprFrameOffset(webSrcOrFill, definitions, pointerSize, out var webSrcOff))
                    {
                        TypeKey? srcCandVt = null;
                        if (TryResolveBlockCopyLvalue(webDst, (int)webBytes, definitions, new Dictionary<int, ArrayByteCursor>(), lookup, context, pointerSize, webEv, out var dstLv)
                            && dstLv.Type is TypeConstraint.ManagedValue { Type: var dVt }
                            && lookup.UnboxedInstanceSize(dVt, context) == webBytes)
                        {
                            srcCandVt = dVt;
                        }

                        AddAccess(block.Id, idx, webSrcOff, webBytes, isRead: true, isWrite: false, srcCandVt, srcCandVt is not null ? 10 : 2, webEv);
                    }
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    switch (expr)
                    {
                        case SemanticExpression.Call call:
                        {
                            if (call.Method is { Name: "InitBlock" or "InitBlockUnaligned" or "CopyBlock" or "CopyBlockUnaligned" or "memset" or "memcpy" or "memmove" }
                                && call.Receiver is null
                                && call.Arguments.Length == 3
                                && SymbolicAddressLattice.TryEvaluateConstantInt64(call.Arguments[2], definitions, out var blkCallLen)
                                && blkCallLen > 0)
                            {
                                break;
                            }
                            if (!passedByValueOnly
                                && UnifiedMemoryFacts.IsResultBufferCall(call, lookup, context, out var sretBuf, out var sretVt, out var sretBytes)
                                && TrySingleExprFrameOffset(sretBuf, definitions, pointerSize, out var sretOff))
                            {
                                AddAccess(block.Id, idx, sretOff, sretBytes, isRead: false, isWrite: true, sretVt.Type, 12, call.Evidence, call);
                            }

                            if (!passedByValueOnly
                                && call.Receiver is { } recv
                                && call.Method is { DeclaringType: var declType }
                                && !BitSliceAlgebra.IsPrimitiveSystemValueType(declType)
                                && lookup.IsValueType(declType, context) == true
                                && lookup.UnboxedInstanceSize(declType, context) is > 0 and var thisBytes
                                && TrySingleExprFrameOffset(recv, definitions, pointerSize, out var thisOff))
                            {
                                var isCtor = call.Method.Value.Name == ".ctor";
                                AddAccess(block.Id, idx, thisOff, thisBytes, isRead: !isCtor, isWrite: true, declType, 10, call.Evidence);
                            }

                            if (!call.ParameterTypes.IsDefaultOrEmpty)
                            {
                                var limit = Math.Min(call.Arguments.Length, call.ParameterTypes.Length);
                                for (var a = 0; a < limit; a++)
                                {
                                    var pType = call.ParameterTypes[a];
                                    if (!passedByValueOnly
                                        && pType is TypeConstraint.ManagedByRef { Type: { } byRefKey, Direction: var brDir }
                                        && !BitSliceAlgebra.IsPrimitiveSystemValueType(byRefKey)
                                        && lookup.IsValueType(byRefKey, context) == true
                                        && lookup.UnboxedInstanceSize(byRefKey, context) is > 0 and var byRefBytes
                                        && TrySingleExprFrameOffset(call.Arguments[a], definitions, pointerSize, out var byRefOff))
                                    {
                                        AddAccess(
                                            block.Id,
                                            idx,
                                            byRefOff,
                                            byRefBytes,
                                            isRead: brDir != ByRefDirection.Out,
                                            isWrite: brDir != ByRefDirection.In,
                                            byRefKey,
                                            12,
                                            call.Evidence);
                                    }
                                    else if (pType is TypeConstraint.ManagedValue { Type: var byValKey }
                                        && !BitSliceAlgebra.IsPrimitiveSystemValueType(byValKey)
                                        && lookup.UnboxedInstanceSize(byValKey, context) is > 16 and var byValBytes
                                        && (abi is null || abi.Classify(pType) is { IsHomogeneousFloatingAggregate: false })
                                        && TrySingleExprFrameOffset(call.Arguments[a], definitions, pointerSize, out var byValOff))
                                    {
                                        AddAccess(block.Id, idx, byValOff, byValBytes, isRead: true, isWrite: false, byValKey, 8, call.Evidence);
                                    }
                                    else if (!passedByValueOnly
                                        && pType is TypeConstraint.ManagedValue { Type: var smallByValKey }
                                        && !BitSliceAlgebra.IsPrimitiveSystemValueType(smallByValKey)
                                        && lookup.UnboxedInstanceSize(smallByValKey, context) is > 0 and <= 16 and var smallByValBytes
                                        && call.Arguments[a] is SemanticExpression.Local smallArgLoc
                                        && localFrameLoadSites.TryGetValue(smallArgLoc.Id, out var lfSite)
                                        && smallByValBytes <= lfSite.Width)
                                    {
                                        AddAccess(lfSite.BlockId, lfSite.StmtIdx, lfSite.Offset, smallByValBytes, isRead: true, isWrite: false, smallByValKey, 8, call.Evidence);
                                    }
                                    else if (TrySingleExprFrameOffset(call.Arguments[a], definitions, pointerSize, out var unspecOff))
                                    {
                                        unspecializedEscapes.Add((unspecOff, unspecOff + 64));
                                    }
                                }
                            }
                            else
                            {
                                foreach (var cArg in call.Arguments)
                                {
                                    if (TrySingleExprFrameOffset(cArg, definitions, pointerSize, out var rawCallOff))
                                    {
                                        unspecializedEscapes.Add((rawCallOff, rawCallOff + 64));
                                    }
                                }
                            }

                            break;
                        }

                        case SemanticExpression.RuntimeIntrinsic
                        {
                            Name: var callIntrName,
                            Arguments: var callIntrArgs
                        } when callIntrName.StartsWith("call.", StringComparison.Ordinal):
                        {
                            if (callIntrName is "call.memset" or "call.memcpy" or "call.memmove"
                                && callIntrArgs.Length == 3
                                && SymbolicAddressLattice.TryEvaluateConstantInt64(callIntrArgs[2], definitions, out var blkIntrLen)
                                && blkIntrLen > 0)
                            {
                                break;
                            }

                            if (callIntrName == "call.unknown"
                                && callIntrArgs is [{ Type: TypeConstraint.ManagedValue { Type: var cuVt } } cuRecv, ..]
                                && lookup.IsValueType(cuVt, context) == true
                                && lookup.UnboxedInstanceSize(cuVt, context) is > 0 and var cuSz
                                && TrySingleExprFrameOffset(cuRecv, definitions, pointerSize, out var cuOff))
                            {
                                AddAccess(block.Id, idx, cuOff, cuSz, isRead: true, isWrite: true, cuVt, 9, expr.Evidence);
                                foreach (var otherCa in callIntrArgs.Skip(1))
                                {
                                    if (TrySingleExprFrameOffset(otherCa, definitions, pointerSize, out var ciOff2))
                                    {
                                        unspecializedEscapes.Add((ciOff2, ciOff2 + 64));
                                    }
                                }

                                break;
                            }

                            foreach (var ca in callIntrArgs)
                            {
                                if (TrySingleExprFrameOffset(ca, definitions, pointerSize, out var ciOff))
                                {
                                    unspecializedEscapes.Add((ciOff, ciOff + 64));
                                }
                            }

                            break;
                        }

                        case SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown" or "load.compound",
                            Arguments: var lArgs
                        } load when lArgs.Length is 1 or 2
                            && TryCanonicalFrameOffset(lArgs, definitions, pointerSize, out var lOff):
                        {
                            var lw = load.AccessWidth > 0
                                ? load.AccessWidth
                                : (UnifiedMemoryFacts.FieldByteWidth(load.Type, lookup, context, pointerSize)
                                    ?? (load.Name == "load.compound" ? pointerSize * 2 : pointerSize));
                            TypeKey? lVt = !passedByValueOnly && load.Type is TypeConstraint.ManagedValue { Type: var lk }
                                && !BitSliceAlgebra.IsPrimitiveSystemValueType(lk)
                                && lookup.UnboxedInstanceSize(lk, context) == lw
                                    ? lk
                                    : null;
                            AddAccess(block.Id, idx, lOff, lw, isRead: true, isWrite: false, lVt, lVt is not null ? 4 : 1, load.Evidence);
                            break;
                        }

                        case SemanticExpression.Unary
                        {
                            Operator: "from_pointer",
                            Operand: var fpSubOp,
                            Type: TypeConstraint.ManagedValue { Type: var fpSubVt }
                        } fpUnary when !passedByValueOnly
                            && !(stmt is SemanticStatement.Assign { Value: var topV } && ReferenceEquals(topV, fpUnary))
                            && !BitSliceAlgebra.IsPrimitiveSystemValueType(fpSubVt)
                            && lookup.IsValueType(fpSubVt, context) == true
                            && lookup.UnboxedInstanceSize(fpSubVt, context) is > 0 and var fpSubSz
                            && TrySingleExprFrameOffset(fpSubOp, definitions, pointerSize, out var fpSubOff):
                        {
                            AddAccess(block.Id, idx, fpSubOff, fpSubSz, isRead: true, isWrite: false, fpSubVt, 9, fpUnary.Evidence);
                            break;
                        }
                    }
                }
            }
        }

        if (accesses.Count == 0 || !accesses.Any(a => a.CandidateType is not null))
        {
            return (method, 0);
        }

        // 用并查集按真实 CFG + ExceptionSuccessors 到达关系合并重叠访问为独立 LifetimeWeb！
        var parent = Enumerable.Range(0, accesses.Count).ToArray();
        int Find(int x)
        {
            while (parent[x] != x)
            {
                parent[x] = parent[parent[x]];
                x = parent[x];
            }
            return x;
        }

        void Union(int a, int b)
        {
            var ra = Find(a);
            var rb = Find(b);
            if (ra != rb)
            {
                parent[rb] = ra;
            }
        }

        var cfg = SemanticCfg.Build(method);
        var byBlock = accesses.GroupBy(a => a.BlockId).ToDictionary(g => g.Key, g => g.OrderBy(a => a.StmtIndex).ToList());

        // 计算从每个写访问出发沿 CFG（含异常边）到达的重叠【读】访问（按字节子集做精确杀死差分，严禁两个无公共可达读者的独立写直接并网，彻底杜绝 Enumerator 24B 槽与 catch Exception 8B 槽串音！）
        static bool OverlapsLiveSet(List<(long Lo, long Hi)> live, long start, long size)
        {
            var end = start + size;
            for (var i = 0; i < live.Count; i++)
            {
                if (start < live[i].Hi && live[i].Lo < end)
                {
                    return true;
                }
            }

            return false;
        }

        static void SubtractFromLiveSet(List<(long Lo, long Hi)> live, long killStart, long killSize)
        {
            var killEnd = killStart + killSize;
            for (var i = live.Count - 1; i >= 0; i--)
            {
                var (lo, hi) = live[i];
                if (killEnd <= lo || hi <= killStart)
                {
                    continue;
                }

                if (killStart <= lo && hi <= killEnd)
                {
                    live.RemoveAt(i);
                }
                else if (killStart <= lo)
                {
                    live[i] = (killEnd, hi);
                }
                else if (hi <= killEnd)
                {
                    live[i] = (lo, killStart);
                }
                else
                {
                    live[i] = (lo, killStart);
                    live.Insert(i + 1, (killEnd, hi));
                }
            }
        }

        static bool MergeLiveInto(Dictionary<int, List<(long Lo, long Hi)>> entryLiveByBlock, int blockId, List<(long Lo, long Hi)> incoming)
        {
            if (incoming.Count == 0)
            {
                return false;
            }

            if (!entryLiveByBlock.TryGetValue(blockId, out var existing))
            {
                entryLiveByBlock[blockId] = [.. incoming];
                return true;
            }

            // 检查 incoming 中是否存在尚未被 existing 覆盖的字节子区间
            var uncovered = new List<(long Lo, long Hi)>(incoming);
            for (var i = 0; i < existing.Count && uncovered.Count > 0; i++)
            {
                SubtractFromLiveSet(uncovered, existing[i].Lo, existing[i].Hi - existing[i].Lo);
            }

            if (uncovered.Count == 0)
            {
                return false;
            }

            existing.AddRange(uncovered);
            return true;
        }

        // 预计算重叠字节区间连通分量（$O(A \log A)$）：任何 LifetimeWeb 必是单一字节区间连通分量的子集；
        // 不含任何 CandidateType 的连通分量永不可能在后续被选作结构体局部，直接跳过其 CFG 传播；
        // 同时为每个连通分量索引其全部读访问，若某次写访问的所有重叠读均位于同块后继指令，则无需跨块 BFS！
        var sortedByStart = accesses.OrderBy(a => a.Start).ThenByDescending(a => a.Start + a.Size).ToArray();
        var componentOfAccess = new int[accesses.Count];
        var componentHasTyped = new List<bool>();
        var componentReads = new List<List<FrameWebAccess>>();
        {
            var curComp = -1;
            var curMaxEnd = long.MinValue;
            foreach (var acc in sortedByStart)
            {
                var accEnd = acc.Start + acc.Size;
                if (curComp < 0 || acc.Start >= curMaxEnd)
                {
                    curComp = componentHasTyped.Count;
                    componentHasTyped.Add(false);
                    componentReads.Add([]);
                    curMaxEnd = accEnd;
                }
                else if (accEnd > curMaxEnd)
                {
                    curMaxEnd = accEnd;
                }

                componentOfAccess[acc.Id] = curComp;
                if (acc.CandidateType is not null)
                {
                    componentHasTyped[curComp] = true;
                }

                if (acc.IsRead)
                {
                    componentReads[curComp].Add(acc);
                }
            }
        }

        foreach (var write in accesses.Where(a => a.IsWrite))
        {
            var compId = componentOfAccess[write.Id];
            if (!componentHasTyped[compId])
            {
                continue;
            }

            var compReadList = componentReads[compId];
            var writeEnd = write.Start + write.Size;
            var hasAnyOverlappingRead = false;
            var hasCrossBlockOrLoopRead = false;
            for (var ri = 0; ri < compReadList.Count; ri++)
            {
                var r = compReadList[ri];
                if (r.Start >= writeEnd)
                {
                    break;
                }

                if (write.Start < r.Start + r.Size)
                {
                    hasAnyOverlappingRead = true;
                    if (r.BlockId != write.BlockId
                        || r.StmtIndex < write.StmtIndex
                        || (r.StmtIndex == write.StmtIndex && r.Id < write.Id))
                    {
                        hasCrossBlockOrLoopRead = true;
                        break;
                    }
                }
            }

            if (!hasAnyOverlappingRead)
            {
                continue;
            }

            DecompilerCancellation.Current.ThrowIfCancellationRequested();
            var ownLive = new List<(long Lo, long Hi)> { (write.Start, writeEnd) };
            var initialEntryLive = new List<(long Lo, long Hi)> { (write.Start, writeEnd) };

            // 同块后续访问
            if (byBlock.TryGetValue(write.BlockId, out var sameBlkList))
            {
                foreach (var other in sameBlkList)
                {
                    if (other.Id == write.Id || other.StmtIndex < write.StmtIndex)
                    {
                        continue;
                    }

                    if (other.StmtIndex == write.StmtIndex && other.Id < write.Id)
                    {
                        continue;
                    }

                    if (!OverlapsLiveSet(ownLive, other.Start, other.Size))
                    {
                        continue;
                    }

                    if (other.IsRead)
                    {
                        Union(write.Id, other.Id);
                    }

                    if (other.IsWrite && !other.IsRead && other.StmtIndex > write.StmtIndex)
                    {
                        SubtractFromLiveSet(ownLive, other.Start, other.Size);
                        if (ownLive.Count == 0)
                        {
                            break;
                        }
                    }
                }
            }

            if (!hasCrossBlockOrLoopRead)
            {
                continue;
            }

            var entryLiveByBlock = new Dictionary<int, List<(long Lo, long Hi)>>();
            var queue = new Queue<int>();

            if (ownLive.Count > 0)
            {
                foreach (var succ in cfg.SuccessorsOf(write.BlockId, includeExceptions: false))
                {
                    if (MergeLiveInto(entryLiveByBlock, succ, ownLive))
                    {
                        queue.Enqueue(succ);
                    }
                }
            }

            // 块内异常可能在本块后续覆盖写之前抛出，故异常后继接收整段初始写入 `[write.Start, write.End)`
            if (cfg.Blocks.TryGetValue(write.BlockId, out var wBlk) && !wBlk.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                foreach (var excSucc in wBlk.ExceptionSuccessors)
                {
                    if (MergeLiveInto(entryLiveByBlock, excSucc, initialEntryLive))
                    {
                        queue.Enqueue(excSucc);
                    }
                }
            }

            while (queue.TryDequeue(out var blkId))
            {
                var blkLive = new List<(long Lo, long Hi)>(entryLiveByBlock[blkId]);
                var preExceptionLive = new List<(long Lo, long Hi)>(blkLive);

                if (byBlock.TryGetValue(blkId, out var blkAccesses))
                {
                    foreach (var other in blkAccesses)
                    {
                        if (!OverlapsLiveSet(blkLive, other.Start, other.Size))
                        {
                            continue;
                        }

                        if (other.IsRead)
                        {
                            Union(write.Id, other.Id);
                        }

                        if (other.IsWrite && !other.IsRead)
                        {
                            SubtractFromLiveSet(blkLive, other.Start, other.Size);
                            if (blkLive.Count == 0)
                            {
                                break;
                            }
                        }
                    }
                }

                if (blkLive.Count > 0)
                {
                    foreach (var nextSucc in cfg.SuccessorsOf(blkId, includeExceptions: false))
                    {
                        if (MergeLiveInto(entryLiveByBlock, nextSucc, blkLive))
                        {
                            queue.Enqueue(nextSucc);
                        }
                    }
                }

                if (preExceptionLive.Count > 0
                    && cfg.Blocks.TryGetValue(blkId, out var curBlk)
                    && !curBlk.ExceptionSuccessors.IsDefaultOrEmpty)
                {
                    foreach (var excSucc in curBlk.ExceptionSuccessors)
                    {
                        if (MergeLiveInto(entryLiveByBlock, excSucc, preExceptionLive))
                        {
                            queue.Enqueue(excSucc);
                        }
                    }
                }
            }
        }

        // 对每个连通生命周期网判定是否存在唯一、无冲突的值类型槽 (SlotStart, SlotSize, StructType)
        var webs = accesses.GroupBy(a => Find(a.Id)).ToList();
        var nextLocal = NextFreshLocalId(method);
        var chosenByAccess = new Dictionary<int, (long Start, long Size, TypeKey Type, SemanticExpression.Local Local)>();
        var sretRewrites = new Dictionary<SemanticExpression.Call, SemanticExpression.Local>(ReferenceEqualityComparer.Instance);

        foreach (var web in webs)
        {
            var typed = web.Where(a => a.CandidateType is not null).OrderByDescending(a => a.Rank).ToList();
            if (typed.Count == 0)
            {
                continue;
            }

            var best = typed[0];
            var slotType = best.CandidateType!.Value;
            var slotStart = best.Start;
            var slotSize = best.Size;

            // 校验同一生命周期网内所有类型化证据在同一结构体定义上无冲突，且无越出 [slotStart, slotStart + slotSize) 的半跨访问
            // （允许 `ldr q` 宽读越过结构体末尾未被引用的 16B 栈对齐填充字节，如 12B `Vector3` 或 32B `RayHitData` 末尾 [20..36) 宽读）
            var webIds = web.Select(w => w.Id).ToHashSet();
            var alignedEnd = slotStart + ((slotSize + 15) & ~15);
            var conflict = false;
            foreach (var item in web)
            {
                var allowTrailingReadPadding = item.IsRead
                    && !item.IsWrite
                    && item.CandidateType is null
                    && item.Start >= slotStart
                    && item.Start < slotStart + slotSize
                    && item.Start + item.Size <= Math.Max(alignedEnd, slotStart + slotSize + 8)
                    && !accesses.Any(other => !webIds.Contains(other.Id)
                        && other.Start < item.Start + item.Size
                        && Math.Max(item.Start, slotStart + slotSize) < other.Start + other.Size);
                if (item.Start < slotStart || (item.Start + item.Size > slotStart + slotSize && !allowTrailingReadPadding))
                {
                    conflict = true;
                    break;
                }

                if (item.CandidateType is { } otherType
                    && item.Start == slotStart
                    && item.Size == slotSize
                    && !AccessPathFacts.SameType(otherType, slotType)
                    && !(best.Rank >= 10 && item.Rank <= 6 && lookup.UnboxedInstanceSize(otherType, context) == slotSize))
                {
                    conflict = true;
                    break;
                }
            }

            if (conflict || unspecializedEscapes.Any(e => slotStart < e.End && e.Start < slotStart + slotSize))
            {
                continue;
            }

            // 生命周期网必须至少包含一处非读初始化写入（如 sret、`out` 形参、构造函数 `.ctor` 或 `store.*`），绝不将仅有读/`ref` 的半截残网提升为“未定义局部值”！
            if (!web.Any(a => a.IsWrite))
            {
                continue;
            }

            var localConstraint = new TypeConstraint.ManagedValue(slotType, UnifiedMemoryFacts.TagFrameVariable(best.Evidence));
            var slotLocal = new SemanticExpression.Local(nextLocal++, null, localConstraint, localConstraint.Evidence);
            foreach (var item in web)
            {
                chosenByAccess[item.Id] = (slotStart, slotSize, slotType, slotLocal);
                if (item.SretCall is not null && item.Start == slotStart && item.Size == slotSize)
                {
                    sretRewrites[item.SretCall] = slotLocal;
                }
            }
        }

        if (chosenByAccess.Count == 0)
        {
            return (method, 0);
        }

        // 按 (BlockId, StmtIndex) 重写所有属于已恢复生命周期网的 sret 调用、byref/this/按值实参、帧读写
        var accessLookup = accesses
            .Where(a => chosenByAccess.ContainsKey(a.Id))
            .GroupBy(a => (a.BlockId, a.StmtIndex))
            .ToDictionary(g => g.Key, g => g.Select(a => chosenByAccess[a.Id]).DistinctBy(x => x.Local.Id).ToList());

        var folded = 0;
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            var output = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length + 2);
            var blockChanged = false;

            for (var idx = 0; idx < block.Statements.Length; idx++)
            {
                var stmt = block.Statements[idx];
                if (!accessLookup.TryGetValue((block.Id, idx), out var activeSlots))
                {
                    output.Add(stmt);
                    continue;
                }

                (long Start, long Size, TypeKey Type, SemanticExpression.Local Local)? MatchSlot(long off, long width)
                {
                    foreach (var s in activeSlots)
                    {
                        if (off >= s.Start && off + width <= s.Start + s.Size)
                        {
                            return s;
                        }
                    }
                    return null;
                }

                // 1) sret 调用语句：`Expression(call[sret: sp+off])` / `Assign(carrier, call[sret: sp+off])` -> `slotLocal = call[sret: null]`
                if (stmt is SemanticStatement.Expression { Value: SemanticExpression.Call exprCall }
                    && sretRewrites.TryGetValue(exprCall, out var sretLocal))
                {
                    var cleanedCall = exprCall with { StructureReturn = null, Type = sretLocal.Type };
                    output.Add(new SemanticStatement.Assign(sretLocal, cleanedCall, stmt.Evidence));
                    folded++;
                    blockChanged = true;
                    continue;
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local sretCarrier, Value: SemanticExpression.Call assignCall }
                    && sretRewrites.TryGetValue(assignCall, out var assignSretLocal))
                {
                    var cleanedCall = assignCall with { StructureReturn = null, Type = assignSretLocal.Type };
                    output.Add(new SemanticStatement.Assign(assignSretLocal, cleanedCall, stmt.Evidence));
                    if (sretCarrier.Id != assignSretLocal.Id)
                    {
                        output.Add(new SemanticStatement.Assign(sretCarrier, assignSretLocal, stmt.Evidence));
                    }

                    folded++;
                    blockChanged = true;
                    continue;
                }

                // 2) 帧存储：`store.unknown(val, sp+off)` -> 整颗 `slot = val` 或槽内偏移 `store.unknown(val, slot, relOff)`
                if (stmt is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.unknown" or "store.compound",
                        Arguments: var sArgs
                    } store
                    && UnifiedMemoryFacts.StoreBaseIndex(store) is { } aIdx
                    && aIdx >= 1
                    && aIdx < sArgs.Length
                    && TryCanonicalFrameOffset(sArgs[aIdx..], definitions, pointerSize, out var wOff))
                {
                    var w = store.AccessWidth > 0
                        ? store.AccessWidth
                        : (aIdx == 2
                            ? pointerSize * 2
                            : (UnifiedMemoryFacts.FieldByteWidth(sArgs[0].Type, lookup, context, pointerSize) ?? pointerSize));
                    if (MatchSlot(wOff, w) is { } matched)
                    {
                        var rel = wOff - matched.Start;
                        if (aIdx == 2 && rel == 0 && w == matched.Size
                            && UnifiedMemoryFacts.IsZeroOrDefaultExpression(sArgs[0])
                            && UnifiedMemoryFacts.IsZeroOrDefaultExpression(sArgs[1]))
                        {
                            output.Add(new SemanticStatement.Assign(
                                matched.Local,
                                UnifiedMemoryFacts.BuildZeroOrDefaultForType(matched.Local.Type, lookup, context, store.Evidence),
                                store.Evidence));
                            folded++;
                            blockChanged = true;
                            continue;
                        }

                        if (store.Name == "store.compound"
                            && aIdx == 2
                            && rel == 0
                            && w == matched.Size
                            && matched.Size is 16 or 32)
                        {
                            var laneW = (int)(matched.Size / 2);
                            var l0 = sArgs[0] is SemanticExpression.Local loc0 && definitions.TryGetValue(loc0.Id, out var d0) ? d0 : sArgs[0];
                            var l1 = sArgs[1] is SemanticExpression.Local loc1 && definitions.TryGetValue(loc1.Id, out var d1) ? d1 : sArgs[1];
                            if (l0 is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown", Arguments: var la0 } ld0
                                && l1 is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown", Arguments: var la1 } ld1
                                && la0.Length is 1 or 2
                                && la1.Length is 1 or 2
                                && (ld0.AccessWidth == 0 || ld0.AccessWidth == laneW)
                                && (ld1.AccessWidth == 0 || ld1.AccessWidth == laneW)
                                && SemanticDefinitions.StructurallyEqual(la0[0], la1[0]))
                            {
                                var off0 = 0L;
                                var off1 = 0L;
                                if ((la0.Length == 1 || SymbolicAddressLattice.TryEvaluateConstantInt64(la0[1], definitions, out off0))
                                    && (la1.Length == 1 || SymbolicAddressLattice.TryEvaluateConstantInt64(la1[1], definitions, out off1))
                                    && off1 == off0 + laneW)
                                {
                                    var offConst = new SemanticExpression.Constant(off0, new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, store.Evidence), store.Evidence);
                                    var mergedLoad = new SemanticExpression.RuntimeIntrinsic(
                                        "load.unknown",
                                        [la0[0], offConst],
                                        matched.Local.Type,
                                        store.Evidence)
                                    {
                                        AccessWidth = (int)matched.Size
                                    };
                                    output.Add(new SemanticStatement.Assign(matched.Local, mergedLoad, store.Evidence));
                                    folded++;
                                    blockChanged = true;
                                    continue;
                                }
                            }
                        }

                        if (store.Name is "store.unknown" or "store.compound" && aIdx == 1 && rel == 0 && w == matched.Size)
                        {
                            var rhs = UnifiedMemoryFacts.IsZeroOrDefaultExpression(sArgs[0])
                                ? UnifiedMemoryFacts.BuildZeroOrDefaultForType(matched.Local.Type, lookup, context, store.Evidence)
                                : sArgs[0];
                            if (!AccessPathTyping.Fits(rhs.Type, matched.Local.Type, pointerSize)
                                && rhs.Type is TypeConstraint.ManagedValue { Type: var rhsVt }
                                && lookup.ValueTypeInstanceFields(rhsVt, context) is [{ Key: var soleKey, Offset: 0, Type: TypeConstraint.ManagedValue { Type: var soleVt } }]
                                && AccessPathFacts.SameType(soleVt, matched.Type))
                            {
                                rhs = new SemanticExpression.Field(soleKey, rhs, false, matched.Local.Type, store.Evidence);
                            }

                            if (AccessPathTyping.Fits(rhs.Type, matched.Local.Type, pointerSize))
                            {
                                output.Add(new SemanticStatement.Assign(matched.Local, rhs, store.Evidence));
                                folded++;
                                blockChanged = true;
                                continue;
                            }
                        }

                        var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, store.Evidence);
                        var newArgs = sArgs[..aIdx].Add(matched.Local).Add(new SemanticExpression.Constant(rel, i64, store.Evidence));
                        output.Add(store with { Arguments = newArgs });
                        folded++;
                        blockChanged = true;
                        continue;
                    }
                }

                if (stmt is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var fpRewriteVt } } fpTargetLoc,
                        Value: SemanticExpression.Unary { Operator: "from_pointer", Operand: var fpRewriteOp }
                    }
                    && lookup.UnboxedInstanceSize(fpRewriteVt, context) is > 0 and var fpRewriteSz
                    && TrySingleExprFrameOffset(fpRewriteOp, definitions, pointerSize, out var fpRewriteOff)
                    && MatchSlot(fpRewriteOff, fpRewriteSz) is { } fpMatched
                    && fpRewriteOff == fpMatched.Start)
                {
                    var isUninitAlloc = accesses.Any(a => a.BlockId == block.Id && a.StmtIndex == idx && uninitializedFpAccessIds.Contains(a.Id));
                    if (isUninitAlloc)
                    {
                        output.Add(new SemanticStatement.Assign(
                            fpMatched.Local,
                            UnifiedMemoryFacts.BuildZeroOrDefaultForType(fpMatched.Local.Type, lookup, context, stmt.Evidence),
                            stmt.Evidence));
                    }

                    if (fpTargetLoc.Id != fpMatched.Local.Id)
                    {
                        output.Add(new SemanticStatement.Assign(fpTargetLoc, fpMatched.Local, stmt.Evidence));
                    }

                    folded++;
                    blockChanged = true;
                    continue;
                }

                if (TryExtractBlockFillOrCopy(stmt, out var rwIsCopy, out var rwDst, out var rwSrcOrFill, out var rwLen, out _)
                    && SymbolicAddressLattice.TryEvaluateConstantInt64(rwLen, definitions, out var rwBytes)
                    && rwBytes > 0)
                {
                    long rwDstOff = 0;
                    long rwSrcOff = 0;
                    var rwDstSlot = TrySingleExprFrameOffset(rwDst, definitions, pointerSize, out rwDstOff)
                        ? MatchSlot(rwDstOff, rwBytes)
                        : null;
                    var rwSrcSlot = rwIsCopy && TrySingleExprFrameOffset(rwSrcOrFill, definitions, pointerSize, out rwSrcOff)
                        ? MatchSlot(rwSrcOff, rwBytes)
                        : null;

                    if (rwDstSlot is { } dSlot && rwDstOff == dSlot.Start && rwBytes == dSlot.Size)
                    {
                        var isZero = (!rwIsCopy && SymbolicAddressLattice.TryEvaluateConstantInt64(rwSrcOrFill, definitions, out var zf) && zf == 0)
                            || (rwIsCopy && UnifiedMemoryFacts.IsZeroOrDefaultExpression(JointAnalysisState.PeelAddressCasts(rwSrcOrFill)));
                        if (isZero)
                        {
                            output.Add(new SemanticStatement.Assign(
                                dSlot.Local,
                                UnifiedMemoryFacts.BuildZeroOrDefaultForType(dSlot.Local.Type, lookup, context, stmt.Evidence),
                                stmt.Evidence));
                            folded++;
                            blockChanged = true;
                            continue;
                        }
                    }

                    if ((rwDstSlot is { } ds && rwDstOff == ds.Start) || (rwSrcSlot is { } ss && rwSrcOff == ss.Start))
                    {
                        var nextDst = rwDstSlot is { } ds2 && rwDstOff == ds2.Start ? (SemanticExpression)ds2.Local : rwDst;
                        var nextSrc = rwSrcSlot is { } ss2 && rwSrcOff == ss2.Start ? (SemanticExpression)ss2.Local : rwSrcOrFill;
                        if (stmt is SemanticStatement.Expression { Value: SemanticExpression.Call blkCall } exprCallStmt)
                        {
                            output.Add(exprCallStmt with { Value = blkCall with { Arguments = [nextDst, nextSrc, rwLen] } });
                            folded++;
                            blockChanged = true;
                            continue;
                        }

                        if (stmt is SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic blkIntr } exprIntrStmt)
                        {
                            output.Add(exprIntrStmt with { Value = blkIntr with { Arguments = [nextDst, nextSrc, rwLen] } });
                            folded++;
                            blockChanged = true;
                            continue;
                        }
                    }
                }

                // 3) 表达式内帧加载与调用实参/接收者取址改写
                var before = folded;
                var rewrittenStmt = SemanticExpressionRewrite.Statement(stmt, expr =>
                {
                    if (expr is SemanticExpression.Call c)
                    {
                        var nextRecv = c.Receiver;
                        var callChanged = false;
                        if (nextRecv is not null
                            && c.Method is { DeclaringType: var dType }
                            && lookup.IsValueType(dType, context) == true
                            && lookup.UnboxedInstanceSize(dType, context) is > 0 and var dSize
                            && TrySingleExprFrameOffset(nextRecv, definitions, pointerSize, out var rOff)
                            && MatchSlot(rOff, dSize) is { } rSlot
                            && rOff == rSlot.Start)
                        {
                            nextRecv = rSlot.Local;
                            callChanged = true;
                        }

                        var nextArgs = c.Arguments;
                        if (!c.ParameterTypes.IsDefaultOrEmpty)
                        {
                            var lim = Math.Min(nextArgs.Length, c.ParameterTypes.Length);
                            for (var a = 0; a < lim; a++)
                            {
                                if (c.ParameterTypes[a] is TypeConstraint.ManagedByRef { Type: { } brType }
                                    && lookup.UnboxedInstanceSize(brType, context) is > 0 and var brSize
                                    && TrySingleExprFrameOffset(nextArgs[a], definitions, pointerSize, out var aOff)
                                    && MatchSlot(aOff, brSize) is { } aSlot
                                    && aOff == aSlot.Start)
                                {
                                    nextArgs = nextArgs.SetItem(a, aSlot.Local);
                                    callChanged = true;
                                }
                                else if (c.ParameterTypes[a] is TypeConstraint.ManagedValue { Type: var bvType }
                                    && lookup.UnboxedInstanceSize(bvType, context) is > 16 and var bvSize
                                    && TrySingleExprFrameOffset(nextArgs[a], definitions, pointerSize, out var bvOff)
                                    && MatchSlot(bvOff, bvSize) is { } bvSlot
                                    && bvOff == bvSlot.Start)
                                {
                                    nextArgs = nextArgs.SetItem(a, bvSlot.Local);
                                    callChanged = true;
                                }
                            }
                        }

                        if (callChanged)
                        {
                            folded++;
                            return c with { Receiver = nextRecv, Arguments = nextArgs };
                        }
                    }

                    if (expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown" or "load.compound",
                            Arguments: var lArgs
                        } load
                        && lArgs.Length is 1 or 2
                        && TryCanonicalFrameOffset(lArgs, definitions, pointerSize, out var lOff))
                    {
                        var lw = load.AccessWidth > 0
                            ? load.AccessWidth
                            : (UnifiedMemoryFacts.FieldByteWidth(load.Type, lookup, context, pointerSize)
                                ?? (load.Name == "load.compound" ? pointerSize * 2 : pointerSize));
                        var matchedReadSlot = MatchSlot(lOff, lw)
                            ?? (load.Name == "load.compound"
                                ? activeSlots.FirstOrDefault(s =>
                                    s.Local is not null
                                    && lOff >= s.Start
                                    && lOff < s.Start + s.Size
                                    && lOff + lw <= Math.Max(s.Start + ((s.Size + 15) & ~15), s.Start + s.Size + 8))
                                : default);
                        if (matchedReadSlot.Local is not null)
                        {
                            var lSlot = matchedReadSlot;
                            var rel = lOff - lSlot.Start;
                            if (rel == 0
                                && (lw == lSlot.Size || (load.Name == "load.compound" && lw >= lSlot.Size && load.Type is TypeConstraint.Unknown))
                                && (load.Type is TypeConstraint.Unknown || AccessPathTyping.Fits(lSlot.Local.Type, load.Type, pointerSize)))
                            {
                                folded++;
                                return lSlot.Local;
                            }

                            var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, load.Evidence);
                            folded++;
                            return load with { Arguments = [lSlot.Local, new SemanticExpression.Constant(rel, i64, load.Evidence)] };
                        }
                    }

                    if (expr is SemanticExpression.Unary
                        {
                            Operator: "from_pointer",
                            Operand: var fpExprOp,
                            Type: TypeConstraint.ManagedValue { Type: var fpExprVt }
                        }
                        && lookup.UnboxedInstanceSize(fpExprVt, context) is > 0 and var fpExprSz
                        && TrySingleExprFrameOffset(fpExprOp, definitions, pointerSize, out var fpExprOff)
                        && MatchSlot(fpExprOff, fpExprSz) is { } fpExprSlot
                        && fpExprOff == fpExprSlot.Start
                        && AccessPathFacts.SameType(fpExprVt, fpExprSlot.Type))
                    {
                        folded++;
                        return fpExprSlot.Local;
                    }

                    return expr;
                });

                if (folded != before || !ReferenceEquals(rewrittenStmt, stmt))
                {
                    blockChanged = true;
                }

                output.Add(rewrittenStmt);
            }

            if (blockChanged)
            {
                rewrittenBlocks[block.Id] = block with { Statements = output.ToImmutable() };
            }
        }

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewrittenBlocks), folded);
    }

    private static bool HasRemainingFrameBlockCopy(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize)
    {
        foreach (var blk in method.Blocks)
        {
            foreach (var st in blk.Statements)
            {
                if (TryExtractBlockFillOrCopy(st, out var isCpy, out var dst, out var src, out var len, out _)
                    && isCpy
                    && SymbolicAddressLattice.TryEvaluateConstantInt64(len, definitions, out var bytes) && bytes > 0
                    && (TrySingleExprFrameOffset(dst, definitions, pointerSize, out _)
                        || TrySingleExprFrameOffset(src, definitions, pointerSize, out _)))
                {
                    return true;
                }
            }
        }

        return false;
    }
}
