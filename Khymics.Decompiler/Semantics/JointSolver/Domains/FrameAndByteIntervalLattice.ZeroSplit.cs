using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

public static partial class FrameAndByteIntervalLattice
{
    /// <summary>
    /// 在规范栈帧槽标量提升前，对宽零存储（如 <c>str xzr, [sp, #112]</c> 覆盖两个 4B <c>int</c>/<c>float</c> 槽，
    /// 或 <c>stp xzr, xzr, [sp, #32]</c> 覆盖两个 8B 引用槽）及打包双 32 位 <c>insert.compound_part</c> 64 位栈写做等价子区间切分，
    /// 严守字节守恒，使被交叠的相邻独立栈槽均可干净提升为独立类型化局部。
    /// </summary>
    private static SemanticMethod SplitWideZeroAndPackedPairFrameStores(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize,
        ref int folded)
    {
        // 0) 拆分覆盖两个 4B 子槽的 8B 打包双浮点栈帧读取（如 `double num5 = load.unknown<double>(sp, 112); x = (float)num5; y = load.compound_part(num5, 1)`）
        method = SplitPackedPairFrameLoads(method, definitions, pointerSize, ref folded);
        definitions = BuildEffectiveFrameDefinitions(method, SemanticDefinitions.Collect(method), pointerSize);
        var allZeroLocals = CollectAllDefsZeroLocals(method);

        bool IsZeroOrZeroLocal(SemanticExpression expr) =>
            UnifiedMemoryFacts.IsZeroOrDefaultExpression(expr)
            || (expr is SemanticExpression.Local zLoc && allZeroLocals.Contains(zLoc.Id));

        var nonZeroSubSlots = new HashSet<(long Offset, int Width)>();
        foreach (var blk in method.Blocks)
        {
            foreach (var st in blk.Statements)
            {
                if (st is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: var sArgs } store
                    && sArgs.Length is 2 or 3
                    && !IsZeroOrZeroLocal(sArgs[0])
                    && TryCanonicalFrameOffset(sArgs[1..], definitions, pointerSize, out var wOff))
                {
                    var sw = store.AccessWidth > 0
                        ? store.AccessWidth
                        : (UnifiedMemoryFacts.Width(sArgs[0].Type, pointerSize) ?? pointerSize);
                    if (sw is 1 or 2 or 4 or 8)
                    {
                        nonZeroSubSlots.Add((wOff, sw));
                    }
                }
                else if (st is SemanticStatement.StoreIntrinsic { Name: "store.compound", Arguments: var pairArgs, AccessWidth: 8 } pairStore
                    && UnifiedMemoryFacts.StoreBaseIndex(pairStore) == 2
                    && pairArgs.Length is 3 or 4
                    && (!IsZeroOrZeroLocal(pairArgs[0]) || !IsZeroOrZeroLocal(pairArgs[1]))
                    && TryCanonicalFrameOffset(pairArgs[2..], definitions, pointerSize, out var pairOff))
                {
                    nonZeroSubSlots.Add((pairOff, 4));
                    nonZeroSubSlots.Add((pairOff + 4, 4));
                }

                foreach (var expr in SemanticExpressionWalk.All(st))
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: var lArgs } load
                        && lArgs.Length is 1 or 2
                        && TryCanonicalFrameOffset(lArgs, definitions, pointerSize, out var lOff))
                    {
                        var lw = load.AccessWidth > 0
                            ? load.AccessWidth
                            : (UnifiedMemoryFacts.Width(load.Type, pointerSize) ?? pointerSize);
                        if (lw is 1 or 2 or 4 or 8)
                        {
                            nonZeroSubSlots.Add((lOff, lw));
                        }
                    }
                    else if (expr is SemanticExpression.Call { Receiver: { } primRecv, Method.DeclaringType: var primDecl }
                        && BitSliceAlgebra.IsPrimitiveSystemValueType(primDecl)
                        && UnifiedMemoryFacts.Width(new TypeConstraint.ManagedValue(primDecl, EvidenceSet.Empty), pointerSize) is (1 or 2 or 4 or 8) and var primW
                        && TrySingleExprFrameOffset(primRecv, definitions, pointerSize, out var primOff))
                    {
                        nonZeroSubSlots.Add((primOff, primW));
                    }
                }
            }
        }

        var splitCount = 0;
        var outBlocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var blk in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? builder = null;
            for (var i = 0; i < blk.Statements.Length; i++)
            {
                var st = blk.Statements[i];
                if (st is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: var sArgs } store
                    && sArgs.Length is 2 or 3
                    && TryCanonicalFrameOffset(sArgs[1..], definitions, pointerSize, out var wOff))
                {
                    var sw = store.AccessWidth > 0
                        ? store.AccessWidth
                        : (UnifiedMemoryFacts.Width(sArgs[0].Type, pointerSize) ?? pointerSize);
                    var rawDisp = sArgs.Length == 3 && SymbolicAddressLattice.TryEvaluateConstantInt64(sArgs[2], definitions, out var rd)
                        ? rd
                        : 0L;
                    var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, store.Evidence);

                    // 1) Packed `insert.compound_part(insert.compound_part(0, 0, lo32), 1, hi32)` 8B store -> two 4B scalar stores
                    if (sw == 8 && TryUnpackTwo32BitLanes(sArgs[0], definitions, out var lo32, out var hi32))
                    {
                        builder ??= CreatePrefix(blk, i);
                        builder.Add(new SemanticStatement.StoreIntrinsic(
                            "store.unknown",
                            [lo32, sArgs[1], new SemanticExpression.Constant(rawDisp, i64, store.Evidence)],
                            store.Evidence)
                        {
                            AccessWidth = 4,
                            ValueCount = 1
                        });
                        builder.Add(new SemanticStatement.StoreIntrinsic(
                            "store.unknown",
                            [hi32, sArgs[1], new SemanticExpression.Constant(rawDisp + 4, i64, store.Evidence)],
                            store.Evidence)
                        {
                            AccessWidth = 4,
                            ValueCount = 1
                        });
                        splitCount++;
                        continue;
                    }

                    // 2) Wide zero-store (`sw` in {2, 4, 8, 16, 32}) overlapping narrower non-zero sub-slot accesses
                    if (sw is 2 or 4 or 8 or 16 or 32
                        && IsZeroOrZeroLocal(sArgs[0])
                        && nonZeroSubSlots.Any(sub => sub.Width < sw && sub.Offset >= wOff && sub.Offset + sub.Width <= wOff + sw)
                        && PartitionZeroRange(wOff, sw, nonZeroSubSlots) is { Count: > 1 } parts)
                    {
                        builder ??= CreatePrefix(blk, i);
                        foreach (var (partOff, partW) in parts)
                        {
                            var zType = new TypeConstraint.Integer(partW * 8, Signedness.Signed, store.Evidence);
                            var zVal = partW <= 4
                                ? new SemanticExpression.Constant(0, zType, store.Evidence)
                                : new SemanticExpression.Constant(0L, zType, store.Evidence);
                            builder.Add(new SemanticStatement.StoreIntrinsic(
                                "store.unknown",
                                [zVal, sArgs[1], new SemanticExpression.Constant(rawDisp + (partOff - wOff), i64, store.Evidence)],
                                store.Evidence)
                            {
                                AccessWidth = partW,
                                ValueCount = 1
                            });
                        }

                        splitCount++;
                        continue;
                    }
                }
                else if (st is SemanticStatement.StoreIntrinsic { Name: "store.compound", Arguments: var cArgs } cStore
                    && UnifiedMemoryFacts.StoreBaseIndex(cStore) is { } cBaseIdx
                    && cBaseIdx is 1 or 2
                    && cArgs.Length - cBaseIdx is 1 or 2
                    && TryCanonicalFrameOffset(cArgs[cBaseIdx..], definitions, pointerSize, out var cOff))
                {
                    var cw = cStore.AccessWidth > 0
                        ? cStore.AccessWidth
                        : (cBaseIdx == 2 && cStore.Evidence.Items.Any(e => e.RuleId.Contains("abi.pair-stride=4", StringComparison.Ordinal))
                            ? 8
                            : pointerSize * 2);
                    var rawDisp = cArgs.Length == cBaseIdx + 2 && SymbolicAddressLattice.TryEvaluateConstantInt64(cArgs[cBaseIdx + 1], definitions, out var crd)
                        ? crd
                        : 0L;
                    var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, cStore.Evidence);

                    if (cArgs.Take(cBaseIdx).All(IsZeroOrZeroLocal)
                        && cw is 8 or 16 or 32
                        && nonZeroSubSlots.Any(sub => sub.Width < cw && sub.Offset >= cOff && sub.Offset + sub.Width <= cOff + cw)
                        && PartitionZeroRange(cOff, cw, nonZeroSubSlots) is { Count: > 1 } cParts)
                    {
                        builder ??= CreatePrefix(blk, i);
                        foreach (var (partOff, partW) in cParts)
                        {
                            var zType = new TypeConstraint.Integer(partW * 8, Signedness.Signed, cStore.Evidence);
                            var zVal = partW <= 4
                                ? new SemanticExpression.Constant(0, zType, cStore.Evidence)
                                : new SemanticExpression.Constant(0L, zType, cStore.Evidence);
                            builder.Add(new SemanticStatement.StoreIntrinsic(
                                "store.unknown",
                                [zVal, cArgs[cBaseIdx], new SemanticExpression.Constant(rawDisp + (partOff - cOff), i64, cStore.Evidence)],
                                cStore.Evidence)
                            {
                                AccessWidth = partW,
                                ValueCount = 1
                            });
                        }

                        splitCount++;
                        continue;
                    }

                    // 8B 双 32 位寄存器对栈写 `stp wA, wB` (`AccessWidth == 8`, `cBaseIdx == 2`)：拆为两条独立 4B `store.unknown` 并保留 32 位截断，绝不冒充 8B UInt64！
                    if (cBaseIdx == 2 && cw == 8)
                    {
                        static SemanticExpression NarrowLane32(SemanticExpression lane, EvidenceSet ev)
                        {
                            if (lane is SemanticExpression.Constant lc && SemanticConstants.TryInt64(lc, out var lcv))
                            {
                                var sign = lc.Type is TypeConstraint.Integer { Signedness: var ls } ? ls : Signedness.Signed;
                                return new SemanticExpression.Constant(unchecked((int)lcv), new TypeConstraint.Integer(32, sign, ev, IsZeroLiteral: unchecked((int)lcv) == 0), ev);
                            }

                            if (lane.Type is TypeConstraint.Integer { Width: > 32, Signedness: var s })
                            {
                                return new SemanticExpression.Unary("truncate", lane, new TypeConstraint.Integer(32, s, ev), ev);
                            }

                            return lane;
                        }

                        builder ??= CreatePrefix(blk, i);
                        builder.Add(new SemanticStatement.StoreIntrinsic(
                            "store.unknown",
                            [NarrowLane32(cArgs[0], cStore.Evidence), cArgs[2], new SemanticExpression.Constant(rawDisp, i64, cStore.Evidence)],
                            cStore.Evidence)
                        {
                            AccessWidth = 4,
                            ValueCount = 1
                        });
                        builder.Add(new SemanticStatement.StoreIntrinsic(
                            "store.unknown",
                            [NarrowLane32(cArgs[1], cStore.Evidence), cArgs[2], new SemanticExpression.Constant(rawDisp + 4, i64, cStore.Evidence)],
                            cStore.Evidence)
                        {
                            AccessWidth = 4,
                            ValueCount = 1
                        });
                        splitCount++;
                        continue;
                    }
                }

                builder?.Add(st);
            }

            outBlocks.Add(builder is null ? blk : blk with { Statements = builder.ToImmutable() });
        }

        if (splitCount == 0)
        {
            return method;
        }

        folded += splitCount;
        return SemanticReachability.WithBlocks(method, outBlocks);

        static ImmutableArray<SemanticStatement>.Builder CreatePrefix(SemanticBlock b, int upto)
        {
            var res = ImmutableArray.CreateBuilder<SemanticStatement>(b.Statements.Length + 4);
            res.AddRange(b.Statements.Take(upto));
            return res;
        }

        static List<(long Offset, int Width)> PartitionZeroRange(long start, int totalWidth, HashSet<(long Offset, int Width)> nonZero)
        {
            var result = new List<(long Offset, int Width)>();
            var cur = start;
            var end = start + totalWidth;
            while (cur < end)
            {
                var matched = nonZero
                    .Where(s => s.Offset == cur && s.Width < totalWidth && s.Offset + s.Width <= end)
                    .OrderBy(s => s.Width)
                    .FirstOrDefault();
                if (matched.Width is 1 or 2 or 4 or 8)
                {
                    result.Add((cur, matched.Width));
                    cur += matched.Width;
                    continue;
                }

                // Fill gap up to next known sub-slot boundary using power-of-two chunk width.
                var nextBoundary = nonZero
                    .Where(s => s.Offset > cur && s.Offset < end)
                    .Select(s => s.Offset)
                    .DefaultIfEmpty(end)
                    .Min();
                var rem = (int)(nextBoundary - cur);
                var step = rem >= 8 && (cur & 7) == 0 ? 8
                    : rem >= 4 && (cur & 3) == 0 ? 4
                    : rem >= 2 && (cur & 1) == 0 ? 2
                    : 1;
                result.Add((cur, step));
                cur += step;
            }

            return result;
        }

        static bool TryUnpackTwo32BitLanes(
            SemanticExpression expr,
            IReadOnlyDictionary<int, SemanticExpression> defs,
            out SemanticExpression lo32,
            out SemanticExpression hi32)
        {
            lo32 = default!;
            hi32 = default!;
            var cur = expr is SemanticExpression.Local l && defs.TryGetValue(l.Id, out var d) ? d : expr;
            if (cur is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "insert.compound_part",
                    Arguments: [var inner, var idx1, var val1]
                }
                && SemanticConstants.TryInt64(idx1, out var lane1)
                && lane1 == 1)
            {
                var curInner = inner is SemanticExpression.Local il && defs.TryGetValue(il.Id, out var id) ? id : inner;
                if (curInner is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "insert.compound_part",
                        Arguments: [var baseZero, var idx0, var val0]
                    }
                    && SemanticConstants.TryInt64(idx0, out var lane0)
                    && lane0 == 0
                    && UnifiedMemoryFacts.IsZeroOrDefaultExpression(baseZero))
                {
                    var i32 = new TypeConstraint.Integer(32, Signedness.Signed, expr.Evidence);
                    lo32 = val0.Type is TypeConstraint.Unknown ? val0 with { Type = i32 } : val0;
                    hi32 = val1.Type is TypeConstraint.Unknown ? val1 with { Type = i32 } : val1;
                    return true;
                }
            }

            return false;
        }
    }

    internal static HashSet<int> CollectAllDefsZeroLocals(SemanticMethod method)
    {
        var state = new Dictionary<int, bool>();
        foreach (var blk in method.Blocks)
        {
            foreach (var st in blk.Statements)
            {
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var val })
                {
                    var isZero = UnifiedMemoryFacts.IsZeroOrDefaultExpression(val);
                    state[tgt.Id] = state.TryGetValue(tgt.Id, out var prev) ? (prev && isZero) : isZero;
                }
            }
        }

        return state.Where(kv => kv.Value).Select(kv => kv.Key).ToHashSet();
    }

    internal static long EstimateLocalBlockSubObjectExtent(
        SemanticBlock block,
        long baseOff,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize)
    {
        long maxRelEnd = 0;
        foreach (var st in block.Statements)
        {
            if (st is SemanticStatement.StoreIntrinsic { Arguments: var sArgs } store
                && UnifiedMemoryFacts.StoreBaseIndex(store) is { } bIdx
                && bIdx >= 1 && bIdx < sArgs.Length
                && TryCanonicalFrameOffset(sArgs[bIdx..], definitions, pointerSize, out var wOff)
                && wOff >= baseOff && wOff < baseOff + 64)
            {
                var sw = store.AccessWidth > 0
                    ? store.AccessWidth
                    : (bIdx == 2 ? pointerSize * 2 : (UnifiedMemoryFacts.Width(sArgs[0].Type, pointerSize) ?? pointerSize));
                var relEnd = (wOff - baseOff) + Math.Max(1, sw);
                if (relEnd <= 64 && relEnd > maxRelEnd)
                {
                    maxRelEnd = relEnd;
                }
            }
        }

        return maxRelEnd > 0 ? Math.Max(8L, (maxRelEnd + 7L) & ~7L) : 16L;
    }

    private static SemanticMethod SplitPackedPairFrameLoads(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize,
        ref int folded)
    {
        method = SplitCompoundPairFrameLoadsAtReadSite(method, definitions, pointerSize, ref folded);
        definitions = BuildEffectiveFrameDefinitions(method, SemanticDefinitions.Collect(method), pointerSize);

        var fourByteWrites = new HashSet<long>();
        var singleDefs = SemanticDefinitions.Collect(method);
        foreach (var blk in method.Blocks)
        {
            foreach (var st in blk.Statements)
            {
                if (st is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: var sArgs } store
                    && sArgs.Length is 2 or 3
                    && !UnifiedMemoryFacts.IsZeroOrDefaultExpression(sArgs[0])
                    && TryCanonicalFrameOffset(sArgs[1..], definitions, pointerSize, out var wOff))
                {
                    var sw = store.AccessWidth > 0 ? store.AccessWidth : (UnifiedMemoryFacts.Width(sArgs[0].Type, pointerSize) ?? pointerSize);
                    if (sw == 4)
                    {
                        fourByteWrites.Add(wOff);
                    }
                }
                else if (st is SemanticStatement.StoreIntrinsic { Name: "store.compound", Arguments: var cArgs, AccessWidth: 8 } cStore
                    && UnifiedMemoryFacts.StoreBaseIndex(cStore) == 2
                    && cArgs.Length is 3 or 4
                    && TryCanonicalFrameOffset(cArgs[2..], definitions, pointerSize, out var cOff))
                {
                    fourByteWrites.Add(cOff);
                    fourByteWrites.Add(cOff + 4);
                }
            }
        }

        if (fourByteWrites.Count == 0)
        {
            return method;
        }

        var candidateLocals = new Dictionary<int, (int BlockId, int StmtIdx, SemanticExpression.RuntimeIntrinsic Load, long FrameOff, long RawDisp)>();
        var disqualifiedLocals = new HashSet<int>();

        foreach (var blk in method.Blocks)
        {
            for (var i = 0; i < blk.Statements.Length; i++)
            {
                var st = blk.Statements[i];
                if (st is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local tgt,
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown",
                            Type: TypeConstraint.Float { Width: 64 } or TypeConstraint.Integer { Width: 64 },
                            Arguments: var lArgs
                        } wLoad
                    }
                    && lArgs.Length is 1 or 2
                    && singleDefs.ContainsKey(tgt.Id)
                    && !FrameByteIntervals.IsVolatileOrAcquireLoad(wLoad)
                    && TryCanonicalFrameOffset(lArgs, definitions, pointerSize, out var lOff)
                    && (fourByteWrites.Contains(lOff) || fourByteWrites.Contains(lOff + 4)))
                {
                    long rawDisp = 0;
                    if (lArgs.Length == 1 || SymbolicAddressLattice.TryEvaluateConstantInt64(lArgs[1], definitions, out rawDisp))
                    {
                        candidateLocals[tgt.Id] = (blk.Id, i, wLoad, lOff, rawDisp);
                        continue;
                    }
                }

                foreach (var root in SemanticExpressionWalk.Roots(st))
                {
                    CheckPairLoadUses(root, allowDirectLocal: false, blk.Id, i, candidateLocals, blk.Statements, disqualifiedLocals, pointerSize);
                }
            }
        }

        static void CheckPairLoadUses(
            SemanticExpression expr,
            bool allowDirectLocal,
            int useBlkId,
            int useStmtIdx,
            Dictionary<int, (int BlockId, int StmtIdx, SemanticExpression.RuntimeIntrinsic Load, long FrameOff, long RawDisp)> candidates,
            ImmutableArray<SemanticStatement> stmts,
            HashSet<int> disq,
            int ptrSize)
        {
            if (expr is SemanticExpression.Local loc)
            {
                if (!allowDirectLocal)
                {
                    disq.Add(loc.Id);
                }
                else if (candidates.TryGetValue(loc.Id, out var info))
                {
                    if (info.BlockId != useBlkId || info.StmtIdx >= useStmtIdx)
                    {
                        disq.Add(loc.Id);
                    }
                    else
                    {
                        for (var k = info.StmtIdx + 1; k < useStmtIdx; k++)
                        {
                            if (stmts[k] is SemanticStatement.StoreIntrinsic or SemanticStatement.MemoryFence
                                || SemanticExpressionWalk.All(stmts[k]).Any(n => n is SemanticExpression.Call || (n is SemanticExpression.RuntimeIntrinsic r && r.Name.StartsWith("call.", StringComparison.Ordinal))))
                            {
                                disq.Add(loc.Id);
                                break;
                            }
                        }
                    }
                }

                return;
            }

            if (expr is SemanticExpression.Unary
                {
                    Operator: "float_convert" or "cast" or "bit_cast" or "truncate",
                    Type: var uType,
                    Operand: SemanticExpression.Local uLoc
                }
                && UnifiedMemoryFacts.Width(uType, ptrSize) == 4)
            {
                CheckPairLoadUses(uLoc, allowDirectLocal: true, useBlkId, useStmtIdx, candidates, stmts, disq, ptrSize);
                return;
            }

            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Type: var cType,
                    Arguments: [SemanticExpression.Local cLoc, var idxArg, .. var rest]
                }
                && SemanticConstants.TryInt64(idxArg, out var lane) && lane is 0 or 1
                && UnifiedMemoryFacts.Width(cType, ptrSize) == 4)
            {
                CheckPairLoadUses(cLoc, allowDirectLocal: true, useBlkId, useStmtIdx, candidates, stmts, disq, ptrSize);
                foreach (var r in rest)
                {
                    CheckPairLoadUses(r, allowDirectLocal: false, useBlkId, useStmtIdx, candidates, stmts, disq, ptrSize);
                }

                return;
            }

            switch (expr)
            {
                case SemanticExpression.Unary u:
                    CheckPairLoadUses(u.Operand, false, useBlkId, useStmtIdx, candidates, stmts, disq, ptrSize);
                    break;
                case SemanticExpression.Binary b:
                    CheckPairLoadUses(b.Left, false, useBlkId, useStmtIdx, candidates, stmts, disq, ptrSize);
                    CheckPairLoadUses(b.Right, false, useBlkId, useStmtIdx, candidates, stmts, disq, ptrSize);
                    break;
                case SemanticExpression.Call c:
                    if (c.Receiver is not null) CheckPairLoadUses(c.Receiver, false, useBlkId, useStmtIdx, candidates, stmts, disq, ptrSize);
                    foreach (var a in c.Arguments) CheckPairLoadUses(a, false, useBlkId, useStmtIdx, candidates, stmts, disq, ptrSize);
                    if (c.StructureReturn is not null) CheckPairLoadUses(c.StructureReturn, false, useBlkId, useStmtIdx, candidates, stmts, disq, ptrSize);
                    if (c.HiddenMethodInfo is not null) CheckPairLoadUses(c.HiddenMethodInfo, false, useBlkId, useStmtIdx, candidates, stmts, disq, ptrSize);
                    break;
                case SemanticExpression.NewObject n:
                    foreach (var a in n.Arguments) CheckPairLoadUses(a, false, useBlkId, useStmtIdx, candidates, stmts, disq, ptrSize);
                    break;
                case SemanticExpression.ArrayElement ae:
                    CheckPairLoadUses(ae.Array, false, useBlkId, useStmtIdx, candidates, stmts, disq, ptrSize);
                    CheckPairLoadUses(ae.Index, false, useBlkId, useStmtIdx, candidates, stmts, disq, ptrSize);
                    if (ae.Second is not null) CheckPairLoadUses(ae.Second, false, useBlkId, useStmtIdx, candidates, stmts, disq, ptrSize);
                    if (!ae.ExtraIndices.IsDefaultOrEmpty) foreach (var ex in ae.ExtraIndices) CheckPairLoadUses(ex, false, useBlkId, useStmtIdx, candidates, stmts, disq, ptrSize);
                    break;
                case SemanticExpression.Field { Receiver: { } fr }:
                    CheckPairLoadUses(fr, false, useBlkId, useStmtIdx, candidates, stmts, disq, ptrSize);
                    break;
                case SemanticExpression.RuntimeIntrinsic ri:
                    foreach (var a in ri.Arguments) CheckPairLoadUses(a, false, useBlkId, useStmtIdx, candidates, stmts, disq, ptrSize);
                    if (ri.StructureReturn is not null) CheckPairLoadUses(ri.StructureReturn, false, useBlkId, useStmtIdx, candidates, stmts, disq, ptrSize);
                    break;
                case SemanticExpression.AddressOf ao:
                    CheckPairLoadUses(ao.Target, false, useBlkId, useStmtIdx, candidates, stmts, disq, ptrSize);
                    break;
                case SemanticExpression.Dereference df:
                    CheckPairLoadUses(df.Pointer, false, useBlkId, useStmtIdx, candidates, stmts, disq, ptrSize);
                    break;
            }
        }

        foreach (var bad in disqualifiedLocals)
        {
            candidateLocals.Remove(bad);
        }

        var splitCount = 0;
        var outBlocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var blk in method.Blocks)
        {
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
            var blkChanged = false;
            for (var i = 0; i < blk.Statements.Length; i++)
            {
                var st = blk.Statements[i];
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local defTgt }
                    && candidateLocals.TryGetValue(defTgt.Id, out var defInfo)
                    && defInfo.BlockId == blk.Id && defInfo.StmtIdx == i)
                {
                    blkChanged = true;
                    continue;
                }

                var before = splitCount;
                var next = SemanticExpressionRewrite.Statement(st, expr =>
                {
                    if (expr is SemanticExpression.Unary
                        {
                            Operator: "float_convert" or "cast" or "bit_cast" or "truncate",
                            Type: var uType,
                            Operand: SemanticExpression.Local uLoc
                        }
                        && UnifiedMemoryFacts.Width(uType, pointerSize) == 4
                        && candidateLocals.TryGetValue(uLoc.Id, out var uInfo))
                    {
                        var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, expr.Evidence);
                        splitCount++;
                        return new SemanticExpression.RuntimeIntrinsic(
                            "load.unknown",
                            [uInfo.Load.Arguments[0], new SemanticExpression.Constant(uInfo.RawDisp, i64, expr.Evidence)],
                            uType,
                            expr.Evidence)
                        {
                            AccessWidth = 4
                        };
                    }

                    if (expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part",
                            Type: var cType,
                            Arguments: [SemanticExpression.Local cLoc, var idxArg, ..]
                        }
                        && SemanticConstants.TryInt64(idxArg, out var lane) && lane is 0 or 1
                        && UnifiedMemoryFacts.Width(cType, pointerSize) == 4
                        && candidateLocals.TryGetValue(cLoc.Id, out var cInfo))
                    {
                        var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, expr.Evidence);
                        splitCount++;
                        return new SemanticExpression.RuntimeIntrinsic(
                            "load.unknown",
                            [cInfo.Load.Arguments[0], new SemanticExpression.Constant(cInfo.RawDisp + lane * 4L, i64, expr.Evidence)],
                            cType,
                            expr.Evidence)
                        {
                            AccessWidth = 4
                        };
                    }

                    if (expr is SemanticExpression.Unary
                        {
                            Operator: "float_convert" or "cast" or "bit_cast" or "truncate",
                            Type: TypeConstraint.Float { Width: 32 } f32T,
                            Operand: SemanticExpression.RuntimeIntrinsic
                            {
                                Name: "load.unknown",
                                Type: TypeConstraint.Float { Width: 64 },
                                Arguments: var ilArgs
                            } ilLoad
                        }
                        && ilArgs.Length is 1 or 2
                        && !FrameByteIntervals.IsVolatileOrAcquireLoad(ilLoad)
                        && TryCanonicalFrameOffset(ilArgs, definitions, pointerSize, out var ilOff)
                        && fourByteWrites.Contains(ilOff))
                    {
                        splitCount++;
                        return new SemanticExpression.RuntimeIntrinsic("load.unknown", ilArgs, f32T, expr.Evidence)
                        {
                            AccessWidth = 4
                        };
                    }

                    return expr;
                });

                if (splitCount != before || !ReferenceEquals(next, st))
                {
                    blkChanged = true;
                }

                builder.Add(next);
            }

            outBlocks.Add(blkChanged ? blk with { Statements = builder.ToImmutable() } : blk);
        }

        if (splitCount == 0)
        {
            return method;
        }

        folded += splitCount;
        return SemanticReachability.WithBlocks(method, outBlocks);
    }

    /// <summary>
    /// 基于 CFG + 异常边按字节到达存储位掩码（<c>ulong[maxW]</c>）切分复用栈帧槽的不相交生命周期网：
    /// 例如同一栈帧偏移 <c>[sp + 224]</c> 在互不交叠的生命周期内分别用作 <c>4B float</c> 与 <c>8B Vector3[]</c> 时，
    /// 按精确字节到达关系将其还原为两个彼此独立的类型化 <see cref="SemanticExpression.Local"/>。
    /// </summary>
    private static SemanticMethod PromoteDisjointLifetimeFrameSlotWebs(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        List<(long Start, long End)> escapes,
        int pointerSize,
        ref int folded)
    {
        var rawSites = new List<(int BlockId, int StmtIdx, long Offset, int Width, bool IsLoad, bool IsZero, TypeConstraint Type, EvidenceSet Evidence, SemanticExpression? StoredVal)>();
        var hasDynamicFrame = false;

        foreach (var blk in method.Blocks)
        {
            for (var si = 0; si < blk.Statements.Length; si++)
            {
                var st = blk.Statements[si];
                if (st is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: var sArgs } store
                    && sArgs.Length is 2 or 3)
                {
                    if (TryCanonicalFrameOffset(sArgs[1..], definitions, pointerSize, out var wOff))
                    {
                        var valExpr = sArgs[0];
                        var sw = store.AccessWidth > 0
                            ? store.AccessWidth
                            : (UnifiedMemoryFacts.Width(valExpr.Type, pointerSize) ?? pointerSize);
                        if (sw is 1 or 2 or 4 or 8)
                        {
                            var candType = valExpr is SemanticExpression.Unary
                                {
                                    Operator: "cast" or "to_pointer",
                                    Type: TypeConstraint.Integer or TypeConstraint.NativePointer,
                                    Operand: { Type: TypeConstraint.ManagedReference } innerRef
                                }
                                ? innerRef.Type
                                : valExpr.Type;
                            rawSites.Add((blk.Id, si, wOff, sw, IsLoad: false, UnifiedMemoryFacts.IsZeroOrDefaultExpression(valExpr), candType, store.Evidence, valExpr));
                        }
                        else
                        {
                            escapes.Add((wOff, wOff + Math.Max(sw, 16)));
                        }
                    }
                    else if (MentionsFrameRoot(sArgs[1..], definitions))
                    {
                        hasDynamicFrame = true;
                    }
                }
                else if (st is SemanticStatement.StoreIntrinsic { Name: "store.compound", Arguments: var cArgs } cStore
                    && UnifiedMemoryFacts.StoreBaseIndex(cStore) is { } cIdx && cIdx is 1 or 2
                    && cArgs.Length - cIdx is 1 or 2
                    && TryCanonicalFrameOffset(cArgs[cIdx..], definitions, pointerSize, out var cOff))
                {
                    var cw = cStore.AccessWidth > 0
                        ? cStore.AccessWidth
                        : (cIdx == 2 && cStore.Evidence.Items.Any(e => e.RuleId.Contains("abi.pair-stride=4", StringComparison.Ordinal))
                            ? 8
                            : pointerSize * 2);
                    escapes.Add((cOff, cOff + cw));
                }

                var loadInStmtCount = 0;
                foreach (var expr in SemanticExpressionWalk.All(st))
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: var lArgs } load
                        && lArgs.Length is 1 or 2)
                    {
                        if (TryCanonicalFrameOffset(lArgs, definitions, pointerSize, out var lOff))
                        {
                            var lw = load.AccessWidth > 0
                                ? load.AccessWidth
                                : (UnifiedMemoryFacts.Width(load.Type, pointerSize) ?? pointerSize);
                            if (lw is 1 or 2 or 4 or 8)
                            {
                                loadInStmtCount++;
                                rawSites.Add((blk.Id, si, lOff, lw, IsLoad: true, IsZero: false, load.Type, load.Evidence, loadInStmtCount > 1 ? load : null));
                            }
                            else
                            {
                                escapes.Add((lOff, lOff + 16));
                            }
                        }
                        else if (MentionsFrameRoot(lArgs, definitions))
                        {
                            hasDynamicFrame = true;
                        }
                    }
                    else if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: var clArgs } cLoad
                        && clArgs.Length is 1 or 2
                        && TryCanonicalFrameOffset(clArgs, definitions, pointerSize, out var clOff))
                    {
                        var clw = cLoad.AccessWidth > 0 ? cLoad.AccessWidth : pointerSize * 2;
                        escapes.Add((clOff, clOff + clw));
                    }
                }
            }
        }

        if (hasDynamicFrame || rawSites.Count == 0)
        {
            return method;
        }

        var byOff = rawSites.GroupBy(s => s.Offset).ToDictionary(g => g.Key, g => g.ToList());
        SemanticCfg? lazyCfg = null;
        IReadOnlyList<int>? lazyRpo = null;
        var nextLocal = NextFreshLocalId(method);
        var context = method.Method.DeclaringType;

        var storeRewriteMap = new Dictionary<(int BlockId, int StmtIdx), (int Width, TypeConstraint Type, SemanticExpression.Local? Local)>();
        var loadRewriteMap = new Dictionary<(int BlockId, int StmtIdx, long Offset), (int Width, TypeConstraint Type, SemanticExpression.Local Local)>();

        foreach (var (offset, group) in byOff)
        {
            var stores = group.Where(x => !x.IsLoad).ToList();
            var loads = group.Where(x => x.IsLoad).ToList();
            if (stores.Count is < 2 or > 64 || loads.Count < 2)
            {
                continue;
            }

            var maxSlotW = group.Max(x => x.Width);
            if (maxSlotW is not (1 or 2 or 4 or 8))
            {
                continue;
            }

            if (escapes.Any(e => offset < e.End && e.Start < offset + maxSlotW))
            {
                continue;
            }

            if (rawSites.Any(other => other.Offset != offset && Overlaps(offset, maxSlotW, other.Offset, other.Width)))
            {
                continue;
            }

            // 同语句同偏移不允许出现两次不同生命周期的 load
            if (loads.GroupBy(l => (l.BlockId, l.StmtIdx)).Any(g => g.Count() > 1 && g.Select(x => x.Width).Distinct().Count() > 1))
            {
                continue;
            }

            lazyCfg ??= SemanticCfg.Build(method);
            lazyRpo ??= lazyCfg.ReversePostOrder(includeExceptions: true);

            var storeIdxByPos = new Dictionary<(int BlockId, int StmtIdx), int>(stores.Count);
            for (var s = 0; s < stores.Count; s++)
            {
                storeIdxByPos[(stores[s].BlockId, stores[s].StmtIdx)] = s;
            }

            var loadsAtPos = loads.GroupBy(l => (l.BlockId, l.StmtIdx)).ToDictionary(g => g.Key, g => g.ToList());

            var storesByBlock = new Dictionary<int, List<int>>();
            for (var s = 0; s < stores.Count; s++)
            {
                if (!storesByBlock.TryGetValue(stores[s].BlockId, out var sbList))
                {
                    storesByBlock[stores[s].BlockId] = sbList = [];
                }

                sbList.Add(s);
            }

            var entryState = new Dictionary<int, ulong[]>(method.Blocks.Count);
            var exitState = new Dictionary<int, ulong[]>(method.Blocks.Count);
            var workQueue = new Queue<int>();
            var inQueue = new HashSet<int>();
            foreach (var b in method.Blocks)
            {
                entryState[b.Id] = new ulong[maxSlotW];
                exitState[b.Id] = new ulong[maxSlotW];
            }

            foreach (var storeBlkId in storesByBlock.Keys)
            {
                if (inQueue.Add(storeBlkId))
                {
                    workQueue.Enqueue(storeBlkId);
                }
            }

            while (workQueue.TryDequeue(out var bId))
            {
                DecompilerCancellation.Current.ThrowIfCancellationRequested();
                inQueue.Remove(bId);
                if (!lazyCfg.Blocks.ContainsKey(bId))
                {
                    continue;
                }

                var ent = entryState[bId];
                if (bId != method.EntryBlockId)
                {
                    foreach (var predId in lazyCfg.PredecessorsOf(bId, includeExceptions: true))
                    {
                        if (!exitState.TryGetValue(predId, out var predOut))
                        {
                            continue;
                        }

                        for (var b = 0; b < maxSlotW; b++)
                        {
                            ent[b] |= predOut[b];
                        }
                    }
                }

                var cur = (ulong[])ent.Clone();
                if (storesByBlock.TryGetValue(bId, out var blkStoreIndices))
                {
                    foreach (var sIdx in blkStoreIndices)
                    {
                        var sw = stores[sIdx].Width;
                        var bit = 1UL << sIdx;
                        for (var b = 0; b < sw; b++)
                        {
                            cur[b] = bit;
                        }
                    }
                }

                var ext = exitState[bId];
                var exitChanged = false;
                for (var b = 0; b < maxSlotW; b++)
                {
                    if (ext[b] != cur[b])
                    {
                        ext[b] = cur[b];
                        exitChanged = true;
                    }
                }

                if (exitChanged)
                {
                    foreach (var succId in lazyCfg.SuccessorsOf(bId, includeExceptions: true))
                    {
                        if (inQueue.Add(succId))
                        {
                            workQueue.Enqueue(succId);
                        }
                    }
                }
            }

            // 并查集将共同服务同一读取的所有到达存储与读取聚合成连通生命周期网
            var parent = Enumerable.Range(0, stores.Count + loads.Count).ToArray();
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

            var loadIdxByRef = new Dictionary<(int BlockId, int StmtIdx), List<int>>();
            for (var li = 0; li < loads.Count; li++)
            {
                var key = (loads[li].BlockId, loads[li].StmtIdx);
                if (!loadIdxByRef.TryGetValue(key, out var list))
                {
                    loadIdxByRef[key] = list = [];
                }

                list.Add(li);
            }

            var uninitRead = false;
            var observedStoresMask = 0UL;
            foreach (var blk in method.Blocks)
            {
                var cur = (ulong[])entryState[blk.Id].Clone();
                for (var si = 0; si < blk.Statements.Length; si++)
                {
                    if (loadIdxByRef.TryGetValue((blk.Id, si), out var lIndices))
                    {
                        foreach (var li in lIndices)
                        {
                            var lw = loads[li].Width;
                            var mask = 0UL;
                            for (var b = 0; b < lw; b++)
                            {
                                mask |= cur[b];
                            }

                            if (mask == 0UL)
                            {
                                uninitRead = true;
                                break;
                            }

                            observedStoresMask |= mask;
                            var loadNode = stores.Count + li;
                            for (var s = 0; s < stores.Count; s++)
                            {
                                if ((mask & (1UL << s)) != 0)
                                {
                                    Union(s, loadNode);
                                }
                            }
                        }

                        if (uninitRead)
                        {
                            break;
                        }
                    }

                    if (storeIdxByPos.TryGetValue((blk.Id, si), out var sIdx))
                    {
                        var sw = stores[sIdx].Width;
                        var bit = 1UL << sIdx;
                        for (var b = 0; b < sw; b++)
                        {
                            cur[b] = bit;
                        }
                    }
                }

                if (uninitRead)
                {
                    break;
                }
            }

            if (uninitRead)
            {
                continue;
            }

            var compStores = new Dictionary<int, List<int>>();
            var compLoads = new Dictionary<int, List<int>>();
            var deadStores = new List<int>();

            for (var s = 0; s < stores.Count; s++)
            {
                if ((observedStoresMask & (1UL << s)) == 0)
                {
                    deadStores.Add(s);
                    continue;
                }

                var r = Find(s);
                if (!compStores.TryGetValue(r, out var sList))
                {
                    compStores[r] = sList = [];
                }

                sList.Add(s);
            }

            for (var l = 0; l < loads.Count; l++)
            {
                var r = Find(stores.Count + l);
                if (!compLoads.TryGetValue(r, out var lList))
                {
                    compLoads[r] = lList = [];
                }

                lList.Add(l);
            }

            // 必须确实切分出了至少两个独立的活跃生命周期网
            if (compLoads.Count < 2
                || deadStores.Any(ds => stores[ds].StoredVal is { } sv && EvaluationEffects.AnyObservable(sv)))
            {
                continue;
            }

            var validSplit = true;
            var webPlan = new List<(List<int> StoreIds, List<int> LoadIds, int Width, TypeConstraint Type)>(compLoads.Count);

            foreach (var (rootId, lIds) in compLoads)
            {
                if (!compStores.TryGetValue(rootId, out var sIds) || sIds.Count == 0)
                {
                    validSplit = false;
                    break;
                }

                var nonZeroWidths = sIds.Where(s => !stores[s].IsZero).Select(s => stores[s].Width)
                    .Concat(lIds.Select(l => loads[l].Width))
                    .Distinct()
                    .ToList();
                if (nonZeroWidths.Count != 1)
                {
                    validSplit = false;
                    break;
                }

                var webW = nonZeroWidths[0];
                if (sIds.Any(s => stores[s].IsZero && stores[s].Width != webW))
                {
                    validSplit = false;
                    break;
                }

                var typeCands = sIds.Where(s => !stores[s].IsZero).Select(s => stores[s].Type)
                    .Concat(lIds.Select(l => loads[l].Type));
                var chosenType = ChoosePromotedScalarType(typeCands, webW, pointerSize, lookup, context, loads[lIds[0]].Evidence);
                if (chosenType is null)
                {
                    validSplit = false;
                    break;
                }

                webPlan.Add((sIds, lIds, webW, chosenType));
            }

            if (!validSplit)
            {
                continue;
            }

            foreach (var ds in deadStores)
            {
                storeRewriteMap[(stores[ds].BlockId, stores[ds].StmtIdx)] = (stores[ds].Width, stores[ds].Type, null);
            }

            foreach (var (sIds, lIds, webW, webType) in webPlan)
            {
                var webLocal = new SemanticExpression.Local(nextLocal++, null, webType, UnifiedMemoryFacts.TagFrameVariable(loads[lIds[0]].Evidence));
                foreach (var s in sIds)
                {
                    storeRewriteMap[(stores[s].BlockId, stores[s].StmtIdx)] = (webW, webType, webLocal);
                }

                foreach (var l in lIds)
                {
                    loadRewriteMap[(loads[l].BlockId, loads[l].StmtIdx, offset)] = (webW, webType, webLocal);
                }
            }
        }

        if (storeRewriteMap.Count == 0 && loadRewriteMap.Count == 0)
        {
            return method;
        }

        var localFolded = 0;
        var outBlocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var blk in method.Blocks)
        {
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
            var blkChanged = false;
            for (var si = 0; si < blk.Statements.Length; si++)
            {
                var st = blk.Statements[si];
                var before = localFolded;
                var curBlkId = blk.Id;
                var curSi = si;

                var mapped = SemanticExpressionRewrite.Statement(st, expr =>
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: var lArgs } load
                        && lArgs.Length is 1 or 2
                        && TryCanonicalFrameOffset(lArgs, definitions, pointerSize, out var lOff)
                        && loadRewriteMap.TryGetValue((curBlkId, curSi, lOff), out var lWeb))
                    {
                        var lw = load.AccessWidth > 0 ? load.AccessWidth : (UnifiedMemoryFacts.Width(load.Type, pointerSize) ?? pointerSize);
                        if (lw == lWeb.Width)
                        {
                            localFolded++;
                            return CoerceScalarToSlotType(lWeb.Local, load.Type is TypeConstraint.Unknown ? lWeb.Type : load.Type, lookup, context, pointerSize, load.Evidence);
                        }
                    }

                    return expr;
                });

                if (mapped is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: var sArgs } store
                    && sArgs.Length is 2 or 3
                    && storeRewriteMap.TryGetValue((blk.Id, si), out var sWeb))
                {
                    blkChanged = true;
                    localFolded++;
                    if (sWeb.Local is not null)
                    {
                        var coerced = CoerceScalarToSlotType(sArgs[0], sWeb.Type, lookup, context, pointerSize, store.Evidence);
                        builder.Add(new SemanticStatement.Assign(sWeb.Local, coerced, store.Evidence));
                    }

                    continue;
                }

                if (localFolded != before || !ReferenceEquals(mapped, st))
                {
                    blkChanged = true;
                }

                builder.Add(mapped);
            }

            outBlocks.Add(blkChanged ? blk with { Statements = builder.ToImmutable() } : blk);
        }

        if (localFolded == 0)
        {
            return method;
        }

        folded += localFolded;
        var updated = SemanticReachability.WithBlocks(method, outBlocks);
        return DeadFrameStoreElimination.Apply(updated, includeRawFrameStores: Analysis.Origins.OriginScope.Current is null);
    }

    /// <summary>
    /// 当规范栈帧上的成对宽加载 <c>token = load.compound(frame, off)</c>（8B 双 32 位通道或 16B 双 64 位通道）
    /// 在全方法内仅被 <c>load.compound_part(token, 0/1)</c> 读取时，直接在原加载指令处拆解为两条通道标量 <c>load.unknown</c> 临时局部，
    /// 既严格保留加载点的时序值语义（跨后续覆写安全），又解锁两通道栈槽的独立局部提升。
    /// </summary>
    private static SemanticMethod SplitCompoundPairFrameLoadsAtReadSite(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize,
        ref int folded)
    {
        var singleDefs = SemanticDefinitions.Collect(method);
        var candidates = new Dictionary<int, (int BlockId, int StmtIdx, SemanticExpression.RuntimeIntrinsic Load, int LaneWidth, long RawDisp)>();
        foreach (var blk in method.Blocks)
        {
            for (var si = 0; si < blk.Statements.Length; si++)
            {
                if (blk.Statements[si] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local tgt,
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound",
                            Arguments: var lArgs
                        } cLoad
                    }
                    && lArgs.Length is 1 or 2
                    && singleDefs.ContainsKey(tgt.Id)
                    && !FrameByteIntervals.IsVolatileOrAcquireLoad(cLoad)
                    && TryCanonicalFrameOffset(lArgs, definitions, pointerSize, out _))
                {
                    var totalW = cLoad.AccessWidth > 0 ? cLoad.AccessWidth : pointerSize * 2;
                    if (totalW is not (8 or 16))
                    {
                        continue;
                    }

                    long rawDisp = 0;
                    if (lArgs.Length == 1 || SymbolicAddressLattice.TryEvaluateConstantInt64(lArgs[1], definitions, out rawDisp))
                    {
                        candidates[tgt.Id] = (blk.Id, si, cLoad, totalW / 2, rawDisp);
                    }
                }
            }
        }

        if (candidates.Count == 0)
        {
            return method;
        }

        var laneTypes = new Dictionary<(int TokenId, int Lane), TypeConstraint>();
        var totalUses = new Dictionary<int, int>();
        var validLaneUses = new Dictionary<int, int>();

        foreach (var blk in method.Blocks)
        {
            for (var si = 0; si < blk.Statements.Length; si++)
            {
                var st = blk.Statements[si];
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local defL }
                    && candidates.TryGetValue(defL.Id, out var dInf)
                    && dInf.BlockId == blk.Id && dInf.StmtIdx == si)
                {
                    continue;
                }

                foreach (var expr in SemanticExpressionWalk.All(st))
                {
                    if (expr is SemanticExpression.Local loc && candidates.ContainsKey(loc.Id))
                    {
                        totalUses[loc.Id] = totalUses.GetValueOrDefault(loc.Id) + 1;
                    }
                    else if (expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part",
                            Arguments: [SemanticExpression.Local partLoc, var laneArg]
                        } partIntr
                        && candidates.TryGetValue(partLoc.Id, out var cInf)
                        && SemanticConstants.TryInt64(laneArg, out var laneIdx)
                        && laneIdx is 0 or 1)
                    {
                        var partW = partIntr.AccessWidth > 0
                            ? partIntr.AccessWidth
                            : (UnifiedMemoryFacts.Width(partIntr.Type, pointerSize) ?? cInf.LaneWidth);
                        if (partW == cInf.LaneWidth)
                        {
                            validLaneUses[partLoc.Id] = validLaneUses.GetValueOrDefault(partLoc.Id) + 1;
                            var key = (partLoc.Id, (int)laneIdx);
                            if (!laneTypes.TryGetValue(key, out var prevT) || prevT is TypeConstraint.Unknown)
                            {
                                laneTypes[key] = partIntr.Type;
                            }
                            else if (partIntr.Type is not TypeConstraint.Unknown && !TypeConstraintShape.Same(prevT, partIntr.Type))
                            {
                                validLaneUses[partLoc.Id] = -100000;
                            }
                        }
                    }
                }
            }
        }

        var nextLocal = NextFreshLocalId(method);
        var chosen = new Dictionary<int, (SemanticExpression.Local? Lane0, SemanticExpression.Local? Lane1)>();
        foreach (var (tokId, info) in candidates)
        {
            var uses = totalUses.GetValueOrDefault(tokId);
            if (uses <= 0 || validLaneUses.GetValueOrDefault(tokId) != uses)
            {
                continue;
            }

            SemanticExpression.Local? l0 = null;
            SemanticExpression.Local? l1 = null;
            if (laneTypes.TryGetValue((tokId, 0), out var t0))
            {
                var eff0 = t0 is TypeConstraint.Unknown ? new TypeConstraint.Integer(info.LaneWidth * 8, Signedness.Signed, info.Load.Evidence) : t0;
                l0 = new SemanticExpression.Local(nextLocal++, null, eff0, info.Load.Evidence);
            }

            if (laneTypes.TryGetValue((tokId, 1), out var t1))
            {
                var eff1 = t1 is TypeConstraint.Unknown ? new TypeConstraint.Integer(info.LaneWidth * 8, Signedness.Signed, info.Load.Evidence) : t1;
                l1 = new SemanticExpression.Local(nextLocal++, null, eff1, info.Load.Evidence);
            }

            if (l0 is not null || l1 is not null)
            {
                chosen[tokId] = (l0, l1);
            }
        }

        if (chosen.Count == 0)
        {
            return method;
        }

        var split = 0;
        var outBlocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var blk in method.Blocks)
        {
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length + 2);
            var blkChanged = false;
            for (var si = 0; si < blk.Statements.Length; si++)
            {
                var st = blk.Statements[si];
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local defL }
                    && chosen.TryGetValue(defL.Id, out var pairLocs)
                    && candidates.TryGetValue(defL.Id, out var cInf)
                    && cInf.BlockId == blk.Id && cInf.StmtIdx == si)
                {
                    var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, cInf.Load.Evidence);
                    if (pairLocs.Lane0 is { } l0)
                    {
                        var ld0 = new SemanticExpression.RuntimeIntrinsic(
                            "load.unknown",
                            [cInf.Load.Arguments[0], new SemanticExpression.Constant(cInf.RawDisp, i64, cInf.Load.Evidence)],
                            l0.Type,
                            cInf.Load.Evidence)
                        {
                            AccessWidth = cInf.LaneWidth
                        };
                        builder.Add(new SemanticStatement.Assign(l0, ld0, st.Evidence));
                    }

                    if (pairLocs.Lane1 is { } l1)
                    {
                        var ld1 = new SemanticExpression.RuntimeIntrinsic(
                            "load.unknown",
                            [cInf.Load.Arguments[0], new SemanticExpression.Constant(cInf.RawDisp + cInf.LaneWidth, i64, cInf.Load.Evidence)],
                            l1.Type,
                            cInf.Load.Evidence)
                        {
                            AccessWidth = cInf.LaneWidth
                        };
                        builder.Add(new SemanticStatement.Assign(l1, ld1, st.Evidence));
                    }

                    blkChanged = true;
                    split++;
                    continue;
                }

                var before = split;
                var next = SemanticExpressionRewrite.Statement(st, expr =>
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part",
                            Arguments: [SemanticExpression.Local partLoc, var laneArg]
                        }
                        && chosen.TryGetValue(partLoc.Id, out var pLocs)
                        && SemanticConstants.TryInt64(laneArg, out var li))
                    {
                        var rep = li == 0 ? pLocs.Lane0 : (li == 1 ? pLocs.Lane1 : null);
                        if (rep is not null)
                        {
                            split++;
                            return rep;
                        }
                    }

                    return expr;
                });

                if (split != before || !ReferenceEquals(next, st))
                {
                    blkChanged = true;
                }

                builder.Add(next);
            }

            outBlocks.Add(blkChanged ? blk with { Statements = builder.ToImmutable() } : blk);
        }

        folded += split;
        return SemanticReachability.WithBlocks(method, outBlocks);
    }
}
