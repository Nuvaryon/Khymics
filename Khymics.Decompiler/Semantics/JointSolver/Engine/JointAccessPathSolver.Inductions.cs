using System.Collections.Immutable;
using System.Runtime.CompilerServices;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static partial class JointAccessPathSolver
{
    private static (SemanticMethod Method, int Folded) SubstituteScalarByteInductionOffsets(SemanticMethod method)
    {
        // Only run when the method actually has unresolved memory operations that could consume a byte offset cursor.
        var memoryAddressLocals = new HashSet<int>();
        var hasDirectMemoryOp = false;
        foreach (var blk in method.Blocks)
        {
            foreach (var st in blk.Statements)
            {
                if (st is SemanticStatement.StoreIntrinsic stIntr
                    && UnifiedMemoryFacts.StoreBaseIndex(stIntr) is { } stAddrIdx
                    && stAddrIdx < stIntr.Arguments.Length)
                {
                    hasDirectMemoryOp = true;
                    for (var ai = stAddrIdx; ai < stIntr.Arguments.Length; ai++)
                    {
                        CollectReadLocals(stIntr.Arguments[ai], memoryAddressLocals);
                    }
                }

                foreach (var expr in SemanticExpressionWalk.All(st))
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: { IsDefaultOrEmpty: false } lArgs })
                    {
                        hasDirectMemoryOp = true;
                        for (var ai = 0; ai < lArgs.Length; ai++)
                        {
                            CollectReadLocals(lArgs[ai], memoryAddressLocals);
                        }
                    }
                }
            }
        }

        if (!hasDirectMemoryOp)
        {
            return (method, 0);
        }

        var inductions = ArrayInduction.Collect(method);
        SupplementNaturalLoopByteInductions(method, inductions);
        if (inductions.Count == 0)
        {
            return (method, 0);
        }

        // Propagate address-feeding local assignments backwards (`addrTmp = arr + byteOff` where `addrTmp` feeds a raw load/store).
        var changedClosure = true;
        while (changedClosure)
        {
            changedClosure = false;
            foreach (var blk in method.Blocks)
            {
                foreach (var st in blk.Statements)
                {
                    if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var rhs }
                        && memoryAddressLocals.Contains(tgt.Id)
                        && !inductions.ContainsKey(tgt.Id))
                    {
                        foreach (var sub in SemanticExpressionWalk.All(rhs))
                        {
                            if (sub is SemanticExpression.Local rl && memoryAddressLocals.Add(rl.Id))
                            {
                                changedClosure = true;
                            }
                        }
                    }
                }
            }
        }

        var hasMatchingInduction = false;
        foreach (var (indId, ind) in inductions)
        {
            if (Math.Abs(ind.Scale) >= 2 && memoryAddressLocals.Contains(indId))
            {
                hasMatchingInduction = true;
                break;
            }
        }

        if (!hasMatchingInduction)
        {
            return (method, 0);
        }

        var nextLocalId = NextFreshLocalId(method);
        var counterToInds = new Dictionary<int, List<int>>();
        foreach (var (indId, ind) in inductions)
        {
            if (Math.Abs(ind.Scale) >= 2 && memoryAddressLocals.Contains(indId) && ind.Counter is SemanticExpression.Local cntLoc)
            {
                if (!counterToInds.TryGetValue(cntLoc.Id, out var list))
                {
                    counterToInds[cntLoc.Id] = list = [];
                }

                list.Add(indId);
            }
        }

        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var blk in method.Blocks)
        {
            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length + 2);
            var blkChanged = false;
            var steppedInds = new HashSet<int>();
            var preStepCounterSnapshots = new Dictionary<int, SemanticExpression.Local>();

            for (var si = 0; si < blk.Statements.Length; si++)
            {
                var st = blk.Statements[si];
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local stepTgt })
                {
                    if (inductions.ContainsKey(stepTgt.Id))
                    {
                        steppedInds.Add(stepTgt.Id);
                    }

                    // If `ind.Counter` is incremented in this block BEFORE `indId` is stepped and `indId` is read later in this block,
                    // snapshot `ind.Counter` before its increment so `indId` maps to the pre-increment iteration index!
                    if (counterToInds.TryGetValue(stepTgt.Id, out var depInds)
                        && !preStepCounterSnapshots.ContainsKey(stepTgt.Id)
                        && depInds.Any(depId => !steppedInds.Contains(depId) && UsedLaterInBlock(blk.Statements, si + 1, depId)))
                    {
                        var snap = new SemanticExpression.Local(nextLocalId++, null, stepTgt.Type, stepTgt.Evidence);
                        stmts.Add(new SemanticStatement.Assign(snap, stepTgt, st.Evidence));
                        preStepCounterSnapshots[stepTgt.Id] = snap;
                        blkChanged = true;
                    }
                }

                var next = st;
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var rhs } assign
                    && memoryAddressLocals.Contains(tgt.Id)
                    && !inductions.ContainsKey(tgt.Id))
                {
                    var before = folded;
                    var newRhs = RewriteAddressExpr(rhs, inductions, steppedInds, preStepCounterSnapshots, ref folded);
                    if (folded != before)
                    {
                        next = assign with { Value = newRhs };
                    }
                }
                else if (st is SemanticStatement.StoreIntrinsic stIntr
                    && UnifiedMemoryFacts.StoreBaseIndex(stIntr) is { } stAddrPos
                    && stAddrPos < stIntr.Arguments.Length)
                {
                    ImmutableArray<SemanticExpression>.Builder? args = null;
                    for (var ai = stAddrPos; ai < stIntr.Arguments.Length; ai++)
                    {
                        var origAddr = stIntr.Arguments[ai];
                        var newAddr = RewriteAddressExpr(origAddr, inductions, steppedInds, preStepCounterSnapshots, ref folded);
                        if (!ReferenceEquals(newAddr, origAddr))
                        {
                            args ??= stIntr.Arguments.ToBuilder();
                            args[ai] = newAddr;
                        }
                    }

                    if (args is not null)
                    {
                        next = stIntr with { Arguments = args.ToImmutable() };
                    }
                }
                else
                {
                    next = SemanticExpressionRewrite.StatementReads(st, expr =>
                    {
                        if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: { IsDefaultOrEmpty: false } lArgs } ld)
                        {
                            ImmutableArray<SemanticExpression>.Builder? newArgs = null;
                            for (var ai = 0; ai < lArgs.Length; ai++)
                            {
                                var origArg = lArgs[ai];
                                var newArg = RewriteAddressExpr(origArg, inductions, steppedInds, preStepCounterSnapshots, ref folded);
                                if (!ReferenceEquals(newArg, origArg))
                                {
                                    newArgs ??= lArgs.ToBuilder();
                                    newArgs[ai] = newArg;
                                }
                            }

                            return newArgs is null ? expr : ld with { Arguments = newArgs.ToImmutable() };
                        }

                        return expr;
                    });
                }

                if (!ReferenceEquals(next, st))
                {
                    blkChanged = true;
                }

                stmts.Add(next);
            }

            if (blkChanged)
            {
                rewritten[blk.Id] = blk with { Statements = stmts.ToImmutable() };
            }
        }

        return rewritten.Count == 0
            ? (method, 0)
            : (SemanticReachability.WithBlocks(method, method.Blocks.Select(b => rewritten.GetValueOrDefault(b.Id, b))), folded);

        static bool UsedLaterInBlock(ImmutableArray<SemanticStatement> stmts, int fromIdx, int indId)
        {
            for (var k = fromIdx; k < stmts.Length; k++)
            {
                if (stmts[k] is SemanticStatement.Assign { Target: SemanticExpression.Local t } && t.Id == indId)
                {
                    return false;
                }

                foreach (var sub in SemanticExpressionWalk.All(stmts[k]))
                {
                    if (sub is SemanticExpression.Local l && l.Id == indId)
                    {
                        return true;
                    }
                }
            }

            return false;
        }

        static void CollectReadLocals(SemanticExpression expr, HashSet<int> set)
        {
            foreach (var sub in SemanticExpressionWalk.All(expr))
            {
                if (sub is SemanticExpression.Local l)
                {
                    set.Add(l.Id);
                }
            }
        }

        static SemanticExpression RewriteAddressExpr(
            SemanticExpression expr,
            Dictionary<int, ArrayInduction> inductions,
            HashSet<int> steppedInds,
            Dictionary<int, SemanticExpression.Local> preStepCounterSnapshots,
            ref int count)
        {
            var localCount = 0;
            var res = SemanticExpressionRewrite.Expression(expr, sub =>
            {
                if (sub is not SemanticExpression.Local loc
                    || !inductions.TryGetValue(loc.Id, out var ind)
                    || Math.Abs(ind.Scale) < 2)
                {
                    return sub;
                }

                var ev = loc.Evidence;
                var i64 = new TypeConstraint.Integer(64, Signedness.Signed, ev);
                var chosenCounter = !steppedInds.Contains(loc.Id)
                    && ind.Counter is SemanticExpression.Local indCntLoc
                    && preStepCounterSnapshots.TryGetValue(indCntLoc.Id, out var snapCounter)
                        ? snapCounter
                        : ind.Counter;
                var counterExpr = chosenCounter.Type is TypeConstraint.Integer { Width: 64 }
                    ? chosenCounter
                    : new SemanticExpression.Unary("sign_extend", chosenCounter, i64, ev);
                SemanticExpression scaled = new SemanticExpression.Binary(
                    "*",
                    counterExpr,
                    new SemanticExpression.Constant(ind.Scale, i64, ev),
                    i64,
                    ev);
                if (ind.Constant > 0)
                {
                    scaled = new SemanticExpression.Binary("+", scaled, new SemanticExpression.Constant(ind.Constant, i64, ev), i64, ev);
                }
                else if (ind.Constant < 0)
                {
                    scaled = new SemanticExpression.Binary("-", scaled, new SemanticExpression.Constant(-ind.Constant, i64, ev), i64, ev);
                }

                localCount++;
                return scaled;
            });
            count += localCount;
            return res;
        }

        static void SupplementNaturalLoopByteInductions(SemanticMethod m, Dictionary<int, ArrayInduction> inductions)
        {
            if (m.Blocks.Count < 2)
            {
                return;
            }

            var blocksById = m.Blocks.ToDictionary(b => b.Id);
            var doms = SemanticDominators.Compute(m);
            var loops = UnifiedMemoryFacts.NaturalLoops(blocksById, doms);
            if (loops.Count == 0)
            {
                return;
            }

            var singleDefs = SemanticDefinitions.Collect(m);
            var assignsByLoc = CollectAssignStatementsByLocal(m);
            var candidates = new List<(SemanticExpression.Local Node, int InitBlk, long InitVal, int StepBlk, int StepIdx, long StepVal)>();

            foreach (var (locId, sites) in assignsByLoc)
            {
                if (sites.Count != 2)
                {
                    continue;
                }

                var node = (SemanticExpression.Local)sites[0].Assign.Target;
                if (node.Type is not TypeConstraint.Integer { Width: 32 or 64 })
                {
                    continue;
                }

                (int Blk, long Val)? initSite = null;
                (int Blk, int Idx, long Step)? stepSite = null;
                foreach (var (blkId, sIdx, a) in sites)
                {
                    if (TryDecomposeIntCounterStep(a.Value, locId, singleDefs, out var step) && step != 0)
                    {
                        stepSite = (blkId, sIdx, step);
                    }
                    else if (SymbolicAddressLattice.TryEvaluateConstantInt64(a.Value, singleDefs, out var iv))
                    {
                        initSite = (blkId, iv);
                    }
                }

                if (initSite is { } initS && stepSite is { } stepS && doms.Dominates(initS.Blk, stepS.Blk))
                {
                    candidates.Add((node, initS.Blk, initS.Val, stepS.Blk, stepS.Idx, stepS.Step));
                }
            }

            foreach (var cand in candidates)
            {
                if (inductions.ContainsKey(cand.Node.Id) || Math.Abs(cand.StepVal) < 2)
                {
                    continue;
                }

                var loop = loops
                    .Where(lp => !lp.Body.Contains(cand.InitBlk)
                        && lp.Body.Contains(cand.StepBlk)
                        && doms.Dominates(cand.InitBlk, lp.Header)
                        && lp.Latches.All(lat => doms.Dominates(cand.StepBlk, lat)))
                    .OrderBy(lp => lp.Body.Count)
                    .FirstOrDefault();
                if (loop is null)
                {
                    continue;
                }

                // Verify `cand` is never read AFTER `cand.StepBlk:cand.StepIdx` before the loop backedge in the same iteration.
                var readAfterStep = false;
                foreach (var bodyBlkId in loop.Body)
                {
                    var bodyBlk = blocksById[bodyBlkId];
                    for (var si = 0; si < bodyBlk.Statements.Length; si++)
                    {
                        if (bodyBlkId == cand.StepBlk && si == cand.StepIdx)
                        {
                            continue;
                        }

                        var mentionsCand = SemanticExpressionWalk.All(bodyBlk.Statements[si])
                            .Any(n => n is SemanticExpression.Local l && l.Id == cand.Node.Id);
                        if (!mentionsCand)
                        {
                            continue;
                        }

                        if ((bodyBlkId == cand.StepBlk && si > cand.StepIdx)
                            || (bodyBlkId != cand.StepBlk && doms.Dominates(cand.StepBlk, bodyBlkId)))
                        {
                            readAfterStep = true;
                            break;
                        }
                    }

                    if (readAfterStep) break;
                }

                if (readAfterStep)
                {
                    continue;
                }

                // Pair with a unit-stepped counter `i` (`StepVal == 1`) in the exact same innermost natural loop.
                var partner = candidates.FirstOrDefault(other =>
                    other.Node.Id != cand.Node.Id
                    && other.StepVal == 1
                    && !loop.Body.Contains(other.InitBlk)
                    && loop.Body.Contains(other.StepBlk)
                    && doms.Dominates(other.InitBlk, loop.Header)
                    && loop.Latches.All(lat => doms.Dominates(other.StepBlk, lat))
                    && !loops.Any(inner => inner.Body.Count < loop.Body.Count && inner.Body.Contains(other.StepBlk)));
                if (partner.Node is null)
                {
                    continue;
                }

                // Ensure `partner` is not incremented BEFORE `cand` is read in the iteration unless in the same block (handled by preStepCounterSnapshots).
                var partnerStepsEarly = loop.Body.Any(bid =>
                    bid != partner.StepBlk
                    && doms.Dominates(partner.StepBlk, bid)
                    && blocksById[bid].Statements.Any(s => SemanticExpressionWalk.All(s).Any(n => n is SemanticExpression.Local l && l.Id == cand.Node.Id)));
                if (partnerStepsEarly)
                {
                    continue;
                }

                var constant = cand.InitVal - cand.StepVal * partner.InitVal;
                inductions[cand.Node.Id] = new ArrayInduction
                {
                    Counter = partner.Node,
                    Scale = cand.StepVal,
                    Wide = cand.Node.Type is TypeConstraint.Integer { Width: 64 } && partner.Node.Type is TypeConstraint.Integer { Width: 64 },
                    Constant = constant
                };
            }
        }
    }

    private static (SemanticMethod Method, int Folded) SnapshotPostIncrementedArrayStoreIndices(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        int pointerSize)
    {
        _ = lookup;
        _ = pointerSize;
        var assignsByLocal = AccessPathFacts.CollectAssignmentsByLocal(method);
        var byteInductions = ArrayInduction.Collect(method);
        var singleDefs = SemanticDefinitions.Collect(method);
        var hasMemoryUseLocals = new HashSet<int>();
        var totalUsesByLocal = new Dictionary<int, int>();
        foreach (var blk in method.Blocks)
        {
            foreach (var st in blk.Statements)
            {
                if (st is SemanticStatement.StoreIntrinsic stIntr
                    && UnifiedMemoryFacts.StoreBaseIndex(stIntr) is { } stAddrIdx
                    && stAddrIdx < stIntr.Arguments.Length)
                {
                    foreach (var sub in SemanticExpressionWalk.All(stIntr.Arguments[stAddrIdx]))
                    {
                        if (sub is SemanticExpression.Local sl)
                        {
                            hasMemoryUseLocals.Add(sl.Id);
                        }
                    }
                }

                var roots = st is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var v }
                    ? [v]
                    : SemanticExpressionWalk.Roots(st);
                foreach (var r in roots)
                {
                    foreach (var sub in SemanticExpressionWalk.All(r))
                    {
                        if (sub is SemanticExpression.Local l)
                        {
                            totalUsesByLocal[l.Id] = totalUsesByLocal.GetValueOrDefault(l.Id) + 1;
                        }
                        else if (sub is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var lAddr, ..] })
                        {
                            foreach (var aSub in SemanticExpressionWalk.All(lAddr))
                            {
                                if (aSub is SemanticExpression.Local al)
                                {
                                    hasMemoryUseLocals.Add(al.Id);
                                }
                            }
                        }
                    }
                }
            }
        }

        if (hasMemoryUseLocals.Count == 0)
        {
            return (method, 0);
        }

        var nextLocal = NextFreshLocalId(method);
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var updatedPtrTypes = new Dictionary<int, TypeConstraint>();

        foreach (var blk in method.Blocks)
        {
            Dictionary<int, (SemanticExpression BaseExpr, SemanticExpression OffsetExpr, List<SemanticExpression.Local> MutatedIndices, TypeConstraint PtrType, int? FreshStopExclusive)>? candidates = null;

            for (var i = 0; i < blk.Statements.Length; i++)
            {
                if (blk.Statements[i] is not SemanticStatement.Assign { Target: SemanticExpression.Local ptrLoc, Value: var rhs }
                    || byteInductions.ContainsKey(ptrLoc.Id)
                    || !hasMemoryUseLocals.Contains(ptrLoc.Id)
                    || !assignsByLocal.TryGetValue(ptrLoc.Id, out var defs)
                    || totalUsesByLocal.GetValueOrDefault(ptrLoc.Id) == 0)
                {
                    continue;
                }

                int? freshStopExclusive = null;
                if (defs.Count != 1)
                {
                    if (defs.Any(d => TryDecomposeCursorStep(d.Value, ptrLoc.Id, singleDefs, out var stp) && stp != 0))
                    {
                        continue;
                    }
                    // Multi-definition register local (e.g. `x8` reused across disjoint blocks):
                    // safe to isolate into a fresh single-def pointer local when all reads of this definition stay inside `[i + 1, stopExclusive)` of `blk`!
                    var stop = blk.Statements.Length;
                    var usesInSpan = 0;
                    for (var k = i + 1; k < blk.Statements.Length; k++)
                    {
                        var kStmt = blk.Statements[k];
                        var kRoots = kStmt is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var kv }
                            ? [kv]
                            : SemanticExpressionWalk.Roots(kStmt);
                        foreach (var kr in kRoots)
                        {
                            usesInSpan += SemanticExpressionWalk.All(kr).Count(n => n is SemanticExpression.Local l && l.Id == ptrLoc.Id);
                        }

                        if (kStmt is SemanticStatement.Assign { Target: SemanticExpression.Local kt } && kt.Id == ptrLoc.Id)
                        {
                            stop = k + 1;
                            break;
                        }
                    }

                    if (usesInSpan == 0)
                    {
                        continue;
                    }

                    // Ensure `ptrLoc` is not live-out of `blk` when `stop == blk.Statements.Length` by checking that every other read in the method is preceded in its own block by a local definition, or `usesInSpan == totalUsesByLocal[ptrLoc.Id]`.
                    if (stop == blk.Statements.Length && usesInSpan != totalUsesByLocal.GetValueOrDefault(ptrLoc.Id))
                    {
                        var liveAcrossBlocks = false;
                        foreach (var otherBlk in method.Blocks)
                        {
                            if (otherBlk.Id == blk.Id) continue;
                            var definedInOther = false;
                            foreach (var ost in otherBlk.Statements)
                            {
                                var oRoots = ost is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var ov }
                                    ? [ov]
                                    : SemanticExpressionWalk.Roots(ost);
                                if (!definedInOther && oRoots.SelectMany(SemanticExpressionWalk.All).Any(n => n is SemanticExpression.Local l && l.Id == ptrLoc.Id))
                                {
                                    liveAcrossBlocks = true;
                                    break;
                                }

                                if (ost is SemanticStatement.Assign { Target: SemanticExpression.Local ot } && ot.Id == ptrLoc.Id)
                                {
                                    definedInOther = true;
                                }
                            }

                            if (liveAcrossBlocks) break;
                        }

                        if (liveAcrossBlocks)
                        {
                            continue;
                        }
                    }

                    freshStopExclusive = stop;
                }

                var peeledRhs = PeelPointerConversion(rhs);
                SemanticExpression? basePart = null;
                SemanticExpression? offsetPart = null;
                if (peeledRhs is SemanticExpression.Binary { Operator: "+", Left: var bl, Right: var br })
                {
                    var pbl = PeelPointerConversion(bl);
                    var pbr = PeelPointerConversion(br);
                    if (AccessPathFacts.IsBaseType(pbl.Type))
                    {
                        basePart = pbl;
                        offsetPart = br;
                    }
                    else if (AccessPathFacts.IsBaseType(pbr.Type))
                    {
                        basePart = pbr;
                        offsetPart = bl;
                    }
                }
                else if (peeledRhs is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var a0, var a1] })
                {
                    var pa0 = PeelPointerConversion(a0);
                    var pa1 = PeelPointerConversion(a1);
                    if (AccessPathFacts.IsBaseType(pa0.Type))
                    {
                        basePart = pa0;
                        offsetPart = a1;
                    }
                    else if (AccessPathFacts.IsBaseType(pa1.Type))
                    {
                        basePart = pa1;
                        offsetPart = a0;
                    }
                }

                if (basePart is null || offsetPart is null || !ManagedArrayType.IsSingleDimensional(basePart.Type))
                {
                    continue;
                }

                var checkStop = freshStopExclusive ?? blk.Statements.Length;
                // Base local must not be reassigned after `i` in the same block before the array store uses `ptrLoc`.
                if (basePart is SemanticExpression.Local baseLoc)
                {
                    var baseReassignedAfter = false;
                    for (var k = i + 1; k < checkStop; k++)
                    {
                        if (blk.Statements[k] is SemanticStatement.Assign { Target: SemanticExpression.Local bt } && bt.Id == baseLoc.Id)
                        {
                            baseReassignedAfter = true;
                            break;
                        }
                    }

                    if (baseReassignedAfter)
                    {
                        continue;
                    }
                }

                // Only snapshot an integer index local inside `offsetPart` if it is ACTUALLY reassigned after `i`
                // before `ptrLoc` is consumed (e.g. post-increment `ptr = arr + idx * stride; idx++; store(val, ptr)`).
                var lastPtrUseInBlk = -1;
                for (var k = i + 1; k < checkStop; k++)
                {
                    var kStmt = blk.Statements[k];
                    var kRoots = kStmt is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var kv }
                        ? [kv]
                        : SemanticExpressionWalk.Roots(kStmt);
                    if (kRoots.SelectMany(SemanticExpressionWalk.All).Any(n => n is SemanticExpression.Local l && l.Id == ptrLoc.Id))
                    {
                        lastPtrUseInBlk = k;
                    }
                }

                var ptrUsedOutsideBlk = freshStopExclusive is null
                    && method.Blocks.Any(ob => ob.Id != blk.Id
                        && ob.Statements.SelectMany(SemanticExpressionWalk.All).Any(n => n is SemanticExpression.Local l && l.Id == ptrLoc.Id));
                var mutationScanEnd = ptrUsedOutsideBlk ? checkStop : (lastPtrUseInBlk + 1);
                var reassignedAfterPtrDef = new HashSet<int>();
                for (var k = i + 1; k < mutationScanEnd; k++)
                {
                    if (blk.Statements[k] is SemanticStatement.Assign { Target: SemanticExpression.Local mutLoc })
                    {
                        reassignedAfterPtrDef.Add(mutLoc.Id);
                    }
                }

                List<SemanticExpression.Local>? mutatedIndices = null;
                var seenMutated = new HashSet<int>();
                foreach (var sub in SemanticExpressionWalk.All(offsetPart))
                {
                    if (sub is SemanticExpression.Local idxLoc
                        && !byteInductions.ContainsKey(idxLoc.Id)
                        && reassignedAfterPtrDef.Contains(idxLoc.Id)
                        && idxLoc.Type is TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.Unknown
                        && seenMutated.Add(idxLoc.Id))
                    {
                        (mutatedIndices ??= []).Add(idxLoc);
                    }
                }

                if (mutatedIndices is null && freshStopExclusive is null)
                {
                    continue;
                }

                var ptrType = ptrLoc.Type is TypeConstraint.Integer { Width: 64 } or TypeConstraint.NativePointer
                    ? ptrLoc.Type
                    : new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, ptrLoc.Evidence);
                (candidates ??= [])[i] = (basePart, offsetPart, mutatedIndices ?? [], ptrType, freshStopExclusive);
            }

            if (candidates is null)
            {
                continue;
            }

            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length + candidates.Count * 2);
            Dictionary<int, (SemanticExpression.Local FreshPtr, int StopExclusive)>? activeFresh = null;
            for (var i = 0; i < blk.Statements.Length; i++)
            {
                if (activeFresh is not null)
                {
                    foreach (var kv in activeFresh.Where(kv => i >= kv.Value.StopExclusive).Select(kv => kv.Key).ToList())
                    {
                        activeFresh.Remove(kv);
                    }
                }

                var st = blk.Statements[i];
                if (activeFresh is { Count: > 0 })
                {
                    st = SemanticExpressionRewrite.StatementReads(st, e =>
                        e is SemanticExpression.Local l && activeFresh.TryGetValue(l.Id, out var af) && i < af.StopExclusive
                            ? af.FreshPtr
                            : e);
                }

                if (candidates.TryGetValue(i, out var cand)
                    && st is SemanticStatement.Assign { Target: SemanticExpression.Local ptrLoc } assign)
                {
                    var snapMap = new Dictionary<int, SemanticExpression.Local>(cand.MutatedIndices.Count);
                    foreach (var origIdx in cand.MutatedIndices)
                    {
                        var snap = new SemanticExpression.Local(nextLocal++, null, origIdx.Type, origIdx.Evidence);
                        snapMap[origIdx.Id] = snap;
                        stmts.Add(new SemanticStatement.Assign(snap, origIdx, assign.Evidence));
                    }

                    var snappedOffset = snapMap.Count == 0
                        ? cand.OffsetExpr
                        : SemanticExpressionRewrite.Expression(cand.OffsetExpr, e =>
                            e is SemanticExpression.Local l && snapMap.TryGetValue(l.Id, out var s)
                                ? s with { Type = l.Type }
                                : e);
                    var newRhs = new SemanticExpression.Binary("+", cand.BaseExpr, snappedOffset, cand.PtrType, assign.Evidence);
                    if (cand.FreshStopExclusive is { } stopExcl)
                    {
                        var freshPtr = new SemanticExpression.Local(nextLocal++, null, cand.PtrType, ptrLoc.Evidence);
                        (activeFresh ??= [])[ptrLoc.Id] = (freshPtr, stopExcl);
                        stmts.Add(assign with { Target = freshPtr, Value = newRhs });
                    }
                    else
                    {
                        var newPtrLoc = ptrLoc with { Type = cand.PtrType };
                        updatedPtrTypes[ptrLoc.Id] = cand.PtrType;
                        stmts.Add(assign with { Target = newPtrLoc, Value = newRhs });
                    }

                    folded++;
                    continue;
                }

                stmts.Add(st);
            }

            rewritten[blk.Id] = blk with { Statements = stmts.ToImmutable() };
        }

        if (rewritten.Count == 0)
        {
            return (method, 0);
        }

        if (updatedPtrTypes.Count > 0)
        {
            foreach (var blk in method.Blocks)
            {
                var curBlk = rewritten.GetValueOrDefault(blk.Id, blk);
                var anyUpd = false;
                var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(curBlk.Statements.Length);
                foreach (var st in curBlk.Statements)
                {
                    var nextSt = SemanticExpressionRewrite.StatementReads(st, e =>
                        e is SemanticExpression.Local l && updatedPtrTypes.TryGetValue(l.Id, out var pt)
                            ? l with { Type = pt }
                            : e);
                    if (!ReferenceEquals(nextSt, st))
                    {
                        anyUpd = true;
                    }

                    stmts.Add(nextSt);
                }

                if (anyUpd)
                {
                    rewritten[blk.Id] = curBlk with { Statements = stmts.ToImmutable() };
                }
            }
        }

        return (SemanticReachability.WithBlocks(method, method.Blocks.Select(b => rewritten.GetValueOrDefault(b.Id, b))), folded);
    }

    private static bool TryExtractFromCompoundInsertOrSplat(
        SemanticExpression expr,
        int byteOffset,
        int byteWidth,
        TypeConstraint targetType,
        AddressEvaluator? evaluator,
        AccessPathResolver? resolver,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        TypeKey context,
        int pointerSize,
        EvidenceSet evidence,
        out SemanticExpression extracted,
        JointAnalysisState? state = null,
        IStaticFieldLookup? staticLookup = null,
        int depth = 0)
    {
        extracted = default!;
        if (depth > 12)
        {
            return false;
        }

        var cur = expr is SemanticExpression.Local loc
            && singleDefs.TryGetValue(loc.Id, out var def)
            && IsMemorySourceUnmodifiedAtUse(loc.Id, def, evaluator?.Use, state?.Method)
            ? def
            : expr;

        if (cur is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.ext",
                Arguments: [var extVn, var extVm, var extImm]
            }
            && SemanticConstants.TryInt64(extImm, out var extShift)
            && extShift is >= 0 and <= 16
            && byteOffset >= 0
            && byteOffset + byteWidth <= 16)
        {
            var shiftedStart = (int)extShift + byteOffset;
            if (shiftedStart + byteWidth <= 16)
            {
                return TryExtractTypedByteSliceFromWideValue(extVn, null, shiftedStart, byteWidth, targetType, evaluator, resolver, lookup, singleDefs, context, pointerSize, evidence, out extracted, state, staticLookup);
            }

            if (shiftedStart >= 16)
            {
                return TryExtractTypedByteSliceFromWideValue(extVm, null, shiftedStart - 16, byteWidth, targetType, evaluator, resolver, lookup, singleDefs, context, pointerSize, evidence, out extracted, state, staticLookup);
            }
        }

        if (cur is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.lane_splat",
                Arguments: [var splatVal, ..]
            } splatIntr)
        {
            var laneW = splatIntr.AccessWidth > 0 ? splatIntr.AccessWidth : (UnifiedMemoryFacts.Width(splatVal.Type, pointerSize) ?? byteWidth);
            if (laneW == byteWidth && byteOffset % byteWidth == 0)
            {
                extracted = splatVal;
                return true;
            }
        }

        if (cur is SemanticExpression.RuntimeIntrinsic
            {
                Name: "insert.compound_part",
                Arguments: [var agg, var idxArg, var insVal]
            } insIntr
            && SemanticConstants.TryInt64(idxArg, out var laneIdx))
        {
            var insW = insIntr.AccessWidth > 0
                ? insIntr.AccessWidth
                : UnifiedMemoryFacts.FieldByteWidth(insVal.Type, lookup, context, pointerSize) ?? 4;
            var insStart = (int)(laneIdx * insW);
            var insEnd = insStart + insW;
            if (byteOffset == insStart && byteWidth == insW)
            {
                extracted = insVal;
                return true;
            }

            if (byteOffset >= insStart && byteOffset + byteWidth <= insEnd)
            {
                var relInsOff = byteOffset - insStart;
                if (BitSliceAlgebra.TryExtractExpressionSlice(insVal, relInsOff, byteWidth, targetType, evidence, singleDefs, lookup, context, pointerSize, out extracted))
                {
                    return true;
                }

                if (UnifiedMemoryFacts.FieldByteWidth(insVal.Type, lookup, context, pointerSize) is (1 or 2 or 4) and var insValBytes
                    && relInsOff >= insValBytes)
                {
                    extracted = UnifiedMemoryFacts.BuildZeroOrDefaultForType(targetType, lookup, context, evidence);
                    return true;
                }

                return false;
            }

            if (byteOffset + byteWidth <= insStart || byteOffset >= insEnd)
            {
                return TryExtractFromCompoundInsertOrSplat(agg, byteOffset, byteWidth, targetType, evaluator, resolver, lookup, singleDefs, context, pointerSize, evidence, out extracted, state, staticLookup, depth + 1);
            }
        }

        if (UnifiedMemoryFacts.IsZeroOrDefaultExpression(cur))
        {
            extracted = UnifiedMemoryFacts.BuildZeroOrDefaultForType(targetType, lookup, context, evidence);
            return true;
        }

        if (byteOffset == 0
            && !EvaluationEffects.AnyObservable(cur)
            && cur is not SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "insert.compound_part" or "arm64.ext" }
            && UnifiedMemoryFacts.FieldByteWidth(cur.Type, lookup, context, pointerSize) == byteWidth)
        {
            extracted = cur;
            return true;
        }

        return false;
    }

    private static bool HasAnyOverlappingUnionField(
        TypeKey owner,
        long rangeStart,
        int rangeWidth,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize)
    {
        var rangeEnd = rangeStart + rangeWidth;
        var scanFrom = Math.Max(0L, rangeStart - 16);
        for (var off = scanFrom; off < rangeEnd; off++)
        {
            var atOff = lookup.InstanceFieldsAt(owner, off, context);
            for (var i = 0; i < atOff.Count; i++)
            {
                var fw = UnifiedMemoryFacts.FieldByteWidth(atOff[i].Type, lookup, context, pointerSize) ?? 1;
                if (off + fw > rangeStart && off < rangeEnd)
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool CanDirectCoerceStoredValue(
        SemanticExpression storedVal,
        TypeConstraint targetType,
        AddressEvaluator evaluator,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize,
        SemanticMethod? method,
        out SemanticExpression effectiveStoredVal)
    {
        effectiveStoredVal = storedVal;
        if (targetType is not TypeConstraint.ManagedValue { Type: var dstVt }
            || BitSliceAlgebra.IsPrimitiveSystemValueType(dstVt)
            || lookup.DirectBaseType(dstVt) is { Namespace: "System", Name: "Enum" }
            || lookup.FindInstanceField(dstVt, 0, context) is { Key.Name: "value__" }
            || UnifiedMemoryFacts.TryUnwrapSingleFieldIso(dstVt, lookup, context, pointerSize, out _))
        {
            return true;
        }

        if (TypeConstraintShape.Same(storedVal.Type, targetType)
            || AccessPathTyping.Fits(storedVal.Type, targetType, pointerSize)
            || UnifiedMemoryFacts.IsZeroOrDefaultExpression(storedVal))
        {
            return true;
        }

        if (storedVal is SemanticExpression.Local sLoc
            && singleDefs.TryGetValue(sLoc.Id, out var sDef)
            && (TypeConstraintShape.Same(sDef.Type, targetType) || AccessPathTyping.Fits(sDef.Type, targetType, pointerSize))
            && IsMemorySourceUnmodifiedAtUse(sLoc.Id, sDef, evaluator.Use, method))
        {
            effectiveStoredVal = sDef;
            return true;
        }

        return false;
    }

    private static bool IsMemorySourceUnmodifiedAtUse(
        int localId,
        SemanticExpression defExpr,
        (int Block, int Index)? useSite,
        SemanticMethod? method)
    {
        static bool IsLocalValueOnlyRoot(SemanticExpression expr)
        {
            var cur = JointAnalysisState.PeelAddressCasts(expr);
            while (cur is SemanticExpression.Field { IsStatic: false, Receiver: { } r })
            {
                cur = r;
            }

            return cur is SemanticExpression.Local { Type: TypeConstraint.ManagedValue }
                or SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue };
        }

        var readsHeapOrPointerMemory = SemanticExpressionWalk.All(defExpr).Any(n =>
            (n is SemanticExpression.Field { IsStatic: false } fld && !IsLocalValueOnlyRoot(fld))
            || n is SemanticExpression.ArrayElement
            || n is SemanticExpression.Dereference
            || n is SemanticExpression.Call
            || (n is SemanticExpression.RuntimeIntrinsic ri
                && ((ri.Name is "load.unknown" or "load.compound" && (ri.Arguments.IsEmpty || !IsLocalValueOnlyRoot(ri.Arguments[0])))
                    || ri.Name.StartsWith("call.", StringComparison.Ordinal))));

        var readsAnyLocalValue = !readsHeapOrPointerMemory && SemanticExpressionWalk.All(defExpr).Any(n =>
            n is SemanticExpression.Field { IsStatic: false }
            || (n is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" }));

        if (!readsHeapOrPointerMemory && !readsAnyLocalValue)
        {
            return true;
        }

        if (useSite is not (var blkId, var useIdx) || method is null)
        {
            return !readsHeapOrPointerMemory && !readsAnyLocalValue;
        }

        var cache = GetMethodStabilityCache(method);
        if (!cache.BlocksById.TryGetValue(blkId, out var blk) || useIdx < 0 || useIdx > blk.Statements.Length)
        {
            return false;
        }

        var byRefLocals = cache.ByRefLocals;
        var defLocals = SemanticExpressionWalk.All(defExpr).OfType<SemanticExpression.Local>().Select(l => l.Id).ToHashSet();
        if (!readsHeapOrPointerMemory && defLocals.Overlaps(byRefLocals))
        {
            readsHeapOrPointerMemory = true;
        }

        static SemanticExpression.Local? TryGetNonEscapingLocalValueTarget(SemanticStatement s, IReadOnlySet<int> escaped)
        {
            if (s is SemanticStatement.Assign { Target: SemanticExpression.Field fldTgt })
            {
                SemanticExpression cur = fldTgt;
                while (cur is SemanticExpression.Field { IsStatic: false, Receiver: { } r }) cur = r;
                if (cur is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } mvLoc && !escaped.Contains(mvLoc.Id))
                {
                    return mvLoc;
                }
            }
            else if (s is SemanticStatement.StoreIntrinsic stIntr
                && UnifiedMemoryFacts.StoreBaseIndex(stIntr) is { } bIdx
                && bIdx < stIntr.Arguments.Length
                && JointAnalysisState.PeelAddressCasts(stIntr.Arguments[bIdx]) is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } sLoc
                && !escaped.Contains(sLoc.Id))
            {
                return sLoc;
            }

            return null;
        }

        for (var i = useIdx - 1; i >= 0; i--)
        {
            var st = blk.Statements[i];
            if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tgt } && tgt.Id == localId)
            {
                return true;
            }

            if (st is SemanticStatement.MemoryFence)
            {
                return false;
            }

            if (st is SemanticStatement.StoreIntrinsic || st is SemanticStatement.Assign { Target: not SemanticExpression.Local })
            {
                if (TryGetNonEscapingLocalValueTarget(st, byRefLocals) is { } localTarget)
                {
                    if (defLocals.Contains(localTarget.Id))
                    {
                        return false;
                    }
                }
                else if (readsHeapOrPointerMemory)
                {
                    return false;
                }
            }

            var wr = SemanticVariableWrites.Of(st);
            if (wr.Locals.Overlaps(defLocals))
            {
                return false;
            }

            if (readsHeapOrPointerMemory && SemanticExpressionWalk.All(st).Any(n =>
                (n is SemanticExpression.Call c && !KnownPureCalls.IsPure(c))
                || (n is SemanticExpression.RuntimeIntrinsic ri && ri.Name.StartsWith("call.", StringComparison.Ordinal))))
            {
                return false;
            }
        }

        return !readsHeapOrPointerMemory || cache.GetStability().IsStableAt(localId, defExpr, blkId, useIdx);
    }

    private sealed class MethodStabilityCache
    {
        private readonly SemanticMethod _method;
        private readonly int _blockCount;
        private readonly SemanticBlock? _firstBlock;
        private readonly SemanticBlock? _lastBlock;
        private HashSet<int>? _byRefLocals;
        private SemanticValueStability? _stability;
        public Dictionary<int, SemanticBlock> BlocksById { get; }

        public MethodStabilityCache(SemanticMethod method)
        {
            _method = method;
            _blockCount = method.Blocks.Count;
            _firstBlock = _blockCount > 0 ? method.Blocks[0] : null;
            _lastBlock = _blockCount > 0 ? method.Blocks[^1] : null;
            BlocksById = new Dictionary<int, SemanticBlock>(_blockCount);
            for (var i = 0; i < _blockCount; i++)
            {
                var b = method.Blocks[i];
                BlocksById[b.Id] = b;
            }
        }

        public bool Matches(SemanticMethod method) =>
            method.Blocks.Count == _blockCount
            && (_blockCount == 0
                || (ReferenceEquals(method.Blocks[0], _firstBlock) && ReferenceEquals(method.Blocks[^1], _lastBlock)));

        public HashSet<int> ByRefLocals =>
            _byRefLocals ??= SemanticDefinitions.ByRefArguments(_method);

        public SemanticValueStability GetStability() =>
            _stability ??= new SemanticValueStability(_method);
    }

    private static readonly ConditionalWeakTable<SemanticMethod, MethodStabilityCache> s_stabilityCache = new();

    private static MethodStabilityCache GetMethodStabilityCache(SemanticMethod method)
    {
        if (s_stabilityCache.TryGetValue(method, out var existing) && existing.Matches(method))
        {
            return existing;
        }

        var created = new MethodStabilityCache(method);
        s_stabilityCache.AddOrUpdate(method, created);
        return created;
    }
}
