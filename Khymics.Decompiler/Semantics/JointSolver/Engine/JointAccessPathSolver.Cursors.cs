using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static partial class JointAccessPathSolver
{
    private static bool TryDecomposeCursorStep(
        SemanticExpression rhs,
        int cursorLocalId,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        out long stepBytes)
    {
        stepBytes = 0;
        var cur = JointAnalysisState.PeelAddressCasts(rhs);
        if (cur is SemanticExpression.Local loc && loc.Id != cursorLocalId && singleDefs.TryGetValue(loc.Id, out var def))
        {
            cur = JointAnalysisState.PeelAddressCasts(def);
        }

        if (cur is SemanticExpression.Local self && self.Id == cursorLocalId)
        {
            stepBytes = 0;
            return true;
        }

        if (cur is SemanticExpression.Binary { Operator: "+" or "-", Left: var lhs, Right: var rhsOp } bin)
        {
            if (JointAnalysisState.PeelAddressCasts(lhs) is SemanticExpression.Local bLoc && bLoc.Id == cursorLocalId
                && SymbolicAddressLattice.TryEvaluateConstantInt64(rhsOp, singleDefs, out var d))
            {
                stepBytes = bin.Operator == "-" ? -d : d;
                return true;
            }

            if (bin.Operator == "+"
                && JointAnalysisState.PeelAddressCasts(rhsOp) is SemanticExpression.Local rLoc && rLoc.Id == cursorLocalId
                && SymbolicAddressLattice.TryEvaluateConstantInt64(lhs, singleDefs, out var ld))
            {
                stepBytes = ld;
                return true;
            }
        }

        if (cur is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add" or WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback,
                Arguments: [var pArg0, var pArg1, ..]
            } stepIntr)
        {
            if (JointAnalysisState.PeelAddressCasts(pArg0) is SemanticExpression.Local pbLoc && pbLoc.Id == cursorLocalId
                && SymbolicAddressLattice.TryEvaluateConstantInt64(pArg1, singleDefs, out var pd))
            {
                stepBytes = pd;
                return true;
            }

            if (stepIntr.Name is "ptr.add" or "arm64.add"
                && JointAnalysisState.PeelAddressCasts(pArg1) is SemanticExpression.Local pbLoc2 && pbLoc2.Id == cursorLocalId
                && SymbolicAddressLattice.TryEvaluateConstantInt64(pArg0, singleDefs, out var pd2))
            {
                stepBytes = pd2;
                return true;
            }
        }

        return false;
    }

    private static bool TryDecomposeArrayCursorInit(
        SemanticExpression rhs,
        SemanticBlock initBlock,
        int stmtIdx,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize,
        int vectorOffset,
        out SemanticExpression arrayExpr,
        out long offsetFromArray,
        out TypeConstraint elementType,
        out int elementBytes,
        out SemanticExpression? scaledInitIndex)
    {
        arrayExpr = default!;
        offsetFromArray = 0;
        elementType = default!;
        elementBytes = 0;
        scaledInitIndex = null;

        SemanticExpression? FindPrecedingSameBlockDef(int localId)
        {
            for (var i = stmtIdx - 1; i >= 0; i--)
            {
                if (initBlock.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local tl, Value: var tv }
                    && tl.Id == localId)
                {
                    return tv;
                }
            }

            return null;
        }

        var cur = JointAnalysisState.PeelAddressCasts(rhs);
        long totalOff = 0;
        SemanticExpression? rawScaledTerm = null;

        for (var d = 0; d < 8; d++)
        {
            if (cur is SemanticExpression.Local loc && !ManagedArrayType.IsSingleDimensional(loc.Type))
            {
                if (singleDefs.TryGetValue(loc.Id, out var def))
                {
                    cur = JointAnalysisState.PeelAddressCasts(def);
                    continue;
                }

                if (FindPrecedingSameBlockDef(loc.Id) is { } precDef)
                {
                    cur = JointAnalysisState.PeelAddressCasts(precDef);
                    continue;
                }
            }
            else if (cur is SemanticExpression.Local arrTypedLoc
                && ManagedArrayType.IsSingleDimensional(arrTypedLoc.Type)
                && ((singleDefs.TryGetValue(arrTypedLoc.Id, out var precArrDef) && precArrDef is not null)
                    || FindPrecedingSameBlockDef(arrTypedLoc.Id) is { } precArrDefSame && (precArrDef = precArrDefSame) is not null)
                && (precArrDef is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" }
                    || precArrDef is SemanticExpression.Binary { Operator: "+" }))
            {
                cur = JointAnalysisState.PeelAddressCasts(precArrDef);
                continue;
            }

            if (cur is SemanticExpression.Binary { Operator: "+" or "-", Left: var bl, Right: var br } bin)
            {
                if (SymbolicAddressLattice.TryEvaluateConstantInt64(br, singleDefs, out var rc))
                {
                    totalOff += bin.Operator == "-" ? -rc : rc;
                    cur = JointAnalysisState.PeelAddressCasts(bl);
                    continue;
                }

                if (bin.Operator == "+" && SymbolicAddressLattice.TryEvaluateConstantInt64(bl, singleDefs, out var lc))
                {
                    totalOff += lc;
                    cur = JointAnalysisState.PeelAddressCasts(br);
                    continue;
                }

                if (bin.Operator == "+" && rawScaledTerm is null)
                {
                    if (LooksLikeScaledIntTerm(br))
                    {
                        rawScaledTerm = br;
                        cur = JointAnalysisState.PeelAddressCasts(bl);
                        continue;
                    }

                    if (LooksLikeScaledIntTerm(bl))
                    {
                        rawScaledTerm = bl;
                        cur = JointAnalysisState.PeelAddressCasts(br);
                        continue;
                    }
                }
            }

            if (cur is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var al, var ar] })
            {
                if (SymbolicAddressLattice.TryEvaluateConstantInt64(ar, singleDefs, out var ac))
                {
                    totalOff += ac;
                    cur = JointAnalysisState.PeelAddressCasts(al);
                    continue;
                }

                if (SymbolicAddressLattice.TryEvaluateConstantInt64(al, singleDefs, out var alc))
                {
                    totalOff += alc;
                    cur = JointAnalysisState.PeelAddressCasts(ar);
                    continue;
                }

                if (rawScaledTerm is null)
                {
                    if (LooksLikeScaledIntTerm(ar))
                    {
                        rawScaledTerm = ar;
                        cur = JointAnalysisState.PeelAddressCasts(al);
                        continue;
                    }

                    if (LooksLikeScaledIntTerm(al))
                    {
                        rawScaledTerm = al;
                        cur = JointAnalysisState.PeelAddressCasts(ar);
                        continue;
                    }
                }
            }

            break;
        }

        SemanticExpression UnwrapSingleDefInt(SemanticExpression e)
        {
            var p = JointAnalysisState.PeelIntCasts(e);
            if (p is SemanticExpression.Local l && singleDefs.TryGetValue(l.Id, out var d))
            {
                p = JointAnalysisState.PeelIntCasts(d);
            }

            return p;
        }

        bool LooksLikeScaledIntTerm(SemanticExpression e) =>
            UnwrapSingleDefInt(e) is SemanticExpression.Binary { Operator: "*" or "<<" };

        if (!ManagedArrayType.IsSingleDimensional(cur.Type)
            || totalOff < 0
            || !ManagedArrayType.TryElement(cur.Type, out var rawElem))
        {
            return false;
        }

        var refined = ArrayAddressing.RefineValueElement(rawElem, lookup, context);
        if (!ArrayAddressing.TryElementStride(refined, lookup, context, out var stride, pointerSize) || stride <= 0)
        {
            return false;
        }

        if (rawScaledTerm is not null)
        {
            var pTerm = UnwrapSingleDefInt(rawScaledTerm);
            SemanticExpression? unscaled = null;
            if (pTerm is SemanticExpression.Binary { Operator: "*", Left: var ml, Right: var mr })
            {
                if (SymbolicAddressLattice.TryEvaluateConstantInt64(mr, singleDefs, out var mrc) && mrc == stride)
                {
                    unscaled = UnwrapSingleDefInt(ml);
                }
                else if (SymbolicAddressLattice.TryEvaluateConstantInt64(ml, singleDefs, out var mlc) && mlc == stride)
                {
                    unscaled = UnwrapSingleDefInt(mr);
                }
            }
            else if (pTerm is SemanticExpression.Binary { Operator: "<<", Left: var sl, Right: var sr }
                && SymbolicAddressLattice.TryEvaluateConstantInt64(sr, singleDefs, out var sh)
                && sh is >= 0 and <= 16
                && (1L << (int)sh) == stride)
            {
                unscaled = UnwrapSingleDefInt(sl);
            }

            if (unscaled is not (SemanticExpression.Local or SemanticExpression.Parameter)
                || EvaluationEffects.AnyObservable(unscaled))
            {
                return false;
            }

            scaledInitIndex = unscaled;
        }

        arrayExpr = cur;
        offsetFromArray = totalOff;
        elementType = refined;
        elementBytes = (int)stride;
        return true;
    }

    private static bool TryLinearOffsetFromSet(
        SemanticExpression expr,
        Dictionary<int, long> knownBases,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        out long totalOffset)
    {
        totalOffset = 0;
        var cur = JointAnalysisState.PeelAddressCasts(expr);
        long acc = 0;
        for (var d = 0; d < 6; d++)
        {
            if (cur is SemanticExpression.Local loc && knownBases.TryGetValue(loc.Id, out var baseOff))
            {
                totalOffset = baseOff + acc;
                return true;
            }

            if (cur is SemanticExpression.Binary { Operator: "+" or "-", Left: var bl, Right: var br } bin)
            {
                if (SymbolicAddressLattice.TryEvaluateConstantInt64(br, singleDefs, out var rc))
                {
                    acc += bin.Operator == "-" ? -rc : rc;
                    cur = JointAnalysisState.PeelAddressCasts(bl);
                    continue;
                }

                if (bin.Operator == "+" && SymbolicAddressLattice.TryEvaluateConstantInt64(bl, singleDefs, out var lc))
                {
                    acc += lc;
                    cur = JointAnalysisState.PeelAddressCasts(br);
                    continue;
                }
            }

            if (cur is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var al, var ar] })
            {
                if (SymbolicAddressLattice.TryEvaluateConstantInt64(ar, singleDefs, out var ac))
                {
                    acc += ac;
                    cur = JointAnalysisState.PeelAddressCasts(al);
                    continue;
                }

                if (SymbolicAddressLattice.TryEvaluateConstantInt64(al, singleDefs, out var alc))
                {
                    acc += alc;
                    cur = JointAnalysisState.PeelAddressCasts(ar);
                    continue;
                }
            }

            if (cur is SemanticExpression.RuntimeIntrinsic { Name: "ptr.subtract" or "arm64.sub", Arguments: [var sl, var sr] }
                && SymbolicAddressLattice.TryEvaluateConstantInt64(sr, singleDefs, out var sc))
            {
                acc -= sc;
                cur = JointAnalysisState.PeelAddressCasts(sl);
                continue;
            }

            break;
        }

        return false;
    }

    private static bool TryMatchDerivedCursorAddress(
        ImmutableArray<SemanticExpression> addrArgs,
        Dictionary<int, long> derivedOffsets,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        out long totalDisp)
    {
        totalDisp = 0;
        if (addrArgs.Length is not (1 or 2))
        {
            return false;
        }

        long extra = 0;
        if (addrArgs.Length == 2 && !SymbolicAddressLattice.TryEvaluateConstantInt64(addrArgs[1], singleDefs, out extra))
        {
            return false;
        }

        if (!TryLinearOffsetFromSet(addrArgs[0], derivedOffsets, singleDefs, out var baseDisp))
        {
            return false;
        }

        totalDisp = baseDisp + extra;
        return true;
    }

    private static bool AllCursorUsesAreProjectable(
        SemanticMethod method,
        int cursorId,
        int initBlockId,
        IReadOnlyList<CursorStep> stepSites,
        Dictionary<int, long> derivedOffsets,
        HashSet<int> stepTempLocals,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        SemanticExpression arrayExpr,
        long initOffsetFromArray,
        long counterInitVal,
        int vectorOffset,
        int stride,
        int pointerSize,
        IInstanceFieldLookup lookup,
        TypeKey context,
        bool allowNegativeInitialIndex = false)
    {
        var maxPositiveStep = stepSites.Where(s => s.StepBytes > 0).Select(s => s.StepBytes).DefaultIfEmpty(0L).Max();
        var sawRealMemoryAccess = false;
        foreach (var blk in method.Blocks)
        {
            var allowLookbehindInBlock = (blk.Id != initBlockId && maxPositiveStep > 0) || allowNegativeInitialIndex;
            var lookbehindAllowance = allowNegativeInitialIndex ? Math.Max(maxPositiveStep, stride) : maxPositiveStep;
            foreach (var stmt in blk.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local aTgt })
                {
                    if (aTgt.Id == cursorId || stepTempLocals.Contains(aTgt.Id) || derivedOffsets.ContainsKey(aTgt.Id))
                    {
                        continue;
                    }
                }

                if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments: var sArgs } sIntr
                    && UnifiedMemoryFacts.StoreBaseIndex(sIntr) is { } aStart
                    && aStart >= 1 && aStart < sArgs.Length)
                {
                    // 值操作数绝不可将游标指针自身当作数据写出
                    for (var v = 0; v < aStart; v++)
                    {
                        if (MentionsDerivedCursorOutsideLoad(
                            sArgs[v],
                            derivedOffsets,
                            singleDefs,
                            initOffsetFromArray,
                            vectorOffset,
                            pointerSize,
                            lookup,
                            context,
                            allowLookbehindInBlock ? lookbehindAllowance : 0L))
                        {
                            return false;
                        }
                    }

                    if (MentionsAnyLocal(sArgs[aStart..], derivedOffsets))
                    {
                        var minAllowedBase = allowLookbehindInBlock ? vectorOffset - lookbehindAllowance : vectorOffset;
                        if (!TryMatchDerivedCursorAddress(sArgs[aStart..], derivedOffsets, singleDefs, out var sDisp)
                            || initOffsetFromArray + sDisp < minAllowedBase)
                        {
                            return false;
                        }

                        sawRealMemoryAccess = true;
                    }

                    continue;
                }

                if (stmt is SemanticStatement.Assign { Target: var pLhs, Value: var pRhs }
                    && MentionsAnyLocal([pLhs], derivedOffsets)
                    && AccessPathResolver.IsArrayLength(pLhs))
                {
                    return false;
                }

                foreach (var root in SemanticExpressionWalk.Roots(stmt))
                {
                    if (!ValidateCursorExprTree(
                        root,
                        derivedOffsets,
                        singleDefs,
                        arrayExpr,
                        initOffsetFromArray,
                        counterInitVal,
                        vectorOffset,
                        stride,
                        pointerSize,
                        lookup,
                        context,
                        allowLookbehindInBlock ? lookbehindAllowance : 0L,
                        ref sawRealMemoryAccess))
                    {
                        return false;
                    }
                }
            }
        }

        return sawRealMemoryAccess;
    }

    private static bool MentionsAnyLocal(ImmutableArray<SemanticExpression> exprs, Dictionary<int, long> localSet) =>
        exprs.Any(e => SemanticExpressionWalk.All(e).Any(n => n is SemanticExpression.Local l && localSet.ContainsKey(l.Id)));

    private static bool MentionsDerivedCursorOutsideLoad(
        SemanticExpression expr,
        Dictionary<int, long> derivedOffsets,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        long initOffsetFromArray,
        int vectorOffset,
        int pointerSize,
        IInstanceFieldLookup lookup,
        TypeKey context,
        long lookbehindAllowance = 0L)
    {
        var dummy = false;
        return !ValidateCursorExprTree(
            expr,
            derivedOffsets,
            singleDefs,
            null,
            initOffsetFromArray,
            0,
            vectorOffset,
            1,
            pointerSize,
            lookup,
            context,
            lookbehindAllowance,
            ref dummy);
    }

    private static bool ValidateCursorExprTree(
        SemanticExpression expr,
        Dictionary<int, long> derivedOffsets,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        SemanticExpression? arrayExpr,
        long initOffsetFromArray,
        long counterInitVal,
        int vectorOffset,
        int stride,
        int pointerSize,
        IInstanceFieldLookup lookup,
        TypeKey context,
        long lookbehindAllowance,
        ref bool sawAccess)
    {
        if (!SemanticExpressionWalk.All(expr).Any(n => n is SemanticExpression.Local l && derivedOffsets.ContainsKey(l.Id)))
        {
            return true;
        }

        if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: var lArgs }
            && lArgs.Length is 1 or 2
            && TryMatchDerivedCursorAddress(lArgs, derivedOffsets, singleDefs, out var lDisp)
            && initOffsetFromArray + lDisp >= vectorOffset - lookbehindAllowance)
        {
            sawAccess = true;
            return true;
        }

        if (arrayExpr is not null
            && expr is SemanticExpression.Binary
            {
                Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u"
            } cmp
            && CanRewriteCursorComparison(cmp, derivedOffsets, singleDefs, arrayExpr, initOffsetFromArray, counterInitVal, stride))
        {
            return true;
        }

        if (TryComputePrematureCursorLvalueOffset(
            expr,
            derivedOffsets,
            singleDefs,
            initOffsetFromArray,
            vectorOffset,
            pointerSize,
            lookup,
            context,
            out _,
            out _))
        {
            sawAccess = true;
            return true;
        }

        switch (expr)
        {
            case SemanticExpression.Unary u:
                return ValidateCursorExprTree(u.Operand, derivedOffsets, singleDefs, arrayExpr, initOffsetFromArray, counterInitVal, vectorOffset, stride, pointerSize, lookup, context, lookbehindAllowance, ref sawAccess);
            case SemanticExpression.Binary b:
                return ValidateCursorExprTree(b.Left, derivedOffsets, singleDefs, arrayExpr, initOffsetFromArray, counterInitVal, vectorOffset, stride, pointerSize, lookup, context, lookbehindAllowance, ref sawAccess)
                    && ValidateCursorExprTree(b.Right, derivedOffsets, singleDefs, arrayExpr, initOffsetFromArray, counterInitVal, vectorOffset, stride, pointerSize, lookup, context, lookbehindAllowance, ref sawAccess);
            case SemanticExpression.Call c:
                if (c.Receiver is not null && !ValidateCursorExprTree(c.Receiver, derivedOffsets, singleDefs, arrayExpr, initOffsetFromArray, counterInitVal, vectorOffset, stride, pointerSize, lookup, context, lookbehindAllowance, ref sawAccess))
                {
                    return false;
                }

                if (c.StructureReturn is not null && !ValidateCursorExprTree(c.StructureReturn, derivedOffsets, singleDefs, arrayExpr, initOffsetFromArray, counterInitVal, vectorOffset, stride, pointerSize, lookup, context, lookbehindAllowance, ref sawAccess))
                {
                    return false;
                }

                foreach (var a in c.Arguments)
                {
                    if (!ValidateCursorExprTree(a, derivedOffsets, singleDefs, arrayExpr, initOffsetFromArray, counterInitVal, vectorOffset, stride, pointerSize, lookup, context, lookbehindAllowance, ref sawAccess))
                    {
                        return false;
                    }
                }

                return true;
            case SemanticExpression.NewObject n:
                foreach (var a in n.Arguments)
                {
                    if (!ValidateCursorExprTree(a, derivedOffsets, singleDefs, arrayExpr, initOffsetFromArray, counterInitVal, vectorOffset, stride, pointerSize, lookup, context, lookbehindAllowance, ref sawAccess))
                    {
                        return false;
                    }
                }

                return true;
            case SemanticExpression.NewArray na:
                if (!ValidateCursorExprTree(na.Length, derivedOffsets, singleDefs, arrayExpr, initOffsetFromArray, counterInitVal, vectorOffset, stride, pointerSize, lookup, context, lookbehindAllowance, ref sawAccess))
                {
                    return false;
                }

                foreach (var el in na.ExtraLengths)
                {
                    if (!ValidateCursorExprTree(el, derivedOffsets, singleDefs, arrayExpr, initOffsetFromArray, counterInitVal, vectorOffset, stride, pointerSize, lookup, context, lookbehindAllowance, ref sawAccess))
                    {
                        return false;
                    }
                }

                foreach (var elem in na.Elements)
                {
                    if (!ValidateCursorExprTree(elem, derivedOffsets, singleDefs, arrayExpr, initOffsetFromArray, counterInitVal, vectorOffset, stride, pointerSize, lookup, context, lookbehindAllowance, ref sawAccess))
                    {
                        return false;
                    }
                }

                return true;
            case SemanticExpression.RuntimeIntrinsic ri when ri.Name is not ("load.unknown" or "load.compound" or "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub"):
                if (ri.StructureReturn is not null && !ValidateCursorExprTree(ri.StructureReturn, derivedOffsets, singleDefs, arrayExpr, initOffsetFromArray, counterInitVal, vectorOffset, stride, pointerSize, lookup, context, lookbehindAllowance, ref sawAccess))
                {
                    return false;
                }

                foreach (var a in ri.Arguments)
                {
                    if (!ValidateCursorExprTree(a, derivedOffsets, singleDefs, arrayExpr, initOffsetFromArray, counterInitVal, vectorOffset, stride, pointerSize, lookup, context, lookbehindAllowance, ref sawAccess))
                    {
                        return false;
                    }
                }

                foreach (var f in ri.FloatRegisters)
                {
                    if (!ValidateCursorExprTree(f, derivedOffsets, singleDefs, arrayExpr, initOffsetFromArray, counterInitVal, vectorOffset, stride, pointerSize, lookup, context, lookbehindAllowance, ref sawAccess))
                    {
                        return false;
                    }
                }

                return true;
            case SemanticExpression.ArrayElement ae:
                if (!ValidateCursorExprTree(ae.Array, derivedOffsets, singleDefs, arrayExpr, initOffsetFromArray, counterInitVal, vectorOffset, stride, pointerSize, lookup, context, lookbehindAllowance, ref sawAccess)
                    || !ValidateCursorExprTree(ae.Index, derivedOffsets, singleDefs, arrayExpr, initOffsetFromArray, counterInitVal, vectorOffset, stride, pointerSize, lookup, context, lookbehindAllowance, ref sawAccess))
                {
                    return false;
                }

                if (ae.Second is not null && !ValidateCursorExprTree(ae.Second, derivedOffsets, singleDefs, arrayExpr, initOffsetFromArray, counterInitVal, vectorOffset, stride, pointerSize, lookup, context, lookbehindAllowance, ref sawAccess))
                {
                    return false;
                }

                foreach (var ei in ae.ExtraIndices)
                {
                    if (!ValidateCursorExprTree(ei, derivedOffsets, singleDefs, arrayExpr, initOffsetFromArray, counterInitVal, vectorOffset, stride, pointerSize, lookup, context, lookbehindAllowance, ref sawAccess))
                    {
                        return false;
                    }
                }

                return true;
            case SemanticExpression.Field { Receiver: { } fr }:
                return ValidateCursorExprTree(fr, derivedOffsets, singleDefs, arrayExpr, initOffsetFromArray, counterInitVal, vectorOffset, stride, pointerSize, lookup, context, lookbehindAllowance, ref sawAccess);
            case SemanticExpression.Await aw:
                return ValidateCursorExprTree(aw.Expression, derivedOffsets, singleDefs, arrayExpr, initOffsetFromArray, counterInitVal, vectorOffset, stride, pointerSize, lookup, context, lookbehindAllowance, ref sawAccess);
            default:
                return false;
        }
    }

    private static bool TryComputePrematureCursorLvalueOffset(
        SemanticExpression expr,
        Dictionary<int, long> derivedOffsets,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        long initOffsetFromArray,
        int vectorOffset,
        int pointerSize,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out long dispFromCursor,
        out int accessBytes)
    {
        dispFromCursor = 0;
        accessBytes = 0;

        if (expr is SemanticExpression.Field { IsStatic: false, Key.Name: "Length", Receiver: { } lenRecv }
            && ManagedArrayType.IsArray(lenRecv.Type)
            && TryLinearOffsetFromSet(lenRecv, derivedOffsets, singleDefs, out var lenRel))
        {
            var lengthOff = ManagedArrayType.LayoutFor(pointerSize).LengthOffset;
            var total = lenRel + lengthOff;
            if (initOffsetFromArray + total < vectorOffset)
            {
                return false;
            }

            dispFromCursor = total;
            accessBytes = 4;
            return true;
        }

        var cur = expr;
        int? narrowedOuterBytes = null;
        if (cur is SemanticExpression.Unary
            {
                Operator: "cast" or "bit_cast" or "truncate",
                Operand: var castInner,
                Type: var castType
            }
            && UnifiedMemoryFacts.FieldByteWidth(castType, lookup, context, pointerSize) is (1 or 2 or 4 or 8) and var castW)
        {
            narrowedOuterBytes = castW;
            cur = castInner;
        }

        var fieldChain = new List<FieldKey>();
        while (true)
        {
            if (cur is SemanticExpression.Field { IsStatic: false, Receiver: { } fRecv, Key: var fKey }
                && !string.Equals(fKey.Name, "Length", StringComparison.Ordinal))
            {
                if (fRecv.Type is TypeConstraint.ManagedValue)
                {
                    fieldChain.Add(fKey);
                    cur = fRecv;
                    continue;
                }

                if (ManagedArrayType.IsSingleDimensional(fRecv.Type)
                    && ManagedArrayType.TryElement(fRecv.Type, out var fRawElem)
                    && ArrayAddressing.RefineValueElement(fRawElem, lookup, context) is TypeConstraint.ManagedValue { Type: var fElemVt }
                    && AccessPathFacts.SameType(fKey.DeclaringType, fElemVt))
                {
                    fieldChain.Add(fKey);
                    cur = fRecv;
                    continue;
                }
            }

            if (cur is SemanticExpression.Call
                {
                    Receiver: { } cRecv,
                    Arguments.IsEmpty: true
                } propCall
                && (propCall.InlinedField is not null
                    || propCall.Method is { Name: var mName } && mName.StartsWith("get_", StringComparison.Ordinal)))
            {
                var unwrappedRecv = cRecv is SemanticExpression.AddressOf { Target: var aoTgt } ? aoTgt : cRecv;
                if (unwrappedRecv.Type is TypeConstraint.ManagedValue { Type: var recvVt })
                {
                    var key = propCall.InlinedField
                        ?? new FieldKey(recvVt, propCall.Method!.Value.Name[4..]);
                    fieldChain.Add(key);
                    cur = unwrappedRecv;
                    continue;
                }

                if (ManagedArrayType.IsSingleDimensional(unwrappedRecv.Type)
                    && ManagedArrayType.TryElement(unwrappedRecv.Type, out var cRawElem)
                    && ArrayAddressing.RefineValueElement(cRawElem, lookup, context) is TypeConstraint.ManagedValue { Type: var cElemVt }
                    && (propCall.InlinedField is { DeclaringType: var inlDt } && AccessPathFacts.SameType(inlDt, cElemVt)
                        || propCall.Method is { DeclaringType: var mDt } && AccessPathFacts.SameType(mDt, cElemVt)))
                {
                    var key = propCall.InlinedField
                        ?? new FieldKey(cElemVt, propCall.Method!.Value.Name[4..]);
                    fieldChain.Add(key);
                    cur = unwrappedRecv;
                    continue;
                }
            }

            break;
        }

        TypeConstraint refinedElem;
        long baseCursorDisp;
        if (cur is SemanticExpression.ArrayElement { Array: var aeArr, Index: var aeIdx, Second: null, ExtraIndices.IsDefaultOrEmpty: true }
            && ManagedArrayType.IsSingleDimensional(aeArr.Type)
            && TryLinearOffsetFromSet(aeArr, derivedOffsets, singleDefs, out var arrRel)
            && SymbolicAddressLattice.TryEvaluateConstantInt64(aeIdx, singleDefs, out var constIdx)
            && ManagedArrayType.TryElement(aeArr.Type, out var rawElem))
        {
            refinedElem = ArrayAddressing.RefineValueElement(rawElem, lookup, context);
            if (!ArrayAddressing.TryElementStride(refinedElem, lookup, context, out var aeStride, pointerSize) || aeStride <= 0)
            {
                return false;
            }

            baseCursorDisp = arrRel + vectorOffset + constIdx * aeStride;
        }
        else if (fieldChain.Count > 0
            && ManagedArrayType.IsSingleDimensional(cur.Type)
            && TryLinearOffsetFromSet(cur, derivedOffsets, singleDefs, out var directRel)
            && ManagedArrayType.TryElement(cur.Type, out var directRawElem))
        {
            refinedElem = ArrayAddressing.RefineValueElement(directRawElem, lookup, context);
            baseCursorDisp = directRel;
        }
        else
        {
            return false;
        }

        long subFieldOffset = 0;
        var curType = refinedElem;
        for (var i = fieldChain.Count - 1; i >= 0; i--)
        {
            if (curType is not TypeConstraint.ManagedValue { Type: var ownerVt }
                || lookup.ValueTypeInstanceFields(ownerVt, context) is not { } vtFields)
            {
                return false;
            }

            var reqName = fieldChain[i].Name;
            var targetField = vtFields.FirstOrDefault(f => string.Equals(f.Key.Name, reqName, StringComparison.Ordinal));
            if (targetField is null || targetField.Key.Name is null)
            {
                targetField = vtFields.FirstOrDefault(f =>
                    string.Equals(f.Key.Name, "m_" + reqName, StringComparison.OrdinalIgnoreCase)
                    || string.Equals(f.Key.Name, "_" + reqName, StringComparison.OrdinalIgnoreCase));
            }

            if (targetField is null || targetField.Key.Name is null)
            {
                return false;
            }

            subFieldOffset += targetField.Offset;
            curType = targetField.Type;
        }

        var totalDisp = baseCursorDisp + subFieldOffset;
        if (initOffsetFromArray + totalDisp < vectorOffset)
        {
            return false;
        }

        var leafBytes = narrowedOuterBytes
            ?? UnifiedMemoryFacts.FieldByteWidth(expr.Type, lookup, context, pointerSize)
            ?? UnifiedMemoryFacts.FieldByteWidth(curType, lookup, context, pointerSize)
            ?? 0;
        if (leafBytes <= 0)
        {
            return false;
        }

        dispFromCursor = totalDisp;
        accessBytes = leafBytes;
        return true;
    }

    private static SemanticExpression? TryFindLockstepLoopCounter(
        ref SemanticMethod method,
        ref Dictionary<int, List<(int BlockId, int StmtIndex, SemanticStatement.Assign Assign)>> assignsByLocal,
        ref IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        CursorInit initSite,
        List<CursorStep> stepSites,
        Dictionary<int, long> derivedOffsets,
        HashSet<int> stepTempLocals,
        int cursorId,
        int vectorOffset,
        int stride,
        out long counterShift,
        out long counterInitVal)
    {
        counterShift = 0;
        counterInitVal = 0;
        var (qInit, _) = SymbolicAddressLattice.EuclideanDivRem(initSite.InitialOffsetFromArray - vectorOffset, stride);
        var stepMap = stepSites.ToDictionary(s => s.BlockId, s => s.StepBytes / stride);

        // 计算自然循环归属：允许游标在循环尾块 `B59` 步进、计数器在紧邻回边 φ 块 `B111` 步进（二者处于同一最内层自然循环且均支配回边 latch！）
        var blocksById = method.Blocks.ToDictionary(b => b.Id);
        var doms = SemanticDominators.Compute(method);
        var loops = UnifiedMemoryFacts.NaturalLoops(blocksById, doms);
        var cursorLoop = loops
            .Where(lp => !lp.Body.Contains(initSite.BlockId) && stepSites.All(s => lp.Body.Contains(s.BlockId)))
            .OrderBy(lp => lp.Body.Count)
            .FirstOrDefault();

        foreach (var (candId, candSites) in assignsByLocal)
        {
            if (candId == cursorId || derivedOffsets.ContainsKey(candId) || stepTempLocals.Contains(candId))
            {
                continue;
            }

            if (candSites.Count != 1 + stepSites.Count)
            {
                continue;
            }

            var targetLocal = (SemanticExpression.Local)candSites[0].Assign.Target;
            if (targetLocal.Type is not TypeConstraint.Integer { Width: (32 or 64) and var counterBits })
            {
                continue;
            }

            long? candInit = null;
            var matchedScaledInit = false;
            int? candInitBlk = null;
            var candSteps = new Dictionary<int, long>();
            var ok = true;

            foreach (var (blkId, _, cAssign) in candSites)
            {
                if (TryDecomposeIntCounterStep(cAssign.Value, candId, singleDefs, out var cStep))
                {
                    if (cStep != 0 && !candSteps.TryAdd(blkId, cStep))
                    {
                        ok = false;
                        break;
                    }

                    continue;
                }

                if (candInit is null && !matchedScaledInit)
                {
                    if (initSite.ScaledInitIndex is { } dynIdx)
                    {
                        var peeledInit = JointAnalysisState.PeelIntCasts(cAssign.Value);
                        if (peeledInit is SemanticExpression.Local pil && singleDefs.TryGetValue(pil.Id, out var pid))
                        {
                            peeledInit = JointAnalysisState.PeelIntCasts(pid);
                        }

                        if (SemanticDefinitions.StructurallyEqual(peeledInit, JointAnalysisState.PeelIntCasts(dynIdx)))
                        {
                            matchedScaledInit = true;
                            candInitBlk = blkId;
                            continue;
                        }
                    }
                    else if (SymbolicAddressLattice.TryEvaluateConstantInt64(cAssign.Value, singleDefs, out var ci))
                    {
                        candInit = ci;
                        candInitBlk = blkId;
                        continue;
                    }
                }

                ok = false;
                break;
            }

            if (!ok || (!matchedScaledInit && candInit is null) || candSteps.Count != stepMap.Count)
            {
                continue;
            }

            var initVal = candInit ?? 0L;

            var exactBlockMatch = stepMap.All(kv => candSteps.TryGetValue(kv.Key, out var cs) && cs == kv.Value);
            var sameSingleLatchLoopMatch = false;
            if (!exactBlockMatch
                && cursorLoop is not null
                && stepMap.Count == 1
                && candSteps.Count == 1
                && candInitBlk is { } cib
                && !cursorLoop.Body.Contains(cib))
            {
                var curStepBlk = stepSites[0].BlockId;
                var candStepBlk = candSteps.Keys.First();
                sameSingleLatchLoopMatch = cursorLoop.Latches.Length == 1
                    && cursorLoop.Body.Contains(candStepBlk)
                    && candSteps.Values.First() == stepMap.Values.First()
                    && doms.Dominates(curStepBlk, cursorLoop.Latches[0])
                    && doms.Dominates(candStepBlk, cursorLoop.Latches[0])
                    && loops.All(inner => inner == cursorLoop
                        || !inner.Body.IsProperSubsetOf(cursorLoop.Body)
                        || (!inner.Body.Contains(curStepBlk) && !inner.Body.Contains(candStepBlk)));
            }

            if (exactBlockMatch || sameSingleLatchLoopMatch)
            {
                counterInitVal = initVal;
                counterShift = matchedScaledInit ? qInit : qInit - initVal;
                if (!matchedScaledInit
                    && counterBits == 64
                    && initVal is >= 0 and <= int.MaxValue
                    && candSteps.Values.All(st => Math.Abs(st) <= 1024)
                    && TryNarrow64BitLoopCounterToInt32(method, candId, singleDefs, derivedOffsets, stepTempLocals, cursorId, out var narrowedMethod, out var narrowedLocal))
                {
                    method = narrowedMethod;
                    assignsByLocal = CollectAssignStatementsByLocal(method);
                    singleDefs = SemanticDefinitions.Collect(method);
                    return narrowedLocal;
                }

                return targetLocal;
            }
        }

        return null;
    }

    private static Dictionary<int, List<(int BlockId, int StmtIndex, SemanticStatement.Assign Assign)>> CollectAssignStatementsByLocal(SemanticMethod method)
    {
        var result = new Dictionary<int, List<(int BlockId, int StmtIndex, SemanticStatement.Assign Assign)>>();
        foreach (var blk in method.Blocks)
        {
            for (var idx = 0; idx < blk.Statements.Length; idx++)
            {
                if (blk.Statements[idx] is SemanticStatement.Assign { Target: SemanticExpression.Local tgt } assign)
                {
                    if (!result.TryGetValue(tgt.Id, out var list))
                    {
                        result[tgt.Id] = list = [];
                    }

                    list.Add((blk.Id, idx, assign));
                }
            }
        }

        return result;
    }

    private static bool TryNarrow64BitLoopCounterToInt32(
        SemanticMethod method,
        int counterId,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        Dictionary<int, long> derivedOffsets,
        HashSet<int> stepTempLocals,
        int cursorId,
        out SemanticMethod narrowedMethod,
        out SemanticExpression.Local narrowedCounterLocal)
    {
        narrowedMethod = method;
        narrowedCounterLocal = default!;

        static SemanticExpression PeelIntExtension(SemanticExpression expr)
        {
            while (expr is SemanticExpression.Unary { Operator: "zero_extend" or "sign_extend" or "cast" or "truncate" } u)
            {
                expr = u.Operand;
            }

            return expr;
        }

        var counterGroup = new HashSet<int> { counterId };
        foreach (var (locId, rhs) in singleDefs)
        {
            if (locId == counterId || locId == cursorId || derivedOffsets.ContainsKey(locId) || stepTempLocals.Contains(locId))
            {
                continue;
            }

            if (rhs is SemanticExpression.Binary { Operator: "+" or "-", Left: var lExpr, Right: var rExpr } rhsBin)
            {
                if (PeelIntExtension(lExpr) is SemanticExpression.Local lLoc
                    && lLoc.Id == counterId
                    && SymbolicAddressLattice.TryEvaluateConstantInt64(rExpr, singleDefs, out var d)
                    && Math.Abs(d) <= 1024)
                {
                    counterGroup.Add(locId);
                }
                else if (rhsBin.Operator == "+"
                    && PeelIntExtension(rExpr) is SemanticExpression.Local rLoc
                    && rLoc.Id == counterId
                    && SymbolicAddressLattice.TryEvaluateConstantInt64(lExpr, singleDefs, out var ld)
                    && Math.Abs(ld) <= 1024)
                {
                    counterGroup.Add(locId);
                }
            }
        }

        static bool Is32BitCompatibleBound(SemanticExpression other)
        {
            while (other is SemanticExpression.Unary
                {
                    Operator: "zero_extend" or "sign_extend" or "cast" or "int_convert" or "uint_convert"
                } u)
            {
                other = u.Operand;
            }

            return other.Type is TypeConstraint.Integer { Width: <= 32 }
                || (SemanticConstants.TryInt64(other, out var c) && c is >= int.MinValue and <= uint.MaxValue);
        }

        bool ValidateCounterUses(SemanticExpression expr)
        {
            if (!SemanticExpressionWalk.All(expr).Any(n => n is SemanticExpression.Local l && counterGroup.Contains(l.Id)))
            {
                return true;
            }

            switch (expr)
            {
                case SemanticExpression.Unary { Operator: "cast" or "truncate" or "zero_extend" or "sign_extend", Operand: var uOp, Type: TypeConstraint.Integer { Width: 32 } }
                    when PeelIntExtension(uOp) is SemanticExpression.Local ul && counterGroup.Contains(ul.Id):
                    return true;
                case SemanticExpression.Binary
                {
                    Operator: "compare" or "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u",
                    Left: var bl,
                    Right: var br
                }:
                    if (PeelIntExtension(bl) is SemanticExpression.Local ll && counterGroup.Contains(ll.Id) && Is32BitCompatibleBound(br))
                    {
                        return true;
                    }

                    if (PeelIntExtension(br) is SemanticExpression.Local rl && counterGroup.Contains(rl.Id) && Is32BitCompatibleBound(bl))
                    {
                        return true;
                    }

                    return false;
                case SemanticExpression.Binary { Operator: "*", Left: SemanticExpression.Local ml, Right: var mr }
                    when counterGroup.Contains(ml.Id) && SemanticConstants.TryInt64(mr, out _):
                    return true;
                case SemanticExpression.Binary { Operator: "*", Left: var ml2, Right: SemanticExpression.Local mr2 }
                    when counterGroup.Contains(mr2.Id) && SemanticConstants.TryInt64(ml2, out _):
                    return true;
                case SemanticExpression.Binary b:
                    return ValidateCounterUses(b.Left) && ValidateCounterUses(b.Right);
                case SemanticExpression.Unary u:
                    return ValidateCounterUses(u.Operand);
                case SemanticExpression.RuntimeIntrinsic ri:
                    return ri.Arguments.All(ValidateCounterUses);
                case SemanticExpression.ArrayElement ae:
                    if (ae.Second is null && ae.ExtraIndices.IsDefaultOrEmpty
                        && PeelIntExtension(ae.Index) is SemanticExpression.Local idxLoc && counterGroup.Contains(idxLoc.Id))
                    {
                        return ValidateCounterUses(ae.Array);
                    }

                    return ValidateCounterUses(ae.Array)
                        && ValidateCounterUses(ae.Index)
                        && (ae.Second is null || ValidateCounterUses(ae.Second))
                        && (ae.ExtraIndices.IsDefaultOrEmpty || ae.ExtraIndices.All(ValidateCounterUses));
                case SemanticExpression.Field { Receiver: { } fr }:
                    return ValidateCounterUses(fr);
                case SemanticExpression.Call c:
                    return (c.Receiver is null || ValidateCounterUses(c.Receiver)) && c.Arguments.All(ValidateCounterUses);
                case SemanticExpression.NewObject n:
                    return n.Arguments.All(ValidateCounterUses);
                default:
                    return false;
            }
        }

        foreach (var blk in method.Blocks)
        {
            foreach (var stmt in blk.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local aTgt, Value: var aVal })
                {
                    if (aTgt.Id == cursorId || derivedOffsets.ContainsKey(aTgt.Id) || stepTempLocals.Contains(aTgt.Id))
                    {
                        continue;
                    }

                    if (counterGroup.Contains(aTgt.Id))
                    {
                        if (SemanticConstants.TryInt64(aVal, out var ci) && ci is >= int.MinValue and <= int.MaxValue)
                        {
                            continue;
                        }

                        if (PeelIntExtension(aVal) is SemanticExpression.Local copyStep && counterGroup.Contains(copyStep.Id))
                        {
                            continue;
                        }

                        if (aVal is SemanticExpression.Binary { Operator: "+" or "-", Left: var stepLExpr, Right: var stepRExpr } aBin)
                        {
                            if (PeelIntExtension(stepLExpr) is SemanticExpression.Local stepL
                                && counterGroup.Contains(stepL.Id)
                                && SemanticConstants.TryInt64(stepRExpr, out var sc)
                                && Math.Abs(sc) <= 1024)
                            {
                                continue;
                            }

                            if (aBin.Operator == "+"
                                && PeelIntExtension(stepRExpr) is SemanticExpression.Local stepR
                                && counterGroup.Contains(stepR.Id)
                                && SemanticConstants.TryInt64(stepLExpr, out var lsc)
                                && Math.Abs(lsc) <= 1024)
                            {
                                continue;
                            }
                        }

                        return false;
                    }
                }

                foreach (var root in SemanticExpressionWalk.Roots(stmt))
                {
                    if (!ValidateCounterUses(root))
                    {
                        return false;
                    }
                }
            }
        }

        SemanticExpression? foundCounter = null;
        static SemanticExpression PeelBoundExtensionTo32(SemanticExpression bound, EvidenceSet ev)
        {
            while (bound is SemanticExpression.Unary
                {
                    Operator: "zero_extend" or "sign_extend" or "cast" or "int_convert" or "uint_convert",
                    Operand: { Type: TypeConstraint.Integer { Width: 32 } } inner32
                })
            {
                bound = inner32;
            }

            if (bound is SemanticExpression.Unary
                {
                    Operator: "zero_extend" or "sign_extend" or "cast" or "int_convert" or "uint_convert",
                    Operand: var nested
                }
                && PeelBoundExtensionTo32(nested, ev) is { Type: TypeConstraint.Integer { Width: 32 } } peeledNested)
            {
                return peeledNested;
            }

            if (SemanticConstants.TryInt64(bound, out var c) && c is >= int.MinValue and <= int.MaxValue)
            {
                return new SemanticExpression.Constant((int)c, new TypeConstraint.Integer(32, Signedness.Signed, ev), ev);
            }

            return bound;
        }

        var outBlocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var blk in method.Blocks)
        {
            var outStmts = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
            foreach (var stmt in blk.Statements)
            {
                var curStmt = stmt;
                if (curStmt is SemanticStatement.Assign { Target: SemanticExpression.Local cTgt, Value: var cRhs } cAssign
                    && counterGroup.Contains(cTgt.Id))
                {
                    var i32 = new TypeConstraint.Integer(32, Signedness.Signed, cTgt.Evidence);
                    var nextTarget = cTgt with { Type = i32 };
                    if (cTgt.Id == counterId)
                    {
                        foundCounter = nextTarget;
                    }

                    SemanticExpression nextRhs;
                    if (SemanticConstants.TryInt64(cRhs, out var ci))
                    {
                        nextRhs = new SemanticExpression.Constant((int)ci, i32, cAssign.Evidence);
                    }
                    else if (PeelIntExtension(cRhs) is SemanticExpression.Local copyRhs)
                    {
                        nextRhs = copyRhs with { Type = i32 };
                    }
                    else
                    {
                        var bin = (SemanticExpression.Binary)cRhs;
                        SemanticExpression.Local srcLoc;
                        long sc;
                        if (PeelIntExtension(bin.Left) is SemanticExpression.Local leftSrc && counterGroup.Contains(leftSrc.Id))
                        {
                            srcLoc = leftSrc;
                            SemanticConstants.TryInt64(bin.Right, out sc);
                        }
                        else
                        {
                            srcLoc = (SemanticExpression.Local)PeelIntExtension(bin.Right);
                            SemanticConstants.TryInt64(bin.Left, out sc);
                        }

                        // 统一正规化为 `counter +/- const`（左侧为局部），确保下游循环归纳与命名规则一致识别！
                        nextRhs = new SemanticExpression.Binary(
                            bin.Operator,
                            srcLoc with { Type = i32 },
                            new SemanticExpression.Constant((int)sc, i32, bin.Evidence),
                            i32,
                            bin.Evidence);
                    }

                    outStmts.Add(new SemanticStatement.Assign(nextTarget, nextRhs, cAssign.Evidence));
                    continue;
                }

                var rewritten = SemanticExpressionRewrite.Statement(curStmt, expr =>
                {
                    if (expr is SemanticExpression.Local l && counterGroup.Contains(l.Id))
                    {
                        var i32 = new TypeConstraint.Integer(32, Signedness.Signed, l.Evidence);
                        return l with { Type = i32 };
                    }

                    if (expr is SemanticExpression.Unary
                        {
                            Operator: "cast" or "truncate" or "zero_extend" or "sign_extend",
                            Operand: var uOp,
                            Type: TypeConstraint.Integer { Width: 32 } uType
                        }
                        && PeelIntExtension(uOp) is SemanticExpression.Local ul
                        && counterGroup.Contains(ul.Id))
                    {
                        var i32 = new TypeConstraint.Integer(32, Signedness.Signed, ul.Evidence);
                        var narrowedUl = ul with { Type = i32 };
                        return TypeConstraintShape.Same(i32, uType)
                            ? narrowedUl
                            : new SemanticExpression.Unary("cast", narrowedUl, uType, expr.Evidence);
                    }

                    if (expr is SemanticExpression.Binary
                        {
                            Operator: "compare" or "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u",
                            Left: var bl,
                            Right: var br
                        } cmp)
                    {
                        var preserveUnsigned = cmp.Operator is not ("==" or "!=")
                            && (cmp.Operator.EndsWith('u')
                                || bl.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                                || br.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                                || bl is SemanticExpression.Unary { Operator: "zero_extend" }
                                || br is SemanticExpression.Unary { Operator: "zero_extend" });

                        static SemanticExpression CoerceOrderOperand32(SemanticExpression op32, bool unsigned, EvidenceSet ev)
                        {
                            if (!unsigned)
                            {
                                return op32;
                            }

                            var u32 = new TypeConstraint.Integer(32, Signedness.Unsigned, ev);
                            if (op32 is SemanticExpression.Constant c && SemanticConstants.TryInt64(c, out var cv))
                            {
                                return new SemanticExpression.Constant(unchecked((uint)cv), u32, ev);
                            }

                            return op32.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned }
                                ? op32
                                : new SemanticExpression.Unary("cast", op32, u32, ev);
                        }

                        if (PeelIntExtension(bl) is SemanticExpression.Local ll && counterGroup.Contains(ll.Id))
                        {
                            var i32L = new TypeConstraint.Integer(32, Signedness.Signed, ll.Evidence);
                            var left32 = CoerceOrderOperand32(ll with { Type = i32L }, preserveUnsigned, cmp.Evidence);
                            var right32 = CoerceOrderOperand32(PeelBoundExtensionTo32(br, cmp.Evidence), preserveUnsigned, cmp.Evidence);
                            return cmp with { Left = left32, Right = right32 };
                        }

                        if (PeelIntExtension(br) is SemanticExpression.Local rl && counterGroup.Contains(rl.Id))
                        {
                            var i32R = new TypeConstraint.Integer(32, Signedness.Signed, rl.Evidence);
                            var left32 = CoerceOrderOperand32(PeelBoundExtensionTo32(bl, cmp.Evidence), preserveUnsigned, cmp.Evidence);
                            var right32 = CoerceOrderOperand32(rl with { Type = i32R }, preserveUnsigned, cmp.Evidence);
                            return cmp with { Left = left32, Right = right32 };
                        }
                    }

                    if (expr is SemanticExpression.Binary
                        {
                            Operator: "*",
                            Type: TypeConstraint.Integer { Width: 64 } mulType,
                            Left: var ml,
                            Right: var mr
                        } mulBin)
                    {
                        if (ml is SemanticExpression.Local mll && mll.Type is TypeConstraint.Integer { Width: 32 } && counterGroup.Contains(mll.Id))
                        {
                            return mulBin with { Left = new SemanticExpression.Unary("sign_extend", ml, mulType, mulBin.Evidence) };
                        }

                        if (mr is SemanticExpression.Local mrl && mrl.Type is TypeConstraint.Integer { Width: 32 } && counterGroup.Contains(mrl.Id))
                        {
                            return mulBin with { Right = new SemanticExpression.Unary("sign_extend", mr, mulType, mulBin.Evidence) };
                        }
                    }

                    return expr;
                });

                outStmts.Add(rewritten);
            }

            outBlocks.Add(blk with { Statements = outStmts.ToImmutable() });
        }

        if (foundCounter is not SemanticExpression.Local fc)
        {
            return false;
        }

        narrowedCounterLocal = fc;
        narrowedMethod = SemanticReachability.WithBlocks(method, outBlocks);
        return true;
    }

    private static bool TryDecomposeIntCounterStep(
        SemanticExpression rhs,
        int counterId,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        out long step)
    {
        step = 0;
        var cur = rhs;
        if (cur is SemanticExpression.Local loc && loc.Id != counterId && singleDefs.TryGetValue(loc.Id, out var def))
        {
            cur = def;
        }

        if (cur is SemanticExpression.Binary { Operator: "+" or "-", Left: var l, Right: var r } bin)
        {
            if (l is SemanticExpression.Local lLoc && lLoc.Id == counterId && SymbolicAddressLattice.TryEvaluateConstantInt64(r, singleDefs, out var rc))
            {
                step = bin.Operator == "-" ? -rc : rc;
                return true;
            }

            if (bin.Operator == "+" && r is SemanticExpression.Local rLoc && rLoc.Id == counterId && SymbolicAddressLattice.TryEvaluateConstantInt64(l, singleDefs, out var lc))
            {
                step = lc;
                return true;
            }
        }

        return false;
    }

    private static bool IsStableArrayAnchor(
        SemanticExpression arrayExpr,
        Dictionary<int, List<(int BlockId, int StmtIndex, SemanticStatement.Assign Assign)>> assignsByLocal,
        HashSet<int> byRefWritten) =>
        arrayExpr switch
        {
            SemanticExpression.Parameter => true,
            SemanticExpression.Local loc => !byRefWritten.Contains(loc.Id)
                && (!assignsByLocal.TryGetValue(loc.Id, out var list) || list.Count <= 1),
            _ => false
        };

    private static bool CanRewriteCursorComparison(
        SemanticExpression.Binary cmp,
        Dictionary<int, long> derivedOffsets,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        SemanticExpression arrayExpr,
        long initOffsetFromArray,
        long counterInitVal,
        int stride) =>
        TryRewriteCursorComparison(
            cmp,
            derivedOffsets,
            singleDefs,
            arrayExpr,
            arrayExpr,
            initOffsetFromArray,
            counterInitVal,
            stride,
            new SemanticExpression.Constant(0, new TypeConstraint.Integer(32, Signedness.Signed, cmp.Evidence), cmp.Evidence),
            out _);

    private static bool TryRewriteCursorComparison(
        SemanticExpression.Binary cmp,
        Dictionary<int, long> derivedOffsets,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        SemanticExpression origArray,
        SemanticExpression stableArray,
        long initOffsetFromArray,
        long counterInitVal,
        int stride,
        SemanticExpression curIdxExpr,
        out SemanticExpression rewritten)
    {
        rewritten = default!;
        bool MatchSide(SemanticExpression curSide, SemanticExpression boundSide, bool cursorOnLeft, out SemanticExpression res)
        {
            res = default!;
            if (!TryLinearOffsetFromSet(curSide, derivedOffsets, singleDefs, out var cRel))
            {
                return false;
            }

            // p + cRel = arr + (initOffsetFromArray + cRel - counterInitVal * stride) + curIdx * stride
            var expectedOffsetFromArr = initOffsetFromArray + cRel - counterInitVal * stride;
            if (!TryExtractArrayBoundIndex(boundSide, origArray, stableArray, singleDefs, expectedOffsetFromArr, stride, cmp.Evidence, out var boundIdxExpr))
            {
                return false;
            }

            var op = cmp.Operator.TrimEnd('u');
            res = cursorOnLeft
                ? new SemanticExpression.Binary(op, curIdxExpr, boundIdxExpr, cmp.Type, cmp.Evidence)
                : new SemanticExpression.Binary(op, boundIdxExpr, curIdxExpr, cmp.Type, cmp.Evidence);
            return true;
        }

        return MatchSide(cmp.Left, cmp.Right, cursorOnLeft: true, out rewritten)
            || MatchSide(cmp.Right, cmp.Left, cursorOnLeft: false, out rewritten);
    }

    private static bool TryExtractArrayBoundIndex(
        SemanticExpression boundExpr,
        SemanticExpression origArray,
        SemanticExpression stableArray,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        long expectedOffsetFromArr,
        int stride,
        EvidenceSet ev,
        out SemanticExpression indexExpr)
    {
        indexExpr = default!;
        var cur = JointAnalysisState.PeelAddressCasts(boundExpr);
        if (cur is SemanticExpression.Local bLoc && singleDefs.TryGetValue(bLoc.Id, out var bDef))
        {
            cur = JointAnalysisState.PeelAddressCasts(bDef);
        }

        // 分解线性和：`arr + constTotal + stride * countExpr`
        long constAcc = 0;
        SemanticExpression? scaledTerm = null;
        var foundArr = false;

        bool DecomposeAdd(SemanticExpression node, int depth)
        {
            if (depth > 8) return false;
            var p = JointAnalysisState.PeelAddressCasts(node);
            if (SemanticDefinitions.StructurallyEqual(p, origArray) || SemanticDefinitions.StructurallyEqual(p, stableArray))
            {
                if (foundArr) return false;
                foundArr = true;
                return true;
            }

            if (SymbolicAddressLattice.TryEvaluateConstantInt64(p, singleDefs, out var c))
            {
                constAcc += c;
                return true;
            }

            if (p is SemanticExpression.Local l && singleDefs.TryGetValue(l.Id, out var ld)
                && !ManagedArrayType.IsArray(l.Type) && ld is SemanticExpression.Binary)
            {
                return DecomposeAdd(ld, depth + 1);
            }

            if (p is SemanticExpression.Binary { Operator: "+", Left: var al, Right: var ar })
            {
                return DecomposeAdd(al, depth + 1) && DecomposeAdd(ar, depth + 1);
            }

            if (p is SemanticExpression.Binary { Operator: "-", Left: var sl, Right: var sr }
                && SymbolicAddressLattice.TryEvaluateConstantInt64(sr, singleDefs, out var sc))
            {
                constAcc -= sc;
                return DecomposeAdd(sl, depth + 1);
            }

            if (scaledTerm is not null)
            {
                return false;
            }

            scaledTerm = p;
            return true;
        }

        if (!DecomposeAdd(cur, 0) || !foundArr)
        {
            return false;
        }

        var remConst = constAcc - expectedOffsetFromArr;
        if (remConst % stride != 0)
        {
            return false;
        }

        var constIndexDelta = remConst / stride;
        var i32 = new TypeConstraint.Integer(32, Signedness.Signed, ev);

        if (scaledTerm is null)
        {
            indexExpr = new SemanticExpression.Constant((int)constIndexDelta, i32, ev);
            return true;
        }

        SemanticExpression? unscaled = null;
        if (stride == 1)
        {
            unscaled = SymbolicAddressLattice.CanonicalizeIndexScalar(scaledTerm);
        }
        else if (scaledTerm is SemanticExpression.Binary { Operator: "<<", Left: var shL, Right: var shR }
            && SymbolicAddressLattice.TryEvaluateConstantInt64(shR, singleDefs, out var shAmt)
            && shAmt is >= 0 and <= 16 && (1L << (int)shAmt) == stride)
        {
            unscaled = SymbolicAddressLattice.CanonicalizeIndexScalar(shL);
        }
        else if (scaledTerm is SemanticExpression.Binary { Operator: "*", Left: var mL, Right: var mR })
        {
            if (SymbolicAddressLattice.TryEvaluateConstantInt64(mR, singleDefs, out var fr) && fr == stride)
            {
                unscaled = SymbolicAddressLattice.CanonicalizeIndexScalar(mL);
            }
            else if (SymbolicAddressLattice.TryEvaluateConstantInt64(mL, singleDefs, out var fl) && fl == stride)
            {
                unscaled = SymbolicAddressLattice.CanonicalizeIndexScalar(mR);
            }
        }

        if (unscaled is null)
        {
            return false;
        }

        if (unscaled.Type is not TypeConstraint.Integer { Width: 32 })
        {
            unscaled = new SemanticExpression.Unary("cast", unscaled, i32, ev);
        }

        indexExpr = constIndexDelta == 0
            ? unscaled
            : new SemanticExpression.Binary(
                constIndexDelta > 0 ? "+" : "-",
                unscaled,
                new SemanticExpression.Constant((int)Math.Abs(constIndexDelta), i32, ev),
                i32,
                ev);
        return true;
    }

    // =========================================================================
    // 3. Domain 2 宽读通道预归约：`load.compound_part(load.compound(addr, off, 16), k)` -> 精确窄读
    // =========================================================================

    private static (SemanticMethod Method, int Folded) ReduceWideLoadCompoundParts(
        SemanticMethod method,
        IInstanceFieldLookup fields,
        int pointerSize)
    {
        var hasPartOp = false;
        foreach (var blk in method.Blocks)
        {
            foreach (var st in blk.Statements)
            {
                if (SemanticExpressionWalk.All(st).Any(n => n is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" }))
                {
                    hasPartOp = true;
                    break;
                }
            }

            if (hasPartOp)
            {
                break;
            }
        }

        if (!hasPartOp)
        {
            return (method, 0);
        }

        var singleDefs = SemanticDefinitions.Collect(method);
        SemanticValueStability? stability = null;
        var context = method.Method.DeclaringType;

        // 找出单定义 `tok = load.compound(addr, off)` 且全部使用点均为 `load.compound_part(tok, k)` 的纯令牌局部
        var compoundTokens = new Dictionary<int, (int DefBlock, int DefIdx, SemanticExpression.RuntimeIntrinsic WideLoad)>();
        var nonLaneUsedLocals = new HashSet<int>();

        foreach (var blk in method.Blocks)
        {
            for (var idx = 0; idx < blk.Statements.Length; idx++)
            {
                var st = blk.Statements[idx];
                if (st is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local tgt,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown", Arguments.Length: 1 or 2 } wLoad
                    }
                    && singleDefs.ContainsKey(tgt.Id)
                    && !FrameByteIntervals.IsVolatileOrAcquireLoad(wLoad))
                {
                    compoundTokens[tgt.Id] = (blk.Id, idx, wLoad);
                    continue;
                }

                ValidateTokenUsesInStmt(st, nonLaneUsedLocals);
            }
        }

        static void ValidateTokenUsesInStmt(SemanticStatement stmt, HashSet<int> disqualified)
        {
            foreach (var root in SemanticExpressionWalk.Roots(stmt))
            {
                ScanExpr(root, insidePartFirstArg: false, disqualified);
            }

            static void ScanExpr(SemanticExpression expr, bool insidePartFirstArg, HashSet<int> disq)
            {
                if (expr is SemanticExpression.Local loc)
                {
                    if (!insidePartFirstArg)
                    {
                        disq.Add(loc.Id);
                    }
                    return;
                }

                if (expr is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound_part",
                        Arguments: [var first, .. var rest]
                    })
                {
                    ScanExpr(first, insidePartFirstArg: true, disq);
                    foreach (var r in rest) ScanExpr(r, insidePartFirstArg: false, disq);
                    return;
                }

                switch (expr)
                {
                    case SemanticExpression.Unary u:
                        ScanExpr(u.Operand, false, disq);
                        break;
                    case SemanticExpression.Binary b:
                        ScanExpr(b.Left, false, disq);
                        ScanExpr(b.Right, false, disq);
                        break;
                    case SemanticExpression.Call c:
                        if (c.Receiver is not null) ScanExpr(c.Receiver, false, disq);
                        foreach (var a in c.Arguments) ScanExpr(a, false, disq);
                        break;
                    case SemanticExpression.NewObject n:
                        foreach (var a in n.Arguments) ScanExpr(a, false, disq);
                        break;
                    case SemanticExpression.ArrayElement ae:
                        ScanExpr(ae.Array, false, disq);
                        ScanExpr(ae.Index, false, disq);
                        if (ae.Second is not null) ScanExpr(ae.Second, false, disq);
                        if (!ae.ExtraIndices.IsDefaultOrEmpty)
                        {
                            foreach (var extra in ae.ExtraIndices) ScanExpr(extra, false, disq);
                        }
                        break;
                    case SemanticExpression.Field { Receiver: { } fr }:
                        ScanExpr(fr, false, disq);
                        break;
                    case SemanticExpression.RuntimeIntrinsic ri:
                        foreach (var a in ri.Arguments) ScanExpr(a, false, disq);
                        break;
                    case SemanticExpression.AddressOf ao:
                        ScanExpr(ao.Target, false, disq);
                        break;
                    case SemanticExpression.Dereference df:
                        ScanExpr(df.Pointer, false, disq);
                        break;
                }
            }
        }

        _ = nonLaneUsedLocals;

        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var blk in method.Blocks)
        {
            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
            var changed = false;

            for (var idx = 0; idx < blk.Statements.Length; idx++)
            {
                var st = blk.Statements[idx];
                var before = folded;
                var curIdx = idx;

                var next = SemanticExpressionRewrite.Statement(st, expr =>
                {
                    if (expr is not SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part",
                            Arguments: [var partSrc, var laneArg, ..]
                        } partIntr
                        || !SemanticConstants.TryInt64(laneArg, out var laneIdx)
                        || laneIdx is < 0 or > 15)
                    {
                        return expr;
                    }

                    var laneBytes = partIntr.AccessWidth > 0
                        ? partIntr.AccessWidth
                        : UnifiedMemoryFacts.FieldByteWidth(partIntr.Type, fields, context, pointerSize) ?? 0;

                    // 常量位模式 / `arm64.lane_splat` / 静态相邻字段上的 `load.compound_part` 直接提取
                    var derefPartSrc = partSrc is SemanticExpression.Local pLoc && singleDefs.TryGetValue(pLoc.Id, out var pDef)
                        ? JointAnalysisState.PeelAddressCasts(pDef)
                        : JointAnalysisState.PeelAddressCasts(partSrc);
                    if (laneBytes is 1 or 2 or 4 or 8
                        && (laneIdx + 1) * laneBytes <= 8
                        && TryExtractRawConstantBits64(derefPartSrc, out var constRaw64))
                    {
                        var shifted = constRaw64 >> (int)(laneIdx * laneBytes * 8);
                        var mask = laneBytes == 8 ? ulong.MaxValue : (1UL << (laneBytes * 8)) - 1UL;
                        var slicedBits = shifted & mask;
                        if (partIntr.Type is TypeConstraint.Integer { Width: 1 })
                        {
                            folded++;
                            return new SemanticExpression.Constant(slicedBits != 0 ? 1L : 0L, partIntr.Type, partIntr.Evidence);
                        }

                        if (BitSliceAlgebra.TryMaterializeConstantBits(slicedBits, laneBytes, partIntr.Type, partIntr.Evidence, out var laneConst))
                        {
                            folded++;
                            return laneConst;
                        }
                    }

                    if (laneBytes is 1 or 2 or 4 or 8
                        && (laneIdx + 1) * laneBytes <= 16
                        && derefPartSrc is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "arm64.lane_splat" or "arm64.dup",
                            Arguments: [SemanticExpression.Constant splatConst, ..],
                            AccessWidth: var splatAccessW
                        })
                    {
                        var elemBytes = splatAccessW is 1 or 2 or 4 or 8
                            ? splatAccessW
                            : (UnifiedMemoryFacts.Width(splatConst.Type, pointerSize) is (1 or 2 or 4 or 8) and var cw ? cw : 8);
                        if (ValueImageDecoding.SplatElementBits(splatConst, elemBytes) is { } splatElemBits)
                        {
                            ulong laneRaw = 0;
                            var startByte = (int)(laneIdx * laneBytes);
                            for (var b = 0; b < laneBytes; b++)
                            {
                                var byteVal = (byte)(splatElemBits >> (((startByte + b) % elemBytes) * 8));
                                laneRaw |= (ulong)byteVal << (b * 8);
                            }

                            if (partIntr.Type is TypeConstraint.Integer { Width: 1 })
                            {
                                folded++;
                                return new SemanticExpression.Constant(laneRaw != 0 ? 1L : 0L, partIntr.Type, partIntr.Evidence);
                            }

                            if (BitSliceAlgebra.TryMaterializeConstantBits(laneRaw, laneBytes, partIntr.Type, partIntr.Evidence, out var splatLaneConst))
                            {
                                folded++;
                                return splatLaneConst;
                            }
                        }
                    }

                    if (derefPartSrc is SemanticExpression.Field { IsStatic: true, Key: var sfKey } staticFirstField
                        && fields is IStaticFieldLookup adjStaticLookup)
                    {
                        if (laneIdx == 0 && AccessPathTyping.Fits(staticFirstField.Type, partIntr.Type, pointerSize))
                        {
                            folded++;
                            return staticFirstField;
                        }

                        if (laneIdx >= 1
                            && adjStaticLookup.FindAdjacentStaticField(sfKey.DeclaringType, sfKey.Name, (int)laneIdx, context) is { } adjField)
                        {
                            folded++;
                            return new SemanticExpression.Field(adjField.Key, null, true, adjField.Type, partIntr.Evidence);
                        }
                    }

                    SemanticExpression.RuntimeIntrinsic? wideLoad = null;
                    if (partSrc is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown", Arguments.Length: 1 or 2 } inlineWide
                        && !FrameByteIntervals.IsVolatileOrAcquireLoad(inlineWide))
                    {
                        wideLoad = inlineWide;
                    }
                    else if (partSrc is SemanticExpression.Local tokLoc
                        && compoundTokens.TryGetValue(tokLoc.Id, out var tokInfo))
                    {
                        if (tokInfo.DefBlock == blk.Id)
                        {
                            if (tokInfo.DefIdx < curIdx
                                && !HasMemoryOrAddressMutationBetween(blk.Statements, tokInfo.DefIdx + 1, curIdx, tokInfo.WideLoad))
                            {
                                wideLoad = tokInfo.WideLoad;
                            }
                        }
                        else if (!nonLaneUsedLocals.Contains(tokLoc.Id)
                            && (stability ??= GetMethodStabilityCache(method).GetStability()).IsStableAt(tokLoc.Id, tokInfo.WideLoad, blk.Id, curIdx))
                        {
                            wideLoad = tokInfo.WideLoad;
                        }
                    }

                    if (wideLoad is null)
                    {
                        return expr;
                    }

                    if (laneBytes is not (1 or 2 or 4 or 8))
                    {
                        return expr;
                    }

                    var wideBytes = wideLoad.AccessWidth > 0
                        ? wideLoad.AccessWidth
                        : UnifiedMemoryFacts.FieldByteWidth(wideLoad.Type, fields, context, pointerSize)
                            ?? (wideLoad.Name == "load.compound" ? 16 : 0);
                    var byteDelta = laneIdx * laneBytes;
                    if (wideLoad.Name == "load.unknown"
                        && wideLoad.AccessWidth is (1 or 2 or 4) and var narrowAccessW)
                    {
                        var zeroFromByte = Math.Max(narrowAccessW, UnifiedMemoryFacts.Width(wideLoad.Type, pointerSize) ?? narrowAccessW);
                        if (byteDelta >= zeroFromByte)
                        {
                            folded++;
                            return UnifiedMemoryFacts.BuildZeroOrDefaultForType(partIntr.Type, fields, context, partIntr.Evidence);
                        }
                    }

                    if (byteDelta + laneBytes > wideBytes)
                    {
                        return expr;
                    }

                    long baseOff = 0;
                    if (wideLoad.Arguments.Length == 2
                        && !SymbolicAddressLattice.TryEvaluateConstantInt64(wideLoad.Arguments[1], singleDefs, out baseOff))
                    {
                        return expr;
                    }

                    var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, partIntr.Evidence);
                    folded++;
                    return new SemanticExpression.RuntimeIntrinsic(
                        "load.unknown",
                        [wideLoad.Arguments[0], new SemanticExpression.Constant(baseOff + byteDelta, i64, partIntr.Evidence)],
                        partIntr.Type,
                        partIntr.Evidence)
                    {
                        AccessWidth = laneBytes
                    };
                });

                if (folded != before || !ReferenceEquals(next, st))
                {
                    changed = true;
                }

                stmts.Add(next);
            }

            if (changed)
            {
                rewritten[blk.Id] = blk with { Statements = stmts.ToImmutable() };
            }
        }

        return folded == 0
            ? (method, 0)
            : (IncrementalJointWorklist.PruneDeadPureLocalsIncremental(SemanticReachability.KeepReachable(method, rewritten)).Method, folded);

        static bool TryExtractRawConstantBits64(SemanticExpression expr, out ulong rawBits)
        {
            rawBits = 0;
            if (expr is SemanticExpression.Constant { Value: var val })
            {
                switch (val)
                {
                    case ulong ul:
                        rawBits = ul;
                        return true;
                    case long l:
                        rawBits = unchecked((ulong)l);
                        return true;
                    case uint ui:
                        rawBits = ui;
                        return true;
                    case int i:
                        rawBits = unchecked((ulong)(long)i);
                        return true;
                    case double d:
                        rawBits = unchecked((ulong)BitConverter.DoubleToInt64Bits(d));
                        return true;
                    case float f:
                        rawBits = unchecked((uint)BitConverter.SingleToInt32Bits(f));
                        return true;
                }
            }

            return false;
        }
    }

    private static bool HasMemoryOrAddressMutationBetween(
        ImmutableArray<SemanticStatement> stmts,
        int fromIdx,
        int toIdx,
        SemanticExpression.RuntimeIntrinsic wideLoad)
    {
        var addrLocals = wideLoad.Arguments
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(l => l.Id)
            .ToHashSet();

        var isConstantPoolBase = wideLoad.Arguments.Length >= 1
            && SemanticConstants.TryInt64(wideLoad.Arguments[0], out var constBaseAddr)
            && unchecked((ulong)constBaseAddr) >= 0x1000UL
            && wideLoad.Arguments.Skip(1).All(a => SemanticConstants.TryInt64(a, out _));

        for (var k = fromIdx; k < toIdx && k < stmts.Length; k++)
        {
            var s = stmts[k];
            if (s is SemanticStatement.StoreIntrinsic or SemanticStatement.MemoryFence)
            {
                return true;
            }

            if (!isConstantPoolBase && s is SemanticStatement.Assign { Target: not SemanticExpression.Local })
            {
                return true;
            }

            var wr = SemanticVariableWrites.Of(s);
            if (wr.Locals.Overlaps(addrLocals))
            {
                return true;
            }

            if (SemanticExpressionWalk.All(s).Any(n =>
                n is SemanticExpression.Call && !KnownPureCalls.IsPure((SemanticExpression.Call)n)
                || n is SemanticExpression.RuntimeIntrinsic { Name: var rn } && rn.StartsWith("call.", StringComparison.Ordinal)))
            {
                return true;
            }
        }

        return false;
    }

    // =========================================================================
    // 4. 同基址连续/重叠清零写归并（ZeroStoresCoveringAStructFieldAreItsDefault）
    // =========================================================================

    private static (SemanticMethod Method, int Folded) CoalesceAdjacentZeroStores(
        SemanticMethod method,
        IInstanceFieldLookup fields,
        int pointerSize)
    {
        var singleDefs = SemanticDefinitions.Collect(method);
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var blk in method.Blocks)
        {
            var stmts = blk.Statements.ToBuilder();
            var dropSet = new HashSet<int>();
            var changed = false;

            for (var i = 0; i < stmts.Count; i++)
            {
                if (dropSet.Contains(i)
                    || !TryExtractZeroStoreInterval(stmts[i], singleDefs, pointerSize, out var baseExpr, out var startOff, out var endOff, out var ev))
                {
                    continue;
                }

                var groupIndices = new List<int> { i };
                var intervals = new List<(long Start, long End)> { (startOff, endOff) };

                // 向后扫描同块内无调用/无非零写打断的同基址零写（支持乱序如 `[8, 24)` 后跟 `[0, 8)`）
                for (var j = i + 1; j < stmts.Count; j++)
                {
                    if (dropSet.Contains(j))
                    {
                        continue;
                    }

                    if (TryExtractZeroStoreInterval(stmts[j], singleDefs, pointerSize, out var nextBase, out var ns, out var ne, out _)
                        && SameMemoryBase(baseExpr, nextBase, singleDefs))
                    {
                        groupIndices.Add(j);
                        intervals.Add((ns, ne));
                        continue;
                    }

                    // 纯寄存器局部算术赋值不打断清零链；任何内存读取（如 `observed = root.data`）或副作用必须立即终止合并！
                    if (stmts[j] is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var rhs }
                        && !EvaluationEffects.AnyObservable(rhs)
                        && !SemanticExpressionWalk.All(rhs).Any(n =>
                            n is SemanticExpression.Field
                                or SemanticExpression.ArrayElement
                                or SemanticExpression.Dereference
                                or SemanticExpression.Call
                            || (n is SemanticExpression.RuntimeIntrinsic ri
                                && (ri.Name.StartsWith("load.", StringComparison.Ordinal) || ri.Name.StartsWith("call.", StringComparison.Ordinal))))
                        && !SemanticExpressionWalk.All(baseExpr).Any(n => n is SemanticExpression.Local bl && bl.Id == tgt.Id))
                    {
                        continue;
                    }

                    break;
                }

                if (groupIndices.Count < 2)
                {
                    continue;
                }

                // 检查区间并集是否连通无空洞！
                var sorted = intervals.OrderBy(x => x.Start).ThenByDescending(x => x.End).ToList();
                var minStart = sorted[0].Start;
                var curMaxEnd = sorted[0].End;
                var contiguous = true;
                for (var k = 1; k < sorted.Count; k++)
                {
                    if (sorted[k].Start > curMaxEnd)
                    {
                        contiguous = false;
                        break;
                    }

                    curMaxEnd = Math.Max(curMaxEnd, sorted[k].End);
                }

                if (!contiguous || curMaxEnd <= minStart)
                {
                    continue;
                }

                var totalWidth = (int)(curMaxEnd - minStart);
                var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, ev);
                var zeroConst = new SemanticExpression.Constant(0L, i64, ev);
                stmts[i] = new SemanticStatement.StoreIntrinsic(
                    "store.unknown",
                    [zeroConst, baseExpr, new SemanticExpression.Constant(minStart, i64, ev)],
                    ev)
                {
                    AccessWidth = totalWidth
                };

                for (var g = 1; g < groupIndices.Count; g++)
                {
                    dropSet.Add(groupIndices[g]);
                }

                changed = true;
                folded += groupIndices.Count - 1;
            }

            if (changed)
            {
                rewritten[blk.Id] = blk with
                {
                    Statements = [.. stmts.Where((_, idx) => !dropSet.Contains(idx))]
                };
            }
        }

        _ = fields;
        return folded == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static bool TryExtractZeroStoreInterval(
        SemanticStatement stmt,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        int pointerSize,
        out SemanticExpression baseExpr,
        out long start,
        out long end,
        out EvidenceSet evidence)
    {
        baseExpr = default!;
        start = 0;
        end = 0;
        evidence = EvidenceSet.Empty;

        if (stmt is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments: var args } store)
        {
            return false;
        }

        if (UnifiedMemoryFacts.StoreBaseIndex(store) is not { } addrIdx || addrIdx < 1 || addrIdx >= args.Length)
        {
            return false;
        }

        for (var v = 0; v < addrIdx; v++)
        {
            if (!UnifiedMemoryFacts.IsZeroOrDefaultExpression(args[v]))
            {
                return false;
            }
        }

        long extra = 0;
        if (args.Length == addrIdx + 2 && !SymbolicAddressLattice.TryEvaluateConstantInt64(args[addrIdx + 1], singleDefs, out extra))
        {
            return false;
        }

        if (args.Length > addrIdx + 2)
        {
            return false;
        }

        var width = store.AccessWidth > 0
            ? store.AccessWidth
            : (store.Name == "store.compound" ? pointerSize * 2 : UnifiedMemoryFacts.Width(args[0].Type, pointerSize) ?? 0);
        if (width <= 0)
        {
            return false;
        }

        var rawBase = args[addrIdx];
        if (UnifiedMemoryFacts.TryAddress(rawBase, out var peeledBase, out var baked))
        {
            rawBase = peeledBase;
            extra += baked;
        }

        baseExpr = rawBase;
        start = extra;
        end = extra + width;
        evidence = store.Evidence;
        return true;
    }

    private static bool SameMemoryBase(
        SemanticExpression a,
        SemanticExpression b,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs)
    {
        if (SemanticDefinitions.StructurallyEqual(a, b))
        {
            return true;
        }

        var da = a is SemanticExpression.Local la && singleDefs.TryGetValue(la.Id, out var d1) ? d1 : a;
        var db = b is SemanticExpression.Local lb && singleDefs.TryGetValue(lb.Id, out var d2) ? d2 : b;
        return SemanticDefinitions.StructurallyEqual(da, db);
    }
}
