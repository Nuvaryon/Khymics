using System.Collections.Immutable;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

public sealed partial class StructuredSingleStatementReceiverPass
{
    private enum ReloadKind
    {
        HeapOrStaticField,
        ArrayLength,
        PrivateValueField,
        PureComparison
    }

    private sealed record ReloadSpec(
        SemanticExpression Expression,
        ReloadKind Kind,
        int ChainDepth,
        string? FieldName,
        HashSet<int> RootLocals,
        HashSet<int> RootParams)
    {
        public bool CallInvalidates => Kind == ReloadKind.HeapOrStaticField;
    }

    private readonly record struct EvalState(
        bool? Fallthrough,
        bool? BreakOut,
        bool? ContinueOut,
        bool Valid)
    {
        public static EvalState Invalid => new(null, null, null, false);
    }

    private static StructuredStatement.Block RewriteReloadedReadsAndStoreBacks(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        var current = body;
        for (var round = 0; round < 3; round++)
        {
            var captured = CollectCapturedAndPinnedLocals(current, context, out var aliasedLocals, out var aliasedParams, out var writtenParams);
            var afterStoreBack = TryFoldStoreBacks(current, context, captured, aliasedLocals, aliasedParams, writtenParams);
            var changed = !ReferenceEquals(afterStoreBack, current);
            current = afterStoreBack;

            if (changed)
            {
                captured = CollectCapturedAndPinnedLocals(current, context, out aliasedLocals, out aliasedParams, out writtenParams);
            }

            var afterReload = TryFoldReloadedReads(current, context, captured, aliasedLocals, aliasedParams, writtenParams);
            changed |= !ReferenceEquals(afterReload, current);
            current = afterReload;
            if (!changed)
            {
                break;
            }
        }

        return current;
    }

    private static HashSet<int> CollectCapturedAndPinnedLocals(
        StructuredStatement.Block body,
        StructuredResugaringContext context,
        out HashSet<int> aliasedLocals,
        out HashSet<int> aliasedParams,
        out HashSet<int> writtenParams)
    {
        var captured = new HashSet<int>();
        foreach (var sym in context.Semantic.Locals.Symbols.Values)
        {
            if (sym.IsCaptured)
            {
                captured.Add(sym.Id);
            }
        }

        foreach (var lambda in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Lambda>())
        {
            foreach (var expr in SemanticExpressionWalk.All(lambda))
            {
                if (expr is SemanticExpression.Local loc)
                {
                    captured.Add(loc.Id);
                }
            }

            if (lambda.StructuredBody is { } structured)
            {
                foreach (var expr in StructuredExpressionWalk.All(structured))
                {
                    if (expr is SemanticExpression.Local loc)
                    {
                        captured.Add(loc.Id);
                    }
                }
            }
        }

        aliasedLocals = [];
        aliasedParams = [];
        SemanticAliasing.CollectAliased(body, AliasPinOptions.ForStructuringAliasPinning, aliasedLocals, aliasedParams);

        writtenParams = [.. aliasedParams];
        foreach (var sem in WalkSemanticStatements(body))
        {
            if (sem is SemanticStatement.Assign { Target: SemanticExpression.Parameter p })
            {
                writtenParams.Add(p.Index);
            }
        }

        return captured;
    }

    private static StructuredStatement.Block TryFoldStoreBacks(
        StructuredStatement.Block root,
        StructuredResugaringContext context,
        HashSet<int> captured,
        HashSet<int> aliasedLocals,
        HashSet<int> aliasedParams,
        HashSet<int> writtenParams)
    {
        var declaringType = context.Semantic.Method.DeclaringType;
        var current = root;

        for (var attempt = 0; attempt < 8; attempt++)
        {
            var readCounts = CountLocalReadsIgnoringKeepAlive(current);
            var foldedAny = false;

            StructuredStatement.Block? TryFindAndFold(StructuredStatement.Block block)
            {
                for (var idx = 0; idx + 1 < block.Statements.Length; idx++)
                {
                    if (block.Statements[idx] is StructuredStatement.Semantic
                        {
                            Statement: SemanticStatement.Assign { Target: SemanticExpression.Local localL, Value: var valE } assignL
                        }
                        && block.Statements[idx + 1] is StructuredStatement.Semantic
                        {
                            Statement: SemanticStatement.Assign
                            {
                                Target: SemanticExpression.Field fieldP,
                                Value: SemanticExpression.Local rhsLoc
                            } assignP
                        } semP
                        && rhsLoc.Id == localL.Id
                        && !IsPlaceholderValue(valE)
                        && !MentionsLocal(valE, localL.Id)
                        && !captured.Contains(localL.Id)
                        && !aliasedLocals.Contains(localL.Id)
                        && readCounts.GetValueOrDefault(localL.Id) >= 2
                        && IsOneLevelStoreField(fieldP, context.FieldLookup, declaringType, captured, aliasedLocals, aliasedParams, writtenParams, valE)
                        && CSharpTypeRenderer.RenderName(localL.Type) == CSharpTypeRenderer.RenderName(fieldP.Type)
                        && TryBuildReloadSpec(fieldP, context.FieldLookup, declaringType, captured, aliasedLocals, aliasedParams, writtenParams, out var spec))
                    {
                        // Hypothetically turn (L = e; P = L;) into (P = e; L = P;) and validate all reads/reloads of L across the whole tree!
                        var storeSem = semP with { Statement = assignP with { Value = valE } };
                        var reloadSem = new StructuredStatement.Semantic(
                            assignL with { Target = localL, Value = fieldP },
                            assignL.Evidence);
                        var hypBlock = block with
                        {
                            Statements = block.Statements
                                .SetItem(idx, storeSem)
                                .SetItem(idx + 1, reloadSem)
                        };
                        var hypRoot = ReplaceExactBlock(current, block, hypBlock);
                        if (VerifyCandidateInTree(hypRoot, localL.Id, spec))
                        {
                            return EliminateCandidateWritesAndSubstituteReads(hypRoot, localL.Id, fieldP);
                        }
                    }
                }

                foreach (var st in block.Statements)
                {
                    foreach (var childBlock in ChildBlocksOf(st))
                    {
                        if (TryFindAndFold(childBlock) is { } nextRoot)
                        {
                            return nextRoot;
                        }
                    }
                }

                return null;
            }

            if (TryFindAndFold(current) is { } updated)
            {
                current = updated;
                foldedAny = true;
            }

            if (!foldedAny)
            {
                break;
            }
        }

        return current;

        static bool IsOneLevelStoreField(
            SemanticExpression.Field fieldP,
            IInstanceFieldLookup? lookup,
            TypeKey declaringType,
            HashSet<int> captured,
            HashSet<int> aliasedLocals,
            HashSet<int> aliasedParams,
            HashSet<int> writtenParams,
            SemanticExpression rhsExpr)
        {
            if (lookup is IDeclaredFieldAccessibility acc
                && !ControlFlowStructurer.IsAccessibleField(fieldP.Key, declaringType, acc))
            {
                return false;
            }

            if (fieldP.IsStatic)
            {
                return fieldP.Receiver is null;
            }

            if (fieldP.Receiver is SemanticExpression.Local rootLoc)
            {
                return !captured.Contains(rootLoc.Id)
                    && !aliasedLocals.Contains(rootLoc.Id)
                    && !MentionsLocal(rhsExpr, rootLoc.Id);
            }

            if (fieldP.Receiver is SemanticExpression.Parameter rootParam)
            {
                return !writtenParams.Contains(rootParam.Index)
                    && !aliasedParams.Contains(rootParam.Index);
            }

            return false;
        }
    }

    private static StructuredStatement.Block TryFoldReloadedReads(
        StructuredStatement.Block root,
        StructuredResugaringContext context,
        HashSet<int> captured,
        HashSet<int> aliasedLocals,
        HashSet<int> aliasedParams,
        HashSet<int> writtenParams)
    {
        var declaringType = context.Semantic.Method.DeclaringType;
        var current = root;

        for (var pass = 0; pass < 16; pass++)
        {
            var readCounts = CountLocalReadsIgnoringKeepAlive(current);
            var candidates = CollectCandidateReloadLocals(
                current,
                context.FieldLookup,
                declaringType,
                captured,
                aliasedLocals,
                aliasedParams,
                writtenParams,
                readCounts);
            if (candidates.Count == 0)
            {
                break;
            }

            var changedThisPass = false;
            foreach (var (localId, spec) in candidates)
            {
                if (VerifyCandidateInTree(current, localId, spec))
                {
                    current = EliminateCandidateWritesAndSubstituteReads(current, localId, spec.Expression);
                    changedThisPass = true;
                    break;
                }
            }

            if (!changedThisPass)
            {
                break;
            }
        }

        return current;
    }

    private static List<(int LocalId, ReloadSpec Spec)> CollectCandidateReloadLocals(
        StructuredStatement.Block root,
        IInstanceFieldLookup? lookup,
        TypeKey declaringType,
        HashSet<int> captured,
        HashSet<int> aliasedLocals,
        HashSet<int> aliasedParams,
        HashSet<int> writtenParams,
        Dictionary<int, int> readCounts)
    {
        var assignsByLocal = new Dictionary<int, List<(SemanticExpression.Local Target, SemanticExpression Value)>>();
        var disqualified = new HashSet<int>();

        void Walk(StructuredStatement st)
        {
            switch (st)
            {
                case StructuredStatement.Block blk:
                    foreach (var item in blk.Statements) Walk(item);
                    return;
                case StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "__test.keep_alive__" }
                    }
                }:
                    return;
                case StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var aVal }
                }:
                    if (IsPlaceholderValue(aVal))
                    {
                        return;
                    }

                    if (!assignsByLocal.TryGetValue(tLoc.Id, out var list))
                    {
                        assignsByLocal[tLoc.Id] = list = [];
                    }

                    list.Add((tLoc, aVal));
                    return;
                case StructuredStatement.For fl:
                    if (fl.Initializer.Target is SemanticExpression.Local initLoc)
                    {
                        disqualified.Add(initLoc.Id);
                    }

                    if (fl.Iterator.Target is SemanticExpression.Local iterLoc)
                    {
                        disqualified.Add(iterLoc.Id);
                    }

                    if (!fl.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var ex in fl.ExtraInitializers)
                        {
                            if (ex.Target is SemanticExpression.Local exLoc) disqualified.Add(exLoc.Id);
                        }
                    }

                    if (!fl.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var ex in fl.ExtraIterators)
                        {
                            if (ex.Target is SemanticExpression.Local exLoc) disqualified.Add(exLoc.Id);
                        }
                    }

                    Walk(fl.Body);
                    return;
                case StructuredStatement.ForEach fe:
                    if (fe.Item is { } feItem) disqualified.Add(feItem.Id);
                    Walk(fe.Body);
                    return;
                case StructuredStatement.Using u:
                    disqualified.Add(u.Resource.Id);
                    Walk(u.Body);
                    return;
                case StructuredStatement.Try tr:
                    if (tr.Exception is { } exL) disqualified.Add(exL.Id);
                    foreach (var c in tr.AllCatches())
                    {
                        if (c.Exception is { } cex) disqualified.Add(cex.Id);
                    }

                    foreach (var b in tr.AllBlocks()) Walk(b);
                    return;
            }

            foreach (var ch in StructuredBlocks.Children(st))
            {
                Walk(ch);
            }
        }

        Walk(root);
        var results = new List<(int LocalId, ReloadSpec Spec)>();

        foreach (var (id, defs) in assignsByLocal.OrderBy(kv => kv.Key))
        {
            if (disqualified.Contains(id)
                || captured.Contains(id)
                || aliasedLocals.Contains(id)
                || readCounts.GetValueOrDefault(id) == 0)
            {
                continue;
            }

            ReloadSpec? chosen = null;
            var targetTypeName = CSharpTypeRenderer.RenderName(defs[0].Target.Type);
            foreach (var (_, rhs) in defs)
            {
                if (!MentionsLocal(rhs, id)
                    && TryBuildReloadSpec(rhs, lookup, declaringType, captured, aliasedLocals, aliasedParams, writtenParams, out var candSpec)
                    && CSharpTypeRenderer.RenderName(candSpec.Expression.Type) == targetTypeName)
                {
                    chosen = candSpec;
                    break;
                }
            }

            if (chosen is null)
            {
                continue;
            }

            // Single-definition caches only fold 1-level expressions (`this.f`, `v.x`), not multi-level chains (`this.holder.f`, `this._pos.x`).
            if (defs.Count == 1 && chosen.ChainDepth > 1)
            {
                continue;
            }

            results.Add((id, chosen));
        }

        return results;
    }

    private static bool TryBuildReloadSpec(
        SemanticExpression expr,
        IInstanceFieldLookup? lookup,
        TypeKey declaringType,
        HashSet<int> captured,
        HashSet<int> aliasedLocals,
        HashSet<int> aliasedParams,
        HashSet<int> writtenParams,
        out ReloadSpec spec)
    {
        spec = default!;
        var rootLocals = new HashSet<int>();
        var rootParams = new HashSet<int>();

        if (expr is SemanticExpression.Field { Key.Name: "Length" or "max_length", IsStatic: false, Receiver: { } arrRecv }
            && ManagedArrayType.IsArray(arrRecv.Type)
            && TryCheckDirectRoot(arrRecv, captured, aliasedLocals, aliasedParams, writtenParams, rootLocals, rootParams))
        {
            spec = new ReloadSpec(expr, ReloadKind.ArrayLength, 1, "Length", rootLocals, rootParams);
            return true;
        }

        if (expr is SemanticExpression.Call { DisplayName: "get_Length" or "Length", Arguments.IsEmpty: true, Receiver: { } arrCallRecv }
            && ManagedArrayType.IsArray(arrCallRecv.Type)
            && TryCheckDirectRoot(arrCallRecv, captured, aliasedLocals, aliasedParams, writtenParams, rootLocals, rootParams))
        {
            spec = new ReloadSpec(expr, ReloadKind.ArrayLength, 1, "Length", rootLocals, rootParams);
            return true;
        }

        if (expr is SemanticExpression.Field
            {
                IsStatic: false,
                Key: var valFieldKey,
                Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedValue } valRootLoc
            }
            && !captured.Contains(valRootLoc.Id)
            && !aliasedLocals.Contains(valRootLoc.Id)
            && (lookup is not IDeclaredFieldAccessibility valAcc || ControlFlowStructurer.IsAccessibleField(valFieldKey, declaringType, valAcc)))
        {
            rootLocals.Add(valRootLoc.Id);
            spec = new ReloadSpec(expr, ReloadKind.PrivateValueField, 1, valFieldKey.Name, rootLocals, rootParams);
            return true;
        }

        if (TryMatchPureFieldOrGetterChain(expr, lookup, declaringType, captured, aliasedLocals, aliasedParams, writtenParams, rootLocals, rootParams, out var depth, out var leafFieldName))
        {
            spec = new ReloadSpec(expr, ReloadKind.HeapOrStaticField, depth, leafFieldName, rootLocals, rootParams);
            return true;
        }

        if (expr is SemanticExpression.Binary
            {
                Operator: "==" or "!=" or "<" or "<=" or ">" or ">=",
                Left: var cmpL,
                Right: var cmpR
            }
            && TryCheckComparisonAtom(cmpL, captured, aliasedLocals, aliasedParams, writtenParams, rootLocals, rootParams)
            && TryCheckComparisonAtom(cmpR, captured, aliasedLocals, aliasedParams, writtenParams, rootLocals, rootParams))
        {
            spec = new ReloadSpec(expr, ReloadKind.PureComparison, 1, null, rootLocals, rootParams);
            return true;
        }

        return false;

        static bool TryCheckDirectRoot(
            SemanticExpression node,
            HashSet<int> captured,
            HashSet<int> aliasedLocals,
            HashSet<int> aliasedParams,
            HashSet<int> writtenParams,
            HashSet<int> rootLocals,
            HashSet<int> rootParams)
        {
            if (node is SemanticExpression.Local loc)
            {
                if (captured.Contains(loc.Id) || aliasedLocals.Contains(loc.Id))
                {
                    return false;
                }

                rootLocals.Add(loc.Id);
                return true;
            }

            if (node is SemanticExpression.Parameter param)
            {
                if (writtenParams.Contains(param.Index) || aliasedParams.Contains(param.Index))
                {
                    return false;
                }

                rootParams.Add(param.Index);
                return true;
            }

            return false;
        }

        static bool TryCheckComparisonAtom(
            SemanticExpression atom,
            HashSet<int> captured,
            HashSet<int> aliasedLocals,
            HashSet<int> aliasedParams,
            HashSet<int> writtenParams,
            HashSet<int> rootLocals,
            HashSet<int> rootParams) => atom switch
        {
            SemanticExpression.Constant => true,
            _ => TryCheckDirectRoot(atom, captured, aliasedLocals, aliasedParams, writtenParams, rootLocals, rootParams)
        };

        static bool TryMatchPureFieldOrGetterChain(
            SemanticExpression current,
            IInstanceFieldLookup? lookup,
            TypeKey declaringType,
            HashSet<int> captured,
            HashSet<int> aliasedLocals,
            HashSet<int> aliasedParams,
            HashSet<int> writtenParams,
            HashSet<int> rootLocals,
            HashSet<int> rootParams,
            out int chainDepth,
            out string? leafField)
        {
            chainDepth = 0;
            leafField = null;
            switch (current)
            {
                case SemanticExpression.Field { IsStatic: true, Receiver: null, Key: var staticKey }:
                    if (lookup is IDeclaredFieldAccessibility sAcc
                        && !ControlFlowStructurer.IsAccessibleField(staticKey, declaringType, sAcc))
                    {
                        return false;
                    }

                    chainDepth = 1;
                    leafField = staticKey.Name;
                    return true;

                case SemanticExpression.Field { IsStatic: false, Receiver: { } fRecv, Key: var instKey }:
                    if (lookup is IDeclaredFieldAccessibility iAcc
                        && !ControlFlowStructurer.IsAccessibleField(instKey, declaringType, iAcc))
                    {
                        return false;
                    }

                    leafField = instKey.Name;
                    if (TryCheckDirectRoot(fRecv, captured, aliasedLocals, aliasedParams, writtenParams, rootLocals, rootParams))
                    {
                        chainDepth = 1;
                        return true;
                    }

                    if (TryMatchPureFieldOrGetterChain(fRecv, lookup, declaringType, captured, aliasedLocals, aliasedParams, writtenParams, rootLocals, rootParams, out var innerDepth, out _))
                    {
                        chainDepth = innerDepth + 1;
                        return true;
                    }

                    return false;

                case SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, Receiver: { } gRecv } getterCall
                    when InlinedAccessorPurity.IsPureLoad(getterCall):
                    if (getterCall.InlinedField is { } inlKey
                        && lookup is IDeclaredFieldAccessibility gAcc
                        && !ControlFlowStructurer.IsAccessibleField(inlKey, declaringType, gAcc))
                    {
                        return false;
                    }

                    leafField = getterCall.InlinedField?.Name ?? getterCall.DisplayName;
                    if (TryCheckDirectRoot(gRecv, captured, aliasedLocals, aliasedParams, writtenParams, rootLocals, rootParams))
                    {
                        chainDepth = 1;
                        return true;
                    }

                    if (TryMatchPureFieldOrGetterChain(gRecv, lookup, declaringType, captured, aliasedLocals, aliasedParams, writtenParams, rootLocals, rootParams, out var innerGDepth, out _))
                    {
                        chainDepth = innerGDepth + 1;
                        return true;
                    }

                    return false;

                default:
                    return false;
            }
        }
    }

    private static bool VerifyCandidateInTree(
        StructuredStatement.Block root,
        int targetLocalId,
        ReloadSpec spec)
    {
        var memo = new Dictionary<(StructuredStatement Node, bool EntryAvail), EvalState>(
            PairComparer.Instance);

        var finalRes = EvalBlock(root, entryAvail: false);
        return finalRes.Valid;

        static bool? Meet(bool? a, bool? b) =>
            a is null ? b : b is null ? a : (a.Value && b.Value);

        EvalState EvalBlock(StructuredStatement.Block block, bool entryAvail)
        {
            if (memo.TryGetValue((block, entryAvail), out var cachedState))
            {
                return cachedState;
            }

            bool? cur = entryAvail;
            bool? breakAcc = null;
            bool? contAcc = null;
            var statements = block.Statements;

            for (var idx = 0; idx < statements.Length; idx++)
            {
                if (cur is null)
                {
                    break;
                }

                // Paired store: (L = v; P = v;) or (P = v; L = v;) where v is Local/Parameter/Constant and P == spec.Expression!
                if (idx + 1 < statements.Length
                    && spec.Kind == ReloadKind.HeapOrStaticField
                    && TryMatchPairedFieldStore(statements[idx], statements[idx + 1], targetLocalId, spec.Expression))
                {
                    cur = true;
                    idx++;
                    continue;
                }

                var step = EvalStatement(statements[idx], cur.Value);
                if (!step.Valid)
                {
                    var invalid = EvalState.Invalid;
                    memo[(block, entryAvail)] = invalid;
                    return invalid;
                }

                breakAcc = Meet(breakAcc, step.BreakOut);
                contAcc = Meet(contAcc, step.ContinueOut);
                cur = step.Fallthrough;
            }

            var result = new EvalState(cur, breakAcc, contAcc, true);
            memo[(block, entryAvail)] = result;
            return result;
        }

        EvalState EvalStatement(StructuredStatement stmt, bool cur)
        {
            switch (stmt)
            {
                case StructuredStatement.Block nested:
                    return EvalBlock(nested, cur);

                case StructuredStatement.Break:
                    return new EvalState(null, cur, null, true);

                case StructuredStatement.Continue:
                    return new EvalState(null, null, cur, true);

                case StructuredStatement.Goto or StructuredStatement.GotoCase or StructuredStatement.Label:
                    // Unstructured jumps/labels invalidate availability conservatively; if targetLocalId is read across them, reject.
                    return new EvalState(stmt is StructuredStatement.Label ? false : null, null, null, true);

                case StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "__test.keep_alive__" }
                    }
                }:
                    return new EvalState(cur, null, null, true);

                case StructuredStatement.Semantic { Statement: var sem }:
                    return EvalSemantic(sem, cur);

                case StructuredStatement.If iff:
                {
                    if (!CheckExprReadOrder(iff.Condition, cur, targetLocalId, spec, out var afterCond))
                    {
                        return EvalState.Invalid;
                    }

                    var tRes = EvalBlock(iff.Then, afterCond);
                    if (!tRes.Valid)
                    {
                        return EvalState.Invalid;
                    }

                    var eRes = iff.Else is not null
                        ? EvalBlock(iff.Else, afterCond)
                        : new EvalState(afterCond, null, null, true);
                    if (!eRes.Valid)
                    {
                        return EvalState.Invalid;
                    }

                    return new EvalState(
                        Meet(tRes.Fallthrough, eRes.Fallthrough),
                        Meet(tRes.BreakOut, eRes.BreakOut),
                        Meet(tRes.ContinueOut, eRes.ContinueOut),
                        true);
                }

                case StructuredStatement.Switch sw:
                {
                    if (!CheckExprReadOrder(sw.Selector, cur, targetLocalId, spec, out var afterSel))
                    {
                        return EvalState.Invalid;
                    }

                    foreach (var arm in sw.Cases)
                    {
                        foreach (var match in arm.Matches)
                        {
                            if (!CheckExprReadOrder(match, afterSel, targetLocalId, spec, out afterSel))
                            {
                                return EvalState.Invalid;
                            }
                        }
                    }

                    bool? normalExit = null;
                    bool? contExit = null;
                    foreach (var arm in sw.Cases)
                    {
                        var armRes = EvalBlock(arm.Body, afterSel);
                        if (!armRes.Valid)
                        {
                            return EvalState.Invalid;
                        }

                        normalExit = Meet(normalExit, Meet(armRes.Fallthrough, armRes.BreakOut));
                        contExit = Meet(contExit, armRes.ContinueOut);
                    }

                    var defRes = EvalBlock(sw.Default, afterSel);
                    if (!defRes.Valid)
                    {
                        return EvalState.Invalid;
                    }

                    normalExit = Meet(normalExit, Meet(defRes.Fallthrough, defRes.BreakOut));
                    contExit = Meet(contExit, defRes.ContinueOut);
                    return new EvalState(normalExit, null, contExit, true);
                }

                case StructuredStatement.While w:
                {
                    var headAvail = cur;
                    for (var pass = 0; pass < 2; pass++)
                    {
                        if (!CheckExprReadOrder(w.Condition, headAvail, targetLocalId, spec, out var afterCond))
                        {
                            return EvalState.Invalid;
                        }

                        var bodyRes = EvalBlock(w.Body, afterCond);
                        if (!bodyRes.Valid)
                        {
                            return EvalState.Invalid;
                        }

                        var backEdge = Meet(bodyRes.Fallthrough, bodyRes.ContinueOut);
                        if (backEdge == false && headAvail)
                        {
                            headAvail = false;
                            continue;
                        }

                        return new EvalState(Meet(afterCond, bodyRes.BreakOut), null, null, true);
                    }

                    return EvalState.Invalid;
                }

                case StructuredStatement.DoWhile dw:
                {
                    var bodyEntry = cur;
                    for (var pass = 0; pass < 2; pass++)
                    {
                        var bodyRes = EvalBlock(dw.Body, bodyEntry);
                        if (!bodyRes.Valid)
                        {
                            return EvalState.Invalid;
                        }

                        var atCond = Meet(bodyRes.Fallthrough, bodyRes.ContinueOut);
                        bool? afterCond = null;
                        if (atCond is { } condIn)
                        {
                            if (!CheckExprReadOrder(dw.Condition, condIn, targetLocalId, spec, out var cOut))
                            {
                                return EvalState.Invalid;
                            }

                            afterCond = cOut;
                            if (!cOut && bodyEntry)
                            {
                                bodyEntry = false;
                                continue;
                            }
                        }

                        return new EvalState(Meet(afterCond, bodyRes.BreakOut), null, null, true);
                    }

                    return EvalState.Invalid;
                }

                case StructuredStatement.For fl:
                {
                    var initStep = EvalSemantic(fl.Initializer, cur);
                    if (!initStep.Valid || initStep.Fallthrough is not { } headAvail)
                    {
                        return EvalState.Invalid;
                    }

                    if (!fl.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var ex in fl.ExtraInitializers)
                        {
                            var exStep = EvalSemantic(ex, headAvail);
                            if (!exStep.Valid || exStep.Fallthrough is not { } nextInit)
                            {
                                return EvalState.Invalid;
                            }

                            headAvail = nextInit;
                        }
                    }

                    for (var pass = 0; pass < 2; pass++)
                    {
                        if (!CheckExprReadOrder(fl.Condition, headAvail, targetLocalId, spec, out var afterCond))
                        {
                            return EvalState.Invalid;
                        }

                        var bodyRes = EvalBlock(fl.Body, afterCond);
                        if (!bodyRes.Valid)
                        {
                            return EvalState.Invalid;
                        }

                        var atIter = Meet(bodyRes.Fallthrough, bodyRes.ContinueOut);
                        if (atIter is { } iterIn)
                        {
                            var iterStep = EvalSemantic(fl.Iterator, iterIn);
                            if (!iterStep.Valid || iterStep.Fallthrough is not { } afterIter)
                            {
                                return EvalState.Invalid;
                            }

                            if (!fl.ExtraIterators.IsDefaultOrEmpty)
                            {
                                foreach (var exIt in fl.ExtraIterators)
                                {
                                    var exItStep = EvalSemantic(exIt, afterIter);
                                    if (!exItStep.Valid || exItStep.Fallthrough is not { } nextIter)
                                    {
                                        return EvalState.Invalid;
                                    }

                                    afterIter = nextIter;
                                }
                            }

                            if (!afterIter && headAvail)
                            {
                                headAvail = false;
                                continue;
                            }
                        }

                        return new EvalState(Meet(afterCond, bodyRes.BreakOut), null, null, true);
                    }

                    return EvalState.Invalid;
                }

                case StructuredStatement.Using u:
                {
                    if (!CheckExprReadOrder(u.Initializer, cur, targetLocalId, spec, out var afterInit))
                    {
                        return EvalState.Invalid;
                    }

                    if (spec.RootLocals.Contains(u.Resource.Id))
                    {
                        afterInit = false;
                    }

                    var bodyRes = EvalBlock(u.Body, afterInit);
                    if (!bodyRes.Valid)
                    {
                        return EvalState.Invalid;
                    }

                    // Implicit Dispose() / Monitor.Exit() on every exit from `using` / `lock`!
                    var disposeInvalidates = spec.CallInvalidates;
                    return new EvalState(
                        bodyRes.Fallthrough is null ? null : (bodyRes.Fallthrough.Value && !disposeInvalidates),
                        bodyRes.BreakOut is null ? null : (bodyRes.BreakOut.Value && !disposeInvalidates),
                        bodyRes.ContinueOut is null ? null : (bodyRes.ContinueOut.Value && !disposeInvalidates),
                        true);
                }

                case StructuredStatement.ForEach fe:
                {
                    if (!CheckExprReadOrder(fe.Collection, cur, targetLocalId, spec, out var afterCol))
                    {
                        return EvalState.Invalid;
                    }

                    var stepInvalidates = spec.CallInvalidates || (fe.Item is { } it && spec.RootLocals.Contains(it.Id));
                    var headAvail = afterCol && !stepInvalidates;
                    for (var pass = 0; pass < 2; pass++)
                    {
                        var bodyRes = EvalBlock(fe.Body, headAvail);
                        if (!bodyRes.Valid)
                        {
                            return EvalState.Invalid;
                        }

                        var backEdge = Meet(bodyRes.Fallthrough, bodyRes.ContinueOut);
                        var nextIter = backEdge is null ? null : (bool?)(backEdge.Value && !stepInvalidates);
                        if (nextIter == false && headAvail)
                        {
                            headAvail = false;
                            continue;
                        }

                        var exitOut = Meet(afterCol && !spec.CallInvalidates, bodyRes.BreakOut is null ? null : (bodyRes.BreakOut.Value && !spec.CallInvalidates));
                        return new EvalState(exitOut, null, null, true);
                    }

                    return EvalState.Invalid;
                }

                case StructuredStatement.Try tr:
                {
                    // Conservatively reject if targetLocalId is mentioned in any handler/catch/finally or written inside Try.
                    foreach (var hb in tr.AllCatches().Select(c => c.Body).Append(tr.Handler).Concat(tr.EffectiveFinally is { } fin ? [fin] : []))
                    {
                        if (StructuredLiveness.Mentions(hb, targetLocalId))
                        {
                            return EvalState.Invalid;
                        }
                    }

                    if (StructuredLocalWrites.Writes(tr.Body, targetLocalId))
                    {
                        return EvalState.Invalid;
                    }

                    var bodyRes = EvalBlock(tr.Body, cur);
                    if (!bodyRes.Valid)
                    {
                        return EvalState.Invalid;
                    }

                    var tryAnyInvalidate = tr.AllBlocks().Any(b => BlockMayInvalidate(b, spec));
                    return new EvalState(
                        bodyRes.Fallthrough is null ? null : (bodyRes.Fallthrough.Value && !tryAnyInvalidate),
                        bodyRes.BreakOut is null ? null : (bodyRes.BreakOut.Value && !tryAnyInvalidate),
                        bodyRes.ContinueOut is null ? null : (bodyRes.ContinueOut.Value && !tryAnyInvalidate),
                        true);
                }

                default:
                    return EvalState.Invalid;
            }
        }

        EvalState EvalSemantic(SemanticStatement sem, bool cur)
        {
            if (sem is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var rhs }
                && tLoc.Id == targetLocalId)
            {
                if (IsPlaceholderValue(rhs))
                {
                    return new EvalState(false, null, null, true);
                }

                if (StructuralEquality.Equal(rhs, spec.Expression))
                {
                    return new EvalState(true, null, null, true);
                }

                return EvalState.Invalid;
            }

            if (StructuredLocalWrites.Writes(sem, targetLocalId))
            {
                return EvalState.Invalid;
            }

            if (!CheckStmtReadOrder(sem, cur, targetLocalId, spec, out var afterStmt))
            {
                return EvalState.Invalid;
            }

            if (sem is SemanticStatement.Return or SemanticStatement.Throw)
            {
                return new EvalState(null, null, null, true);
            }

            return new EvalState(afterStmt, null, null, true);
        }
    }

    private static bool TryMatchPairedFieldStore(
        StructuredStatement first,
        StructuredStatement second,
        int targetLocalId,
        SemanticExpression expectedFieldExpr)
    {
        if (first is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign a1 }
            || second is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign a2 })
        {
            return false;
        }

        SemanticExpression? sharedValue = null;
        if (a1.Target is SemanticExpression.Local l1 && l1.Id == targetLocalId
            && StructuralEquality.Equal(a2.Target, expectedFieldExpr)
            && StructuralEquality.Equal(a1.Value, a2.Value))
        {
            sharedValue = a1.Value;
        }
        else if (a2.Target is SemanticExpression.Local l2 && l2.Id == targetLocalId
            && StructuralEquality.Equal(a1.Target, expectedFieldExpr)
            && StructuralEquality.Equal(a1.Value, a2.Value))
        {
            sharedValue = a1.Value;
        }

        return sharedValue is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant
            && !MentionsLocal(sharedValue, targetLocalId);
    }

    private static bool CheckExprReadOrder(
        SemanticExpression expr,
        bool entryAvail,
        int targetLocalId,
        ReloadSpec spec,
        out bool afterAvail)
    {
        var avail = entryAvail;
        var ok = true;
        VisitExpr(expr, ref avail, targetLocalId, spec, ref ok);
        afterAvail = avail;
        return ok;
    }

    private static bool CheckStmtReadOrder(
        SemanticStatement stmt,
        bool entryAvail,
        int targetLocalId,
        ReloadSpec spec,
        out bool afterAvail)
    {
        var avail = entryAvail;
        var ok = true;

        switch (stmt)
        {
            case SemanticStatement.Assign assign:
                switch (assign.Target)
                {
                    case SemanticExpression.Field f:
                        VisitExpr(f.Receiver, ref avail, targetLocalId, spec, ref ok);
                        break;
                    case SemanticExpression.ArrayElement el:
                        VisitExpr(el.Array, ref avail, targetLocalId, spec, ref ok);
                        VisitExpr(el.Index, ref avail, targetLocalId, spec, ref ok);
                        VisitExpr(el.Second, ref avail, targetLocalId, spec, ref ok);
                        if (!el.ExtraIndices.IsDefaultOrEmpty)
                        {
                            foreach (var ex in el.ExtraIndices) VisitExpr(ex, ref avail, targetLocalId, spec, ref ok);
                        }

                        break;
                    case SemanticExpression.Dereference deref:
                        VisitExpr(deref.Pointer, ref avail, targetLocalId, spec, ref ok);
                        break;
                    case SemanticExpression.Local or SemanticExpression.Parameter:
                        break;
                    default:
                        VisitExpr(assign.Target, ref avail, targetLocalId, spec, ref ok);
                        break;
                }

                VisitExpr(assign.Value, ref avail, targetLocalId, spec, ref ok);

                if (assign.Target is SemanticExpression.Local writtenLoc && spec.RootLocals.Contains(writtenLoc.Id))
                {
                    avail = false;
                }
                else if (assign.Target is SemanticExpression.Parameter writtenParam && spec.RootParams.Contains(writtenParam.Index))
                {
                    avail = false;
                }
                else if (assign.Target is SemanticExpression.Field writtenField
                    && (spec.FieldName == writtenField.Key.Name
                        || (spec.Kind == ReloadKind.PrivateValueField && StructuralEquality.Equal(writtenField, spec.Expression))))
                {
                    avail = false;
                }
                else if (assign.Target is SemanticExpression.Dereference && spec.CallInvalidates)
                {
                    avail = false;
                }

                break;

            case SemanticStatement.Expression exprStmt:
                VisitExpr(exprStmt.Value, ref avail, targetLocalId, spec, ref ok);
                break;

            case SemanticStatement.Return { Value: { } retVal }:
                VisitExpr(retVal, ref avail, targetLocalId, spec, ref ok);
                break;

            case SemanticStatement.Return { Value: null }:
                break;

            case SemanticStatement.Throw { IsRethrow: false, Value: var thrVal }:
                VisitExpr(thrVal, ref avail, targetLocalId, spec, ref ok);
                break;

            case SemanticStatement.StoreIntrinsic store:
                foreach (var arg in store.Arguments)
                {
                    VisitExpr(arg, ref avail, targetLocalId, spec, ref ok);
                }

                if (spec.CallInvalidates)
                {
                    avail = false;
                }

                break;

            default:
                foreach (var root in SemanticExpressionWalk.Roots(stmt))
                {
                    VisitExpr(root, ref avail, targetLocalId, spec, ref ok);
                }

                break;
        }

        if (avail)
        {
            var writes = StructuredLocalWrites.AnalyzeWrites(SemanticExpressionWalk.Roots(stmt), stmt);
            if (spec.RootLocals.Any(writes.Locals.Contains) || spec.RootParams.Any(writes.Parameters.Contains))
            {
                avail = false;
            }
        }

        afterAvail = avail;
        return ok;
    }

    private static void VisitExpr(
        SemanticExpression? expr,
        ref bool avail,
        int targetLocalId,
        ReloadSpec spec,
        ref bool ok)
    {
        if (!ok || expr is null)
        {
            return;
        }

        switch (expr)
        {
            case SemanticExpression.Local loc when loc.Id == targetLocalId:
                if (!avail)
                {
                    ok = false;
                }

                return;

            case SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant:
                return;

            case SemanticExpression.Field field:
                VisitExpr(field.Receiver, ref avail, targetLocalId, spec, ref ok);
                return;

            case SemanticExpression.ArrayElement el:
                VisitExpr(el.Array, ref avail, targetLocalId, spec, ref ok);
                VisitExpr(el.Index, ref avail, targetLocalId, spec, ref ok);
                VisitExpr(el.Second, ref avail, targetLocalId, spec, ref ok);
                if (!el.ExtraIndices.IsDefaultOrEmpty)
                {
                    foreach (var ex in el.ExtraIndices) VisitExpr(ex, ref avail, targetLocalId, spec, ref ok);
                }

                return;

            case SemanticExpression.Binary bin:
                VisitExpr(bin.Left, ref avail, targetLocalId, spec, ref ok);
                VisitExpr(bin.Right, ref avail, targetLocalId, spec, ref ok);
                return;

            case SemanticExpression.Unary un:
                VisitExpr(un.Operand, ref avail, targetLocalId, spec, ref ok);
                if (SemanticAliasing.IsMutatingUnary(un))
                {
                    if (un.Operand is SemanticExpression.Local ml && spec.RootLocals.Contains(ml.Id))
                    {
                        avail = false;
                    }
                    else if (un.Operand is SemanticExpression.Field mf && mf.Key.Name == spec.FieldName)
                    {
                        avail = false;
                    }
                    else if (spec.CallInvalidates)
                    {
                        avail = false;
                    }
                }

                return;

            case SemanticExpression.Call call:
                VisitExpr(call.Receiver, ref avail, targetLocalId, spec, ref ok);
                foreach (var arg in call.Arguments)
                {
                    VisitExpr(arg, ref avail, targetLocalId, spec, ref ok);
                }

                VisitExpr(call.StructureReturn, ref avail, targetLocalId, spec, ref ok);
                if (!InlinedAccessorPurity.IsPureLoad(call) && spec.CallInvalidates)
                {
                    avail = false;
                }

                return;

            case SemanticExpression.NewObject created:
                foreach (var arg in created.Arguments)
                {
                    VisitExpr(arg, ref avail, targetLocalId, spec, ref ok);
                }

                if (spec.CallInvalidates)
                {
                    avail = false;
                }

                return;

            case SemanticExpression.NewArray arr:
                VisitExpr(arr.Length, ref avail, targetLocalId, spec, ref ok);
                if (!arr.Elements.IsDefaultOrEmpty)
                {
                    foreach (var elem in arr.Elements) VisitExpr(elem, ref avail, targetLocalId, spec, ref ok);
                }

                return;

            case SemanticExpression.StackAlloc sa:
                VisitExpr(sa.Count, ref avail, targetLocalId, spec, ref ok);
                return;

            case SemanticExpression.Await aw:
                VisitExpr(aw.Expression, ref avail, targetLocalId, spec, ref ok);
                if (spec.CallInvalidates)
                {
                    avail = false;
                }

                return;

            case SemanticExpression.AddressOf ao:
                VisitExpr(ao.Target, ref avail, targetLocalId, spec, ref ok);
                return;

            case SemanticExpression.Dereference deref:
                VisitExpr(deref.Pointer, ref avail, targetLocalId, spec, ref ok);
                return;

            case SemanticExpression.RuntimeIntrinsic intr:
                foreach (var arg in intr.Arguments)
                {
                    VisitExpr(arg, ref avail, targetLocalId, spec, ref ok);
                }

                if (spec.CallInvalidates
                    && !intr.Name.StartsWith("arm64.", StringComparison.Ordinal)
                    && !intr.Name.StartsWith("ssa.", StringComparison.Ordinal)
                    && intr.Name is not ("select" or "cselect" or "Default" or "Uninitialized"))
                {
                    avail = false;
                }

                return;

            case SemanticExpression.Lambda:
                // Lambda body is checked via `captured` exclusion; creating the delegate itself does not run the body.
                return;

            default:
                foreach (var child in SemanticExpressionWalk.Children(expr))
                {
                    VisitExpr(child, ref avail, targetLocalId, spec, ref ok);
                }

                return;
        }
    }

    private static bool BlockMayInvalidate(StructuredStatement.Block block, ReloadSpec spec)
    {
        foreach (var sem in WalkSemanticStatements(block))
        {
            CheckStmtReadOrder(sem, entryAvail: true, targetLocalId: -999999, spec, out var after);
            if (!after)
            {
                return true;
            }
        }

        return false;
    }

    private static IEnumerable<SemanticStatement> WalkSemanticStatements(StructuredStatement stmt)
    {
        switch (stmt)
        {
            case StructuredStatement.Block blk:
                foreach (var item in blk.Statements)
                {
                    foreach (var s in WalkSemanticStatements(item)) yield return s;
                }
                yield break;
            case StructuredStatement.Semantic sem:
                yield return sem.Statement;
                yield break;
            case StructuredStatement.For fl:
                yield return fl.Initializer;
                if (!fl.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var ex in fl.ExtraInitializers) yield return ex;
                }
                yield return fl.Iterator;
                if (!fl.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var ex in fl.ExtraIterators) yield return ex;
                }
                foreach (var s in WalkSemanticStatements(fl.Body)) yield return s;
                yield break;
        }

        foreach (var ch in StructuredBlocks.Children(stmt))
        {
            foreach (var s in WalkSemanticStatements(ch)) yield return s;
        }
    }

    private static StructuredStatement.Block EliminateCandidateWritesAndSubstituteReads(
        StructuredStatement.Block root,
        int targetLocalId,
        SemanticExpression replacement)
    {
        SemanticExpression MapExpr(SemanticExpression expr) =>
            expr is SemanticExpression.Local loc && loc.Id == targetLocalId ? replacement : expr;

        StructuredStatement.Block MapBlock(StructuredStatement.Block block)
        {
            var builder = ImmutableArray.CreateBuilder<StructuredStatement>(block.Statements.Length);
            foreach (var st in block.Statements)
            {
                if (st is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local tLoc }
                    }
                    && tLoc.Id == targetLocalId)
                {
                    continue;
                }

                if (st is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Expression
                        {
                            Value: SemanticExpression.RuntimeIntrinsic { Name: "__test.keep_alive__" }
                        }
                    })
                {
                    builder.Add(st);
                    continue;
                }

                var childMapped = StructuredRewrite.MapBlocks(st, MapBlock);
                builder.Add(StructuredExpressionMap.Map(childMapped, MapExpr));
            }

            return block with { Statements = builder.ToImmutable() };
        }

        return MapBlock(root);
    }

    private static StructuredStatement.Block ReplaceExactBlock(
        StructuredStatement.Block root,
        StructuredStatement.Block target,
        StructuredStatement.Block replacement)
    {
        StructuredStatement.Block Walk(StructuredStatement.Block current)
        {
            if (ReferenceEquals(current, target))
            {
                return replacement;
            }

            var changed = false;
            var builder = ImmutableArray.CreateBuilder<StructuredStatement>(current.Statements.Length);
            foreach (var st in current.Statements)
            {
                var next = StructuredRewrite.MapBlocks(st, Walk);
                changed |= !ReferenceEquals(next, st);
                builder.Add(next);
            }

            return changed ? current with { Statements = builder.ToImmutable() } : current;
        }

        return Walk(root);
    }

    private static IEnumerable<StructuredStatement.Block> ChildBlocksOf(StructuredStatement stmt) => stmt switch
    {
        StructuredStatement.Block blk => [blk],
        StructuredStatement.If iff => iff.Else is null ? [iff.Then] : [iff.Then, iff.Else],
        StructuredStatement.While w => [w.Body],
        StructuredStatement.DoWhile dw => [dw.Body],
        StructuredStatement.For fl => [fl.Body],
        StructuredStatement.ForEach fe => [fe.Body],
        StructuredStatement.Using u => [u.Body],
        StructuredStatement.Switch sw => sw.Cases.Select(c => c.Body).Append(sw.Default),
        StructuredStatement.Try tr => tr.AllBlocks(),
        _ => []
    };

    private static Dictionary<int, int> CountLocalReadsIgnoringKeepAlive(StructuredStatement.Block root)
    {
        var reads = new Dictionary<int, int>();
        void CountExpr(SemanticExpression expr)
        {
            foreach (var n in SemanticExpressionWalk.All(expr))
            {
                if (n is SemanticExpression.Local l)
                {
                    reads[l.Id] = reads.GetValueOrDefault(l.Id) + 1;
                }
            }
        }

        void CountSem(SemanticStatement sem)
        {
            if (sem is SemanticStatement.Expression
                {
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "__test.keep_alive__" }
                })
            {
                return;
            }

            if (sem is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var rhs })
            {
                CountExpr(rhs);
                return;
            }

            foreach (var r in SemanticExpressionWalk.Roots(sem))
            {
                CountExpr(r);
            }
        }

        void Walk(StructuredStatement st)
        {
            switch (st)
            {
                case StructuredStatement.Block blk:
                    foreach (var s in blk.Statements) Walk(s);
                    return;
                case StructuredStatement.Semantic sem:
                    CountSem(sem.Statement);
                    return;
                case StructuredStatement.For fl:
                    CountSem(fl.Initializer);
                    if (!fl.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var ex in fl.ExtraInitializers) CountSem(ex);
                    }

                    CountExpr(fl.Condition);
                    CountSem(fl.Iterator);
                    if (!fl.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var ex in fl.ExtraIterators) CountSem(ex);
                    }

                    Walk(fl.Body);
                    return;
                case StructuredStatement.If iff:
                    CountExpr(iff.Condition);
                    break;
                case StructuredStatement.While w:
                    CountExpr(w.Condition);
                    break;
                case StructuredStatement.DoWhile dw:
                    CountExpr(dw.Condition);
                    break;
                case StructuredStatement.ForEach fe:
                    CountExpr(fe.Collection);
                    break;
                case StructuredStatement.Using u:
                    CountExpr(u.Initializer);
                    break;
                case StructuredStatement.Switch sw:
                    CountExpr(sw.Selector);
                    foreach (var c in sw.Cases)
                    {
                        foreach (var m in c.Matches) CountExpr(m);
                    }

                    break;
                case StructuredStatement.GotoCase { CaseValue: { } cv }:
                    CountExpr(cv);
                    break;
                case StructuredStatement.Try tr:
                    foreach (var c in tr.AllCatches())
                    {
                        if (c.Filter is not null) CountExpr(c.Filter);
                    }

                    break;
            }

            foreach (var ch in StructuredBlocks.Children(st))
            {
                Walk(ch);
            }
        }

        Walk(root);
        return reads;
    }

    private static bool IsPlaceholderValue(SemanticExpression expr) =>
        expr is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default" }
        || SemanticAbi.IsPlaceholder(expr);

    private static bool MentionsLocal(SemanticExpression expr, int localId) =>
        SemanticExpressionWalk.All(expr).Any(n => n is SemanticExpression.Local l && l.Id == localId);

    private sealed class PairComparer : IEqualityComparer<(StructuredStatement Node, bool EntryAvail)>
    {
        public static readonly PairComparer Instance = new();

        public bool Equals((StructuredStatement Node, bool EntryAvail) x, (StructuredStatement Node, bool EntryAvail) y) =>
            ReferenceEquals(x.Node, y.Node) && x.EntryAvail == y.EntryAvail;

        public int GetHashCode((StructuredStatement Node, bool EntryAvail) obj) =>
            HashCode.Combine(System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(obj.Node), obj.EntryAvail);
    }
}
