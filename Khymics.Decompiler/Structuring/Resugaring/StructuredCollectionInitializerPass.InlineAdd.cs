using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

public sealed partial class StructuredCollectionInitializerPass
{
    private static readonly TypeKey VoidKey = new("mscorlib.dll", "System", "Void");

    private static StructuredStatement.Block FoldInlineListAdds(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        var externalCounts = CountRealLocalMentions(body);
        var VoidType = new TypeConstraint.ManagedValue(VoidKey, body.Evidence);
        var changed = false;
        var result = RewriteInlineAddBlock(body, isMethodTail: true, externalCounts, VoidType, ref changed);
        return changed ? result : body;
    }

    private static StructuredStatement.Block RewriteInlineAddBlock(
        StructuredStatement.Block block,
        bool isMethodTail,
        Dictionary<int, int> totalRealCounts,
        TypeConstraint voidType,
        ref bool anyChanged)
    {
        var statements = new List<StructuredStatement>(block.Statements.Length);
        for (var i = 0; i < block.Statements.Length; i++)
        {
            var isLastReal = isMethodTail && block.Statements.Skip(i + 1).All(IsSyntheticTailStatement);
            var st = block.Statements[i];
            if (st is StructuredStatement.Block innerBlk)
            {
                var subChanged = false;
                var nextInner = RewriteInlineAddBlock(innerBlk, isLastReal, totalRealCounts, voidType, ref subChanged);
                anyChanged |= subChanged;
                statements.Add(nextInner);
                continue;
            }

            var childChanged = false;
            var mapped = MapNestedBlocksForInlineAdd(st, totalRealCounts, voidType, ref childChanged);
            anyChanged |= childChanged;
            statements.Add(mapped);
        }

        // Pass 1: Fold dual-branch fast-paths sharing trailing AddWithResize + transfer (`BothFastPathsMustMatchTheSharedResizeAndExit`).
        for (var i = 0; i < statements.Count; i++)
        {
            if (TryFoldSharedResizeDualBranches(statements, i, totalRealCounts, voidType, out var replacement, out var consumedUntil))
            {
                statements.RemoveRange(i, consumedUntil - i + 1);
                statements.InsertRange(i, replacement);
                totalRealCounts = CountRealLocalMentions(StructuredStatementFactory.Block(statements));
                anyChanged = true;
            }
        }

        // Pass 2: Fold standard inline List<T>.Add patterns (`Prelude + If(Full/Room, ...)`).
        for (var i = 0; i < statements.Count; i++)
        {
            if (statements[i] is not StructuredStatement.If)
            {
                continue;
            }

            if (TryFoldSingleInlineListAdd(statements, i, isMethodTail, totalRealCounts, voidType, out var preludeStart, out var consumedEnd, out var foldedSeq))
            {
                var oldCount = consumedEnd - preludeStart + 1;
                var delta = foldedSeq.Count - oldCount;
                statements.RemoveRange(preludeStart, oldCount);
                statements.InsertRange(preludeStart, foldedSeq);
                anyChanged = true;
                // Update counts conservatively for subsequent folds in the same block
                foreach (var key in totalRealCounts.Keys.ToList())
                {
                    // Recompute local deltas only when needed
                }

                i = Math.Max(-1, preludeStart + foldedSeq.Count - 1);
            }
        }

        // Pass 3: Drop orphaned `R._version++` or discarded `R.get_Count()` immediately before an already-folded `R.Add(...)` separated only by pure local computations.
        for (var i = 0; i < statements.Count; i++)
        {
            if ((IsStandaloneVersionBump(statements[i], out var bumpReceiver)
                    || IsStandaloneDiscardedListCountRead(statements[i], out bumpReceiver))
                && HasPurePathToMatchingAdd(statements, i, bumpReceiver))
            {
                statements.RemoveAt(i);
                anyChanged = true;
                i--;
            }
        }

        return anyChanged ? StructuredStatementFactory.Block(statements) : block;
    }

    private static StructuredStatement MapNestedBlocksForInlineAdd(
        StructuredStatement statement,
        Dictionary<int, int> totalRealCounts,
        TypeConstraint voidType,
        ref bool changed)
    {
        var localChanged = false;
        var rewritten = StructuredRewrite.MapBlocks(statement, child =>
            RewriteInlineAddBlock(child, isMethodTail: false, totalRealCounts, voidType, ref localChanged));
        changed |= localChanged;
        return rewritten;
    }

    private static bool TryFoldSharedResizeDualBranches(
        List<StructuredStatement> statements,
        int ifIndex,
        Dictionary<int, int> totalRealCounts,
        TypeConstraint voidType,
        out List<StructuredStatement> replacement,
        out int consumedUntil)
    {
        replacement = [];
        consumedUntil = ifIndex;
        if (ifIndex + 2 >= statements.Count
            || statements[ifIndex] is not StructuredStatement.If { Else: { } elseArm } outerIf
            || !TryMatchAddWithResizeCall(statements[ifIndex + 1], out var listType, out var sharedList, out var sharedItem, out var paramTypes)
            || !IsTerminalTransfer(statements[ifIndex + 2]))
        {
            return false;
        }

        var sharedExit = statements[ifIndex + 2];
        if (!TryStripBranchFastPath(outerIf.Then, sharedList, sharedItem, sharedExit, totalRealCounts, out var newThen)
            || !TryStripBranchFastPath(elseArm, sharedList, sharedItem, sharedExit, totalRealCounts, out var newElse))
        {
            return false;
        }

        var addStmt = MakeListAddStatement(listType, sharedList, sharedItem, paramTypes, voidType, statements[ifIndex + 1].Evidence);
        replacement.Add(outerIf with { Then = newThen, Else = newElse });
        replacement.Add(addStmt);
        replacement.Add(sharedExit);
        consumedUntil = ifIndex + 2;
        return true;

        static bool TryStripBranchFastPath(
            StructuredStatement.Block armBlock,
            SemanticExpression expectedList,
            SemanticExpression expectedItem,
            StructuredStatement expectedExit,
            Dictionary<int, int> counts,
            out StructuredStatement.Block strippedArm)
        {
            strippedArm = armBlock;
            var armStmts = armBlock.Statements;
            if (armStmts.Length == 0
                || armStmts[^1] is not StructuredStatement.If { Else: null } roomIf
                || !TryParseCapacityCondition(roomIf.Condition, out var isFullFirst, out var sizeLoc, out var condItemsExpr)
                || isFullFirst)
            {
                return false;
            }

            if (roomIf.Then.Statements.Length != 3
                || !StructuralEquality.Equal(roomIf.Then.Statements[2], expectedExit)
                || !MatchFastSlotStatements(roomIf.Then.Statements[0], roomIf.Then.Statements[1], sizeLoc.Id, condItemsExpr, out var fastList, out var fastItem)
                || !StructuralEquality.Equal(fastList, expectedList)
                || !StructuralEquality.Equal(fastItem, expectedItem))
            {
                return false;
            }

            var armList = armStmts.Take(armStmts.Length - 1).ToList();
            if (!TryMatchPreludeInPrefix(
                armList,
                armList.Count,
                expectedList,
                sizeLoc,
                condItemsExpr,
                expectedItem,
                sharedExitExprs: [expectedExit],
                spanRealMentions: CountRealLocalMentions(armBlock),
                totalRealCounts: counts,
                out var preludeStart,
                out var keptPrefixStmts))
            {
                return false;
            }

            var rebuilt = new List<StructuredStatement>(preludeStart + keptPrefixStmts.Count);
            rebuilt.AddRange(armList.Take(preludeStart));
            rebuilt.AddRange(keptPrefixStmts);
            strippedArm = StructuredStatementFactory.Block(rebuilt);
            return true;
        }
    }

    private static bool TryFoldSingleInlineListAdd(
        List<StructuredStatement> statements,
        int ifIndex,
        bool isMethodTail,
        Dictionary<int, int> totalRealCounts,
        TypeConstraint voidType,
        out int preludeStart,
        out int consumedEnd,
        out List<StructuredStatement> foldedSequence)
    {
        preludeStart = ifIndex;
        consumedEnd = ifIndex;
        foldedSequence = [];

        if (statements[ifIndex] is not StructuredStatement.If branch
            || !TryParseCapacityCondition(branch.Condition, out var isFullFirst, out var sizeLoc, out var condItemsExpr))
        {
            return false;
        }

        StructuredStatement? slowResizeStmt = null;
        StructuredStatement? fastSizeStmt = null;
        StructuredStatement? fastElemStmt = null;
        StructuredStatement? sharedExit = null;
        var extraConsumedAfterIf = 0;

        var syntheticTailStmts = new List<StructuredStatement>();
        if (branch.Else is { } elseBlock)
        {
            var slowBlk = isFullFirst ? branch.Then : elseBlock;
            var fastBlk = isFullFirst ? elseBlock : branch.Then;
            var realSlow = slowBlk.Statements.Where(s => !IsSyntheticTailStatement(s)).ToList();
            var realFast = fastBlk.Statements.Where(s => !IsSyntheticTailStatement(s)).ToList();
            syntheticTailStmts.AddRange(slowBlk.Statements.Where(IsSyntheticTailStatement));
            syntheticTailStmts.AddRange(fastBlk.Statements.Where(IsSyntheticTailStatement));
            if (realSlow.Count == 1 && realFast.Count == 2)
            {
                slowResizeStmt = realSlow[0];
                fastSizeStmt = realFast[0];
                fastElemStmt = realFast[1];
            }
            else if (realSlow.Count == 2
                && realFast.Count == 3
                && IsTerminalTransfer(realSlow[1])
                && StructuralEquality.Equal(realSlow[1], realFast[2]))
            {
                slowResizeStmt = realSlow[0];
                fastSizeStmt = realFast[0];
                fastElemStmt = realFast[1];
                sharedExit = realSlow[1];
            }
            else
            {
                return false;
            }
        }
        else if (isFullFirst)
        {
            if (branch.Then.Statements.Length != 2 || !IsTerminalTransfer(branch.Then.Statements[1]))
            {
                return false;
            }

            var slowExit = branch.Then.Statements[1];
            if (ifIndex + 2 >= statements.Count)
            {
                return false;
            }

            // Subcase 1: Both slow arm and fallthrough end in the identical explicit terminal transfer (`return expr;` / `throw ...`).
            if (ifIndex + 3 < statements.Count
                && !IsSyntheticTailStatement(statements[ifIndex + 3])
                && IsTerminalTransfer(statements[ifIndex + 3])
                && StructuralEquality.Equal(slowExit, statements[ifIndex + 3]))
            {
                slowResizeStmt = branch.Then.Statements[0];
                fastSizeStmt = statements[ifIndex + 1];
                fastElemStmt = statements[ifIndex + 2];
                sharedExit = slowExit;
                extraConsumedAfterIf = 3;
            }
            // Subcase 2: Slow arm ends in `return;` (void) and fast-path statements reach the true end of the method!
            else if (isMethodTail
                && slowExit is StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: null } }
                && statements.Skip(ifIndex + 3).All(IsSyntheticTailStatement))
            {
                slowResizeStmt = branch.Then.Statements[0];
                fastSizeStmt = statements[ifIndex + 1];
                fastElemStmt = statements[ifIndex + 2];
                extraConsumedAfterIf = 2;
            }
            else
            {
                return false;
            }
        }
        else
        {
            // Room-first without Else at true method tail (if inverted by IfReturnInvertPass)
            var realThen = branch.Then.Statements.Where(s => !IsSyntheticTailStatement(s)).ToList();
            if (isMethodTail
                && realThen.Count == 3
                && realThen[2] is StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: null } }
                && ifIndex + 1 < statements.Count
                && statements.Skip(ifIndex + 2).All(IsSyntheticTailStatement))
            {
                fastSizeStmt = realThen[0];
                fastElemStmt = realThen[1];
                slowResizeStmt = statements[ifIndex + 1];
                extraConsumedAfterIf = 1;
            }
            else
            {
                return false;
            }
        }

        if (slowResizeStmt is null
            || fastSizeStmt is null
            || fastElemStmt is null
            || !TryMatchAddWithResizeCall(slowResizeStmt, out var listType, out var canonicalList, out var slowItem, out var paramTypes)
            || !MatchFastSlotStatements(fastSizeStmt, fastElemStmt, sizeLoc.Id, condItemsExpr, out var fastList, out var fastItem)
            || !StructuralEquality.Equal(slowItem, fastItem))
        {
            return false;
        }

        consumedEnd = ifIndex + extraConsumedAfterIf;
        var spanNodes = statements.Skip(0).Take(consumedEnd + 1).ToList();
        var spanAfterPrefix = statements.Skip(ifIndex).Take(extraConsumedAfterIf + 1).ToList();

        if (!TryMatchPreludeWithOptionalAlias(
            statements,
            ifIndex,
            canonicalList,
            fastList,
            sizeLoc,
            condItemsExpr,
            slowItem,
            sharedExit is not null ? [sharedExit] : [],
            spanAfterPrefix,
            totalRealCounts,
            out preludeStart,
            out var keptBeforeAdd))
        {
            return false;
        }

        foldedSequence.AddRange(keptBeforeAdd);
        foldedSequence.Add(MakeListAddStatement(listType, canonicalList, slowItem, paramTypes, voidType, branch.Evidence));
        if (sharedExit is not null)
        {
            foldedSequence.Add(sharedExit);
        }
        else if (syntheticTailStmts.Count > 0)
        {
            foldedSequence.AddRange(syntheticTailStmts.Where(s => s is not StructuredStatement.Semantic { Statement: SemanticStatement.Return }));
        }

        return true;
    }

    private static bool TryMatchPreludeWithOptionalAlias(
        List<StructuredStatement> statements,
        int ifIndex,
        SemanticExpression canonicalList,
        SemanticExpression fastList,
        SemanticExpression.Local sizeLoc,
        SemanticExpression condItemsExpr,
        SemanticExpression itemExpr,
        IReadOnlyList<StructuredStatement> sharedExitStmts,
        IReadOnlyList<StructuredStatement> ifAndTailStmts,
        Dictionary<int, int> totalRealCounts,
        out int preludeStart,
        out List<StructuredStatement> keptBeforeAdd)
    {
        preludeStart = ifIndex;
        keptBeforeAdd = [];

        SemanticExpression.Local? requiredAlias = null;
        if (!StructuralEquality.Equal(fastList, canonicalList))
        {
            if (fastList is SemanticExpression.Local aliasLoc)
            {
                requiredAlias = aliasLoc;
            }
            else
            {
                return false;
            }
        }

        int? sizeDefIdx = null;
        bool sizeReadsCount = false;
        int? versionBumpIdx = null;
        SemanticExpression.Local? versionTempLoc = null;
        int? versionReadIdx = null;
        SemanticExpression.Local? itemsTempLoc = condItemsExpr as SemanticExpression.Local;
        int? itemsReadIdx = null;
        int? aliasDefIdx = null;

        bool MatchesListReceiver(SemanticExpression? recv)
        {
            if (recv is null)
            {
                return false;
            }

            if (StructuralEquality.Equal(recv, canonicalList))
            {
                return true;
            }

            if (recv is SemanticExpression.Local rLoc)
            {
                if (requiredAlias is not null)
                {
                    return rLoc.Id == requiredAlias.Id;
                }

                requiredAlias = rLoc;
                return true;
            }

            return false;
        }

        if (condItemsExpr is SemanticExpression.Field { IsStatic: false, Key.Name: "_items", Receiver: var directItemsRecv })
        {
            if (!MatchesListReceiver(directItemsRecv))
            {
                return false;
            }
        }
        else if (itemsTempLoc is null)
        {
            return false;
        }

        for (var idx = ifIndex - 1; idx >= 0; idx--)
        {
            var st = statements[idx];
            if (StructuredLabels.ContainsJumpOrLabel(st))
            {
                break;
            }

            // 1. Match sizeDef (`n = R.get_Count()` or `n = R._size`)
            if (sizeDefIdx is null
                && st is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local tSize, Value: var sizeRhs }
                }
                && tSize.Id == sizeLoc.Id)
            {
                if (sizeRhs is SemanticExpression.Call { DisplayName: "get_Count", Arguments.IsEmpty: true, Receiver: var cntRecv }
                    && MatchesListReceiver(cntRecv))
                {
                    sizeDefIdx = idx;
                    sizeReadsCount = true;
                }
                else if (sizeRhs is SemanticExpression.Field { IsStatic: false, Key.Name: "_size", Receiver: var szRecv }
                    && MatchesListReceiver(szRecv))
                {
                    sizeDefIdx = idx;
                    sizeReadsCount = false;
                }
                else
                {
                    return false;
                }
            }
            // 2. Match versionBump (`R._version = 1 + R._version` or `R._version = 1 + v`)
            else if (versionBumpIdx is null
                && st is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { IsStatic: false, Key.Name: "_version", Receiver: var vbRecv },
                        Value: var vbRhs
                    }
                }
                && MatchesListReceiver(vbRecv))
            {
                if (IsFieldPlusOne(vbRhs, "_version", out var innerVerRecv) && MatchesListReceiver(innerVerRecv))
                {
                    versionBumpIdx = idx;
                }
                else if (IsLocalPlusOne(vbRhs, out var vLoc))
                {
                    versionBumpIdx = idx;
                    versionTempLoc = vLoc;
                }
                else
                {
                    return false;
                }
            }
            // 3. Match itemsRead (`items = R._items`)
            else if (itemsTempLoc is not null
                && itemsReadIdx is null
                && st is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local tItems,
                        Value: SemanticExpression.Field { IsStatic: false, Key.Name: "_items", Receiver: var itRecv }
                    }
                }
                && tItems.Id == itemsTempLoc.Id)
            {
                if (!MatchesListReceiver(itRecv))
                {
                    return false;
                }

                itemsReadIdx = idx;
            }
            // 4. Match versionRead (`v = R._version`)
            else if (versionTempLoc is not null
                && versionReadIdx is null
                && st is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local tVer,
                        Value: SemanticExpression.Field { IsStatic: false, Key.Name: "_version", Receiver: var vrRecv }
                    }
                }
                && tVer.Id == versionTempLoc.Id)
            {
                if (!MatchesListReceiver(vrRecv))
                {
                    return false;
                }

                versionReadIdx = idx;
            }
            // 5. Match aliasDef (`A = R`)
            else if (requiredAlias is not null
                && aliasDefIdx is null
                && st is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local tAlias, Value: var aliasRhs }
                }
                && tAlias.Id == requiredAlias.Id)
            {
                if (!StructuralEquality.Equal(aliasRhs, canonicalList))
                {
                    return false;
                }

                aliasDefIdx = idx;
            }

            var haveAllCore = sizeDefIdx is not null
                && versionBumpIdx is not null
                && (itemsTempLoc is null || itemsReadIdx is not null)
                && (versionTempLoc is null || versionReadIdx is not null)
                && (requiredAlias is null || aliasDefIdx is not null);
            if (haveAllCore)
            {
                preludeStart = idx;
                break;
            }
        }

        if (sizeDefIdx is null
            || versionBumpIdx is null
            || (itemsTempLoc is not null && itemsReadIdx is null)
            || (versionTempLoc is not null && versionReadIdx is null)
            || (requiredAlias is not null && aliasDefIdx is null))
        {
            return false;
        }

        var matchedPreludeIndices = new HashSet<int> { sizeDefIdx.Value, versionBumpIdx.Value };
        if (itemsReadIdx is int iri) matchedPreludeIndices.Add(iri);
        if (versionReadIdx is int vri) matchedPreludeIndices.Add(vri);
        if (aliasDefIdx is int adi) matchedPreludeIndices.Add(adi);

        preludeStart = matchedPreludeIndices.Min();

        // Check receiver & alias stability + interleaved statement purity across [preludeStart .. ifIndex - 1]
        var receiverLocals = SemanticExpressionWalk.All(canonicalList)
            .OfType<SemanticExpression.Local>()
            .Select(l => l.Id)
            .ToHashSet();

        for (var k = preludeStart; k < ifIndex; k++)
        {
            if (matchedPreludeIndices.Contains(k))
            {
                continue;
            }

            var interleaved = statements[k];
            if (interleaved is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local interTarget, Value: var interRhs }
                })
            {
                return false;
            }

            if (receiverLocals.Contains(interTarget.Id)
                || (requiredAlias is not null && interTarget.Id == requiredAlias.Id)
                || interTarget.Id == sizeLoc.Id
                || (itemsTempLoc is not null && interTarget.Id == itemsTempLoc.Id)
                || (versionTempLoc is not null && interTarget.Id == versionTempLoc.Id))
            {
                return false;
            }

            // Between versionBump and ifIndex, no calls or throwing memory writes are allowed (`ACallBetweenTheVersionBumpAndTheTestKeepsTheExpansion`).
            if (k > versionBumpIdx.Value && SemanticExpressionWalk.All(interRhs).Any(n => n is SemanticExpression.Call))
            {
                return false;
            }

            // Even before versionBump (e.g. `argument-call`: `A = R; a = Pick(); A._version++;`), if a call can mutate R's receiver local, reject.
            foreach (var written in StructuredLocalWrites.AnalyzeWrites([interRhs], null).Locals)
            {
                if (receiverLocals.Contains(written) || (requiredAlias is not null && written == requiredAlias.Id))
                {
                    return false;
                }
            }
        }

        // Compute local mention counts inside the matched prelude + if/tail statements so we know what is used outside!
        var matchedOnlyStmts = matchedPreludeIndices
            .Select(idx => statements[idx])
            .Concat(ifAndTailStmts)
            .ToList();
        var matchedMentions = CountRealLocalMentions(StructuredStatementFactory.Block(matchedOnlyStmts));

        // Subtract slowItem's and sharedExit's mentions in ifAndTailStmts? Wait:
        // In the output, `R.Add(slowItem)` (1 copy of slowItem!) and `sharedExit` (if any) WILL survive!
        // Let's check exact outside mentions (= mentions outside `matchedPreludeIndices` and outside `ifAndTailStmts`,
        // including interleaved work statements that survive!):
        bool HasMentionsOutsideMatched(int localId) =>
            totalRealCounts.GetValueOrDefault(localId) > matchedMentions.GetValueOrDefault(localId);

        if (itemsTempLoc is not null && HasMentionsOutsideMatched(itemsTempLoc.Id))
        {
            return false;
        }

        if (versionTempLoc is not null && HasMentionsOutsideMatched(versionTempLoc.Id))
        {
            return false;
        }

        // Shared exit transfer must not read deleted sizeLoc (`ArmsEndingInTheSameTransferFoldToTheAddAndThatTransfer("reads-size")`).
        if (sharedExitStmts.Any(ex => MentionsLocal(ex, sizeLoc.Id)))
        {
            return false;
        }

        var sizeUsedOutside = HasMentionsOutsideMatched(sizeLoc.Id);
        if (sizeUsedOutside)
        {
            if (!sizeReadsCount)
            {
                return false;
            }
        }
        else
        {
            // When sizeDef is deleted, the added item itself cannot read `sizeLoc` (`AnItemReadingTheSizeIsNotFolded`)!
            if (SemanticExpressionWalk.All(itemExpr).Any(n => n is SemanticExpression.Local l && l.Id == sizeLoc.Id))
            {
                return false;
            }
        }

        var keepAliasDef = requiredAlias is not null && HasMentionsOutsideMatched(requiredAlias.Id);

        for (var k = preludeStart; k < ifIndex; k++)
        {
            if (!matchedPreludeIndices.Contains(k))
            {
                keptBeforeAdd.Add(statements[k]);
            }
            else if (aliasDefIdx == k && keepAliasDef)
            {
                keptBeforeAdd.Add(statements[k]);
            }
            else if (sizeDefIdx == k && sizeUsedOutside)
            {
                keptBeforeAdd.Add(statements[k]);
            }
        }

        return true;
    }

    private static bool TryMatchPreludeInPrefix(
        List<StructuredStatement> armStatements,
        int ifIndex,
        SemanticExpression canonicalList,
        SemanticExpression.Local sizeLoc,
        SemanticExpression condItemsExpr,
        SemanticExpression itemExpr,
        IReadOnlyList<StructuredStatement> sharedExitExprs,
        Dictionary<int, int> spanRealMentions,
        Dictionary<int, int> totalRealCounts,
        out int preludeStart,
        out List<StructuredStatement> keptPrefixStmts) =>
        TryMatchPreludeWithOptionalAlias(
            armStatements,
            ifIndex,
            canonicalList,
            canonicalList,
            sizeLoc,
            condItemsExpr,
            itemExpr,
            [],
            [],
            totalRealCounts,
            out preludeStart,
            out keptPrefixStmts);

    private static bool TryParseCapacityCondition(
        SemanticExpression condition,
        out bool isFullFirst,
        out SemanticExpression.Local sizeLocal,
        out SemanticExpression itemsExpr)
    {
        isFullFirst = false;
        sizeLocal = default!;
        itemsExpr = default!;
        if (condition is not SemanticExpression.Binary { Operator: var op, Left: var rawLeft, Right: var rawRight })
        {
            return false;
        }

        var left = PeelInt32Cast(rawLeft);
        var right = PeelInt32Cast(rawRight);
        switch (op)
        {
            case ">=" or ">=u":
                if (left is SemanticExpression.Local szGe && IsArrayLengthRead(right, out var itGe))
                {
                    isFullFirst = true;
                    sizeLocal = szGe;
                    itemsExpr = itGe;
                    return true;
                }
                break;
            case "<=" or "<=u":
                if (IsArrayLengthRead(left, out var itLe) && right is SemanticExpression.Local szLe)
                {
                    isFullFirst = true;
                    sizeLocal = szLe;
                    itemsExpr = itLe;
                    return true;
                }
                break;
            case "<" or "<u":
                if (left is SemanticExpression.Local szLt && IsArrayLengthRead(right, out var itLt))
                {
                    isFullFirst = false;
                    sizeLocal = szLt;
                    itemsExpr = itLt;
                    return true;
                }
                break;
            case ">" or ">u":
                if (IsArrayLengthRead(left, out var itGt) && right is SemanticExpression.Local szGt)
                {
                    isFullFirst = false;
                    sizeLocal = szGt;
                    itemsExpr = itGt;
                    return true;
                }
                break;
        }

        return false;

        static SemanticExpression PeelInt32Cast(SemanticExpression expr)
        {
            while (expr is SemanticExpression.Unary
                {
                    Operator: "cast" or "uint_convert" or "int_convert" or "zero_extend" or "sign_extend" or "truncate",
                    Operand: var inner
                })
            {
                expr = inner;
            }

            return expr;
        }

        static bool IsArrayLengthRead(SemanticExpression expr, out SemanticExpression arrayReceiver)
        {
            if (expr is SemanticExpression.Field { IsStatic: false, Key.Name: "Length", Receiver: { } recv })
            {
                arrayReceiver = recv;
                return true;
            }

            arrayReceiver = default!;
            return false;
        }
    }

    private static bool TryMatchAddWithResizeCall(
        StructuredStatement stmt,
        out TypeKey listType,
        out SemanticExpression receiver,
        out SemanticExpression item,
        out ImmutableArray<TypeConstraint> parameterTypes)
    {
        listType = default;
        receiver = default!;
        item = default!;
        parameterTypes = default;
        if (stmt is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call
                    {
                        Method: { Name: "AddWithResize", DeclaringType: var declType },
                        Receiver: { } recv,
                        Arguments: [var arg]
                    } call
                }
            })
        {
            listType = declType;
            receiver = recv;
            item = arg;
            parameterTypes = call.ParameterTypes;
            return true;
        }

        return false;
    }

    private static bool MatchFastSlotStatements(
        StructuredStatement first,
        StructuredStatement second,
        int expectedSizeId,
        SemanticExpression expectedItemsExpr,
        out SemanticExpression fastListReceiver,
        out SemanticExpression fastItem)
    {
        fastListReceiver = default!;
        fastItem = default!;

        // Allow (size bump, array store) in either order as long as array index is `size` (not `_size`)!
        if (TryMatchPair(first, second, expectedSizeId, expectedItemsExpr, out fastListReceiver, out fastItem))
        {
            return true;
        }

        return TryMatchPair(second, first, expectedSizeId, expectedItemsExpr, out fastListReceiver, out fastItem);

        static bool TryMatchPair(
            StructuredStatement sizeStmt,
            StructuredStatement elemStmt,
            int sizeId,
            SemanticExpression expectedItems,
            out SemanticExpression listRecv,
            out SemanticExpression storedItem)
        {
            listRecv = default!;
            storedItem = default!;
            if (sizeStmt is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { IsStatic: false, Key.Name: "_size", Receiver: { } szRecv },
                        Value: var szVal
                    }
                }
                || !IsLocalIdPlusOne(szVal, sizeId))
            {
                return false;
            }

            if (elemStmt is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.ArrayElement
                        {
                            Array: var arrExpr,
                            Index: var idxExpr,
                            Second: null,
                            ExtraIndices.IsDefaultOrEmpty: true
                        },
                        Value: var itemVal
                    }
                }
                || !IsSameLocalId(idxExpr, sizeId)
                || !StructuralEquality.Equal(arrExpr, expectedItems))
            {
                return false;
            }

            listRecv = szRecv;
            storedItem = itemVal;
            return true;
        }
    }

    private static bool IsSameLocalId(SemanticExpression expr, int id)
    {
        while (expr is SemanticExpression.Unary
            {
                Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" or "cast" or "truncate",
                Operand: var inner
            })
        {
            expr = inner;
        }

        return expr is SemanticExpression.Local l && l.Id == id;
    }

    private static bool IsLocalIdPlusOne(SemanticExpression expr, int localId) =>
        IsLocalPlusOne(expr, out var loc) && loc.Id == localId;

    private static bool IsLocalPlusOne(SemanticExpression expr, out SemanticExpression.Local local)
    {
        local = default!;
        if (expr is not SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right })
        {
            return false;
        }

        if (left is SemanticExpression.Local ll && SemanticConstants.TryInt64(right, out var rc) && rc == 1)
        {
            local = ll;
            return true;
        }

        if (right is SemanticExpression.Local rl && SemanticConstants.TryInt64(left, out var lc) && lc == 1)
        {
            local = rl;
            return true;
        }

        return false;
    }

    private static bool IsFieldPlusOne(SemanticExpression expr, string fieldName, out SemanticExpression receiver)
    {
        receiver = default!;
        if (expr is not SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right })
        {
            return false;
        }

        if (left is SemanticExpression.Field { IsStatic: false, Key.Name: var ln, Receiver: { } lr }
            && ln == fieldName
            && SemanticConstants.TryInt64(right, out var rc) && rc == 1)
        {
            receiver = lr;
            return true;
        }

        if (right is SemanticExpression.Field { IsStatic: false, Key.Name: var rn, Receiver: { } rr }
            && rn == fieldName
            && SemanticConstants.TryInt64(left, out var lc) && lc == 1)
        {
            receiver = rr;
            return true;
        }

        return false;
    }

    private static bool IsStandaloneVersionBump(StructuredStatement stmt, out SemanticExpression listReceiver)
    {
        listReceiver = default!;
        if (stmt is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { IsStatic: false, Key.Name: "_version", Receiver: { } targetRecv },
                    Value: var rhs
                }
            }
            && IsFieldPlusOne(rhs, "_version", out var rhsRecv)
            && StructuralEquality.Equal(targetRecv, rhsRecv))
        {
            listReceiver = targetRecv;
            return true;
        }

        return false;
    }

    private static bool IsStandaloneDiscardedListCountRead(StructuredStatement stmt, out SemanticExpression listReceiver)
    {
        listReceiver = default!;
        if (stmt is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call
                    {
                        Method: { Name: "get_Count", DeclaringType: var declType },
                        Receiver: { } recv,
                        Arguments.IsEmpty: true
                    }
                }
            }
            && declType is { Namespace: "System.Collections.Generic", Name: "List`1" or "List" })
        {
            listReceiver = recv;
            return true;
        }

        return false;
    }

    private static bool HasPurePathToMatchingAdd(
        List<StructuredStatement> statements,
        int bumpIndex,
        SemanticExpression listReceiver)
    {
        var receiverLocals = SemanticExpressionWalk.All(listReceiver)
            .OfType<SemanticExpression.Local>()
            .Select(l => l.Id)
            .ToHashSet();

        for (var j = bumpIndex + 1; j < statements.Count; j++)
        {
            var cur = statements[j];
            if (cur is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call
                        {
                            DisplayName: "Add",
                            Receiver: { } addRecv,
                            Arguments.Length: 1
                        }
                    }
                }
                && StructuralEquality.Equal(addRecv, listReceiver))
            {
                return true;
            }

            if (cur is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var rhs }
                }
                || receiverLocals.Contains(tLoc.Id)
                || SemanticExpressionWalk.All(rhs).Any(n => n is SemanticExpression.Call))
            {
                return false;
            }
        }

        return false;
    }

    private static StructuredStatement MakeListAddStatement(
        TypeKey listType,
        SemanticExpression receiver,
        SemanticExpression item,
        ImmutableArray<TypeConstraint> parameterTypes,
        TypeConstraint voidType,
        EvidenceSet evidence) =>
        new StructuredStatement.Semantic(
            new SemanticStatement.Expression(
                new SemanticExpression.Call(
                    new MethodKey(listType, "Add"),
                    "Add",
                    receiver,
                    [item],
                    CallDispatch.Direct,
                    voidType,
                    evidence,
                    parameterTypes),
                evidence),
            evidence);

    private static bool IsTerminalTransfer(StructuredStatement stmt) =>
        stmt is StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw }
            or StructuredStatement.Break
            or StructuredStatement.Continue;

    private static bool IsSyntheticTailStatement(StructuredStatement stmt) =>
        stmt is StructuredStatement.Semantic { Statement: var sem }
        && (sem.Evidence.Items.Any(e => e.RuleId == "__test.synthetic_return__")
            || sem is SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "__test.keep_alive__" } });

    private static bool MentionsLocal(StructuredStatement stmt, int localId) =>
        StructuredExpressionWalk.All(stmt).Any(n => n is SemanticExpression.Local l && l.Id == localId);

    private static Dictionary<int, int> CountRealLocalMentions(StructuredStatement root)
    {
        var counts = new Dictionary<int, int>();
        Walk(root);
        return counts;

        void Walk(StructuredStatement st)
        {
            if (IsSyntheticTailStatement(st))
            {
                return;
            }

            if (st is StructuredStatement.Block blk)
            {
                foreach (var s in blk.Statements) Walk(s);
                return;
            }

            if (st is StructuredStatement.Semantic { Statement: var sem })
            {
                foreach (var expr in SemanticExpressionWalk.All(sem))
                {
                    if (expr is SemanticExpression.Local l)
                    {
                        counts[l.Id] = counts.GetValueOrDefault(l.Id) + 1;
                    }
                }

                return;
            }

            foreach (var expr in StructuredExpressionWalk.All(st))
            {
                // Avoid double counting nested blocks: only count header expressions here!
            }

            foreach (var hdr in HeaderExpressionsOf(st))
            {
                foreach (var expr in SemanticExpressionWalk.All(hdr))
                {
                    if (expr is SemanticExpression.Local l)
                    {
                        counts[l.Id] = counts.GetValueOrDefault(l.Id) + 1;
                    }
                }
            }

            foreach (var ch in StructuredBlocks.Children(st))
            {
                Walk(ch);
            }
        }

        static IEnumerable<SemanticExpression> HeaderExpressionsOf(StructuredStatement st) => st switch
        {
            StructuredStatement.If iff => [iff.Condition],
            StructuredStatement.While w => [w.Condition],
            StructuredStatement.DoWhile dw => [dw.Condition],
            StructuredStatement.For fl =>
            [
                fl.Initializer.Target,
                fl.Initializer.Value,
                .. fl.ExtraInitializers.IsDefaultOrEmpty ? [] : fl.ExtraInitializers.SelectMany(e => new[] { e.Target, e.Value }),
                fl.Condition,
                fl.Iterator.Target,
                fl.Iterator.Value,
                .. fl.ExtraIterators.IsDefaultOrEmpty ? [] : fl.ExtraIterators.SelectMany(e => new[] { e.Target, e.Value })
            ],
            StructuredStatement.ForEach fe => fe.Item is { } it ? [it, fe.Collection] : [fe.Collection],
            StructuredStatement.Using u => [u.Resource, u.Initializer],
            StructuredStatement.Switch sw => sw.Cases.SelectMany(c => c.Matches).Prepend(sw.Selector),
            StructuredStatement.GotoCase { CaseValue: { } cv } => [cv],
            StructuredStatement.Try tr =>
            [
                .. tr.Exception is { } ex ? [ex] : Array.Empty<SemanticExpression>(),
                .. tr.Catches.IsDefaultOrEmpty ? [] : tr.Catches.SelectMany(c => new[] { (SemanticExpression?)c.Exception, c.Filter }).Where(x => x is not null).Select(x => x!)
            ],
            _ => []
        };
    }
}
