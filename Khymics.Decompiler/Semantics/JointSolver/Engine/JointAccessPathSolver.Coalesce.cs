using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static partial class JointAccessPathSolver
{
    // =========================================================================
    // 6. 终态清理辅助：填充存储消除、残留宽存储切片、完整值拷贝合并、残余通道读取消解
    // =========================================================================

    private static (SemanticMethod Method, int Folded) EliminatePaddingAndRedundantStores(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        int pointerSize)
    {
        var facts = new AccessPathFacts(method, lookup, pointerSize: pointerSize);
        var evaluator = new AddressEvaluator(facts);
        var context = method.Method.DeclaringType;
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var blk in method.Blocks)
        {
            var outStmts = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
            var changed = false;

            for (var idx = 0; idx < blk.Statements.Length; idx++)
            {
                evaluator.Use = (blk.Id, idx);
                var st = blk.Statements[idx];
                if (st is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: var args } store
                    && UnifiedMemoryFacts.StoreBaseIndex(store) == 1
                    && args.Length is 2 or 3
                    && UnifiedMemoryFacts.IsZeroOrDefaultExpression(args[0]))
                {
                    long disp = 0;
                    if ((args.Length == 2 || SymbolicAddressLattice.TryEvaluateConstantInt64(args[2], facts.SingleDefinitions, out disp))
                        && evaluator.Evaluate(args[1], disp, out _) is { Terms.IsDefaultOrEmpty: true } lin)
                    {
                        var w = store.AccessWidth > 0 ? store.AccessWidth : UnifiedMemoryFacts.Width(args[0].Type, pointerSize) ?? 0;
                        if (w > 0 && IsProvenAlignmentPaddingRange(lin, w, lookup, context, pointerSize))
                        {
                            folded++;
                            changed = true;
                            continue;
                        }
                    }
                }

                outStmts.Add(st);
            }

            if (changed)
            {
                rewritten[blk.Id] = blk with { Statements = outStmts.ToImmutable() };
            }
        }

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static (SemanticMethod Method, int Folded) SliceLeftoverWideStores(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        IConstantMemoryReader? constants,
        int pointerSize)
    {
        var phiFolded = 0;
        if (method.Blocks.Any(b => b.Statements.Any(s => s is SemanticStatement.StoreIntrinsic { Name: "store.compound" })))
        {
            method = ScalarizePhiJoinedWideCompoundStores(method, lookup, constants, pointerSize, ref phiFolded);
        }

        if (!method.Blocks.Any(b => b.Statements.Any(s => s is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" })))
        {
            return (method, phiFolded);
        }

        var facts = new AccessPathFacts(method, lookup, pointerSize: pointerSize);
        var evaluator = new AddressEvaluator(facts);
        var context = method.Method.DeclaringType;
        var resolver = new AccessPathResolver(lookup, context, method.Abi)
        {
            Definition = facts.SingleDefinition,
            ArrayRankWitnesses = () => facts.ArrayRankWitnesses
        };
        var state = JointAnalysisState.Build(method, lookup, lookup as IAbiLayoutClassifier);
        var staticLookup = lookup as IStaticFieldLookup;

        var folded = phiFolded;
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var blk in method.Blocks)
        {
            var outStmts = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length + 4);
            var changed = false;

            for (var idx = 0; idx < blk.Statements.Length; idx++)
            {
                evaluator.Use = (blk.Id, idx);
                var st = blk.Statements[idx];
                if (st is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store)
                {
                    var killedAfter = CollectSubsequentSameBlockKilledRanges(blk.Statements, idx, lookup, context, facts.SingleDefinitions, pointerSize);
                    if (TryResolveStoreStatement(store, evaluator, resolver, state, lookup, staticLookup, constants, facts.SingleDefinitions, context, pointerSize, out var sliced, killedAfter))
                    {
                        outStmts.AddRange(sliced);
                        folded += Math.Max(1, sliced.Length);
                        changed = true;
                        continue;
                    }
                }

                outStmts.Add(st);
            }

            if (changed)
            {
                rewritten[blk.Id] = blk with { Statements = outStmts.ToImmutable() };
            }
        }

        return folded == 0
            ? (method, 0)
            : (rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static SemanticMethod ScalarizePhiJoinedWideCompoundStores(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        IConstantMemoryReader? constants,
        int pointerSize,
        ref int folded)
    {
        var facts = new AccessPathFacts(method, lookup, pointerSize: pointerSize);
        var defsByLocal = new Dictionary<int, List<(int BlockId, int StmtIdx, SemanticExpression Value)>>();
        foreach (var blk in method.Blocks)
        {
            for (var i = 0; i < blk.Statements.Length; i++)
            {
                if (blk.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var val })
                {
                    (defsByLocal.TryGetValue(tLoc.Id, out var list) ? list : defsByLocal[tLoc.Id] = []).Add((blk.Id, i, val));
                }
            }
        }

        var evaluator = new AddressEvaluator(facts);
        var context = method.Method.DeclaringType;
        var resolver = new AccessPathResolver(lookup, context, method.Abi)
        {
            Definition = facts.SingleDefinition,
            ArrayRankWitnesses = () => facts.ArrayRankWitnesses
        };
        var state = JointAnalysisState.Build(method, lookup, lookup as IAbiLayoutClassifier);
        var staticLookup = lookup as IStaticFieldLookup;
        var nextLocal = NextFreshLocalId(method);

        var insertedAfterDef = new Dictionary<(int BlockId, int StmtIdx), List<SemanticStatement>>();
        var replacedStores = new Dictionary<(int BlockId, int StmtIdx), List<SemanticStatement>>();

        foreach (var blk in method.Blocks)
        {
            for (var idx = 0; idx < blk.Statements.Length; idx++)
            {
                if (blk.Statements[idx] is not SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.compound",
                        Arguments: var args
                    } store
                    || UnifiedMemoryFacts.StoreBaseIndex(store) is not { } addrIdx
                    || addrIdx is not (1 or 2)
                    || args.Length - addrIdx is not (1 or 2))
                {
                    continue;
                }

                // Only target stores where at least one value lane is a multi-definition Local (`!SingleDefinitions.ContainsKey`).
                var hasMultiDefLane = false;
                for (var vi = 0; vi < addrIdx; vi++)
                {
                    if (args[vi] is SemanticExpression.Local vl && !facts.SingleDefinitions.ContainsKey(vl.Id)
                        && defsByLocal.TryGetValue(vl.Id, out var vlDefs) && vlDefs.Count >= 2)
                    {
                        hasMultiDefLane = true;
                    }
                }

                if (!hasMultiDefLane)
                {
                    continue;
                }

                long baseDisp = 0;
                if (args.Length == addrIdx + 2 && !SymbolicAddressLattice.TryEvaluateConstantInt64(args[addrIdx + 1], facts.SingleDefinitions, out baseDisp))
                {
                    continue;
                }

                evaluator.Use = (blk.Id, idx);
                var baseLin = evaluator.Evaluate(args[addrIdx], baseDisp, out _);
                if (baseLin is null || baseLin.Base is null)
                {
                    continue;
                }

                var totalW = store.AccessWidth > 0 ? store.AccessWidth : addrIdx * 16;
                var eachW = totalW / addrIdx;
                if (eachW is not (8 or 16))
                {
                    continue;
                }

                var storeReplacements = new List<SemanticStatement>();
                var pendingDefInserts = new List<((int BlockId, int StmtIdx) Site, SemanticStatement Assign)>();
                var allLanesOk = true;

                for (var vi = 0; vi < addrIdx && allLanesOk; vi++)
                {
                    var laneVal = args[vi];
                    var laneBaseLin = baseLin with { Offset = baseLin.Offset + vi * eachW };

                    if (laneVal is SemanticExpression.Local mLoc
                        && !facts.SingleDefinitions.ContainsKey(mLoc.Id)
                        && defsByLocal.TryGetValue(mLoc.Id, out var mDefs)
                        && mDefs.Count >= 2
                        && mDefs.Select(d => d.BlockId).Distinct().Count() == mDefs.Count)
                    {
                        // Resolve leaf fields across `[0, eachW)`
                        var cursor = 0;
                        while (cursor < eachW)
                        {
                            var probeAddr = laneBaseLin with { Offset = laneBaseLin.Offset + cursor };
                            SemanticExpression? matchedField = null;
                            var matchedW = 0;
                            foreach (var cw in (ReadOnlySpan<int>)[8, 4, 2, 1])
                            {
                                if (cursor + cw > eachW) continue;
                                resolver.Aggregate = false;
                                resolver.AccessBytes = cw;
                                resolver.ExactWidth = true;
                                if (resolver.Resolve(probeAddr, new TypeConstraint.Unknown(store.Evidence), store.Evidence, out _) is { } lf
                                    && !AccessPathResolver.IsReadOnlyRuntimeMember(lf)
                                    && UnifiedMemoryFacts.FieldByteWidth(lf.Type, lookup, context, pointerSize) == cw)
                                {
                                    matchedField = lf;
                                    matchedW = cw;
                                    break;
                                }
                            }

                            if (matchedField is null)
                            {
                                if (IsProvenAlignmentPaddingRange(probeAddr, 1, lookup, context, pointerSize))
                                {
                                    cursor++;
                                    continue;
                                }

                                allLanesOk = false;
                                break;
                            }

                            var freshScalar = new SemanticExpression.Local(nextLocal++, null, matchedField.Type, store.Evidence);
                            foreach (var defSite in mDefs)
                            {
                                evaluator.Use = (defSite.BlockId, defSite.StmtIdx);
                                var defConst = TryExtractConstantVectorBytes(defSite.Value, eachW, constants, facts.SingleDefinitions);
                                if (!TryExtractTypedByteSliceFromWideValue(
                                        defSite.Value, defConst, cursor, matchedW, matchedField.Type,
                                        evaluator, resolver, lookup, facts.SingleDefinitions, context, pointerSize, store.Evidence,
                                        out var defSlice, state, staticLookup))
                                {
                                    allLanesOk = false;
                                    break;
                                }

                                pendingDefInserts.Add(((defSite.BlockId, defSite.StmtIdx), new SemanticStatement.Assign(freshScalar, defSlice, store.Evidence)));
                            }

                            if (!allLanesOk)
                            {
                                break;
                            }

                            storeReplacements.Add(new SemanticStatement.Assign(matchedField, freshScalar, store.Evidence));
                            cursor += matchedW;
                        }
                    }
                    else
                    {
                        evaluator.Use = (blk.Id, idx);
                        if (!TrySliceWideStoreIntoLeafAssignments(
                                laneBaseLin, laneVal, eachW, evaluator, resolver, lookup, constants,
                                facts.SingleDefinitions, context, pointerSize, store.Evidence, out var singleLaneSliced,
                                killedAfter: null, state, staticLookup))
                        {
                            allLanesOk = false;
                            break;
                        }

                        storeReplacements.AddRange(singleLaneSliced);
                    }
                }

                if (allLanesOk && storeReplacements.Count > 0)
                {
                    replacedStores[(blk.Id, idx)] = storeReplacements;
                    foreach (var (site, insAssign) in pendingDefInserts)
                    {
                        (insertedAfterDef.TryGetValue(site, out var insList) ? insList : insertedAfterDef[site] = []).Add(insAssign);
                    }

                    folded += storeReplacements.Count;
                }
            }
        }

        if (replacedStores.Count == 0)
        {
            return method;
        }

        var newBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var blk in method.Blocks)
        {
            var blkTouched = false;
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length + 8);
            for (var idx = 0; idx < blk.Statements.Length; idx++)
            {
                if (replacedStores.TryGetValue((blk.Id, idx), out var repList))
                {
                    builder.AddRange(repList);
                    blkTouched = true;
                    continue;
                }

                builder.Add(blk.Statements[idx]);
                if (insertedAfterDef.TryGetValue((blk.Id, idx), out var afterList))
                {
                    builder.AddRange(afterList);
                    blkTouched = true;
                }
            }

            if (blkTouched)
            {
                newBlocks[blk.Id] = blk with { Statements = builder.ToImmutable() };
            }
        }

        return IncrementalJointWorklist.PruneDeadPureLocalsIncremental(SemanticReachability.KeepReachable(method, newBlocks)).Method;
    }

    private static (SemanticMethod Method, int Folded) CoalesceCompleteFieldCopies(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var singleDefs = SemanticDefinitions.Collect(method);
        var byRef = SemanticDefinitions.ByRefArguments(method);
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        SemanticExpression ExpandSingleDefStructChain(SemanticExpression expr, HashSet<int> writtenInBlockSoFar, int depth = 0)
        {
            if (depth > 4)
            {
                return expr;
            }

            var cur = expr;
            while (cur is SemanticExpression.Unary { Operator: "cast", Operand: var castOp }
                && TypeConstraintShape.Same(castOp.Type, cur.Type))
            {
                cur = castOp;
            }

            if (cur is SemanticExpression.Local loc
                && !byRef.Contains(loc.Id)
                && singleDefs.TryGetValue(loc.Id, out var def)
                && !SemanticExpressionWalk.All(def).Any(n => n is SemanticExpression.Local dl && (byRef.Contains(dl.Id) || writtenInBlockSoFar.Contains(dl.Id))))
            {
                return ExpandSingleDefStructChain(def, writtenInBlockSoFar, depth + 1);
            }

            if (cur is SemanticExpression.Field { IsStatic: false, Receiver: { } fRecv } fld)
            {
                var expRecv = ExpandSingleDefStructChain(fRecv, writtenInBlockSoFar, depth + 1);
                return ReferenceEquals(expRecv, fRecv) ? fld : fld with { Receiver = expRecv };
            }

            return cur;
        }

        foreach (var blk in method.Blocks)
        {
            var stmts = blk.Statements.ToBuilder();
            var changed = false;
            var noEh = blk.ExceptionSuccessors.IsDefaultOrEmpty;

            SemanticExpression UnwrapRaw32BitChain(SemanticExpression expr, HashSet<int> writtenSoFar, int depth = 0)
            {
                if (depth > 6)
                {
                    return expr;
                }

                var cur = ExpandSingleDefStructChain(expr, writtenSoFar, depth);
                if (cur is SemanticExpression.Unary
                    {
                        Operator: "bit_cast" or "cast" or "int_convert" or "float_convert",
                        Operand: var uOp
                    })
                {
                    return UnwrapRaw32BitChain(uOp, writtenSoFar, depth + 1);
                }

                if (cur is SemanticExpression.Call
                    {
                        Receiver: null,
                        Method: { DeclaringType.Name: "BitConverter", Name: "SingleToInt32Bits" or "Int32BitsToSingle" },
                        Arguments: [var bcArg]
                    })
                {
                    return UnwrapRaw32BitChain(bcArg, writtenSoFar, depth + 1);
                }

                return cur;
            }

            // A0) 同块内被同结构体其它无副作用字段写隔开的嵌套子字段写归并：
            // 如 `dst.point.x = src.point.x; dst.point.y = src.point.y; dst.normal = ...; dst.point.z = src.point.z;` -> `dst.point = src.point;`
            // 以及 `dst.point = new Vector3(a, b); dst.normal = ...; dst.point.z = c;` -> `dst.point = new Vector3(a, b, c);`
            for (var si = 0; si < stmts.Count; si++)
            {
                if (stmts[si] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field
                        {
                            IsStatic: false,
                            Receiver: SemanticExpression.Field
                            {
                                IsStatic: false,
                                Receiver: SemanticExpression.Local outerDstLoc,
                                Type: TypeConstraint.ManagedValue { Type: var subVt }
                            } subDstField,
                            Key.Name: var subF0
                        }
                    } firstSubAssign
                    && lookup.ValueTypeInstanceFields(subVt, context) is { Length: >= 2 and <= 4 } subParts
                    && CanReorderInBlock(firstSubAssign.Value, noEh))
                {
                    var matchedIndices = new List<int> { si };
                    var matchedSubValues = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal)
                    {
                        [subF0] = firstSubAssign.Value
                    };
                    var usedInMatchedRhs = SemanticExpressionWalk.All(firstSubAssign.Value)
                        .OfType<SemanticExpression.Local>()
                        .Select(l => l.Id)
                        .ToHashSet();

                    for (var sj = si + 1; sj < stmts.Count && matchedSubValues.Count < subParts.Length; sj++)
                    {
                        if (stmts[sj] is SemanticStatement.Assign
                            {
                                Target: SemanticExpression.Field
                                {
                                    IsStatic: false,
                                    Receiver: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local l2 } sub2,
                                    Key.Name: var subFk
                                },
                                Value: var valK
                            }
                            && l2.Id == outerDstLoc.Id
                            && string.Equals(sub2.Key.Name, subDstField.Key.Name, StringComparison.Ordinal)
                            && !SemanticExpressionWalk.All(valK).Any(n => n is SemanticExpression.Local rl && rl.Id == outerDstLoc.Id)
                            && CanReorderInBlock(valK, noEh))
                        {
                            if (matchedSubValues.ContainsKey(subFk))
                            {
                                break;
                            }

                            matchedIndices.Add(sj);
                            matchedSubValues[subFk] = valK;
                            foreach (var ul in SemanticExpressionWalk.All(valK).OfType<SemanticExpression.Local>())
                            {
                                usedInMatchedRhs.Add(ul.Id);
                            }

                            continue;
                        }

                        // 允许跨过对 `outerDstLoc` 其它不重叠顶层字段的纯写入，或与 `outerDstLoc` 无关的纯局部赋值
                        if (stmts[sj] is SemanticStatement.Assign { Target: var midTgt, Value: var midRhs }
                            && CanReorderInBlock(midRhs, noEh)
                            && !SemanticExpressionWalk.All(midRhs).Any(n => n is SemanticExpression.Local rl && rl.Id == outerDstLoc.Id))
                        {
                            if (midTgt is SemanticExpression.Local midLoc
                                && midLoc.Id != outerDstLoc.Id
                                && !usedInMatchedRhs.Contains(midLoc.Id))
                            {
                                continue;
                            }

                            if (midTgt is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local midRecv, Key.Name: var midField }
                                && midRecv.Id == outerDstLoc.Id
                                && !string.Equals(midField, subDstField.Key.Name, StringComparison.Ordinal))
                            {
                                continue;
                            }
                        }

                        break;
                    }

                    if (matchedSubValues.Count == subParts.Length && subParts.All(p => matchedSubValues.ContainsKey(p.Key.Name)))
                    {
                        var writtenBeforeSi = new HashSet<int>();
                        for (var pre = 0; pre < si; pre++)
                        {
                            if (stmts[pre] is SemanticStatement.Assign { Target: SemanticExpression.Local preLoc })
                            {
                                writtenBeforeSi.Add(preLoc.Id);
                            }
                        }

                        var orderedSub = subParts.OrderBy(p => p.Offset).ToArray();
                        SemanticExpression? commonSubSrc = null;
                        var allFromSameSubSrc = true;
                        var ctorArgs = ImmutableArray.CreateBuilder<SemanticExpression>(orderedSub.Length);
                        var ctorParamTypes = ImmutableArray.CreateBuilder<TypeConstraint>(orderedSub.Length);

                        foreach (var part in orderedSub)
                        {
                            var rawPartVal = matchedSubValues[part.Key.Name];
                            ctorArgs.Add(rawPartVal);
                            ctorParamTypes.Add(part.Type);

                            var expVal = ExpandSingleDefStructChain(rawPartVal, writtenBeforeSi);
                            if (expVal is SemanticExpression.Field { IsStatic: false, Receiver: { } pRecv, Key.Name: var pFn }
                                && string.Equals(pFn, part.Key.Name, StringComparison.Ordinal)
                                && pRecv.Type is TypeConstraint.ManagedValue { Type: var pVt }
                                && AccessPathFacts.SameType(pVt, subVt)
                                && IsPureRepeatableStructValue(pRecv))
                            {
                                if (commonSubSrc is null)
                                {
                                    commonSubSrc = pRecv;
                                }
                                else if (!SemanticDefinitions.StructurallyEqual(commonSubSrc, pRecv))
                                {
                                    allFromSameSubSrc = false;
                                }
                            }
                            else
                            {
                                allFromSameSubSrc = false;
                            }
                        }

                        SemanticExpression mergedRhs = allFromSameSubSrc && commonSubSrc is not null
                            ? commonSubSrc
                            : new SemanticExpression.NewObject(
                                subVt,
                                ctorArgs.MoveToImmutable(),
                                new TypeConstraint.ManagedValue(subVt, firstSubAssign.Evidence),
                                firstSubAssign.Evidence)
                            {
                                ParameterTypes = ctorParamTypes.MoveToImmutable()
                            };

                        stmts[si] = new SemanticStatement.Assign(subDstField, mergedRhs, firstSubAssign.Evidence);
                        for (var mi = matchedIndices.Count - 1; mi >= 1; mi--)
                        {
                            stmts.RemoveAt(matchedIndices[mi]);
                        }

                        changed = true;
                        folded++;
                        continue;
                    }
                }

                // A0b) `dst.sub = new T(a, b[, 0f]); [对 dst 其它字段或无关局部的纯写入]; dst.sub.z = c;` -> `dst.sub = new T(a, b, c);`
                if (stmts[si] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field
                        {
                            IsStatic: false,
                            Receiver: SemanticExpression.Local ctorOuterLoc,
                            Type: TypeConstraint.ManagedValue { Type: var pSubVt }
                        } pSubDstField,
                        Value: SemanticExpression.NewObject
                        {
                            ObjectType: var pCtorType,
                            Arguments: { Length: >= 1 } pInitArgs,
                            Members.IsDefaultOrEmpty: true,
                            Type: TypeConstraint.ManagedValue
                        } partialNew
                    } partialSubAssign
                    && AccessPathFacts.SameType(pCtorType, pSubVt)
                    && lookup.ValueTypeInstanceFields(pSubVt, context) is { Length: >= 2 and <= 4 } pSubParts
                    && (pInitArgs.Length == pSubParts.Length - 1
                        || (pInitArgs.Length == pSubParts.Length && IsZeroScalarConstant(pInitArgs[^1]))))
                {
                    var orderedP = pSubParts.OrderBy(p => p.Offset).ToArray();
                    var missingPart = orderedP[^1];
                    int? foundTailIdx = null;
                    SemanticExpression? tailVal = null;
                    var writtenBetween = new HashSet<int>();

                    for (var sj = si + 1; sj < stmts.Count; sj++)
                    {
                        if (stmts[sj] is SemanticStatement.Assign
                            {
                                Target: SemanticExpression.Field
                                {
                                    IsStatic: false,
                                    Receiver: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local tl } tSub,
                                    Key.Name: var tFk
                                },
                                Value: var tVal
                            }
                            && tl.Id == ctorOuterLoc.Id
                            && string.Equals(tSub.Key.Name, pSubDstField.Key.Name, StringComparison.Ordinal)
                            && string.Equals(tFk, missingPart.Key.Name, StringComparison.Ordinal)
                            && !SemanticExpressionWalk.All(tVal).Any(n => n is SemanticExpression.Local rl && (rl.Id == ctorOuterLoc.Id || writtenBetween.Contains(rl.Id)))
                            && CanReorderInBlock(tVal, noEh))
                        {
                            foundTailIdx = sj;
                            tailVal = tVal;
                            break;
                        }

                        if (stmts[sj] is SemanticStatement.Assign { Target: var midT, Value: var midV }
                            && CanReorderInBlock(midV, noEh)
                            && !SemanticExpressionWalk.All(midV).Any(n => n is SemanticExpression.Local rl && rl.Id == ctorOuterLoc.Id))
                        {
                            if (midT is SemanticExpression.Local mLoc && mLoc.Id != ctorOuterLoc.Id)
                            {
                                writtenBetween.Add(mLoc.Id);
                                continue;
                            }

                            if (midT is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local mRecv, Key.Name: var mField }
                                && mRecv.Id == ctorOuterLoc.Id
                                && !string.Equals(mField, pSubDstField.Key.Name, StringComparison.Ordinal))
                            {
                                continue;
                            }
                        }

                        break;
                    }

                    if (foundTailIdx is { } remIdx && tailVal is not null)
                    {
                        var updatedArgs = pInitArgs.Length == pSubParts.Length - 1
                            ? pInitArgs.Add(tailVal)
                            : pInitArgs.SetItem(pInitArgs.Length - 1, tailVal);
                        var fullNew = partialNew with
                        {
                            Arguments = updatedArgs,
                            ParameterTypes = [.. orderedP.Select(p => p.Type)]
                        };
                        stmts[si] = partialSubAssign with { Value = fullNew };
                        stmts.RemoveAt(remIdx);
                        changed = true;
                        folded++;
                        continue;
                    }
                }

                // A0c) 12B 三分量值类型（如 `Vector3`）的 8B 低字整读前缀 + 4B 尾分量补写归并：
                // `low64 = srcSub; ...; dst.sub = low64; ...; dst.sub.z = bit_cast(srcSub.z)`（或 `dst.sub = new Vector3(0f, 0f, bit_cast(srcSub.z))`）-> `dst.sub = srcSub;`
                if (stmts[si] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field
                        {
                            IsStatic: false,
                            Receiver: SemanticExpression.Local rawOuterLoc,
                            Type: TypeConstraint.ManagedValue { Type: var rawSubVt }
                        } rawSubDstField,
                        Value: SemanticExpression.Local { Type: TypeConstraint.Integer { Width: 64 } } rawLowLocal
                    } rawPrefixAssign
                    && !byRef.Contains(rawLowLocal.Id)
                    && singleDefs.TryGetValue(rawLowLocal.Id, out var rawLowDef)
                    && lookup.ValueTypeInstanceFields(rawSubVt, context) is { Length: 3 } rawParts3)
                {
                    var ordered3 = rawParts3.OrderBy(p => p.Offset).ToArray();
                    if (ordered3[0].Offset == 0 && ordered3[1].Offset == 4 && ordered3[2].Offset == 8)
                    {
                        var writtenBeforeSi = new HashSet<int>();
                        for (var pre = 0; pre < si; pre++)
                        {
                            if (stmts[pre] is SemanticStatement.Assign { Target: SemanticExpression.Local preLoc })
                            {
                                writtenBeforeSi.Add(preLoc.Id);
                            }
                        }

                        var expandedLow = ExpandSingleDefStructChain(rawLowDef, writtenBeforeSi);
                        if (!writtenBeforeSi.Contains(rawLowLocal.Id)
                            && expandedLow.Type is TypeConstraint.ManagedValue { Type: var expLowVt }
                            && AccessPathFacts.SameType(expLowVt, rawSubVt)
                            && IsPureRepeatableStructValue(expandedLow))
                        {
                            int? matchedTailIdx = null;
                            var writtenAfterSi = new HashSet<int>(writtenBeforeSi);
                            for (var sj = si + 1; sj < stmts.Count; sj++)
                            {
                                SemanticExpression? candTailExpr = null;
                                if (stmts[sj] is SemanticStatement.Assign
                                    {
                                        Target: SemanticExpression.Field
                                        {
                                            IsStatic: false,
                                            Receiver: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local tl1 } tSub1,
                                            Key.Name: var tFk1
                                        },
                                        Value: var tVal1
                                    }
                                    && tl1.Id == rawOuterLoc.Id
                                    && string.Equals(tSub1.Key.Name, rawSubDstField.Key.Name, StringComparison.Ordinal)
                                    && string.Equals(tFk1, ordered3[2].Key.Name, StringComparison.Ordinal)
                                    && CanReorderInBlock(tVal1, noEh))
                                {
                                    candTailExpr = tVal1;
                                }
                                else if (stmts[sj] is SemanticStatement.Assign
                                    {
                                        Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local tl2, Key.Name: var tSubName2 },
                                        Value: SemanticExpression.NewObject
                                        {
                                            ObjectType: var nwVt,
                                            Arguments: [var z0, var z1, var tVal2],
                                            Members.IsDefaultOrEmpty: true
                                        }
                                    }
                                    && tl2.Id == rawOuterLoc.Id
                                    && string.Equals(tSubName2, rawSubDstField.Key.Name, StringComparison.Ordinal)
                                    && AccessPathFacts.SameType(nwVt, rawSubVt)
                                    && IsZeroScalarConstant(z0)
                                    && IsZeroScalarConstant(z1)
                                    && CanReorderInBlock(tVal2, noEh))
                                {
                                    candTailExpr = tVal2;
                                }

                                if (candTailExpr is not null)
                                {
                                    var unwrappedTail = UnwrapRaw32BitChain(candTailExpr, writtenAfterSi);
                                    if (unwrappedTail is SemanticExpression.Field { IsStatic: false, Receiver: { } tailSrc, Key.Name: var tailFn }
                                        && string.Equals(tailFn, ordered3[2].Key.Name, StringComparison.Ordinal)
                                        && SemanticDefinitions.StructurallyEqual(tailSrc, expandedLow)
                                        && !SemanticExpressionWalk.All(expandedLow).Any(n => n is SemanticExpression.Local l && writtenAfterSi.Contains(l.Id)))
                                    {
                                        matchedTailIdx = sj;
                                    }

                                    break;
                                }

                                if (stmts[sj] is SemanticStatement.Assign { Target: var midT, Value: var midV }
                                    && CanReorderInBlock(midV, noEh)
                                    && !SemanticExpressionWalk.All(midV).Any(n => n is SemanticExpression.Local rl && rl.Id == rawOuterLoc.Id))
                                {
                                    if (midT is SemanticExpression.Local mLoc && mLoc.Id != rawOuterLoc.Id)
                                    {
                                        writtenAfterSi.Add(mLoc.Id);
                                        continue;
                                    }

                                    if (midT is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local mRecv, Key.Name: var mField }
                                        && mRecv.Id == rawOuterLoc.Id
                                        && !string.Equals(mField, rawSubDstField.Key.Name, StringComparison.Ordinal))
                                    {
                                        continue;
                                    }
                                }

                                break;
                            }

                            if (matchedTailIdx is { } remTailIdx)
                            {
                                stmts[si] = rawPrefixAssign with { Value = expandedLow };
                                stmts.RemoveAt(remTailIdx);
                                changed = true;
                                folded++;
                                continue;
                            }
                        }
                    }
                }
            }

            // A) 表达式树中 `new T(src.f0, src.f1, ...)` 全字段恒等重装归约 -> `src`（如 `new Vector3(Vector3.forward.x, Vector3.forward.y, Vector3.forward.z)` -> `Vector3.forward`）
            var writtenLocalsInBlk = new HashSet<int>();
            for (var ei = 0; ei < stmts.Count; ei++)
            {
                var beforeExpr = folded;
                var nextExprStmt = SemanticExpressionRewrite.Statement(stmts[ei], expr =>
                {
                    if (expr is not SemanticExpression.NewObject
                        {
                            ObjectType: var ctorVt,
                            Arguments: { Length: >= 2 } ctorArgs,
                            Type: TypeConstraint.ManagedValue
                        }
                        || lookup.ValueTypeInstanceFields(ctorVt, context) is not { Length: var fCount } vtFields
                        || fCount != ctorArgs.Length)
                    {
                        return expr;
                    }

                    var ordered = vtFields.OrderBy(f => f.Offset).ToArray();
                    SemanticExpression? commonRecv = null;
                    for (var k = 0; k < ctorArgs.Length; k++)
                    {
                        var argExpr = ExpandSingleDefStructChain(ctorArgs[k], writtenLocalsInBlk);
                        while (argExpr is SemanticExpression.Unary { Operator: "cast", Operand: var innerArg } && TypeConstraintShape.Same(innerArg.Type, ordered[k].Type))
                        {
                            argExpr = innerArg;
                        }

                        if (argExpr is not SemanticExpression.Field { IsStatic: false, Receiver: { } fRecv, Key.Name: var fn }
                            || !string.Equals(fn, ordered[k].Key.Name, StringComparison.Ordinal)
                            || fRecv.Type is not TypeConstraint.ManagedValue { Type: var rVt }
                            || !AccessPathFacts.SameType(rVt, ctorVt))
                        {
                            return expr;
                        }

                        if (commonRecv is null)
                        {
                            if (!IsPureRepeatableStructValue(fRecv))
                            {
                                return expr;
                            }

                            commonRecv = fRecv;
                        }
                        else if (!SemanticDefinitions.StructurallyEqual(commonRecv, fRecv))
                        {
                            return expr;
                        }
                    }

                    if (commonRecv is not null)
                    {
                        folded++;
                        return commonRecv;
                    }

                    return expr;
                });

                if (folded != beforeExpr || !ReferenceEquals(nextExprStmt, stmts[ei]))
                {
                    stmts[ei] = nextExprStmt;
                    changed = true;
                }

                if (stmts[ei] is SemanticStatement.Assign { Target: SemanticExpression.Local wLoc })
                {
                    writtenLocalsInBlk.Add(wLoc.Id);
                }
            }

            static bool TryMatchStructFieldWrite(
                SemanticStatement stmt,
                out SemanticExpression dstReceiver,
                out TypeKey dstVt,
                out string fieldName,
                out SemanticExpression rhsValue,
                out EvidenceSet ev)
            {
                dstReceiver = default!;
                dstVt = default;
                fieldName = string.Empty;
                rhsValue = default!;
                ev = default;
                if (stmt is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue { Type: var vt } } fRecv, Key.Name: var fn },
                        Value: var fVal
                    } fAssign)
                {
                    dstReceiver = fRecv;
                    dstVt = vt;
                    fieldName = fn;
                    rhsValue = fVal;
                    ev = fAssign.Evidence;
                    return true;
                }

                if (stmt is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call
                        {
                            InlinedAccessor: InlinedAccessorKind.Setter,
                            InlinedField: { Name: var sfn },
                            Receiver: { } sRecv,
                            Arguments: [var sVal]
                        }
                    } sExpr)
                {
                    var unwrappedRecv = sRecv is SemanticExpression.AddressOf { Target: var ao } ? ao : sRecv;
                    if (unwrappedRecv.Type is TypeConstraint.ManagedValue { Type: var svt })
                    {
                        dstReceiver = unwrappedRecv;
                        dstVt = svt;
                        fieldName = sfn;
                        rhsValue = sVal;
                        ev = sExpr.Evidence;
                        return true;
                    }
                }

                return false;
            }

            static bool TryMatchStructFieldRead(
                SemanticExpression expr,
                out SemanticExpression srcReceiver,
                out TypeKey srcVt,
                out string fieldName)
            {
                srcReceiver = default!;
                srcVt = default;
                fieldName = string.Empty;
                var cur = expr;
                while (cur is SemanticExpression.Unary
                    {
                        Operator: "cast" or "bit_cast",
                        Type: TypeConstraint.Integer { Width: var ow },
                        Operand: { Type: TypeConstraint.Integer { Width: var iw } } inner
                    } && ow == iw)
                {
                    cur = inner;
                }

                if (cur is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue { Type: var fvt } } fRecv, Key.Name: var fn })
                {
                    srcReceiver = fRecv;
                    srcVt = fvt;
                    fieldName = fn;
                    return true;
                }

                if (cur is SemanticExpression.Call
                    {
                        InlinedAccessor: InlinedAccessorKind.Getter,
                        InlinedField: { Name: var gfn },
                        Receiver: { } gRecv,
                        Arguments.IsEmpty: true
                    })
                {
                    var unwrapped = gRecv is SemanticExpression.AddressOf { Target: var ao } ? ao : gRecv;
                    if (unwrapped.Type is TypeConstraint.ManagedValue { Type: var gvt })
                    {
                        srcReceiver = unwrapped;
                        srcVt = gvt;
                        fieldName = gfn;
                        return true;
                    }
                }

                return false;
            }

            var writtenBeforeI = new HashSet<int>();
            for (var i = 0; i < stmts.Count; i++)
            {
                if (!TryMatchStructFieldWrite(stmts[i], out var dstRecv, out var vt, out var f0, out var rawVal0, out var firstEv))
                {
                    if (stmts[i] is SemanticStatement.Assign { Target: SemanticExpression.Local wl })
                    {
                        writtenBeforeI.Add(wl.Id);
                    }

                    continue;
                }

                var derefVal0 = ExpandSingleDefStructChain(rawVal0, writtenBeforeI);
                if (!TryMatchStructFieldRead(derefVal0, out var srcRecv, out var srcVt, out var sf0)
                    || !TypeKey.SameDefinition(vt, srcVt)
                    || !string.Equals(f0, sf0, StringComparison.Ordinal)
                    || EvaluationEffects.AnyObservable(dstRecv)
                    || !IsPureRepeatableStructValue(srcRecv)
                    || lookup.ValueTypeInstanceFields(vt, context) is not { Length: >= 2 } expectedParts)
                {
                    continue;
                }

                if (i + expectedParts.Length > stmts.Count)
                {
                    continue;
                }

                var seenNames = new HashSet<string>(StringComparer.Ordinal) { f0 };
                var matchedAssignIndices = new List<int> { i };
                var tempWrittenLocals = new HashSet<int>(writtenBeforeI);
                var srcLocals = SemanticExpressionWalk.All(srcRecv).OfType<SemanticExpression.Local>().Select(l => l.Id).ToHashSet();

                for (var scan = i + 1; scan < stmts.Count && seenNames.Count < expectedParts.Length; scan++)
                {
                    if (TryMatchStructFieldWrite(stmts[scan], out var nextDst, out _, out var fk, out var rawValK, out _)
                        && SemanticDefinitions.StructurallyEqual(nextDst, dstRecv))
                    {
                        var derefValK = ExpandSingleDefStructChain(rawValK, tempWrittenLocals);
                        if (!seenNames.Contains(fk)
                            && TryMatchStructFieldRead(derefValK, out var nextSrc, out _, out var sfk)
                            && string.Equals(fk, sfk, StringComparison.Ordinal)
                            && SemanticDefinitions.StructurallyEqual(nextSrc, srcRecv))
                        {
                            seenNames.Add(fk);
                            matchedAssignIndices.Add(scan);
                            continue;
                        }

                        break;
                    }

                    // 允许跨过不读写 `dstRecv` 且不改写 `srcRecv` 依赖局部的纯局部赋值（如 `x8 = array[j + 1].normal.z`）
                    if (dstRecv is SemanticExpression.Local dstLoc
                        && stmts[scan] is SemanticStatement.Assign { Target: SemanticExpression.Local otherLoc, Value: var otherRhs }
                        && otherLoc.Id != dstLoc.Id
                        && !srcLocals.Contains(otherLoc.Id)
                        && CanReorderInBlock(otherRhs, noEh)
                        && !SemanticExpressionWalk.All(otherRhs).Any(n => n is SemanticExpression.Local rl && rl.Id == dstLoc.Id))
                    {
                        tempWrittenLocals.Add(otherLoc.Id);
                        continue;
                    }

                    break;
                }

                if (seenNames.Count != expectedParts.Length || !expectedParts.All(p => seenNames.Contains(p.Key.Name)))
                {
                    continue;
                }

                stmts[i] = new SemanticStatement.Assign(dstRecv, srcRecv, firstEv);
                for (var del = matchedAssignIndices.Count - 1; del >= 1; del--)
                {
                    stmts.RemoveAt(matchedAssignIndices[del]);
                }

                if (dstRecv is SemanticExpression.Local dstLocCleanup && i > 0
                    && stmts[i - 1] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local prevDefTgt,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true }
                    }
                    && prevDefTgt.Id == dstLocCleanup.Id)
                {
                    stmts.RemoveAt(i - 1);
                    i--;
                }

                changed = true;
                folded++;
            }

            // B) 非联合值类型全字段清零合并（忽略尾填充与内部对齐填充，支持嵌套值类型自底向上归并为 `target = Default()`，修复 `WholeValueZeroingExcludesNestedStructTailPadding`）
            for (var round = 0; round < 3; round++)
            {
                var roundMerged = false;
                for (var zi = 0; zi < stmts.Count; zi++)
                {
                    if (stmts[zi] is not SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Field
                            {
                                IsStatic: false,
                                Receiver: { Type: TypeConstraint.ManagedValue { Type: var zVt } } zRecv,
                                Key.Name: var zf0
                            },
                            Value: var zVal0
                        } zFirst
                        || !IsFieldZeroOrDefaultRhs(zVal0)
                        || EvaluationEffects.AnyObservable(zRecv)
                        || !TryGetCompleteNonUnionValueFields(zVt, lookup, context, out var reqZeroFields)
                        || reqZeroFields.Count < 2)
                    {
                        continue;
                    }

                    var seenZeroFields = new HashSet<string>(StringComparer.Ordinal) { zf0 };
                    var zeroIndices = new List<int> { zi };
                    var recvLocals = SemanticExpressionWalk.All(zRecv).OfType<SemanticExpression.Local>().Select(l => l.Id).ToHashSet();

                    for (var zj = zi + 1; zj < stmts.Count && seenZeroFields.Count < reqZeroFields.Count; zj++)
                    {
                        if (stmts[zj] is SemanticStatement.Assign
                            {
                                Target: SemanticExpression.Field { IsStatic: false, Receiver: var nextZRecv, Key.Name: var zfk },
                                Value: var nextZVal
                            }
                            && SemanticDefinitions.StructurallyEqual(nextZRecv, zRecv))
                        {
                            if (!IsFieldZeroOrDefaultRhs(nextZVal) || !reqZeroFields.Contains(zfk))
                            {
                                break;
                            }

                            seenZeroFields.Add(zfk);
                            zeroIndices.Add(zj);
                            continue;
                        }

                        if (stmts[zj] is SemanticStatement.Assign { Target: SemanticExpression.Local tmpL, Value: var tmpRhs }
                            && !recvLocals.Contains(tmpL.Id)
                            && !EvaluationEffects.AnyObservable(tmpRhs)
                            && !SemanticExpressionWalk.All(tmpRhs).Any(n => SemanticDefinitions.StructurallyEqual(n, zRecv)))
                        {
                            continue;
                        }

                        break;
                    }

                    if (seenZeroFields.Count == reqZeroFields.Count && reqZeroFields.All(seenZeroFields.Contains))
                    {
                        stmts[zi] = new SemanticStatement.Assign(
                            zRecv,
                            new SemanticExpression.RuntimeIntrinsic("Default", [], zRecv.Type, zFirst.Evidence),
                            zFirst.Evidence);
                        for (var k = zeroIndices.Count - 1; k >= 1; k--)
                        {
                            stmts.RemoveAt(zeroIndices[k]);
                        }

                        changed = true;
                        roundMerged = true;
                        folded++;
                    }
                }

                if (!roundMerged)
                {
                    break;
                }
            }

            if (changed)
            {
                rewritten[blk.Id] = blk with { Statements = stmts.ToImmutable() };
            }
        }

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static bool IsFieldZeroOrDefaultRhs(SemanticExpression expr) =>
        UnifiedMemoryFacts.IsZeroOrDefaultExpression(expr)
        || IsZeroScalarConstant(expr)
        || expr is SemanticExpression.Constant { Value: null };

    private static bool TryGetCompleteNonUnionValueFields(
        TypeKey vt,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out HashSet<string> fieldNames)
    {
        fieldNames = [];
        if (lookup.IsValueType(vt, context) != true
            || BitSliceAlgebra.IsPrimitiveSystemValueType(vt)
            || lookup.UnboxedInstanceSize(vt, context) is not (> 0 and <= 128 and var size))
        {
            return false;
        }

        var pointerSize = 8;
        if (lookup.ValueTypeInstanceFields(vt, context) is { Length: >= 2 } vtFields)
        {
            var ordered = vtFields.OrderBy(f => f.Offset).ToArray();
            var prevEnd = 0;
            foreach (var f in ordered)
            {
                var fw = UnifiedMemoryFacts.FieldByteWidth(f.Type, lookup, context, pointerSize) ?? 0;
                if (fw <= 0 || f.Offset < prevEnd || f.Offset + fw > size || lookup.InstanceFieldsAt(vt, f.Offset, context).Count > 1)
                {
                    return false;
                }

                for (var pad = prevEnd; pad < f.Offset; pad++)
                {
                    if (!UnifiedMemoryFacts.IsPaddingRange(vt, pad, pad + 1, lookup, context, pointerSize)
                        || lookup.InstanceFieldsAt(vt, pad, context).Count > 0)
                    {
                        return false;
                    }
                }

                fieldNames.Add(f.Key.Name);
                prevEnd = f.Offset + fw;
            }

            for (var tail = prevEnd; tail < size; tail++)
            {
                if (!UnifiedMemoryFacts.IsPaddingRange(vt, tail, tail + 1, lookup, context, pointerSize)
                    || lookup.InstanceFieldsAt(vt, tail, context).Count > 0)
                {
                    return false;
                }
            }

            return fieldNames.Count >= 2;
        }

        var cursor = 0;
        while (cursor < size)
        {
            if (lookup.InstanceFieldsAt(vt, cursor, context).Count > 1)
            {
                return false;
            }

            if (lookup.FindInstanceField(vt, cursor, context) is { } fld)
            {
                var fw = UnifiedMemoryFacts.FieldByteWidth(fld.Type, lookup, context, pointerSize) ?? 0;
                if (fw <= 0 || cursor + fw > size)
                {
                    return false;
                }

                fieldNames.Add(fld.Key.Name);
                cursor += fw;
                continue;
            }

            if (UnifiedMemoryFacts.IsPaddingRange(vt, cursor, cursor + 1, lookup, context, pointerSize))
            {
                cursor++;
                continue;
            }

            return false;
        }

        return fieldNames.Count >= 2;
    }

    private static bool CanReorderInBlock(SemanticExpression expr, bool blockHasNoExceptionHandlers) =>
        !EvaluationEffects.AnyObservable(expr)
        || (blockHasNoExceptionHandlers && IsSideEffectFreeValueExpr(expr));

    private static bool IsSideEffectFreeValueExpr(SemanticExpression expr) =>
        expr switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Field { Receiver: var r } => r is null || IsSideEffectFreeValueExpr(r),
            SemanticExpression.ArrayElement { Array: var arr, Index: var i1, Second: var i2, ExtraIndices: var rest } =>
                IsSideEffectFreeValueExpr(arr)
                && IsSideEffectFreeValueExpr(i1)
                && (i2 is null || IsSideEffectFreeValueExpr(i2))
                && rest.All(IsSideEffectFreeValueExpr),
            SemanticExpression.Unary
            {
                Operator: not ("*" or "deref" or "checked_cast" or "unbox" or "unbox_any"),
                Operand: var op
            } => IsSideEffectFreeValueExpr(op),
            SemanticExpression.Binary
            {
                Operator: not ("/" or "%" or "/u" or "%u" or "sdiv" or "srem" or "div.un" or "rem.un"),
                Left: var l,
                Right: var r
            } => IsSideEffectFreeValueExpr(l) && IsSideEffectFreeValueExpr(r),
            SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue, Arguments: var args, Members.IsDefaultOrEmpty: true } =>
                args.All(IsSideEffectFreeValueExpr),
            SemanticExpression.Call
            {
                Receiver: null,
                Method: { DeclaringType.Name: "BitConverter", Name: "SingleToInt32Bits" or "Int32BitsToSingle" },
                Arguments: [var bcArg]
            } => IsSideEffectFreeValueExpr(bcArg),
            _ => false
        };

    private static bool IsZeroScalarConstant(SemanticExpression expr)
    {
        if (SemanticConstants.TryInt64(expr, out var iv))
        {
            return iv == 0;
        }

        return expr is SemanticExpression.Constant { Value: var v }
            && ((v is float fv && fv == 0f) || (v is double dv && dv == 0.0));
    }

    private static bool IsPureRepeatableStructValue(SemanticExpression expr) =>
        expr switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Field { IsStatic: true } => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { } r } => IsPureRepeatableStructValue(r),
            SemanticExpression.ArrayElement { Array: var arr, Index: var idx, Second: null, ExtraIndices.IsDefaultOrEmpty: true } =>
                IsPureRepeatableStructValue(arr) && IsPureRepeatableIndexExpr(idx),
            SemanticExpression.Call { Receiver: var gr, Arguments.IsEmpty: true, InlinedAccessor: InlinedAccessorKind.Getter } =>
                gr is null || IsPureRepeatableStructValue(gr),
            SemanticExpression.Call { Receiver: var gr2, Arguments.IsEmpty: true, Method: { Name: var mn } }
                when mn.StartsWith("get_", StringComparison.Ordinal) =>
                gr2 is null || IsPureRepeatableStructValue(gr2),
            _ => false
        };

    private static bool IsPureRepeatableIndexExpr(SemanticExpression expr) =>
        expr switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Unary { Operator: "cast" or "sign_extend" or "zero_extend" or "truncate", Operand: var u } =>
                IsPureRepeatableIndexExpr(u),
            SemanticExpression.Binary { Operator: "+" or "-" or "*" or "<<", Left: var l, Right: var r } =>
                IsPureRepeatableIndexExpr(l) && IsPureRepeatableIndexExpr(r),
            _ => false
        };

    private static (SemanticMethod Method, int Folded) ResolveResidualCompoundLaneReads(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        IConstantMemoryReader? constants,
        IReadOnlyDictionary<int, SemanticExpression>? outerDefinitions = null)
    {
        if (lookup is null
            || !method.Blocks.Any(b => b.Statements.Any(s =>
                SemanticExpressionWalk.All(s).Any(n =>
                    n is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" or RegisterLanes.Load }))))
        {
            return (method, 0);
        }

        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup);
        var context = method.Method.DeclaringType;
        var facts = new AccessPathFacts(method, lookup, outerDefinitions, pointerSize);
        var singleDefs = facts.SingleDefinitions;
        var evaluator = new AddressEvaluator(facts);
        var resolver = new AccessPathResolver(lookup, context, method.Abi)
        {
            Definition = facts.SingleDefinition,
            ArrayRankWitnesses = () => facts.ArrayRankWitnesses
        };
        var state = JointAnalysisState.Build(method, lookup, lookup as IAbiLayoutClassifier);
        var staticLookup = lookup as IStaticFieldLookup;
        var localsWithByteShiftUse = new HashSet<int>();
        foreach (var node in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is SemanticExpression.Binary { Operator: ">>" or ">>u", Left: var shL, Right: var shR }
                && SemanticConstants.TryInt64(shR, out var shBits)
                && shBits >= 8)
            {
                foreach (var loc in SemanticExpressionWalk.All(shL).OfType<SemanticExpression.Local>())
                {
                    localsWithByteShiftUse.Add(loc.Id);
                }
            }
        }

        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var blk in method.Blocks)
        {
            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
            var changed = false;

            for (var idx = 0; idx < blk.Statements.Length; idx++)
            {
                var st = blk.Statements[idx];
                evaluator.Use = (blk.Id, idx);
                evaluator.Statement = st;
                var targetHasUpperShift = st is SemanticStatement.Assign { Target: SemanticExpression.Local shTgt }
                    && localsWithByteShiftUse.Contains(shTgt.Id);
                var before = folded;
                var next = SemanticExpressionRewrite.Statement(st, expr =>
                {
                    if (expr is not SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part" or RegisterLanes.Load,
                            Arguments: [var src, var laneArg, ..]
                        } laneIntr
                        || !SemanticConstants.TryInt64(laneArg, out var laneIdx)
                        || laneIdx is < 0 or > 15)
                    {
                        return expr;
                    }

                    var laneBytes = laneIntr.Name == RegisterLanes.Load
                        ? pointerSize
                        : (laneIntr.AccessWidth > 0 ? laneIntr.AccessWidth : UnifiedMemoryFacts.FieldByteWidth(laneIntr.Type, lookup, context, pointerSize) ?? 0);
                    if (laneBytes is not (1 or 2 or 4 or 8))
                    {
                        return expr;
                    }

                    var byteOffset = (int)(laneIdx * laneBytes);
                    var rawConst = TryExtractConstantVectorBytes(src, Math.Max(16, byteOffset + laneBytes), constants, singleDefs);
                    if (TryExtractTypedByteSliceFromWideValue(src, rawConst, byteOffset, laneBytes, laneIntr.Type, evaluator, resolver, lookup, singleDefs, context, pointerSize, laneIntr.Evidence, out var resolvedSlice, state, staticLookup))
                    {
                        var derefSrc = src is SemanticExpression.Local sLoc && singleDefs.TryGetValue(sLoc.Id, out var sDef) ? sDef : src;
                        if (laneIntr.Name == "load.compound_part"
                            && (derefSrc is SemanticExpression.Local { Type: TypeConstraint.Integer { Width: 64 } }
                                || derefSrc is SemanticExpression.Parameter { Type: TypeConstraint.Integer { Width: 64 } })
                            && resolvedSlice is SemanticExpression.Unary { Operator: "bit_cast", Operand: SemanticExpression.Unary { Operator: "truncate" } })
                        {
                            return expr;
                        }

                        if (targetHasUpperShift
                            && laneBytes >= pointerSize
                            && (UnifiedMemoryFacts.FieldByteWidth(resolvedSlice.Type, lookup, context, pointerSize) ?? 0) < laneBytes)
                        {
                            return expr;
                        }

                        folded++;
                        return resolvedSlice;
                    }

                    return expr;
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
    }

    /// <summary>
    /// 内联 <c>new Span&lt;T&gt;(array)</c> / <c>new ReadOnlySpan&lt;T&gt;(array)</c> 双寄存器通道 <c>(Ptr, Length)</c> 重建（<c>SPEC.md §3.3.2 #4</c>）：
    /// 支持非空直接组装 <c>(arr + vectorOff, arr.Length)</c>、<c>ssa.select</c> 判空选择以及双分支 CFG 菱形判空汇合。
    /// </summary>
    internal static (SemanticMethod Method, int Folded) FoldSpanFromArrayConstructions(
        SemanticMethod method,
        int pointerSize)
    {
        var layout = ManagedArrayType.LayoutFor(pointerSize);
        var vectorOff = layout.VectorOffset;
        var lengthOff = layout.LengthOffset;
        var singleDefs = SemanticDefinitions.Collect(method);
        var allAssigns = AccessPathFacts.CollectAssignmentsByLocal(method);
        var blockMap = method.Blocks.ToDictionary(b => b.Id);
        SemanticCfg? lazyCfg = null;

        SemanticExpression DerefPureNonCaptured(SemanticExpression expr)
        {
            var cur = expr;
            for (var d = 0; d < 4; d++)
            {
                if (cur is SemanticExpression.Local loc
                    && !(method.Locals.TryGet(loc.Id, out var localSym) && localSym.IsCaptured)
                    && singleDefs.TryGetValue(loc.Id, out var def)
                    && !EvaluationEffects.AnyObservable(def)
                    && def is not (SemanticExpression.Parameter or SemanticExpression.Call or SemanticExpression.NewArray or SemanticExpression.NewObject))
                {
                    cur = def;
                    continue;
                }

                break;
            }

            return cur;
        }

        static bool IsZeroOrNullExpr(SemanticExpression expr) =>
            UnifiedMemoryFacts.IsZeroOrDefaultExpression(expr)
            || (SemanticConstants.TryInt64(JointAnalysisState.PeelAddressCasts(expr), out var z) && z == 0);

        bool TryMatchArrayDataPointer(SemanticExpression expr, out SemanticExpression arrayExpr)
        {
            arrayExpr = default!;
            var cur = JointAnalysisState.PeelAddressCasts(DerefPureNonCaptured(expr));
            SemanticExpression? candArr = null;
            long candOff = 0;

            if (cur is SemanticExpression.Binary { Operator: "+" or "add", Left: var l, Right: var r })
            {
                if (SemanticConstants.TryInt64(r, out candOff))
                {
                    candArr = l;
                }
                else if (SemanticConstants.TryInt64(l, out candOff))
                {
                    candArr = r;
                }
            }
            else if (cur is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var a0, var a1] })
            {
                if (SemanticConstants.TryInt64(a1, out candOff))
                {
                    candArr = a0;
                }
                else if (SemanticConstants.TryInt64(a0, out candOff))
                {
                    candArr = a1;
                }
            }

            if (candArr is null || candOff != vectorOff)
            {
                return false;
            }

            candArr = JointAnalysisState.PeelAddressCasts(candArr);
            if (ManagedArrayType.IsSingleDimensional(candArr.Type)
                && !SemanticExpressionWalk.All(candArr).Any(n =>
                    n is SemanticExpression.Call
                    || (n is SemanticExpression.RuntimeIntrinsic ri && ri.Name.StartsWith("call.", StringComparison.Ordinal))))
            {
                arrayExpr = candArr;
                return true;
            }

            return false;
        }

        bool TryMatchArrayLength(SemanticExpression expr, out SemanticExpression arrayExpr)
        {
            arrayExpr = default!;
            var cur = JointAnalysisState.PeelAddressCasts(DerefPureNonCaptured(expr));
            if (cur is SemanticExpression.Field { IsStatic: false, Key.Name: "Length", Receiver: { } fRecv })
            {
                var peeledRecv = JointAnalysisState.PeelAddressCasts(fRecv);
                if (ManagedArrayType.IsSingleDimensional(peeledRecv.Type))
                {
                    arrayExpr = peeledRecv;
                    return true;
                }
            }

            if (cur is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var ldBase, var ldOff] }
                && SemanticConstants.TryInt64(ldOff, out var off)
                && off == lengthOff)
            {
                var peeledBase = JointAnalysisState.PeelAddressCasts(ldBase);
                if (ManagedArrayType.IsSingleDimensional(peeledBase.Type))
                {
                    arrayExpr = peeledBase;
                    return true;
                }
            }

            return false;
        }

        bool SameArrayAnchor(SemanticExpression a, SemanticExpression b)
        {
            if (SemanticDefinitions.StructurallyEqual(a, b))
            {
                return true;
            }

            var da = a is SemanticExpression.Local la && singleDefs.TryGetValue(la.Id, out var d1) ? d1 : a;
            var db = b is SemanticExpression.Local lb && singleDefs.TryGetValue(lb.Id, out var d2) ? d2 : b;
            return SemanticDefinitions.StructurallyEqual(da, db);
        }

        bool TryMatchNullTestCondition(SemanticExpression condExpr, out SemanticExpression testedArray, out bool trueWhenNull)
        {
            testedArray = default!;
            trueWhenNull = false;
            var cur = DerefPureNonCaptured(condExpr);
            var inverted = false;
            while (cur is SemanticExpression.Unary { Operator: "!" or "not", Operand: var inner })
            {
                inverted = !inverted;
                cur = DerefPureNonCaptured(inner);
            }

            if (cur is SemanticExpression.Binary { Operator: ("==" or "eq" or "!=" or "ne") and var op, Left: var l, Right: var r })
            {
                var cand = IsZeroOrNullExpr(r) ? l : IsZeroOrNullExpr(l) ? r : null;
                if (cand is not null)
                {
                    cand = JointAnalysisState.PeelAddressCasts(cand);
                    if (ManagedArrayType.IsSingleDimensional(cand.Type))
                    {
                        testedArray = cand;
                        var isEq = op is "==" or "eq";
                        trueWhenNull = inverted ? !isEq : isEq;
                        return true;
                    }
                }
            }
            else
            {
                var peeled = JointAnalysisState.PeelAddressCasts(cur);
                if (ManagedArrayType.IsSingleDimensional(peeled.Type))
                {
                    testedArray = peeled;
                    trueWhenNull = inverted;
                    return true;
                }
            }

            return false;
        }

        bool TryMatchSpanLanes(
            SemanticExpression ptrLane,
            SemanticExpression lenLane,
            int useBlockId,
            out SemanticExpression resolvedArray)
        {
            resolvedArray = default!;

            // 1) 直接非空组装：(arr + vectorOff, arr.Length)
            if (TryMatchArrayDataPointer(ptrLane, out var arrPtr)
                && TryMatchArrayLength(lenLane, out var arrLen)
                && SameArrayAnchor(arrPtr, arrLen))
            {
                resolvedArray = arrPtr is SemanticExpression.Local || arrLen is not SemanticExpression.Local ? arrPtr : arrLen;
                return true;
            }

            // 2) ssa.select 判空选择组装
            var derefPtr = DerefPureNonCaptured(ptrLane);
            var derefLen = DerefPureNonCaptured(lenLane);
            if (derefPtr is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var pCond, var pTrue, var pFalse] }
                && derefLen is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var lCond, var lTrue, var lFalse] }
                && TryMatchNullTestCondition(pCond, out var condArr1, out var pTrueWhenNull)
                && TryMatchNullTestCondition(lCond, out var condArr2, out var lTrueWhenNull)
                && SameArrayAnchor(condArr1, condArr2))
            {
                var ptrNullArm = pTrueWhenNull ? pTrue : pFalse;
                var ptrArrArm = pTrueWhenNull ? pFalse : pTrue;
                var lenNullArm = lTrueWhenNull ? lTrue : lFalse;
                var lenArrArm = lTrueWhenNull ? lFalse : lTrue;
                if (IsZeroOrNullExpr(ptrNullArm)
                    && IsZeroOrNullExpr(lenNullArm)
                    && TryMatchArrayDataPointer(ptrArrArm, out var sArrPtr)
                    && TryMatchArrayLength(lenArrArm, out var sArrLen)
                    && SameArrayAnchor(condArr1, sArrPtr)
                    && SameArrayAnchor(condArr1, sArrLen))
                {
                    resolvedArray = condArr1;
                    return true;
                }
            }

            // 3) 2 分支 CFG 菱形判空汇合（if (arr == null) { ptr = 0; len = 0; } else { ptr = arr + 32; len = arr.Length; }）
            if (ptrLane is SemanticExpression.Local ptrLoc
                && lenLane is SemanticExpression.Local lenLoc
                && allAssigns.TryGetValue(ptrLoc.Id, out var ptrDefs) && ptrDefs.Count == 2
                && allAssigns.TryGetValue(lenLoc.Id, out var lenDefs) && lenDefs.Count == 2)
            {
                lazyCfg ??= SemanticCfg.Build(method);
                var preds = lazyCfg.PredecessorsOf(useBlockId);
                if (preds.Length == 2
                    && blockMap.TryGetValue(preds[0], out var pred0)
                    && blockMap.TryGetValue(preds[1], out var pred1))
                {
                    SemanticExpression? FindLastAssignInBlock(SemanticBlock b, int localId)
                    {
                        for (var k = b.Statements.Length - 1; k >= 0; k--)
                        {
                            if (b.Statements[k] is SemanticStatement.Assign { Target: SemanticExpression.Local t, Value: var v } && t.Id == localId)
                            {
                                return v;
                            }
                        }

                        return null;
                    }

                    var p0 = FindLastAssignInBlock(pred0, ptrLoc.Id);
                    var l0 = FindLastAssignInBlock(pred0, lenLoc.Id);
                    var p1 = FindLastAssignInBlock(pred1, ptrLoc.Id);
                    var l1 = FindLastAssignInBlock(pred1, lenLoc.Id);
                    if (p0 is not null && l0 is not null && p1 is not null && l1 is not null)
                    {
                        var arm0Null = IsZeroOrNullExpr(p0) && IsZeroOrNullExpr(l0);
                        var arm1Null = IsZeroOrNullExpr(p1) && IsZeroOrNullExpr(l1);
                        if (arm0Null ^ arm1Null)
                        {
                            var nullPredId = arm0Null ? preds[0] : preds[1];
                            var arrPredId = arm0Null ? preds[1] : preds[0];
                            var arrPtrExpr = arm0Null ? p1 : p0;
                            var arrLenExpr = arm0Null ? l1 : l0;

                            if (TryMatchArrayDataPointer(arrPtrExpr, out var dArrPtr)
                                && TryMatchArrayLength(arrLenExpr, out var dArrLen)
                                && SameArrayAnchor(dArrPtr, dArrLen))
                            {
                                // 验证两臂拥有共同的条件分支支配前驱且判空条件正是该数组
                                var nullPredParents = lazyCfg.PredecessorsOf(nullPredId);
                                var arrPredParents = lazyCfg.PredecessorsOf(arrPredId);
                                int? headId = null;
                                bool nullOnTrue = false;
                                if (nullPredParents.Length == 1 && arrPredParents.Length == 1 && nullPredParents[0] == arrPredParents[0])
                                {
                                    headId = nullPredParents[0];
                                    if (blockMap.TryGetValue(headId.Value, out var hb)
                                        && hb.Statements is [.., SemanticStatement.ConditionalBranch hcb])
                                    {
                                        nullOnTrue = hcb.TrueBlock == nullPredId && hcb.FalseBlock == arrPredId;
                                    }
                                    else
                                    {
                                        headId = null;
                                    }
                                }
                                else if (nullPredParents.Length == 1 && nullPredParents[0] == arrPredId
                                    && blockMap.TryGetValue(arrPredId, out var directHb)
                                    && directHb.Statements is [.., SemanticStatement.ConditionalBranch dhcb]
                                    && (dhcb.TrueBlock == nullPredId || dhcb.FalseBlock == nullPredId))
                                {
                                    headId = arrPredId;
                                    nullOnTrue = dhcb.TrueBlock == nullPredId;
                                }

                                if (headId is { } validHead
                                    && blockMap.TryGetValue(validHead, out var headBlk)
                                    && headBlk.Statements is [.., SemanticStatement.ConditionalBranch condBr]
                                    && TryMatchNullTestCondition(condBr.Condition, out var headArr, out var condTrueWhenNull)
                                    && condTrueWhenNull == nullOnTrue
                                    && SameArrayAnchor(headArr, dArrPtr))
                                {
                                    resolvedArray = headArr;
                                    return true;
                                }
                            }
                        }
                    }
                }
            }

            return false;
        }

        static TypeKey CloseSpanTypeKey(TypeKey rawSpanKey, TypeConstraint arrayConstraint)
        {
            if (!rawSpanKey.Arguments.IsDefaultOrEmpty
                || !ManagedArrayType.TryElement(arrayConstraint, out var elemTc))
            {
                return rawSpanKey;
            }

            var elemKey = elemTc switch
            {
                TypeConstraint.ManagedValue { Type: var vt } => vt,
                TypeConstraint.ManagedReference { Type: { } rt } => rt,
                TypeConstraint.Enum { Type: var et } => et,
                TypeConstraint.Float { Width: 32 } => new TypeKey("mscorlib.dll", "System", "Single"),
                TypeConstraint.Float { Width: 64 } => new TypeKey("mscorlib.dll", "System", "Double"),
                TypeConstraint.Integer { Width: 1 } => new TypeKey("mscorlib.dll", "System", "Boolean"),
                TypeConstraint.Integer { Width: 8, Signedness: Signedness.Signed } => new TypeKey("mscorlib.dll", "System", "SByte"),
                TypeConstraint.Integer { Width: 8 } => new TypeKey("mscorlib.dll", "System", "Byte"),
                TypeConstraint.Integer { Width: 16, IsCharacter: true } => new TypeKey("mscorlib.dll", "System", "Char"),
                TypeConstraint.Integer { Width: 16, Signedness: Signedness.Signed } => new TypeKey("mscorlib.dll", "System", "Int16"),
                TypeConstraint.Integer { Width: 16 } => new TypeKey("mscorlib.dll", "System", "UInt16"),
                TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned } => new TypeKey("mscorlib.dll", "System", "UInt32"),
                TypeConstraint.Integer { Width: 32 } => new TypeKey("mscorlib.dll", "System", "Int32"),
                TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned } => new TypeKey("mscorlib.dll", "System", "UInt64"),
                TypeConstraint.Integer { Width: 64 } => new TypeKey("mscorlib.dll", "System", "Int64"),
                _ => default
            };

            return string.IsNullOrEmpty(elemKey.Name)
                ? rawSpanKey
                : new TypeKey(rawSpanKey.Assembly, rawSpanKey.Namespace, rawSpanKey.Name, [elemKey]);
        }

        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var blk in method.Blocks)
        {
            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
            var changed = false;

            foreach (var st in blk.Statements)
            {
                var before = folded;
                var next = SemanticExpressionRewrite.Statement(st, expr =>
                {
                    if (expr is not SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "insert.register_lane" or "insert.compound_part",
                            Type: TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Span`1" or "ReadOnlySpan`1" } spanKey },
                            Arguments: [var outerBase, var outerIdxExpr, var outerVal]
                        } outerIns
                        || !SemanticConstants.TryInt64(outerIdxExpr, out var outerIdx)
                        || outerIdx is not (0 or 1))
                    {
                        return expr;
                    }

                    var innerExpr = DerefPureNonCaptured(outerBase);
                    if (innerExpr is not SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "insert.register_lane" or "insert.compound_part",
                            Arguments: [var seedExpr, var innerIdxExpr, var innerVal]
                        }
                        || !SemanticConstants.TryInt64(innerIdxExpr, out var innerIdx)
                        || innerIdx != (1 - outerIdx)
                        || !IsZeroOrNullExpr(DerefPureNonCaptured(seedExpr)))
                    {
                        return expr;
                    }

                    var ptrLane = outerIdx == 0 ? outerVal : innerVal;
                    var lenLane = outerIdx == 1 ? outerVal : innerVal;
                    if (!TryMatchSpanLanes(ptrLane, lenLane, blk.Id, out var matchedArray))
                    {
                        return expr;
                    }

                    var closedSpanKey = CloseSpanTypeKey(spanKey, matchedArray.Type);
                    folded++;
                    return new SemanticExpression.NewObject(
                        closedSpanKey,
                        [matchedArray],
                        new TypeConstraint.ManagedValue(closedSpanKey, outerIns.Evidence),
                        outerIns.Evidence);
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
            : (SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static int NextFreshLocalId(SemanticMethod method)
    {
        var max = 1;
        foreach (var blk in method.Blocks)
        {
            foreach (var st in blk.Statements)
            {
                foreach (var n in SemanticExpressionWalk.All(st))
                {
                    if (n is SemanticExpression.Local loc && loc.Id < SemanticLocalRenumbering.NestedBase && loc.Id >= max)
                    {
                        max = loc.Id + 1;
                    }
                }
            }
        }

        return max;
    }

    private static SemanticMethod InferUntypedArrayElementTypes(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var hasUntypedElem = false;
        foreach (var blk in method.Blocks)
        {
            foreach (var st in blk.Statements)
            {
                if (SemanticExpressionWalk.All(st).Any(e => e is SemanticExpression.ArrayElement { Type: TypeConstraint.Unknown, Second: null, ExtraIndices.IsDefaultOrEmpty: true }))
                {
                    hasUntypedElem = true;
                    break;
                }
            }

            if (hasUntypedElem)
            {
                break;
            }
        }

        if (!hasUntypedElem)
        {
            return method;
        }

        var changed = false;
        var retypedLocals = new Dictionary<int, TypeConstraint>();
        var firstPassBlocks = new List<SemanticBlock>(method.Blocks.Count);

        foreach (var blk in method.Blocks)
        {
            var blkChanged = false;
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
            foreach (var st in blk.Statements)
            {
                var next = SemanticExpressionRewrite.Statement(st, expr =>
                {
                    if (expr is SemanticExpression.ArrayElement
                        {
                            Type: TypeConstraint.Unknown,
                            Array: { Type: var arrType },
                            Second: null,
                            ExtraIndices.IsDefaultOrEmpty: true
                        } ae
                        && ManagedArrayType.IsSingleDimensional(arrType)
                        && ManagedArrayType.TryElement(arrType, out var elemTc)
                        && elemTc is not TypeConstraint.Unknown)
                    {
                        var refined = ArrayAddressing.RefineValueElement(elemTc, lookup, context);
                        blkChanged = true;
                        return ae with { Type = refined };
                    }

                    return expr;
                });

                if (next is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: TypeConstraint.Unknown } uLoc,
                        Value: SemanticExpression.ArrayElement { Type: not TypeConstraint.Unknown and var aeType }
                    } assign)
                {
                    next = assign with { Target = uLoc with { Type = aeType } };
                    retypedLocals[uLoc.Id] = aeType;
                    blkChanged = true;
                }

                builder.Add(next);
            }

            if (blkChanged)
            {
                changed = true;
                firstPassBlocks.Add(blk with { Statements = builder.ToImmutable() });
            }
            else
            {
                firstPassBlocks.Add(blk);
            }
        }

        if (!changed)
        {
            return method;
        }

        if (retypedLocals.Count > 0)
        {
            var assignCounts = new Dictionary<int, int>();
            foreach (var b in firstPassBlocks)
            {
                foreach (var s in b.Statements)
                {
                    if (s is SemanticStatement.Assign { Target: SemanticExpression.Local tl })
                    {
                        assignCounts[tl.Id] = assignCounts.GetValueOrDefault(tl.Id) + 1;
                    }
                }
            }

            retypedLocals.Keys.Where(id => assignCounts.GetValueOrDefault(id) != 1).ToList().ForEach(id => retypedLocals.Remove(id));
            if (retypedLocals.Count > 0)
            {
                for (var bi = 0; bi < firstPassBlocks.Count; bi++)
                {
                    var blk = firstPassBlocks[bi];
                    firstPassBlocks[bi] = blk with
                    {
                        Statements = [.. blk.Statements.Select(s => SemanticExpressionRewrite.Statement(s, e =>
                            e is SemanticExpression.Local { Type: TypeConstraint.Unknown } l && retypedLocals.TryGetValue(l.Id, out var rt)
                                ? l with { Type = rt }
                                : e))]
                    };
                }
            }
        }

        return SemanticReachability.WithBlocks(method, firstPassBlocks);
    }
}
