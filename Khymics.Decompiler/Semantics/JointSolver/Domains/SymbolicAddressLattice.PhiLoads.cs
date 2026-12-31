using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

public static partial class SymbolicAddressLattice
{
    /// <summary>
    /// 汇合块 φ 地址加载下推回唯一后继前驱末尾（取代旧 <c>PhiAddressLoadSplitting.Apply(frameOnly: false)</c>）：
    /// 当各前驱块把互异的结构化地址（如静态字段存储基址 vs 实例字段偏移指针、或不同数组元素指针 <c>ptr.add(32, arr)</c> vs <c>ptr.add(40, arr)</c>）
    /// 合流进单用途局部 <c>phiAddr</c> 并在汇合块首部执行 <c>dst = load.unknown(phiAddr [, disp])</c> 时，将加载前移回各前驱末尾，使访问路径解析器在各分支独立还原托管字段/数组元素。
    /// </summary>
    public static (SemanticMethod Method, int Split) SplitPhiAddressLoads(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (method.Blocks.Count < 3)
        {
            return (method, 0);
        }

        var cfg = SemanticCfg.Build(method);
        if (cfg.HasUnresolvedIndirectBranch)
        {
            return (method, 0);
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var readCounts = new Dictionary<int, int>();
        var assignCounts = new Dictionary<int, int>();
        foreach (var blk in method.Blocks)
        {
            foreach (var st in blk.Statements)
            {
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var rhs })
                {
                    assignCounts[tgt.Id] = assignCounts.GetValueOrDefault(tgt.Id) + 1;
                    foreach (var n in SemanticExpressionWalk.All(rhs))
                    {
                        if (n is SemanticExpression.Local rl)
                        {
                            readCounts[rl.Id] = readCounts.GetValueOrDefault(rl.Id) + 1;
                        }
                    }
                }
                else
                {
                    foreach (var n in SemanticExpressionWalk.All(st))
                    {
                        if (n is SemanticExpression.Local rl)
                        {
                            readCounts[rl.Id] = readCounts.GetValueOrDefault(rl.Id) + 1;
                        }
                    }
                }
            }
        }

        static bool IsValidPhiAddressArm(
            SemanticExpression expr,
            bool isStore,
            bool hasNonZeroDisplacement,
            long minDisplacement,
            out bool isStringLiteral)
        {
            isStringLiteral = false;
            var p = JointAnalysisState.PeelAddressCasts(expr);
            if (p is SemanticExpression.Constant { Value: string })
            {
                isStringLiteral = true;
                return !isStore && !hasNonZeroDisplacement;
            }

            if (p is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var sTrue, var sFalse] })
            {
                return IsValidPhiAddressArm(sTrue, isStore, hasNonZeroDisplacement, minDisplacement, out var litT)
                    && IsValidPhiAddressArm(sFalse, isStore, hasNonZeroDisplacement, minDisplacement, out var litF)
                    && !(litT && litF);
            }

            if (p is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Unbox })
            {
                return minDisplacement >= 0;
            }

            if (p is SemanticExpression.Binary { Operator: "+" or "-", Left: var bL, Right: var bR } bin)
            {
                var pL = JointAnalysisState.PeelAddressCasts(bL);
                var pR = JointAnalysisState.PeelAddressCasts(bR);
                if (pL is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Unbox }
                    && SemanticConstants.TryInt64(bR, out var cR))
                {
                    var effAdd = bin.Operator == "-" ? -cR : cR;
                    return effAdd + minDisplacement >= 0;
                }

                if (bin.Operator == "+"
                    && pR is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Unbox }
                    && SemanticConstants.TryInt64(bL, out var cL))
                {
                    return cL + minDisplacement >= 0;
                }

                return true;
            }

            return p is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub" or "load.unknown"
                            or WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback
                    }
                || (p is SemanticExpression.RuntimeIntrinsic ri && ri.Name.StartsWith("metadata.type:", StringComparison.Ordinal));
        }

        static bool IsPureAddressExpr(SemanticExpression expr)
        {
            foreach (var n in SemanticExpressionWalk.All(expr))
            {
                if (n is SemanticExpression.Call
                    || (n is SemanticExpression.RuntimeIntrinsic r
                        && r.Operation != RuntimeOperation.Unbox
                        && r.Name.StartsWith("call.", StringComparison.Ordinal)))
                {
                    return false;
                }
            }

            return true;
        }

        static bool ReadsHeapOrRawMemory(SemanticExpression expr) =>
            SemanticExpressionWalk.All(expr).Any(n =>
                n is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" }
                || (n is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Unbox })
                || (n is SemanticExpression.Field f && (f.IsStatic || f.Receiver?.Type is not TypeConstraint.ManagedValue))
                || n is SemanticExpression.ArrayElement
                || n is SemanticExpression.Dereference);

        bool TryResolveReachingPhiValue(
            int blockId,
            int maxStmtExclusive,
            int targetLocalId,
            HashSet<int> visited,
            out SemanticExpression resolvedRhs,
            out (int DefBlockId, int DefStmtIdx)? soleDefSite)
        {
            resolvedRhs = null!;
            soleDefSite = null;
            if (!visited.Add(blockId) || !blocks.TryGetValue(blockId, out var blk))
            {
                return false;
            }

            var writtenLater = new HashSet<int>();
            var writtenLaterParams = new HashSet<int>();
            var sawStoreOrCallLater = false;
            for (var i = Math.Min(maxStmtExclusive, blk.Statements.Length) - 1; i >= 0; i--)
            {
                var pst = blk.Statements[i];
                if (pst is SemanticStatement.Assign { Target: SemanticExpression.Local pt, Value: var prhs } && pt.Id == targetLocalId)
                {
                    // 展开同一基本块内更早赋值的纯地址中间局部（如 `CameraController`: `u2 = load.unknown(typeof(Vector3), 184); u3 = u2 + 4;`）
                    var expandedRhs = ExpandSameBlockPureLocals(blk, i, prhs);
                    if (!IsPureAddressExpr(expandedRhs))
                    {
                        return false;
                    }

                    if (ReadsHeapOrRawMemory(expandedRhs) && sawStoreOrCallLater)
                    {
                        return false;
                    }

                    foreach (var n in SemanticExpressionWalk.All(expandedRhs))
                    {
                        if (n is SemanticExpression.Local rl && (rl.Id == targetLocalId || writtenLater.Contains(rl.Id)))
                        {
                            return false;
                        }

                        if (n is SemanticExpression.Parameter rp && writtenLaterParams.Contains(rp.Index))
                        {
                            return false;
                        }
                    }

                    resolvedRhs = expandedRhs;
                    soleDefSite = (blockId, i);
                    return true;
                }

                if (pst is SemanticStatement.Assign { Target: SemanticExpression.Local modLoc })
                {
                    writtenLater.Add(modLoc.Id);
                }
                else if (pst is SemanticStatement.Assign { Target: SemanticExpression.Parameter modParam })
                {
                    writtenLaterParams.Add(modParam.Index);
                }

                if (pst is SemanticStatement.StoreIntrinsic
                    || SemanticExpressionWalk.All(pst).Any(n => n is SemanticExpression.Call || (n is SemanticExpression.RuntimeIntrinsic r && r.Name.StartsWith("call.", StringComparison.Ordinal))))
                {
                    sawStoreOrCallLater = true;
                }
            }

            var upPreds = cfg.PredecessorsOf(blockId);
            if (upPreds.Length == 0 || upPreds.Length > 4)
            {
                return false;
            }

            SemanticExpression? agreed = null;
            (int DefBlockId, int DefStmtIdx)? agreedDef = null;
            foreach (var upId in upPreds)
            {
                if (!blocks.TryGetValue(upId, out var upBlk))
                {
                    return false;
                }

                var subVisited = upPreds.Length == 1 ? visited : new HashSet<int>(visited);
                if (!TryResolveReachingPhiValue(upId, upBlk.Statements.Length - 1, targetLocalId, subVisited, out var upVal, out var upDef))
                {
                    return false;
                }

                if (ReadsHeapOrRawMemory(upVal) && sawStoreOrCallLater)
                {
                    return false;
                }

                foreach (var n in SemanticExpressionWalk.All(upVal))
                {
                    if (n is SemanticExpression.Local rl && (rl.Id == targetLocalId || writtenLater.Contains(rl.Id)))
                    {
                        return false;
                    }

                    if (n is SemanticExpression.Parameter rp && writtenLaterParams.Contains(rp.Index))
                    {
                        return false;
                    }
                }

                if (agreed is null)
                {
                    agreed = upVal;
                    agreedDef = upPreds.Length == 1 ? upDef : null;
                }
                else if (!SemanticDefinitions.StructurallyEqual(agreed, upVal))
                {
                    return false;
                }
            }

            if (agreed is null)
            {
                return false;
            }

            resolvedRhs = agreed;
            soleDefSite = agreedDef;
            return true;
        }

        static SemanticExpression ExpandSameBlockPureLocals(SemanticBlock blk, int beforeIdx, SemanticExpression expr)
        {
            if (beforeIdx <= 0)
            {
                return expr;
            }

            var cur = expr;
            for (var pass = 0; pass < 3; pass++)
            {
                var changed = false;
                cur = ((SemanticStatement.Expression)SemanticExpressionRewrite.Statement(
                    new SemanticStatement.Expression(cur, cur.Evidence),
                    node =>
                    {
                        if (node is not SemanticExpression.Local loc)
                        {
                            return node;
                        }

                        var sawCallOrStore = false;
                        var modLocals = new HashSet<int>();
                        for (var k = beforeIdx - 1; k >= 0; k--)
                        {
                            if (blk.Statements[k] is SemanticStatement.Assign { Target: SemanticExpression.Local defL, Value: var defRhs }
                                && defL.Id == loc.Id)
                            {
                                if (IsPureAddressExpr(defRhs)
                                    && !(ReadsHeapOrRawMemory(defRhs) && sawCallOrStore)
                                    && !SemanticExpressionWalk.All(defRhs).Any(x => x is SemanticExpression.Local xl && (xl.Id == loc.Id || modLocals.Contains(xl.Id))))
                                {
                                    changed = true;
                                    return defRhs;
                                }

                                break;
                            }

                            if (blk.Statements[k] is SemanticStatement.Assign { Target: SemanticExpression.Local ml })
                            {
                                modLocals.Add(ml.Id);
                            }

                            if (blk.Statements[k] is SemanticStatement.StoreIntrinsic
                                || SemanticExpressionWalk.All(blk.Statements[k]).Any(x => x is SemanticExpression.Call || (x is SemanticExpression.RuntimeIntrinsic r && r.Name.StartsWith("call.", StringComparison.Ordinal))))
                            {
                                sawCallOrStore = true;
                            }
                        }

                        return node;
                    },
                    descendIntoLambdas: false)).Value;
                if (!changed)
                {
                    break;
                }
            }

            return cur;
        }

        var nextBlockId = method.Blocks.Max(b => b.Id) + 1;
        var nextLocalId = method.Blocks
            .SelectMany(b => b.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(l => l.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var addedEdgeBlocks = new List<SemanticBlock>();
        var rewritten = new Dictionary<int, SemanticBlock>();
        var splitCount = 0;

        foreach (var joinBlk in method.Blocks)
        {
            if (joinBlk.Id == method.EntryBlockId || rewritten.ContainsKey(joinBlk.Id))
            {
                continue;
            }

            var preds = cfg.PredecessorsOf(joinBlk.Id);
            if (preds.Length is < 2 or > 32
                || preds.Distinct().Count() != preds.Length
                || preds.Any(p => p == joinBlk.Id || rewritten.ContainsKey(p)))
            {
                continue;
            }

            // 特殊情形：菱形两臂给常量位移 φ 赋值，汇合块执行 `load.unknown(base, offsetPhi)` -> `ssa.select(cond, load.unknown(base, c0), load.unknown(base, c1))`
            if (preds.Length == 2
                && TryFoldDiamondConstantOffsetLoad(joinBlk, preds, blocks, cfg, readCounts, rewritten))
            {
                splitCount++;
                continue;
            }

            var targetStmtIdx = -1;
            var targetStmtRemoveStart = -1;
            var targetStmtRemoveCount = 1;
            SemanticStatement? rewrittenJoinTargetStmt = null;
            List<(SemanticExpression.Local Dst, SemanticExpression.RuntimeIntrinsic Load)>? loadRun = null;
            SemanticExpression.Local? phiLocal = null;
            List<SemanticStatement.StoreIntrinsic>? storeStmts = null;
            SemanticStatement.Assign? sunkElemAssign = null;
            var joinLocalsDefinedBefore = new HashSet<int>();
            var joinLocalsReadBefore = new HashSet<int>();
            var pureSingleUseDefsBefore = new Dictionary<int, (int StmtIdx, SemanticExpression Rhs)>();
            var sawHeapReadBefore = false;
            var sawRawFrameReadBefore = false;
            var writeSawHeapReadBefore = false;

            for (var i = 0; i < joinBlk.Statements.Length; i++)
            {
                var st = joinBlk.Statements[i];
                if (st is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local dLoc,
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown" or "load.compound",
                            Arguments: [SemanticExpression.Local pLoc, .. var rest]
                        } candLoad
                    }
                    && (rest.IsEmpty || (rest.Length == 1 && SemanticConstants.TryInt64(rest[0], out _)))
                    && assignCounts.GetValueOrDefault(pLoc.Id) >= 2
                    && assignCounts.GetValueOrDefault(dLoc.Id) >= 1
                    && !joinLocalsDefinedBefore.Contains(dLoc.Id)
                    && !joinLocalsReadBefore.Contains(dLoc.Id)
                    && !joinLocalsDefinedBefore.Contains(pLoc.Id)
                    && !FrameByteIntervals.IsVolatileOrAcquireLoad(candLoad))
                {
                    var run = new List<(SemanticExpression.Local Dst, SemanticExpression.RuntimeIntrinsic Load)> { (dLoc, candLoad) };
                    var seenDsts = new HashSet<int> { dLoc.Id };
                    for (var j = i + 1; j < joinBlk.Statements.Length; j++)
                    {
                        if (joinBlk.Statements[j] is SemanticStatement.Assign
                            {
                                Target: SemanticExpression.Local nextDst,
                                Value: SemanticExpression.RuntimeIntrinsic
                                {
                                    Name: "load.unknown" or "load.compound",
                                    Arguments: [SemanticExpression.Local nextP, .. var nextRest]
                                } nextLoad
                            }
                            && nextP.Id == pLoc.Id
                            && (nextRest.IsEmpty || (nextRest.Length == 1 && SemanticConstants.TryInt64(nextRest[0], out _)))
                            && assignCounts.GetValueOrDefault(nextDst.Id) >= 1
                            && !joinLocalsDefinedBefore.Contains(nextDst.Id)
                            && !joinLocalsReadBefore.Contains(nextDst.Id)
                            && seenDsts.Add(nextDst.Id)
                            && !FrameByteIntervals.IsVolatileOrAcquireLoad(nextLoad))
                        {
                            run.Add((nextDst, nextLoad));
                        }
                        else
                        {
                            break;
                        }
                    }

                    if (readCounts.GetValueOrDefault(pLoc.Id) == run.Count)
                    {
                        targetStmtIdx = i;
                        targetStmtRemoveStart = i;
                        targetStmtRemoveCount = run.Count;
                        phiLocal = pLoc;
                        loadRun = run;
                        break;
                    }
                }

                // 语句内先于任何子调用求值的单用途 φ 地址加载（如 `text.set_spriteAsset(load.unknown(p))`；若先执行了 `Other()` 则拒绝）
                if (TryExtractPreCallPhiLoadInStatement(st, assignCounts, readCounts, joinLocalsDefinedBefore, ref nextLocalId, out var embeddedPhi, out var embeddedLoad, out var embeddedTmp, out var embeddedRewrittenStmt))
                {
                    targetStmtIdx = i;
                    targetStmtRemoveStart = i;
                    targetStmtRemoveCount = 1;
                    rewrittenJoinTargetStmt = embeddedRewrittenStmt;
                    phiLocal = embeddedPhi;
                    loadRun = [(embeddedTmp, embeddedLoad)];
                    break;
                }

                if (!sawHeapReadBefore
                    && st is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.ArrayElement
                        {
                            Array: SemanticExpression.Local elemArrLoc,
                            Index: var elemZeroIdx,
                            Second: null,
                            ExtraIndices.IsDefaultOrEmpty: true
                        },
                        Value: var elemVal
                    } candElemAssign
                    && SemanticConstants.TryInt64(elemZeroIdx, out var zeroIdxVal) && zeroIdxVal == 0
                    && assignCounts.GetValueOrDefault(elemArrLoc.Id) >= 2
                    && readCounts.GetValueOrDefault(elemArrLoc.Id) == 1
                    && !joinLocalsDefinedBefore.Contains(elemArrLoc.Id)
                    && IsPureAddressExpr(elemVal)
                    && !SemanticExpressionWalk.All(elemVal).Any(n => n is SemanticExpression.Local vl && (vl.Id == elemArrLoc.Id || joinLocalsDefinedBefore.Contains(vl.Id))))
                {
                    targetStmtIdx = i;
                    targetStmtRemoveStart = i;
                    targetStmtRemoveCount = 1;
                    phiLocal = elemArrLoc;
                    sunkElemAssign = candElemAssign;
                    break;
                }

                if (!sawRawFrameReadBefore
                    && st is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.unknown",
                        Arguments: [var sVal, SemanticExpression.Local spLoc, .. var sRest]
                    } candStore
                    && (sRest.IsEmpty || (sRest.Length == 1 && SemanticConstants.TryInt64(sRest[0], out _)))
                    && assignCounts.GetValueOrDefault(spLoc.Id) >= 2
                    && !joinLocalsDefinedBefore.Contains(spLoc.Id)
                    && IsPureAddressExpr(sVal))
                {
                    // 允许将紧邻在前、仅在此处读取一次的纯临时局部代回 `sVal`（`APureStoredValueIsComputedOnceBeforeTheArms`）
                    var inlinedPrefixIdx = -1;
                    var effectiveSVal = sVal;
                    if (i == 1
                        && pureSingleUseDefsBefore.Count == 1)
                    {
                        var (tmpId, tmpInfo) = pureSingleUseDefsBefore.First();
                        var usesInSVal = SemanticExpressionWalk.All(sVal).Count(n => n is SemanticExpression.Local l && l.Id == tmpId);
                        if (usesInSVal == 1 && readCounts.GetValueOrDefault(tmpId) == 1 && assignCounts.GetValueOrDefault(tmpId) == 1)
                        {
                            effectiveSVal = ((SemanticStatement.Expression)SemanticExpressionRewrite.Statement(
                                new SemanticStatement.Expression(sVal, sVal.Evidence),
                                n => n is SemanticExpression.Local l && l.Id == tmpId ? tmpInfo.Rhs : n,
                                descendIntoLambdas: false)).Value;
                            inlinedPrefixIdx = tmpInfo.StmtIdx;
                        }
                    }

                    var allowedPreLocal = inlinedPrefixIdx >= 0 ? ((SemanticExpression.Local)((SemanticStatement.Assign)joinBlk.Statements[inlinedPrefixIdx]).Target).Id : -1;
                    if (!SemanticExpressionWalk.All(effectiveSVal).Any(n => n is SemanticExpression.Local vl && (vl.Id == spLoc.Id || (joinLocalsDefinedBefore.Contains(vl.Id) && vl.Id != allowedPreLocal))))
                    {
                        var firstCand = ReferenceEquals(effectiveSVal, sVal) ? candStore : candStore with { Arguments = candStore.Arguments.SetItem(0, effectiveSVal) };
                        var run = new List<SemanticStatement.StoreIntrinsic> { firstCand };
                        for (var j = i + 1; j < joinBlk.Statements.Length; j++)
                        {
                            if (joinBlk.Statements[j] is SemanticStatement.StoreIntrinsic
                                {
                                    Name: "store.unknown",
                                    Arguments: [var nextVal, SemanticExpression.Local nextLoc, .. var nextRest]
                                } nextStore
                                && nextLoc.Id == spLoc.Id
                                && (nextRest.IsEmpty || (nextRest.Length == 1 && SemanticConstants.TryInt64(nextRest[0], out _)))
                                && IsPureAddressExpr(nextVal)
                                && !SemanticExpressionWalk.All(nextVal).Any(n => n is SemanticExpression.Local vl && (vl.Id == spLoc.Id || joinLocalsDefinedBefore.Contains(vl.Id))))
                            {
                                run.Add(nextStore);
                            }
                            else
                            {
                                break;
                            }
                        }

                        if (readCounts.GetValueOrDefault(spLoc.Id) == run.Count)
                        {
                            targetStmtIdx = i;
                            targetStmtRemoveStart = inlinedPrefixIdx >= 0 ? inlinedPrefixIdx : i;
                            targetStmtRemoveCount = run.Count + (inlinedPrefixIdx >= 0 ? 1 : 0);
                            phiLocal = spLoc;
                            storeStmts = run;
                            writeSawHeapReadBefore = sawHeapReadBefore;
                            break;
                        }
                    }
                }

                foreach (var rl in SemanticExpressionWalk.Roots(st).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                {
                    if (!(st is SemanticStatement.Assign { Target: SemanticExpression.Local assignTgt } && ReferenceEquals(rl, assignTgt)))
                    {
                        joinLocalsReadBefore.Add(rl.Id);
                    }
                }

                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local preDef, Value: var preRhs })
                {
                    joinLocalsDefinedBefore.Add(preDef.Id);
                    if (IsPureAddressExpr(preRhs) && !ReadsHeapOrRawMemory(preRhs))
                    {
                        pureSingleUseDefsBefore[preDef.Id] = (i, preRhs);
                    }
                }

                if (SemanticExpressionWalk.All(st).Any(n => n is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" }))
                {
                    sawRawFrameReadBefore = true;
                }

                if (SemanticExpressionWalk.All(st).Any(n =>
                        (n is SemanticExpression.Field f && (f.IsStatic || f.Receiver?.Type is not TypeConstraint.ManagedValue))
                        || n is SemanticExpression.ArrayElement
                        || n is SemanticExpression.Dereference
                        || (n is SemanticExpression.RuntimeIntrinsic ri && ri.Name is "load.unknown" or "load.compound")))
                {
                    sawHeapReadBefore = true;
                }

                if (st is SemanticStatement.StoreIntrinsic
                    || SemanticExpressionWalk.All(st).Any(n => n is SemanticExpression.Call || (n is SemanticExpression.RuntimeIntrinsic r && r.Name.StartsWith("call.", StringComparison.Ordinal))))
                {
                    break;
                }
            }

            if (targetStmtIdx < 0 || phiLocal is null || (loadRun is null && storeStmts is null && sunkElemAssign is null))
            {
                continue;
            }

            var hasNonZeroDisp = false;
            long minDisp = 0;
            if (loadRun is not null)
            {
                foreach (var (_, ld) in loadRun)
                {
                    if (ld.Arguments.Length == 2 && SemanticConstants.TryInt64(ld.Arguments[1], out var d))
                    {
                        if (d != 0) hasNonZeroDisp = true;
                        minDisp = Math.Min(minDisp, d);
                    }
                }
            }
            else if (storeStmts is not null)
            {
                foreach (var st in storeStmts)
                {
                    if (st.Arguments.Length >= 3 && SemanticConstants.TryInt64(st.Arguments[2], out var d))
                    {
                        if (d != 0) hasNonZeroDisp = true;
                        minDisp = Math.Min(minDisp, d);
                    }
                }
            }

            var predResolved = new Dictionary<int, SemanticExpression>(preds.Length);
            var predDefSites = new Dictionary<int, (int DefBlockId, int DefStmtIdx)>();
            var allValid = true;
            var allStringLiterals = true;
            var distinctManagedTypes = new HashSet<string>(StringComparer.Ordinal);

            foreach (var predId in preds)
            {
                if (!blocks.TryGetValue(predId, out var predBlk)
                    || predBlk.Statements.IsDefaultOrEmpty
                    || (!predBlk.ExceptionSuccessors.IsDefaultOrEmpty && predBlk.ExceptionSuccessors.Contains(joinBlk.Id))
                    || !predBlk.ExceptionSuccessors.SequenceEqual(joinBlk.ExceptionSuccessors))
                {
                    allValid = false;
                    break;
                }

                var term = predBlk.Statements[^1];
                var validTerm = term is SemanticStatement.Branch { TargetBlock: var bt } && bt == joinBlk.Id
                    || (storeStmts is not null
                        && term is SemanticStatement.ConditionalBranch cb
                        && (cb.TrueBlock == joinBlk.Id) != (cb.FalseBlock == joinBlk.Id));
                if (!validTerm)
                {
                    allValid = false;
                    break;
                }

                if (!TryResolveReachingPhiValue(predId, predBlk.Statements.Length - 1, phiLocal.Id, [], out var rhs, out var defSite))
                {
                    allValid = false;
                    break;
                }

                if (sunkElemAssign is null)
                {
                    if (!IsValidPhiAddressArm(rhs, isStore: storeStmts is not null, hasNonZeroDisp, minDisp, out var isLit))
                    {
                        // 允许不同托管引用类型的对象根合流（如两个互异类型的数组/对象）
                        if (rhs.Type is not TypeConstraint.ManagedReference { Type: { } mr }
                            || isLit)
                        {
                            allValid = false;
                            break;
                        }

                        distinctManagedTypes.Add(mr.ToString());
                        allStringLiterals = false;
                    }
                    else
                    {
                        if (!isLit)
                        {
                            allStringLiterals = false;
                        }
                    }
                }
                else
                {
                    allStringLiterals = false;
                }

                predResolved[predId] = rhs;
                if (defSite is { } ds)
                {
                    predDefSites[predId] = ds;
                }
            }

            if (!allValid || (allStringLiterals && distinctManagedTypes.Count < 2))
            {
                continue;
            }

            if (loadRun is not null
                && loadRun.Any(item => assignCounts.GetValueOrDefault(item.Dst.Id) > 1)
                && predResolved.Values.Any(v => SemanticExpressionWalk.All(v).Any(n => n is SemanticExpression.Local l && loadRun.Any(item => item.Dst.Id == l.Id))))
            {
                continue;
            }

            // 若存在未满足结构化地址的裸 ManagedReference 臂，则必须至少有两种互异托管类型且无任何非地址臂
            if (sunkElemAssign is null
                && preds.Any(p => !IsValidPhiAddressArm(predResolved[p], storeStmts is not null, hasNonZeroDisp, minDisp, out _))
                && distinctManagedTypes.Count < 2)
            {
                continue;
            }

            if (writeSawHeapReadBefore
                && storeStmts is not null
                && !predResolved.Values.All(v => IsNonHeapStackFrameAddress(v, assignCounts)))
            {
                continue;
            }

            var firstVal = predResolved[preds[0]];
            if ((storeStmts is not null || sunkElemAssign is not null)
                && preds.Skip(1).All(p => SemanticDefinitions.StructurallyEqual(predResolved[p], firstVal)))
            {
                continue;
            }

            var joinEv = joinBlk.Statements[targetStmtIdx].Evidence;
            if (sunkElemAssign is { Target: SemanticExpression.ArrayElement origElem } && preds.Any(p => !TryBuildHoistedArrayElement(origElem, predResolved[p], out _)))
            {
                continue;
            }

            // 若为单一复合纯右值写入菱形两臂（`APureStoredValueIsComputedOnceBeforeTheArms`），在分叉头块只计算一次并存入共享局部！
            if (storeStmts is [var singleHoistStore]
                && singleHoistStore.Arguments[0] is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant)
                && IsPureAddressExpr(singleHoistStore.Arguments[0])
                && !ReadsHeapOrRawMemory(singleHoistStore.Arguments[0])
                && preds.Length == 2
                && TryFindCommonDiamondHead(preds[0], preds[1], cfg, blocks, rewritten, out var diamondHeadBlk)
                && !ArmsModifyExpressionOperands(preds, blocks, singleHoistStore.Arguments[0]))
            {
                var sharedValLoc = new SemanticExpression.Local(nextLocalId++, null, singleHoistStore.Arguments[0].Type, joinEv);
                var headAssign = new SemanticStatement.Assign(sharedValLoc, singleHoistStore.Arguments[0], joinEv);
                rewritten[diamondHeadBlk.Id] = diamondHeadBlk with
                {
                    Statements = diamondHeadBlk.Statements.Insert(diamondHeadBlk.Statements.Length - 1, headAssign)
                };
                storeStmts = [singleHoistStore with { Arguments = singleHoistStore.Arguments.SetItem(0, sharedValLoc) }];
            }

            // 统计本次拆分完全消费 `phiLocal` 后，可安全同步删除的各分支死 `Assign(phiLocal, ...)`
            var deadPhiDefsByBlock = new Dictionary<int, HashSet<int>>();
            if (predDefSites.Count == assignCounts.GetValueOrDefault(phiLocal.Id))
            {
                foreach (var (_, (defB, defI)) in predDefSites)
                {
                    if (!rewritten.ContainsKey(defB))
                    {
                        (deadPhiDefsByBlock.TryGetValue(defB, out var set) ? set : deadPhiDefsByBlock[defB] = []).Add(defI);
                    }
                }
            }

            foreach (var predId in preds)
            {
                var predBlk = blocks[predId];
                var addrRhs = predResolved[predId];
                var hoistedStmts = new List<SemanticStatement>();
                if (loadRun is not null)
                {
                    foreach (var (dTarget, ld) in loadRun)
                    {
                        var newArgs = ld.Arguments.SetItem(0, addrRhs);
                        hoistedStmts.Add(new SemanticStatement.Assign(dTarget, ld with { Arguments = newArgs }, joinEv));
                    }
                }
                else if (sunkElemAssign is { Target: SemanticExpression.ArrayElement elemTgt })
                {
                    TryBuildHoistedArrayElement(elemTgt, addrRhs, out var newElemTgt);
                    hoistedStmts.Add(sunkElemAssign with { Target = newElemTgt });
                }
                else
                {
                    foreach (var singleStore in storeStmts!)
                    {
                        var stEv = singleStore.Evidence;
                        if (TryDecomposeSimpleBaseAndConstOffset(addrRhs, out var simpleBase, out var baseConstOff))
                        {
                            long existingDisp = 0;
                            if (singleStore.Arguments.Length >= 3)
                            {
                                SemanticConstants.TryInt64(singleStore.Arguments[2], out existingDisp);
                            }

                            var dispType = singleStore.Arguments.Length >= 3
                                ? singleStore.Arguments[2].Type
                                : new TypeConstraint.Integer(64, Signedness.Signed, stEv);
                            var totalDisp = unchecked(baseConstOff + existingDisp);
                            hoistedStmts.Add(singleStore with
                            {
                                Arguments = [singleStore.Arguments[0], simpleBase, new SemanticExpression.Constant(totalDisp, dispType, stEv)]
                            });
                        }
                        else
                        {
                            hoistedStmts.Add(singleStore with { Arguments = singleStore.Arguments.SetItem(1, addrRhs) });
                        }
                    }
                }

                // 空跳板前驱（`B1 -> B4(empty Goto) -> Join`，且 `phiLocal` 定义在唯一无异常前驱 `B1` 末尾且 `B1` 无调用后缀）：直接落地在 `B1`！
                if (predBlk.Statements is [SemanticStatement.Branch]
                    && predDefSites.TryGetValue(predId, out var trampDef)
                    && trampDef.DefBlockId != predId
                    && cfg.PredecessorsOf(predId).Length == 1
                    && cfg.PredecessorsOf(predId)[0] == trampDef.DefBlockId
                    && blocks.TryGetValue(trampDef.DefBlockId, out var upDefBlk)
                    && !rewritten.ContainsKey(trampDef.DefBlockId)
                    && upDefBlk.Statements[^1] is SemanticStatement.Branch { TargetBlock: var upTgt } && upTgt == predId
                    && trampDef.DefStmtIdx == upDefBlk.Statements.Length - 2
                    && deadPhiDefsByBlock.TryGetValue(trampDef.DefBlockId, out var upDrops) && upDrops.Contains(trampDef.DefStmtIdx))
                {
                    var upBuilder = upDefBlk.Statements.RemoveAt(trampDef.DefStmtIdx);
                    upBuilder = upBuilder.InsertRange(upBuilder.Length - 1, hoistedStmts);
                    rewritten[trampDef.DefBlockId] = upDefBlk with { Statements = upBuilder };
                    deadPhiDefsByBlock.Remove(trampDef.DefBlockId);
                    continue;
                }

                var basePredStmts = predBlk.Statements;
                if (deadPhiDefsByBlock.TryGetValue(predId, out var predDrops))
                {
                    foreach (var dropIdx in predDrops.OrderByDescending(x => x))
                    {
                        basePredStmts = basePredStmts.RemoveAt(dropIdx);
                    }

                    deadPhiDefsByBlock.Remove(predId);
                }

                var last = basePredStmts[^1];
                if (last is SemanticStatement.Branch)
                {
                    rewritten[predId] = predBlk with { Statements = basePredStmts.InsertRange(basePredStmts.Length - 1, hoistedStmts) };
                }
                else if (last is SemanticStatement.ConditionalBranch cb)
                {
                    var edgeId = nextBlockId++;
                    var edgeBlk = new SemanticBlock(
                        edgeId,
                        [.. hoistedStmts, new SemanticStatement.Branch(joinBlk.Id, cb.Evidence)],
                        joinBlk.ExceptionSuccessors);
                    addedEdgeBlocks.Add(edgeBlk);
                    var redirectedCb = cb with
                    {
                        TrueBlock = cb.TrueBlock == joinBlk.Id ? edgeId : cb.TrueBlock,
                        FalseBlock = cb.FalseBlock == joinBlk.Id ? edgeId : cb.FalseBlock
                    };
                    rewritten[predId] = predBlk with { Statements = basePredStmts.SetItem(basePredStmts.Length - 1, redirectedCb) };
                }
            }

            foreach (var (remBlkId, remDrops) in deadPhiDefsByBlock)
            {
                if (!rewritten.ContainsKey(remBlkId) && blocks.TryGetValue(remBlkId, out var remBlk))
                {
                    var remStmts = remBlk.Statements;
                    foreach (var dIdx in remDrops.OrderByDescending(x => x))
                    {
                        remStmts = remStmts.RemoveAt(dIdx);
                    }

                    rewritten[remBlkId] = remBlk with { Statements = remStmts };
                }
            }

            var updatedJoinStmts = rewrittenJoinTargetStmt is not null
                ? joinBlk.Statements.SetItem(targetStmtIdx, rewrittenJoinTargetStmt)
                : joinBlk.Statements.RemoveRange(targetStmtRemoveStart, targetStmtRemoveCount);
            rewritten[joinBlk.Id] = joinBlk with { Statements = updatedJoinStmts };
            splitCount++;
        }

        if (splitCount == 0)
        {
            var (thisFieldSplitMethod, thisFieldSplitCount) = FoldMultiArmThisFieldPointerLoads(method);
            return thisFieldSplitCount > 0 ? (thisFieldSplitMethod, thisFieldSplitCount) : (method, 0);
        }

        var updatedBlocks = method.Blocks
            .Select(b => rewritten.GetValueOrDefault(b.Id, b))
            .Concat(addedEdgeBlocks)
            .ToList();
        var afterSplit = SemanticReachability.KeepReachable(SemanticReachability.WithBlocks(method, updatedBlocks), new Dictionary<int, SemanticBlock>());
        var (postThisSplit, postThisCount) = FoldMultiArmThisFieldPointerLoads(afterSplit);
        return (postThisCount > 0 ? postThisSplit : afterSplit, splitCount + postThisCount);

        static bool TryDecomposeSimpleBaseAndConstOffset(
            SemanticExpression addrExpr,
            out SemanticExpression baseExpr,
            out long constOffset)
        {
            baseExpr = default!;
            constOffset = 0;
            SemanticExpression? candBase = null;
            long candOff = 0;

            switch (addrExpr)
            {
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: ("ptr.add" or "arm64.add" or WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback) and var intrName,
                    Arguments: [var a0, var a1]
                }:
                    if (SemanticConstants.TryInt64(a1, out candOff))
                    {
                        candBase = a0;
                    }
                    else if (intrName is "ptr.add" or "arm64.add" && SemanticConstants.TryInt64(a0, out candOff))
                    {
                        candBase = a1;
                    }
                    break;

                case SemanticExpression.Binary { Operator: "+" or "add", Left: var l, Right: var r }:
                    if (SemanticConstants.TryInt64(r, out candOff))
                    {
                        candBase = l;
                    }
                    else if (SemanticConstants.TryInt64(l, out candOff))
                    {
                        candBase = r;
                    }
                    break;
            }

            if (candBase is SemanticExpression.Local or SemanticExpression.Parameter)
            {
                baseExpr = candBase;
                constOffset = candOff;
                return true;
            }

            return false;
        }

        static bool IsNonHeapStackFrameAddress(SemanticExpression expr, Dictionary<int, int> assignCounts)
        {
            if (UnifiedMemoryFacts.FrameOffset(expr, new Dictionary<int, SemanticExpression>()) is not null)
            {
                return true;
            }

            var cur = JointAnalysisState.PeelAddressCasts(expr);
            if (UnifiedMemoryFacts.TryAddress(cur, out var baseNode, out _))
            {
                cur = JointAnalysisState.PeelAddressCasts(baseNode);
            }

            return cur is SemanticExpression.Local loc
                && assignCounts.GetValueOrDefault(loc.Id) == 0
                && string.Equals(loc.PreferredName, "sp", StringComparison.OrdinalIgnoreCase);
        }

        static bool TryBuildHoistedArrayElement(
            SemanticExpression.ArrayElement template,
            SemanticExpression addrRhs,
            out SemanticExpression.ArrayElement hoisted)
        {
            hoisted = default!;
            var peeled = JointAnalysisState.PeelAddressCasts(addrRhs);
            if (peeled is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add",
                    Arguments: [var a0, var a1]
                }
                && ManagedArrayType.IsSingleDimensional(a0.Type)
                && ManagedArrayType.TryElement(a0.Type, out var arrElem))
            {
                var elemW = UnifiedMemoryFacts.Width(arrElem, 8) ?? 0;
                var scaledIdx = JointAnalysisState.PeelIntCasts(a1);
                if (elemW > 0
                    && scaledIdx is SemanticExpression.Binary { Operator: "<<", Left: var shIdx, Right: var shAmt }
                    && SemanticConstants.TryInt64(shAmt, out var sh)
                    && sh is >= 0 and <= 16
                    && (1L << (int)sh) == elemW)
                {
                    hoisted = template with { Array = a0, Index = shIdx };
                    return true;
                }

                if (elemW > 0
                    && scaledIdx is SemanticExpression.Binary { Operator: "*", Left: var mL, Right: var mR })
                {
                    if (SemanticConstants.TryInt64(mR, out var mrc) && mrc == elemW)
                    {
                        hoisted = template with { Array = a0, Index = mL };
                        return true;
                    }

                    if (SemanticConstants.TryInt64(mL, out var mlc) && mlc == elemW)
                    {
                        hoisted = template with { Array = a0, Index = mR };
                        return true;
                    }
                }

                if (elemW == 1)
                {
                    hoisted = template with { Array = a0, Index = scaledIdx };
                    return true;
                }
            }

            if (ManagedArrayType.IsSingleDimensional(peeled.Type))
            {
                hoisted = template with { Array = peeled };
                return true;
            }

            return false;
        }
    }

    private static bool TryFindCommonDiamondHead(
        int predA,
        int predB,
        SemanticCfg cfg,
        Dictionary<int, SemanticBlock> blocks,
        Dictionary<int, SemanticBlock> rewritten,
        out SemanticBlock diamondHeadBlk)
    {
        diamondHeadBlk = default!;
        if (predA == predB)
        {
            return false;
        }

        var upA = cfg.PredecessorsOf(predA);
        var upB = cfg.PredecessorsOf(predB);
        if (upA.Length != 1 || upB.Length != 1 || upA[0] != upB[0])
        {
            return false;
        }

        var headId = upA[0];
        if (rewritten.ContainsKey(headId)
            || !blocks.TryGetValue(headId, out var headBlk)
            || headBlk.Statements.IsDefaultOrEmpty
            || headBlk.Statements[^1] is not SemanticStatement.ConditionalBranch cb
            || !((cb.TrueBlock == predA && cb.FalseBlock == predB) || (cb.TrueBlock == predB && cb.FalseBlock == predA)))
        {
            return false;
        }

        diamondHeadBlk = headBlk;
        return true;
    }

    private static bool ArmsModifyExpressionOperands(
        ImmutableArray<int> preds,
        Dictionary<int, SemanticBlock> blocks,
        SemanticExpression expr)
    {
        var readLocals = new HashSet<int>();
        var readParams = new HashSet<int>();
        var readsMem = false;
        foreach (var n in SemanticExpressionWalk.All(expr))
        {
            switch (n)
            {
                case SemanticExpression.Local l:
                    readLocals.Add(l.Id);
                    break;
                case SemanticExpression.Parameter p:
                    readParams.Add(p.Index);
                    break;
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" }
                    or SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Unbox }
                    or SemanticExpression.ArrayElement
                    or SemanticExpression.Dereference:
                    readsMem = true;
                    break;
                case SemanticExpression.Field f when f.IsStatic || f.Receiver?.Type is not TypeConstraint.ManagedValue:
                    readsMem = true;
                    break;
            }
        }

        foreach (var predId in preds)
        {
            if (!blocks.TryGetValue(predId, out var armBlk))
            {
                return true;
            }

            foreach (var st in armBlk.Statements)
            {
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tl } && readLocals.Contains(tl.Id))
                {
                    return true;
                }

                if (st is SemanticStatement.Assign { Target: SemanticExpression.Parameter tp } && readParams.Contains(tp.Index))
                {
                    return true;
                }

                if (readsMem
                    && (st is SemanticStatement.StoreIntrinsic
                        || SemanticExpressionWalk.All(st).Any(x => x is SemanticExpression.Call || (x is SemanticExpression.RuntimeIntrinsic r && r.Name.StartsWith("call.", StringComparison.Ordinal)))))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool TryFoldDiamondConstantOffsetLoad(
        SemanticBlock joinBlk,
        ImmutableArray<int> preds,
        Dictionary<int, SemanticBlock> blocks,
        SemanticCfg cfg,
        Dictionary<int, int> readCounts,
        Dictionary<int, SemanticBlock> rewritten)
    {
        if (preds.Length != 2
            || !TryFindCommonDiamondHead(preds[0], preds[1], cfg, blocks, rewritten, out var headBlk)
            || headBlk.Statements[^1] is not SemanticStatement.ConditionalBranch cb)
        {
            return false;
        }

        var cond = cb.Condition;
        if (SemanticExpressionWalk.All(cond).Any(n =>
                n is SemanticExpression.Call
                || n is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" }
                || (n is SemanticExpression.RuntimeIntrinsic r && r.Name.StartsWith("call.", StringComparison.Ordinal))
                || (n is SemanticExpression.Field f && (f.IsStatic || f.Receiver?.Type is not TypeConstraint.ManagedValue))
                || n is SemanticExpression.ArrayElement
                || n is SemanticExpression.Dereference)
            || ArmsModifyExpressionOperands(preds, blocks, cond))
        {
            return false;
        }

        if (!blocks.TryGetValue(cb.TrueBlock, out var trueBlk)
            || !blocks.TryGetValue(cb.FalseBlock, out var falseBlk)
            || trueBlk.Statements.IsDefaultOrEmpty
            || falseBlk.Statements.IsDefaultOrEmpty
            || trueBlk.Statements[^1] is not SemanticStatement.Branch { TargetBlock: var tt } || tt != joinBlk.Id
            || falseBlk.Statements[^1] is not SemanticStatement.Branch { TargetBlock: var ft } || ft != joinBlk.Id)
        {
            return false;
        }

        static bool TryFindConstantAssignInArm(SemanticBlock arm, int localId, out SemanticExpression constExpr, out int assignIdx)
        {
            constExpr = default!;
            assignIdx = -1;
            for (var i = arm.Statements.Length - 2; i >= 0; i--)
            {
                if (arm.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local tl, Value: var rhs }
                    && tl.Id == localId)
                {
                    if (SemanticConstants.TryInt64(rhs, out _))
                    {
                        constExpr = rhs;
                        assignIdx = i;
                        return true;
                    }

                    return false;
                }
            }

            return false;
        }

        var condReadLocals = SemanticExpressionWalk.All(cond).OfType<SemanticExpression.Local>().Select(l => l.Id).ToHashSet();
        var condReadParams = SemanticExpressionWalk.All(cond).OfType<SemanticExpression.Parameter>().Select(p => p.Index).ToHashSet();
        var joinDefinedBefore = new HashSet<int>();

        for (var i = 0; i < joinBlk.Statements.Length; i++)
        {
            var st = joinBlk.Statements[i];
            if (st is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local dstLoc,
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown",
                        Arguments: [var baseExpr, SemanticExpression.Local offLoc],
                        Operation: null,
                        StructureReturn: null
                    } load
                }
                && !joinDefinedBefore.Contains(offLoc.Id)
                && readCounts.GetValueOrDefault(offLoc.Id) == 1
                && !FrameByteIntervals.IsVolatileOrAcquireLoad(load)
                && TryFindConstantAssignInArm(trueBlk, offLoc.Id, out var constTrue, out var trueIdx)
                && TryFindConstantAssignInArm(falseBlk, offLoc.Id, out var constFalse, out var falseIdx))
            {
                var loadTrue = load with { Arguments = [baseExpr, constTrue] };
                var loadFalse = load with { Arguments = [baseExpr, constFalse] };
                var selectExpr = new SemanticExpression.RuntimeIntrinsic("ssa.select", [cond, loadTrue, loadFalse], load.Type, load.Evidence);
                rewritten[joinBlk.Id] = joinBlk with
                {
                    Statements = joinBlk.Statements.SetItem(i, new SemanticStatement.Assign(dstLoc, selectExpr, st.Evidence))
                };
                rewritten[trueBlk.Id] = trueBlk with { Statements = trueBlk.Statements.RemoveAt(trueIdx) };
                rewritten[falseBlk.Id] = falseBlk with { Statements = falseBlk.Statements.RemoveAt(falseIdx) };
                return true;
            }

            if (st is SemanticStatement.Assign { Target: SemanticExpression.Local modLoc })
            {
                if (condReadLocals.Contains(modLoc.Id))
                {
                    break;
                }

                joinDefinedBefore.Add(modLoc.Id);
            }
            else if (st is SemanticStatement.Assign { Target: SemanticExpression.Parameter modParam } && condReadParams.Contains(modParam.Index))
            {
                break;
            }

            if (st is SemanticStatement.StoreIntrinsic
                || SemanticExpressionWalk.All(st).Any(n => n is SemanticExpression.Call || (n is SemanticExpression.RuntimeIntrinsic r && r.Name.StartsWith("call.", StringComparison.Ordinal))))
            {
                break;
            }
        }

        return false;
    }

    private static bool TryExtractPreCallPhiLoadInStatement(
        SemanticStatement st,
        Dictionary<int, int> assignCounts,
        Dictionary<int, int> readCounts,
        HashSet<int> joinLocalsDefinedBefore,
        ref int nextLocalId,
        out SemanticExpression.Local embeddedPhi,
        out SemanticExpression.RuntimeIntrinsic embeddedLoad,
        out SemanticExpression.Local embeddedTmp,
        out SemanticStatement embeddedRewrittenStmt)
    {
        embeddedPhi = default!;
        embeddedLoad = default!;
        embeddedTmp = default!;
        embeddedRewrittenStmt = default!;

        // 已经由顶层 `dLoc = load(pLoc)` 分支处理的情形无需再次提取
        if (st is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } })
        {
            return false;
        }

        SemanticExpression.Local? foundPhi = null;
        SemanticExpression.RuntimeIntrinsic? foundLoad = null;
        var sawPriorSideEffect = false;

        void WalkInEvalOrder(SemanticExpression? expr)
        {
            if (expr is null || foundLoad is not null || sawPriorSideEffect)
            {
                return;
            }

            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments: [SemanticExpression.Local pLoc, .. var rest],
                    Operation: null,
                    StructureReturn: null
                } candLoad
                && (rest.IsEmpty || (rest.Length == 1 && SemanticConstants.TryInt64(rest[0], out _)))
                && assignCounts.GetValueOrDefault(pLoc.Id) >= 2
                && readCounts.GetValueOrDefault(pLoc.Id) == 1
                && !joinLocalsDefinedBefore.Contains(pLoc.Id)
                && !FrameByteIntervals.IsVolatileOrAcquireLoad(candLoad))
            {
                foundPhi = pLoc;
                foundLoad = candLoad;
                return;
            }

            switch (expr)
            {
                case SemanticExpression.Unary u:
                    WalkInEvalOrder(u.Operand);
                    break;
                case SemanticExpression.Binary { Operator: "&&" or "||" or "??" } sc:
                    WalkInEvalOrder(sc.Left);
                    if (foundLoad is null)
                    {
                        sawPriorSideEffect = true;
                    }
                    break;
                case SemanticExpression.Binary b:
                    WalkInEvalOrder(b.Left);
                    WalkInEvalOrder(b.Right);
                    break;
                case SemanticExpression.AddressOf ao:
                    WalkInEvalOrder(ao.Target);
                    break;
                case SemanticExpression.Dereference deref:
                    WalkInEvalOrder(deref.Pointer);
                    break;
                case SemanticExpression.StackAlloc sa:
                    WalkInEvalOrder(sa.Count);
                    break;
                case SemanticExpression.Field f:
                    WalkInEvalOrder(f.Receiver);
                    break;
                case SemanticExpression.ArrayElement ae:
                    WalkInEvalOrder(ae.Array);
                    WalkInEvalOrder(ae.Index);
                    WalkInEvalOrder(ae.Second);
                    if (!ae.ExtraIndices.IsDefaultOrEmpty)
                    {
                        foreach (var extra in ae.ExtraIndices)
                        {
                            WalkInEvalOrder(extra);
                        }
                    }
                    break;
                case SemanticExpression.Call call:
                    WalkInEvalOrder(call.StructureReturn);
                    WalkInEvalOrder(call.Receiver);
                    foreach (var arg in call.Arguments)
                    {
                        WalkInEvalOrder(arg);
                    }
                    WalkInEvalOrder(call.HiddenMethodInfo);
                    if (foundLoad is null)
                    {
                        sawPriorSideEffect = true;
                    }
                    break;
                case SemanticExpression.NewObject no:
                    foreach (var arg in no.Arguments)
                    {
                        WalkInEvalOrder(arg);
                    }
                    if (foundLoad is null)
                    {
                        sawPriorSideEffect = true;
                    }
                    break;
                case SemanticExpression.NewArray na:
                    WalkInEvalOrder(na.Length);
                    if (!na.Elements.IsDefaultOrEmpty)
                    {
                        foreach (var el in na.Elements)
                        {
                            WalkInEvalOrder(el);
                        }
                    }
                    break;
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var cCond, ..] }:
                    WalkInEvalOrder(cCond);
                    if (foundLoad is null)
                    {
                        sawPriorSideEffect = true;
                    }
                    break;
                case SemanticExpression.RuntimeIntrinsic ri:
                    WalkInEvalOrder(ri.StructureReturn);
                    foreach (var arg in ri.Arguments)
                    {
                        WalkInEvalOrder(arg);
                    }
                    if (foundLoad is null && (ri.Operation is not null || ri.Name.StartsWith("call.", StringComparison.Ordinal)))
                    {
                        sawPriorSideEffect = true;
                    }
                    break;
                case SemanticExpression.Lambda:
                    break;
            }
        }

        switch (st)
        {
            case SemanticStatement.Expression exprSt:
                WalkInEvalOrder(exprSt.Value);
                break;
            case SemanticStatement.Assign { Target: var tgt, Value: var rhs }:
                if (tgt is SemanticExpression.Field tf)
                {
                    WalkInEvalOrder(tf.Receiver);
                }
                else if (tgt is SemanticExpression.ArrayElement tae)
                {
                    WalkInEvalOrder(tae.Array);
                    WalkInEvalOrder(tae.Index);
                    WalkInEvalOrder(tae.Second);
                    if (!tae.ExtraIndices.IsDefaultOrEmpty)
                    {
                        foreach (var extra in tae.ExtraIndices)
                        {
                            WalkInEvalOrder(extra);
                        }
                    }
                }
                else if (tgt is SemanticExpression.Dereference td)
                {
                    WalkInEvalOrder(td.Pointer);
                }
                WalkInEvalOrder(rhs);
                break;
            case SemanticStatement.Return { Value: { } retVal }:
                WalkInEvalOrder(retVal);
                break;
            case SemanticStatement.ConditionalBranch cb:
                WalkInEvalOrder(cb.Condition);
                break;
            case SemanticStatement.StoreIntrinsic si:
                foreach (var arg in si.Arguments)
                {
                    WalkInEvalOrder(arg);
                }
                break;
        }

        if (foundPhi is null || foundLoad is null)
        {
            return false;
        }

        var tmp = new SemanticExpression.Local(nextLocalId++, null, foundLoad.Type, foundLoad.Evidence);
        var targetLoad = foundLoad;
        var rewrittenStmt = SemanticExpressionRewrite.Statement(
            st,
            node => ReferenceEquals(node, targetLoad) ? tmp : node,
            descendIntoLambdas: false);
        if (ReferenceEquals(rewrittenStmt, st))
        {
            return false;
        }

        embeddedPhi = foundPhi;
        embeddedLoad = foundLoad;
        embeddedTmp = tmp;
        embeddedRewrittenStmt = rewrittenStmt;
        return true;
    }

    /// <summary>
    /// LLVM GVN/SimplifyCFG 常将多分支同构实例字段读取（<c>pack = this._a</c> vs <c>pack = this._b</c>）下沉为
    /// 各分支计算裸字段地址 <c>ptr = this + off_k</c>、汇合后再执行一次或多次 <c>load.unknown(ptr)</c>。
    /// 当 <c>ptr</c> 的全部定义均为 <c>this + off_k</c>（<c>off_k &gt;= 16</c>）、全部使用均为同构零偏移 <c>load.unknown(ptr)</c>、
    /// 各定义块内 <c>this</c> 已证非空且方法内无不可证明的原始帧/字段覆盖写时，在各定义点直接执行 <c>load.unknown(this, off_k)</c> 恢复值语义。
    /// </summary>
    private static (SemanticMethod Method, int Folded) FoldMultiArmThisFieldPointerLoads(SemanticMethod method)
    {
        if (method.Blocks.Count < 3)
        {
            return (method, 0);
        }

        var byRefWritten = SemanticDefinitions.ByRefArguments(method);
        var singleDefs = SemanticDefinitions.Collect(method);
        var assignedParams = new HashSet<int>();
        foreach (var st in method.Blocks.SelectMany(b => b.Statements))
        {
            if (st is SemanticStatement.Assign { Target: SemanticExpression.Parameter wp })
            {
                assignedParams.Add(wp.Index);
            }
        }

        bool IsImmutableManagedObjectRoot(SemanticExpression cand)
        {
            if (cand.Type is not TypeConstraint.ManagedReference)
            {
                return false;
            }

            return cand switch
            {
                SemanticExpression.Parameter p => !assignedParams.Contains(p.Index),
                SemanticExpression.Local l => singleDefs.ContainsKey(l.Id) && !byRefWritten.Contains(l.Id),
                _ => false
            };
        }

        bool TryExtractThisPlusOffset(SemanticExpression expr, out SemanticExpression thisExpr, out long offset)
        {
            thisExpr = default!;
            offset = 0;
            var peeled = JointAnalysisState.PeelAddressCasts(expr);
            if (peeled is SemanticExpression.Binary { Operator: "+" or "add", Left: var l, Right: var r })
            {
                var pl = JointAnalysisState.PeelAddressCasts(l);
                if (IsImmutableManagedObjectRoot(pl) && SemanticConstants.TryInt64(r, out offset) && offset >= 16)
                {
                    thisExpr = pl;
                    return true;
                }

                var pr = JointAnalysisState.PeelAddressCasts(r);
                if (IsImmutableManagedObjectRoot(pr) && SemanticConstants.TryInt64(l, out offset) && offset >= 16)
                {
                    thisExpr = pr;
                    return true;
                }
            }
            else if (peeled is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var a0, var a1] })
            {
                var p0 = JointAnalysisState.PeelAddressCasts(a0);
                if (IsImmutableManagedObjectRoot(p0) && SemanticConstants.TryInt64(a1, out offset) && offset >= 16)
                {
                    thisExpr = p0;
                    return true;
                }

                var p1 = JointAnalysisState.PeelAddressCasts(a1);
                if (IsImmutableManagedObjectRoot(p1) && SemanticConstants.TryInt64(a0, out offset) && offset >= 16)
                {
                    thisExpr = p1;
                    return true;
                }
            }

            return false;
        }

        var assignsByLocal = new Dictionary<int, List<(int BlockId, SemanticStatement.Assign Assign, SemanticExpression ThisExpr, long Offset)>>();
        var invalidAssigned = new HashSet<int>();
        var totalLocalUses = new Dictionary<int, int>();
        var directLoadUses = new Dictionary<int, List<SemanticExpression.RuntimeIntrinsic>>();
        var nextLocalId = 1;

        foreach (var blk in method.Blocks)
        {
            foreach (var st in blk.Statements)
            {
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var val } assign)
                {
                    nextLocalId = Math.Max(nextLocalId, tgt.Id + 1);
                    if (!invalidAssigned.Contains(tgt.Id) && TryExtractThisPlusOffset(val, out var thisParam, out var off))
                    {
                        if (!assignsByLocal.TryGetValue(tgt.Id, out var list))
                        {
                            assignsByLocal[tgt.Id] = list = [];
                        }

                        list.Add((blk.Id, assign, thisParam, off));
                    }
                    else
                    {
                        invalidAssigned.Add(tgt.Id);
                        assignsByLocal.Remove(tgt.Id);
                    }

                    ScanReads(val);
                }
                else
                {
                    foreach (var r in SemanticExpressionWalk.Roots(st))
                    {
                        ScanReads(r);
                    }
                }
            }
        }

        void ScanReads(SemanticExpression root)
        {
            foreach (var node in SemanticExpressionWalk.All(root))
            {
                if (node is SemanticExpression.Local loc)
                {
                    nextLocalId = Math.Max(nextLocalId, loc.Id + 1);
                    totalLocalUses[loc.Id] = totalLocalUses.GetValueOrDefault(loc.Id) + 1;
                }
                else if (node is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown",
                        Arguments: [SemanticExpression.Local pLoc],
                        Operation: null,
                        StructureReturn: null
                    } ld
                    && !FrameByteIntervals.IsVolatileOrAcquireLoad(ld))
                {
                    if (!directLoadUses.TryGetValue(pLoc.Id, out var lds))
                    {
                        directLoadUses[pLoc.Id] = lds = [];
                    }

                    lds.Add(ld);
                }
            }
        }

        if (assignsByLocal.Count == 0)
        {
            return (method, 0);
        }

        bool HasAnyPotentialFieldMutation(SemanticExpression rootObj)
        {
            foreach (var st in method.Blocks.SelectMany(b => b.Statements))
            {
                if (st is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { IsStatic: false, Receiver: { } fr }
                    }
                    && SemanticDefinitions.StructurallyEqual(JointAnalysisState.PeelAddressCasts(fr), rootObj))
                {
                    return true;
                }

                if (st is SemanticStatement.StoreIntrinsic { Arguments: var sArgs }
                    && sArgs.Any(a => SemanticDefinitions.StructurallyEqual(JointAnalysisState.PeelAddressCasts(a), rootObj)))
                {
                    return true;
                }
            }

            return false;
        }

        var chosen = new Dictionary<int, (SemanticExpression.Local ValueLocal, int AccessWidth)>();
        foreach (var (id, defs) in assignsByLocal)
        {
            if (defs.Count < 2
                || byRefWritten.Contains(id)
                || !directLoadUses.TryGetValue(id, out var loads)
                || loads.Count == 0
                || totalLocalUses.GetValueOrDefault(id) != loads.Count)
            {
                continue;
            }

            var firstRoot = defs[0].ThisExpr;
            if (defs.Skip(1).Any(d => !SemanticDefinitions.StructurallyEqual(d.ThisExpr, firstRoot))
                || HasAnyPotentialFieldMutation(firstRoot))
            {
                continue;
            }

            var sampleLoad = loads[0];
            if (loads.Any(l => l.AccessWidth != sampleLoad.AccessWidth || !TypeConstraintShape.Same(l.Type, sampleLoad.Type)))
            {
                continue;
            }

            chosen[id] = (new SemanticExpression.Local(nextLocalId++, null, sampleLoad.Type, sampleLoad.Evidence), sampleLoad.AccessWidth);
        }

        if (chosen.Count == 0)
        {
            return (method, 0);
        }

        var foldedCount = 0;
        var outBlocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var blk in method.Blocks)
        {
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
            var blkChanged = false;
            foreach (var st in blk.Statements)
            {
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var val } assign
                    && chosen.TryGetValue(tgt.Id, out var info)
                    && TryExtractThisPlusOffset(val, out var thisExpr, out var off))
                {
                    var i64 = new TypeConstraint.Integer(64, Signedness.Signed, assign.Evidence);
                    var loadVal = new SemanticExpression.RuntimeIntrinsic(
                        "load.unknown",
                        [thisExpr, new SemanticExpression.Constant(off, i64, assign.Evidence)],
                        info.ValueLocal.Type,
                        assign.Evidence)
                    {
                        AccessWidth = info.AccessWidth
                    };
                    builder.Add(new SemanticStatement.Assign(info.ValueLocal, loadVal, assign.Evidence));
                    blkChanged = true;
                    foldedCount++;
                    continue;
                }

                var mapped = SemanticExpressionRewrite.Statement(
                    st,
                    expr => expr is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown",
                        Arguments: [SemanticExpression.Local pLoc],
                        Operation: null,
                        StructureReturn: null
                    } && chosen.TryGetValue(pLoc.Id, out var cInfo)
                        ? cInfo.ValueLocal
                        : expr);
                if (!ReferenceEquals(mapped, st))
                {
                    blkChanged = true;
                    foldedCount++;
                }

                builder.Add(mapped);
            }

            outBlocks.Add(blkChanged ? blk with { Statements = builder.ToImmutable() } : blk);
        }

        return foldedCount == 0
            ? (method, 0)
            : (SemanticReachability.WithBlocks(method, outBlocks), foldedCount);
    }

    public static (SemanticMethod Method, int Folded) DistributeSelectLoads(SemanticMethod method, bool frameOnly = false)
    {
        ArgumentNullException.ThrowIfNull(method);
        var singleDefs = SemanticDefinitions.Collect(method);
        var folded = 0;
        var consumedSelectLocals = new HashSet<int>();
        var rewritten = new Dictionary<int, SemanticBlock>();

        static bool IsFrameAddressCandidate(SemanticExpression expr, IReadOnlyDictionary<int, SemanticExpression> defs)
        {
            if (UnifiedMemoryFacts.FrameOffset(expr, defs, 0, 8) is not null)
            {
                return true;
            }

            var unwrapped = expr is SemanticExpression.Local l && defs.TryGetValue(l.Id, out var d) ? d : expr;
            return UnifiedMemoryFacts.FrameOffset(unwrapped, defs, 0, 8) is not null;
        }

        static bool IsInteriorOrFrameAddressCandidate(SemanticExpression expr, IReadOnlyDictionary<int, SemanticExpression> defs)
        {
            if (IsFrameAddressCandidate(expr, defs))
            {
                return true;
            }

            var cur = JointAnalysisState.PeelAddressCasts(expr);
            if (cur is SemanticExpression.Local l && defs.TryGetValue(l.Id, out var d))
            {
                cur = JointAnalysisState.PeelAddressCasts(d);
            }

            return cur is SemanticExpression.Binary { Operator: "+" or "-" }
                || cur is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub"
                            or WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback
                    }
                || cur is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Unbox }
                || (cur is SemanticExpression.RuntimeIntrinsic ri && ri.Name.StartsWith("metadata.type:", StringComparison.Ordinal));
        }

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
                            Name: "load.unknown",
                            Arguments.Length: 1 or 2,
                            Operation: null,
                            StructureReturn: null
                        } load
                        || FrameByteIntervals.IsVolatileOrAcquireLoad(load))
                    {
                        return expr;
                    }

                    // 1) `load.unknown(ssa.select(c, a, b) [, constDisp])` -> `ssa.select(c, load.unknown(a [, constDisp]), load.unknown(b [, constDisp]))`
                    var fromLocalId = load.Arguments[0] is SemanticExpression.Local l0 && singleDefs.TryGetValue(l0.Id, out _) ? l0.Id : -1;
                    var arg0 = fromLocalId >= 0 ? singleDefs[fromLocalId] : load.Arguments[0];
                    if (arg0 is SemanticExpression.RuntimeIntrinsic { Name: ("ssa.select" or "cselect") and var selName1, Arguments: [var cond, var armT, var armF] }
                        && (load.Arguments.Length == 1 || SemanticConstants.TryInt64(load.Arguments[1], out _))
                        && !(SemanticConstants.TryInt64(armT, out var zT) && zT == 0)
                        && !(SemanticConstants.TryInt64(armF, out var zF) && zF == 0)
                        && (IsInteriorOrFrameAddressCandidate(armT, singleDefs) || IsInteriorOrFrameAddressCandidate(armF, singleDefs))
                        && (!frameOnly
                            || IsFrameAddressCandidate(armT, singleDefs)
                            || IsFrameAddressCandidate(armF, singleDefs)
                            || load.Type is TypeConstraint.Float or TypeConstraint.Integer { Width: > 0 and < 64 }))
                    {
                        var loadT = load with { Arguments = load.Arguments.SetItem(0, armT) };
                        var loadF = load with { Arguments = load.Arguments.SetItem(0, armF) };
                        folded++;
                        if (fromLocalId >= 0)
                        {
                            consumedSelectLocals.Add(fromLocalId);
                        }

                        return new SemanticExpression.RuntimeIntrinsic(selName1, [cond, loadT, loadF], load.Type, load.Evidence);
                    }

                    // 2) `load.unknown(base, ssa.select(c, offT, offF))` -> `ssa.select/cselect(c, load.unknown(base, offT), load.unknown(base, offF))`
                    if (load.Arguments.Length == 2)
                    {
                        var fromOffLocalId = load.Arguments[1] is SemanticExpression.Local l1 && singleDefs.TryGetValue(l1.Id, out _) ? l1.Id : -1;
                        var arg1 = fromOffLocalId >= 0 ? singleDefs[fromOffLocalId] : load.Arguments[1];
                        if (arg1 is SemanticExpression.RuntimeIntrinsic { Name: ("ssa.select" or "cselect") and var selName2, Arguments: [var cond2, var offT, var offF] }
                            && SemanticConstants.TryInt64(offT, out _)
                            && SemanticConstants.TryInt64(offF, out _))
                        {
                            var loadT = load with { Arguments = [load.Arguments[0], offT] };
                            var loadF = load with { Arguments = [load.Arguments[0], offF] };
                            folded++;
                            if (fromOffLocalId >= 0)
                            {
                                consumedSelectLocals.Add(fromOffLocalId);
                            }

                            return new SemanticExpression.RuntimeIntrinsic(selName2, [cond2, loadT, loadF], load.Type, load.Evidence);
                        }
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

        if (folded == 0)
        {
            return (method, 0);
        }

        var updated = SemanticReachability.WithBlocks(method, method.Blocks.Select(b => rewritten.GetValueOrDefault(b.Id, b)));
        if (consumedSelectLocals.Count > 0)
        {
            var remainingReads = new HashSet<int>();
            foreach (var b in updated.Blocks)
            {
                foreach (var s in b.Statements)
                {
                    if (s is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var rhs })
                    {
                        foreach (var n in SemanticExpressionWalk.All(rhs))
                        {
                            if (n is SemanticExpression.Local rl) remainingReads.Add(rl.Id);
                        }
                    }
                    else
                    {
                        foreach (var n in SemanticExpressionWalk.All(s))
                        {
                            if (n is SemanticExpression.Local rl) remainingReads.Add(rl.Id);
                        }
                    }
                }
            }

            var deadSelects = consumedSelectLocals.Where(id => !remainingReads.Contains(id)).ToHashSet();
            if (deadSelects.Count > 0)
            {
                updated = SemanticReachability.WithBlocks(
                    updated,
                    updated.Blocks.Select(b => b.Statements.Any(s => s is SemanticStatement.Assign { Target: SemanticExpression.Local tl } && deadSelects.Contains(tl.Id))
                        ? b with { Statements = [.. b.Statements.Where(s => !(s is SemanticStatement.Assign { Target: SemanticExpression.Local tl } && deadSelects.Contains(tl.Id)))] }
                        : b));
            }
        }

        return (updated, folded);
    }

    /// <summary>
    /// 跨分支汇合的栈帧偏移指针（<c>B1: p = sp + off1; ...; B2: p = sp + off2; ...; Join: p.ToString() / Call(p)</c>）前移求值：
    /// 当多定义局部 <c>p</c> 的全部分支定义均为规范栈帧偏移，且在全方法中仅有一处只读基元值类型方法接收者调用（如 <c>Int32.ToString()</c>）
    /// 或大于 16B 的按值结构体实参传递（如 <c>AddSegment(RayHitData, RayHitData, ...)</c>）时，在各定义块末尾（所有块内帧存储之后、终结跳转之前）
    /// 直接求值为标量 <c>load.unknown</c> 或 <c>from_pointer&lt;T&gt;</c> 赋给新值局部，从而解除帧指针跨块 φ 逃逸并让栈槽干净提升为独立局部。
    /// </summary>
    internal static (SemanticMethod Method, int Split) SplitPhiFrameValueUses(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize)
    {
        if (method.Blocks.Count < 3)
        {
            return (method, 0);
        }

        var singleDefs = SemanticDefinitions.Collect(method);
        var assignsByLocal = new Dictionary<int, List<(int BlockId, int StmtIdx, SemanticExpression Rhs, Khymics.Decompiler.Evidence.EvidenceSet Ev)>>();
        var readSitesByLocal = new Dictionary<int, List<(int BlockId, int StmtIdx)>>();

        foreach (var blk in method.Blocks)
        {
            for (var si = 0; si < blk.Statements.Length; si++)
            {
                var st = blk.Statements[si];
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var rhs })
                {
                    (assignsByLocal.TryGetValue(tgt.Id, out var aList) ? aList : assignsByLocal[tgt.Id] = []).Add((blk.Id, si, rhs, st.Evidence));
                    foreach (var n in SemanticExpressionWalk.All(rhs))
                    {
                        if (n is SemanticExpression.Local rl)
                        {
                            (readSitesByLocal.TryGetValue(rl.Id, out var rList) ? rList : readSitesByLocal[rl.Id] = []).Add((blk.Id, si));
                        }
                    }
                }
                else
                {
                    foreach (var n in SemanticExpressionWalk.All(st))
                    {
                        if (n is SemanticExpression.Local rl)
                        {
                            (readSitesByLocal.TryGetValue(rl.Id, out var rList) ? rList : readSitesByLocal[rl.Id] = []).Add((blk.Id, si));
                        }
                    }
                }
            }
        }

        static SemanticExpression? UnwrapPhiLocalRef(SemanticExpression expr, out int locId)
        {
            var cur = expr;
            while (true)
            {
                if (cur is SemanticExpression.Unary { Operator: "cast" or "to_pointer" or "from_pointer" or "int_convert" or "uint_convert" or "sign_extend" or "zero_extend" or "truncate", Operand: var inner })
                {
                    cur = inner;
                    continue;
                }

                if (cur is SemanticExpression.AddressOf { Target: var aoInner })
                {
                    cur = aoInner;
                    continue;
                }

                break;
            }

            if (cur is SemanticExpression.Local l)
            {
                locId = l.Id;
                return expr;
            }

            locId = -1;
            return null;
        }

        static TypeConstraint? TryPrimitiveConstraint(TypeKey tk, Khymics.Decompiler.Evidence.EvidenceSet ev) =>
            tk is { Namespace: "System", Arguments.IsDefaultOrEmpty: true }
                ? tk.Name switch
                {
                    "Boolean" => new TypeConstraint.Integer(1, Signedness.Unsigned, ev),
                    "SByte" => new TypeConstraint.Integer(8, Signedness.Signed, ev),
                    "Byte" => new TypeConstraint.Integer(8, Signedness.Unsigned, ev),
                    "Int16" => new TypeConstraint.Integer(16, Signedness.Signed, ev),
                    "UInt16" or "Char" => new TypeConstraint.Integer(16, Signedness.Unsigned, ev),
                    "Int32" => new TypeConstraint.Integer(32, Signedness.Signed, ev),
                    "UInt32" => new TypeConstraint.Integer(32, Signedness.Unsigned, ev),
                    "Int64" => new TypeConstraint.Integer(64, Signedness.Signed, ev),
                    "UInt64" => new TypeConstraint.Integer(64, Signedness.Unsigned, ev),
                    "Single" => new TypeConstraint.Float(32, ev),
                    "Double" => new TypeConstraint.Float(64, ev),
                    _ => null
                }
                : null;

        var blocksById = method.Blocks.ToDictionary(b => b.Id);
        var nextLocalId = method.Blocks
            .SelectMany(b => b.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(l => l.Id)
            .DefaultIfEmpty(0)
            .Max() + 100;

        // Plan: localId -> (ValueLocal, IsLargeStructFromPointer, PrimByteWidth)
        var plans = new Dictionary<int, (SemanticExpression.Local ValLocal, bool IsStructFromPtr, int ByteWidth)>();
        var useRewrites = new Dictionary<(int BlockId, int StmtIdx, SemanticExpression OrigNode), SemanticExpression>(
            EqualityComparer<(int, int, SemanticExpression)>.Create(
                (a, b) => a.Item1 == b.Item1 && a.Item2 == b.Item2 && ReferenceEquals(a.Item3, b.Item3),
                x => HashCode.Combine(x.Item1, x.Item2, System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(x.Item3))));

        foreach (var blk in method.Blocks)
        {
            for (var si = 0; si < blk.Statements.Length; si++)
            {
                foreach (var expr in SemanticExpressionWalk.All(blk.Statements[si]))
                {
                    if (expr is not SemanticExpression.Call call)
                    {
                        continue;
                    }

                    // 1) Read-only primitive value-type receiver call (e.g. `Int32.ToString()`)
                    if (call.Receiver is { } recv
                        && call.Method is { DeclaringType: var declType, Name: not ".ctor" }
                        && TryPrimitiveConstraint(declType, call.Evidence) is { } primType
                        && UnifiedMemoryFacts.Width(primType, pointerSize) is > 0 and var primW
                        && UnwrapPhiLocalRef(recv, out var recvPhiId) is { } recvNode
                        && IsEligiblePhiFrameLocal(recvPhiId, blk.Id))
                    {
                        var valLoc = new SemanticExpression.Local(nextLocalId++, null, primType, call.Evidence);
                        plans[recvPhiId] = (valLoc, false, primW);
                        useRewrites[(blk.Id, si, recvNode)] = valLoc;
                    }

                    // 2) Indirect by-value >16B struct argument (`AddSegment(x1, x2, ...)`)
                    if (!call.ParameterTypes.IsDefaultOrEmpty)
                    {
                        var lim = Math.Min(call.Arguments.Length, call.ParameterTypes.Length);
                        for (var a = 0; a < lim; a++)
                        {
                            if (call.ParameterTypes[a] is TypeConstraint.ManagedValue { Type: var bvVt } bvConstraint
                                && !BitSliceAlgebra.IsPrimitiveSystemValueType(bvVt)
                                && lookup.UnboxedInstanceSize(bvVt, context) is > 16 and var bvBytes
                                && UnwrapPhiLocalRef(call.Arguments[a], out var argPhiId) is { } argNode
                                && IsEligiblePhiFrameLocal(argPhiId, blk.Id))
                            {
                                var valLoc = new SemanticExpression.Local(nextLocalId++, null, bvConstraint, call.Evidence);
                                plans[argPhiId] = (valLoc, true, bvBytes);
                                useRewrites[(blk.Id, si, argNode)] = valLoc;
                            }
                        }
                    }
                }
            }
        }

        bool IsEligiblePhiFrameLocal(int phiId, int useBlockId)
        {
            if (plans.ContainsKey(phiId)
                || !assignsByLocal.TryGetValue(phiId, out var defs)
                || defs.Count < 2
                || !readSitesByLocal.TryGetValue(phiId, out var reads)
                || reads.Count != 1)
            {
                return false;
            }

            var seenDefBlocks = new HashSet<int>();
            foreach (var (dBlkId, _, dRhs, _) in defs)
            {
                if (dBlkId == useBlockId || !seenDefBlocks.Add(dBlkId))
                {
                    return false;
                }

                var defBlk = blocksById[dBlkId];
                if (defBlk.Statements.IsDefaultOrEmpty
                    || defBlk.Statements[^1] is not (SemanticStatement.Branch or SemanticStatement.ConditionalBranch))
                {
                    return false;
                }

                if (!FrameAndByteIntervalLattice.TrySingleExprFrameOffset(dRhs, singleDefs, pointerSize, out _))
                {
                    return false;
                }
            }

            return true;
        }

        if (plans.Count == 0)
        {
            return (method, 0);
        }

        var dropDefsByBlock = new Dictionary<int, HashSet<int>>();
        var appendBeforeTermByBlock = new Dictionary<int, List<SemanticStatement>>();
        foreach (var (phiId, (valLoc, isStructFromPtr, byteW)) in plans)
        {
            foreach (var (dBlkId, dIdx, dRhs, dEv) in assignsByLocal[phiId])
            {
                (dropDefsByBlock.TryGetValue(dBlkId, out var dSet) ? dSet : dropDefsByBlock[dBlkId] = []).Add(dIdx);
                SemanticExpression loadVal = isStructFromPtr
                    ? new SemanticExpression.Unary("from_pointer", dRhs, valLoc.Type, dEv)
                    : new SemanticExpression.RuntimeIntrinsic("load.unknown", [dRhs], valLoc.Type, dEv) { AccessWidth = byteW };
                (appendBeforeTermByBlock.TryGetValue(dBlkId, out var aList) ? aList : appendBeforeTermByBlock[dBlkId] = [])
                    .Add(new SemanticStatement.Assign(valLoc, loadVal, dEv));
            }
        }

        var outBlocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var blk in method.Blocks)
        {
            var hasDrops = dropDefsByBlock.TryGetValue(blk.Id, out var dropSet);
            var hasAppends = appendBeforeTermByBlock.TryGetValue(blk.Id, out var appends);
            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length + (appends?.Count ?? 0));
            var blkChanged = hasDrops || hasAppends;

            for (var si = 0; si < blk.Statements.Length; si++)
            {
                if (hasDrops && dropSet!.Contains(si))
                {
                    continue;
                }

                if (hasAppends && si == blk.Statements.Length - 1)
                {
                    stmts.AddRange(appends!);
                }

                var curSt = blk.Statements[si];
                var curIdx = si;
                var nextSt = SemanticExpressionRewrite.Statement(curSt, e =>
                    useRewrites.TryGetValue((blk.Id, curIdx, e), out var rep) ? rep : e);
                if (!ReferenceEquals(nextSt, curSt))
                {
                    blkChanged = true;
                }

                stmts.Add(nextSt);
            }

            outBlocks.Add(blkChanged ? blk with { Statements = stmts.ToImmutable() } : blk);
        }

        return (SemanticReachability.WithBlocks(method, outBlocks), plans.Count);
    }
}
