using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static partial class JointAccessPathSolver
{
    /// <summary>
    /// 吸收支配前驱已验证数组非空（或支配定长分配 `new T[N]` 已证长度恒定、或宽向量写拆分为连续元素写）的冗余 <c>IndexOutOfRangeException</c> 分支。
    /// </summary>
    private static (SemanticMethod Method, int Folded) AbsorbDominatedArrayElementBoundsGuards(SemanticMethod method)
    {
        if (!method.Blocks.Any(b => b.Statements.Length > 0 && b.Statements[^1] is SemanticStatement.ConditionalBranch cb && cb.TrueBlock != cb.FalseBlock))
        {
            return (method, 0);
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var singleDefs = SemanticDefinitions.Collect(method);
        var byRef = SemanticDefinitions.ByRefArguments(method);
        SemanticCfg? lazyCfg = null;
        SemanticDominators? lazyDoms = null;

        static SemanticExpression Peel32Or64IntCasts(SemanticExpression e)
        {
            while (e is SemanticExpression.Unary
                {
                    Operator: "cast" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "truncate",
                    Type: TypeConstraint.Integer { Width: >= 32 },
                    Operand.Type: TypeConstraint.Integer { Width: >= 32 }
                } u)
            {
                e = u.Operand;
            }

            return e;
        }

        bool TryResolveArrayAnchor(SemanticExpression expr, SemanticBlock curBlock, int beforeIdx, out (int LocalId, FieldKey? StaticField) anchor)
        {
            anchor = (-1, null);
            var cur = expr;
            for (var d = 0; d < 3; d++)
            {
                if (cur is SemanticExpression.Field { IsStatic: true, Receiver: null, Key: var sfKey }
                    && ManagedArrayType.IsSingleDimensional(cur.Type))
                {
                    anchor = (-1, sfKey);
                    return true;
                }

                if (cur is SemanticExpression.Local arrL && !byRef.Contains(arrL.Id))
                {
                    if (singleDefs.TryGetValue(arrL.Id, out var def)
                        && def is SemanticExpression.Field { IsStatic: true, Receiver: null, Key: var defSfKey }
                        && ManagedArrayType.IsSingleDimensional(def.Type))
                    {
                        anchor = (-1, defSfKey);
                        return true;
                    }

                    for (var i = Math.Min(beforeIdx - 1, curBlock.Statements.Length - 1); i >= 0; i--)
                    {
                        var st = curBlock.Statements[i];
                        if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tl, Value: var rhs } && tl.Id == arrL.Id)
                        {
                            if (rhs is SemanticExpression.Field { IsStatic: true, Receiver: null, Key: var blkSfKey }
                                && ManagedArrayType.IsSingleDimensional(rhs.Type))
                            {
                                anchor = (-1, blkSfKey);
                                return true;
                            }

                            break;
                        }

                        if (SemanticExpressionWalk.All(st).Any(n => n is SemanticExpression.Call))
                        {
                            break;
                        }
                    }

                    if (ManagedArrayType.IsSingleDimensional(arrL.Type))
                    {
                        anchor = (arrL.Id, null);
                        return true;
                    }
                }

                break;
            }

            return false;
        }

        static bool SameAnchor((int LocalId, FieldKey? StaticField) a, (int LocalId, FieldKey? StaticField) b) =>
            a.LocalId >= 0 && a.LocalId == b.LocalId
            || a.StaticField is { } sfa && b.StaticField is { } sfb && FieldKey.TokenCompatibleEquals(sfa, sfb);

        bool TryExtractConstantNewArrayLength(SemanticExpression expr, out long length)
        {
            length = 0;
            var cur = expr;
            if (cur is SemanticExpression.Local l && !byRef.Contains(l.Id) && singleDefs.TryGetValue(l.Id, out var d))
            {
                cur = d;
            }

            return cur is SemanticExpression.NewArray { ExtraLengths.IsDefaultOrEmpty: true, Length: var lenExpr }
                && SemanticConstants.TryInt64(lenExpr, out var c)
                && c is >= 0 and <= int.MaxValue
                && (length = c) >= 0;
        }

        Dictionary<string, List<(FieldKey Key, int BlockId, int StmtIdx, long Len)>>? lazyStaticAllocs = null;
        Dictionary<int, (int FirstIdx, int LastIdx)>? lazyGeneralClobberSpan = null;
        Dictionary<string, List<(FieldKey Key, int BlockId, int StmtIdx)>>? lazyStaticWrites = null;
        Dictionary<(int AllocBlkId, int AllocIdx, string FieldName), HashSet<int>>? lazyPoisonedCache = null;

        void EnsureStaticArraySummary()
        {
            if (lazyStaticAllocs is not null)
            {
                return;
            }

            lazyStaticAllocs = new(StringComparer.Ordinal);
            lazyGeneralClobberSpan = new(method.Blocks.Count);
            lazyStaticWrites = new(StringComparer.Ordinal);
            lazyPoisonedCache = [];

            foreach (var b in method.Blocks)
            {
                var firstGen = int.MaxValue;
                var lastGen = -1;
                for (var si = 0; si < b.Statements.Length; si++)
                {
                    var st = b.Statements[si];
                    if (st is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Field { IsStatic: true, Receiver: null, Key: var k },
                            Value: var rhs
                        })
                    {
                        if (!lazyStaticWrites.TryGetValue(k.Name, out var wList))
                        {
                            lazyStaticWrites[k.Name] = wList = [];
                        }

                        wList.Add((k, b.Id, si));
                        if (TryExtractConstantNewArrayLength(rhs, out var foundLen))
                        {
                            if (!lazyStaticAllocs.TryGetValue(k.Name, out var aList))
                            {
                                lazyStaticAllocs[k.Name] = aList = [];
                            }

                            aList.Add((k, b.Id, si, foundLen));
                        }
                    }

                    var genClobber = st is SemanticStatement.StoreIntrinsic;
                    if (!genClobber)
                    {
                        foreach (var node in SemanticExpressionWalk.All(st))
                        {
                            if (node is SemanticExpression.Call
                                || node is SemanticExpression.RuntimeIntrinsic ri && ri.Name.StartsWith("call.", StringComparison.Ordinal))
                            {
                                genClobber = true;
                                break;
                            }
                        }
                    }

                    if (genClobber)
                    {
                        if (si < firstGen) firstGen = si;
                        lastGen = si;
                    }
                }

                if (lastGen >= 0)
                {
                    lazyGeneralClobberSpan[b.Id] = (firstGen, lastGen);
                }
            }
        }

        bool RangeClobbersStaticArray(int blkId, int startInclusive, int endExclusive, FieldKey targetKey)
        {
            if (startInclusive >= endExclusive)
            {
                return false;
            }

            if (lazyGeneralClobberSpan!.TryGetValue(blkId, out var span)
                && span.LastIdx >= startInclusive
                && span.FirstIdx < endExclusive)
            {
                if ((startInclusive <= span.FirstIdx && span.FirstIdx < endExclusive)
                    || (startInclusive <= span.LastIdx && span.LastIdx < endExclusive))
                {
                    return true;
                }

                // Verify exact hit inside [startInclusive, endExclusive) if block has multiple statements
                var b = blocks[blkId];
                for (var i = Math.Max(startInclusive, span.FirstIdx); i <= Math.Min(endExclusive - 1, span.LastIdx); i++)
                {
                    var st = b.Statements[i];
                    if (st is SemanticStatement.StoreIntrinsic)
                    {
                        return true;
                    }

                    foreach (var node in SemanticExpressionWalk.All(st))
                    {
                        if (node is SemanticExpression.Call
                            || node is SemanticExpression.RuntimeIntrinsic ri && ri.Name.StartsWith("call.", StringComparison.Ordinal))
                        {
                            return true;
                        }
                    }
                }
            }

            if (lazyStaticWrites!.TryGetValue(targetKey.Name, out var writes))
            {
                for (var w = 0; w < writes.Count; w++)
                {
                    var item = writes[w];
                    if (item.BlockId == blkId
                        && item.StmtIdx >= startInclusive
                        && item.StmtIdx < endExclusive
                        && FieldKey.TokenCompatibleEquals(item.Key, targetKey))
                    {
                        return true;
                    }
                }
            }

            return false;
        }

        bool TryProveDominatedConstantArrayLength((int LocalId, FieldKey? StaticField) anchor, SemanticBlock guard, out long allocLen)
        {
            allocLen = 0;
            if (anchor.LocalId >= 0)
            {
                return singleDefs.TryGetValue(anchor.LocalId, out var def)
                    && TryExtractConstantNewArrayLength(def, out allocLen);
            }

            if (anchor.StaticField is not { } sfKey)
            {
                return false;
            }

            var cfg = lazyCfg ??= SemanticCfg.Build(method);
            if (cfg.HasUnresolvedIndirectBranch)
            {
                return false;
            }

            EnsureStaticArraySummary();
            if (!lazyStaticAllocs!.TryGetValue(sfKey.Name, out var candidates))
            {
                return false;
            }

            var doms = lazyDoms ??= SemanticDominators.Compute(method);
            (int BlockId, int StmtIdx, long Len)? bestAlloc = null;

            for (var i = 0; i < candidates.Count; i++)
            {
                var cand = candidates[i];
                if (!FieldKey.TokenCompatibleEquals(cand.Key, sfKey)
                    || !doms.Dominates(cand.BlockId, guard.Id)
                    || (cand.BlockId == guard.Id && cand.StmtIdx >= guard.Statements.Length - 1))
                {
                    continue;
                }

                if (bestAlloc is null
                    || doms.Dominates(bestAlloc.Value.BlockId, cand.BlockId)
                    && (bestAlloc.Value.BlockId != cand.BlockId || cand.StmtIdx > bestAlloc.Value.StmtIdx))
                {
                    bestAlloc = (cand.BlockId, cand.StmtIdx, cand.Len);
                }
            }

            if (bestAlloc is not var (allocBlkId, allocIdx, provenLen))
            {
                return false;
            }

            if (allocBlkId == guard.Id)
            {
                if (RangeClobbersStaticArray(guard.Id, allocIdx + 1, guard.Statements.Length - 1, sfKey))
                {
                    return false;
                }

                allocLen = provenLen;
                return true;
            }

            if (!guard.ExceptionSuccessors.IsDefaultOrEmpty
                || cfg.PredecessorsOf(guard.Id).IsDefaultOrEmpty
                || RangeClobbersStaticArray(guard.Id, 0, guard.Statements.Length - 1, sfKey))
            {
                return false;
            }

            var cacheKey = (allocBlkId, allocIdx, $"{sfKey.DeclaringType.FullName}.{sfKey.Name}");
            if (!lazyPoisonedCache!.TryGetValue(cacheKey, out var poisoned))
            {
                poisoned = [];
                var queue = new Queue<int>();
                var allocBlk = blocks[allocBlkId];
                var allocExitClean = allocBlk.ExceptionSuccessors.IsDefaultOrEmpty
                    && !RangeClobbersStaticArray(allocBlkId, allocIdx + 1, allocBlk.Statements.Length, sfKey);
                if (!allocExitClean)
                {
                    poisoned.Add(allocBlkId);
                    foreach (var succ in cfg.SuccessorsOf(allocBlkId))
                    {
                        if (succ != allocBlkId && doms.Dominates(allocBlkId, succ) && poisoned.Add(succ))
                        {
                            queue.Enqueue(succ);
                        }
                    }
                }

                foreach (var b in method.Blocks)
                {
                    if (b.Id == allocBlkId)
                    {
                        continue;
                    }

                    if (!doms.Dominates(allocBlkId, b.Id))
                    {
                        foreach (var succ in cfg.SuccessorsOf(b.Id))
                        {
                            if (succ != allocBlkId && doms.Dominates(allocBlkId, succ) && poisoned.Add(succ))
                            {
                                queue.Enqueue(succ);
                            }
                        }

                        continue;
                    }

                    if (!b.ExceptionSuccessors.IsDefaultOrEmpty
                        || cfg.PredecessorsOf(b.Id).IsDefaultOrEmpty
                        || RangeClobbersStaticArray(b.Id, 0, b.Statements.Length, sfKey))
                    {
                        if (poisoned.Add(b.Id))
                        {
                            queue.Enqueue(b.Id);
                        }
                    }
                }

                while (queue.TryDequeue(out var badId))
                {
                    foreach (var succ in cfg.SuccessorsOf(badId))
                    {
                        if (succ != allocBlkId && doms.Dominates(allocBlkId, succ) && poisoned.Add(succ))
                        {
                            queue.Enqueue(succ);
                        }
                    }
                }

                lazyPoisonedCache[cacheKey] = poisoned;
            }

            foreach (var p in cfg.PredecessorsOf(guard.Id))
            {
                if (!blocks.ContainsKey(p) || !doms.Dominates(allocBlkId, p) || poisoned.Contains(p))
                {
                    return false;
                }
            }

            allocLen = provenLen;
            return true;
        }

        bool TryMatchArrayLengthExpr(
            SemanticExpression side,
            SemanticBlock guard,
            out (int LocalId, FieldKey? StaticField) anchor,
            out long maskBits)
        {
            anchor = (-1, null);
            maskBits = -1L;
            var p = Peel32Or64IntCasts(side);
            if (p is SemanticExpression.Binary { Operator: "&" or "and", Left: var ml, Right: var mr })
            {
                if (SemanticConstants.TryInt64(mr, out var mc))
                {
                    maskBits = mc;
                    p = Peel32Or64IntCasts(ml);
                }
                else if (SemanticConstants.TryInt64(ml, out var mlc))
                {
                    maskBits = mlc;
                    p = Peel32Or64IntCasts(mr);
                }
            }

            if (p is SemanticExpression.Local lenLoc && !byRef.Contains(lenLoc.Id) && singleDefs.TryGetValue(lenLoc.Id, out var lenDef))
            {
                p = Peel32Or64IntCasts(lenDef);
            }

            if (p is SemanticExpression.Field { IsStatic: false, Key.Name: "Length", Receiver: { } recv }
                && TryResolveArrayAnchor(recv, guard, guard.Statements.Length - 1, out anchor))
            {
                return true;
            }

            if (p is SemanticExpression.Call
                {
                    Method: { DeclaringType: { Namespace: "System", Name: "Array" }, Name: "get_Length" },
                    Receiver: { } cRecv,
                    Arguments.IsEmpty: true
                }
                && TryResolveArrayAnchor(cRecv, guard, guard.Statements.Length - 1, out anchor))
            {
                return true;
            }

            return false;
        }

        bool TryCanonicalAffineIndex(SemanticExpression idxExpr, out (int BaseLocalId, long Delta) key)
        {
            key = default;
            var cur = Peel32Or64IntCasts(idxExpr);
            if (SemanticConstants.TryInt64(cur, out var pureConst) && pureConst is >= 0 and <= int.MaxValue)
            {
                key = (-1, pureConst);
                return true;
            }

            long acc = 0;
            for (var depth = 0; depth < 4; depth++)
            {
                if (cur is SemanticExpression.Local loc && !byRef.Contains(loc.Id))
                {
                    if (singleDefs.TryGetValue(loc.Id, out var def))
                    {
                        var peeledDef = Peel32Or64IntCasts(def);
                        if (SemanticConstants.TryInt64(peeledDef, out var defConst) && defConst + acc is >= 0 and <= int.MaxValue)
                        {
                            key = (-1, defConst + acc);
                            return true;
                        }

                        if (peeledDef is SemanticExpression.Binary { Operator: "+" or "-", Left: var dl, Right: var dr } dBin)
                        {
                            if (SemanticConstants.TryInt64(dr, out var drc) && Math.Abs(drc) <= 1024)
                            {
                                acc += dBin.Operator == "-" ? -drc : drc;
                                cur = Peel32Or64IntCasts(dl);
                                continue;
                            }

                            if (dBin.Operator == "+" && SemanticConstants.TryInt64(dl, out var dlc) && Math.Abs(dlc) <= 1024)
                            {
                                acc += dlc;
                                cur = Peel32Or64IntCasts(dr);
                                continue;
                            }
                        }
                    }

                    key = (loc.Id, acc);
                    return true;
                }

                if (cur is SemanticExpression.Binary { Operator: "+" or "-", Left: var bl, Right: var br } bin)
                {
                    if (SemanticConstants.TryInt64(br, out var rc) && Math.Abs(rc) <= 1024)
                    {
                        acc += bin.Operator == "-" ? -rc : rc;
                        cur = Peel32Or64IntCasts(bl);
                        continue;
                    }

                    if (bin.Operator == "+" && SemanticConstants.TryInt64(bl, out var lc) && Math.Abs(lc) <= 1024)
                    {
                        acc += lc;
                        cur = Peel32Or64IntCasts(br);
                        continue;
                    }
                }

                break;
            }

            return false;
        }

        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var guard in method.Blocks)
        {
            if (guard.Statements.Length < 1
                || guard.Statements[^1] is not SemanticStatement.ConditionalBranch branch
                || branch.TrueBlock == branch.FalseBlock)
            {
                continue;
            }

            var cond = branch.Condition;
            var inverted = false;
            while (cond is SemanticExpression.Unary { Operator: "!" or "not" or "logical_not", Operand: var negOp })
            {
                inverted = !inverted;
                cond = negOp;
            }

            if (cond is not SemanticExpression.Binary
                {
                    Operator: (">=" or "<" or "<=" or ">" or ">=u" or "<u" or "<=u" or ">u" or "==" or "!=") and var rawOp,
                    Left: var cmpL,
                    Right: var cmpR
                })
            {
                continue;
            }

            var hasLeftArr = TryMatchArrayLengthExpr(cmpL, guard, out var leftAnchor, out var leftMask);
            var hasRightArr = TryMatchArrayLengthExpr(cmpR, guard, out var rightAnchor, out var rightMask);
            if (hasLeftArr == hasRightArr)
            {
                continue;
            }

            var arrAnchor = hasLeftArr ? leftAnchor : rightAnchor;
            var lenMask = hasLeftArr ? leftMask : rightMask;
            var idxSide = hasLeftArr ? cmpR : cmpL;

            // 1) 若数组引用已被支配的 `new T[N]` 证明具有编译期恒定长度 `N`，直接求值常量长度比较分支！
            if (SemanticConstants.TryInt64(Peel32Or64IntCasts(idxSide), out var constBound)
                && constBound is >= 0 and <= int.MaxValue
                && TryProveDominatedConstantArrayLength(arrAnchor, guard, out var provenAllocLen))
            {
                var maskedLen = provenAllocLen & lenMask;
                var (a, b) = hasLeftArr ? (maskedLen, constBound) : (constBound, maskedLen);
                var opTrim = rawOp.TrimEnd('u');
                var useUnsigned = rawOp.EndsWith('u')
                    || cmpL.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                    || cmpR.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned };
                bool? constTruth = useUnsigned
                    ? opTrim switch
                    {
                        "<" => (ulong)a < (ulong)b,
                        "<=" => (ulong)a <= (ulong)b,
                        ">" => (ulong)a > (ulong)b,
                        ">=" => (ulong)a >= (ulong)b,
                        "==" => a == b,
                        "!=" => a != b,
                        _ => null
                    }
                    : opTrim switch
                    {
                        "<" => a < b,
                        "<=" => a <= b,
                        ">" => a > b,
                        ">=" => a >= b,
                        "==" => a == b,
                        "!=" => a != b,
                        _ => null
                    };
                if (constTruth is { } evalTruth)
                {
                    if (inverted)
                    {
                        evalTruth = !evalTruth;
                    }

                    var takenBlockId = evalTruth ? branch.TrueBlock : branch.FalseBlock;
                    rewritten[guard.Id] = guard with
                    {
                        Statements = guard.Statements.SetItem(
                            guard.Statements.Length - 1,
                            new SemanticStatement.Branch(takenBlockId, branch.Evidence))
                    };
                    folded++;
                    continue;
                }
            }

            if (guard.Statements.Length < 2 || lenMask != -1L)
            {
                continue;
            }

            // 收集 `guard` 块在条件分支之前已无条件求值（且此后在 `guard` 中未再改写基局部或数组引用）的同数组下标集合
            var checkedInGuard = new HashSet<(int BaseLocalId, long Delta)>();
            for (var gi = 0; gi < guard.Statements.Length - 1; gi++)
            {
                var gStmt = guard.Statements[gi];
                foreach (var node in SemanticExpressionWalk.All(gStmt))
                {
                    if (node is SemanticExpression.ArrayElement { Array: var gArr, Index: var gIdx, Second: null, ExtraIndices.IsDefaultOrEmpty: true }
                        && TryResolveArrayAnchor(gArr, guard, gi, out var gAnchor)
                        && SameAnchor(gAnchor, arrAnchor)
                        && TryCanonicalAffineIndex(gIdx, out var gKey))
                    {
                        checkedInGuard.Add(gKey);
                    }
                }

                if (gStmt is SemanticStatement.Assign { Target: SemanticExpression.Local gTgt })
                {
                    if (arrAnchor.LocalId >= 0 && gTgt.Id == arrAnchor.LocalId)
                    {
                        checkedInGuard.Clear();
                    }
                    else
                    {
                        checkedInGuard.RemoveWhere(k => k.BaseLocalId == gTgt.Id);
                    }
                }
                else if (arrAnchor.StaticField is { } sfKey
                    && (gStmt is SemanticStatement.StoreIntrinsic
                        || (gStmt is SemanticStatement.Assign { Target: SemanticExpression.Field { IsStatic: true, Key: var wk } }
                            && FieldKey.TokenCompatibleEquals(wk, sfKey))
                        || SemanticExpressionWalk.All(gStmt).Any(n => n is SemanticExpression.Call)))
                {
                    checkedInGuard.Clear();
                }
            }

            if (checkedInGuard.Count == 0)
            {
                continue;
            }

            var normOp = rawOp.TrimEnd('u');
            if (hasLeftArr)
            {
                normOp = normOp switch { ">" => "<", "<" => ">", ">=" => "<=", "<=" => ">=", _ => normOp };
            }

            var isUnsignedCmp = rawOp.EndsWith('u')
                || cmpL.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                || cmpR.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned };

            bool inRangeWhenCondTrue;
            if (normOp is "==" or "!="
                && SemanticConstants.TryInt64(Peel32Or64IntCasts(idxSide), out var eqIdx)
                && eqIdx is >= 1 and <= int.MaxValue
                && checkedInGuard.Contains((-1, eqIdx - 1)))
            {
                inRangeWhenCondTrue = normOp == "!=";
            }
            else if (isUnsignedCmp && normOp is "<" or ">=")
            {
                inRangeWhenCondTrue = normOp == "<";
            }
            else if (isUnsignedCmp && normOp is "<=" or ">"
                && SemanticConstants.TryInt64(Peel32Or64IntCasts(idxSide), out var adjIdx)
                && adjIdx is >= 1 and <= int.MaxValue)
            {
                inRangeWhenCondTrue = normOp == "<=";
                idxSide = new SemanticExpression.Constant(adjIdx - 1, idxSide.Type, idxSide.Evidence);
            }
            else
            {
                continue;
            }

            if (inverted)
            {
                inRangeWhenCondTrue = !inRangeWhenCondTrue;
            }

            var okBlockId = inRangeWhenCondTrue ? branch.TrueBlock : branch.FalseBlock;
            var failBlockId = inRangeWhenCondTrue ? branch.FalseBlock : branch.TrueBlock;

            if (!TryCanonicalAffineIndex(idxSide, out var targetIdxKey)
                || !blocks.TryGetValue(okBlockId, out var okBlock)
                || !ExceptionPathFacts.TryProtectedThrow(failBlockId, blocks, "IndexOutOfRangeException", out var throwRegion, out _)
                || !ExceptionPathFacts.SameHandlers(guard, throwRegion, blocks)
                || !ExceptionPathFacts.SameHandlers(guard, okBlock, blocks))
            {
                continue;
            }

            // 在 `okBlock` 中顺序扫描：允许跳过纯寄存器运算、已在 `guard` 中验证过下标的同数组读取、以及无异常处理器下宽向量拆分出的前导标量元素写！
            var proved = false;
            var aborted = false;

            bool InspectExpr(SemanticExpression expr, int stmtIdx)
            {
                switch (expr)
                {
                    case SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant:
                        return true;
                    case SemanticExpression.Field { IsStatic: true, Receiver: null, Key: var sfk }
                        when arrAnchor.StaticField is { } asf && FieldKey.TokenCompatibleEquals(sfk, asf):
                        return true;
                    case SemanticExpression.ArrayElement { Array: var aeArr, Index: var aeIdx, Second: null, ExtraIndices.IsDefaultOrEmpty: true }:
                        if (!InspectExpr(aeIdx, stmtIdx)
                            || !TryResolveArrayAnchor(aeArr, okBlock, stmtIdx, out var aeAnchor)
                            || !SameAnchor(aeAnchor, arrAnchor)
                            || !TryCanonicalAffineIndex(aeIdx, out var aeKey))
                        {
                            aborted = true;
                            return false;
                        }

                        if (aeKey == targetIdxKey)
                        {
                            proved = true;
                            return true;
                        }

                        if (checkedInGuard.Contains(aeKey))
                        {
                            return true;
                        }

                        aborted = true;
                        return false;
                    case SemanticExpression.Field { IsStatic: false, Receiver: { } fRecv }
                        when fRecv.Type is TypeConstraint.ManagedValue || fRecv is SemanticExpression.ArrayElement:
                        return InspectExpr(fRecv, stmtIdx);
                    case SemanticExpression.Unary
                    {
                        Operator: not ("unbox" or "unbox_any" or "checked_cast" or "*" or "deref"),
                        Operand: var uOp
                    }:
                        return InspectExpr(uOp, stmtIdx);
                    case SemanticExpression.Binary
                    {
                        Operator: not ("/" or "%" or "/u" or "%u" or "sdiv" or "srem" or "div.un" or "rem.un" or "&&" or "||" or "??"),
                        Left: var bL,
                        Right: var bR
                    }:
                        return InspectExpr(bL, stmtIdx) && (proved || InspectExpr(bR, stmtIdx));
                    case SemanticExpression.Call { Method: { DeclaringType.Name: "Unsafe", Name: "As" }, Arguments: [var asArg] }:
                        return InspectExpr(asArg, stmtIdx);
                    case SemanticExpression.AddressOf { Target: var aoTgt }:
                        return InspectExpr(aoTgt, stmtIdx);
                    default:
                        aborted = true;
                        return false;
                }
            }

            for (var oi = 0; oi < okBlock.Statements.Length; oi++)
            {
                if (proved || aborted)
                {
                    break;
                }

                var okStmt = okBlock.Statements[oi];
                if (okStmt is SemanticStatement.Assign { Target: SemanticExpression.Local okTgt, Value: var okRhs }
                    && okTgt.Type is not TypeConstraint.ManagedByRef
                    && okBlock.ExceptionSuccessors.IsDefaultOrEmpty)
                {
                    if (!InspectExpr(okRhs, oi))
                    {
                        break;
                    }

                    if (proved)
                    {
                        break;
                    }

                    if ((arrAnchor.LocalId >= 0 && okTgt.Id == arrAnchor.LocalId) || okTgt.Id == targetIdxKey.BaseLocalId)
                    {
                        break;
                    }

                    checkedInGuard.RemoveWhere(k => k.BaseLocalId == okTgt.Id);
                    continue;
                }

                if (okStmt is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.ArrayElement { Array: var wArr, Index: var wIdx, Second: null, ExtraIndices.IsDefaultOrEmpty: true },
                        Value: var wRhs
                    }
                    && guard.ExceptionSuccessors.IsDefaultOrEmpty
                    && okBlock.ExceptionSuccessors.IsDefaultOrEmpty
                    && TryResolveArrayAnchor(wArr, okBlock, oi, out var wAnchor)
                    && SameAnchor(wAnchor, arrAnchor)
                    && ManagedArrayType.TryElement(wArr.Type, out var wElemType)
                    && wElemType is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.ManagedValue or TypeConstraint.Enum
                    && InspectExpr(wIdx, oi)
                    && InspectExpr(wRhs, oi)
                    && TryCanonicalAffineIndex(wIdx, out var wKey))
                {
                    if (wKey == targetIdxKey)
                    {
                        proved = true;
                        break;
                    }

                    if (checkedInGuard.Contains(wKey)
                        || (targetIdxKey.BaseLocalId == -1 && wKey.BaseLocalId == -1 && wKey.Delta >= 0 && wKey.Delta < targetIdxKey.Delta))
                    {
                        checkedInGuard.Add(wKey);
                        continue;
                    }
                }

                break;
            }

            if (proved && !aborted)
            {
                rewritten[guard.Id] = guard with
                {
                    Statements = guard.Statements.SetItem(
                        guard.Statements.Length - 1,
                        new SemanticStatement.Branch(okBlockId, branch.Evidence))
                };
                folded++;
            }
        }

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    /// <summary>
    /// 旋转循环 φ 回边下一值计数器归并（Domain 1 LFTR / Loop-Rotation 正规化）：
    /// 当自然循环内头块预计算单定义 <c>next = counter + step</c>，尾测块 <c>B_test</c> 以 <c>if (bound op next) goto B_latch else goto B_exit</c>
    /// 跳往唯一前驱纯步进回边块 <c>B_latch: counter = counter + step; goto Header</c>，且 <c>counter</c> 与 <c>next</c> 在循环出口 <c>B_exit</c> 不可达任何读取时，
    /// 将循环体中的 <c>next</c> 还原为 <c>counter + step</c>，并把 <c>counter = counter + step</c> 收入 <c>B_test</c> 比较之前（比较条件同步改读更新后的 <c>counter</c>），
    /// 使单出口旋转循环直接恢复为规范 <c>do-while</c> / <c>for (int j = 0; j &lt; n; j++)</c> 归纳形态。
    /// </summary>
    private static (SemanticMethod Method, int Folded) NormalizeRotatedLatchCounterCopies(SemanticMethod method)
    {
        if (!MayContainCfgCycle(method))
        {
            return (method, 0);
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var doms = SemanticDominators.Compute(method);
        var loops = UnifiedMemoryFacts.NaturalLoops(blocks, doms);
        if (loops.Count == 0)
        {
            return (method, 0);
        }

        var cfg = SemanticCfg.Build(method);
        var singleDefs = SemanticDefinitions.Collect(method);
        var byRef = SemanticDefinitions.ByRefArguments(method);
        var assignsByLocal = CollectAssignStatementsByLocal(method);

        bool IsLocalReadOutsideLoopFrom(int startBlockId, HashSet<int> loopBody, int localA, int localB)
        {
            var seen = new HashSet<int>();
            var stack = new Stack<int>();
            stack.Push(startBlockId);
            while (stack.TryPop(out var bid))
            {
                if (!seen.Add(bid) || loopBody.Contains(bid) || !blocks.TryGetValue(bid, out var b))
                {
                    continue;
                }

                foreach (var st in b.Statements)
                {
                    foreach (var n in SemanticExpressionWalk.Evaluated(st))
                    {
                        if (n is SemanticExpression.Local l && (l.Id == localA || l.Id == localB))
                        {
                            return true;
                        }
                    }
                }

                foreach (var succ in SemanticReachability.Successors(b))
                {
                    stack.Push(succ);
                }
            }

            return false;
        }

        foreach (var lp in loops.OrderBy(l => l.Body.Count))
        {
            if (lp.Latches.Length != 1)
            {
                continue;
            }

            var latchId = lp.Latches[0];
            if (!blocks.TryGetValue(latchId, out var latchBlk)
                || !latchBlk.ExceptionSuccessors.IsDefaultOrEmpty
                || cfg.PredecessorsOf(latchId) is not [var testBlkId]
                || !lp.Body.Contains(testBlkId)
                || !blocks.TryGetValue(testBlkId, out var testBlk)
                || !testBlk.ExceptionSuccessors.IsDefaultOrEmpty
                || testBlk.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch testBr
                || (testBr.TrueBlock != latchId && testBr.FalseBlock != latchId))
            {
                continue;
            }

            var exitBlkId = testBr.TrueBlock == latchId ? testBr.FalseBlock : testBr.TrueBlock;
            if (lp.Body.Contains(exitBlkId))
            {
                continue;
            }

            if (latchBlk.Statements is not
                [
                    SemanticStatement.Assign { Target: SemanticExpression.Local counterLoc, Value: var latchRhs } latchAssign,
                    SemanticStatement.Branch { TargetBlock: var hdrTarget }
                ]
                || hdrTarget != lp.Header
                || byRef.Contains(counterLoc.Id)
                || counterLoc.Type is not TypeConstraint.Integer { Width: 32 or 64 })
            {
                continue;
            }

            var counterId = counterLoc.Id;
            if (!assignsByLocal.TryGetValue(counterId, out var counterAssigns)
                || counterAssigns.Count != 2
                || counterAssigns.Count(a => lp.Body.Contains(a.BlockId)) != 1)
            {
                continue;
            }

            if (!TryDecomposeIntCounterStep(latchRhs, counterId, singleDefs, out var stepVal) || stepVal == 0)
            {
                continue;
            }

            // 在 `testBr.Condition` 中查找唯一的单定义预步进局部 `nextId = counter + stepVal`
            int? matchedNextId = null;
            (int DefBlockId, int DefStmtIdx)? nextDefSite = null;
            foreach (var cNode in SemanticExpressionWalk.All(testBr.Condition))
            {
                if (cNode is not SemanticExpression.Local candNext
                    || candNext.Id == counterId
                    || byRef.Contains(candNext.Id)
                    || !singleDefs.TryGetValue(candNext.Id, out var nextRhs)
                    || !assignsByLocal.TryGetValue(candNext.Id, out var nextSites)
                    || nextSites is not [var singleSite]
                    || !lp.Body.Contains(singleSite.BlockId)
                    || !doms.Dominates(singleSite.BlockId, testBlkId)
                    || !TryDecomposeIntCounterStep(nextRhs, counterId, singleDefs, out var nextStep)
                    || nextStep != stepVal)
                {
                    continue;
                }

                matchedNextId = candNext.Id;
                nextDefSite = (singleSite.BlockId, singleSite.StmtIndex);
                break;
            }

            if (matchedNextId is not { } nextId || nextDefSite is not { } defSite)
            {
                continue;
            }

            // 条件中除 `nextId` 外不可再直接引用 `counterId`，且出口分支不可读取 `counterId` 或 `nextId`
            if (SemanticExpressionWalk.All(testBr.Condition).Any(n => n is SemanticExpression.Local l && l.Id == counterId)
                || IsLocalReadOutsideLoopFrom(exitBlkId, lp.Body, counterId, nextId)
                || method.Blocks.Any(b => !lp.Body.Contains(b.Id)
                    && b.Statements.SelectMany(SemanticExpressionWalk.Evaluated).Any(n => n is SemanticExpression.Local l && l.Id == nextId)))
            {
                continue;
            }

            SemanticExpression MakeStepExpr(EvidenceSet ev) =>
                new SemanticExpression.Binary(
                    stepVal >= 0 ? "+" : "-",
                    counterLoc,
                    new SemanticExpression.Constant(
                        counterLoc.Type is TypeConstraint.Integer { Width: 32 } ? (object)(int)Math.Abs(stepVal) : Math.Abs(stepVal),
                        counterLoc.Type,
                        ev),
                    counterLoc.Type,
                    ev);

            var rewritten = new Dictionary<int, SemanticBlock>();
            foreach (var bId in lp.Body)
            {
                if (bId == latchId || !blocks.TryGetValue(bId, out var bodyBlk))
                {
                    continue;
                }

                var builder = ImmutableArray.CreateBuilder<SemanticStatement>(bodyBlk.Statements.Length + 1);
                var blkChanged = false;
                for (var si = 0; si < bodyBlk.Statements.Length; si++)
                {
                    if (bId == defSite.DefBlockId && si == defSite.DefStmtIdx)
                    {
                        blkChanged = true;
                        continue;
                    }

                    if (bId == testBlkId && si == bodyBlk.Statements.Length - 1)
                    {
                        var stepAssignStmt = new SemanticStatement.Assign(counterLoc, MakeStepExpr(latchAssign.Evidence), latchAssign.Evidence);
                        var updatedCond = SemanticExpressionRewrite.Expression(testBr.Condition, e =>
                            e is SemanticExpression.Local l && l.Id == nextId
                                ? counterLoc with { Type = l.Type }
                                : e);
                        var updatedBr = new SemanticStatement.ConditionalBranch(
                            updatedCond,
                            testBr.TrueBlock == latchId ? lp.Header : testBr.TrueBlock,
                            testBr.FalseBlock == latchId ? lp.Header : testBr.FalseBlock,
                            testBr.Evidence);
                        builder.Add(stepAssignStmt);
                        builder.Add(updatedBr);
                        blkChanged = true;
                        continue;
                    }

                    var orig = bodyBlk.Statements[si];
                    var mapped = SemanticExpressionRewrite.Statement(orig, e =>
                        e is SemanticExpression.Local l && l.Id == nextId
                            ? MakeStepExpr(l.Evidence)
                            : e);
                    if (!ReferenceEquals(mapped, orig))
                    {
                        blkChanged = true;
                    }

                    builder.Add(mapped);
                }

                if (blkChanged)
                {
                    rewritten[bId] = bodyBlk with { Statements = builder.ToImmutable() };
                }
            }

            if (rewritten.Count > 0)
            {
                return (SemanticReachability.KeepReachable(method, rewritten), 1);
            }
        }

        return (method, 0);
    }

    private static (SemanticMethod Method, int Folded) CanonicalizeShiftedArrayElements(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        int pointerSize)
    {
        var singleDefs = SemanticDefinitions.Collect(method);
        var context = method.Method.DeclaringType;
        var folded = 0;

        // Phi-joined shifted array base local (`B1: p = ptr.add(arr1, i1 << sh); B2: p = ptr.add(arr2, i2 << sh); Join: p[0]` -> `B1: e = arr1[i1]; B2: e = arr2[i2]; Join: e`)
        var assignsByLocal = AccessPathFacts.CollectAssignmentsByLocal(method);
        var arrayZeroReads = new Dictionary<int, TypeConstraint>();
        var nonArrayZeroReads = new HashSet<int>();
        foreach (var b in method.Blocks)
        {
            foreach (var s in b.Statements)
            {
                var roots = s is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var rv } ? [rv] : SemanticExpressionWalk.Roots(s);
                foreach (var r in roots)
                {
                    ScanPhiArrayUses(r, arrayZeroReads, nonArrayZeroReads);
                }
            }
        }

        static void ScanPhiArrayUses(SemanticExpression e, Dictionary<int, TypeConstraint> zeroReads, HashSet<int> badReads)
        {
            if (e is SemanticExpression.ArrayElement
                {
                    Array: SemanticExpression.Local arrLoc,
                    Index: var idx,
                    Second: null,
                    ExtraIndices.IsDefaultOrEmpty: true
                } ae
                && SemanticConstants.TryInt64(idx, out var z) && z == 0)
            {
                zeroReads.TryAdd(arrLoc.Id, ae.Type);
                return;
            }

            if (e is SemanticExpression.Local plainLoc)
            {
                badReads.Add(plainLoc.Id);
                return;
            }

            foreach (var ch in SemanticExpressionWalk.Children(e))
            {
                ScanPhiArrayUses(ch, zeroReads, badReads);
            }
        }

        Dictionary<int, (SemanticExpression.Local FreshElem, Dictionary<(int BlockId, int StmtIdx), (SemanticExpression Arr, SemanticExpression Idx)> DefSites)>? phiPromotions = null;
        var nextFreshId = NextFreshLocalId(method);
        foreach (var (phiId, elemType) in arrayZeroReads)
        {
            if (singleDefs.ContainsKey(phiId)
                || nonArrayZeroReads.Contains(phiId)
                || !assignsByLocal.TryGetValue(phiId, out var phiDefs)
                || phiDefs.Count < 2)
            {
                continue;
            }

            var siteMap = new Dictionary<(int BlockId, int StmtIdx), (SemanticExpression Arr, SemanticExpression Idx)>();
            var allOk = true;
            foreach (var blk in method.Blocks)
            {
                for (var si = 0; si < blk.Statements.Length; si++)
                {
                    if (blk.Statements[si] is SemanticStatement.Assign { Target: SemanticExpression.Local tl, Value: var val } && tl.Id == phiId)
                    {
                        if (!TryExtractScaledIndexShiftedArrayBase(val, singleDefs, lookup, context, pointerSize, out var sArr, out var sIdx))
                        {
                            allOk = false;
                            break;
                        }

                        siteMap[(blk.Id, si)] = (sArr, sIdx);
                    }
                }

                if (!allOk) break;
            }

            if (allOk && siteMap.Count == phiDefs.Count)
            {
                var freshElem = new SemanticExpression.Local(nextFreshId++, null, elemType, EvidenceSet.Empty);
                (phiPromotions ??= [])[phiId] = (freshElem, siteMap);
            }
        }

        if (phiPromotions is { Count: > 0 })
        {
            var phiBlocks = new List<SemanticBlock>(method.Blocks.Count);
            foreach (var blk in method.Blocks)
            {
                var bStmts = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
                for (var si = 0; si < blk.Statements.Length; si++)
                {
                    var st = blk.Statements[si];
                    if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tl } a
                        && phiPromotions.TryGetValue(tl.Id, out var promo)
                        && promo.DefSites.TryGetValue((blk.Id, si), out var siteInfo))
                    {
                        var i32 = new TypeConstraint.Integer(32, Signedness.Signed, a.Evidence);
                        var castIdx = siteInfo.Idx.Type is TypeConstraint.Integer { Width: 32 }
                            ? siteInfo.Idx
                            : new SemanticExpression.Unary("int_convert", siteInfo.Idx, i32, a.Evidence);
                        var elemAccess = new SemanticExpression.ArrayElement(siteInfo.Arr, castIdx, promo.FreshElem.Type, a.Evidence);
                        bStmts.Add(new SemanticStatement.Assign(promo.FreshElem with { Evidence = tl.Evidence }, elemAccess, a.Evidence));
                        folded++;
                        continue;
                    }

                    var mapped = SemanticExpressionRewrite.Statement(st, ex =>
                        ex is SemanticExpression.ArrayElement
                        {
                            Array: SemanticExpression.Local al,
                            Index: var idx,
                            Second: null,
                            ExtraIndices.IsDefaultOrEmpty: true
                        } ae2
                        && SemanticConstants.TryInt64(idx, out var z2) && z2 == 0
                        && phiPromotions.TryGetValue(al.Id, out var p2)
                            ? p2.FreshElem with { Evidence = ae2.Evidence }
                            : ex);
                    bStmts.Add(mapped);
                }

                phiBlocks.Add(blk with { Statements = bStmts.ToImmutable() });
            }

            method = SemanticReachability.WithBlocks(method, phiBlocks);
            singleDefs = SemanticDefinitions.Collect(method);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var blk in method.Blocks)
        {
            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
            var blkChanged = false;
            foreach (var st in blk.Statements)
            {
                var before = folded;
                var next = SemanticExpressionRewrite.Statement(st, expr =>
                {
                    if (expr is not SemanticExpression.ArrayElement
                        {
                            Array: var baseExpr,
                            Index: var idxExpr,
                            Second: null,
                            ExtraIndices.IsDefaultOrEmpty: true
                        } ae)
                    {
                        return expr;
                    }

                    if (TryExtractShiftedArrayBase(baseExpr, singleDefs, 0, out var realArray, out var byteDelta)
                        && byteDelta != 0
                        && ManagedArrayType.IsSingleDimensional(realArray.Type)
                        && ManagedArrayType.TryElement(realArray.Type, out var rawElem))
                    {
                        var refined = ArrayAddressing.RefineValueElement(rawElem, lookup, context);
                        if (ArrayAddressing.TryElementStride(refined, lookup, context, out var stride, pointerSize)
                            && stride > 0
                            && byteDelta % stride == 0)
                        {
                            var indexDelta = byteDelta / stride;
                            var newIdx = SimplifyIndexDelta(idxExpr, indexDelta, ae.Evidence);
                            folded++;
                            return ae with { Array = realArray, Index = newIdx };
                        }
                    }

                    if (TryExtractScaledIndexShiftedArrayBase(baseExpr, singleDefs, lookup, context, pointerSize, out var scaledArr, out var extraIdx))
                    {
                        var i32 = new TypeConstraint.Integer(32, Signedness.Signed, ae.Evidence);
                        var castExtra = extraIdx.Type is TypeConstraint.Integer { Width: 32 }
                            ? extraIdx
                            : new SemanticExpression.Unary("int_convert", extraIdx, i32, ae.Evidence);
                        var combinedIdx = SemanticConstants.TryInt64(idxExpr, out var zIdx) && zIdx == 0
                            ? castExtra
                            : new SemanticExpression.Binary("+", castExtra, idxExpr, i32, ae.Evidence);
                        folded++;
                        return ae with { Array = scaledArr, Index = combinedIdx };
                    }

                    return expr;
                });

                if (folded != before || !ReferenceEquals(next, st))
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
            ? (method, folded)
            : (SemanticReachability.WithBlocks(method, method.Blocks.Select(b => rewritten.GetValueOrDefault(b.Id, b))), folded);

        static bool TryExtractShiftedArrayBase(
            SemanticExpression expr,
            IReadOnlyDictionary<int, SemanticExpression> defs,
            int depth,
            out SemanticExpression realArray,
            out long byteDelta)
        {
            realArray = null!;
            byteDelta = 0;
            if (depth > 4)
            {
                return false;
            }

            var cur = PeelPointerConversion(expr);
            if (cur is SemanticExpression.Local loc
                && defs.TryGetValue(loc.Id, out var def)
                && def is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Call))
            {
                if (TryExtractShiftedArrayBase(def, defs, depth + 1, out realArray, out byteDelta))
                {
                    return true;
                }
            }

            if (cur is SemanticExpression.Binary { Operator: "+" or "-", Left: var bl, Right: var br } bin)
            {
                if (SymbolicAddressLattice.TryEvaluateConstantInt64(br, defs, out var rc))
                {
                    var delta = bin.Operator == "-" ? -rc : rc;
                    var baseCandidate = PeelPointerConversion(bl);
                    if (ManagedArrayType.IsSingleDimensional(baseCandidate.Type))
                    {
                        realArray = baseCandidate;
                        byteDelta = delta;
                        return true;
                    }

                    if (TryExtractShiftedArrayBase(bl, defs, depth + 1, out realArray, out var inner))
                    {
                        byteDelta = inner + delta;
                        return true;
                    }
                }
                else if (bin.Operator == "+" && SymbolicAddressLattice.TryEvaluateConstantInt64(bl, defs, out var lc))
                {
                    var baseCandidate = PeelPointerConversion(br);
                    if (ManagedArrayType.IsSingleDimensional(baseCandidate.Type))
                    {
                        realArray = baseCandidate;
                        byteDelta = lc;
                        return true;
                    }

                    if (TryExtractShiftedArrayBase(br, defs, depth + 1, out realArray, out var inner))
                    {
                        byteDelta = inner + lc;
                        return true;
                    }
                }
            }
            else if (cur is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub",
                    Arguments: [var a0, var a1]
                } ri)
            {
                var isSub = ri.Name is "ptr.subtract" or "arm64.sub";
                if (SymbolicAddressLattice.TryEvaluateConstantInt64(a1, defs, out var rc))
                {
                    var delta = isSub ? -rc : rc;
                    var baseCandidate = PeelPointerConversion(a0);
                    if (ManagedArrayType.IsSingleDimensional(baseCandidate.Type))
                    {
                        realArray = baseCandidate;
                        byteDelta = delta;
                        return true;
                    }

                    if (TryExtractShiftedArrayBase(a0, defs, depth + 1, out realArray, out var inner))
                    {
                        byteDelta = inner + delta;
                        return true;
                    }
                }
                else if (!isSub && SymbolicAddressLattice.TryEvaluateConstantInt64(a0, defs, out var lc))
                {
                    var baseCandidate = PeelPointerConversion(a1);
                    if (ManagedArrayType.IsSingleDimensional(baseCandidate.Type))
                    {
                        realArray = baseCandidate;
                        byteDelta = lc;
                        return true;
                    }

                    if (TryExtractShiftedArrayBase(a1, defs, depth + 1, out realArray, out var inner))
                    {
                        byteDelta = inner + lc;
                        return true;
                    }
                }
            }

            return false;
        }

        static bool TryExtractScaledIndexShiftedArrayBase(
            SemanticExpression expr,
            IReadOnlyDictionary<int, SemanticExpression> defs,
            IInstanceFieldLookup lkp,
            TypeKey ctx,
            int ptrSize,
            out SemanticExpression realArray,
            out SemanticExpression extraIndex)
        {
            realArray = null!;
            extraIndex = null!;
            var cur = PeelPointerConversion(expr);
            if (cur is SemanticExpression.Local loc && defs.TryGetValue(loc.Id, out var def))
            {
                cur = PeelPointerConversion(def);
            }

            SemanticExpression? lhs = null;
            SemanticExpression? rhs = null;
            if (cur is SemanticExpression.Binary { Operator: "+", Left: var bl, Right: var br })
            {
                lhs = bl;
                rhs = br;
            }
            else if (cur is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var a0, var a1] })
            {
                lhs = a0;
                rhs = a1;
            }

            if (lhs is null || rhs is null)
            {
                return false;
            }

            var pl = PeelPointerConversion(lhs);
            var pr = PeelPointerConversion(rhs);
            SemanticExpression? arrCand = null;
            SemanticExpression? offCand = null;
            if (ManagedArrayType.IsSingleDimensional(pl.Type))
            {
                arrCand = pl;
                offCand = rhs;
            }
            else if (ManagedArrayType.IsSingleDimensional(pr.Type))
            {
                arrCand = pr;
                offCand = lhs;
            }

            if (arrCand is null || offCand is null || !ManagedArrayType.TryElement(arrCand.Type, out var rawEl))
            {
                return false;
            }

            var refEl = ArrayAddressing.RefineValueElement(rawEl, lkp, ctx);
            if (!ArrayAddressing.TryElementStride(refEl, lkp, ctx, out var stride, ptrSize) || stride <= 0)
            {
                return false;
            }

            var pOff = JointAnalysisState.PeelIntCasts(offCand);
            if (pOff is SemanticExpression.Local oLoc && defs.TryGetValue(oLoc.Id, out var oDef))
            {
                pOff = JointAnalysisState.PeelIntCasts(oDef);
            }

            if (TryExtractLinearScaleFactor(offCand, defs, out var linearIdx, out var linearScale)
                && linearScale == stride)
            {
                realArray = arrCand;
                extraIndex = linearIdx;
                return true;
            }

            return false;
        }

        static bool TryExtractLinearScaleFactor(
            SemanticExpression expr,
            IReadOnlyDictionary<int, SemanticExpression> defs,
            out SemanticExpression indexAtom,
            out long scale,
            int depth = 0)
        {
            indexAtom = default!;
            scale = 0;
            if (depth > 8)
            {
                return false;
            }

            var cur = JointAnalysisState.PeelIntCasts(expr);
            if (cur is SemanticExpression.Local loc && defs.TryGetValue(loc.Id, out var def)
                && def is SemanticExpression.Binary or SemanticExpression.RuntimeIntrinsic or SemanticExpression.Unary)
            {
                if (TryExtractLinearScaleFactor(def, defs, out indexAtom, out scale, depth + 1))
                {
                    return true;
                }
            }

            switch (cur)
            {
                case SemanticExpression.Binary { Operator: "<<", Left: var shL, Right: var shR }
                    when SemanticConstants.TryInt64(shR, out var shAmt) && shAmt is >= 0 and <= 16:
                    if (TryExtractLinearScaleFactor(shL, defs, out indexAtom, out var innerSh, depth + 1))
                    {
                        scale = innerSh * (1L << (int)shAmt);
                        return scale != 0;
                    }
                    return false;

                case SemanticExpression.Binary { Operator: "*", Left: var mL, Right: var mR }:
                    if (SemanticConstants.TryInt64(mR, out var rc) && rc != 0
                        && TryExtractLinearScaleFactor(mL, defs, out indexAtom, out var sl, depth + 1))
                    {
                        scale = sl * rc;
                        return true;
                    }
                    if (SemanticConstants.TryInt64(mL, out var lc) && lc != 0
                        && TryExtractLinearScaleFactor(mR, defs, out indexAtom, out var sr, depth + 1))
                    {
                        scale = sr * lc;
                        return true;
                    }
                    return false;

                case SemanticExpression.Binary { Operator: "+" or "-", Left: var aL, Right: var aR } addSub:
                    if (TryExtractLinearScaleFactor(aL, defs, out var atomL, out var scaleL, depth + 1)
                        && TryExtractLinearScaleFactor(aR, defs, out var atomR, out var scaleR, depth + 1)
                        && SemanticDefinitions.StructurallyEqual(atomL, atomR))
                    {
                        indexAtom = atomL;
                        scale = addSub.Operator == "-" ? scaleL - scaleR : scaleL + scaleR;
                        return scale != 0;
                    }
                    return false;

                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.sbfiz" or "arm64.ubfiz",
                    Arguments: [var bfSrc, var lsbArg, var widthArg]
                } bfIntr
                    when SemanticConstants.TryInt64(lsbArg, out var lsb) && lsb is >= 0 and <= 16
                        && SemanticConstants.TryInt64(widthArg, out var bfW) && bfW >= 32:
                {
                    var peeledBf = JointAnalysisState.PeelIntCasts(bfSrc);
                    if (bfIntr.Name == "arm64.ubfiz"
                        && peeledBf.Type is not TypeConstraint.Integer { Signedness: Signedness.Unsigned, Width: <= 32 }
                        && !IntegerWidthMasks.IsNonNegativeCount(peeledBf))
                    {
                        return false;
                    }

                    if (peeledBf.Type is TypeConstraint.Integer { Width: <= 32 }
                        && TryExtractLinearScaleFactor(peeledBf, defs, out indexAtom, out var bfInner, depth + 1))
                    {
                        scale = bfInner * (1L << (int)lsb);
                        return scale != 0;
                    }

                    return false;
                }

                default:
                    if (cur is SemanticExpression.Constant)
                    {
                        return false;
                    }

                    indexAtom = cur;
                    scale = 1L;
                    return true;
            }
        }

        static SemanticExpression SimplifyIndexDelta(SemanticExpression idx, long delta, EvidenceSet ev)
        {
            if (delta == 0)
            {
                return idx;
            }

            var i32 = new TypeConstraint.Integer(32, Signedness.Signed, ev);
            if (SemanticConstants.TryInt64(idx, out var c))
            {
                return new SemanticExpression.Constant((int)(c + delta), i32, ev);
            }

            if (idx is SemanticExpression.Binary { Operator: "+" or "-", Left: var l, Right: var r } b
                && SemanticConstants.TryInt64(r, out var rc))
            {
                var combined = (b.Operator == "-" ? -rc : rc) + delta;
                if (combined == 0)
                {
                    return l;
                }

                return combined > 0
                    ? new SemanticExpression.Binary("+", l, new SemanticExpression.Constant((int)combined, i32, ev), i32, ev)
                    : new SemanticExpression.Binary("-", l, new SemanticExpression.Constant((int)(-combined), i32, ev), i32, ev);
            }

            return delta > 0
                ? new SemanticExpression.Binary("+", idx, new SemanticExpression.Constant((int)delta, i32, ev), i32, ev)
                : new SemanticExpression.Binary("-", idx, new SemanticExpression.Constant((int)(-delta), i32, ev), i32, ev);
        }
    }

    private static SemanticExpression PeelPointerConversion(SemanticExpression expr)
    {
        var cur = expr;
        while (cur is SemanticExpression.Unary
            {
                Operator: "cast" or "to_pointer" or "from_pointer" or "pointer_to_int" or "int_to_pointer" or "bit_cast" or "int_convert" or "uint_convert",
                Operand: var inner
            })
        {
            cur = inner;
        }

        return cur;
    }

    private static bool MayContainCfgCycle(SemanticMethod method)
    {
        if (method.Blocks.Count == 0)
        {
            return false;
        }

        var indexById = new Dictionary<int, int>(method.Blocks.Count);
        for (var i = 0; i < method.Blocks.Count; i++)
        {
            var blk = method.Blocks[i];
            if (blk.Statements.Length > 0 && blk.Statements[^1] is SemanticStatement.IndirectBranch)
            {
                return true;
            }

            indexById[blk.Id] = i;
        }

        // 0 = unvisited, 1 = on stack, 2 = finished
        var state = new byte[method.Blocks.Count];
        var stack = new Stack<(int Idx, bool Exiting)>();
        for (var root = 0; root < method.Blocks.Count; root++)
        {
            if (state[root] != 0)
            {
                continue;
            }

            stack.Push((root, false));
            while (stack.TryPop(out var frame))
            {
                if (frame.Exiting)
                {
                    state[frame.Idx] = 2;
                    continue;
                }

                if (state[frame.Idx] == 1)
                {
                    state[frame.Idx] = 2;
                    continue;
                }

                if (state[frame.Idx] == 2)
                {
                    continue;
                }

                state[frame.Idx] = 1;
                stack.Push((frame.Idx, true));
                foreach (var succId in SemanticReachability.Successors(method.Blocks[frame.Idx]))
                {
                    if (!indexById.TryGetValue(succId, out var succIdx))
                    {
                        continue;
                    }

                    if (state[succIdx] == 1)
                    {
                        return true;
                    }

                    if (state[succIdx] == 0)
                    {
                        stack.Push((succIdx, false));
                    }
                }
            }
        }

        return false;
    }

}
