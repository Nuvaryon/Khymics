using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

public sealed partial class StructuredLoopCounterPass
{
    private static HashSet<int> CollectCapturedLocals(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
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

        return captured;
    }

    private static SemanticExpression.Constant MakeIntConstant(long value, TypeConstraint type, EvidenceSet evidence) =>
        type switch
        {
            TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned } =>
                new SemanticExpression.Constant(unchecked((uint)value), type, evidence),
            TypeConstraint.Integer { Width: 32 } =>
                new SemanticExpression.Constant(unchecked((int)value), type, evidence),
            TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned } =>
                new SemanticExpression.Constant(unchecked((ulong)value), type, evidence),
            _ => new SemanticExpression.Constant(value, type, evidence)
        };

    private static bool FitsIntegerConstant(TypeConstraint type, Int128 value) =>
        type switch
        {
            TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned } => value >= 0 && value <= uint.MaxValue,
            TypeConstraint.Integer { Width: 32 } => value >= int.MinValue && value <= int.MaxValue,
            TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned } => value >= 0 && value <= ulong.MaxValue,
            TypeConstraint.Integer { Width: 64 } => value >= long.MinValue && value <= long.MaxValue,
            _ => false
        };

    private sealed partial class Rewriter
    {
        /// <summary>
        /// 提升字段 + 寄存器副本成对计数器合并：<c>long c = v0; int i = v0; while ((int)c &lt; n) { … c = i + d; i = (int)c; }</c>
        /// → <c>int i = v0; while (i &lt; n) { … i = i + d; }</c>。
        /// </summary>
        private StructuredStatement? MergeInductionCopy(
            StructuredStatement loop,
            StructuredStatement original,
            List<StructuredStatement> output)
        {
            var (condition, body) = loop switch
            {
                StructuredStatement.While w => (w.Condition, w.Body),
                StructuredStatement.DoWhile dw => (dw.Condition, dw.Body),
                _ => (null, null)
            };
            if (condition is null || body is null || HasLabels(body.Statements))
            {
                return null;
            }

            var statements = body.Statements;
            for (var stepPos = 0; stepPos + 1 < statements.Length; stepPos++)
            {
                if (statements[stepPos] is not StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local copy, Value: var copyRhs }
                    }
                    || statements[stepPos + 1] is not StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local counter, Value: var counterRhs } counterAssign
                    } counterSem
                    || copy.Id == counter.Id
                    || !IsInteger(copy)
                    || !IsInteger(counter)
                    || copy.Type is not TypeConstraint.Integer { Width: var copyWidth }
                    || counter.Type is not TypeConstraint.Integer { Width: var counterWidth }
                    || counterWidth > copyWidth
                    || captured.Contains(copy.Id)
                    || captured.Contains(counter.Id)
                    || inHandlers.Contains(copy.Id)
                    || inHandlers.Contains(counter.Id)
                    || LiveOnExit(original, copy.Id)
                    || StepOf(copyRhs, counter.Id) is not { } delta
                    || delta == 0
                    || !IsNarrowedCopyOf(counterRhs, copy.Id, counterWidth))
                {
                    continue;
                }

                if (statements.Take(stepPos + 1).Any(s => HasOwnContinue([s]))
                    || statements.Where((_, idx) => idx != stepPos && idx != stepPos + 1)
                        .Any(s => StructuredLocalWrites.Writes(s, copy.Id) || StructuredLocalWrites.Writes(s, counter.Id))
                    || statements.Skip(stepPos + 2).Any(s => StructuredLiveness.Mentions(s, copy.Id)))
                {
                    continue;
                }

                if (counterWidth < copyWidth
                    && !AllReadsTruncatedOrBoundedInCounterWidth(condition, statements, stepPos, copy.Id, counterWidth, delta))
                {
                    continue;
                }

                if (LastWrite(output, copy.Id) is not var (copyInitIdx, copyStart)
                    || LastWrite(output, counter.Id) is not var (_, counterStart)
                    || !SemanticConstants.TryInt64(copyStart, out var c0)
                    || !SemanticConstants.TryInt64(counterStart, out var i0)
                    || c0 != i0)
                {
                    continue;
                }

                SemanticExpression ReplaceCopy(SemanticExpression expr) => expr switch
                {
                    SemanticExpression.Unary
                    {
                        Operator: "truncate" or "cast" or "int_convert",
                        Type: TypeConstraint.Integer { Width: var w, IsCharacter: false },
                        Operand: SemanticExpression.Local inner
                    } when inner.Id == copy.Id && w == counterWidth => counter,
                    SemanticExpression.Local loc when loc.Id == copy.Id => counter,
                    _ => expr
                };

                var absDelta = delta == long.MinValue ? 0L : Math.Abs(delta);
                if (absDelta == 0 || !FitsIntegerConstant(counter.Type, absDelta))
                {
                    continue;
                }

                var newStepAssign = counterAssign with
                {
                    Target = counter,
                    Value = new SemanticExpression.Binary(
                        delta < 0 ? "-" : "+",
                        counter,
                        MakeIntConstant(absDelta, counter.Type, counterAssign.Evidence),
                        counter.Type,
                        counterAssign.Evidence)
                };

                var rebuilt = ImmutableArray.CreateBuilder<StructuredStatement>(statements.Length - 1);
                for (var idx = 0; idx < statements.Length; idx++)
                {
                    if (idx == stepPos)
                    {
                        continue;
                    }

                    if (idx == stepPos + 1)
                    {
                        rebuilt.Add(counterSem with { Statement = newStepAssign });
                        continue;
                    }

                    rebuilt.Add(StructuredExpressionMap.Map(statements[idx], ReplaceCopy));
                }

                var newCondition = SemanticExpressionMap.Map(condition, ReplaceCopy);
                output.RemoveAt(copyInitIdx);
                RemoveDeclaration(output, copy.Id);

                var newBody = body with { Statements = rebuilt.ToImmutable() };
                return loop switch
                {
                    StructuredStatement.While w => w with { Condition = newCondition, Body = newBody },
                    StructuredStatement.DoWhile dw => dw with { Condition = newCondition, Body = newBody },
                    _ => null
                };
            }

            return null;

            static bool IsNarrowedCopyOf(SemanticExpression rhs, int copyId, int counterWidth) => rhs switch
            {
                SemanticExpression.Local loc => loc.Id == copyId,
                SemanticExpression.Unary
                {
                    Operator: "truncate" or "cast" or "int_convert",
                    Type: TypeConstraint.Integer { Width: var w, IsCharacter: false },
                    Operand: SemanticExpression.Local loc
                } => loc.Id == copyId && w == counterWidth,
                _ => false
            };

            static bool AllReadsTruncatedOrBoundedInCounterWidth(
                SemanticExpression condition,
                ImmutableArray<StructuredStatement> statements,
                int stepPos,
                int copyId,
                int counterWidth,
                long delta)
            {
                if (counterWidth != 32)
                {
                    return false;
                }

                if (OnlyTruncated32Reads(condition, copyId)
                    && Enumerable.Range(0, statements.Length)
                        .Where(i => i != stepPos && i != stepPos + 1)
                        .All(i => OnlyTruncated32ReadsInStmt(statements[i], copyId)))
                {
                    return true;
                }

                return ConditionPreventsInt32Wrap(condition, copyId, delta);
            }

            static bool OnlyTruncated32Reads(SemanticExpression expr, int copyId)
            {
                var ok = true;
                void Walk(SemanticExpression node)
                {
                    if (!ok) return;
                    if (node is SemanticExpression.Unary
                        {
                            Operator: "truncate" or "cast" or "int_convert",
                            Type: TypeConstraint.Integer { Width: 32, IsCharacter: false },
                            Operand: SemanticExpression.Local inner
                        }
                        && inner.Id == copyId)
                    {
                        return;
                    }

                    if (node is SemanticExpression.Local loc && loc.Id == copyId)
                    {
                        ok = false;
                        return;
                    }

                    foreach (var ch in SemanticExpressionWalk.Children(node))
                    {
                        Walk(ch);
                    }
                }

                Walk(expr);
                return ok;
            }

            static bool OnlyTruncated32ReadsInStmt(StructuredStatement stmt, int copyId)
            {
                if (!StructuredLiveness.Mentions(stmt, copyId))
                {
                    return true;
                }

                var ok = true;
                void WalkStmt(StructuredStatement s)
                {
                    if (!ok) return;
                    if (s is StructuredStatement.Block b)
                    {
                        foreach (var item in b.Statements) WalkStmt(item);
                        return;
                    }

                    IEnumerable<SemanticExpression> roots = s switch
                    {
                        StructuredStatement.Semantic sem => SemanticExpressionWalk.Roots(sem.Statement),
                        StructuredStatement.If iff => [iff.Condition],
                        StructuredStatement.While w => [w.Condition],
                        StructuredStatement.DoWhile dw => [dw.Condition],
                        StructuredStatement.For fl => [fl.Initializer.Value, fl.Condition, fl.Iterator.Value],
                        StructuredStatement.Switch sw => sw.Cases.SelectMany(c => c.Matches).Prepend(sw.Selector),
                        _ => []
                    };
                    foreach (var r in roots)
                    {
                        if (!OnlyTruncated32Reads(r, copyId))
                        {
                            ok = false;
                            return;
                        }
                    }

                    foreach (var ch in StructuredBlocks.Children(s))
                    {
                        WalkStmt(ch);
                    }
                }

                WalkStmt(stmt);
                return ok;
            }

            static bool ConditionPreventsInt32Wrap(SemanticExpression condition, int copyId, long delta)
            {
                if (condition is SemanticExpression.Binary { Operator: "&&", Left: var l, Right: var r })
                {
                    return ConditionPreventsInt32Wrap(l, copyId, delta) || ConditionPreventsInt32Wrap(r, copyId, delta);
                }

                if (condition is not SemanticExpression.Binary { Operator: var op, Left: var left, Right: var right })
                {
                    return false;
                }

                SemanticExpression bound;
                string normOp;
                if (IsCopyOrTruncCopy(left, copyId) && !Mentions(right, copyId))
                {
                    bound = right;
                    normOp = op;
                }
                else if (IsCopyOrTruncCopy(right, copyId) && !Mentions(left, copyId))
                {
                    bound = left;
                    normOp = op switch { "<" => ">", "<=" => ">=", ">" => "<", ">=" => "<=", _ => "" };
                }
                else
                {
                    return false;
                }

                if (delta > 0)
                {
                    if (normOp == "<" && delta == 1 && IsSignedInt32Expr(bound))
                    {
                        return true;
                    }

                    if (normOp is "<" or "<=" && SemanticConstants.TryInt64(bound, out var bc))
                    {
                        var maxAllowed = normOp == "<" ? (Int128)int.MaxValue - (delta - 1) : (Int128)int.MaxValue - delta;
                        return bc <= maxAllowed;
                    }

                    return false;
                }

                if (delta < 0)
                {
                    var mag = -(Int128)delta;
                    if (normOp == ">" && mag == 1 && IsSignedInt32Expr(bound))
                    {
                        return true;
                    }

                    if (normOp is ">" or ">=" && SemanticConstants.TryInt64(bound, out var bc))
                    {
                        var minAllowed = normOp == ">" ? (Int128)int.MinValue + (mag - 1) : (Int128)int.MinValue + mag;
                        return bc >= minAllowed;
                    }
                }

                return false;

                static bool IsCopyOrTruncCopy(SemanticExpression e, int id) =>
                    (e is SemanticExpression.Local l && l.Id == id)
                    || (e is SemanticExpression.Unary { Operator: "truncate" or "cast" or "int_convert", Type: TypeConstraint.Integer { Width: 32 }, Operand: SemanticExpression.Local il } && il.Id == id);

                static bool IsSignedInt32Expr(SemanticExpression e) =>
                    e.Type is TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Signed, IsCharacter: false }
                    || (SemanticConstants.TryInt64(e, out var c) && c >= int.MinValue && c <= int.MaxValue);
            }
        }

        /// <summary>
        /// 与下标同步步进的字节偏移游标写回下标（<c>(p - bias) / d</c>、<c>(p - bias) &gt;&gt; s</c>、<c>p / d</c>、<c>p == C</c>）。
        /// </summary>
        private StructuredStatement? RewritePairedByteOffsetInduction(
            StructuredStatement loop,
            StructuredStatement original,
            List<StructuredStatement> output)
        {
            var (condition, body) = loop switch
            {
                StructuredStatement.While w => (w.Condition, w.Body),
                StructuredStatement.DoWhile dw => (dw.Condition, dw.Body),
                StructuredStatement.For fl => (fl.Condition, fl.Body),
                _ => (null, null)
            };
            if (condition is null || body is null || HasLabels(body.Statements))
            {
                return null;
            }

            var bodyCounters = Counters(body);
            if (bodyCounters.Count == 0)
            {
                return null;
            }

            var indexCandidates = new List<(Counter IndexCounter, long StartValue, bool IsForHeader)>();
            if (loop is StructuredStatement.For forLoop
                && forLoop.Initializer is { Target: SemanticExpression.Local forIdx, Value: var forInitVal }
                && IsInteger(forIdx)
                && !captured.Contains(forIdx.Id)
                && StepOf(forLoop.Iterator.Value, forIdx.Id) is { } forStep and not 0
                && !StructuredLocalWrites.Writes(forLoop.Body, forIdx.Id)
                && SemanticConstants.TryInt64(forInitVal, out var forI0))
            {
                indexCandidates.Add((new Counter(forIdx, forStep, body.Statements.Length), forI0, true));
            }

            foreach (var c in bodyCounters.Values)
            {
                if (LastWrite(output, c.Local.Id) is var (_, initExpr)
                    && SemanticConstants.TryInt64(initExpr, out var c0))
                {
                    indexCandidates.Add((c, c0, false));
                }
            }

            if (indexCandidates.Count == 0)
            {
                return null;
            }

            foreach (var offsetCounter in bodyCounters.Values)
            {
                if (LastWrite(output, offsetCounter.Local.Id) is not var (pInitIdx, pInitExpr)
                    || !SemanticConstants.TryInt64(pInitExpr, out var p0))
                {
                    continue;
                }

                foreach (var (idxCounter, i0, isForHeader) in indexCandidates)
                {
                    if (idxCounter.Local.Id == offsetCounter.Local.Id)
                    {
                        continue;
                    }

                    var mustPassBeforeContinue = isForHeader
                        ? offsetCounter.Index
                        : Math.Max(offsetCounter.Index, idxCounter.Index);
                    if (body.Statements.Take(mustPassBeforeContinue + 1).Any(s => HasOwnContinue([s])))
                    {
                        continue;
                    }

                    var anyRewritten = false;
                    SemanticExpression RewriteExprAt(SemanticExpression expr, long dp, long di)
                    {
                        if (TryMatchScaledOffset(expr, offsetCounter.Local.Id, out var bias, out var divisor)
                            && divisor > 0
                            && (Int128)offsetCounter.Step == (Int128)idxCounter.Step * (Int128)divisor)
                        {
                            var num = (Int128)p0 + (Int128)dp - (Int128)bias;
                            if (num % divisor == 0)
                            {
                                var q0 = num / divisor;
                                var diff = q0 - ((Int128)i0 + (Int128)di);
                                if (FitsIntegerConstant(idxCounter.Local.Type, diff < 0 ? -diff : diff))
                                {
                                    anyRewritten = true;
                                    return BuildIndexPlusConstant(idxCounter.Local, (long)diff, expr.Evidence);
                                }
                            }
                        }

                        if (expr is SemanticExpression.Binary { Operator: ("==" or "!=") and var eqOp, Left: var eqL, Right: var eqR }
                            && TryMatchLocalAndConstant(eqL, eqR, offsetCounter.Local.Id, out var targetConst))
                        {
                            var deltaP = (Int128)targetConst - ((Int128)p0 + (Int128)dp);
                            if (deltaP % offsetCounter.Step == 0)
                            {
                                var kIter = deltaP / offsetCounter.Step;
                                var targetI = (Int128)i0 + (Int128)di + kIter * (Int128)idxCounter.Step;
                                if (FitsIntegerConstant(idxCounter.Local.Type, targetI))
                                {
                                    anyRewritten = true;
                                    return new SemanticExpression.Binary(
                                        eqOp,
                                        idxCounter.Local,
                                        MakeIntConstant((long)targetI, idxCounter.Local.Type, expr.Evidence),
                                        expr.Type,
                                        expr.Evidence);
                                }
                            }
                        }

                        return expr;
                    }

                    var condDp = loop is StructuredStatement.DoWhile ? offsetCounter.Step : 0L;
                    var condDi = loop is StructuredStatement.DoWhile ? idxCounter.Step : 0L;
                    var newCond = SemanticExpressionMap.Map(condition, e => RewriteExprAt(e, condDp, condDi));

                    var bodyBuilder = body.Statements.ToBuilder();
                    for (var pos = 0; pos < bodyBuilder.Count; pos++)
                    {
                        if (pos == offsetCounter.Index || (!isForHeader && pos == idxCounter.Index))
                        {
                            continue;
                        }

                        var dp = pos > offsetCounter.Index ? offsetCounter.Step : 0L;
                        var di = !isForHeader && pos > idxCounter.Index ? idxCounter.Step : 0L;
                        bodyBuilder[pos] = StructuredExpressionMap.Map(bodyBuilder[pos], e => RewriteExprAt(e, dp, di));
                    }

                    if (!anyRewritten)
                    {
                        continue;
                    }

                    var stillUsedInLoop = Mentions(newCond, offsetCounter.Local.Id)
                        || bodyBuilder.Where((_, pos) => pos != offsetCounter.Index)
                            .Any(st => StructuredLiveness.Mentions(st, offsetCounter.Local.Id));
                    if (!stillUsedInLoop && !LiveOnExit(original, offsetCounter.Local.Id))
                    {
                        bodyBuilder.RemoveAt(offsetCounter.Index);
                        output.RemoveAt(pInitIdx);
                        RemoveDeclaration(output, offsetCounter.Local.Id);
                    }

                    var updatedBody = body with { Statements = bodyBuilder.ToImmutable() };
                    return loop switch
                    {
                        StructuredStatement.While w => w with { Condition = newCond, Body = updatedBody },
                        StructuredStatement.DoWhile dw => dw with { Condition = newCond, Body = updatedBody },
                        StructuredStatement.For fl => fl with { Condition = newCond, Body = updatedBody },
                        _ => null
                    };
                }
            }

            return null;

            static SemanticExpression BuildIndexPlusConstant(
                SemanticExpression.Local indexLocal,
                long diff,
                EvidenceSet evidence)
            {
                if (diff == 0)
                {
                    return indexLocal;
                }

                var op = diff < 0 ? "-" : "+";
                var mag = Math.Abs(diff);
                return new SemanticExpression.Binary(
                    op,
                    indexLocal,
                    MakeIntConstant(mag, indexLocal.Type, evidence),
                    indexLocal.Type,
                    evidence);
            }

            static bool TryMatchScaledOffset(
                SemanticExpression expr,
                int offsetId,
                out long bias,
                out long divisor)
            {
                bias = 0;
                divisor = 0;
                if (expr is not SemanticExpression.Binary
                    {
                        Operator: ("/" or ">>") and var op,
                        Left: var lhs,
                        Right: var rhs
                    }
                    || expr.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                    || !SemanticConstants.TryInt64(rhs, out var rawRight))
                {
                    return false;
                }

                if (op == "/")
                {
                    if (rawRight <= 0)
                    {
                        return false;
                    }

                    divisor = rawRight;
                }
                else
                {
                    if (rawRight is <= 0 or >= 62)
                    {
                        return false;
                    }

                    divisor = 1L << (int)rawRight;
                }

                var peeledLhs = Peel(lhs);
                if (peeledLhs is SemanticExpression.Local bareLoc && bareLoc.Id == offsetId)
                {
                    bias = 0;
                    return true;
                }

                if (peeledLhs is SemanticExpression.Binary { Operator: "-", Left: var subL, Right: var subR }
                    && Peel(subL) is SemanticExpression.Local subLoc && subLoc.Id == offsetId
                    && SemanticConstants.TryInt64(subR, out var bSub))
                {
                    bias = bSub;
                    return true;
                }

                if (peeledLhs is SemanticExpression.Binary { Operator: "+", Left: var addL, Right: var addR })
                {
                    if (Peel(addL) is SemanticExpression.Local addLoc1 && addLoc1.Id == offsetId
                        && SemanticConstants.TryInt64(addR, out var bAdd1)
                        && bAdd1 != long.MinValue)
                    {
                        bias = -bAdd1;
                        return true;
                    }

                    if (Peel(addR) is SemanticExpression.Local addLoc2 && addLoc2.Id == offsetId
                        && SemanticConstants.TryInt64(addL, out var bAdd2)
                        && bAdd2 != long.MinValue)
                    {
                        bias = -bAdd2;
                        return true;
                    }
                }

                return false;
            }

            static bool TryMatchLocalAndConstant(
                SemanticExpression left,
                SemanticExpression right,
                int localId,
                out long constant)
            {
                if (Peel(left) is SemanticExpression.Local l1 && l1.Id == localId
                    && SemanticConstants.TryInt64(right, out constant))
                {
                    return true;
                }

                if (Peel(right) is SemanticExpression.Local l2 && l2.Id == localId
                    && SemanticConstants.TryInt64(left, out constant))
                {
                    return true;
                }

                constant = 0;
                return false;
            }
        }

        /// <summary>
        /// 同步步进的拷贝计数器写回主下标加循环不变量差（<c>d = i + K ± delta</c>）。
        /// </summary>
        private StructuredStatement? RewriteLockstepCopyCounter(
            StructuredStatement loop,
            StructuredStatement original,
            List<StructuredStatement> output)
        {
            var (condition, body) = loop switch
            {
                StructuredStatement.While w => (w.Condition, w.Body),
                StructuredStatement.DoWhile dw => (dw.Condition, dw.Body),
                StructuredStatement.For fl => (fl.Condition, fl.Body),
                _ => (null, null)
            };
            if (condition is null || body is null || HasLabels(body.Statements))
            {
                return null;
            }

            var bodyCounters = Counters(body);
            if (bodyCounters.Count == 0)
            {
                return null;
            }

            var indexCandidates = new List<(Counter IndexCounter, bool IsForHeader)>();
            if (loop is StructuredStatement.For forLoop
                && forLoop.Initializer is { Target: SemanticExpression.Local forIdx }
                && IsInteger(forIdx)
                && !captured.Contains(forIdx.Id)
                && StepOf(forLoop.Iterator.Value, forIdx.Id) is { } forStep and not 0
                && !StructuredLocalWrites.Writes(forLoop.Body, forIdx.Id))
            {
                indexCandidates.Add((new Counter(forIdx, forStep, body.Statements.Length), true));
            }

            foreach (var c in bodyCounters.Values)
            {
                indexCandidates.Add((c, false));
            }

            foreach (var copyCounter in bodyCounters.Values)
            {
                if (loop is StructuredStatement.For { Initializer.Target: SemanticExpression.Local forTarget }
                    && forTarget.Id == copyCounter.Local.Id)
                {
                    continue;
                }

                if (copyCounter.Local.Type is not TypeConstraint.Integer { Width: var dWidth, IsCharacter: false }
                    || LastWrite(output, copyCounter.Local.Id) is not var (dInitIdx, d0))
                {
                    continue;
                }

                foreach (var (idxCounter, isForHeader) in indexCandidates)
                {
                    if (idxCounter.Local.Id == copyCounter.Local.Id
                        || idxCounter.Step != copyCounter.Step
                        || idxCounter.Local.Type is not TypeConstraint.Integer { Width: var iWidth, IsCharacter: false }
                        || dWidth > iWidth)
                    {
                        continue;
                    }

                    var mustPassBeforeContinue = isForHeader
                        ? copyCounter.Index
                        : Math.Max(copyCounter.Index, idxCounter.Index);
                    if (body.Statements.Take(mustPassBeforeContinue + 1).Any(s => HasOwnContinue([s])))
                    {
                        continue;
                    }

                    Affine? kDiff = null;
                    var checkStableFrom = dInitIdx;
                    if (Mentions(d0, idxCounter.Local.Id))
                    {
                        if (isForHeader
                            || output.Skip(dInitIdx + 1).Any(s => StructuredLocalWrites.Writes(s, idxCounter.Local.Id)))
                        {
                            continue;
                        }

                        kDiff = Affine.Of(d0)?.Minus(Affine.Atom(idxCounter.Local));
                    }
                    else if (isForHeader)
                    {
                        var forInitRhs = ((StructuredStatement.For)loop).Initializer.Value;
                        if (Mentions(forInitRhs, idxCounter.Local.Id) || Mentions(forInitRhs, copyCounter.Local.Id))
                        {
                            continue;
                        }

                        kDiff = Affine.Of(d0)?.Minus(Affine.Of(forInitRhs));
                    }
                    else if (LastWrite(output, idxCounter.Local.Id) is var (iInitIdx, i0))
                    {
                        kDiff = Affine.Of(d0)?.Minus(Affine.Of(i0));
                        checkStableFrom = Math.Min(dInitIdx, iInitIdx);
                    }

                    if (kDiff is null
                        || kDiff.Terms.Any(t => Mentions(t.Atom, idxCounter.Local.Id) || Mentions(t.Atom, copyCounter.Local.Id))
                        || !Stable(kDiff, output, checkStableFrom, loop))
                    {
                        continue;
                    }

                    var anyReadRewritten = false;
                    SemanticExpression RewriteCopyRead(SemanticExpression expr, long delta)
                    {
                        if (expr is SemanticExpression.Local loc && loc.Id == copyCounter.Local.Id)
                        {
                            anyReadRewritten = true;
                            return BuildLockstepReplacement(kDiff, idxCounter.Local, copyCounter.Local.Type, delta, loc.Evidence);
                        }

                        return expr;
                    }

                    var condDelta = 0L;
                    var newCond = SemanticExpressionMap.Map(condition, e => RewriteCopyRead(e, condDelta));

                    var bodyBuilder = body.Statements.ToBuilder();
                    for (var pos = 0; pos < bodyBuilder.Count; pos++)
                    {
                        if (pos == copyCounter.Index)
                        {
                            continue;
                        }

                        var dp = pos > copyCounter.Index ? copyCounter.Step : 0L;
                        var di = !isForHeader && pos > idxCounter.Index ? idxCounter.Step : 0L;
                        var delta = dp - di;
                        bodyBuilder[pos] = StructuredExpressionMap.Map(bodyBuilder[pos], e => RewriteCopyRead(e, delta));
                    }

                    if (!anyReadRewritten)
                    {
                        continue;
                    }

                    var stillUsedInLoop = Mentions(newCond, copyCounter.Local.Id)
                        || bodyBuilder.Where((_, pos) => pos != copyCounter.Index)
                            .Any(st => StructuredLiveness.Mentions(st, copyCounter.Local.Id));
                    if (!stillUsedInLoop && !LiveOnExit(original, copyCounter.Local.Id))
                    {
                        bodyBuilder.RemoveAt(copyCounter.Index);
                        output.RemoveAt(dInitIdx);
                        RemoveDeclaration(output, copyCounter.Local.Id);
                    }

                    var updatedBody = body with { Statements = bodyBuilder.ToImmutable() };
                    return loop switch
                    {
                        StructuredStatement.While w => w with { Condition = newCond, Body = updatedBody },
                        StructuredStatement.DoWhile dw => dw with { Condition = newCond, Body = updatedBody },
                        StructuredStatement.For fl => fl with { Condition = newCond, Body = updatedBody },
                        _ => null
                    };
                }
            }

            return null;

            static SemanticExpression BuildLockstepReplacement(
                Affine kDiff,
                SemanticExpression.Local indexLocal,
                TypeConstraint targetType,
                long delta,
                EvidenceSet evidence)
            {
                if (kDiff.Terms.IsEmpty)
                {
                    var total = (Int128)kDiff.Offset + (Int128)delta;
                    if (total == 0)
                    {
                        return indexLocal.Type is TypeConstraint.Integer { Width: var iw }
                            && targetType is TypeConstraint.Integer { Width: var tw }
                            && iw > tw
                                ? new SemanticExpression.Unary("truncate", indexLocal, targetType, evidence)
                                : indexLocal;
                    }

                    var op = total < 0 ? "-" : "+";
                    var absTotal = (long)(total < 0 ? -total : total);
                    return new SemanticExpression.Binary(
                        op,
                        indexLocal,
                        MakeIntConstant(absTotal, targetType, evidence),
                        targetType,
                        evidence);
                }

                var kBuilt = BuildAffineTyped(kDiff, targetType, evidence);
                var sum = new SemanticExpression.Binary("+", kBuilt, indexLocal, targetType, evidence);
                if (delta == 0)
                {
                    return sum;
                }

                var deltaOp = delta < 0 ? "-" : "+";
                return new SemanticExpression.Binary(
                    deltaOp,
                    sum,
                    MakeIntConstant(Math.Abs(delta), targetType, evidence),
                    targetType,
                    evidence);
            }

            static SemanticExpression BuildAffineTyped(Affine affine, TypeConstraint type, EvidenceSet evidence)
            {
                SemanticExpression? built = null;
                foreach (var term in affine.Terms.OrderBy(t => t.Scale < 0 ? 1 : 0))
                {
                    var mag = Math.Abs(term.Scale);
                    var factor = mag == 1
                        ? term.Atom
                        : new SemanticExpression.Binary("*", term.Atom, MakeIntConstant(mag, type, evidence), type, evidence);
                    built = built is null
                        ? term.Scale < 0 ? new SemanticExpression.Unary("-", factor, type, evidence) : factor
                        : new SemanticExpression.Binary(term.Scale < 0 ? "-" : "+", built, factor, type, evidence);
                }

                if (built is null)
                {
                    return MakeIntConstant(affine.Offset, type, evidence);
                }

                if (affine.Offset == 0)
                {
                    return built;
                }

                return new SemanticExpression.Binary(
                    affine.Offset < 0 ? "-" : "+",
                    built,
                    MakeIntConstant(Math.Abs(affine.Offset), type, evidence),
                    type,
                    evidence);
            }
        }
    }

    private static StructuredStatement.Block SinkMidBodyInductionStepsAndWriteBackOffsets(
        StructuredStatement.Block root,
        StructuredResugaringContext context,
        HashSet<int> captured,
        HashSet<int> handlerLocals)
    {
        var writtenParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(root, AliasPinOptions.ForStructuringAliasPinning, new HashSet<int>(), writtenParams);
        CollectAssignedParameters(root, writtenParams);

        var sunkRoot = SinkStepsInBlock(root, inTry: false, captured, handlerLocals);
        return WriteBackOffsetsTree(sunkRoot, captured, writtenParams);
    }

    private static void CollectAssignedParameters(StructuredStatement stmt, HashSet<int> writtenParams)
    {
        switch (stmt)
        {
            case StructuredStatement.Block blk:
                foreach (var item in blk.Statements) CollectAssignedParameters(item, writtenParams);
                return;
            case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Parameter p } }:
                writtenParams.Add(p.Index);
                return;
            case StructuredStatement.For fl:
                if (fl.Initializer.Target is SemanticExpression.Parameter p1) writtenParams.Add(p1.Index);
                if (fl.Iterator.Target is SemanticExpression.Parameter p2) writtenParams.Add(p2.Index);
                CollectAssignedParameters(fl.Body, writtenParams);
                return;
        }

        foreach (var ch in StructuredBlocks.Children(stmt))
        {
            CollectAssignedParameters(ch, writtenParams);
        }
    }

    private static StructuredStatement.Block SinkStepsInBlock(
        StructuredStatement.Block block,
        bool inTry,
        HashSet<int> captured,
        HashSet<int> handlerLocals)
    {
        var changed = false;
        var builder = ImmutableArray.CreateBuilder<StructuredStatement>(block.Statements.Length);
        foreach (var stmt in block.Statements)
        {
            var next = SinkStepsInStatement(stmt, inTry, captured, handlerLocals);
            changed |= !ReferenceEquals(next, stmt);
            builder.Add(next);
        }

        return changed ? block with { Statements = builder.ToImmutable() } : block;
    }

    private static StructuredStatement SinkStepsInStatement(
        StructuredStatement stmt,
        bool inTry,
        HashSet<int> captured,
        HashSet<int> handlerLocals)
    {
        switch (stmt)
        {
            case StructuredStatement.Block blk:
                return SinkStepsInBlock(blk, inTry, captured, handlerLocals);
            case StructuredStatement.If iff:
            {
                var t = SinkStepsInBlock(iff.Then, inTry, captured, handlerLocals);
                var e = iff.Else is null ? null : SinkStepsInBlock(iff.Else, inTry, captured, handlerLocals);
                return !ReferenceEquals(t, iff.Then) || !ReferenceEquals(e, iff.Else)
                    ? iff with { Then = t, Else = e }
                    : iff;
            }
            case StructuredStatement.Try tr:
                return tr.MapBlocks(b => SinkStepsInBlock(b, inTry: true, captured, handlerLocals));
            case StructuredStatement.While w:
            {
                var body = SinkStepsInBlock(w.Body, inTry, captured, handlerLocals);
                var sunkBody = inTry ? body : TrySinkMidBodyInductionStep(body, null, captured, handlerLocals);
                return !ReferenceEquals(sunkBody, w.Body) ? w with { Body = sunkBody } : w;
            }
            case StructuredStatement.DoWhile dw:
            {
                var body = SinkStepsInBlock(dw.Body, inTry, captured, handlerLocals);
                var sunkBody = inTry ? body : TrySinkMidBodyInductionStep(body, null, captured, handlerLocals);
                return !ReferenceEquals(sunkBody, dw.Body) ? dw with { Body = sunkBody } : dw;
            }
            case StructuredStatement.For fl:
            {
                var body = SinkStepsInBlock(fl.Body, inTry, captured, handlerLocals);
                var forIterId = fl.Initializer.Target is SemanticExpression.Local l ? (int?)l.Id : null;
                var sunkBody = inTry ? body : TrySinkMidBodyInductionStep(body, forIterId, captured, handlerLocals);
                return !ReferenceEquals(sunkBody, fl.Body) ? fl with { Body = sunkBody } : fl;
            }
            default:
                return StructuredRewrite.MapBlocks(stmt, b => SinkStepsInBlock(b, inTry, captured, handlerLocals));
        }
    }

    private static StructuredStatement.Block TrySinkMidBodyInductionStep(
        StructuredStatement.Block body,
        int? forbiddenIteratorId,
        HashSet<int> captured,
        HashSet<int> handlerLocals)
    {
        var statements = body.Statements;
        if (statements.Length < 2)
        {
            return body;
        }

        var insertBefore = statements[^1] is StructuredStatement.Continue
            ? statements.Length - 1
            : statements.Length;
        if (insertBefore < 2)
        {
            return body;
        }

        for (var stepAt = 1; stepAt < insertBefore - 1; stepAt++)
        {
            if (statements[stepAt] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local n, Value: var stepRhs }
                }
                || (forbiddenIteratorId is { } fid && n.Id == fid)
                || !IsInteger(n)
                || captured.Contains(n.Id)
                || handlerLocals.Contains(n.Id)
                || !IsLocalArithmetic(stepRhs)
                || statements.Where((_, idx) => idx != stepAt).Any(s => StructuredLocalWrites.Writes(s, n.Id))
                || !statements.Take(stepAt).Any(s => StructuredLiveness.Mentions(s, n.Id)
                    || SemanticExpressionWalk.All(stepRhs).OfType<SemanticExpression.Local>().Any(dep => dep.Id != n.Id && StructuredLocalWrites.Writes(s, dep.Id))))
            {
                continue;
            }

            var expandedStep = ExpandPrefixLocalArithmetic(stepRhs, statements, stepAt);
            if (StepOf(expandedStep, n.Id) is not ({ } and not 0))
            {
                continue;
            }

            var readByStep = SemanticExpressionWalk.All(stepRhs)
                .OfType<SemanticExpression.Local>()
                .Select(l => l.Id)
                .ToHashSet();

            var tailOk = true;
            for (var idx = stepAt + 1; idx < insertBefore; idx++)
            {
                var afterStmt = statements[idx];
                if (StructuredLiveness.Mentions(afterStmt, n.Id)
                    || readByStep.Any(opId => StructuredLocalWrites.Writes(afterStmt, opId))
                    || HasLabels([afterStmt])
                    || HasOwnBreak([afterStmt])
                    || HasOwnContinue([afterStmt])
                    || ContainsNonLocalExit(afterStmt))
                {
                    tailOk = false;
                    break;
                }
            }

            if (!tailOk)
            {
                continue;
            }

            var rebuilt = ImmutableArray.CreateBuilder<StructuredStatement>(statements.Length);
            for (var idx = 0; idx < statements.Length; idx++)
            {
                if (idx == stepAt)
                {
                    continue;
                }

                if (idx == insertBefore)
                {
                    rebuilt.Add(statements[stepAt]);
                }

                rebuilt.Add(statements[idx]);
            }

            if (insertBefore == statements.Length)
            {
                rebuilt.Add(statements[stepAt]);
            }

            return body with { Statements = rebuilt.ToImmutable() };
        }

        return body;

        static SemanticExpression ExpandPrefixLocalArithmetic(
            SemanticExpression expr,
            ImmutableArray<StructuredStatement> stmts,
            int beforeIdx)
        {
            var current = expr;
            for (var pass = 0; pass < 4; pass++)
            {
                var mapped = SemanticExpressionMap.Map(current, node =>
                {
                    if (node is not SemanticExpression.Local loc)
                    {
                        return node;
                    }

                    for (var i = beforeIdx - 1; i >= 0; i--)
                    {
                        if (stmts[i] is StructuredStatement.Label)
                        {
                            break;
                        }

                        if (stmts[i] is StructuredStatement.Semantic
                            {
                                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local defLoc, Value: var defVal }
                            }
                            && defLoc.Id == loc.Id)
                        {
                            if (!Mentions(defVal, loc.Id)
                                && IsLocalArithmetic(defVal)
                                && SemanticExpressionWalk.All(defVal).OfType<SemanticExpression.Local>()
                                    .All(dep => !stmts.Skip(i + 1).Take(beforeIdx - i - 1).Any(s => StructuredLocalWrites.Writes(s, dep.Id))))
                            {
                                return defVal;
                            }

                            break;
                        }

                        if (StructuredLocalWrites.Writes(stmts[i], loc.Id))
                        {
                            break;
                        }
                    }

                    return node;
                });
                if (ReferenceEquals(mapped, current))
                {
                    break;
                }

                current = mapped;
            }

            return current;
        }

        static bool ContainsNonLocalExit(StructuredStatement statement) => statement switch
        {
            StructuredStatement.Goto => true,
            StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw } => true,
            StructuredStatement.Block blk => blk.Statements.Any(ContainsNonLocalExit),
            _ => StructuredBlocks.Children(statement).Any(ContainsNonLocalExit)
        };
    }

    private static StructuredStatement.Block WriteBackOffsetsTree(
        StructuredStatement.Block root,
        HashSet<int> captured,
        HashSet<int> writtenParams)
    {
        var methodCounts = CountLocalsIgnoringKeepAlive(root);
        StructuredStatement.Block WalkBlock(StructuredStatement.Block block)
        {
            var changedNested = false;
            var nestedBuilder = ImmutableArray.CreateBuilder<StructuredStatement>(block.Statements.Length);
            foreach (var st in block.Statements)
            {
                var mapped = StructuredRewrite.MapBlocks(st, WalkBlock);
                changedNested |= !ReferenceEquals(mapped, st);
                nestedBuilder.Add(mapped);
            }

            var currentBlock = changedNested ? block with { Statements = nestedBuilder.ToImmutable() } : block;
            var rewritten = WriteBackOffsetsInSingleBlock(currentBlock, methodCounts, captured, writtenParams);
            if (!ReferenceEquals(rewritten, currentBlock))
            {
                // Update methodCounts delta for outer blocks when inner block eliminates/rewrites locals.
                var beforeLocalCounts = CountLocalsIgnoringKeepAlive(currentBlock);
                var afterLocalCounts = CountLocalsIgnoringKeepAlive(rewritten);
                foreach (var (id, beforeCnt) in beforeLocalCounts)
                {
                    var afterCnt = afterLocalCounts.GetValueOrDefault(id);
                    var nextTotal = methodCounts.GetValueOrDefault(id) - beforeCnt + afterCnt;
                    if (nextTotal <= 0)
                    {
                        methodCounts.Remove(id);
                    }
                    else
                    {
                        methodCounts[id] = nextTotal;
                    }
                }
            }

            return rewritten;
        }

        return WalkBlock(root);
    }

    private static Dictionary<int, int> CountLocalsIgnoringKeepAlive(StructuredStatement.Block block)
    {
        var counts = new Dictionary<int, int>();
        void Walk(StructuredStatement st)
        {
            if (st is StructuredStatement.Block blk)
            {
                foreach (var item in blk.Statements) Walk(item);
                return;
            }

            if (st is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "__test.keep_alive__" }
                    }
                })
            {
                return;
            }

            if (st is StructuredStatement.For fl)
            {
                foreach (var expr in new[] { fl.Initializer.Target, fl.Initializer.Value, fl.Condition, fl.Iterator.Target, fl.Iterator.Value }
                    .Concat(fl.ExtraInitializers.IsDefaultOrEmpty ? [] : fl.ExtraInitializers.SelectMany(a => new[] { a.Target, a.Value }))
                    .Concat(fl.ExtraIterators.IsDefaultOrEmpty ? [] : fl.ExtraIterators.SelectMany(a => new[] { a.Target, a.Value })))
                {
                    foreach (var n in SemanticExpressionWalk.All(expr))
                    {
                        if (n is SemanticExpression.Local l)
                        {
                            counts[l.Id] = counts.GetValueOrDefault(l.Id) + 1;
                        }
                    }
                }

                Walk(fl.Body);
                return;
            }

            IEnumerable<SemanticExpression> headerRoots = st switch
            {
                StructuredStatement.Semantic sem => SemanticExpressionWalk.Roots(sem.Statement),
                StructuredStatement.If iff => [iff.Condition],
                StructuredStatement.While w => [w.Condition],
                StructuredStatement.DoWhile dw => [dw.Condition],
                StructuredStatement.ForEach fe => fe.Item is { } feItem ? [feItem, fe.Collection] : [fe.Collection],
                StructuredStatement.Using u => [u.Resource, u.Initializer],
                StructuredStatement.Switch sw => sw.Cases.SelectMany(c => c.Matches).Prepend(sw.Selector),
                StructuredStatement.GotoCase { CaseValue: { } cv } => [cv],
                StructuredStatement.Try tr => new[] { tr.Exception }
                    .Concat(tr.AllCatches().SelectMany(c => new[] { c.Exception, c.Filter }))
                    .Where(e => e is not null)!,
                _ => []
            };
            foreach (var root in headerRoots)
            {
                foreach (var n in SemanticExpressionWalk.All(root))
                {
                    if (n is SemanticExpression.Local l)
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

        Walk(block);
        return counts;
    }

    private static StructuredStatement.Block WriteBackOffsetsInSingleBlock(
        StructuredStatement.Block block,
        Dictionary<int, int> methodCounts,
        HashSet<int> captured,
        HashSet<int> writtenParams)
    {
        var current = block;
        for (var round = 0; round < 8; round++)
        {
            var blockCounts = CountLocalsIgnoringKeepAlive(current);
            var statements = current.Statements;
            var changedRound = false;

            for (var defPos = 0; defPos < statements.Length; defPos++)
            {
                if (statements[defPos] is not StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local offsetLoc, Value: var offsetRhs }
                    }
                    || IsPlaceholder(offsetRhs)
                    || offsetLoc.Type is not TypeConstraint.Integer { Width: (32 or 64) and var offsetWidth, IsCharacter: false }
                    || captured.Contains(offsetLoc.Id)
                    || Mentions(offsetRhs, offsetLoc.Id)
                    || blockCounts.GetValueOrDefault(offsetLoc.Id) != methodCounts.GetValueOrDefault(offsetLoc.Id)
                    || !IsValidSubscriptOffsetExpr(offsetRhs, offsetWidth, captured, writtenParams, out var operandLocals))
                {
                    continue;
                }

                // Must be the sole real definition of offsetLoc (allow hoisted placeholder declaration before defPos).
                var preMention = false;
                var placeholderIdx = -1;
                for (var pre = 0; pre < defPos; pre++)
                {
                    if (statements[pre] is StructuredStatement.Semantic
                        {
                            Statement: SemanticStatement.Assign { Target: SemanticExpression.Local pLoc, Value: var pVal }
                        }
                        && pLoc.Id == offsetLoc.Id
                        && IsPlaceholder(pVal)
                        && placeholderIdx < 0)
                    {
                        placeholderIdx = pre;
                        continue;
                    }

                    if (StructuredLiveness.Mentions(statements[pre], offsetLoc.Id))
                    {
                        preMention = true;
                        break;
                    }
                }

                if (preMention)
                {
                    continue;
                }

                var lastUsePos = -1;
                var extraWrite = false;
                for (var idx = defPos + 1; idx < statements.Length; idx++)
                {
                    if (statements[idx] is StructuredStatement.Semantic
                        {
                            Statement: SemanticStatement.Expression
                            {
                                Value: SemanticExpression.RuntimeIntrinsic { Name: "__test.keep_alive__" }
                            }
                        })
                    {
                        continue;
                    }

                    if (StructuredLocalWrites.Writes(statements[idx], offsetLoc.Id))
                    {
                        extraWrite = true;
                        break;
                    }

                    if (StructuredLiveness.Mentions(statements[idx], offsetLoc.Id))
                    {
                        lastUsePos = idx;
                    }
                }

                if (extraWrite || lastUsePos <= defPos)
                {
                    continue;
                }

                // Check no labels in (defPos..lastUsePos] and no writes to operandLocals before lastUsePos.
                var rangeValid = true;
                for (var idx = defPos + 1; idx <= lastUsePos; idx++)
                {
                    var st = statements[idx];
                    if (HasLabels([st]))
                    {
                        rangeValid = false;
                        break;
                    }

                    if (idx < lastUsePos && operandLocals.Any(opId => StructuredLocalWrites.Writes(st, opId)))
                    {
                        rangeValid = false;
                        break;
                    }
                }

                if (!rangeValid)
                {
                    continue;
                }

                // Check lastUsePos operand writes: allowed ONLY when lastUsePos is a pure local-arithmetic step of an operand local.
                var lastIsOperandStep = false;
                if (operandLocals.Any(opId => StructuredLocalWrites.Writes(statements[lastUsePos], opId)))
                {
                    if (statements[lastUsePos] is StructuredStatement.Semantic
                        {
                            Statement: SemanticStatement.Assign { Target: SemanticExpression.Local stepTarget, Value: var stepVal }
                        }
                        && operandLocals.Contains(stepTarget.Id)
                        && IsLocalArithmetic(stepVal))
                    {
                        lastIsOperandStep = true;
                    }
                    else
                    {
                        continue;
                    }
                }

                var subscriptReadCount = 0;
                var allUsesValid = true;
                for (var idx = defPos + 1; idx <= lastUsePos && allUsesValid; idx++)
                {
                    if (idx == lastUsePos && lastIsOperandStep)
                    {
                        continue;
                    }

                    ValidateSubscriptOnlyStmt(statements[idx], offsetLoc.Id, ref subscriptReadCount, ref allUsesValid);
                }

                if (!allUsesValid || subscriptReadCount == 0)
                {
                    continue;
                }

                var outBuilder = ImmutableArray.CreateBuilder<StructuredStatement>(statements.Length - 1);
                for (var idx = 0; idx < statements.Length; idx++)
                {
                    if (idx == placeholderIdx || idx == defPos)
                    {
                        continue;
                    }

                    if (idx > defPos && idx <= lastUsePos)
                    {
                        outBuilder.Add(StructuredExpressionMap.Map(
                            statements[idx],
                            expr => FoldLinearConstantAdd(
                                expr is SemanticExpression.Local l && l.Id == offsetLoc.Id ? offsetRhs : expr)));
                    }
                    else
                    {
                        outBuilder.Add(statements[idx]);
                    }
                }

                current = current with { Statements = outBuilder.ToImmutable() };
                changedRound = true;
                break;
            }

            if (!changedRound)
            {
                break;
            }
        }

        return current;
    }

    private static bool IsValidSubscriptOffsetExpr(
        SemanticExpression rhs,
        int expectedWidth,
        HashSet<int> captured,
        HashSet<int> writtenParams,
        out HashSet<int> operandLocals)
    {
        var locals = new HashSet<int>();
        var hasBaseLocal = false;
        var ok = Walk(rhs);
        operandLocals = locals;
        return ok && hasBaseLocal;

        bool Walk(SemanticExpression expr)
        {
            if (expr.Type is not TypeConstraint.Integer { Width: var w, IsCharacter: false } || w != expectedWidth)
            {
                return false;
            }

            switch (expr)
            {
                case SemanticExpression.Local loc:
                    if (captured.Contains(loc.Id))
                    {
                        return false;
                    }

                    locals.Add(loc.Id);
                    hasBaseLocal = true;
                    return true;
                case SemanticExpression.Parameter param:
                    return !writtenParams.Contains(param.Index);
                case SemanticExpression.Constant c:
                    return SemanticConstants.TryInt64(c, out _);
                case SemanticExpression.Field { Key.Name: "Length" or "max_length", Receiver: { } arrRecv }
                    when ManagedArrayType.IsArray(arrRecv.Type):
                    return CheckArrayRoot(arrRecv);
                case SemanticExpression.Call { DisplayName: "get_Length" or "Length", Arguments.IsEmpty: true, Receiver: { } arrCallRecv }
                    when ManagedArrayType.IsArray(arrCallRecv.Type):
                    return CheckArrayRoot(arrCallRecv);
                case SemanticExpression.Binary { Operator: "+" or "-", Left: var l, Right: var r }:
                    return Walk(l) && Walk(r);
                default:
                    return false;
            }
        }

        bool CheckArrayRoot(SemanticExpression root)
        {
            if (root is SemanticExpression.Local arrLoc)
            {
                if (captured.Contains(arrLoc.Id))
                {
                    return false;
                }

                locals.Add(arrLoc.Id);
                return true;
            }

            if (root is SemanticExpression.Parameter arrParam)
            {
                return !writtenParams.Contains(arrParam.Index);
            }

            return false;
        }
    }

    private static void ValidateSubscriptOnlyStmt(
        StructuredStatement stmt,
        int targetId,
        ref int subscriptReadCount,
        ref bool ok)
    {
        if (!ok)
        {
            return;
        }

        var localReads = subscriptReadCount;
        var localOk = ok;

        void CheckExpr(SemanticExpression expr, bool inSubscript)
        {
            if (!localOk)
            {
                return;
            }

            if (expr is SemanticExpression.Local loc && loc.Id == targetId)
            {
                if (!inSubscript)
                {
                    localOk = false;
                }
                else
                {
                    localReads++;
                }

                return;
            }

            if (inSubscript)
            {
                if (expr is SemanticExpression.Unary
                    {
                        Operator: "cast" or "int_convert" or "uint_convert" or "truncate" or "sign_extend" or "zero_extend",
                        Operand: var convInner
                    })
                {
                    CheckExpr(convInner, inSubscript: true);
                    return;
                }

                if (expr is SemanticExpression.Binary { Operator: "+" or "-", Left: var bl, Right: var br })
                {
                    CheckExpr(bl, inSubscript: true);
                    CheckExpr(br, inSubscript: true);
                    return;
                }
            }

            if (expr is SemanticExpression.ArrayElement el)
            {
                CheckExpr(el.Array, inSubscript: false);
                CheckExpr(el.Index, inSubscript: true);
                if (el.Second is not null)
                {
                    CheckExpr(el.Second, inSubscript: true);
                }

                if (!el.ExtraIndices.IsDefaultOrEmpty)
                {
                    foreach (var extra in el.ExtraIndices)
                    {
                        CheckExpr(extra, inSubscript: true);
                    }
                }

                return;
            }

            if (expr is SemanticExpression.Call { Receiver: { } indexerRecv, DisplayName: var dispName } call
                && dispName is "get_Item" or "set_Item")
            {
                CheckExpr(indexerRecv, inSubscript: false);
                var indexCount = dispName == "set_Item" ? Math.Max(0, call.Arguments.Length - 1) : call.Arguments.Length;
                for (var i = 0; i < call.Arguments.Length; i++)
                {
                    CheckExpr(call.Arguments[i], inSubscript: i < indexCount);
                }

                if (call.StructureReturn is not null)
                {
                    CheckExpr(call.StructureReturn, inSubscript: false);
                }

                return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expr))
            {
                CheckExpr(child, inSubscript: false);
            }
        }

        void Walk(StructuredStatement current)
        {
            if (!localOk)
            {
                return;
            }

            if (current is StructuredStatement.Block blk)
            {
                foreach (var item in blk.Statements) Walk(item);
                return;
            }

            if (current is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "__test.keep_alive__" }
                    }
                })
            {
                return;
            }

            if (current is StructuredStatement.For fl)
            {
                foreach (var e in new[] { fl.Initializer.Target, fl.Initializer.Value, fl.Condition, fl.Iterator.Target, fl.Iterator.Value }
                    .Concat(fl.ExtraInitializers.IsDefaultOrEmpty ? [] : fl.ExtraInitializers.SelectMany(a => new[] { a.Target, a.Value }))
                    .Concat(fl.ExtraIterators.IsDefaultOrEmpty ? [] : fl.ExtraIterators.SelectMany(a => new[] { a.Target, a.Value })))
                {
                    CheckExpr(e, inSubscript: false);
                }

                Walk(fl.Body);
                return;
            }

            IEnumerable<SemanticExpression> roots = current switch
            {
                StructuredStatement.Semantic sem => SemanticExpressionWalk.Roots(sem.Statement),
                StructuredStatement.If iff => [iff.Condition],
                StructuredStatement.While w => [w.Condition],
                StructuredStatement.DoWhile dw => [dw.Condition],
                StructuredStatement.ForEach fe => fe.Item is { } feItem ? [feItem, fe.Collection] : [fe.Collection],
                StructuredStatement.Using u => [u.Resource, u.Initializer],
                StructuredStatement.Switch sw => sw.Cases.SelectMany(c => c.Matches).Prepend(sw.Selector),
                StructuredStatement.GotoCase { CaseValue: { } cv } => [cv],
                StructuredStatement.Try tr => new[] { tr.Exception }
                    .Concat(tr.AllCatches().SelectMany(c => new[] { c.Exception, c.Filter }))
                    .Where(e => e is not null)!,
                _ => []
            };
            foreach (var root in roots)
            {
                CheckExpr(root, inSubscript: false);
            }

            foreach (var ch in StructuredBlocks.Children(current))
            {
                Walk(ch);
            }
        }

        Walk(stmt);
        subscriptReadCount = localReads;
        ok = localOk;
    }

    private static SemanticExpression FoldLinearConstantAdd(SemanticExpression expr)
    {
        if (expr is not SemanticExpression.Binary
            {
                Operator: ("+" or "-") and var outerOp,
                Type: TypeConstraint.Integer { Width: (32 or 64) and var width, IsCharacter: false } intType,
                Left: var outerLeft,
                Right: var outerRight
            })
        {
            return expr;
        }

        if (SemanticConstants.TryInt64(outerRight, out var c2)
            && outerLeft is SemanticExpression.Binary
            {
                Operator: ("+" or "-") and var innerOp,
                Left: var baseExpr,
                Right: var innerRight
            }
            && SemanticConstants.TryInt64(innerRight, out var c1))
        {
            var signed1 = innerOp == "+" ? (Int128)c1 : -(Int128)c1;
            var signed2 = outerOp == "+" ? (Int128)c2 : -(Int128)c2;
            var sum = signed1 + signed2;
            if (FitsIntegerConstant(intType, sum)
                && (intType.Signedness == Signedness.Unsigned
                    || (FitsIntegerConstant(intType, signed1) && FitsIntegerConstant(intType, signed2) && SameSignOrOppositeSafe(signed1, signed2, sum, width))))
            {
                if (sum == 0)
                {
                    return baseExpr;
                }

                var op = sum < 0 ? "-" : "+";
                var mag = (long)(sum < 0 ? -sum : sum);
                return new SemanticExpression.Binary(
                    op,
                    baseExpr,
                    MakeIntConstant(mag, intType, expr.Evidence),
                    intType,
                    expr.Evidence);
            }
        }

        return expr;

        static bool SameSignOrOppositeSafe(Int128 a, Int128 b, Int128 sum, int width)
        {
            var min = width == 32 ? (Int128)int.MinValue : long.MinValue;
            var max = width == 32 ? (Int128)int.MaxValue : long.MaxValue;
            // Wrapping (x + a) + b into x + (a + b) is overflow-preserving unless a and b have opposite signs and x + a could overflow!
            // When a and b have the SAME sign, if x + (a + b) doesn't overflow, x + a didn't overflow either.
            return (a >= 0 && b >= 0 && sum <= max) || (a <= 0 && b <= 0 && sum >= min);
        }
    }
}
