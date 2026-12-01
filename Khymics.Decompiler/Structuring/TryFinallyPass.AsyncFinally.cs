using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

public sealed partial class TryFinallyPass
{
    /// <summary>
    /// 识别 Roslyn 降层的 C# 6+ <c>async</c> 块内 <c>await</c>：
    /// <list type="number">
    /// <item><c>try { B } finally { await F(); }</c>（含 <c>await using</c> 的 <c>DisposeAsync()</c>）：
    /// Roslyn 降成 <c>saved = null; try { B } catch (object e) { saved = e; } F; if (saved != null) { ... ExceptionDispatchInfo.Capture(ex).Throw(); }</c>，
    /// 否则直接发射会产生非法 <c>catch (object)</c> / <c>throw object</c>（CS0155）。</item>
    /// <item><c>try { B } catch (T e) { await H(e); }</c>：
    /// Roslyn 降成 <c>mode = 0; try { B } catch (T e) { saved = e; mode = 1; } if (mode == 1) { H(saved); }</c>。</item>
    /// </list>
    /// </summary>
    private bool TryFoldAsyncTryClause(
        StructuredStatement.Try guarded,
        List<StructuredStatement> statements,
        int index,
        List<StructuredStatement> output,
        out int consumed)
    {
        consumed = 0;
        if (guarded.IsFinally || !guarded.Catches.IsDefaultOrEmpty || guarded.Finally is not null)
        {
            return false;
        }

        return TryFoldAsyncFinally(guarded, statements, index, output, out consumed)
            || TryFoldAsyncCatch(guarded, statements, index, output, out consumed);
    }

    private bool TryFoldAsyncFinally(
        StructuredStatement.Try guarded,
        List<StructuredStatement> statements,
        int index,
        List<StructuredStatement> output,
        out int consumed)
    {
        consumed = 0;
        if (!IsCatchAllType(guarded.CatchType)
            || !TryExtractPendingExceptionSave(guarded, out var savedId, out var modeId, out _)
            || savedId is not { } pendingId
            || modeId is not null)
        {
            return false;
        }

        // 若 try 体内有直接绕过后续 finally 段的 return / break / continue / 外部 goto，则不能盲目合并。
        if (BodyMayBypassFollowingFinally(guarded.Body))
        {
            return false;
        }

        // 向前找 Roslyn 生成的 `if (saved != null) { ... ExceptionDispatchInfo.Capture(ex).Throw(); }` 重抛段。
        var rethrowStart = -1;
        var rethrowEnd = -1;
        for (var i = index + 1; i < statements.Count; i++)
        {
            if (TryMatchPendingRethrow(statements, i, pendingId, out var endIdx))
            {
                rethrowStart = i;
                rethrowEnd = endIdx;
                break;
            }
        }

        if (rethrowStart <= index + 1)
        {
            return false;
        }

        var finallyStmts = statements.GetRange(index + 1, rethrowStart - (index + 1));
        if (!finallyStmts.Any(HasAwait)
            || finallyStmts.Any(stmt => MentionsLocal(stmt, pendingId))
            || finallyStmts.Any(MayJumpOutOfFinally))
        {
            return false;
        }

        // 检查紧邻 try 之前的 `saved = null` 初始清零与重抛之后的 `saved = null` 收尾。
        var seedRemoved = false;
        var seedCount = 0;
        if (output.Count > 0 && IsNullOrDefaultAssign(output[^1], pendingId))
        {
            seedRemoved = true;
            seedCount = CountLocalOccurrences(output[^1], pendingId);
        }

        var cleanupEnd = rethrowEnd;
        var cleanupCount = 0;
        if (cleanupEnd + 1 < statements.Count && IsNullOrDefaultAssign(statements[cleanupEnd + 1], pendingId))
        {
            cleanupEnd++;
            cleanupCount = CountLocalOccurrences(statements[cleanupEnd], pendingId);
        }

        var accounted = seedCount + cleanupCount + CountLocalOccurrences(guarded.Handler, pendingId);
        for (var i = rethrowStart; i <= rethrowEnd; i++)
        {
            accounted += CountLocalOccurrences(statements[i], pendingId);
        }

        if (_uses is not null && _uses.GetValueOrDefault(pendingId) != accounted)
        {
            return false;
        }

        if (seedRemoved)
        {
            output.RemoveAt(output.Count - 1);
        }

        output.Add(new StructuredStatement.Try(
            guarded.Body,
            StructuredStatementFactory.Block(finallyStmts),
            guarded.Evidence,
            Exception: null,
            CatchType: null,
            IsFinally: true));
        consumed = cleanupEnd - index;
        return true;
    }

    private bool TryFoldAsyncCatch(
        StructuredStatement.Try guarded,
        List<StructuredStatement> statements,
        int index,
        List<StructuredStatement> output,
        out int consumed)
    {
        consumed = 0;
        if (index + 1 >= statements.Count
            || !TryExtractPendingExceptionSave(guarded, out var savedId, out var modeId, out var modeConst)
            || modeId is not { } flagId
            || modeConst is not { } expectedMode
            || expectedMode == 0)
        {
            return false;
        }

        if (statements[index + 1] is not StructuredStatement.If { Else: null } dispatch
            || !IsLocalEqualsConstant(dispatch.Condition, flagId, expectedMode)
            || !HasAwait(dispatch.Then))
        {
            return false;
        }

        // 在 output 末尾找 `mode = 0`（以及可选的 `saved = null`）初始清零。
        var removeOutputCount = 0;
        var flagSeedCount = 0;
        var savedSeedCount = 0;
        var sawFlagZero = false;
        for (var back = 1; back <= 2 && output.Count - back >= 0; back++)
        {
            var prev = output[^back];
            if (!sawFlagZero && IsLocalZeroAssign(prev, flagId))
            {
                sawFlagZero = true;
                removeOutputCount = back;
                flagSeedCount += CountLocalOccurrences(prev, flagId);
                continue;
            }

            if (savedId is { } sid && IsNullOrDefaultAssign(prev, sid))
            {
                removeOutputCount = back;
                savedSeedCount += CountLocalOccurrences(prev, sid);
                continue;
            }

            break;
        }

        if (!sawFlagZero)
        {
            return false;
        }

        var flagAccounted = flagSeedCount
            + CountLocalOccurrences(guarded.Handler, flagId)
            + CountLocalOccurrencesInExpr(dispatch.Condition, flagId);
        if (_uses is not null && _uses.GetValueOrDefault(flagId) != flagAccounted)
        {
            return false;
        }

        var endIndex = index + 1;
        var savedCleanupCount = 0;
        if (savedId is { } sid2
            && endIndex + 1 < statements.Count
            && IsNullOrDefaultAssign(statements[endIndex + 1], sid2))
        {
            endIndex++;
            savedCleanupCount = CountLocalOccurrences(statements[endIndex], sid2);
        }

        if (savedId is { } sidCheck)
        {
            var savedAccounted = savedSeedCount
                + CountLocalOccurrences(guarded.Handler, sidCheck)
                + CountLocalOccurrences(dispatch.Then, sidCheck)
                + savedCleanupCount;
            if (_uses is not null && _uses.GetValueOrDefault(sidCheck) != savedAccounted)
            {
                return false;
            }
        }

        for (var r = 0; r < removeOutputCount; r++)
        {
            output.RemoveAt(output.Count - 1);
        }

        var handlerBody = dispatch.Then;
        if (savedId is { } sidReplace && guarded.Exception is { } caughtLocal)
        {
            handlerBody = ReplaceLocalInBlock(handlerBody, sidReplace, caughtLocal);
        }

        output.Add(guarded with { Handler = handlerBody });
        consumed = endIndex - index;
        return true;
    }

    private static bool TryExtractPendingExceptionSave(
        StructuredStatement.Try guarded,
        out int? savedId,
        out int? modeId,
        out long? modeValue)
    {
        savedId = null;
        modeId = null;
        modeValue = null;
        var caughtId = guarded.Exception?.Id;
        var visible = 0;
        foreach (var stmt in guarded.Handler.Statements)
        {
            if (StructuredContinuation.IsInvisible(stmt))
            {
                continue;
            }

            visible++;
            if (stmt is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                })
            {
                return false;
            }

            var peeled = PeelCastOrCopy(value);
            if (caughtId is not null && peeled is SemanticExpression.Local src && src.Id == caughtId.Value)
            {
                if (savedId is not null)
                {
                    return false;
                }

                savedId = target.Id;
                continue;
            }

            if (SemanticConstants.TryInt64(peeled, out var constant))
            {
                if (modeId is not null)
                {
                    return false;
                }

                modeId = target.Id;
                modeValue = constant;
                continue;
            }

            return false;
        }

        return visible > 0 && (savedId is not null || modeId is not null);
    }

    private static bool TryMatchPendingRethrow(
        List<StructuredStatement> statements,
        int startIndex,
        int savedId,
        out int endIndex)
    {
        endIndex = startIndex;
        var checkId = savedId;
        var ifIndex = startIndex;

        // Roslyn 有时先拷贝 `object obj = saved;` 再 `if (obj != null)`。
        if (statements[startIndex] is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local copy, Value: var rhs }
            }
            && PeelCastOrCopy(rhs) is SemanticExpression.Local src
            && src.Id == savedId
            && startIndex + 1 < statements.Count)
        {
            checkId = copy.Id;
            ifIndex = startIndex + 1;
        }

        if (statements[ifIndex] is not StructuredStatement.If { Else: null } rethrowIf
            || !IsLocalNotNullCondition(rethrowIf.Condition, checkId)
            || !IsExceptionDispatchInfoRethrowBody(rethrowIf.Then, checkId, savedId))
        {
            return false;
        }

        endIndex = ifIndex;
        return true;
    }

    private static bool IsExceptionDispatchInfoRethrowBody(StructuredStatement.Block body, int checkId, int savedId)
    {
        var aliases = new HashSet<int> { checkId, savedId };
        var sawEdiThrow = false;
        foreach (var stmt in body.Statements)
        {
            if (StructuredContinuation.IsInvisible(stmt))
            {
                continue;
            }

            switch (stmt)
            {
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value } }:
                    if (IsPureAliasOrCapture(value, aliases))
                    {
                        aliases.Add(local.Id);
                        continue;
                    }

                    return false;
                case StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: var expr } }
                    when IsEdiThrowCall(expr, aliases):
                    sawEdiThrow = true;
                    continue;
                case StructuredStatement.Semantic { Statement: SemanticStatement.Throw { Value: var thrown } }
                    when thrown is null || (PeelCastOrCopy(thrown) is SemanticExpression.Local t && aliases.Contains(t.Id)):
                    continue;
                case StructuredStatement.If { Else: null } guard
                    when IsAliasNullCheck(guard.Condition, aliases)
                        && guard.Then.Statements.Where(s => !StructuredContinuation.IsInvisible(s)).All(s =>
                            s is StructuredStatement.Semantic { Statement: SemanticStatement.Throw { Value: var tv } }
                            && tv is not null
                            && PeelCastOrCopy(tv) is SemanticExpression.Local tl
                            && aliases.Contains(tl.Id)):
                    continue;
                default:
                    return false;
            }
        }

        return sawEdiThrow;
    }

    private static bool IsPureAliasOrCapture(SemanticExpression value, HashSet<int> aliases)
    {
        var peeled = PeelCastOrCopy(value);
        if (peeled is SemanticExpression.Local loc && aliases.Contains(loc.Id))
        {
            return true;
        }

        if (peeled is SemanticExpression.Binary { Operator: "as", Left: var left }
            && PeelCastOrCopy(left) is SemanticExpression.Local asLoc
            && aliases.Contains(asLoc.Id))
        {
            return true;
        }

        if (peeled is SemanticExpression.Call call
            && (call.Method?.Name is "Capture" || call.DisplayName is "Capture" or "ExceptionDispatchInfo.Capture")
            && (call.Method?.DeclaringType.Name is "ExceptionDispatchInfo" || call.DisplayName.Contains("ExceptionDispatchInfo", StringComparison.Ordinal))
            && call.Arguments.Length == 1
            && PeelCastOrCopy(call.Arguments[0]) is SemanticExpression.Local capLoc
            && aliases.Contains(capLoc.Id))
        {
            return true;
        }

        return false;
    }

    private static bool IsEdiThrowCall(SemanticExpression expression, HashSet<int> aliases)
    {
        if (expression is not SemanticExpression.Call call
            || !(call.Method?.Name is "Throw" || call.DisplayName is "Throw" or "ExceptionDispatchInfo.Throw"))
        {
            return false;
        }

        if (call.Receiver is null)
        {
            return false;
        }

        var receiver = PeelCastOrCopy(call.Receiver);
        return (receiver is SemanticExpression.Local loc && aliases.Contains(loc.Id))
            || IsPureAliasOrCapture(receiver, aliases);
    }

    private static bool IsAliasNullCheck(SemanticExpression condition, HashSet<int> aliases)
    {
        var peeled = PeelCastOrCopy(condition);
        return peeled switch
        {
            SemanticExpression.Unary { Operator: "!", Operand: var inner } =>
                PeelCastOrCopy(inner) is SemanticExpression.Local l && aliases.Contains(l.Id),
            SemanticExpression.Binary { Operator: "==", Left: var l, Right: var r } =>
                (PeelCastOrCopy(l) is SemanticExpression.Local ll && aliases.Contains(ll.Id) && IsZeroOrNull(r))
                || (PeelCastOrCopy(r) is SemanticExpression.Local rl && aliases.Contains(rl.Id) && IsZeroOrNull(l)),
            _ => false
        };
    }

    private static bool IsLocalNotNullCondition(SemanticExpression condition, int localId)
    {
        var peeled = PeelCastOrCopy(condition);
        return peeled switch
        {
            SemanticExpression.Local loc => loc.Id == localId,
            SemanticExpression.Binary { Operator: "!=", Left: var l, Right: var r } =>
                (PeelCastOrCopy(l) is SemanticExpression.Local ll && ll.Id == localId && IsZeroOrNull(r))
                || (PeelCastOrCopy(r) is SemanticExpression.Local rl && rl.Id == localId && IsZeroOrNull(l)),
            _ => false
        };
    }

    private static bool IsLocalEqualsConstant(SemanticExpression condition, int localId, long constant)
    {
        var peeled = PeelCastOrCopy(condition);
        return peeled is SemanticExpression.Binary { Operator: "==", Left: var l, Right: var r }
            && ((PeelCastOrCopy(l) is SemanticExpression.Local ll && ll.Id == localId && SemanticConstants.TryInt64(PeelCastOrCopy(r), out var rv) && rv == constant)
                || (PeelCastOrCopy(r) is SemanticExpression.Local rl && rl.Id == localId && SemanticConstants.TryInt64(PeelCastOrCopy(l), out var lv) && lv == constant));
    }

    private static bool IsNullOrDefaultAssign(StructuredStatement statement, int localId) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
        }
        && target.Id == localId
        && IsZeroOrNull(value);

    private static bool IsLocalZeroAssign(StructuredStatement statement, int localId) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
        }
        && target.Id == localId
        && SemanticConstants.TryInt64(PeelCastOrCopy(value), out var bits)
        && bits == 0;

    private static bool IsZeroOrNull(SemanticExpression expression)
    {
        var peeled = PeelCastOrCopy(expression);
        return peeled is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
            || peeled is SemanticExpression.Constant { Value: null }
            || (SemanticConstants.TryInt64(peeled, out var bits) && bits == 0);
    }

    private static SemanticExpression PeelCastOrCopy(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary { Operator: "copy" or "cast" or "as" or "zero_extend" or "sign_extend", Operand: var inner })
        {
            expression = inner;
        }

        return expression;
    }

    private static bool HasAwait(StructuredStatement statement) =>
        StructuredExpressionWalk.All(statement).Any(node => node is SemanticExpression.Await);

    private static bool MentionsLocal(StructuredStatement statement, int localId) =>
        StructuredExpressionWalk.All(statement).Any(node => node is SemanticExpression.Local loc && loc.Id == localId);

    private static int CountLocalOccurrences(StructuredStatement statement, int localId) =>
        StructuredExpressionWalk.All(statement).Count(node => node is SemanticExpression.Local loc && loc.Id == localId);

    private static int CountLocalOccurrencesInExpr(SemanticExpression expression, int localId) =>
        SemanticExpressionWalk.All(expression).Count(node => node is SemanticExpression.Local loc && loc.Id == localId);

    private static bool BodyMayBypassFollowingFinally(StructuredStatement.Block body)
    {
        var definedLabels = new HashSet<string>(StringComparer.Ordinal);
        CollectLabels(body, definedLabels);
        return HasEscapingJump(body, definedLabels, loopDepth: 0, switchDepth: 0);

        static void CollectLabels(StructuredStatement stmt, HashSet<string> labels)
        {
            switch (stmt)
            {
                case StructuredStatement.Label label:
                    labels.Add(label.Name);
                    break;
                case StructuredStatement.Block block:
                    foreach (var s in block.Statements)
                    {
                        CollectLabels(s, labels);
                    }

                    break;
                case StructuredStatement.If conditional:
                    CollectLabels(conditional.Then, labels);
                    if (conditional.Else is { } el)
                    {
                        CollectLabels(el, labels);
                    }

                    break;
                case StructuredStatement.While w:
                    CollectLabels(w.Body, labels);
                    break;
                case StructuredStatement.DoWhile dw:
                    CollectLabels(dw.Body, labels);
                    break;
                case StructuredStatement.For f:
                    CollectLabels(f.Body, labels);
                    break;
                case StructuredStatement.ForEach fe:
                    CollectLabels(fe.Body, labels);
                    break;
                case StructuredStatement.Using u:
                    CollectLabels(u.Body, labels);
                    break;
                case StructuredStatement.Switch sw:
                    foreach (var c in sw.Cases)
                    {
                        CollectLabels(c.Body, labels);
                    }

                    if (sw.Default is { } def)
                    {
                        CollectLabels(def, labels);
                    }

                    break;
                case StructuredStatement.Try t:
                    CollectLabels(t.Body, labels);
                    CollectLabels(t.Handler, labels);
                    if (!t.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var c in t.Catches)
                        {
                            CollectLabels(c.Body, labels);
                        }
                    }

                    if (t.Finally is { } fin)
                    {
                        CollectLabels(fin, labels);
                    }

                    break;
            }
        }

        static bool HasEscapingJump(StructuredStatement stmt, HashSet<string> definedLabels, int loopDepth, int switchDepth)
        {
            switch (stmt)
            {
                case StructuredStatement.Semantic { Statement: SemanticStatement.Return }:
                    return true;
                case StructuredStatement.Break:
                    return loopDepth == 0 && switchDepth == 0;
                case StructuredStatement.Continue:
                    return loopDepth == 0;
                case StructuredStatement.Goto jump:
                    return !definedLabels.Contains(jump.TargetLabel);
                case StructuredStatement.Block block:
                    return block.Statements.Any(s => HasEscapingJump(s, definedLabels, loopDepth, switchDepth));
                case StructuredStatement.If conditional:
                    return HasEscapingJump(conditional.Then, definedLabels, loopDepth, switchDepth)
                        || (conditional.Else is { } el && HasEscapingJump(el, definedLabels, loopDepth, switchDepth));
                case StructuredStatement.While w:
                    return HasEscapingJump(w.Body, definedLabels, loopDepth + 1, switchDepth);
                case StructuredStatement.DoWhile dw:
                    return HasEscapingJump(dw.Body, definedLabels, loopDepth + 1, switchDepth);
                case StructuredStatement.For f:
                    return HasEscapingJump(f.Body, definedLabels, loopDepth + 1, switchDepth);
                case StructuredStatement.ForEach fe:
                    return HasEscapingJump(fe.Body, definedLabels, loopDepth + 1, switchDepth);
                case StructuredStatement.Using u:
                    return HasEscapingJump(u.Body, definedLabels, loopDepth, switchDepth);
                case StructuredStatement.Switch sw:
                    return sw.Cases.Any(c => HasEscapingJump(c.Body, definedLabels, loopDepth, switchDepth + 1))
                        || (sw.Default is { } def && HasEscapingJump(def, definedLabels, loopDepth, switchDepth + 1));
                case StructuredStatement.Try t:
                    return HasEscapingJump(t.Body, definedLabels, loopDepth, switchDepth)
                        || HasEscapingJump(t.Handler, definedLabels, loopDepth, switchDepth)
                        || (!t.Catches.IsDefaultOrEmpty && t.Catches.Any(c => HasEscapingJump(c.Body, definedLabels, loopDepth, switchDepth)))
                        || (t.Finally is { } fin && HasEscapingJump(fin, definedLabels, loopDepth, switchDepth));
                default:
                    return false;
            }
        }
    }

    private static bool MayJumpOutOfFinally(StructuredStatement stmt) =>
        stmt is StructuredStatement.Goto or StructuredStatement.Label or StructuredStatement.Break or StructuredStatement.Continue
        || stmt is StructuredStatement.Semantic { Statement: SemanticStatement.Return }
        || (stmt is StructuredStatement.Block block && block.Statements.Any(MayJumpOutOfFinally))
        || (stmt is StructuredStatement.If conditional && (MayJumpOutOfFinally(conditional.Then) || (conditional.Else is { } el && MayJumpOutOfFinally(el))));

    private static StructuredStatement.Block ReplaceLocalInBlock(StructuredStatement.Block block, int fromId, SemanticExpression.Local toLocal)
    {
        SemanticExpression MapExpr(SemanticExpression expr) =>
            SemanticExpressionMap.Map(expr, node => node is SemanticExpression.Local loc && loc.Id == fromId ? toLocal : node);

        SemanticStatement.Assign MapAssign(SemanticStatement.Assign a) =>
            (SemanticStatement.Assign)SemanticExpressionMap.Map(a, node => node is SemanticExpression.Local loc && loc.Id == fromId ? toLocal : node);

        StructuredStatement MapStmt(StructuredStatement stmt) => stmt switch
        {
            StructuredStatement.Semantic sem => sem with { Statement = SemanticExpressionMap.Map(sem.Statement, node => node is SemanticExpression.Local loc && loc.Id == fromId ? toLocal : node) },
            StructuredStatement.Block b => StructuredStatementFactory.Block(b.Statements.Select(MapStmt)),
            StructuredStatement.If c => c with { Condition = MapExpr(c.Condition), Then = (StructuredStatement.Block)MapStmt(c.Then), Else = c.Else is { } el ? (StructuredStatement.Block)MapStmt(el) : null },
            StructuredStatement.While w => w with { Condition = MapExpr(w.Condition), Body = (StructuredStatement.Block)MapStmt(w.Body) },
            StructuredStatement.DoWhile dw => dw with { Condition = MapExpr(dw.Condition), Body = (StructuredStatement.Block)MapStmt(dw.Body) },
            StructuredStatement.For f => f with
            {
                Initializer = f.Initializer is { } init ? MapAssign(init) : null,
                Condition = f.Condition is { } cond ? MapExpr(cond) : null,
                Iterator = f.Iterator is { } iter ? MapAssign(iter) : null,
                Body = (StructuredStatement.Block)MapStmt(f.Body)
            },
            StructuredStatement.ForEach fe => fe with { Collection = MapExpr(fe.Collection), Body = (StructuredStatement.Block)MapStmt(fe.Body) },
            StructuredStatement.Using u => u with
            {
                Resource = u.Resource.Id == fromId ? toLocal : u.Resource,
                Body = (StructuredStatement.Block)MapStmt(u.Body)
            },
            StructuredStatement.Switch sw => sw with
            {
                Selector = MapExpr(sw.Selector),
                Cases = [.. sw.Cases.Select(c => c with { Body = (StructuredStatement.Block)MapStmt(c.Body) })],
                Default = sw.Default is { } def ? (StructuredStatement.Block)MapStmt(def) : null
            },
            StructuredStatement.Try t => t with
            {
                Body = (StructuredStatement.Block)MapStmt(t.Body),
                Handler = (StructuredStatement.Block)MapStmt(t.Handler),
                Catches = t.Catches.IsDefault ? t.Catches : [.. t.Catches.Select(c => c with { Filter = c.Filter is { } flt ? MapExpr(flt) : null, Body = (StructuredStatement.Block)MapStmt(c.Body) })],
                Finally = t.Finally is { } fin ? (StructuredStatement.Block)MapStmt(fin) : null
            },
            _ => stmt
        };

        return (StructuredStatement.Block)MapStmt(block);
    }
}
