using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 结构化之后还留在可见代码里的 C++ 抛出：<c>__cxa_allocate_exception(8)</c> 分一块装 <c>Il2CppExceptionWrapper</c>（里面只有托管异常指针），
/// 把异常对象写进去，<c>__cxa_throw(包装, typeinfo, 析构)</c> 抛出——il2cpp 内联地重新抛出一个托管异常（finally 末尾重抛挂起的异常、
/// catch 里的 <c>throw;</c>）就是这一对。写进包装的值已由 <see cref="Semantics.StackSlotForwarding"/> 转发到 <c>__cxa_throw</c>
/// 的首个实参上，分配的结果没人再读（只剩一句调用）：首个实参就是抛出的托管异常，写成 <c>throw e;</c>。
/// 抛出若经过一层落地点（foreach 的 finally：<c>try { __cxa_throw(…) } catch { e.Dispose(); throw; }</c>），分配后紧跟的是那个 try，
/// 抛出在它体里的第一句。能收成 try/finally、catch 的那些已经由落地点与 finally 的趟剥掉（它们按 <c>__cxa_throw</c> 臂认），这里只收剩下的。
/// sanandreas VehicleDamage、game_3 PrivacyManager / Interstitial、game_4 AndroidTools 各一处。
/// </summary>
public sealed class StructuredCxaRethrowPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var captured = StructuredLiveness.CollectCaptured(body);
        return RewriteBlock(body, activeCatch: (false, null), captured, enclosingHandlers: []);
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        (bool InCatch, int? ExceptionId) activeCatch,
        HashSet<int> captured,
        ImmutableArray<StructuredStatement.Block> enclosingHandlers)
    {
        var statements = block.Statements
            .Select(statement => MapChild(statement, activeCatch, captured, enclosingHandlers))
            .ToList();
        for (var index = 0; index < statements.Count; index++)
        {
            if (!IsAllocation(statements[index], out var allocId))
            {
                continue;
            }

            var next = index + 1;
            while (next < statements.Count && StructuredContinuation.IsInvisible(statements[next]))
            {
                next++;
            }

            if (next >= statements.Count)
            {
                continue;
            }

            if (allocId is null)
            {
                if (Thrown(statements[next], activeCatch, expectedAllocId: null, overrideThrown: null, enclosingHandlers) is { } rewritten)
                {
                    statements[next] = rewritten;
                    statements.RemoveAt(index);
                    index--;
                }

                continue;
            }

            var skippedCopyIdx = -1;
            if (allocId is not null
                && statements[next] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local copyTgt,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "caught.exception" } or SemanticExpression.Local
                    }
                }
                && copyTgt.Id != allocId.Value)
            {
                var afterCopy = next + 1;
                while (afterCopy < statements.Count && StructuredContinuation.IsInvisible(statements[afterCopy]))
                {
                    afterCopy++;
                }

                if (afterCopy < statements.Count
                    && statements[afterCopy] is StructuredStatement.Semantic { Statement: var candStore }
                    && StructuredCxxPersonality.TryMatchAllocStore(candStore, out _, out var candDst)
                    && candDst.Id == allocId.Value)
                {
                    skippedCopyIdx = next;
                    next = afterCopy;
                }
            }

            if (statements[next] is StructuredStatement.Semantic { Statement: var storeSem }
                && StructuredCxxPersonality.TryMatchAllocStore(storeSem, out var storedEx, out var dst)
                && dst.Id == allocId.Value
                && storedEx is not SemanticExpression.Constant
                && !MentionsLocal(storedEx, allocId.Value)
                && !captured.Contains(allocId.Value)
                && !enclosingHandlers.Any(h => StructuredLiveness.Mentions(h, allocId.Value)))
            {
                var throwIdx = next + 1;
                while (throwIdx < statements.Count && StructuredContinuation.IsInvisible(statements[throwIdx]))
                {
                    throwIdx++;
                }

                if (throwIdx < statements.Count
                    && Thrown(statements[throwIdx], activeCatch, allocId.Value, storedEx, enclosingHandlers) is { } rewritten
                    && (!StructuredContinuation.CanCompleteNormally(rewritten) || !ReadAfterBeforeAssign(statements, throwIdx + 1, allocId.Value)))
                {
                    statements[throwIdx] = rewritten;
                    statements.RemoveAt(next);
                    if (skippedCopyIdx >= 0 && !ReadAfterBeforeAssign(statements, skippedCopyIdx + 1, ((SemanticExpression.Local)((SemanticStatement.Assign)((StructuredStatement.Semantic)statements[skippedCopyIdx]).Statement).Target).Id))
                    {
                        statements.RemoveAt(skippedCopyIdx);
                    }
                    statements.RemoveAt(index);
                    index--;
                }
            }
        }

        return statements.Count == block.Statements.Length
            && statements.Zip(block.Statements).All(pair => ReferenceEquals(pair.First, pair.Second))
                ? block
                : StructuredStatementFactory.Block(statements);
    }

    private static StructuredStatement MapChild(
        StructuredStatement statement,
        (bool InCatch, int? ExceptionId) activeCatch,
        HashSet<int> captured,
        ImmutableArray<StructuredStatement.Block> enclosingHandlers)
    {
        if (statement is StructuredStatement.Try guarded)
        {
            var bodyHandlers = ImmutableArray.CreateBuilder<StructuredStatement.Block>(enclosingHandlers.Length + 2);
            bodyHandlers.AddRange(enclosingHandlers);
            if (!guarded.Catches.IsDefaultOrEmpty)
            {
                foreach (var c in guarded.Catches)
                {
                    bodyHandlers.Add(c.Body);
                }
            }
            else if (!guarded.IsFinally)
            {
                bodyHandlers.Add(guarded.Handler);
            }

            if (guarded.EffectiveFinally is { } finBlock)
            {
                bodyHandlers.Add(finBlock);
            }

            var catchHandlers = enclosingHandlers;
            if (guarded.Finally is { } outerFin)
            {
                catchHandlers = catchHandlers.Add(outerFin);
            }

            var body = RewriteBlock(guarded.Body, activeCatch, captured, bodyHandlers.ToImmutable());
            if (!guarded.Catches.IsDefaultOrEmpty)
            {
                var catches = guarded.Catches.Select(c =>
                {
                    // C# 裸 `throw;` 永远重抛最内层 catch 捕获的异常，不可沿用外层 catch 异常集把 `throw outerEx;` 改错；
                    // 若 catch 体内重新给异常变量赋了值（`ex = new Wrapped(ex); throw ex;`），也绝不能改成裸 `throw;`！
                    var exId = c.Exception is { Id: var cid } && !ExceptionOverwritten(c.Body, cid) ? cid : (int?)null;
                    var innerCatch = (InCatch: true, ExceptionId: exId);
                    return c with { Body = RewriteBlock(c.Body, innerCatch, captured, catchHandlers) };
                }).ToImmutableArray();
                var fin = guarded.Finally is { } f ? RewriteBlock(f, (false, null), captured, enclosingHandlers) : null;
                return guarded with { Body = body, Catches = catches, Finally = fin };
            }

            var handlerExId = !guarded.IsFinally && guarded.Exception is { Id: var hid } && !ExceptionOverwritten(guarded.Handler, hid)
                ? hid
                : (int?)null;
            var handlerCatch = guarded.IsFinally
                ? (InCatch: false, ExceptionId: (int?)null)
                : (InCatch: true, ExceptionId: handlerExId);
            var handler = RewriteBlock(guarded.Handler, handlerCatch, captured, guarded.IsFinally ? enclosingHandlers : catchHandlers);
            var extraFin = guarded.Finally is { } ef ? RewriteBlock(ef, (false, null), captured, enclosingHandlers) : null;
            return guarded with { Body = body, Handler = handler, Finally = extraFin };
        }

        return StructuredRewrite.MapChildren(
            statement,
            JumpScope.Root(null),
            (child, _) => RewriteBlock(child, activeCatch, captured, enclosingHandlers));
    }

    private static bool IsAllocation(StructuredStatement statement, out int? allocId)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression { Value: var expr }
            } when StructuredCxxPersonality.IsCxa(expr, "allocate_exception"):
                allocId = null;
                return true;
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local alloc,
                    Value: var val
                }
            } when StructuredCxxPersonality.IsCxa(val, "allocate_exception"):
                allocId = alloc.Id;
                return true;
            default:
                allocId = null;
                return false;
        }
    }

    /// <summary>这句就是那次 <c>__cxa_throw</c>，或是首句为它的 try（抛出经过的落地点）：仅当重抛的是最内层 catch 捕获的异常时，发出 C# 裸重抛 <c>throw;</c> 以保留原始调用栈。</summary>
    private static StructuredStatement? Thrown(
        StructuredStatement statement,
        (bool InCatch, int? ExceptionId) activeCatch,
        int? expectedAllocId,
        SemanticExpression? overrideThrown,
        ImmutableArray<StructuredStatement.Block> enclosingHandlers,
        int depth = 0)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression { Value: var expr } cxxThrow
                } semantic
                when StructuredCxxPersonality.TryGetCxaThrowFirstArg(expr, out var arg0):
            {
                if (expectedAllocId is { } allocId)
                {
                    if (arg0 is not SemanticExpression.Local loc || loc.Id != allocId || OtherArgsMentionLocal(expr, allocId))
                    {
                        return null;
                    }
                }
                else if (arg0 is SemanticExpression.Constant)
                {
                    return null;
                }

                var thrown = overrideThrown ?? arg0;
                var isBareRethrow = activeCatch.InCatch
                    && ((thrown is SemanticExpression.Local tloc && activeCatch.ExceptionId == tloc.Id)
                        || thrown is SemanticExpression.RuntimeIntrinsic { Name: StructuredCxxPersonality.CaughtExceptionName });
                return semantic with
                {
                    Statement = new SemanticStatement.Throw(thrown, cxxThrow.Evidence)
                    {
                        IsRethrow = isBareRethrow
                    }
                };
            }
            case StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Throw { IsRethrow: false, Value: { } alreadyThrown } throwStmt
                } semanticThrow
                when expectedAllocId is { } allocId2
                     && PeelThrownLocal(alreadyThrown) is { Id: var lid } && lid == allocId2:
            {
                var thrown = overrideThrown ?? alreadyThrown;
                var isBareRethrow = activeCatch.InCatch
                    && ((thrown is SemanticExpression.Local tloc && activeCatch.ExceptionId == tloc.Id)
                        || thrown is SemanticExpression.RuntimeIntrinsic { Name: StructuredCxxPersonality.CaughtExceptionName });
                return semanticThrow with
                {
                    Statement = new SemanticStatement.Throw(thrown, throwStmt.Evidence)
                    {
                        IsRethrow = isBareRethrow
                    }
                };
            }
            case StructuredStatement.Try guarded when depth < 4:
            {
                if (expectedAllocId is { } allocId)
                {
                    if (guarded.AllCatches().Any(c => StructuredLiveness.Mentions(c.Body, allocId) || (c.Filter is { } flt && MentionsLocal(flt, allocId)))
                        || (guarded.EffectiveFinally is { } fin && StructuredLiveness.Mentions(fin, allocId)))
                    {
                        return null;
                    }
                }

                var body = guarded.Body.Statements;
                var first = 0;
                while (first < body.Length && StructuredContinuation.IsInvisible(body[first]))
                {
                    first++;
                }

                return first < body.Length && Thrown(body[first], activeCatch, expectedAllocId, overrideThrown, enclosingHandlers, depth + 1) is { } inner
                    ? guarded with { Body = StructuredStatementFactory.Block(body.SetItem(first, inner)) }
                    : null;
            }

            default:
                return null;
        }
    }

    private static SemanticExpression.Local? PeelThrownLocal(SemanticExpression expr)
    {
        while (expr is SemanticExpression.Unary { Operator: "cast" or "as" or "from_pointer" or "to_pointer", Operand: var inner })
        {
            expr = inner;
        }

        return expr as SemanticExpression.Local;
    }

    private static bool ExceptionOverwritten(StructuredStatement statement, int exceptionId) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: var stmt }
                when StructuredCxxPersonality.TryMatchAllocStore(stmt, out var stored, out var dst)
                     && dst.Id != exceptionId =>
                StructuredLocalWrites.Writes(stored, exceptionId),
            StructuredStatement.Semantic { Statement: var stmt } =>
                StructuredLocalWrites.Writes(stmt, exceptionId),
            StructuredStatement.Block block =>
                block.Statements.Any(item => ExceptionOverwritten(item, exceptionId)),
            StructuredStatement.If conditional =>
                StructuredLocalWrites.Writes(conditional.Condition, exceptionId)
                || ExceptionOverwritten(conditional.Then, exceptionId)
                || (conditional.Else is { } otherwise && ExceptionOverwritten(otherwise, exceptionId)),
            StructuredStatement.While loop =>
                StructuredLocalWrites.Writes(loop.Condition, exceptionId) || ExceptionOverwritten(loop.Body, exceptionId),
            StructuredStatement.DoWhile loop =>
                StructuredLocalWrites.Writes(loop.Condition, exceptionId) || ExceptionOverwritten(loop.Body, exceptionId),
            StructuredStatement.For loop =>
                StructuredLocalWrites.Writes(loop.Initializer, exceptionId)
                || (!loop.ExtraInitializers.IsDefaultOrEmpty && loop.ExtraInitializers.Any(e => StructuredLocalWrites.Writes(e, exceptionId)))
                || StructuredLocalWrites.Writes(loop.Condition, exceptionId)
                || StructuredLocalWrites.Writes(loop.Iterator, exceptionId)
                || (!loop.ExtraIterators.IsDefaultOrEmpty && loop.ExtraIterators.Any(e => StructuredLocalWrites.Writes(e, exceptionId)))
                || ExceptionOverwritten(loop.Body, exceptionId),
            StructuredStatement.ForEach loop =>
                (loop.Item is { Id: var itemId } && itemId == exceptionId)
                || StructuredLocalWrites.Writes(loop.Collection, exceptionId)
                || ExceptionOverwritten(loop.Body, exceptionId),
            StructuredStatement.Using scope =>
                scope.Resource.Id == exceptionId
                || StructuredLocalWrites.Writes(scope.Initializer, exceptionId)
                || ExceptionOverwritten(scope.Body, exceptionId),
            StructuredStatement.Switch selection =>
                StructuredLocalWrites.Writes(selection.Selector, exceptionId)
                || selection.Cases.Any(arm =>
                    arm.Matches.Any(m => StructuredLocalWrites.Writes(m, exceptionId))
                    || ExceptionOverwritten(arm.Body, exceptionId))
                || ExceptionOverwritten(selection.Default, exceptionId),
            StructuredStatement.Try guarded =>
                (guarded.Exception is { Id: var ge } && ge == exceptionId)
                || ExceptionOverwritten(guarded.Body, exceptionId)
                || ExceptionOverwritten(guarded.Handler, exceptionId)
                || (!guarded.Catches.IsDefaultOrEmpty && guarded.Catches.Any(c =>
                    (c.Exception is { Id: var ce } && ce == exceptionId)
                    || (c.Filter is { } cf && StructuredLocalWrites.Writes(cf, exceptionId))
                    || ExceptionOverwritten(c.Body, exceptionId)))
                || (guarded.Finally is { } fin && ExceptionOverwritten(fin, exceptionId)),
            _ => StructuredLocalWrites.Writes(statement, exceptionId)
        };

    private static bool MentionsLocal(SemanticExpression expression, int localId) =>
        SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Local l && l.Id == localId);

    private static bool OtherArgsMentionLocal(SemanticExpression expr, int localId)
    {
        var args = expr switch
        {
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Arguments,
            SemanticExpression.Call call => call.Arguments,
            _ => ImmutableArray<SemanticExpression>.Empty
        };
        for (var i = 1; i < args.Length; i++)
        {
            if (MentionsLocal(args[i], localId))
            {
                return true;
            }
        }

        return false;
    }

    private static bool ReadAfterBeforeAssign(IReadOnlyList<StructuredStatement> statements, int start, int localId)
    {
        for (var index = start; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                }
                && target.Id == localId)
            {
                return MentionsLocal(value, localId);
            }

            if (StructuredLiveness.Mentions(statements[index], localId))
            {
                return true;
            }
        }

        return false;
    }
}
