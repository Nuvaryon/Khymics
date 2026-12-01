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
    private const string Allocate = "call.__cxa_allocate_exception";
    private const string CxxThrow = "call.__cxa_throw";

    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body, activeCatch: (false, null));
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        (bool InCatch, int? ExceptionId) activeCatch)
    {
        var statements = block.Statements
            .Select(statement => MapChild(statement, activeCatch))
            .ToList();
        for (var index = 0; index < statements.Count; index++)
        {
            if (!IsAllocation(statements[index]))
            {
                continue;
            }

            var next = index + 1;
            while (next < statements.Count && StructuredContinuation.IsInvisible(statements[next]))
            {
                next++;
            }

            if (next < statements.Count && Thrown(statements[next], activeCatch) is { } rewritten)
            {
                statements[next] = rewritten;
                statements.RemoveAt(index);
                index--;
            }
        }

        return statements.Count == block.Statements.Length
            && statements.Zip(block.Statements).All(pair => ReferenceEquals(pair.First, pair.Second))
                ? block
                : StructuredStatementFactory.Block(statements);
    }

    private static StructuredStatement MapChild(
        StructuredStatement statement,
        (bool InCatch, int? ExceptionId) activeCatch)
    {
        if (statement is StructuredStatement.Try guarded)
        {
            var body = RewriteBlock(guarded.Body, activeCatch);
            if (!guarded.Catches.IsDefaultOrEmpty)
            {
                var catches = guarded.Catches.Select(c =>
                {
                    // C# 裸 `throw;` 永远重抛最内层 catch 捕获的异常，不可沿用外层 catch 异常集把 `throw outerEx;` 改错；
                    // 若 catch 体内重新给异常变量赋了值（`ex = new Wrapped(ex); throw ex;`），也绝不能改成裸 `throw;`！
                    var exId = c.Exception is { Id: var cid } && !StructuredLocalWrites.Writes(c.Body, cid) ? cid : (int?)null;
                    var innerCatch = (InCatch: true, ExceptionId: exId);
                    return c with { Body = RewriteBlock(c.Body, innerCatch) };
                }).ToImmutableArray();
                var fin = guarded.Finally is { } f ? RewriteBlock(f, (false, null)) : null;
                return guarded with { Body = body, Catches = catches, Finally = fin };
            }

            var handlerExId = !guarded.IsFinally && guarded.Exception is { Id: var hid } && !StructuredLocalWrites.Writes(guarded.Handler, hid)
                ? hid
                : (int?)null;
            var handlerCatch = guarded.IsFinally
                ? (InCatch: false, ExceptionId: (int?)null)
                : (InCatch: true, ExceptionId: handlerExId);
            var handler = RewriteBlock(guarded.Handler, handlerCatch);
            var extraFin = guarded.Finally is { } ef ? RewriteBlock(ef, (false, null)) : null;
            return guarded with { Body = body, Handler = handler, Finally = extraFin };
        }

        return StructuredRewrite.MapChildren(
            statement,
            JumpScope.Root(null),
            (child, _) => RewriteBlock(child, activeCatch));
    }

    private static bool IsAllocation(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: Allocate } }
        };

    /// <summary>这句就是那次 <c>__cxa_throw</c>，或是首句为它的 try（抛出经过的落地点）：仅当重抛的是最内层 catch 捕获的异常时，发出 C# 裸重抛 <c>throw;</c> 以保留原始调用栈。</summary>
    private static StructuredStatement? Thrown(
        StructuredStatement statement,
        (bool InCatch, int? ExceptionId) activeCatch,
        int depth = 0)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic { Name: CxxThrow, Arguments: [var thrown, _, _] }
                    } cxxThrow
                } semantic when thrown is not SemanticExpression.Constant:
            {
                var isBareRethrow = activeCatch.InCatch
                    && ((thrown is SemanticExpression.Local loc && activeCatch.ExceptionId == loc.Id)
                        || thrown is SemanticExpression.RuntimeIntrinsic { Name: StructuredCxxPersonality.CaughtExceptionName });
                return semantic with
                {
                    Statement = new SemanticStatement.Throw(thrown, cxxThrow.Evidence)
                    {
                        IsRethrow = isBareRethrow
                    }
                };
            }
            case StructuredStatement.Try guarded when depth < 4:
            {
                var body = guarded.Body.Statements;
                var first = 0;
                while (first < body.Length && StructuredContinuation.IsInvisible(body[first]))
                {
                    first++;
                }

                return first < body.Length && Thrown(body[first], activeCatch, depth + 1) is { } inner
                    ? guarded with { Body = StructuredStatementFactory.Block(body.SetItem(first, inner)) }
                    : null;
            }

            default:
                return null;
        }
    }
}
