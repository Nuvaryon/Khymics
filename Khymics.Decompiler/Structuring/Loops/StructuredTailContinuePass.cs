using System.Collections.Immutable;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 删掉落在循环体「尾位置」上的 <c>continue</c>：从那里往下落，走到的就是下一圈（while 回头测条件、
/// for 走步进、do-while 测条件、foreach 取下一个），与 continue 同一处。尾位置沿语句表末尾往外传：
/// 块的最后一句、if 两臂、try 体与 catch 体（落出去就是 try 之后）、finally 包着的 try 体（continue 也要先跑
/// finally）、using 体。switch 分支不传（C# 不许落出分支）。判据只看结构位置。
/// </summary>
public sealed class StructuredTailContinuePass : IControlFlowRewrite
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return Block(body, tail: false);
    }

    private static StructuredStatement.Block Block(StructuredStatement.Block block, bool tail)
    {
        var original = block;
        // 尾位置上的 `if (c) continue; break;` 就是 `if (!c) break;`：落下去正好是下一圈（do-while 这才认得出来）。
        if (tail
            && block.Statements is [.., StructuredStatement.If { Then.Statements: [StructuredStatement.Continue], Else: null } test, StructuredStatement.Break exit])
        {
            block = block with
            {
                Statements =
                [
                    .. block.Statements[..^2],
                    test with { Condition = StructuredStatementFactory.Negate(test.Condition), Then = StructuredStatementFactory.Block([exit]) }
                ]
            };
        }

        var last = StructuredContinuation.PreviousVisible(block.Statements, block.Statements.Length);
        var output = new List<StructuredStatement>(block.Statements.Length);
        var changed = false;
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = block.Statements[index];
            var atTail = tail && index == last;
            if (atTail && statement is StructuredStatement.Continue)
            {
                changed = true;
                continue;
            }

            var next = Statement(statement, atTail);
            changed |= !ReferenceEquals(next, statement);
            output.Add(next);
        }

        return changed || output.Count != original.Statements.Length ? StructuredStatementFactory.Block(output) : original;
    }

    private static StructuredStatement Statement(StructuredStatement statement, bool tail)
    {
        switch (statement)
        {
            case StructuredStatement.Block nested:
                return Block(nested, tail);
            case StructuredStatement.If conditional:
            {
                var then = Block(conditional.Then, tail);
                var otherwise = conditional.Else is { } elseBlock ? Block(elseBlock, tail) : null;
                return ReferenceEquals(then, conditional.Then) && ReferenceEquals(otherwise, conditional.Else)
                    ? statement
                    : conditional with { Then = then, Else = otherwise };
            }

            case StructuredStatement.Try guarded:
            {
                var body = Block(guarded.Body, tail);
                // finally / fault 体里的 continue 不能跳出到外层循环；只看 catch 体。
                var handler = guarded.IsFinally || guarded.IsFault
                    ? Block(guarded.Handler, tail: false)
                    : Block(guarded.Handler, tail);
                var catches = guarded.Catches;
                var catchesChanged = false;
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    var builder = ImmutableArray.CreateBuilder<StructuredStatement.CatchClause>(guarded.Catches.Length);
                    foreach (var clause in guarded.Catches)
                    {
                        var cb = Block(clause.Body, tail);
                        catchesChanged |= !ReferenceEquals(cb, clause.Body);
                        builder.Add(ReferenceEquals(cb, clause.Body) ? clause : clause with { Body = cb });
                    }

                    catches = builder.MoveToImmutable();
                }

                var fin = guarded.Finally is { } finallyBlock ? Block(finallyBlock, tail: false) : null;
                return ReferenceEquals(body, guarded.Body)
                    && ReferenceEquals(handler, guarded.Handler)
                    && !catchesChanged
                    && ReferenceEquals(fin, guarded.Finally)
                    ? statement
                    : guarded with { Body = body, Handler = handler, Catches = catches, Finally = fin };
            }

            case StructuredStatement.Using resource:
                return Block(resource.Body, tail) is var usingBody && ReferenceEquals(usingBody, resource.Body)
                    ? statement
                    : resource with { Body = usingBody };
            case StructuredStatement.While loop:
                return Block(loop.Body, tail: true) is var whileBody && ReferenceEquals(whileBody, loop.Body)
                    ? statement
                    : loop with { Body = whileBody };
            case StructuredStatement.DoWhile loop:
                return Block(loop.Body, tail: true) is var doBody && ReferenceEquals(doBody, loop.Body)
                    ? statement
                    : loop with { Body = doBody };
            case StructuredStatement.For loop:
                return Block(loop.Body, tail: true) is var forBody && ReferenceEquals(forBody, loop.Body)
                    ? statement
                    : loop with { Body = forBody };
            case StructuredStatement.ForEach loop:
                return Block(loop.Body, tail: true) is var eachBody && ReferenceEquals(eachBody, loop.Body)
                    ? statement
                    : loop with { Body = eachBody };
            case StructuredStatement.Switch selection:
            {
                // 分支末尾不是尾位置；分支里的循环照常处理。
                var casesChanged = false;
                var builder = ImmutableArray.CreateBuilder<StructuredStatement.SwitchCase>(selection.Cases.Length);
                foreach (var item in selection.Cases)
                {
                    var body = Block(item.Body, tail: false);
                    casesChanged |= !ReferenceEquals(body, item.Body);
                    builder.Add(ReferenceEquals(body, item.Body) ? item : item with { Body = body });
                }

                var fallback = Block(selection.Default, tail: false);
                return !casesChanged && ReferenceEquals(fallback, selection.Default)
                    ? statement
                    : selection with { Cases = builder.MoveToImmutable(), Default = fallback };
            }

            default:
                return statement;
        }
    }
}
