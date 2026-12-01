using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 出口是 return 的无条件循环交给 break 形的循环识别。clang 把计数循环的早退与走完都编成 return
/// （g2 UINavbar.GetItemCenterX：<c>while (true) { …; if (index == i) break; …; i++; if (n != i) continue; return x; } return center;</c>，
/// 源码 <c>for (int i = 0; i &lt; items.Length; i++) { …; if (i == index) return center; x = …; } return x;</c>）。
/// 体末是 <c>if (c) continue; return R;</c> 或 <c>if (!c) return R;</c>（走完的出口）时：
/// <list type="number">
/// <item>本循环还有一处 break（if 里的早退，不在内层循环 / switch / try 里）、循环后紧接 <c>return E;</c>（E 是局部 / 形参 / 常量，或不带值）：
/// break 落到的就是这句，原地写成 <c>return E;</c>——之间什么也不执行，E 求值的时刻不变；循环后那句从此走不到，删掉。
/// 几处 break 共用的续流不抄成几份。</item>
/// <item>本循环里没有 break 了：体末写成 <c>if (!c) break;</c>，<c>return R;</c> 挪到循环后面（出口只这一处，挪出去还是那一刻求值）。</item>
/// </list>
/// 之后 <c>while (true) { S; if (!c) break; }</c> 由 do-while / for 识别收走（LFTR 的 <c>i != max(n, 0)</c> 与入口守卫也在那里收回）。
/// 体末不是这个形状的循环不动：它的 break 是循环本来的出口，换成 return 只会让循环识别认不出（<c>while (t &lt; end) yield return null;</c>）。
/// </summary>
public sealed class StructuredLoopReturnExitPass : IControlFlowRewrite
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return Block(body);
    }

    private static StructuredStatement.Block Block(StructuredStatement.Block block)
    {
        var changed = false;
        var output = new List<StructuredStatement>(block.Statements.Length);
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = Statement(block.Statements[index]);
            changed |= !ReferenceEquals(statement, block.Statements[index]);
            if (statement is not StructuredStatement.While { Condition: SemanticExpression.Constant { Value: true } } loop
                || TailExit(loop.Body) is not { } tail)
            {
                output.Add(statement);
                continue;
            }

            var follow = index + 1 < block.Statements.Length ? block.Statements[index + 1] : null;
            var body = loop.Body;
            if (Breaks(body) == 1
                && follow is StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: null or SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant } })
            {
                body = ReplaceBreaks(body, follow);
                index++;
            }

            if (Breaks(body) != 0)
            {
                output.Add(statement);
                continue;
            }

            output.Add(loop with
            {
                Body = StructuredStatementFactory.Block(
                [
                    .. body.Statements[..^tail.Statements],
                    new StructuredStatement.If(
                        tail.Leaving,
                        StructuredStatementFactory.Block([new StructuredStatement.Break(tail.Leaving.Evidence)]),
                        null,
                        tail.Leaving.Evidence)
                ])
            });
            output.Add(tail.Exit);
            changed = true;
        }

        return changed ? StructuredStatementFactory.Block(output) : block;
    }

    /// <summary>
    /// 体末走完循环的那个出口：<c>if (c) continue; return R;</c>，或回边就落在体末、写成 <c>if (!c) return R;</c>。两种写法是同一次跳转，差的只是块图里回边有没有隔一个空块。
    /// </summary>
    private static (SemanticExpression Leaving, StructuredStatement Exit, int Statements)? TailExit(StructuredStatement.Block body) =>
        body.Statements switch
        {
            [.., StructuredStatement.If { Then.Statements: [StructuredStatement.Continue], Else: null } test, StructuredStatement.Semantic { Statement: SemanticStatement.Return } exit] =>
                (StructuredStatementFactory.Negate(test.Condition), exit, 2),
            [.., StructuredStatement.If { Then.Statements: [StructuredStatement.Semantic { Statement: SemanticStatement.Return } exit], Else: null } test] =>
                (test.Condition, exit, 1),
            _ => null
        };

    /// <summary>里层先改；没改的语句原样返回（同一个实例）。</summary>
    private static StructuredStatement Statement(StructuredStatement statement)
    {
        switch (statement)
        {
            case StructuredStatement.Block nested:
                return Block(nested);
            case StructuredStatement.If conditional:
            {
                var then = Block(conditional.Then);
                var otherwise = conditional.Else is { } elseBlock ? Block(elseBlock) : null;
                return ReferenceEquals(then, conditional.Then) && ReferenceEquals(otherwise, conditional.Else)
                    ? statement
                    : conditional with { Then = then, Else = otherwise };
            }

            case StructuredStatement.While loop:
                return Body(loop.Body) is { } whileBody ? loop with { Body = whileBody } : statement;
            case StructuredStatement.DoWhile loop:
                return Body(loop.Body) is { } doBody ? loop with { Body = doBody } : statement;
            case StructuredStatement.For loop:
                return Body(loop.Body) is { } forBody ? loop with { Body = forBody } : statement;
            case StructuredStatement.ForEach loop:
                return Body(loop.Body) is { } eachBody ? loop with { Body = eachBody } : statement;
            case StructuredStatement.Using scope:
                return Body(scope.Body) is { } usingBody ? scope with { Body = usingBody } : statement;
            case StructuredStatement.Try guarded:
            {
                var body = Block(guarded.Body);
                var handler = Block(guarded.Handler);
                return ReferenceEquals(body, guarded.Body) && ReferenceEquals(handler, guarded.Handler)
                    ? statement
                    : guarded with { Body = body, Handler = handler };
            }

            case StructuredStatement.Switch selection:
            {
                var cases = selection.Cases.Select(item => item with { Body = Block(item.Body) }).ToArray();
                var fallback = Block(selection.Default);
                return cases.Select((item, index) => ReferenceEquals(item.Body, selection.Cases[index].Body)).All(same => same)
                    && ReferenceEquals(fallback, selection.Default)
                        ? statement
                        : selection with { Cases = [.. cases], Default = fallback };
            }

            default:
                return statement;
        }
    }

    /// <summary>改过的体；没改为 null。</summary>
    private static StructuredStatement.Block? Body(StructuredStatement.Block body) =>
        Block(body) is var rewritten && !ReferenceEquals(rewritten, body) ? rewritten : null;

    /// <summary>落到本循环之后的 break 有几处（不算内层循环 / switch 里的）；有一处在 try / using 里（离开时先跑 finally）就是 null。</summary>
    private static int? Breaks(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Break => 1,
            StructuredStatement.Block block => Sum(block.Statements.Select(Breaks)),
            StructuredStatement.If conditional => Sum([Breaks(conditional.Then), conditional.Else is { } otherwise ? Breaks(otherwise) : 0]),
            StructuredStatement.Try guarded => Breaks(guarded.Body) is 0 && Breaks(guarded.Handler) is 0 ? 0 : null,
            StructuredStatement.Using scope => Breaks(scope.Body) is 0 ? 0 : null,
            _ => 0
        };

    private static int? Sum(IEnumerable<int?> counts)
    {
        var total = 0;
        foreach (var count in counts)
        {
            if (count is not { } known)
            {
                return null;
            }

            total += known;
        }

        return total;
    }

    /// <summary>本循环的 break 换成 <paramref name="exit"/>（只走 Block / If；有 break 的 try / using 在 <see cref="Breaks"/> 里已经排除）。</summary>
    private static StructuredStatement.Block ReplaceBreaks(StructuredStatement.Block block, StructuredStatement exit) =>
        StructuredStatementFactory.Block([.. block.Statements.Select(statement => Replace(statement, exit))]);

    private static StructuredStatement Replace(StructuredStatement statement, StructuredStatement exit) =>
        statement switch
        {
            StructuredStatement.Break => exit,
            StructuredStatement.Block block => ReplaceBreaks(block, exit),
            StructuredStatement.If conditional => conditional with
            {
                Then = ReplaceBreaks(conditional.Then, exit),
                Else = conditional.Else is { } otherwise ? ReplaceBreaks(otherwise, exit) : null
            },
            _ => statement
        };
}
