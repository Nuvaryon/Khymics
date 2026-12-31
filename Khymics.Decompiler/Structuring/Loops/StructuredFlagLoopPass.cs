using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 消 goto 时用来「回到循环头」的控制标志，能写成 <c>continue</c> 就写成 <c>continue</c>：
/// <c>do { f = false; …; f = true; …; if (!f) { R } } while (f);</c> 就是 <c>while (true) { …; continue; …; R; break; }</c>。
/// 标志只在「正在跳回去」时为真：置真之后到循环尾只剩被它跳过的守卫，所以那一句就是 continue，守卫就是守卫里的语句。
/// 跳转在 try / catch 里也一样（C# 只不许跳出 finally），消除时因此才要用标志的正是这种（BlockDefenders DownloadMgr 的版本比较循环）。
/// 只认这个循环自己专用的标志；置真的地方之后还有不受它守卫的语句（那句置真之后还要执行），或者在内层循环、switch、using 里（continue 改绑或要另算），就不动。
/// 消 goto 也会留下只走一圈的 <c>while (true)</c>（见 <see cref="OnePass"/>），一并去掉。
/// </summary>
public sealed class StructuredFlagLoopPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var total = StructuredExpressionWalk.CountLocals(body);
        var changed = false;
        StructuredStatement.Block Visit(StructuredStatement.Block block)
        {
            var output = new List<StructuredStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                if (statement is StructuredStatement.While { Condition: SemanticExpression.Constant { Value: true } } once
                    && OnePass(once.Body, leavesAtEnd: false) is { } straight)
                {
                    changed = true;
                    output.AddRange(Visit(straight).Statements);
                    continue;
                }

                var next = statement switch
                {
                    StructuredStatement.DoWhile loop when Dedicated(loop, total) is { } flag && Loop(loop, flag) is { } rewritten => Mark(rewritten),
                    StructuredStatement.While loop when DedicatedWhile(loop, total) is { } wFlag && LoopWhile(loop, wFlag) is { } wRewritten => Mark(wRewritten),
                    StructuredStatement.Block nested => Visit(nested),
                    StructuredStatement.If conditional => conditional with
                    {
                        Then = Visit(conditional.Then),
                        Else = conditional.Else is { } otherwise ? Visit(otherwise) : null
                    },
                    StructuredStatement.While loop => loop with { Body = Visit(loop.Body) },
                    StructuredStatement.DoWhile loop => loop with { Body = Visit(loop.Body) },
                    StructuredStatement.For loop => loop with { Body = Visit(loop.Body) },
                    StructuredStatement.ForEach loop => loop with { Body = Visit(loop.Body) },
                    StructuredStatement.Using scope => scope with { Body = Visit(scope.Body) },
                    StructuredStatement.Switch selection => selection with
                    {
                        Cases = [.. selection.Cases.Select(item => item with { Body = Visit(item.Body) })],
                        Default = Visit(selection.Default)
                    },
                    StructuredStatement.Try guarded => guarded.MapBlocks(Visit),
                    _ => statement
                };
                output.Add(next);
            }

            return block with { Statements = [.. output] };
        }

        StructuredStatement Mark(StructuredStatement rewritten)
        {
            changed = true;
            return rewritten;
        }

        // 去掉只走一圈的循环之后，外层的标志循环才看得全。
        var result = Visit(body);
        for (var round = 0; changed && round < 4; round++)
        {
            total = StructuredExpressionWalk.CountLocals(result);
            changed = false;
            result = Visit(result);
        }

        return ReferenceEquals(result, body) || StructuredDump.Key(result) == StructuredDump.Key(body) ? body : result;
    }

    /// <summary>
    /// <c>while (true) { S; if (c) { x; break; } break; }</c> 其实只走一圈：体走到底一定离开循环，体里没有 <c>continue</c>，每个 <c>break</c> 都在尾位置（去掉之后正好落到循环后面）。
    /// 返回去掉循环之后的语句；不是这样为 null。<paramref name="leavesAtEnd"/>：落到这张表末尾就是离开循环。
    /// </summary>
    private static StructuredStatement.Block? OnePass(StructuredStatement.Block block, bool leavesAtEnd)
    {
        if (block.Statements.IsEmpty)
        {
            return leavesAtEnd ? block : null;
        }

        var last = block.Statements[^1];
        var prefix = block with { Statements = block.Statements[..^1] };
        if (last is StructuredStatement.Break)
        {
            return OnePass(prefix, leavesAtEnd: true);
        }

        if (prefix.Statements.Any(Jumps))
        {
            return null;
        }

        switch (last)
        {
            case StructuredStatement.If conditional:
                var then = OnePass(conditional.Then, leavesAtEnd);
                var otherwise = conditional.Else is { } alternative ? OnePass(alternative, leavesAtEnd) : null;
                if (then is null || (conditional.Else is null ? !leavesAtEnd : otherwise is null))
                {
                    return null;
                }

                return block with
                {
                    Statements = block.Statements.SetItem(block.Statements.Length - 1, conditional with { Then = then, Else = otherwise is { Statements.IsEmpty: true } ? null : otherwise })
                };
            case StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw }:
                return block;
            default:
                return leavesAtEnd && !Jumps(last) ? block : null;
        }
    }

    /// <summary>语句里有绑到外面这个循环的 <c>break</c> / <c>continue</c>，或者 goto、标签。内层循环自己的不算，switch 里只有 <c>continue</c> 算。</summary>
    private static bool Jumps(StructuredStatement statement) => JumpsOut(statement, insideSwitch: false);

    private static bool JumpsOut(StructuredStatement statement, bool insideSwitch) =>
        statement switch
        {
            StructuredStatement.Break => !insideSwitch,
            StructuredStatement.Continue or StructuredStatement.Goto or StructuredStatement.Label => true,
            StructuredStatement.Block block => block.Statements.Any(item => JumpsOut(item, insideSwitch)),
            StructuredStatement.If conditional => JumpsOut(conditional.Then, insideSwitch)
                || conditional.Else is { } otherwise && JumpsOut(otherwise, insideSwitch),
            StructuredStatement.Switch selection => selection.Cases.Any(item => JumpsOut(item.Body, insideSwitch: true)) || JumpsOut(selection.Default, insideSwitch: true),
            StructuredStatement.Using scope => JumpsOut(scope.Body, insideSwitch),
            StructuredStatement.Try guarded => StructuredBlocks.Children(guarded).Any(child => JumpsOut(child, insideSwitch)),
            StructuredStatement.While loop => HasLabelOrGoto(loop.Body),
            StructuredStatement.DoWhile loop => HasLabelOrGoto(loop.Body),
            StructuredStatement.For loop => HasLabelOrGoto(loop.Body),
            StructuredStatement.ForEach loop => HasLabelOrGoto(loop.Body),
            _ => false
        };

    private static bool HasLabelOrGoto(StructuredStatement statement) =>
        StructuredLabels.ContainsJumpOrLabel(statement);

    /// <summary>循环条件就是这个局部、体的第一句把它清零、整个方法里它只在这个循环里出现。</summary>
    private static int? Dedicated(StructuredStatement.DoWhile loop, Dictionary<int, int> total) =>
        loop.Condition is SemanticExpression.Local flag
        && loop.Body.Statements.FirstOrDefault() is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local first, Value: var value } }
        && first.Id == flag.Id
        && IsFalse(value)
        && StructuredExpressionWalk.CountLocals(loop).GetValueOrDefault(flag.Id) == total.GetValueOrDefault(flag.Id)
            ? flag.Id
            : null;

    /// <summary>多回跳单层循环生成的 <c>while (true) { flag = false; … }</c>，标志仅在该循环内使用。</summary>
    private static int? DedicatedWhile(StructuredStatement.While loop, Dictionary<int, int> total) =>
        loop.Condition is SemanticExpression.Constant { Value: true }
        && loop.Body.Statements.FirstOrDefault() is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local first, Value: var value } }
        && IsFalse(value)
        && StructuredExpressionWalk.CountLocals(loop).GetValueOrDefault(first.Id) == total.GetValueOrDefault(first.Id)
            ? first.Id
            : null;

    private static StructuredStatement? Loop(StructuredStatement.DoWhile loop, int flag)
    {
        var body = Walk(loop.Body with { Statements = loop.Body.Statements[1..] }, flag, out var raised);
        if (body is null || !raised)
        {
            return null;
        }

        var evidence = loop.Evidence;
        return new StructuredStatement.While(
            new SemanticExpression.Constant(true, new TypeConstraint.Integer(1, Signedness.Unsigned, evidence), evidence),
            body with { Statements = body.Statements.Add(new StructuredStatement.Break(evidence)) },
            evidence);
    }

    private static StructuredStatement? LoopWhile(StructuredStatement.While loop, int flag)
    {
        var body = Walk(loop.Body with { Statements = loop.Body.Statements[1..] }, flag, out _);
        if (body is null || Mentions(body, flag))
        {
            return null;
        }

        return loop with { Body = body };
    }

    /// <summary>改写一张语句表；<paramref name="raised"/>：走完这张表时标志可能已经为真（后面的语句都得受它守卫）。认不了为 null。</summary>
    private static StructuredStatement.Block? Walk(StructuredStatement.Block block, int flag, out bool raised)
    {
        raised = false;
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            // 中间回跳点 `if (flag) { continue; }`：置真处已原地改写为 `continue;`，能走到这里的路径上 flag 恒为 false，直接消去并解除守卫要求。
            if (IsFlagContinue(statement, flag))
            {
                raised = false;
                continue;
            }

            // 标志为真时这一句不执行，为假时就是守卫里的语句。
            if (Guard(statement, flag) is { } guard)
            {
                var keptRaised = false;
                var kept = guard.WhenClear is { } clear ? Walk(clear, flag, out keptRaised) : StructuredStatementFactory.Block([]);
                if (kept is null)
                {
                    return null;
                }

                raised |= keptRaised;
                output.AddRange(kept.Statements);
                continue;
            }

            if (raised)
            {
                return null;
            }

            switch (statement)
            {
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } } when target.Id == flag:
                    if (!IsTrue(value))
                    {
                        return null;
                    }

                    output.Add(new StructuredStatement.Continue(statement.Evidence));
                    raised = true;
                    break;
                case StructuredStatement.If conditional when Mentions(conditional, flag):
                    if (Mentions(conditional.Condition, flag))
                    {
                        return null;
                    }

                    var elseRaised = false;
                    var then = Walk(conditional.Then, flag, out var thenRaised);
                    var otherwise = conditional.Else is { } other ? Walk(other, flag, out elseRaised) : null;
                    if (then is null || conditional.Else is not null && otherwise is null)
                    {
                        return null;
                    }

                    // then 臂自己转移走时 else 不用写：`if (c) { return false; } continue;`。
                    if (otherwise is not null
                        && then.Statements.LastOrDefault() is { } last
                        && StructuredContinuation.AlwaysTransfers(last))
                    {
                        output.Add(conditional with { Then = then, Else = null });
                        output.AddRange(otherwise.Statements);
                    }
                    else
                    {
                        output.Add(conditional with { Then = then, Else = otherwise });
                    }

                    raised = thenRaised || elseRaised;
                    break;
                case StructuredStatement.Block nested when Mentions(nested, flag):
                    if (Walk(nested, flag, out var nestedRaised) is not { } inner)
                    {
                        return null;
                    }

                    output.Add(inner);
                    raised = nestedRaised;
                    break;
                case StructuredStatement.Try guarded when Mentions(guarded, flag):
                {
                    if (guarded.IsFinally
                        || guarded.IsFault
                        || (guarded.EffectiveFinally is { } finallyBlock && Mentions(finallyBlock, flag))
                        || guarded.AllCatches().Any(clause => clause.Filter is { } filter && Mentions(filter, flag))
                        || Walk(guarded.Body, flag, out var bodyRaised) is not { } tried)
                    {
                        return null;
                    }

                    var tryRaised = bodyRaised;
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        var rewrittenCatches = guarded.Catches.ToBuilder();
                        for (var clauseIndex = 0; clauseIndex < rewrittenCatches.Count; clauseIndex++)
                        {
                            if (Walk(rewrittenCatches[clauseIndex].Body, flag, out var catchRaised) is not { } handledClause)
                            {
                                return null;
                            }

                            tryRaised |= catchRaised;
                            rewrittenCatches[clauseIndex] = rewrittenCatches[clauseIndex] with { Body = handledClause };
                        }

                        output.Add(guarded with { Body = tried, Catches = rewrittenCatches.MoveToImmutable() });
                    }
                    else
                    {
                        if (Walk(guarded.Handler, flag, out var handlerRaised) is not { } handled)
                        {
                            return null;
                        }

                        tryRaised |= handlerRaised;
                        output.Add(guarded with { Body = tried, Handler = handled });
                    }

                    raised |= tryRaised;
                    break;
                }
                default:
                    if (Mentions(statement, flag))
                    {
                        return null;
                    }

                    output.Add(statement);
                    break;
            }
        }

        return block with { Statements = [.. output] };
    }

    /// <summary><c>if (!f) { R }</c> / <c>if (f) { } else { R }</c> 的 R。条件里除了这个标志没有别的。then 臂有语句的 <c>if (f)</c>（标志为真时要做事）不是守卫。</summary>
    private static (StructuredStatement.Block? WhenClear, bool Unused)? Guard(StructuredStatement statement, int flag)
    {
        if (statement is not StructuredStatement.If conditional)
        {
            return null;
        }

        return conditional.Condition switch
        {
            SemanticExpression.Unary { Operator: "!", Operand: SemanticExpression.Local local } when local.Id == flag && conditional.Else is null =>
                (conditional.Then, false),
            SemanticExpression.Local local when local.Id == flag && conditional.Then.Statements.IsEmpty =>
                (conditional.Else, false),
            _ => null
        };
    }

    private static bool IsFlagContinue(StructuredStatement statement, int flag) =>
        statement is StructuredStatement.If
        {
            Condition: SemanticExpression.Local local,
            Else: null,
            Then.Statements: [StructuredStatement.Continue]
        } && local.Id == flag;

    private static bool Mentions(StructuredStatement statement, int flag) =>
        StructuredExpressionWalk.CountLocals(statement).ContainsKey(flag);

    private static bool Mentions(SemanticExpression expression, int flag) =>
        SemanticExpressionWalk.All(expression).OfType<SemanticExpression.Local>().Any(local => local.Id == flag);

    private static bool IsTrue(SemanticExpression value) =>
        value is SemanticExpression.Constant { Value: true }
        || SemanticConstants.TryInt64(value, out var bits) && bits == 1;

    private static bool IsFalse(SemanticExpression value) =>
        value is SemanticExpression.Constant { Value: false }
        || SemanticConstants.TryInt64(value, out var bits) && bits == 0;
}
