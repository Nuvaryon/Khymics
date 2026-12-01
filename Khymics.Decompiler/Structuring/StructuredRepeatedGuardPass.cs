using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把跳转穿线造成的嵌套拆回并列：<c>if (c) { X; if (c) { Y } }</c> 就是 <c>if (c) { X } if (c) { Y }</c>。
/// 源码写的是几段并列的 <c>if (s != null &amp;&amp; s.Has(k)) { … }</c>；clang 知道 s 为空时后面每一段都不用测，把假边一路穿到最后，
/// 归约出来每段都嵌进上一段的 then 里，段数多了就是十几层缩进（BlockDefenders FighterDataBase.CalcAttackDamage）。
/// 条件没有副作用才拆：c 为假时原来只算一次，拆完算两次，但两次之间什么也没发生、读到的是同一个值，所以都走假；c 为真时两种写法逐句相同。
/// 拆完 <see cref="ConditionMergePass"/> 再把只包一条 if 的那几段并回 <c>&amp;&amp;</c>。判据只看结构与条件的读，与类型名、版本无关。
/// </summary>
public sealed class StructuredRepeatedGuardPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var changed = false;
        StructuredStatement.Block Visit(StructuredStatement.Block block)
        {
            var output = new List<StructuredStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                switch (statement)
                {
                    case StructuredStatement.If conditional:
                        var then = Visit(conditional.Then);
                        var rebuilt = conditional with { Then = then, Else = conditional.Else is { } otherwise ? Visit(otherwise) : null };
                        if (rebuilt.Else is null && IsPure(rebuilt.Condition))
                        {
                            var trailing = 0;
                            while (trailing < then.Statements.Length
                                && then.Statements[then.Statements.Length - 1 - trailing] is StructuredStatement.If { Else: null } inner
                                && StructuralEquality.Equal(inner.Condition, rebuilt.Condition))
                            {
                                trailing++;
                            }

                            if (trailing > 0)
                            {
                                changed = true;
                                var kept = then.Statements.Length - trailing;
                                if (kept > 0)
                                {
                                    output.Add(rebuilt with { Then = then with { Statements = then.Statements[..kept] } });
                                }

                                output.AddRange(then.Statements[kept..]);
                                continue;
                            }
                        }

                        output.Add(rebuilt);
                        break;
                    case StructuredStatement.Block nested:
                        output.Add(Visit(nested));
                        break;
                    case StructuredStatement.While loop:
                        output.Add(loop with { Body = Visit(loop.Body) });
                        break;
                    case StructuredStatement.DoWhile loop:
                        output.Add(loop with { Body = Visit(loop.Body) });
                        break;
                    case StructuredStatement.For loop:
                        output.Add(loop with { Body = Visit(loop.Body) });
                        break;
                    case StructuredStatement.ForEach loop:
                        output.Add(loop with { Body = Visit(loop.Body) });
                        break;
                    case StructuredStatement.Using scope:
                        output.Add(scope with { Body = Visit(scope.Body) });
                        break;
                    case StructuredStatement.Switch selection:
                        output.Add(selection with
                        {
                            Cases = [.. selection.Cases.Select(item => item with { Body = Visit(item.Body) })],
                            Default = Visit(selection.Default)
                        });
                        break;
                    case StructuredStatement.Try guarded:
                        output.Add(guarded with { Body = Visit(guarded.Body), Handler = Visit(guarded.Handler) });
                        break;
                    default:
                        output.Add(statement);
                        break;
                }
            }

            return block with { Statements = [.. output] };
        }

        var result = Visit(body);
        return changed ? result : body;
    }

    private static bool IsPure(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Field field => field.Receiver is null || IsPure(field.Receiver),
            SemanticExpression.Unary unary => IsPure(unary.Operand),
            SemanticExpression.Binary binary => IsPure(binary.Left) && IsPure(binary.Right),
            SemanticExpression.Call call => InlinedAccessorPurity.IsPureLoad(call) && call.Receiver is { } receiver && IsPure(receiver),
            _ => false
        };
}
