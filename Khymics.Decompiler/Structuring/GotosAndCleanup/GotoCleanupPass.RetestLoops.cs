using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

public sealed partial class GotoCleanupPass
{
    /// <summary>
    /// <c>L: if (c) { W; goto L; }</c>：跳回标签会重新求值 <c>c</c>，这是 <c>while (c) { W }</c>。
    /// 以前把它当「做完再测一次假出口」直接删掉回边，退回显式控制流的方法里计数循环就成了只跑一次的
    /// <c>if</c>（机器码里 <c>cbnz</c> 回边还在）。
    ///
    /// - W 能证明把 <c>c</c> 置假：<c>c</c> 只读一个局部，W 顶层最后一次给它存常量、之后不再提它，
    ///   W 里也没有能绕过这次存储的落点。再测必走假臂，回边可删，收成 <c>if (c) { W }</c>。
    /// - 否则收成 <c>while (c) { W }</c>。W 里其余跳回 L 的 goto 改成 <c>continue</c>（内层循环、finally 里的除外）；
    ///   L 还剩别的 goto 时标签留在 while 前，那些 goto 仍然先测 <c>c</c>。
    ///   跳到紧跟在守卫 if 后面那个标签 X 的 goto 就是出循环，改成 <c>break</c>（内层循环 / switch、finally 里的除外）；
    ///   留成 goto 的话，后面的 pass 把它换成以 break / continue 收尾的代码时会绑到这个新 while 上。
    /// - W 里有会被新 while 吃掉的 break/continue，或者有从 W 外面跳进来的标签时，保持 goto 原样。
    ///
    /// 判据只看语句结构与常量，跟 Unity / metadata 版本无关。
    /// </summary>
    private static StructuredStatement.Block RecoverRetestLoops(StructuredStatement.Block block)
    {
        var gotos = new Dictionary<string, int>(StringComparer.Ordinal);
        CountGotos(block, gotos);
        var captured = StructuredLiveness.CollectCaptured(block);
        return RecoverRetestLoops(block, gotos, captured);
    }

    private static StructuredStatement.Block RecoverRetestLoops(
        StructuredStatement.Block block,
        Dictionary<string, int> gotos,
        HashSet<int> captured)
    {
        var rewritten = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            rewritten.Add(RecoverRetestNested(statement, gotos, captured));
        }

        var nested = StructuredBlocks.Flatten(StructuredStatementFactory.Block(rewritten)).Statements;
        var output = new List<StructuredStatement>(nested.Length);
        for (var index = 0; index < nested.Length; index++)
        {
            if (nested[index] is StructuredStatement.Label label)
            {
                var next = StructuredContinuation.NextVisible(nested, index);
                var after = next < nested.Length ? StructuredContinuation.NextVisible(nested, next) : nested.Length;
                var follow = after < nested.Length && nested[after] is StructuredStatement.Label exit ? exit.Name : null;
                if (next < nested.Length
                    && nested[next] is StructuredStatement.If { Else: null } guard
                    && TryRewriteRetest(label, guard, follow, gotos, captured) is { } loop)
                {
                    // 标签再没人跳就不留：落在 skip 区间里的死标签会挡住后面的 skip-goto 反转。
                    if (gotos.GetValueOrDefault(label.Name) > 0)
                    {
                        output.Add(label);
                    }

                    for (var copy = index + 1; copy < next; copy++)
                    {
                        output.Add(nested[copy]);
                    }

                    output.Add(loop);
                    index = next;
                    continue;
                }
            }

            output.Add(nested[index]);
        }

        return StructuredStatementFactory.Block(output);
    }

    private static StructuredStatement RecoverRetestNested(
        StructuredStatement statement,
        Dictionary<string, int> gotos,
        HashSet<int> captured) =>
        statement switch
        {
            StructuredStatement.Block inner => RecoverRetestLoops(inner, gotos, captured),
            StructuredStatement.If conditional => conditional with
            {
                Then = RecoverRetestLoops(conditional.Then, gotos, captured),
                Else = conditional.Else is null
                    ? null
                    : RecoverRetestLoops(conditional.Else, gotos, captured)
            },
            StructuredStatement.While loop =>
                loop with { Body = RecoverRetestLoops(loop.Body, gotos, captured) },
            StructuredStatement.DoWhile loop =>
                loop with { Body = RecoverRetestLoops(loop.Body, gotos, captured) },
            StructuredStatement.For loop =>
                loop with { Body = RecoverRetestLoops(loop.Body, gotos, captured) },
            StructuredStatement.ForEach loop =>
                loop with { Body = RecoverRetestLoops(loop.Body, gotos, captured) },
            StructuredStatement.Using resource =>
                resource with { Body = RecoverRetestLoops(resource.Body, gotos, captured) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = RecoverRetestLoops(item.Body, gotos, captured) })
                    .ToImmutableArray(),
                Default = RecoverRetestLoops(selection.Default, gotos, captured)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RecoverRetestLoops(guarded.Body, gotos, captured),
                Handler = RecoverRetestLoops(guarded.Handler, gotos, captured),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with { Body = RecoverRetestLoops(clause.Body, gotos, captured) })],
                Finally = guarded.Finally is { } finallyBlock ? RecoverRetestLoops(finallyBlock, gotos, captured) : null
            },
            _ => statement
        };

    private static StructuredStatement? TryRewriteRetest(
        StructuredStatement.Label label,
        StructuredStatement.If guard,
        string? follow,
        Dictionary<string, int> gotos,
        HashSet<int> captured)
    {
        var then = StructuredBlocks.Flatten(guard.Then).Statements;
        var last = StructuredContinuation.PreviousVisible(then, then.Length);
        if (last < 0
            || then[last] is not StructuredStatement.Goto back
            || back.TargetLabel != label.Name)
        {
            return null;
        }

        // goto 之后的语句（合成 noreturn 之类）走不到，跟回边一起去掉。
        var work = StructuredStatementFactory.Block(then.Take(last));
        if (RetestIsProvablyFalse(guard.Condition, work.Statements, captured))
        {
            gotos[label.Name] = gotos.GetValueOrDefault(label.Name) - 1;
            return guard with { Then = work };
        }

        if (work.Statements.Any(item => EscapesEnclosingLoop(item, breakBound: false, continueBound: false))
            || HasForeignEntry(work, gotos))
        {
            return null;
        }

        // 体里其余跳回 L 的 goto 就是 continue：L 紧挨着 while，跳过去也是先测 c。
        // 落在内层循环（continue 会改跳内层）或 finally（不能 continue）里的留着 goto。
        var converted = 0;
        work = ContinueBackGotos(work, label.Name, ref converted, nested: false);
        gotos[label.Name] = gotos.GetValueOrDefault(label.Name) - 1 - converted;
        if (follow is not null && follow != label.Name)
        {
            var exits = 0;
            work = BreakFollowGotos(work, follow, ref exits);
            gotos[follow] = gotos.GetValueOrDefault(follow) - exits;
        }

        return new StructuredStatement.While(
            guard.Condition,
            work,
            guard.Evidence.Union(back.Evidence));
    }

    private static StructuredStatement.Block ContinueBackGotos(
        StructuredStatement.Block block,
        string label,
        ref int converted,
        bool nested)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            output.Add(ContinueBackGotos(statement, label, ref converted, nested));
        }

        return block with { Statements = [.. output] };
    }

    private static StructuredStatement ContinueBackGotos(
        StructuredStatement statement,
        string label,
        ref int converted,
        bool nested)
    {
        switch (statement)
        {
            case StructuredStatement.Goto jump when jump.TargetLabel == label && !nested:
                converted++;
                return new StructuredStatement.Continue(jump.Evidence);
            case StructuredStatement.Block block:
                return ContinueBackGotos(block, label, ref converted, nested);
            case StructuredStatement.If conditional:
                var then = ContinueBackGotos(conditional.Then, label, ref converted, nested);
                var otherwise = conditional.Else is { } elseBlock
                    ? ContinueBackGotos(elseBlock, label, ref converted, nested)
                    : null;
                return conditional with { Then = then, Else = otherwise };
            case StructuredStatement.Switch selection:
                var cases = new List<StructuredStatement.SwitchCase>(selection.Cases.Length);
                foreach (var item in selection.Cases)
                {
                    cases.Add(item with { Body = ContinueBackGotos(item.Body, label, ref converted, nested) });
                }

                var fallback = ContinueBackGotos(selection.Default, label, ref converted, nested);
                return selection with { Cases = [.. cases], Default = fallback };
            case StructuredStatement.Using resource:
                return resource with { Body = ContinueBackGotos(resource.Body, label, ref converted, nested) };
            case StructuredStatement.Try guarded:
                var body = ContinueBackGotos(guarded.Body, label, ref converted, nested);
                var handler = ContinueBackGotos(
                    guarded.Handler,
                    label,
                    ref converted,
                    nested || guarded.IsFinally || guarded.IsFault);
                var catches = guarded.Catches;
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    var builder = guarded.Catches.ToBuilder();
                    for (var i = 0; i < builder.Count; i++)
                    {
                        builder[i] = builder[i] with { Body = ContinueBackGotos(builder[i].Body, label, ref converted, nested) };
                    }

                    catches = builder.MoveToImmutable();
                }
                var fin = guarded.Finally is { } finallyBlock
                    ? ContinueBackGotos(finallyBlock, label, ref converted, nested: true)
                    : null;
                return guarded with { Body = body, Handler = handler, Catches = catches, Finally = fin };
            default:
                // 内层循环 / dispatcher 里的 goto 不碰。
                return statement;
        }
    }

    /// <summary>
    /// <c>goto X</c>，X 紧跟在新 while 后面：就是 <c>break</c>。只改 break 仍绑这个 while 的位置——
    /// 内层循环 / switch / dispatcher 会接住 break，finally 里不能 break，那些 goto 留着。
    /// </summary>
    private static StructuredStatement.Block BreakFollowGotos(
        StructuredStatement.Block block,
        string follow,
        ref int converted)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            output.Add(BreakFollowGotos(statement, follow, ref converted));
        }

        return block with { Statements = [.. output] };
    }

    private static StructuredStatement BreakFollowGotos(
        StructuredStatement statement,
        string follow,
        ref int converted)
    {
        switch (statement)
        {
            case StructuredStatement.Goto jump when jump.TargetLabel == follow:
                converted++;
                return new StructuredStatement.Break(jump.Evidence);
            case StructuredStatement.Block block:
                return BreakFollowGotos(block, follow, ref converted);
            case StructuredStatement.If conditional:
                var then = BreakFollowGotos(conditional.Then, follow, ref converted);
                var otherwise = conditional.Else is { } elseBlock
                    ? BreakFollowGotos(elseBlock, follow, ref converted)
                    : null;
                return conditional with { Then = then, Else = otherwise };
            case StructuredStatement.Using resource:
                return resource with { Body = BreakFollowGotos(resource.Body, follow, ref converted) };
            case StructuredStatement.Try guarded:
                var body = BreakFollowGotos(guarded.Body, follow, ref converted);
                var handler = guarded.IsFinally || guarded.IsFault
                    ? guarded.Handler
                    : BreakFollowGotos(guarded.Handler, follow, ref converted);
                var catches = guarded.Catches;
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    var builder = guarded.Catches.ToBuilder();
                    for (var i = 0; i < builder.Count; i++)
                    {
                        builder[i] = builder[i] with { Body = BreakFollowGotos(builder[i].Body, follow, ref converted) };
                    }

                    catches = builder.MoveToImmutable();
                }
                return guarded with { Body = body, Handler = handler, Catches = catches };
            default:
                return statement;
        }
    }

    /// <summary>
    /// 包进新循环之后会改变目标的 break / continue：不在 W 自己的循环里（break 还算上 switch）。
    /// dispatcher 的发射形状里自带循环，保守地一律当逃逸。
    /// </summary>
    private static bool EscapesEnclosingLoop(
        StructuredStatement statement,
        bool breakBound,
        bool continueBound) =>
        statement switch
        {
            StructuredStatement.Break => !breakBound,
            StructuredStatement.Continue => !continueBound,
            StructuredStatement.While loop => EscapesEnclosingLoop(loop.Body, true, true),
            StructuredStatement.DoWhile loop => EscapesEnclosingLoop(loop.Body, true, true),
            StructuredStatement.For loop => EscapesEnclosingLoop(loop.Body, true, true),
            StructuredStatement.ForEach loop => EscapesEnclosingLoop(loop.Body, true, true),
            StructuredStatement.Switch selection =>
                selection.Cases.Any(item => EscapesEnclosingLoop(item.Body, true, continueBound))
                || EscapesEnclosingLoop(selection.Default, true, continueBound),
            StructuredStatement.Block block =>
                block.Statements.Any(item => EscapesEnclosingLoop(item, breakBound, continueBound)),
            StructuredStatement.If conditional =>
                EscapesEnclosingLoop(conditional.Then, breakBound, continueBound)
                || conditional.Else is { } otherwise
                    && EscapesEnclosingLoop(otherwise, breakBound, continueBound),
            StructuredStatement.Using resource =>
                EscapesEnclosingLoop(resource.Body, breakBound, continueBound),
            StructuredStatement.Try guarded =>
                StructuredBlocks.Children(guarded).Any(child => EscapesEnclosingLoop(child, breakBound, continueBound)),
            _ => false
        };

    /// <summary>W 里定义的标签有来自 W 外面的 goto：包进 while 之后那条 goto 就跳进了循环体。</summary>
    private static bool HasForeignEntry(
        StructuredStatement.Block work,
        IReadOnlyDictionary<string, int> gotos)
    {
        var defined = new List<string>();
        CollectDefinedLabels(work, defined);
        if (defined.Count == 0)
        {
            return false;
        }

        var inside = new Dictionary<string, int>(StringComparer.Ordinal);
        CountGotos(work, inside);
        return defined.Any(name => inside.GetValueOrDefault(name) != gotos.GetValueOrDefault(name));
    }

    private static void CollectDefinedLabels(StructuredStatement statement, List<string> labels)
    {
        if (statement is StructuredStatement.Label label)
        {
            labels.Add(label.Name);
            return;
        }

        if (statement is StructuredStatement.Block block)
        {
            foreach (var child in block.Statements)
            {
                CollectDefinedLabels(child, labels);
            }

            return;
        }

        foreach (var child in StructuredBlocks.Children(statement))
        {
            CollectDefinedLabels(child, labels);
        }
    }

    /// <summary>
    /// <c>c</c> 只读局部 <c>v</c>（外加常量与比较 / 取反），W 顶层最后一次给 <c>v</c> 存常量 <c>k</c>，
    /// 之后的语句不再提 <c>v</c>（排除按引用传出去再改），W 里没有标签（没有绕过存储的落点），
    /// 并且 <c>c[v := k]</c> 为假。满足时回到标签再测必走假臂。
    /// </summary>
    private static bool RetestIsProvablyFalse(
        SemanticExpression condition,
        ImmutableArray<StructuredStatement> work,
        HashSet<int> captured)
    {
        if (SoleLocal(condition) is not { Type: TypeConstraint.Integer { Width: > 0 } integer } sole
            || captured.Contains(sole.Id))
        {
            return false;
        }

        var local = sole.Id;
        var width = integer.Width;

        var labels = new List<string>();
        CollectDefinedLabels(StructuredStatementFactory.Block(work), labels);
        if (labels.Count > 0)
        {
            return false;
        }

        for (var index = work.Length - 1; index >= 0; index--)
        {
            if (work[index] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.Constant stored
                    }
                }
                && target.Id == local
                && ConstantValue(stored) is { } value
                && FitsWidth(value, width))
            {
                return EvaluateCondition(condition, local, value, width) == false;
            }

            if (MentionsLocal(work[index], local))
            {
                return false;
            }
        }

        return false;
    }

    /// <summary>条件里出现的唯一局部；混了参数、字段、调用或两个不同局部时为空。</summary>
    private static SemanticExpression.Local? SoleLocal(SemanticExpression condition)
    {
        SemanticExpression.Local? local = null;
        foreach (var node in SemanticExpressionWalk.All(condition))
        {
            switch (node)
            {
                case SemanticExpression.Local found:
                    if (local is { } seen && seen.Id != found.Id)
                    {
                        return null;
                    }

                    local = found;
                    break;
                case SemanticExpression.Constant:
                case SemanticExpression.Unary { Operator: "!" }:
                case SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "&&" or "||" }:
                    break;
                default:
                    return null;
            }
        }

        return local;
    }

    private static bool MentionsLocal(StructuredStatement statement, int local)
    {
        var mentioned = false;
        StructuredExpressionMap.Map(
            statement,
            expression =>
            {
                if (expression is SemanticExpression.Local found && found.Id == local)
                {
                    mentioned = true;
                }

                return expression;
            });
        return mentioned;
    }

    private static long? ConstantValue(SemanticExpression.Constant constant) =>
        constant.Value switch
        {
            bool flag => flag ? 1 : 0,
            sbyte or byte or short or ushort or int or uint or long => Convert.ToInt64(constant.Value),
            ulong unsigned when unsigned <= long.MaxValue => (long)unsigned,
            char character => character,
            _ => null
        };

    /// <summary>
    /// 只在 <c>v := value</c> 下求条件。参与比较的值都必须落在 <c>v</c> 位宽的非负半区：
    /// 那样有无符号、截断与否解释都一致；别的情况返回空（不下结论）。
    /// </summary>
    private static bool? EvaluateCondition(SemanticExpression expression, int local, long value, int width) =>
        expression switch
        {
            SemanticExpression.Unary { Operator: "!" } negation =>
                EvaluateCondition(negation.Operand, local, value, width) is { } inner ? !inner : null,
            SemanticExpression.Binary { Operator: "&&" } both =>
                EvaluateCondition(both.Left, local, value, width) is { } left
                && EvaluateCondition(both.Right, local, value, width) is { } right
                    ? left && right
                    : null,
            SemanticExpression.Binary { Operator: "||" } either =>
                EvaluateCondition(either.Left, local, value, width) is { } left
                && EvaluateCondition(either.Right, local, value, width) is { } right
                    ? left || right
                    : null,
            SemanticExpression.Binary compare =>
                EvaluateOperand(compare.Left, local, value, width) is { } left
                && EvaluateOperand(compare.Right, local, value, width) is { } right
                    ? compare.Operator switch
                    {
                        "==" => left == right,
                        "!=" => left != right,
                        "<" => left < right,
                        "<=" => left <= right,
                        ">" => left > right,
                        ">=" => left >= right,
                        _ => null
                    }
                    : null,
            _ => EvaluateOperand(expression, local, value, width) is { } truth ? truth != 0 : null
        };

    private static long? EvaluateOperand(SemanticExpression expression, int local, long value, int width) =>
        expression switch
        {
            SemanticExpression.Local found when found.Id == local => value,
            SemanticExpression.Constant constant
                when ConstantValue(constant) is { } literal && FitsWidth(literal, width) => literal,
            _ => null
        };

    private static bool FitsWidth(long value, int width) =>
        width <= 1
            ? value is 0 or 1
            : value >= 0 && value < 1L << (Math.Min(width, 32) - 1);
}
