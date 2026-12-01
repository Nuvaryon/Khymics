using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把 async / 迭代器循环里成对的计数器收成一个。
///
/// 状态机把循环变量提升成字段（<c>&lt;i&gt;5__2</c>），机器码另在寄存器里留一份副本给循环条件和下标用。折回宿主之后是
/// <c>long c = 0; int i = 0; while ((int)c &lt; n) { …c…; c = i + 1; i = (int)c; }</c>，源码只有一个
/// <c>for (int i = 0; i &lt; n; i++)</c>。两者初值相同，latch 先算 <c>c = i + 1</c> 再写回 <c>i = c</c>，所以每次进入循环头时 c 与 i 相等，
/// 体里读 c 就是读 i：把读换成 i（连同包在外面的位宽转换），latch 收成 <c>i = i + 1</c>，删掉 c 的初值。
///
/// 判据只用数据流：c 只在循环前的初值和 latch 里写、循环之外不再读；i 只在初值和 latch 里写；初值是同一个常量，
/// 初值到循环之间不碰 c。不绑名字、类型或 Unity 版本。
/// </summary>
public sealed class StructuredInductionCopyMergePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body, body);
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block, StructuredStatement.Block method)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            var current = RewriteNested(statement, method);
            if (current is StructuredStatement.While loop
                && TryMerge(loop, output, method, out var merged, out var copyInit))
            {
                output.RemoveAt(copyInit);
                output.Add(merged);
                continue;
            }

            output.Add(current);
        }

        return StructuredStatementFactory.Block(output);
    }

    private static StructuredStatement RewriteNested(StructuredStatement statement, StructuredStatement.Block method) =>
        statement switch
        {
            StructuredStatement.Block nested => RewriteBlock(nested, method),
            StructuredStatement.If conditional => new StructuredStatement.If(
                conditional.Condition,
                RewriteBlock(conditional.Then, method),
                conditional.Else is { } otherwise ? RewriteBlock(otherwise, method) : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body, method) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body, method) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body, method) },
            StructuredStatement.ForEach loop => loop with { Body = RewriteBlock(loop.Body, method) },
            StructuredStatement.Using scoped => scoped with { Body = RewriteBlock(scoped.Body, method) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = RewriteBlock(item.Body, method) })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default, method)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, method),
                Handler = RewriteBlock(guarded.Handler, method)
            },
            _ => statement
        };

    private static bool TryMerge(
        StructuredStatement.While loop,
        IReadOnlyList<StructuredStatement> preceding,
        StructuredStatement.Block method,
        out StructuredStatement.While merged,
        out int copyInit)
    {
        merged = loop;
        copyInit = -1;
        var statements = loop.Body.Statements;
        if (statements.Length < 2
            || statements[^2] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local copy, Value: var next } } step
            || statements[^1] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local variable, Value: var writeBack } } back
            || copy.Id == variable.Id
            || Peel(writeBack) is not SemanticExpression.Local { } written
            || written.Id != copy.Id
            || !IsPlusOne(Peel(next), variable.Id))
        {
            return false;
        }

        // 体里（latch 之外）、条件里都不写 c 和 i。
        var rest = StructuredStatementFactory.Block(statements[..^2]);
        var withoutLatch = loop with { Body = rest };
        if (StructuredLocalWrites.Writes(withoutLatch, copy.Id) || StructuredLocalWrites.Writes(withoutLatch, variable.Id))
        {
            return false;
        }

        // 循环之外不再读 c：整个方法里 c 的出现次数 = 循环里的 + 初值那一次。
        var total = StructuredExpressionWalk.CountLocals(method).GetValueOrDefault(copy.Id);
        var inside = StructuredExpressionWalk.CountLocals(loop).GetValueOrDefault(copy.Id);
        if (total != inside + 1)
        {
            return false;
        }

        // 初值：循环之前最后一次写 c、最后一次写 i 都是同一个常量，中间不碰 c。
        if (!TryInit(preceding, copy.Id, out copyInit, out var copyValue)
            || !TryInit(preceding, variable.Id, out _, out var variableValue)
            || copyValue != variableValue)
        {
            return false;
        }

        for (var index = copyInit + 1; index < preceding.Count; index++)
        {
            if (StructuredExpressionWalk.CountLocals(preceding[index]).ContainsKey(copy.Id))
            {
                return false;
            }
        }

        var increment = new SemanticExpression.Binary(
            "+",
            variable,
            new SemanticExpression.Constant(1, variable.Type, step.Evidence),
            variable.Type,
            step.Evidence);
        merged = new StructuredStatement.While(
            Substitute(loop.Condition, copy.Id, variable),
            StructuredStatementFactory.Block(
            [
                .. rest.Statements.Select(item => Substitute(item, copy.Id, variable)),
                new StructuredStatement.Semantic(new SemanticStatement.Assign(variable, increment, back.Evidence), back.Evidence)
            ]),
            loop.Evidence);

        // 体里有这里不改写的结构（for / foreach / using / switch / try）又读了 c：不收。
        return !StructuredExpressionWalk.CountLocals(merged).ContainsKey(copy.Id);
    }

    /// <summary>循环前最后一次写 <paramref name="id"/> 的语句：必须是 <c>id = 常量</c>。</summary>
    private static bool TryInit(IReadOnlyList<StructuredStatement> preceding, int id, out int index, out long value)
    {
        value = 0;
        for (index = preceding.Count - 1; index >= 0; index--)
        {
            if (!StructuredLocalWrites.Writes(preceding[index], id))
            {
                continue;
            }

            return preceding[index] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var initial }
                }
                && target.Id == id
                && SemanticConstants.TryInt64(Peel(initial), out value);
        }

        return false;
    }

    private static bool IsPlusOne(SemanticExpression expression, int variable) =>
        expression is SemanticExpression.Binary { Operator: "+" } sum
        && (IsOne(sum.Left) && Peel(sum.Right) is SemanticExpression.Local { } right && right.Id == variable
            || IsOne(sum.Right) && Peel(sum.Left) is SemanticExpression.Local { } left && left.Id == variable);

    private static bool IsOne(SemanticExpression expression) =>
        SemanticConstants.TryInt64(Peel(expression), out var value) && value == 1;

    /// <summary>位宽转换：c 与 i 只差在寄存器宽度上。</summary>
    private static SemanticExpression Peel(SemanticExpression expression) =>
        expression is SemanticExpression.Unary { Operator: "truncate" or "zero_extend" or "sign_extend" or "int_convert" or "cast" } unary
            ? Peel(unary.Operand)
            : expression;

    private static StructuredStatement Substitute(StructuredStatement statement, int copy, SemanticExpression.Local variable) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => semantic with { Statement = SemanticExpressionRewrite.Statement(semantic.Statement, node => Replace(node, copy, variable)) },
            StructuredStatement.Block block => StructuredStatementFactory.Block(block.Statements.Select(item => Substitute(item, copy, variable))),
            StructuredStatement.If conditional => new StructuredStatement.If(
                Substitute(conditional.Condition, copy, variable),
                (StructuredStatement.Block)Substitute(conditional.Then, copy, variable),
                conditional.Else is { } otherwise ? (StructuredStatement.Block)Substitute(otherwise, copy, variable) : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with
            {
                Condition = Substitute(loop.Condition, copy, variable),
                Body = (StructuredStatement.Block)Substitute(loop.Body, copy, variable)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Condition = Substitute(loop.Condition, copy, variable),
                Body = (StructuredStatement.Block)Substitute(loop.Body, copy, variable)
            },
            // 别的结构里出现 c 时不在这里改（TryMerge 之前已经按出现次数核过；这里只会遇到上面几种）。
            _ => statement
        };

    private static SemanticExpression Substitute(SemanticExpression expression, int copy, SemanticExpression.Local variable) =>
        SemanticExpressionRewrite.Expression(expression, node => Replace(node, copy, variable));

    /// <summary>
    /// 读 c 换成读 i；c 外面那层转到 i 的宽度的转换随之变成恒等，一并去掉。重写是自底向上的：轮到转换时它里面已经是 i。
    /// </summary>
    private static SemanticExpression Replace(SemanticExpression node, int copy, SemanticExpression.Local variable) =>
        node switch
        {
            SemanticExpression.Local local when local.Id == copy => variable,
            SemanticExpression.Unary { Operator: "truncate" or "zero_extend" or "sign_extend" or "int_convert" or "cast" } unary
                when ReferenceEquals(unary.Operand, variable) && SameWidth(unary.Type, variable.Type) => variable,
            _ => node
        };

    private static bool SameWidth(TypeConstraint left, TypeConstraint right) =>
        left is TypeConstraint.Integer { Width: var a } && right is TypeConstraint.Integer { Width: var b } && a == b;
}
