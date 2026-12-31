using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把只嵌一层的 <c>if</c> 合回 <c>&amp;&amp;</c>。
///
/// 源码里的 <c>if (a &amp;&amp; b)</c> 编译成两次条件跳转，归约出来就是
/// <c>if (a) { if (b) { … } }</c>。两者语义完全一样——<c>&amp;&amp;</c> 的短路求值就是"a 为真才
/// 算 b"——但嵌套形态每多一个条件就多缩进一层，几个条件下来正文已经推到屏幕右边，
/// 也看不出这几个条件本属同一句。
///
/// 只在两层都没有 <c>else</c> 时合：内层有 <c>else</c> 的话，那个 <c>else</c> 在合并后
/// 会落到外层条件为假的路径上，不再是原来的分支。
/// </summary>
public sealed class ConditionMergePass : IControlFlowRewrite
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body);
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block) =>
        StructuredStatementFactory.Block(block.Statements.Select(RewriteStatement));

    private static StructuredStatement RewriteStatement(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block => RewriteBlock(block),
            StructuredStatement.If conditional => Merge(conditional with
            {
                Then = RewriteBlock(conditional.Then),
                Else = conditional.Else is null ? null : RewriteBlock(conditional.Else)
            }),
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.ForEach loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.Using scope => scope with { Body = RewriteBlock(scope.Body) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = RewriteBlock(item.Body) })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body),
                Handler = RewriteBlock(guarded.Handler),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(c => c with { Body = RewriteBlock(c.Body) })],
                Finally = guarded.Finally is { } fin ? RewriteBlock(fin) : null
            },
            _ => statement
        };

    private static StructuredStatement Merge(StructuredStatement.If conditional)
    {
        if (conditional.Else is not null
            || Sole(conditional.Then) is not StructuredStatement.If { Else: null } inner
            || !IsBooleanValued(conditional.Condition)
            || !IsBooleanValued(inner.Condition))
        {
            return conditional;
        }

        return new StructuredStatement.If(
            new SemanticExpression.Binary(
                "&&",
                conditional.Condition,
                inner.Condition,
                conditional.Condition.Type,
                conditional.Condition.Evidence.Union(inner.Condition.Evidence)),
            inner.Then,
            null,
            conditional.Evidence.Union(inner.Evidence));
    }

    /// <summary>块里唯一的那条语句，穿过只包一层的嵌套块；不止一条时为 <c>null</c>。</summary>
    private static StructuredStatement? Sole(StructuredStatement.Block block)
    {
        var statement = block.Statements.Length == 1 ? block.Statements[0] : null;
        return statement is StructuredStatement.Block nested ? Sole(nested) : statement;
    }

    /// <summary>
    /// 这个条件写成 C# 是不是一个 <c>bool</c>。比较与逻辑运算一定是；别的要看定型
    /// ——寄存器宽度推出来的整数合成 <c>a &amp;&amp; b</c> 编译不过，那种情况维持嵌套。
    /// </summary>
    internal static bool IsBooleanValued(SemanticExpression condition) => condition switch
    {
        SemanticExpression.Binary binary => binary.Operator is "==" or "!=" or "<" or "<="
            or ">" or ">=" or "&&" or "||",
        SemanticExpression.Unary unary => unary.Operator == "!",
        _ => condition.Type is TypeConstraint.Integer { Width: 1 }
            or TypeConstraint.ManagedValue
            {
                Type.Namespace: "System",
                Type.Name: "Boolean"
            }
    };
}
