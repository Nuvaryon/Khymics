using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 两臂都空了的 <c>if</c>（条件没有副作用）整句删掉；只剩 else 的翻成 <c>if (!c) { … }</c>。
/// 前面的趟把运行时检查（数组写入前的协变检查、越界 / 判空的助手块）从臂里拿掉之后，
/// 条件本身还留着，源码里没有这句。条件里有调用的不动——那可能是 <c>if (Try(...)) { }</c>。
/// </summary>
public sealed class StructuredEmptyIfPass : IControlFlowRewrite
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body);
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            var rewritten = RewriteNested(statement);
            if (rewritten is StructuredStatement.If conditional && IsEmpty(conditional.Then) && IsPure(conditional.Condition))
            {
                if (conditional.Else is null || IsEmpty(conditional.Else))
                {
                    continue;
                }

                output.Add(new StructuredStatement.If(
                    StructuredStatementFactory.Negate(conditional.Condition),
                    conditional.Else,
                    null,
                    conditional.Evidence));
                continue;
            }

            output.Add(rewritten);
        }

        return StructuredStatementFactory.Block(output);
    }

    private static StructuredStatement RewriteNested(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block nested => RewriteBlock(nested),
            StructuredStatement.If conditional => conditional with
            {
                Then = RewriteBlock(conditional.Then),
                Else = conditional.Else is { } otherwise ? RewriteBlock(otherwise) : null
            },
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.ForEach loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.Using scoped => scoped with { Body = RewriteBlock(scoped.Body) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases.Select(item => item with { Body = RewriteBlock(item.Body) }).ToImmutableArray(),
                Default = RewriteBlock(selection.Default)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body),
                Handler = RewriteBlock(guarded.Handler)
            },
            _ => statement
        };

    /// <summary>条件无副作用、两臂都空（或没有 else）的 if：什么也不做，整句可删。</summary>
    internal static bool IsDead(StructuredStatement statement) =>
        statement is StructuredStatement.If conditional
        && IsEmpty(conditional.Then)
        && (conditional.Else is null || IsEmpty(conditional.Else))
        && IsPure(conditional.Condition);

    private static bool IsEmpty(StructuredStatement.Block block) =>
        block.Statements.All(statement => StructuredContinuation.IsInvisible(statement)
            || statement is StructuredStatement.Block nested && IsEmpty(nested));

    /// <summary>条件里没有调用 / 分配（可能有副作用或被当成"调用了但没用结果"的源码）。</summary>
    private static bool IsPure(SemanticExpression condition) => !Semantics.EvaluationEffects.AnyObservable(condition);
}
