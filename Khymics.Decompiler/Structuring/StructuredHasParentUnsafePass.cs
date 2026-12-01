using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 结构化把 <c>HasParentUnsafe</c> 合成 <c>depth &amp;&amp; slot</c> /
/// <c>depth || !slot</c> 之后，再收成 <c>obj is T</c>。
/// 偏移来自画像，不是写死的 304/200。
/// </summary>
public sealed class StructuredHasParentUnsafePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (context.FieldLookup is not IStaticFieldLookup layout
            || layout.TypeHierarchyDepthDisplacement is null
            || layout.TypeHierarchyDisplacement is null)
        {
            return body;
        }

        return RewriteBlock(body, RuntimeHelperCallFolding.HasParentUnsafeFolder(context.Semantic, layout));
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        Func<SemanticExpression, SemanticExpression?> fold) =>
        StructuredStatementFactory.Block(
            block.Statements.Select(item => Rewrite(item, fold)));

    private static StructuredStatement Rewrite(
        StructuredStatement statement,
        Func<SemanticExpression, SemanticExpression?> fold) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => semantic with
            {
                Statement = RewriteSemantic(semantic.Statement, fold)
            },
            StructuredStatement.Block nested => RewriteBlock(nested, fold),
            StructuredStatement.If conditional => new StructuredStatement.If(
                Fold(conditional.Condition, fold),
                RewriteBlock(conditional.Then, fold),
                conditional.Else is { } otherwise ? RewriteBlock(otherwise, fold) : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with
            {
                Condition = Fold(loop.Condition, fold),
                Body = RewriteBlock(loop.Body, fold)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Body = RewriteBlock(loop.Body, fold),
                Condition = Fold(loop.Condition, fold)
            },
            StructuredStatement.For loop => loop with
            {
                Initializer = (SemanticStatement.Assign)RewriteSemantic(loop.Initializer, fold),
                Condition = Fold(loop.Condition, fold),
                Iterator = (SemanticStatement.Assign)RewriteSemantic(loop.Iterator, fold),
                Body = RewriteBlock(loop.Body, fold)
            },
            StructuredStatement.Switch selection => selection with
            {
                Selector = Fold(selection.Selector, fold),
                Cases = selection.Cases
                    .Select(item => item with
                    {
                        Matches = item.Matches
                            .Select(match => Fold(match, fold))
                            .ToImmutableArray(),
                        Body = RewriteBlock(item.Body, fold)
                    })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default, fold)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, fold),
                Handler = RewriteBlock(guarded.Handler, fold)
            },
            _ => statement
        };

    private static SemanticStatement RewriteSemantic(
        SemanticStatement statement,
        Func<SemanticExpression, SemanticExpression?> fold) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = Fold(assign.Value, fold)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Fold(expression.Value, fold)
            },
            SemanticStatement.Return { Value: { } value } returned => returned with
            {
                Value = Fold(value, fold)
            },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Fold(thrown.Value, fold)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Fold(branch.Condition, fold)
            },
            _ => statement
        };

    /// <summary>先认整条 AND/OR，再下钻。语义层 Rewrite 是自底向上，这里必须反过来。</summary>
    private static SemanticExpression Fold(
        SemanticExpression expression,
        Func<SemanticExpression, SemanticExpression?> fold)
    {
        if (fold(expression) is { } folded)
        {
            return folded;
        }

        return expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = Fold(binary.Left, fold),
                Right = Fold(binary.Right, fold)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Fold(unary.Operand, fold)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = intrinsic.Arguments
                    .Select(item => Fold(item, fold))
                    .ToImmutableArray()
            },
            _ => expression
        };
    }
}
