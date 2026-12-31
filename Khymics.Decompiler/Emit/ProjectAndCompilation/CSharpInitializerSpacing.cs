using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// Roslyn 的 <c>NormalizeWhitespace</c> 把集合初始化器每一项的 <c>{ k, v }</c> 也拆成一行一个实参（Dictionary 的一项占四行），
/// 项里的 <c>new T { a = 1, b = 2 }</c> 也拆成多行（GoogleLanguages 的语言表一项九行）。源码习惯一项一行：
/// 作为初始化器元素的对象 / 数组创建式，单行写得下（不超过 120 字符、里面没有 lambda）就写成一行；
/// 各实参本身都不跨行的复合项收回 <c>{ k, v }</c> 一行，不论多长——源码的字典表一项一行（GoogleLanguages 最长的一项 277 字符）。
/// </summary>
internal static class CSharpInitializerSpacing
{
    public static SyntaxNode Collapse(SyntaxNode root) => new Rewriter().Visit(root);

    private const int LineWidth = 120;

    private sealed class Rewriter : CSharpSyntaxRewriter
    {
        public override SyntaxNode? VisitObjectCreationExpression(ObjectCreationExpressionSyntax node) =>
            OneLine(node, base.VisitObjectCreationExpression(node));

        public override SyntaxNode? VisitArrayCreationExpression(ArrayCreationExpressionSyntax node) =>
            OneLine(node, base.VisitArrayCreationExpression(node));

        public override SyntaxNode? VisitImplicitArrayCreationExpression(ImplicitArrayCreationExpressionSyntax node) =>
            OneLine(node, base.VisitImplicitArrayCreationExpression(node));

        /// <summary>初始化器里的一个元素、自己带初始化器的创建式：单行写得下就写成一行（前后的空白照旧）。</summary>
        private static SyntaxNode? OneLine(ExpressionSyntax original, SyntaxNode? visited)
        {
            if (visited is not ExpressionSyntax expression
                || original.Parent is not InitializerExpressionSyntax
                // O(1) 长度前置剪枝：避免在大型静态数组/字典初始化器上对整棵百万字符子树反复执行 NormalizeWhitespace + ToFullString（O(N^2) 爆炸）。
                || expression.Span.Length > LineWidth * 4
                || !expression.DescendantNodes().Any(inner => inner is InitializerExpressionSyntax)
                || expression.DescendantNodes().Any(inner => inner is AnonymousFunctionExpressionSyntax))
            {
                return visited;
            }

            var single = expression.WithoutTrivia().NormalizeWhitespace(indentation: string.Empty, eol: " ");
            var text = single.ToFullString();
            return text.Length > LineWidth || text.Contains('\n', StringComparison.Ordinal)
                ? visited
                : single.WithLeadingTrivia(expression.GetLeadingTrivia()).WithTrailingTrivia(expression.GetTrailingTrivia());
        }

        public override SyntaxNode? VisitInitializerExpression(InitializerExpressionSyntax node)
        {
            // 大型纯字面量数组初始化器（如数万字节表）：O(1) 直接跳过，避免重建整棵数十万节点的语法子树。
            if (node.IsKind(SyntaxKind.ArrayInitializerExpression)
                && node.Expressions.Count > 64
                && node.Expressions[0] is LiteralExpressionSyntax)
            {
                return node;
            }

            var visited = (InitializerExpressionSyntax)base.VisitInitializerExpression(node)!;
            if (!visited.IsKind(SyntaxKind.ComplexElementInitializerExpression)
                || visited.Expressions.Count == 0
                || visited.Expressions.Count > 32
                || visited.Expressions.Any(item => item.Span.Length > 2048 || item.WithoutTrivia().ToFullString().Contains('\n', StringComparison.Ordinal)))
            {
                return visited;
            }

            var separators = Enumerable.Repeat(
                SyntaxFactory.Token(SyntaxKind.CommaToken).WithTrailingTrivia(SyntaxFactory.Space),
                visited.Expressions.Count - 1);
            var line = SyntaxFactory.InitializerExpression(
                SyntaxKind.ComplexElementInitializerExpression,
                SyntaxFactory.Token(SyntaxKind.OpenBraceToken).WithTrailingTrivia(SyntaxFactory.Space),
                SyntaxFactory.SeparatedList(visited.Expressions.Select(item => item.WithoutTrivia()), separators),
                SyntaxFactory.Token(SyntaxKind.CloseBraceToken).WithLeadingTrivia(SyntaxFactory.Space));
            return line.WithLeadingTrivia(visited.GetLeadingTrivia()).WithTrailingTrivia(visited.GetTrailingTrivia());
        }
    }
}
