using System.Globalization;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 整数字面量的后缀（<c>4UL</c>、<c>0L</c>、<c>8U</c>）。C# 里 int 常量在范围内能隐式转到 uint / long / ulong，
/// 目标类型已经定了的位置上（同类型的另一个操作数、声明的类型、形参）后缀不改变任何东西，源码也不这么写。
/// 这里只改写法，值和类型都由调用方保证：调用方判定「这个位置的类型与后缀说的相同」才来要 <see cref="Plain"/>。
/// </summary>
internal static class CSharpLiteralSuffix
{
    /// <summary>字面量后缀说的类型（<c>uint</c> / <c>long</c> / <c>ulong</c>）；不是带后缀的整数字面量为 null。负数（<c>-1L</c>）是取负套着字面量，一样认。</summary>
    public static string? TypeName(ExpressionSyntax expression) =>
        Unsigned(expression) is LiteralExpressionSyntax { Token.Value: var value } literal
        && literal.IsKind(SyntaxKind.NumericLiteralExpression)
            ? value switch
            {
                uint => "uint",
                long => "long",
                ulong => "ulong",
                _ => null
            }
            : null;

    /// <summary>负数字面量 <c>-x</c> 里的 x；别的原样。</summary>
    private static ExpressionSyntax Unsigned(ExpressionSyntax expression) =>
        expression is PrefixUnaryExpressionSyntax { Operand: LiteralExpressionSyntax operand } negated
        && negated.IsKind(SyntaxKind.UnaryMinusExpression)
            ? operand
            : expression;

    /// <summary>同一个数不带后缀的写法；写成 int 放不下（<c>4294967295L</c>）时原样返回。</summary>
    public static ExpressionSyntax Plain(ExpressionSyntax expression)
    {
        // `-1L` → `-1`：里面的字面量去掉后缀，取负留着（int.MinValue 的绝对值写不成 int 字面量，不动）。
        if (expression is PrefixUnaryExpressionSyntax { Operand: LiteralExpressionSyntax magnitude } negative
            && negative.IsKind(SyntaxKind.UnaryMinusExpression))
        {
            return Plain(magnitude) is LiteralExpressionSyntax { Token.Value: int } plainMagnitude
                ? negative.WithOperand(plainMagnitude)
                : expression;
        }

        if (expression is not LiteralExpressionSyntax { Token.Value: var value } literal
            || !literal.IsKind(SyntaxKind.NumericLiteralExpression))
        {
            return expression;
        }

        int? plain = value switch
        {
            uint number when number <= int.MaxValue => (int)number,
            long number when number is >= int.MinValue and <= int.MaxValue => (int)number,
            ulong number when number <= int.MaxValue => (int)number,
            _ => null
        };
        return plain is { } written
            ? SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(written))
            : expression;
    }

    /// <summary>值赋给 <paramref name="target"/> 类型的那一侧：后缀说的正是这个类型时不写。</summary>
    public static ExpressionSyntax PlainFor(ExpressionSyntax expression, string target)
    {
        if (target is "double" or "float")
        {
            return AsFloating(expression, target);
        }

        if (TypeName(expression) != target)
        {
            return expression;
        }

        // 写成 int 放不下、uint 放得下的（`long x = 4294967295;`）：不带后缀的字面量本身就能隐式转到 long / ulong。
        var plain = Plain(expression);
        return ReferenceEquals(plain, expression)
            && target is "long" or "ulong"
            && expression is LiteralExpressionSyntax { Token.Value: long or ulong } literal
            && Convert.ToDecimal(literal.Token.Value, CultureInfo.InvariantCulture) is >= 0 and <= uint.MaxValue
            ? SyntaxFactory.LiteralExpression(
                SyntaxKind.NumericLiteralExpression,
                SyntaxFactory.Literal(Convert.ToString(literal.Token.Value, CultureInfo.InvariantCulture)!, Convert.ToUInt32(literal.Token.Value, CultureInfo.InvariantCulture)))
            : plain;
    }

    /// <summary>浮点位置上的小整数字面量（<c>double bombCount = 50L</c>）就是那个数：写成浮点。大的留给按位串解释的那一层，这里不猜。</summary>
    private static ExpressionSyntax AsFloating(ExpressionSyntax expression, string target)
    {
        if (expression is PrefixUnaryExpressionSyntax { Operand: LiteralExpressionSyntax magnitude } negative
            && negative.IsKind(SyntaxKind.UnaryMinusExpression))
        {
            return AsFloating(magnitude, target) is LiteralExpressionSyntax { Token.Value: float or double } floating
                ? negative.WithOperand(floating)
                : expression;
        }

        if (expression is not LiteralExpressionSyntax { Token.Value: int or uint or long or ulong } literal
            || !literal.IsKind(SyntaxKind.NumericLiteralExpression)
            || Convert.ToDecimal(literal.Token.Value, CultureInfo.InvariantCulture) is not (>= -16777216 and <= 16777216 and var value))
        {
            return expression;
        }

        var text = value.ToString(CultureInfo.InvariantCulture);
        return SyntaxFactory.LiteralExpression(
            SyntaxKind.NumericLiteralExpression,
            target == "double"
                ? SyntaxFactory.Literal(text + ".0", (double)value)
                : SyntaxFactory.Literal(text + "f", (float)value));
    }

    /// <summary>
    /// 二元运算里的字面量。比较（<c>==</c>、<c>&lt;</c> 这些）两侧按数值比，非负的常量写成 int 结果不变；
    /// 算术和位运算的结果类型跟着操作数走，只有另一侧正好是后缀说的类型时才不写。移位不动：左操作数定宽度（<c>1L &lt;&lt; n</c>）。
    /// </summary>
    public static BinaryExpressionSyntax PlainIn(BinaryExpressionSyntax binary, Func<ExpressionSyntax, string?> writtenType)
    {
        if (binary.Kind() is SyntaxKind.LeftShiftExpression
            or SyntaxKind.RightShiftExpression
            or SyntaxKind.UnsignedRightShiftExpression)
        {
            return binary;
        }

        var left = TypeName(binary.Left);
        var right = TypeName(binary.Right);
        if (left is null == right is null)
        {
            return binary;
        }

        var (literal, other) = left is not null ? (binary.Left, binary.Right) : (binary.Right, binary.Left);
        var comparison = binary.Kind() is SyntaxKind.EqualsExpression
            or SyntaxKind.NotEqualsExpression
            or SyntaxKind.LessThanExpression
            or SyntaxKind.LessThanOrEqualExpression
            or SyntaxKind.GreaterThanExpression
            or SyntaxKind.GreaterThanOrEqualExpression;
        var otherType = writtenType(other);
        if (comparison
            ? IsNegative(literal) || (otherType is not null && !CSharpCoercion.IsNumericName(otherType))
            : otherType != TypeName(literal))
        {
            return binary;
        }

        return left is not null ? binary.WithLeft(Plain(binary.Left)) : binary.WithRight(Plain(binary.Right));
    }

    private static bool IsNegative(ExpressionSyntax literal) =>
        literal is LiteralExpressionSyntax { Token.Value: long and < 0 }
        || !ReferenceEquals(Unsigned(literal), literal);

    /// <summary>
    /// 显式数值转换下的字面量（<c>(nint)0L</c>、<c>(short)2L</c>）：常量转换只看值（ECMA-334 §10.3.2），<c>(T)0L</c> 与 <c>(T)0</c> 是同一个常量，
    /// 溢出检查也按值做；后缀只是立即数从 64 位寄存器里取出来的痕迹。目标只限数值类型（含 nint / nuint）：
    /// 转到 object、接口、类型形参是装箱，装进去的类型就是字面量的类型，后缀不能去。
    /// </summary>
    public static TNode PlainUnderNumericCasts<TNode>(TNode root)
        where TNode : SyntaxNode =>
        (TNode)new NumericCastOperands().Visit(root);

    private sealed class NumericCastOperands : CSharpSyntaxRewriter
    {
        public override SyntaxNode? VisitCastExpression(CastExpressionSyntax node)
        {
            var visited = (CastExpressionSyntax)base.VisitCastExpression(node)!;
            if (!IsNumericType(visited.Type))
            {
                return visited;
            }

            var operand = visited.Expression is ParenthesizedExpressionSyntax parenthesized ? parenthesized.Expression : visited.Expression;
            var plain = Plain(operand);
            return ReferenceEquals(plain, operand)
                ? visited
                : visited.WithExpression(visited.Expression is ParenthesizedExpressionSyntax wrapped ? wrapped.WithExpression(plain) : plain);
        }

        private static bool IsNumericType(TypeSyntax type) =>
            type is PredefinedTypeSyntax { Keyword: var keyword }
                && keyword.Kind() is SyntaxKind.SByteKeyword or SyntaxKind.ByteKeyword or SyntaxKind.ShortKeyword or SyntaxKind.UShortKeyword
                    or SyntaxKind.IntKeyword or SyntaxKind.UIntKeyword or SyntaxKind.LongKeyword or SyntaxKind.ULongKeyword
                    or SyntaxKind.CharKeyword or SyntaxKind.FloatKeyword or SyntaxKind.DoubleKeyword or SyntaxKind.DecimalKeyword
            || type is IdentifierNameSyntax { Identifier.ValueText: "nint" or "nuint" };
    }
}
