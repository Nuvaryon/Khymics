using System.Globalization;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 把 metadata 里读出的常量写成 C# 字面量。枚举成员与 <c>const</c> 字段都靠它，写不出来就
/// 只能退成没有初值的声明。
/// </summary>
internal static class CSharpConstants
{
    public static ExpressionSyntax? Literal(object? value) => value switch
    {
        null => SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression),
        bool truth => SyntaxFactory.LiteralExpression(
            truth ? SyntaxKind.TrueLiteralExpression : SyntaxKind.FalseLiteralExpression),
        char character => SyntaxFactory.LiteralExpression(
            SyntaxKind.CharacterLiteralExpression,
            SyntaxFactory.Literal(character)),
        string text => SyntaxFactory.LiteralExpression(
            SyntaxKind.StringLiteralExpression,
            SyntaxFactory.Literal(text)),
        sbyte number => Number(SyntaxFactory.Literal(number)),
        byte number => Number(SyntaxFactory.Literal(number)),
        short number => Number(SyntaxFactory.Literal(number)),
        ushort number => Number(SyntaxFactory.Literal(number)),
        int number => Number(SyntaxFactory.Literal(number)),
        uint number => Number(SyntaxFactory.Literal(number)),
        long number => Number(SyntaxFactory.Literal(number)),
        ulong number => Number(SyntaxFactory.Literal(number)),
        decimal number => Number(SyntaxFactory.Literal($"{number.ToString(CultureInfo.InvariantCulture)}m", number)),
        float number when float.IsFinite(number) => Number(SyntaxFactory.Literal(number)),
        double number when double.IsFinite(number) => Number(SyntaxFactory.Literal(number)),
        // 非有限的浮点没有字面量写法，可 `float.PositiveInfinity` / `NegativeInfinity` / `NaN` 本身就是 C# 的常量：
        // const 字段初值、形参默认值都写得（spine-unity MeshGenerator 的 `const float BoundsMinDefault = float.PositiveInfinity;`）。
        float number => NonFinite(SyntaxKind.FloatKeyword, float.IsNaN(number), number > 0),
        double number => NonFinite(SyntaxKind.DoubleKeyword, double.IsNaN(number), number > 0),
        _ => null
    };

    private static ExpressionSyntax NonFinite(SyntaxKind type, bool nan, bool positive) =>
        SyntaxFactory.MemberAccessExpression(
            SyntaxKind.SimpleMemberAccessExpression,
            SyntaxFactory.PredefinedType(SyntaxFactory.Token(type)),
            SyntaxFactory.IdentifierName(nan ? "NaN" : positive ? "PositiveInfinity" : "NegativeInfinity"));

    private static ExpressionSyntax Number(SyntaxToken token) =>
        SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, token);
}
