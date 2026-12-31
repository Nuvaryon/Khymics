using System.Text;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// Roslyn 的 <c>NormalizeWhitespace</c> 把多维数组的秩写成 <c>T[, ]</c>（省略的维长之间也补空格），
/// 并把可空类型写成 <c>default(DateTime? )</c>。
/// 通过 Roslyn 词法器逐 token 改写而非全文正则，确保绝不触碰任何字符串字面量、字符字面量或注释内容。
/// </summary>
internal static class CSharpRankSpacing
{
    public static string Tighten(string source)
    {
        if (string.IsNullOrEmpty(source)
            || (!source.Contains(", ", StringComparison.Ordinal) && !source.Contains("? )", StringComparison.Ordinal)))
        {
            return source;
        }

        var tokens = SyntaxFactory.ParseTokens(source).ToArray();
        if (tokens.Length == 0)
        {
            return source;
        }

        var stripTrailingSpace = new bool[tokens.Length];
        var any = false;
        for (var i = 0; i < tokens.Length; i++)
        {
            // 1) 数组秩说明符 `[ , ... , ]`：只含连续逗号且直接以 `]` 闭合，去掉逗号后的空白。
            if (tokens[i].IsKind(SyntaxKind.OpenBracketToken))
            {
                var j = i + 1;
                while (j < tokens.Length && tokens[j].IsKind(SyntaxKind.CommaToken))
                {
                    j++;
                }

                if (j > i + 1 && j < tokens.Length && tokens[j].IsKind(SyntaxKind.CloseBracketToken))
                {
                    for (var k = i + 1; k < j; k++)
                    {
                        if (HasSingleTrailingSpace(tokens[k]))
                        {
                            stripTrailingSpace[k] = true;
                            any = true;
                        }
                    }

                    i = j;
                    continue;
                }
            }

            // 2) 可空类型末尾 `? )`（如 `default(DateTime? )`、`typeof(int? )`、`(int? )x`）：
            // 在合法 C# 中 `?` 紧跟 `)` 只可能出现在可空类型说明符上，绝不会是三元运算符。
            if (tokens[i].IsKind(SyntaxKind.QuestionToken)
                && i + 1 < tokens.Length
                && tokens[i + 1].IsKind(SyntaxKind.CloseParenToken)
                && HasSingleTrailingSpace(tokens[i]))
            {
                stripTrailingSpace[i] = true;
                any = true;
            }
        }

        if (!any)
        {
            return source;
        }

        var builder = new StringBuilder(source.Length);
        for (var i = 0; i < tokens.Length; i++)
        {
            var token = tokens[i];
            builder.Append(token.LeadingTrivia.ToFullString());
            builder.Append(token.Text);
            if (!stripTrailingSpace[i])
            {
                builder.Append(token.TrailingTrivia.ToFullString());
            }
        }

        return builder.ToString();
    }

    private static bool HasSingleTrailingSpace(SyntaxToken token) =>
        token.TrailingTrivia.Count == 1
        && token.TrailingTrivia[0].IsKind(SyntaxKind.WhitespaceTrivia)
        && token.TrailingTrivia[0].ToFullString() == " ";
}
