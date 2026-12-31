using System.Collections.Immutable;
using System.Text;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 大型一维静态 <c>byte[]</c> 初始化器（例如 <c>UnitySourceGeneratedAssemblyMonoScriptTypes_v1</c> 的数十万字节表）
/// 的紧致发射辅助：在构建 Roslyn 语法树时仅放一枚 Base64 标记字面量，避免 <c>NormalizeWhitespace()</c>、
/// <c>CSharpShellUsings</c> 与 <c>CSharpInitializerSpacing</c> 反复遍历/重构数十万个语法节点（耗时长达数分钟）；
/// 待整文件格式化完毕后，再以单趟 O(N) 展开为每行 16 字节、严格对齐缩进的标准 C# 字节字面量列表。
/// </summary>
internal static class CSharpRawByteArrays
{
    private const string Prefix = "__IL2CPP_RAW_BYTES__:";
    private const string QuotedPrefix = "\"__IL2CPP_RAW_BYTES__:";
    private const int BytesPerLine = 16;

    public static ExpressionSyntax PackMarker(ImmutableArray<byte> bytes)
    {
        var payload = Convert.ToBase64String(bytes.AsSpan());
        return SyntaxFactory.LiteralExpression(
            SyntaxKind.StringLiteralExpression,
            SyntaxFactory.Literal(Prefix + payload));
    }

    public static string Expand(string source)
    {
        if (string.IsNullOrEmpty(source)
            || !source.Contains(QuotedPrefix, StringComparison.Ordinal))
        {
            return source;
        }

        var builder = new StringBuilder(source.Length + 1024);
        var cursor = 0;
        while (cursor < source.Length)
        {
            var markerStart = source.IndexOf(QuotedPrefix, cursor, StringComparison.Ordinal);
            if (markerStart < 0)
            {
                builder.Append(source, cursor, source.Length - cursor);
                break;
            }

            var payloadStart = markerStart + QuotedPrefix.Length;
            var markerEnd = source.IndexOf('"', payloadStart);
            if (markerEnd < 0)
            {
                builder.Append(source, cursor, source.Length - cursor);
                break;
            }

            builder.Append(source, cursor, markerStart - cursor);

            var lineStart = source.LastIndexOf('\n', markerStart);
            var indentStart = lineStart < 0 ? 0 : lineStart + 1;
            var indentLength = 0;
            while (indentStart + indentLength < markerStart && source[indentStart + indentLength] is ' ' or '\t')
            {
                indentLength++;
            }

            var indent = indentLength > 0 ? source.Substring(indentStart, indentLength) : string.Empty;
            var newline = lineStart > 0 && source[lineStart - 1] == '\r' ? "\r\n" : "\n";

            var base64 = source.AsSpan(payloadStart, markerEnd - payloadStart);
            byte[] decoded;
            try
            {
                decoded = Convert.FromBase64String(base64.ToString());
            }
            catch (FormatException)
            {
                builder.Append(source, markerStart, markerEnd - markerStart + 1);
                cursor = markerEnd + 1;
                continue;
            }

            for (var index = 0; index < decoded.Length; index++)
            {
                if (index > 0)
                {
                    if (index % BytesPerLine == 0)
                    {
                        builder.Append(',');
                        builder.Append(newline);
                        builder.Append(indent);
                    }
                    else
                    {
                        builder.Append(", ");
                    }
                }

                builder.Append(decoded[index]);
            }

            cursor = markerEnd + 1;
        }

        return builder.ToString();
    }
}
