using System.Collections.Immutable;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Ir;

/// <summary>
/// typeof 令牌名（<c>metadata.type:{程序集}:{全名}</c>）里的类型实参。usage 名本来不带实参——<c>List`1</c> 既可能是
/// <c>List&lt;int&gt;</c>，也可能是开放的 <c>List&lt;&gt;</c>——而 typeof 折叠会把表达式类型换成 System.Type，类型键上的实参活不到发射层，
/// 发射时只能按 arity 补 object，写出另一个（封闭的）类型：sa PathfindingManager 的 <c>typeof(SortedSet&lt;PathNodeId&gt;).GetField("root", …)</c>
/// 成了 <c>SortedSet&lt;object&gt;</c> 的字段，g3 TinyJson 的 <c>GetGenericTypeDefinition() == typeof(List&lt;&gt;)</c> 成了恒假的 <c>List&lt;object&gt;</c>。
/// 所以 typeof 的名字在全名后面接上实参表：封闭的写 <c>SortedSet`1&lt;Ns.PathNodeId&gt;</c>（实参同样写法、不带程序集），
/// 开放的定义接空实参表 <c>List`1&lt;&gt;</c>、<c>Dictionary`2&lt;,&gt;</c>。和数组一样用名字承载（见 <see cref="ManagedArrayType"/>）。
/// </summary>
public static class TypeofName
{
    /// <summary>带实参的令牌名主体 <c>{程序集}:{全名}&lt;实参,…&gt;</c>；没有实参就是 <see cref="TypeKey.ToString"/>。</summary>
    public static string Of(TypeKey type) => $"{type.Assembly}:{Printed(type)}";

    /// <summary>开放的泛型定义：全名（各段的反引号 arity 合计 <paramref name="arity"/>）后面接空实参表。</summary>
    public static string Open(string name, int arity) =>
        name + "<" + new string(',', Math.Max(arity - 1, 0)) + ">";

    /// <summary>
    /// 全名末尾那组 <c>&lt;…&gt;</c>（顶层逗号分开；空串是开放的实参位），个数与头里各段反引号 arity 的合计相符时拆出头与实参。
    /// </summary>
    public static bool TrySplit(string fullName, out string head, out ImmutableArray<string> arguments)
    {
        head = fullName;
        arguments = [];
        if (!fullName.EndsWith('>'))
        {
            return false;
        }

        var depth = 0;
        var open = -1;
        for (var index = fullName.Length - 1; index > 0; index--)
        {
            if (fullName[index] == '>')
            {
                depth++;
            }
            else if (fullName[index] == '<' && --depth == 0)
            {
                open = index;
                break;
            }
        }

        if (open <= 0)
        {
            return false;
        }

        var parts = SplitTopLevel(fullName[(open + 1)..^1]);
        var prefix = fullName[..open];
        if (parts.Length != Arity(prefix))
        {
            return false;
        }

        head = prefix;
        arguments = parts;
        return true;
    }

    private static string Printed(TypeKey type) =>
        type.IsConstructed
            ? type.FullName + "<" + string.Join(",", type.Arguments.Select(Printed)) + ">"
            : type.FullName;

    /// <summary>各段（<c>.</c> / <c>+</c> 分开）反引号 arity 的合计。</summary>
    private static int Arity(string name) =>
        name.Split('.', '+').Sum(segment =>
            segment.LastIndexOf('`') is var tick and >= 0
            && int.TryParse(segment.AsSpan(tick + 1), System.Globalization.NumberStyles.None, System.Globalization.CultureInfo.InvariantCulture, out var arity)
                ? arity
                : 0);

    private static ImmutableArray<string> SplitTopLevel(string text)
    {
        var parts = ImmutableArray.CreateBuilder<string>();
        var angleDepth = 0;
        var bracketDepth = 0;
        var start = 0;
        for (var index = 0; index < text.Length; index++)
        {
            switch (text[index])
            {
                case '<':
                    angleDepth++;
                    break;
                case '>':
                    angleDepth--;
                    break;
                case '[':
                    bracketDepth++;
                    break;
                case ']':
                    bracketDepth--;
                    break;
                case ',' when angleDepth == 0 && bracketDepth == 0:
                    parts.Add(text[start..index].Trim());
                    start = index + 1;
                    break;
            }
        }

        parts.Add(text[start..].Trim());
        return parts.ToImmutable();
    }
}
