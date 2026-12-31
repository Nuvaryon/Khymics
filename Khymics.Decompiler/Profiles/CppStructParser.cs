using System.Text;
using System.Text.RegularExpressions;

namespace Khymics.Decompiler.Profiles;

public sealed class CppStructParser
{
    private static readonly Regex StructStart = new(
        @"\b(?:typedef\s+)?struct(?:\s+(?<name>[A-Za-z_]\w*))?(?:\s*:\s*(?<base>[^{]+))?\s*\{",
        RegexOptions.Compiled | RegexOptions.CultureInvariant);

    private static readonly Regex AliasName = new(
        @"[A-Za-z_]\w*",
        RegexOptions.Compiled | RegexOptions.CultureInvariant);

    private static readonly Regex FunctionPointerName = new(
        @"\(\s*\*\s*(?<name>[A-Za-z_]\w*)\s*\)",
        RegexOptions.Compiled | RegexOptions.CultureInvariant);

    private static readonly Regex FieldEnd = new(
        @"(?<name>[A-Za-z_]\w*)\s*(?<array>(?:\[[^\]]*\]\s*)*)(?::\s*(?<bits>\d+))?$",
        RegexOptions.Compiled | RegexOptions.CultureInvariant);

    public IReadOnlyList<CppStructProfile> ParseFile(
        string filePath,
        string sourcePath) =>
        Parse(File.ReadAllText(filePath), sourcePath);

    public IReadOnlyList<CppStructProfile> ParseFile(
        string filePath,
        string sourcePath,
        IReadOnlyDictionary<string, long>? targetMacros) =>
        Parse(File.ReadAllText(filePath), sourcePath, targetMacros);

    public IReadOnlyList<CppStructProfile> Parse(
        string source,
        string sourcePath) =>
        Parse(source, sourcePath, targetMacros: null);

    public IReadOnlyList<CppStructProfile> Parse(
        string source,
        string sourcePath,
        IReadOnlyDictionary<string, long>? targetMacros)
    {
        var clean = CppText.SelectCplusplusBranches(CppText.RemoveComments(source), targetMacros);
        var result = new List<CppStructProfile>();
        var position = 0;

        while (position < clean.Length)
        {
            var match = StructStart.Match(clean, position);
            if (!match.Success)
            {
                break;
            }

            var open = clean.IndexOf('{', match.Index, match.Length);
            var close = CppText.FindMatching(clean, open, '{', '}');
            if (close < 0)
            {
                position = match.Index + match.Length;
                continue;
            }

            var semicolon = clean.IndexOf(';', close + 1);
            if (semicolon < 0)
            {
                position = close + 1;
                continue;
            }

            var name = ResolveName(
                match.Groups["name"].Value,
                clean[(close + 1)..semicolon]);
            if (name.Length > 0)
            {
                var baseType = ParseBaseType(match.Groups["base"].Value);
                var body = clean[(open + 1)..close];
                var fields = ParseFields(body);
                if (fields.Count > 0 || baseType is not null)
                {
                    result.Add(new(name, sourcePath, fields) { BaseType = baseType });
                }
            }

            position = close + 1;
        }

        return result
            .GroupBy(Identity, StringComparer.Ordinal)
            .Select(group => group.First())
            .OrderBy(item => item.Name, StringComparer.Ordinal)
            .ThenBy(item => item.SourcePath, StringComparer.Ordinal)
            .ToList();
    }

    private static string ResolveName(string tag, string tail)
    {
        if (!string.IsNullOrWhiteSpace(tag))
        {
            return tag;
        }

        var aliases = AliasName.Matches(tail);
        return aliases.Count == 0 ? string.Empty : aliases[^1].Value;
    }

    private static string? ParseBaseType(string rawBase)
    {
        if (string.IsNullOrWhiteSpace(rawBase))
        {
            return null;
        }

        var firstClause = rawBase.Split(',')[0];
        var tokens = AliasName.Matches(firstClause)
            .Select(m => m.Value)
            .Where(token => token is not ("public" or "protected" or "private" or "virtual" or "struct" or "class"))
            .ToArray();
        return tokens.Length > 0 ? tokens[^1] : null;
    }

    private static List<CppFieldProfile> ParseFields(string body)
    {
        var withoutDirectives = CppText.RemoveDirectives(body);
        var declarations = SplitDeclarations(withoutDirectives);
        var fields = new List<CppFieldProfile>();
        var seen = new HashSet<string>(StringComparer.Ordinal);

        foreach (var declaration in declarations)
        {
            // 匿名 union/struct 的成员就是外层结构体的成员（<c>Il2CppClass.rgctx_data</c> 就在
            // 这样一层里）。不展开的话整块成员都没有名字可查，画像里会留个空档，而调用点上
            // 那个偏移照样天天出现。union 各成员共用存储，偏移仍由探针逐个实测。
            if (TryReadAnonymousGroup(declaration, out var kind, out var group))
            {
                var unionGroup = kind == "union" ? fields.Count : (int?)null;
                foreach (var member in ParseFields(group))
                {
                    if (seen.Add(member.Name))
                    {
                        fields.Add(member with
                        {
                            Ordinal = fields.Count,
                            UnionGroup = unionGroup
                        });
                    }
                }

                continue;
            }

            if (TryReadNamedGroup(declaration, out kind, out var nestedName, out group))
            {
                if (seen.Add(nestedName))
                {
                    fields.Add(new CppFieldProfile(
                        fields.Count,
                        nestedName,
                        kind,
                        declaration,
                        null,
                        null)
                    {
                        NestedFields = ParseFields(group)
                    });
                }

                continue;
            }

            var field = ParseField(declaration, fields.Count);
            // 同名字段会在互斥的条件分支里各出现一次（例如按字节序分两套写法）。除了
            // __cplusplus，其余条件都是两侧都留的——留少了会漏字段。偏移反正来自实测探针，
            // 这里只需保证每个名字出现一次，否则探针会重复输出同一个字段。
            if (field is not null && seen.Add(field.Name))
            {
                fields.Add(field);
            }
        }

        return fields;
    }

    /// <summary>
    /// 声明是不是「匿名 union/struct 块」。带标签的是嵌套类型声明，花括号后面还有名字的是
    /// 具名成员，这两种都不走这里。
    /// </summary>
    private static bool TryReadAnonymousGroup(
        string declaration,
        out string kind,
        out string body)
    {
        kind = string.Empty;
        body = string.Empty;
        var text = SourceProfileJson
            .NormalizeSpace(TrimAccessSpecifier(declaration))
            .Trim();
        var open = text.IndexOf('{');
        if (open < 0 || text[..open].Trim() is not ("union" or "struct"))
        {
            return false;
        }

        var close = CppText.FindMatching(text, open, '{', '}');
        if (close < 0 || text[(close + 1)..].Trim().Length > 0)
        {
            return false;
        }

        kind = text[..open].Trim();
        body = text[(open + 1)..close];
        return true;
    }

    /// <summary>
    /// <c>union { ... } data;</c> / <c>struct { ... } foo;</c>：外层结构体里的具名成员。
    /// </summary>
    private static bool TryReadNamedGroup(
        string declaration,
        out string kind,
        out string name,
        out string body)
    {
        kind = string.Empty;
        name = string.Empty;
        body = string.Empty;
        var text = SourceProfileJson
            .NormalizeSpace(TrimAccessSpecifier(declaration))
            .Trim();
        var open = text.IndexOf('{');
        if (open < 0 || text[..open].Trim() is not ("union" or "struct"))
        {
            return false;
        }

        var close = CppText.FindMatching(text, open, '{', '}');
        if (close < 0)
        {
            return false;
        }

        var tail = text[(close + 1)..].Trim();
        if (tail.Length == 0 || !AliasName.IsMatch(tail) || AliasName.Match(tail).Value != tail)
        {
            return false;
        }

        kind = text[..open].Trim();
        name = tail;
        body = text[(open + 1)..close];
        return true;
    }

    private static IEnumerable<string> SplitDeclarations(string body)
    {
        var current = new StringBuilder();
        var braceDepth = 0;
        var state = LiteralState.Code;

        for (var index = 0; index < body.Length; index++)
        {
            var value = body[index];
            current.Append(value);
            UpdateLiteral(body, ref index, value, current, ref state);
            if (state != LiteralState.Code)
            {
                continue;
            }

            if (value == '{')
            {
                braceDepth++;
            }
            else if (value == '}')
            {
                braceDepth--;
            }
            else if (value == ';' && braceDepth == 0)
            {
                yield return current.ToString(0, current.Length - 1);
                current.Clear();
            }
        }
    }

    private static CppFieldProfile? ParseField(string raw, int ordinal)
    {
        var declaration = SourceProfileJson.NormalizeSpace(raw).Trim();
        declaration = TrimAccessSpecifier(declaration);
        if (declaration.Length == 0 ||
            declaration.StartsWith("typedef ", StringComparison.Ordinal) ||
            declaration.StartsWith("using ", StringComparison.Ordinal) ||
            declaration.StartsWith("friend ", StringComparison.Ordinal) ||
            declaration.StartsWith("static ", StringComparison.Ordinal) ||
            declaration.StartsWith("enum ", StringComparison.Ordinal) ||
            declaration.StartsWith("class ", StringComparison.Ordinal))
        {
            return null;
        }

        var valueFree = RemoveInitializer(declaration);
        if (valueFree.Contains('{'))
        {
            return null;
        }

        var functionPointer = FunctionPointerName.Match(declaration);
        if (functionPointer.Success)
        {
            var nameGroup = functionPointer.Groups["name"];
            var pointerName = nameGroup.Value;
            var pointerType = declaration.Remove(nameGroup.Index, nameGroup.Length).Trim();
            return new(
                ordinal,
                pointerName,
                pointerType,
                declaration,
                null,
                null);
        }

        var fieldMatch = FieldEnd.Match(valueFree);
        if (!fieldMatch.Success)
        {
            return null;
        }

        var name = fieldMatch.Groups["name"].Value;
        if (Regex.IsMatch(valueFree, $@"\b{Regex.Escape(name)}\s*\("))
        {
            return null;
        }

        var type = valueFree[..fieldMatch.Groups["name"].Index].Trim();
        if (type.Length == 0 || type.EndsWith(','))
        {
            return null;
        }

        int? bitWidth = int.TryParse(
            fieldMatch.Groups["bits"].Value,
            out var parsedBitWidth)
            ? parsedBitWidth
            : null;
        var array = fieldMatch.Groups["array"].Value.Trim();

        return new(
            ordinal,
            name,
            type,
            declaration,
            array.Length == 0 ? null : array,
            bitWidth);
    }

    private static string RemoveInitializer(string declaration)
    {
        var inString = false;
        var inChar = false;
        var parenDepth = 0;
        var bracketDepth = 0;
        var braceDepth = 0;
        var angleDepth = 0;

        for (var i = 0; i < declaration.Length; i++)
        {
            var current = declaration[i];
            var next = i + 1 < declaration.Length ? declaration[i + 1] : '\0';
            if (inString)
            {
                if (current == '\\' && next != '\0')
                {
                    i++;
                }
                else if (current == '"')
                {
                    inString = false;
                }

                continue;
            }

            if (inChar)
            {
                if (current == '\\' && next != '\0')
                {
                    i++;
                }
                else if (current == '\'')
                {
                    inChar = false;
                }

                continue;
            }

            switch (current)
            {
                case '"':
                    inString = true;
                    break;
                case '\'':
                    inChar = true;
                    break;
                case '(':
                    parenDepth++;
                    break;
                case ')':
                    if (parenDepth > 0) parenDepth--;
                    break;
                case '[':
                    bracketDepth++;
                    break;
                case ']':
                    if (bracketDepth > 0) bracketDepth--;
                    break;
                case '{':
                    braceDepth++;
                    break;
                case '}':
                    if (braceDepth > 0) braceDepth--;
                    break;
                case '-' when next == '>':
                    i++;
                    break;
                case '<' when next is '<' or '=':
                    i++;
                    break;
                case '>' when next == '=':
                    i++;
                    break;
                case '<':
                    if (parenDepth == 0 && bracketDepth == 0 && braceDepth == 0)
                    {
                        angleDepth++;
                    }
                    break;
                case '>':
                    if (parenDepth == 0 && bracketDepth == 0 && braceDepth == 0 && angleDepth > 0)
                    {
                        angleDepth--;
                    }
                    break;
                case '=':
                    if (next == '=')
                    {
                        i++;
                        break;
                    }

                    var prev = i > 0 ? declaration[i - 1] : '\0';
                    if (prev is '!' or '<' or '>' or '=')
                    {
                        break;
                    }

                    if (parenDepth == 0 && bracketDepth == 0 && braceDepth == 0 && angleDepth == 0)
                    {
                        return declaration[..i].TrimEnd();
                    }

                    break;
            }
        }

        return declaration;
    }

    private static string TrimAccessSpecifier(string declaration)
    {
        foreach (var access in new[] { "public:", "private:", "protected:" })
        {
            if (declaration.StartsWith(access, StringComparison.Ordinal))
            {
                return declaration[access.Length..].TrimStart();
            }
        }

        return declaration;
    }

    private static string Identity(CppStructProfile item) =>
        $"{item.Name}\0{item.SourcePath}\0" +
        string.Join("\0", item.Fields.Select(field => field.Declaration));

    private static void UpdateLiteral(
        string body,
        ref int index,
        char value,
        StringBuilder current,
        ref LiteralState state)
    {
        if (state == LiteralState.Code && value == '"')
        {
            state = LiteralState.String;
        }
        else if (state == LiteralState.Code && value == '\'')
        {
            state = LiteralState.Character;
        }
        else if (state != LiteralState.Code && value == '\\' && index + 1 < body.Length)
        {
            current.Append(body[++index]);
        }
        else if ((state == LiteralState.String && value == '"') ||
                 (state == LiteralState.Character && value == '\''))
        {
            state = LiteralState.Code;
        }
    }

    private enum LiteralState
    {
        Code,
        String,
        Character
    }
}
