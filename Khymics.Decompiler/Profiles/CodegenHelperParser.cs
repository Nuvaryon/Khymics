using System.Text;
using System.Text.RegularExpressions;

namespace Khymics.Decompiler.Profiles;

public sealed class CodegenHelperParser
{
    private static readonly string HelperNamePattern =
        @"(?:il2cpp_codegen_[A-Za-z0-9_]+|Il2CppCodeGen[A-Za-z0-9_]+|" +
        @"BoxNullable|UnBoxNullable|Box|UnBox|IsInstClass|IsInstSealed|IsInst|" +
        @"CastclassClass|CastclassSealed|Castclass|SZArrayNew|GenArrayNew|" +
        @"ArrayElementTypeCheck|GetVirtualMethodInfo|GetInterfaceMethodInfo)";

    private static readonly Regex HelperName = new(
        $@"\b(?<name>{HelperNamePattern})\s*\(",
        RegexOptions.Compiled | RegexOptions.CultureInvariant);

    private static readonly Regex Macro = new(
        @"^\s*#\s*define\s+(?<name>[A-Za-z_]\w*)(?<parameters>\([^)]*\))?\s*(?<body>.*)$",
        RegexOptions.Compiled | RegexOptions.CultureInvariant);

    public IReadOnlyList<CodegenHelperProfile> Parse(
        IEnumerable<string> headerPaths,
        IEnumerable<string> implementationPaths,
        string sourceRoot)
    {
        var implementations = implementationPaths
            .Where(File.Exists)
            .ToDictionary(
                path => path,
                File.ReadAllText,
                StringComparer.Ordinal);
        var result = new List<CodegenHelperProfile>();

        foreach (var headerPath in headerPaths.Where(File.Exists))
        {
            var sourcePath = SourceProfileJson.Relative(sourceRoot, headerPath);
            var source = File.ReadAllText(headerPath);
            result.AddRange(ParseFunctions(
                source,
                sourcePath,
                implementations,
                sourceRoot));
            result.AddRange(ParseMacros(source, sourcePath));
        }

        return result
            .GroupBy(Identity, StringComparer.Ordinal)
            .Select(group => group.First())
            .OrderBy(item => item.Name, StringComparer.Ordinal)
            .ThenBy(item => item.Kind, StringComparer.Ordinal)
            .ThenBy(item => item.Declaration, StringComparer.Ordinal)
            .ThenBy(item => item.SourcePath, StringComparer.Ordinal)
            .ToList();
    }

    private static IEnumerable<CodegenHelperProfile> ParseFunctions(
        string source,
        string sourcePath,
        IReadOnlyDictionary<string, string> implementations,
        string sourceRoot)
    {
        var clean = CppText.RemoveComments(source);
        foreach (Match match in HelperName.Matches(clean))
        {
            var open = clean.IndexOf('(', match.Groups["name"].Index);
            var close = CppText.FindMatching(clean, open, '(', ')');
            if (close < 0)
            {
                continue;
            }

            var start = FindDeclarationStart(clean, match.Groups["name"].Index);
            var prefix = SourceProfileJson.NormalizeSpace(
                clean[start..match.Groups["name"].Index]);
            if (!LooksLikeDeclaration(prefix))
            {
                continue;
            }

            var terminator = FindTerminator(clean, close + 1);
            if (terminator < 0)
            {
                continue;
            }

            var declaration = SourceProfileJson.NormalizeSpace(
                clean[start..(terminator + 1)]);
            var name = match.Groups["name"].Value;
            var hasBody = clean[terminator] == '{';
            var origins = implementations
                .Where(pair => Regex.IsMatch(
                    pair.Value,
                    $@"\b{Regex.Escape(name)}\s*\("))
                .Select(pair => SourceProfileJson.Relative(sourceRoot, pair.Key))
                .ToList();
            if (hasBody)
            {
                origins.Add(sourcePath);
            }

            origins = origins
                .Distinct(StringComparer.Ordinal)
                .OrderBy(path => path, StringComparer.Ordinal)
                .ToList();
            var flags = declaration;
            yield return new(
                name,
                "declaration",
                declaration,
                sourcePath,
                HasInline(flags),
                HasNoReturn(flags),
                hasBody,
                origins,
                EffectKeywordDetector.Detect(
                    declaration + " " + string.Join(" ", origins)));
        }
    }

    private static IEnumerable<CodegenHelperProfile> ParseMacros(
        string source,
        string sourcePath)
    {
        foreach (var logicalLine in LogicalLines(source))
        {
            var match = Macro.Match(logicalLine);
            if (!match.Success || !IsHelperMacro(match))
            {
                continue;
            }

            var name = match.Groups["name"].Value;
            var declaration = SourceProfileJson.NormalizeSpace(logicalLine);
            yield return new(
                name,
                "macro",
                declaration,
                sourcePath,
                declaration.Contains("inline", StringComparison.OrdinalIgnoreCase),
                HasNoReturn(declaration),
                true,
                [sourcePath],
                EffectKeywordDetector.Detect(declaration));
        }
    }

    private static IEnumerable<string> LogicalLines(string source)
    {
        var current = new StringBuilder();
        foreach (var line in source
                     .Replace("\r\n", "\n", StringComparison.Ordinal)
                     .Split('\n'))
        {
            current.Append(line.TrimEnd());
            if (line.TrimEnd().EndsWith('\\'))
            {
                current.Length--;
                current.Append(' ');
                continue;
            }

            yield return current.ToString();
            current.Clear();
        }

        if (current.Length > 0)
        {
            yield return current.ToString();
        }
    }

    private static bool IsHelperMacro(Match match)
    {
        if (!match.Groups["parameters"].Success)
        {
            return false;
        }

        var name = match.Groups["name"].Value;
        var body = match.Groups["body"].Value;
        return Regex.IsMatch(name, HelperNamePattern) ||
               name.Contains("CODEGEN", StringComparison.OrdinalIgnoreCase) ||
               body.Contains("il2cpp_codegen_", StringComparison.Ordinal) ||
               body.Contains("WriteBarrier", StringComparison.Ordinal) ||
               body.Contains("Exception::Raise", StringComparison.Ordinal) ||
               body.Contains("Class::Init", StringComparison.Ordinal);
    }

    private static bool LooksLikeDeclaration(string prefix)
    {
        if (prefix.Length == 0 ||
            prefix.Contains('=') ||
            prefix.Contains('#') ||
            prefix.EndsWith('.') ||
            prefix.EndsWith("->", StringComparison.Ordinal))
        {
            return false;
        }

        var first = prefix.Split(' ', StringSplitOptions.RemoveEmptyEntries)
            .FirstOrDefault();
        return first is not "return" and not "if" and not "while" and not "for" and
               not "switch" and not "sizeof";
    }

    private static int FindDeclarationStart(string source, int nameIndex)
    {
        var start = nameIndex - 1;
        while (start >= 0 && source[start] is not ';' and not '{' and not '}' and not '\n')
        {
            start--;
        }

        return start + 1;
    }

    private static int FindTerminator(string source, int start)
    {
        var limit = Math.Min(source.Length, start + 512);
        for (var index = start; index < limit; index++)
        {
            if (source[index] is ';' or '{')
            {
                return index;
            }
        }

        return -1;
    }

    private static bool HasInline(string declaration) =>
        Regex.IsMatch(
            declaration,
            @"\b(?:inline|IL2CPP_FORCE_INLINE|FORCE_INLINE)\b",
            RegexOptions.CultureInvariant);

    private static bool HasNoReturn(string declaration) =>
        Regex.IsMatch(
            declaration,
            @"\b(?:NORETURN|IL2CPP_NORETURN|NO_RETURN|noreturn)\b",
            RegexOptions.IgnoreCase | RegexOptions.CultureInvariant);

    private static string Identity(CodegenHelperProfile helper) =>
        $"{helper.Name}\0{helper.Kind}\0{helper.Declaration}\0{helper.SourcePath}";
}
