using System.Text.RegularExpressions;

namespace Khymics.Decompiler.Profiles;

public sealed class VmEffectAnalyzer
{
    private static readonly (string Name, Regex Pattern)[] Targets =
    [
        Target("il2cpp::vm::Object::New", @"\bObject::New\s*\("),
        Target("il2cpp::vm::Object::Box", @"\bObject::Box\s*\("),
        Target("il2cpp::vm::Object::Unbox", @"\bObject::Unbox\s*\("),
        Target("il2cpp::vm::Array::New", @"\bArray::New(?:Specific|Full)?\s*\("),
        Target("il2cpp::vm::Exception::Raise", @"\bException::Raise\s*\("),
        Target("il2cpp::vm::Class::Init", @"\bClass::Init\s*\("),
        Target("il2cpp::vm::Runtime::Invoke", @"\bRuntime::Invoke\s*\("),
        Target("il2cpp::vm::Runtime::ClassInit", @"\bRuntime::ClassInit\s*\("),
        Target("il2cpp::vm::String::New", @"\bString::New(?:Len|Utf16)?\s*\("),
        Target("il2cpp::vm::MetadataCache::Initialize", @"\bMetadataCache::Initialize\s*\("),
        Target("il2cpp::vm::GlobalMetadata::Initialize", @"\bGlobalMetadata::Initialize\s*\("),
        Target("il2cpp::vm::Thread::Attach", @"\bThread::Attach\s*\("),
        Target("il2cpp::vm::Monitor::Enter", @"\bMonitor::Enter\s*\("),
        Target(
            "il2cpp::gc::GarbageCollector::SetWriteBarrier",
            @"\bGarbageCollector::SetWriteBarrier\s*\(")
    ];

    public IReadOnlyList<VmImplementationProfile> Analyze(
        IEnumerable<string> implementationPaths,
        string sourceRoot)
    {
        var findings = new List<VmImplementationProfile>();
        foreach (var path in implementationPaths.Where(File.Exists))
        {
            var clean = CppText.RemoveComments(File.ReadAllText(path));
            var relative = SourceProfileJson.Relative(sourceRoot, path);
            foreach (var target in Targets)
            {
                var effects = FindEffects(clean, target.Pattern, target.Name);
                if (effects.Count > 0)
                {
                    findings.Add(new(target.Name, relative, effects));
                }
            }
        }

        return findings
            .GroupBy(item => $"{item.Name}\0{item.SourcePath}", StringComparer.Ordinal)
            .Select(group => new VmImplementationProfile(
                group.First().Name,
                group.First().SourcePath,
                group.SelectMany(item => item.Effects)
                    .Distinct(StringComparer.Ordinal)
                    .OrderBy(effect => effect, StringComparer.Ordinal)
                    .ToList()))
            .OrderBy(item => item.Name, StringComparer.Ordinal)
            .ThenBy(item => item.SourcePath, StringComparer.Ordinal)
            .ToList();
    }

    private static List<string> FindEffects(
        string source,
        Regex pattern,
        string targetName)
    {
        var snippets = new List<string>();
        foreach (Match match in pattern.Matches(source))
        {
            var openParenthesis = source.IndexOf('(', match.Index);
            var closeParenthesis = CppText.FindMatching(
                source, openParenthesis, '(', ')');
            if (closeParenthesis < 0)
            {
                continue;
            }

            var openBrace = FindBodyOpen(source, closeParenthesis + 1);
            if (openBrace < 0)
            {
                continue;
            }

            var closeBrace = CppText.FindMatching(source, openBrace, '{', '}');
            if (closeBrace > openBrace)
            {
                snippets.Add(source[match.Index..(closeBrace + 1)]);
            }
        }

        if (snippets.Count == 0)
        {
            return [];
        }

        return EffectKeywordDetector.Detect(
            targetName + " " + string.Join(" ", snippets));
    }

    private static int FindBodyOpen(string source, int start)
    {
        var limit = Math.Min(source.Length, start + 512);
        for (var index = start; index < limit; index++)
        {
            if (source[index] == ';')
            {
                return -1;
            }

            if (source[index] == '{')
            {
                return index;
            }
        }

        return -1;
    }

    private static (string Name, Regex Pattern) Target(
        string name,
        string pattern) =>
        (name, new Regex(
            pattern,
            RegexOptions.Compiled | RegexOptions.CultureInvariant));
}
