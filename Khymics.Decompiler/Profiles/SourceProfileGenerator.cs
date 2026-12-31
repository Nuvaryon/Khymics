using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Profiles;

public sealed class SourceProfileGenerator
{
    private static readonly HashSet<string> RegistrationNames =
    [
        "Il2CppCodeRegistration",
        "Il2CppMetadataRegistration",
        "Il2CppCodeGenModule",
        "Il2CppCodeGenOptions",
        "Il2CppDebuggerMetadataRegistration"
    ];

    private readonly CppStructParser _structParser = new();
    private readonly CodegenHelperParser _helperParser = new();
    private readonly VmEffectAnalyzer _effectAnalyzer = new();

    public SourceProfileBundle Generate(
        string sourceRoot,
        string unityVersion) =>
        Generate(sourceRoot, unityVersion, abiSpec: null);

    public SourceProfileBundle Generate(
        string sourceRoot,
        string unityVersion,
        TargetAbiSpec? abiSpec)
    {
        var catalog = new UnitySourceCatalog(sourceRoot);
        var version = catalog.GetRequiredVersion(unityVersion);
        var index = catalog.Versions.IndexOf(version);
        var current = BuildRaw(catalog, version);
        var previous = index > 0
            ? BuildRaw(catalog, catalog.Versions[index - 1])
            : null;
        var next = index + 1 < catalog.Versions.Count
            ? BuildRaw(catalog, catalog.Versions[index + 1])
            : null;
        var applied = ProfileChangeDetector.Apply(current, previous, next);
        return abiSpec is not null
            ? PortableRegistrationLayout.Attach(applied, abiSpec)
            : PortableRegistrationLayout.Attach(applied);
    }

    public SourceProfileScanResult Scan(string sourceRoot)
    {
        var catalog = new UnitySourceCatalog(sourceRoot);
        var raw = catalog.Versions
            .Select(version => BuildRaw(catalog, version))
            .ToList();
        var profiles = new List<SourceProfileBundle>(raw.Count);

        for (var index = 0; index < raw.Count; index++)
        {
            profiles.Add(PortableRegistrationLayout.Attach(
                ProfileChangeDetector.Apply(
                    raw[index],
                    index > 0 ? raw[index - 1] : null,
                    index + 1 < raw.Count ? raw[index + 1] : null)));
        }

        return new(SourceProfileSchemas.Scan, profiles);
    }

    private SourceProfileBundle BuildRaw(
        UnitySourceCatalog catalog,
        UnitySourceVersion version)
    {
        var leaf = version.DirectoryPath;
        var files = SourceFileInventory.Discover(leaf);
        var parsedStructs = ParseStructs(files.LayoutHeaders, leaf);
        var metadataHeader = RequiredMetadataHeader(files.MetadataHeader, leaf);
        var registrationStructs = _structParser
            .ParseFile(
                files.RegistrationHeader,
                SourceProfileJson.Relative(leaf, files.RegistrationHeader))
            .Where(item =>
                RegistrationNames.Contains(item.Name) ||
                item.Name.EndsWith("Registration", StringComparison.Ordinal))
            .OrderBy(item => item.Name, StringComparer.Ordinal)
            .ToList();
        var layoutStructs = parsedStructs
            .Where(item =>
                item.Name != metadataHeader.Name &&
                !RegistrationNames.Contains(item.Name) &&
                !item.Name.EndsWith("Registration", StringComparison.Ordinal))
            .OrderBy(item => item.Name, StringComparer.Ordinal)
            .ThenBy(item => item.SourcePath, StringComparer.Ordinal)
            .ToList();

        var codegenHeaders = RelativePaths(leaf, files.CodegenHeaders);
        var helperProfile = new HelperProfile(
            files.CodegenEpoch,
            codegenHeaders,
            _helperParser.Parse(
                files.CodegenHeaders,
                files.CodegenImplementations,
                leaf).ToList(),
            _effectAnalyzer.Analyze(
                files.VmImplementations.Concat(files.CodegenImplementations),
                leaf).ToList());
        var bundle = new SourceProfileBundle(
            SourceProfileSchemas.Bundle,
            version.UnityVersion,
            version.MetadataVersion,
            SourceProfileJson.ComputeSourceHash(leaf, files.EvidenceFiles),
            new(
                RelativePaths(leaf, files.LayoutHeaders),
                layoutStructs),
            new(
                SourceProfileJson.Relative(leaf, version.VersionEvidencePath),
                metadataHeader.Name,
                metadataHeader.SourcePath,
                metadataHeader.Fields,
                MetadataSections(metadataHeader.Fields)),
            new(
                RelativePaths(leaf, [files.RegistrationHeader]),
                registrationStructs),
            helperProfile,
            new(null, null, [], []),
            string.Empty);
        return SourceProfileJson.WithContentHash(bundle);
    }

    private List<CppStructProfile> ParseStructs(
        IEnumerable<string> headers,
        string leaf) =>
        headers
            .SelectMany(path => _structParser.ParseFile(
                path,
                SourceProfileJson.Relative(leaf, path)))
            .GroupBy(StructIdentity, StringComparer.Ordinal)
            .Select(group => group.First())
            .ToList();

    private CppStructProfile RequiredMetadataHeader(
        string headerPath,
        string leaf)
    {
        var parsed = _structParser.ParseFile(
            headerPath,
            SourceProfileJson.Relative(leaf, headerPath));
        return parsed
            .Where(item =>
                item.Name is "Il2CppGlobalMetadataHeader" or "GlobalMetadataHeader")
            .OrderByDescending(item => item.Fields.Count)
            .FirstOrDefault()
            ?? throw new InvalidDataException(
                $"无法解析 {headerPath} 中的 GlobalMetadataHeader。");
    }

    private static List<MetadataSectionProfile> MetadataSections(
        IReadOnlyCollection<CppFieldProfile> fields)
    {
        var names = fields
            .Select(field => field.Name)
            .ToHashSet(StringComparer.Ordinal);
        var sections = new List<MetadataSectionProfile>();
        foreach (var offset in fields.Where(field =>
                     field.Name.EndsWith("Offset", StringComparison.Ordinal)))
        {
            var name = offset.Name[..^"Offset".Length];
            var countName = name + "Count";
            var sizeName = name + "Size";
            if (names.Contains(countName))
            {
                sections.Add(new(name, offset.Name, countName, "count"));
            }
            else if (names.Contains(sizeName))
            {
                sections.Add(new(name, offset.Name, sizeName, "size"));
            }
        }

        // Unity 6000.3+ (md38/39/106/107/108+) 使用三字段 `Il2CppSectionMetadata { offset, size, count }` 成员直接表示表段。
        if (sections.Count == 0)
        {
            foreach (var field in fields)
            {
                if (field.Type.Contains("SectionMetadata", StringComparison.Ordinal)
                    || field.Declaration.Contains("SectionMetadata", StringComparison.Ordinal))
                {
                    sections.Add(new(field.Name, field.Name + ".offset", field.Name + ".size", "section"));
                }
            }
        }

        return sections
            .OrderBy(item => item.Name, StringComparer.Ordinal)
            .ToList();
    }

    private static List<string> RelativePaths(
        string root,
        IEnumerable<string> paths) =>
        paths.Select(path => SourceProfileJson.Relative(root, path))
            .Distinct(StringComparer.Ordinal)
            .OrderBy(path => path, StringComparer.Ordinal)
            .ToList();

    private static string StructIdentity(CppStructProfile item) =>
        $"{item.Name}\0{item.SourcePath}\0" +
        string.Join("\0", item.Fields.Select(field => field.Declaration));
}

internal static class ReadOnlyListExtensions
{
    public static int IndexOf<T>(
        this IReadOnlyList<T> values,
        T value)
    {
        for (var index = 0; index < values.Count; index++)
        {
            if (EqualityComparer<T>.Default.Equals(values[index], value))
            {
                return index;
            }
        }

        return -1;
    }
}
