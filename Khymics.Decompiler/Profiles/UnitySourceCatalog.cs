using System.Text.RegularExpressions;

namespace Khymics.Decompiler.Profiles;

public sealed record UnitySourceVersion(
    string UnityVersion,
    string DirectoryPath,
    int MetadataVersion,
    string VersionEvidencePath);

public sealed class UnitySourceCatalog
{
    private static readonly Regex TableRow = new(
        @"^\s*\|\s*(?<unity>[0-9][^|\s]*)\s*\|\s*(?<metadata>\d+)\s*\|",
        RegexOptions.Compiled | RegexOptions.Multiline | RegexOptions.CultureInvariant);

    private static readonly Regex VersionAssert = new(
        @"\b\w*GlobalMetadataHeader\s*->\s*version\s*==\s*(?<metadata>\d+)",
        RegexOptions.Compiled | RegexOptions.CultureInvariant);

    public UnitySourceCatalog(string sourceRoot)
    {
        SourceRoot = Path.GetFullPath(sourceRoot);
        LibraryRoot = FindLibraryRoot(SourceRoot);
        VersionReferencePath = FindVersionReference(SourceRoot, LibraryRoot);
        Versions = DiscoverVersions();
    }

    public string SourceRoot { get; }

    public string LibraryRoot { get; }

    public string? VersionReferencePath { get; }

    public IReadOnlyList<UnitySourceVersion> Versions { get; }

    public UnitySourceVersion? TryGetVersion(string unityVersion) =>
        Versions.FirstOrDefault(item =>
            string.Equals(item.UnityVersion, unityVersion, StringComparison.Ordinal));

    public UnitySourceVersion GetRequiredVersion(string unityVersion) =>
        TryGetVersion(unityVersion)
        ?? throw new DirectoryNotFoundException(
            $"未找到 Unity {unityVersion} 的 libil2cpp 源码目录。");

    /// <summary>
    /// 精确版本没有源码叶子时，先在同一条发布线（major.minor）里取最近的叶子。
    /// <paramref name="metadataVersion"/> 有对应叶子时优先在那些叶子里找；没有就忽略，
    /// 不退到别的大版本去硬套一份差很远的 metadata。
    /// </summary>
    public UnitySourceVersion Resolve(string unityVersion, int? metadataVersion = null)
    {
        if (TryGetVersion(unityVersion) is { } exact)
        {
            return exact;
        }

        if (Versions.Count == 0)
        {
            throw new DirectoryNotFoundException(
                $"未找到 Unity {unityVersion} 的 libil2cpp 源码目录。");
        }

        IEnumerable<UnitySourceVersion> pool = Versions;
        if (metadataVersion is { } metadata)
        {
            var matched = Versions
                .Where(item => item.MetadataVersion == metadata)
                .ToList();
            if (matched.Count > 0)
            {
                pool = matched;
            }
        }

        var family = UnityVersionComparer.Family(unityVersion);
        if (family is not null)
        {
            var sameFamily = pool
                .Where(item => UnityVersionComparer.Family(item.UnityVersion) == family)
                .ToList();
            if (sameFamily.Count > 0)
            {
                pool = sameFamily;
            }
        }

        return pool
            .OrderBy(item => UnityVersionComparer.Distance(unityVersion, item.UnityVersion))
            .ThenBy(item => item.UnityVersion, UnityVersionComparer.Instance)
            .First();
    }

    private IReadOnlyList<UnitySourceVersion> DiscoverVersions()
    {
        var referenceVersions = ReadReferenceVersions();
        var versions = new List<UnitySourceVersion>();

        foreach (var family in SourceFamilies(LibraryRoot))
        {
            var roots = SourceRoots(family);
            var resolved = roots
                .Select(leaf => Resolve(leaf, family, referenceVersions))
                .OfType<UnitySourceVersion>()
                // 源码树里会带 vendored 副本和构建产物，看着像源码根却没有版本信息。一个都
                // 认不出才是真出错；认出一个就够，其余跳过。同一版本有多个时取最浅的那个，
                // 它才是这棵树的正主。
                .GroupBy(item => item.UnityVersion, StringComparer.Ordinal)
                .Select(group => group
                    .OrderBy(item => item.DirectoryPath.Count(
                        value => value == Path.DirectorySeparatorChar))
                    .First())
                .ToList();
            if (resolved.Count == 0 && roots.Count > 0)
            {
                throw new InvalidDataException(
                    $"无法确定 {Path.GetFileName(family)} 下任何源码根的 metadata 版本。");
            }

            versions.AddRange(resolved);
        }

        versions.Sort((left, right) =>
            UnityVersionComparer.Instance.Compare(left.UnityVersion, right.UnityVersion));
        return versions;
    }

    private Dictionary<string, int> ReadReferenceVersions()
    {
        var result = new Dictionary<string, int>(StringComparer.Ordinal);
        if (VersionReferencePath is null)
        {
            return result;
        }

        var text = File.ReadAllText(VersionReferencePath);
        foreach (Match match in TableRow.Matches(text))
        {
            result[match.Groups["unity"].Value] =
                int.Parse(match.Groups["metadata"].Value);
        }

        return result;
    }

    /// <summary>
    /// 家族目录下每个 libil2cpp 源码根。
    ///
    /// 下载来的源码嵌几层没有定数：有的是 <c>Unity_6000.0/6000.0.5f1/vm/</c>，有的多包两层
    /// 成 <c>Unity_6000.3.13f1/il2cpp/libil2cpp/vm/</c>。认「哪个目录是源码根」只看它自己带不带
    /// 那份记着 metadata 版本的实现文件，不去猜目录名怎么排。
    /// </summary>
    private UnitySourceVersion? Resolve(
        string leaf,
        string family,
        IReadOnlyDictionary<string, int> referenceVersions)
    {
        var unityVersion = ReadUnityVersion(leaf, family);
        if (referenceVersions.TryGetValue(unityVersion, out var metadataVersion))
        {
            return new(unityVersion, leaf, metadataVersion, VersionReferencePath!);
        }

        var fallback = ReadVersionAssert(leaf);
        return fallback is null
            ? null
            : new(unityVersion, leaf, fallback.Value.Version, fallback.Value.Path);
    }

    private static List<string> SourceRoots(string family)
    {
        if (IsSourceRoot(family))
        {
            return [family];
        }

        var found = new List<string>();
        var pending = new Queue<(string Path, int Depth)>();
        pending.Enqueue((family, 0));
        while (pending.TryDequeue(out var current))
        {
            foreach (var child in Directory.EnumerateDirectories(
                current.Path,
                "*",
                SearchOption.TopDirectoryOnly))
            {
                if (IsSourceRoot(child))
                {
                    found.Add(child);
                    continue;
                }

                // 越往下越可能撞上 vm/、metadata/ 这些子目录，没必要深挖。
                if (current.Depth < 2)
                {
                    pending.Enqueue((child, current.Depth + 1));
                }
            }
        }

        return found;
    }

    /// <summary>
    /// 这个目录本身是不是一个 libil2cpp 源码根。metadata 版本可以来自版本表而不是那句断言，
    /// 所以不能只认断言文件，还得认库自己的头文件。
    /// </summary>
    private static bool IsSourceRoot(string path) =>
        VersionAssertCandidates(path).Any()
        || Directory.EnumerateFiles(path, "il2cpp-*.h", SearchOption.TopDirectoryOnly).Any();

    /// <summary>
    /// 解压目录可能是一个版本，也可能是一个发布线下的多个版本。
    /// 从源码根往上找，保留中间层的版本号，例如 Unity_6000.3/6000.3.25/il2cpp/libil2cpp。
    /// </summary>
    private static string ReadUnityVersion(string leaf, string family)
    {
        for (var current = new DirectoryInfo(leaf); current is not null; current = current.Parent)
        {
            var name = current.Name;
            if (name.StartsWith("Unity_", StringComparison.Ordinal))
            {
                name = name["Unity_".Length..];
            }

            if (UnityVersionComparer.IsVersion(name))
            {
                return name;
            }

            if (current.FullName == family)
            {
                break;
            }
        }

        return Path.GetFileName(leaf);
    }

    private static IEnumerable<string> SourceFamilies(string root)
    {
        // BepInEx 的归档解压后通常只有三段版本号，没有 Unity_ 前缀。
        var rootName = new DirectoryInfo(root).Name;
        if ((rootName.StartsWith("Unity_", StringComparison.Ordinal) || UnityVersionComparer.IsVersion(rootName))
            && SourceRoots(root).Count > 0)
        {
            yield return root;
            yield break;
        }

        foreach (var directory in Directory.EnumerateDirectories(root))
        {
            var name = Path.GetFileName(directory);
            if (name.StartsWith("Unity_", StringComparison.Ordinal)
                || UnityVersionComparer.IsVersion(name) && SourceRoots(directory).Count > 0)
            {
                yield return directory;
            }
        }
    }

    private static IEnumerable<string> VersionAssertCandidates(string leaf) =>
        new[]
        {
            Path.Combine(leaf, "vm", "GlobalMetadata.cpp"),
            Path.Combine(leaf, "vm", "MetadataCache.cpp"),
            Path.Combine(leaf, "metadata", "GlobalMetadata.cpp")
        }.Where(File.Exists);

    private static (int Version, string Path)? ReadVersionAssert(string leaf)
    {
        foreach (var path in VersionAssertCandidates(leaf))
        {
            var match = VersionAssert.Match(File.ReadAllText(path));
            if (match.Success)
            {
                return (int.Parse(match.Groups["metadata"].Value), path);
            }
        }

        return null;
    }

    private static string FindLibraryRoot(string sourceRoot)
    {
        var candidates = new[]
        {
            sourceRoot,
            Path.Combine(sourceRoot, "libil2cpp"),
            Path.Combine(sourceRoot, "libil2cpp-master", "libil2cpp")
        };

        foreach (var candidate in candidates.Where(Directory.Exists))
        {
            if (SourceFamilies(candidate).Any())
            {
                return candidate;
            }
        }

        throw new DirectoryNotFoundException(
            $"在 {sourceRoot} 下未找到 Unity_* 或按 Unity 版本命名的 libil2cpp 源码目录。");
    }

    private static string? FindVersionReference(string sourceRoot, string libraryRoot)
    {
        var candidates = new[]
        {
            Path.Combine(sourceRoot, "IL2CPP_Version.md"),
            Path.Combine(Path.GetDirectoryName(libraryRoot)!, "IL2CPP_Version.md"),
            Path.Combine(Path.GetDirectoryName(Path.GetDirectoryName(libraryRoot)!)!,
                "IL2CPP_Version.md")
        };

        return candidates.FirstOrDefault(File.Exists);
    }
}

public sealed class UnityVersionComparer : IComparer<string>
{
    private static readonly Regex VersionPattern = new(
        @"^(?<major>\d+)\.(?<minor>\d+)\.(?<patch>\d+)(?:(?<channel>[abfp])(?<build>\d+))?$",
        RegexOptions.Compiled | RegexOptions.CultureInvariant);

    public static UnityVersionComparer Instance { get; } = new();

    public static bool IsVersion(string name) => VersionPattern.IsMatch(name);

    /// <summary>正式版（f/p 或无后缀的三段版本号，如 2022.3.62）返回 true；alpha/beta 预览版返回 false。</summary>
    public static bool IsStableRelease(string? unityVersion)
    {
        if (string.IsNullOrWhiteSpace(unityVersion))
        {
            return false;
        }

        var match = VersionPattern.Match(unityVersion);
        if (!match.Success)
        {
            return false;
        }

        var channel = match.Groups["channel"];
        return !channel.Success || channel.Value[0] is 'f' or 'p';
    }

    public static string? Family(string? unityVersion) =>
        TryParts(unityVersion, out var parts) ? $"{parts[0]}.{parts[1]}" : null;

    public static long Distance(string? left, string? right)
    {
        if (!TryParts(left, out var leftParts) || !TryParts(right, out var rightParts))
        {
            return long.MaxValue / 4
                + StringComparer.Ordinal.Compare(left ?? string.Empty, right ?? string.Empty);
        }

        long distance = 0;
        // 第五项为发布构建号（f1、f2 等）。最后一项的权重必须仍为 1。
        long weight = 1_000_000_000_000;
        for (var index = 0; index < leftParts.Length; index++)
        {
            distance += Math.Abs((long)leftParts[index] - rightParts[index]) * weight;
            weight /= 1_000;
        }

        return distance;
    }

    public int Compare(string? left, string? right)
    {
        if (ReferenceEquals(left, right))
        {
            return 0;
        }

        if (left is null)
        {
            return -1;
        }

        if (right is null)
        {
            return 1;
        }

        var leftMatch = VersionPattern.Match(left);
        var rightMatch = VersionPattern.Match(right);
        if (!leftMatch.Success || !rightMatch.Success)
        {
            return StringComparer.Ordinal.Compare(left, right);
        }

        var leftParts = Parts(leftMatch);
        var rightParts = Parts(rightMatch);
        for (var index = 0; index < leftParts.Length; index++)
        {
            var compared = leftParts[index].CompareTo(rightParts[index]);
            if (compared != 0)
            {
                return compared;
            }
        }

        return StringComparer.Ordinal.Compare(left, right);
    }

    private static bool TryParts(string? unityVersion, out int[] parts)
    {
        parts = [];
        if (unityVersion is null)
        {
            return false;
        }

        var match = VersionPattern.Match(unityVersion);
        if (!match.Success)
        {
            return false;
        }

        parts = Parts(match);
        return true;
    }

    private static int[] Parts(Match match) =>
    [
        int.Parse(match.Groups["major"].Value),
        int.Parse(match.Groups["minor"].Value),
        int.Parse(match.Groups["patch"].Value),
        match.Groups["channel"].Success ? ChannelOrder(match.Groups["channel"].Value[0]) : ChannelOrder('f'),
        match.Groups["build"].Success ? int.Parse(match.Groups["build"].Value) : 1
    ];

    private static int ChannelOrder(char channel) =>
        channel switch
        {
            'a' => 0,
            'b' => 1,
            'f' => 2,
            'p' => 3,
            _ => 4
        };
}
