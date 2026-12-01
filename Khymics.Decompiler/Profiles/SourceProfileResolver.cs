namespace Khymics.Decompiler.Profiles;

/// <summary>
/// 从已生成的源码画像里挑一份给目标游戏用。精确 Unity 版本优先，其次同一发布线，
/// 再退到 metadata 版本相同的最近叶子。选错家族会把 Il2CppClass 字段认偏，所以
/// 大版本不同只在实在没有更近叶子时才发生。
/// </summary>
public static class SourceProfileResolver
{
    public static SourceProfileBundle Resolve(
        IReadOnlyList<SourceProfileBundle> profiles,
        string? unityVersion,
        int? metadataVersion)
    {
        ArgumentNullException.ThrowIfNull(profiles);
        if (profiles.Count == 0)
        {
            throw new InvalidDataException("没有可用的 source profile。");
        }

        if (!string.IsNullOrWhiteSpace(unityVersion))
        {
            var exact = profiles.FirstOrDefault(item =>
                string.Equals(item.UnityVersion, unityVersion, StringComparison.Ordinal));
            if (exact is not null)
            {
                return exact;
            }
        }

        IEnumerable<SourceProfileBundle> pool = profiles;
        if (metadataVersion is { } metadata)
        {
            var matched = profiles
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

        var target = unityVersion ?? pool.First().UnityVersion;
        return pool
            .OrderBy(item => UnityVersionComparer.Distance(target, item.UnityVersion))
            .ThenBy(item => item.UnityVersion, UnityVersionComparer.Instance)
            .First();
    }

    public static IReadOnlyList<SourceProfileBundle> LoadDirectory(string directory)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(directory);
        var root = Path.GetFullPath(directory);
        if (!Directory.Exists(root))
        {
            throw new DirectoryNotFoundException($"画像目录不存在：{root}");
        }

        return Directory.EnumerateFiles(root, "*.profile.json", SearchOption.TopDirectoryOnly)
            .OrderBy(path => path, StringComparer.Ordinal)
            .Select(path => SourceProfileJson.Deserialize<SourceProfileBundle>(File.ReadAllText(path)))
            .ToList();
    }
}
