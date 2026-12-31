using System.Collections.Concurrent;
using System.IO.Compression;
using Khymics.Decompiler.Binary;

namespace Khymics.Decompiler.Cli;

/// <summary>
/// 一键输入解析器：将 <c>.apk</c>、<c>.aab</c>、<c>.xapk</c> / <c>.apks</c> / <c>.zip</c> / <c>.ipa</c>、游戏目录（含拆包目录或包集合目录）
/// 或直接给出的 <c>libil2cpp.so</c> / <c>GameAssembly.dll</c> / <c>GameAssembly.dylib</c> / <c>UnityFramework</c> + <c>global-metadata.dat</c>
/// 统一解析为可处理的二进制与元数据路径。
/// </summary>
internal sealed class ResolvedGameInput : IDisposable
{
    private static readonly ConcurrentDictionary<string, byte> ActiveTempDirectories = new(StringComparer.Ordinal);
    private static readonly string[] BinaryFileNames =
    [
        "libil2cpp.so",
        "GameAssembly.dll",
        "GameAssembly.dylib",
        "UnityFramework"
    ];

    static ResolvedGameInput()
    {
        AppDomain.CurrentDomain.ProcessExit += (_, _) => CleanupActiveTempDirectories();
        Console.CancelKeyPress += (_, _) => CleanupActiveTempDirectories();
    }

    private readonly string? _tempDirectory;

    public ResolvedGameInput(
        string binaryPath,
        string metadataPath,
        string? scriptJsonPath,
        string displayName,
        string? tempDirectory = null,
        BinaryFormat? format = null,
        BinaryArchitecture? architecture = null)
    {
        BinaryPath = binaryPath;
        MetadataPath = metadataPath;
        ScriptJsonPath = scriptJsonPath;
        DisplayName = displayName;
        _tempDirectory = tempDirectory;
        Format = format;
        Architecture = architecture;
    }

    public string BinaryPath { get; }
    public string ElfPath => BinaryPath;
    public string MetadataPath { get; }
    public string? ScriptJsonPath { get; }
    public string DisplayName { get; }
    public BinaryFormat? Format { get; }
    public BinaryArchitecture? Architecture { get; }

    internal static int ActiveTempDirectoryCount => ActiveTempDirectories.Count;

    internal static void RegisterTempDirectory(string path)
    {
        if (!string.IsNullOrEmpty(path))
        {
            ActiveTempDirectories.TryAdd(path, 0);
        }
    }

    internal static void CleanupTempDirectory(string? path)
    {
        if (string.IsNullOrEmpty(path))
        {
            return;
        }

        ActiveTempDirectories.TryRemove(path, out _);
        if (Directory.Exists(path))
        {
            try
            {
                Directory.Delete(path, recursive: true);
            }
            catch
            {
                // 临时目录清理失败不影响主流程结果。
            }
        }
    }

    internal static void CleanupActiveTempDirectories()
    {
        foreach (var path in ActiveTempDirectories.Keys.ToArray())
        {
            CleanupTempDirectory(path);
        }
    }

    public void Dispose()
    {
        CleanupTempDirectory(_tempDirectory);
    }

    public static bool IsArchivePath(string path) =>
        File.Exists(path)
        && (path.EndsWith(".apk", StringComparison.OrdinalIgnoreCase)
            || path.EndsWith(".aab", StringComparison.OrdinalIgnoreCase)
            || path.EndsWith(".xapk", StringComparison.OrdinalIgnoreCase)
            || path.EndsWith(".apks", StringComparison.OrdinalIgnoreCase)
            || path.EndsWith(".zip", StringComparison.OrdinalIgnoreCase)
            || path.EndsWith(".ipa", StringComparison.OrdinalIgnoreCase));

    public static bool IsSingleContainerInput(string path) =>
        Directory.Exists(path) || IsArchivePath(path);

    public static bool TrySniffBinary(string path, out BinaryFormat format, out BinaryArchitecture architecture)
    {
        if (BinaryImageLoader.TrySniffFile(path, out var result))
        {
            format = result.Format;
            architecture = result.Architecture;
            return true;
        }

        format = default;
        architecture = BinaryArchitecture.Unknown;
        return false;
    }

    public static bool TrySniffBinary(ReadOnlySpan<byte> header, out BinaryFormat format, out BinaryArchitecture architecture)
    {
        if (BinaryImageLoader.TrySniff(header, out var result))
        {
            format = result.Format;
            architecture = result.Architecture;
            return true;
        }

        format = default;
        architecture = BinaryArchitecture.Unknown;
        return false;
    }

    /// <summary>从单个 <c>.apk</c>、<c>.aab</c>、<c>.xapk</c>、<c>.apks</c>、<c>.zip</c>、<c>.ipa</c> 或目录自动提取/定位 IL2CPP 二进制（ELF/PE/Mach-O）与 <c>global-metadata.dat</c>。</summary>
    public static ResolvedGameInput ResolveContainer(string inputPath)
    {
        var full = Path.GetFullPath(inputPath);
        if (Directory.Exists(full))
        {
            return ResolveDirectory(full);
        }

        if (IsArchivePath(full))
        {
            return ResolveArchive(full);
        }

        throw new FileNotFoundException($"无法识别的输入路径（需要 .apk/.aab/.xapk/.apks/.zip/.ipa 或游戏目录）：{full}", full);
    }

    private static ResolvedGameInput ResolveDirectory(string directory)
    {
        var discoveredBinaries = new List<(string Path, BinaryFormat Format, BinaryArchitecture Arch)>();
        foreach (var fileName in BinaryFileNames)
        {
            foreach (var candidate in SafeEnumerateFiles(directory, fileName, maxDepth: 8))
            {
                if (TrySniffBinary(candidate, out var fmt, out var arch))
                {
                    discoveredBinaries.Add((candidate, fmt, arch));
                }
            }
        }

        var rankedBinaries = discoveredBinaries
            .OrderByDescending(item => ArchitectureRank(item.Arch))
            .ThenByDescending(item => item.Path.Contains("arm64-v8a", StringComparison.OrdinalIgnoreCase))
            .ThenByDescending(item => item.Path.Contains($"{Path.DirectorySeparatorChar}input{Path.DirectorySeparatorChar}", StringComparison.OrdinalIgnoreCase))
            .ThenBy(item => item.Path.Length)
            .ToList();

        var metaCandidates = SafeEnumerateFiles(directory, "global-metadata.dat", maxDepth: 8)
            .OrderByDescending(p => p.Contains($"{Path.DirectorySeparatorChar}input{Path.DirectorySeparatorChar}", StringComparison.OrdinalIgnoreCase))
            .ThenBy(p => p.Length)
            .ToList();

        if (rankedBinaries.Count > 0 && metaCandidates.Count > 0)
        {
            var (bestBinary, bestMeta) = PairClosest(rankedBinaries, metaCandidates);
            var commonRoot = CommonDirectory(bestBinary.Path, bestMeta) ?? directory;
            var script = SafeEnumerateFiles(commonRoot, "script.json", maxDepth: 3).FirstOrDefault()
                ?? SafeEnumerateFiles(directory, "script.json", maxDepth: 4).FirstOrDefault();
            return new ResolvedGameInput(
                bestBinary.Path,
                bestMeta,
                script,
                Path.GetFileName(directory.TrimEnd(Path.DirectorySeparatorChar, Path.AltDirectorySeparatorChar)),
                format: bestBinary.Format,
                architecture: bestBinary.Arch);
        }

        // 目录内含单个或多个 .apk / .aab / .xapk / .ipa：联合提取
        var archives = Directory.EnumerateFiles(directory, "*.*", SearchOption.TopDirectoryOnly)
            .Where(IsArchivePath)
            .OrderByDescending(p => p.Contains("arm64", StringComparison.OrdinalIgnoreCase))
            .ThenByDescending(p => Path.GetFileName(p).Contains("base", StringComparison.OrdinalIgnoreCase))
            .ThenBy(p => p, StringComparer.OrdinalIgnoreCase)
            .ToList();
        if (archives.Count == 0)
        {
            archives = Directory.EnumerateDirectories(directory, "*", SearchOption.TopDirectoryOnly)
                .SelectMany(sub => Directory.EnumerateFiles(sub, "*.*", SearchOption.TopDirectoryOnly))
                .Where(IsArchivePath)
                .OrderByDescending(p => p.Contains("arm64", StringComparison.OrdinalIgnoreCase))
                .ThenByDescending(p => Path.GetFileName(p).Contains("base", StringComparison.OrdinalIgnoreCase))
                .ThenBy(p => p, StringComparer.OrdinalIgnoreCase)
                .ToList();
        }

        if (archives.Count > 0)
        {
            return ExtractFromArchives(
                archives,
                Path.GetFileName(directory.TrimEnd(Path.DirectorySeparatorChar, Path.AltDirectorySeparatorChar)),
                ignoreBadArchives: true);
        }

        throw new FileNotFoundException(
            $"目录 {directory} 中未找到受支持的 IL2CPP 二进制（libil2cpp.so / GameAssembly.dll / GameAssembly.dylib / UnityFramework）+ global-metadata.dat，也未找到 .apk/.aab/.xapk/.apks/.zip/.ipa 包。");
    }

    private static ResolvedGameInput ResolveArchive(string archivePath) =>
        ExtractFromArchives([archivePath], Path.GetFileNameWithoutExtension(archivePath), ignoreBadArchives: false);

    private static ResolvedGameInput ExtractFromArchives(IReadOnlyList<string> archivePaths, string displayName, bool ignoreBadArchives)
    {
        var tempDir = Path.Combine(Path.GetTempPath(), "il2cpp-decompiler-" + Guid.NewGuid().ToString("N")[..12]);
        Directory.CreateDirectory(tempDir);
        RegisterTempDirectory(tempDir);
        BinaryCandidate? bestBinary = null;
        string? metaOut = null;
        string? scriptOut = null;
        try
        {
            foreach (var archivePath in archivePaths)
            {
                try
                {
                    using var zip = ZipFile.OpenRead(archivePath);
                    ScanZip(zip, tempDir, ref bestBinary, ref metaOut, ref scriptOut, depth: 0);
                }
                catch (Exception ex) when (ignoreBadArchives && ex is InvalidDataException or IOException)
                {
                    continue;
                }

                if (bestBinary is { Rank: 4 } && metaOut is not null)
                {
                    break;
                }
            }

            if (bestBinary is null || metaOut is null)
            {
                var missing = bestBinary is null && metaOut is null
                    ? "IL2CPP 二进制（libil2cpp.so / GameAssembly.dll / GameAssembly.dylib / UnityFramework）与 global-metadata.dat"
                    : bestBinary is null
                        ? "受支持的 IL2CPP 二进制（libil2cpp.so / GameAssembly.dll / GameAssembly.dylib / UnityFramework）"
                        : "global-metadata.dat";
                throw new FileNotFoundException($"未能从输入包中提取 {missing}。");
            }

            return new ResolvedGameInput(
                bestBinary.Value.Path,
                metaOut,
                scriptJsonPath: scriptOut,
                displayName,
                tempDir,
                bestBinary.Value.Format,
                bestBinary.Value.Architecture);
        }
        catch
        {
            CleanupTempDirectory(tempDir);
            throw;
        }
    }

    private static void ScanZip(
        ZipArchive archive,
        string tempDir,
        ref BinaryCandidate? bestBinary,
        ref string? metaOut,
        ref string? scriptOut,
        int depth)
    {
        var binaryEntries = new List<(ZipArchiveEntry Entry, string FileName)>();
        foreach (var entry in archive.Entries)
        {
            var normalized = entry.FullName.Replace('\\', '/');
            if (TryMatchBinaryFileName(normalized, out var matchedName))
            {
                binaryEntries.Add((entry, matchedName));
            }
            else if (metaOut is null && IsFileNamed(normalized, "global-metadata.dat"))
            {
                metaOut = Path.Combine(tempDir, "global-metadata.dat");
                entry.ExtractToFile(metaOut, overwrite: true);
            }
            else if (scriptOut is null && IsFileNamed(normalized, "script.json"))
            {
                scriptOut = Path.Combine(tempDir, "script.json");
                entry.ExtractToFile(scriptOut, overwrite: true);
            }
            else if (IsFileNamed(normalized, "unity-version.txt"))
            {
                // 一些裁剪过的 libil2cpp 不再保留 Unity 构建路径；把随包版本提示带到解包目录，
                // 让后续 profile 选择仍能区分同 metadata 版本的 Unity 2022.3 / 6000。
                entry.ExtractToFile(Path.Combine(tempDir, "unity-version.txt"), overwrite: true);
            }
            else if (IsFileNamed(normalized, "globalgamemanagers"))
            {
                // APK 里的 globalgamemanagers 顶部保存真实引擎版本，profile 识别会优先读取它。
                entry.ExtractToFile(Path.Combine(tempDir, "globalgamemanagers"), overwrite: true);
            }
        }

        if (binaryEntries.Count > 0)
        {
            var ordered = binaryEntries
                .OrderByDescending(item => EntrySlicePreference(item.Entry.FullName))
                .ThenBy(item => item.Entry.FullName.Length);
            foreach (var (candidate, fileName) in ordered)
            {
                var probePath = Path.Combine(tempDir, $"{fileName}.{Guid.NewGuid():N}.probe");
                candidate.ExtractToFile(probePath, overwrite: true);
                if (TrySniffBinary(probePath, out var format, out var arch))
                {
                    var rank = ArchitectureRank(arch);
                    if (bestBinary is null || rank > bestBinary.Value.Rank)
                    {
                        var finalPath = Path.Combine(tempDir, fileName);
                        File.Move(probePath, finalPath, overwrite: true);
                        bestBinary = new BinaryCandidate(finalPath, format, arch, rank);
                        if (rank == 4)
                        {
                            break;
                        }

                        continue;
                    }
                }

                try { File.Delete(probePath); } catch { }
            }
        }

        if (bestBinary is { Rank: 4 } && metaOut is not null)
        {
            return;
        }

        if (depth >= 2)
        {
            return;
        }

        var nestedApks = archive.Entries
            .Where(e => e.FullName.EndsWith(".apk", StringComparison.OrdinalIgnoreCase))
            .OrderBy(NestedApkPriority)
            .ThenBy(e => e.FullName, StringComparer.OrdinalIgnoreCase);

        foreach (var entry in nestedApks)
        {
            if (bestBinary is { Rank: 4 } && metaOut is not null)
            {
                return;
            }

            var nestedTempPath = Path.Combine(tempDir, $"nested-{Guid.NewGuid():N}.apk");
            using var diskStream = new FileStream(
                nestedTempPath,
                FileMode.CreateNew,
                FileAccess.ReadWrite,
                FileShare.None,
                bufferSize: 128 * 1024,
                FileOptions.DeleteOnClose);
            try
            {
                using (var entryStream = entry.Open())
                {
                    entryStream.CopyTo(diskStream, 128 * 1024);
                }

                diskStream.Position = 0;
                using var nested = new ZipArchive(diskStream, ZipArchiveMode.Read, leaveOpen: true);
                ScanZip(nested, tempDir, ref bestBinary, ref metaOut, ref scriptOut, depth + 1);
            }
            catch (Exception ex) when (ex is InvalidDataException or IOException)
            {
            }
        }
    }

    private static bool TryMatchBinaryFileName(string normalizedEntryPath, out string matchedFileName)
    {
        foreach (var fileName in BinaryFileNames)
        {
            if (IsFileNamed(normalizedEntryPath, fileName))
            {
                matchedFileName = fileName;
                return true;
            }
        }

        matchedFileName = string.Empty;
        return false;
    }

    private static bool IsFileNamed(string normalizedPath, string fileName) =>
        normalizedPath.Equals(fileName, StringComparison.OrdinalIgnoreCase)
        || normalizedPath.EndsWith("/" + fileName, StringComparison.OrdinalIgnoreCase);

    private static int ArchitectureRank(BinaryArchitecture architecture) => architecture switch
    {
        BinaryArchitecture.AArch64 => 4,
        BinaryArchitecture.X64 => 3,
        BinaryArchitecture.Arm32 => 2,
        BinaryArchitecture.X86 or BinaryArchitecture.RiscV64 or BinaryArchitecture.RiscV32 => 1,
        _ => 0
    };

    private static int EntrySlicePreference(string entryName)
    {
        if (entryName.Contains("arm64-v8a", StringComparison.OrdinalIgnoreCase)
            || entryName.Contains("arm64", StringComparison.OrdinalIgnoreCase)
            || entryName.Contains("aarch64", StringComparison.OrdinalIgnoreCase)
            || entryName.EndsWith("/UnityFramework", StringComparison.OrdinalIgnoreCase)
            || entryName.Equals("UnityFramework", StringComparison.OrdinalIgnoreCase))
        {
            return 4;
        }

        if (entryName.Contains("x86_64", StringComparison.OrdinalIgnoreCase)
            || entryName.Contains("x64", StringComparison.OrdinalIgnoreCase)
            || entryName.EndsWith("GameAssembly.dll", StringComparison.OrdinalIgnoreCase)
            || entryName.EndsWith("GameAssembly.dylib", StringComparison.OrdinalIgnoreCase))
        {
            return 3;
        }

        if (entryName.Contains("armeabi", StringComparison.OrdinalIgnoreCase))
        {
            return 2;
        }

        if (entryName.Contains("x86", StringComparison.OrdinalIgnoreCase))
        {
            return 1;
        }

        return 0;
    }

    private static int NestedApkPriority(ZipArchiveEntry entry)
    {
        var name = Path.GetFileName(entry.FullName);
        if (name.Contains("arm64", StringComparison.OrdinalIgnoreCase))
        {
            return 0;
        }

        if (name.Equals("base.apk", StringComparison.OrdinalIgnoreCase)
            || (!name.Contains("split_config", StringComparison.OrdinalIgnoreCase)
                && !name.Contains("config.", StringComparison.OrdinalIgnoreCase)
                && !name.Contains("asset", StringComparison.OrdinalIgnoreCase)))
        {
            return 1;
        }

        if (name.Contains("armeabi", StringComparison.OrdinalIgnoreCase)
            || name.Contains("x86", StringComparison.OrdinalIgnoreCase)
            || name.Contains("dpi", StringComparison.OrdinalIgnoreCase)
            || name.Contains("asset", StringComparison.OrdinalIgnoreCase))
        {
            return 3;
        }

        return 2;
    }

    private static ((string Path, BinaryFormat Format, BinaryArchitecture Arch) Binary, string Meta) PairClosest(
        IReadOnlyList<(string Path, BinaryFormat Format, BinaryArchitecture Arch)> binaries,
        IReadOnlyList<string> metas)
    {
        var bestBinary = binaries[0];
        var bestMeta = metas[0];
        var bestScore = -1;
        foreach (var bin in binaries)
        {
            foreach (var meta in metas)
            {
                var score = CommonPrefixLength(bin.Path, meta)
                    + ArchitectureRank(bin.Arch) * 1024;
                if (score > bestScore)
                {
                    bestScore = score;
                    bestBinary = bin;
                    bestMeta = meta;
                }
            }
        }

        return (bestBinary, bestMeta);
    }

    private static int CommonPrefixLength(string a, string b)
    {
        var len = Math.Min(a.Length, b.Length);
        var lastSep = 0;
        for (var i = 0; i < len; i++)
        {
            if (char.ToLowerInvariant(a[i]) != char.ToLowerInvariant(b[i]))
            {
                break;
            }

            if (a[i] == Path.DirectorySeparatorChar || a[i] == Path.AltDirectorySeparatorChar)
            {
                lastSep = i;
            }
        }

        return lastSep;
    }

    private static string? CommonDirectory(string a, string b)
    {
        var len = CommonPrefixLength(a, b);
        return len > 0 ? a[..len] : null;
    }

    private static IEnumerable<string> SafeEnumerateFiles(string root, string pattern, int maxDepth)
    {
        var pending = new Queue<(string Dir, int Depth)>();
        pending.Enqueue((root, 0));
        while (pending.Count > 0)
        {
            var (dir, depth) = pending.Dequeue();
            IEnumerable<string> files;
            try
            {
                files = Directory.EnumerateFiles(dir, pattern, SearchOption.TopDirectoryOnly);
            }
            catch
            {
                continue;
            }

            foreach (var file in files)
            {
                yield return file;
            }

            if (depth >= maxDepth)
            {
                continue;
            }

            IEnumerable<string> subdirs;
            try
            {
                subdirs = Directory.EnumerateDirectories(dir, "*", SearchOption.TopDirectoryOnly);
            }
            catch
            {
                continue;
            }

            foreach (var sub in subdirs)
            {
                pending.Enqueue((sub, depth + 1));
            }
        }
    }

    private readonly record struct BinaryCandidate(
        string Path,
        BinaryFormat Format,
        BinaryArchitecture Architecture,
        int Rank);
}
