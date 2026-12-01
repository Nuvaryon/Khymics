using System.IO.Compression;

namespace Khymics.Decompiler.Cli;

/// <summary>
/// 一键输入解析器：将 <c>.apk</c>、<c>.xapk</c> / <c>.apks</c> / <c>.zip</c>、游戏目录（含拆包目录或 APK 集合目录）
/// 或直接给出的 <c>libil2cpp.so</c> + <c>global-metadata.dat</c> 统一解析为可立即反编译的二进制与元数据路径。
/// </summary>
internal sealed class ResolvedGameInput : IDisposable
{
    private readonly string? _tempDirectory;

    public ResolvedGameInput(
        string elfPath,
        string metadataPath,
        string? scriptJsonPath,
        string displayName,
        string? tempDirectory = null)
    {
        ElfPath = elfPath;
        MetadataPath = metadataPath;
        ScriptJsonPath = scriptJsonPath;
        DisplayName = displayName;
        _tempDirectory = tempDirectory;
    }

    public string ElfPath { get; }
    public string MetadataPath { get; }
    public string? ScriptJsonPath { get; }
    public string DisplayName { get; }

    public void Dispose()
    {
        if (!string.IsNullOrEmpty(_tempDirectory) && Directory.Exists(_tempDirectory))
        {
            try
            {
                Directory.Delete(_tempDirectory, recursive: true);
            }
            catch
            {
                // 临时目录清理失败不影响主流程结果。
            }
        }
    }

    public static bool IsArchivePath(string path) =>
        File.Exists(path)
        && (path.EndsWith(".apk", StringComparison.OrdinalIgnoreCase)
            || path.EndsWith(".aab", StringComparison.OrdinalIgnoreCase)
            || path.EndsWith(".xapk", StringComparison.OrdinalIgnoreCase)
            || path.EndsWith(".apks", StringComparison.OrdinalIgnoreCase)
            || path.EndsWith(".zip", StringComparison.OrdinalIgnoreCase));

    public static bool IsSingleContainerInput(string path) =>
        Directory.Exists(path) || IsArchivePath(path);

    /// <summary>从单个 <c>.apk</c>、<c>.aab</c>、<c>.xapk</c>、<c>.apks</c>、<c>.zip</c> 或目录自动提取/定位 ARM64 <c>libil2cpp.so</c> 与 <c>global-metadata.dat</c>。</summary>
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

        throw new FileNotFoundException($"无法识别的输入路径（需要 .apk/.aab/.xapk/.apks/.zip 或游戏目录）：{full}", full);
    }

    private static ResolvedGameInput ResolveDirectory(string directory)
    {
        // 1. 优先直接寻找已解包的 ARM64 libil2cpp.so 与 global-metadata.dat（深度放宽到 8 以覆盖 base/assets/bin/Data/Managed/Metadata/ 等拆包路径）。
        var allElfCandidates = SafeEnumerateFiles(directory, "libil2cpp.so", maxDepth: 8).ToList();
        var elfCandidates = allElfCandidates
            .Where(IsArm64ElfFile)
            .OrderByDescending(p => p.Contains("arm64-v8a", StringComparison.OrdinalIgnoreCase))
            .ThenByDescending(p => p.Contains($"{Path.DirectorySeparatorChar}input{Path.DirectorySeparatorChar}", StringComparison.OrdinalIgnoreCase))
            .ThenBy(p => p.Length)
            .ToList();
        var metaCandidates = SafeEnumerateFiles(directory, "global-metadata.dat", maxDepth: 8)
            .OrderByDescending(p => p.Contains($"{Path.DirectorySeparatorChar}input{Path.DirectorySeparatorChar}", StringComparison.OrdinalIgnoreCase))
            .ThenBy(p => p.Length)
            .ToList();

        if (elfCandidates.Count > 0 && metaCandidates.Count > 0)
        {
            // 优先按最长公共目录前缀配对 ELF 与 metadata，防止目录下含多个版本/游戏时张冠李戴。
            var (bestElf, bestMeta) = PairClosest(elfCandidates, metaCandidates);
            var commonRoot = CommonDirectory(bestElf, bestMeta) ?? directory;
            var script = SafeEnumerateFiles(commonRoot, "script.json", maxDepth: 3).FirstOrDefault()
                ?? SafeEnumerateFiles(directory, "script.json", maxDepth: 4).FirstOrDefault();
            return new ResolvedGameInput(
                bestElf,
                bestMeta,
                script,
                Path.GetFileName(directory.TrimEnd(Path.DirectorySeparatorChar, Path.AltDirectorySeparatorChar)));
        }

        // 2. 目录内含单个或多个 .apk / .aab / .xapk（例如 base.apk + split_config.arm64_v8a.apk）：联合提取！
        var archives = Directory.EnumerateFiles(directory, "*.*", SearchOption.TopDirectoryOnly)
            .Where(IsArchivePath)
            .OrderByDescending(p => p.Contains("arm64", StringComparison.OrdinalIgnoreCase))
            .ThenByDescending(p => Path.GetFileName(p).Contains("base", StringComparison.OrdinalIgnoreCase))
            .ThenBy(p => p, StringComparer.OrdinalIgnoreCase)
            .ToList();
        if (archives.Count == 0)
        {
            // 兼容一层子目录如 game_10/apks/*.apk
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
            return ExtractFromArchives(archives, Path.GetFileName(directory.TrimEnd(Path.DirectorySeparatorChar, Path.AltDirectorySeparatorChar)), ignoreBadArchives: true);
        }

        if (allElfCandidates.Count > 0 && elfCandidates.Count == 0)
        {
            throw new InvalidDataException(
                $"目录 {directory} 中仅找到非 ARM64 架构的 libil2cpp.so（当前仅支持 ARM64 ELF64）。");
        }

        throw new FileNotFoundException(
            $"目录 {directory} 中未找到 ARM64 libil2cpp.so + global-metadata.dat，也未找到 .apk/.aab/.xapk/.apks/.zip 包。");
    }

    private static ResolvedGameInput ResolveArchive(string archivePath) =>
        ExtractFromArchives([archivePath], Path.GetFileNameWithoutExtension(archivePath), ignoreBadArchives: false);

    private static ResolvedGameInput ExtractFromArchives(IReadOnlyList<string> archivePaths, string displayName, bool ignoreBadArchives)
    {
        var tempDir = Path.Combine(Path.GetTempPath(), "il2cpp-decompiler-" + Guid.NewGuid().ToString("N")[..12]);
        Directory.CreateDirectory(tempDir);
        string? elfOut = null;
        string? metaOut = null;
        string? scriptOut = null;
        try
        {
            foreach (var archivePath in archivePaths)
            {
                try
                {
                    using var zip = ZipFile.OpenRead(archivePath);
                    ScanZip(zip, tempDir, ref elfOut, ref metaOut, ref scriptOut, depth: 0);
                }
                catch (Exception ex) when (ignoreBadArchives && ex is InvalidDataException or IOException)
                {
                    continue;
                }

                if (elfOut is not null && metaOut is not null)
                {
                    break;
                }
            }

            if (elfOut is null || metaOut is null)
            {
                var missing = elfOut is null && metaOut is null
                    ? "lib/arm64-v8a/libil2cpp.so 与 global-metadata.dat"
                    : elfOut is null
                        ? "lib/arm64-v8a/libil2cpp.so（仅支持 ARM64 ELF）"
                        : "assets/bin/Data/Managed/Metadata/global-metadata.dat";
                throw new FileNotFoundException($"未能从输入包中提取 {missing}。");
            }

            return new ResolvedGameInput(elfOut, metaOut, scriptJsonPath: scriptOut, displayName, tempDir);
        }
        catch
        {
            try
            {
                Directory.Delete(tempDir, recursive: true);
            }
            catch
            {
            }

            throw;
        }
    }

    private static void ScanZip(
        ZipArchive archive,
        string tempDir,
        ref string? elfOut,
        ref string? metaOut,
        ref string? scriptOut,
        int depth)
    {
        // 第一轮：精确匹配本层中的 ARM64 libil2cpp.so、global-metadata.dat 与可选 script.json。
        var fallbackElfs = new List<ZipArchiveEntry>();
        foreach (var entry in archive.Entries)
        {
            var normalized = entry.FullName.Replace('\\', '/');
            var isIl2CppSo = normalized.Equals("libil2cpp.so", StringComparison.OrdinalIgnoreCase)
                || normalized.EndsWith("/libil2cpp.so", StringComparison.OrdinalIgnoreCase);
            var isMetadata = normalized.Equals("global-metadata.dat", StringComparison.OrdinalIgnoreCase)
                || normalized.EndsWith("/global-metadata.dat", StringComparison.OrdinalIgnoreCase);
            var isScript = normalized.Equals("script.json", StringComparison.OrdinalIgnoreCase)
                || normalized.EndsWith("/script.json", StringComparison.OrdinalIgnoreCase);

            if (elfOut is null && isIl2CppSo)
            {
                if (normalized.Contains("arm64-v8a", StringComparison.OrdinalIgnoreCase))
                {
                    var probePath = Path.Combine(tempDir, "libil2cpp.arm64.probe.so");
                    entry.ExtractToFile(probePath, overwrite: true);
                    if (IsArm64ElfFile(probePath))
                    {
                        elfOut = Path.Combine(tempDir, "libil2cpp.so");
                        File.Move(probePath, elfOut, overwrite: true);
                    }
                    else
                    {
                        try { File.Delete(probePath); } catch { }
                    }
                }
                else
                {
                    fallbackElfs.Add(entry);
                }
            }
            else if (metaOut is null && isMetadata)
            {
                metaOut = Path.Combine(tempDir, "global-metadata.dat");
                entry.ExtractToFile(metaOut, overwrite: true);
            }
            else if (scriptOut is null && isScript)
            {
                scriptOut = Path.Combine(tempDir, "script.json");
                entry.ExtractToFile(scriptOut, overwrite: true);
            }
        }

        // 若未命中标准 arm64-v8a 路径，按优先级依次探测所有候选 libil2cpp.so，避免被首个 armeabi-v7a 条目截胡。
        if (elfOut is null && fallbackElfs.Count > 0)
        {
            var orderedFallbacks = fallbackElfs
                .OrderByDescending(e => e.FullName.Contains("arm64", StringComparison.OrdinalIgnoreCase) || e.FullName.Contains("aarch64", StringComparison.OrdinalIgnoreCase))
                .ThenBy(e => e.FullName.Contains("armeabi", StringComparison.OrdinalIgnoreCase) || e.FullName.Contains("x86", StringComparison.OrdinalIgnoreCase) ? 1 : 0)
                .ThenBy(e => e.FullName.Length);
            foreach (var candidate in orderedFallbacks)
            {
                var probePath = Path.Combine(tempDir, "libil2cpp.probe.so");
                candidate.ExtractToFile(probePath, overwrite: true);
                if (IsArm64ElfFile(probePath))
                {
                    elfOut = Path.Combine(tempDir, "libil2cpp.so");
                    File.Move(probePath, elfOut, overwrite: true);
                    break;
                }

                try { File.Delete(probePath); } catch { }
            }
        }

        if (elfOut is not null && metaOut is not null)
        {
            return;
        }

        // 第二轮：支持 .xapk / .apks 内嵌的拆分 APK（优先探测 arm64 与 base APK，避免把数 GB 资源/语言分包白白解压到磁盘）。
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
            if (elfOut is not null && metaOut is not null)
            {
                return;
            }

            // 流式落盘到临时文件（DeleteOnClose）而非整包读进 MemoryStream，避免 1–2GB base.apk 造成数 GB 峰值内存/OOM。
            var nestedTempPath = Path.Combine(tempDir, $"nested-{Guid.NewGuid():N}.apk");
            using var diskStream = new FileStream(
                nestedTempPath,
                FileMode.CreateNew,
                FileAccess.ReadWrite,
                FileShare.None,
                bufferSize: 128 * 1024,
                FileOptions.DeleteOnClose);
            using (var entryStream = entry.Open())
            {
                entryStream.CopyTo(diskStream, 128 * 1024);
            }

            diskStream.Position = 0;
            try
            {
                using var nested = new ZipArchive(diskStream, ZipArchiveMode.Read, leaveOpen: true);
                ScanZip(nested, tempDir, ref elfOut, ref metaOut, ref scriptOut, depth + 1);
            }
            catch (InvalidDataException)
            {
            }
        }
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

    private static bool IsArm64ElfFile(string path)
    {
        try
        {
            Span<byte> header = stackalloc byte[20];
            using var fs = File.OpenRead(path);
            return fs.Read(header) >= 20
                && header[0] == 0x7F && header[1] == (byte)'E' && header[2] == (byte)'L' && header[3] == (byte)'F'
                && header[4] == 2 // ELF64
                && System.Buffers.Binary.BinaryPrimitives.ReadUInt16LittleEndian(header[18..20]) == 183; // EM_AARCH64
        }
        catch
        {
            return false;
        }
    }

    private static (string Elf, string Meta) PairClosest(IReadOnlyList<string> elfs, IReadOnlyList<string> metas)
    {
        var bestElf = elfs[0];
        var bestMeta = metas[0];
        var bestScore = -1;
        foreach (var elf in elfs)
        {
            foreach (var meta in metas)
            {
                var score = CommonPrefixLength(elf, meta)
                    + (elf.Contains("arm64-v8a", StringComparison.OrdinalIgnoreCase) ? 1024 : 0);
                if (score > bestScore)
                {
                    bestScore = score;
                    bestElf = elf;
                    bestMeta = meta;
                }
            }
        }

        return (bestElf, bestMeta);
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
}
