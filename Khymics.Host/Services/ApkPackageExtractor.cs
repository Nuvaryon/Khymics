using System.Buffers.Binary;
using System.Diagnostics;
using System.IO.Compression;
using System.Text;
using System.Text.Json;
using System.Text.RegularExpressions;
using Khymics.Host.Models;

namespace Khymics.Host.Services;

/// <summary>
/// Android APK / XAPK / APKS 安装包解包与架构校验器：
/// 仅提取 Android ARM64 (arm64-v8a / ELF EM_AARCH64) 的 libil2cpp.so 与 global-metadata.dat，
/// 对非 ARM64 架构、Unity Mono 后端、缺失 metadata 等场景给出明确可读的中文提示。
/// </summary>
public static partial class ApkPackageExtractor
{
    private const uint Il2CppMetadataMagic = 0xFAB11BAF;
    private const ushort ElfMachineAArch64 = 183;

    [GeneratedRegex(@"(?:20\d\d|6000)\.\d+\.\d+[a-z]\d+", RegexOptions.Compiled)]
    private static partial Regex UnityVersionRegex();

    public static PackageExtractionResult Extract(string packagePath, string sessionDirectory)
    {
        var clock = Stopwatch.StartNew();
        var fileName = Path.GetFileName(packagePath);
        var ext = Path.GetExtension(packagePath).ToLowerInvariant();
        var format = ext switch
        {
            ".xapk" => "XAPK",
            ".apks" => "APKS",
            ".apk" => "APK",
            _ => ext.TrimStart('.').ToUpperInvariant()
        };

        if (!File.Exists(packagePath))
        {
            return Failure(
                "FILE_NOT_FOUND",
                $"找不到所选安装包：{packagePath}",
                fileName,
                format,
                clock.ElapsedMilliseconds);
        }

        if (ext is not (".apk" or ".xapk" or ".apks"))
        {
            return Failure(
                "UNSUPPORTED_PACKAGE_FORMAT",
                $"暂不支持 {ext} 文件格式。请上传 Android ARM64 的 .apk 或 .xapk 安装包。",
                fileName,
                format,
                clock.ElapsedMilliseconds);
        }

        Directory.CreateDirectory(sessionDirectory);
        var libTargetPath = Path.Combine(sessionDirectory, "libil2cpp.so");
        var metadataTargetPath = Path.Combine(sessionDirectory, "global-metadata.dat");

        string? appName = null;
        string? packageId = null;
        string? appVersion = null;
        string? unityVersion = null;
        var detectedAbis = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        var monoAbis = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        var extractedArm64 = false;
        var extractedMetadata = false;

        try
        {
            using var rootZip = ZipFile.OpenRead(packagePath);

            // 1. 若为 XAPK，先读取 manifest.json 获取应用信息
            var manifestEntry = rootZip.Entries.FirstOrDefault(e =>
                string.Equals(e.FullName, "manifest.json", StringComparison.OrdinalIgnoreCase));
            if (manifestEntry is not null)
            {
                format = "XAPK";
                TryParseXapkManifest(manifestEntry, out appName, out packageId, out appVersion);
            }

            // 2. 扫描顶层 ZIP（普通 APK 直接命中；XAPK 可能同时在顶层放 assets 或子 APK）
            ScanArchive(
                rootZip,
                detectedAbis,
                monoAbis,
                libTargetPath,
                metadataTargetPath,
                ref extractedArm64,
                ref extractedMetadata,
                ref unityVersion);

            // 3. 若为 XAPK / APKS，遍历其中的子 .apk（如 base.apk / config.arm64_v8a.apk / <pkg>.apk）
            var nestedApks = rootZip.Entries
                .Where(e => e.FullName.EndsWith(".apk", StringComparison.OrdinalIgnoreCase) && e.Length > 0)
                .OrderByDescending(e => e.FullName.Contains("arm64", StringComparison.OrdinalIgnoreCase))
                .ThenBy(e => e.FullName, StringComparer.OrdinalIgnoreCase)
                .ToList();

            if (nestedApks.Count > 0 && format == "APK")
            {
                format = "XAPK";
            }

            foreach (var nestedEntry in nestedApks)
            {
                var tempApk = Path.Combine(sessionDirectory, $"_nested_{Guid.NewGuid():N}.apk");
                try
                {
                    nestedEntry.ExtractToFile(tempApk, overwrite: true);
                    using var innerZip = ZipFile.OpenRead(tempApk);
                    ScanArchive(
                        innerZip,
                        detectedAbis,
                        monoAbis,
                        libTargetPath,
                        metadataTargetPath,
                        ref extractedArm64,
                        ref extractedMetadata,
                        ref unityVersion);
                }
                catch (InvalidDataException)
                {
                    // 跳过无效嵌套压缩项
                }
                finally
                {
                    TryDelete(tempApk);
                }
            }

            // 4. 若仍未找到 global-metadata.dat，尝试扫描 XAPK 内的 .obb（部分老游戏将资源放在 OBB ZIP 中）
            if (!extractedMetadata)
            {
                foreach (var obbEntry in rootZip.Entries.Where(e =>
                    e.FullName.EndsWith(".obb", StringComparison.OrdinalIgnoreCase) && e.Length > 0))
                {
                    var tempObb = Path.Combine(sessionDirectory, $"_nested_{Guid.NewGuid():N}.obb");
                    try
                    {
                        obbEntry.ExtractToFile(tempObb, overwrite: true);
                        using var obbZip = ZipFile.OpenRead(tempObb);
                        ScanArchive(
                            obbZip,
                            detectedAbis,
                            monoAbis,
                            libTargetPath,
                            metadataTargetPath,
                            ref extractedArm64,
                            ref extractedMetadata,
                            ref unityVersion);
                        if (extractedMetadata)
                        {
                            break;
                        }
                    }
                    catch (InvalidDataException)
                    {
                        // 某些 OBB 不是标准 ZIP，忽略
                    }
                    finally
                    {
                        TryDelete(tempObb);
                    }
                }
            }
        }
        catch (InvalidDataException ex)
        {
            return Failure(
                "INVALID_ARCHIVE",
                $"无法读取该安装包（压缩包损坏或并非标准 APK / XAPK 格式）：{ex.Message}",
                fileName,
                format,
                clock.ElapsedMilliseconds);
        }

        var abiList = detectedAbis.Order(StringComparer.OrdinalIgnoreCase).ToList();

        // 5. 严格的架构与后端校验
        if (!extractedArm64)
        {
            if (abiList.Count > 0)
            {
                var abisText = string.Join("、", abiList.Select(FormatAbiLabel));
                return new PackageExtractionResult(
                    Success: false,
                    ErrorCode: "UNSUPPORTED_ARCH",
                    ErrorMessage: $"检测到该安装包仅包含 [{abisText}] 架构的 libil2cpp.so。Khymics 当前仅支持 Android ARM64 (arm64-v8a) 架构，暂不支持其他架构，请重新选择包含 arm64-v8a 的 APK / XAPK 安装包。",
                    PackageFileName: fileName,
                    PackageFormat: format,
                    AppName: appName,
                    PackageId: packageId,
                    AppVersion: appVersion,
                    UnityVersion: unityVersion,
                    DetectedAbis: abiList,
                    SelectedAbi: null,
                    IgnoredAbis: abiList,
                    LibIl2CppPath: null,
                    LibIl2CppSize: 0,
                    MetadataPath: null,
                    MetadataSize: 0,
                    MetadataVersion: null,
                    ElfMachine: null,
                    ElapsedMs: clock.ElapsedMilliseconds);
            }

            if (monoAbis.Count > 0)
            {
                var monoText = string.Join("、", monoAbis.Order(StringComparer.OrdinalIgnoreCase));
                return Failure(
                    "MONO_BACKEND",
                    $"检测到该安装包使用的是 Unity Mono 脚本后端（{monoText}），未发现 IL2CPP 原生库（libil2cpp.so）。Khymics 专用于反编译 Android ARM64 Unity IL2CPP 安装包。",
                    fileName,
                    format,
                    clock.ElapsedMilliseconds,
                    appName,
                    packageId,
                    appVersion,
                    unityVersion);
            }

            return Failure(
                "NOT_IL2CPP_APK",
                "未在安装包内检测到 libil2cpp.so。该文件可能不是 Unity IL2CPP Android 游戏包，或原生库经过外置/分包裁剪。",
                fileName,
                format,
                clock.ElapsedMilliseconds,
                appName,
                packageId,
                appVersion,
                unityVersion);
        }

        // 6. 二进制 ELF 头核验：确保 arm64-v8a/libil2cpp.so 确实是 64 位 AArch64 ELF
        var (elfOk, elfMachine, elfError) = ValidateAArch64Elf(libTargetPath);
        if (!elfOk)
        {
            return new PackageExtractionResult(
                Success: false,
                ErrorCode: "UNSUPPORTED_ARCH",
                ErrorMessage: elfError,
                PackageFileName: fileName,
                PackageFormat: format,
                AppName: appName,
                PackageId: packageId,
                AppVersion: appVersion,
                UnityVersion: unityVersion,
                DetectedAbis: abiList,
                SelectedAbi: null,
                IgnoredAbis: abiList,
                LibIl2CppPath: null,
                LibIl2CppSize: 0,
                MetadataPath: null,
                MetadataSize: 0,
                MetadataVersion: null,
                ElfMachine: elfMachine,
                ElapsedMs: clock.ElapsedMilliseconds);
        }

        if (!extractedMetadata || !File.Exists(metadataTargetPath))
        {
            return Failure(
                "MISSING_METADATA",
                "已成功提取 arm64-v8a/libil2cpp.so，但安装包内未找到 global-metadata.dat（可能位于独立 OBB 资源包、热更新目录，或元数据文件名被重命名）。",
                fileName,
                format,
                clock.ElapsedMilliseconds,
                appName,
                packageId,
                appVersion,
                unityVersion,
                abiList,
                "arm64-v8a",
                elfMachine);
        }

        // 7. 核验 global-metadata.dat 头部魔数与版本
        var (metaVersion, metaWarning) = InspectMetadataHeader(metadataTargetPath);
        var ignoredAbis = abiList
            .Where(abi => !string.Equals(abi, "arm64-v8a", StringComparison.OrdinalIgnoreCase))
            .ToList();

        string? warning = metaWarning;
        if (ignoredAbis.Count > 0)
        {
            var abiNote = $"已自动选择 arm64-v8a；包内其余非支持架构（{string.Join("、", ignoredAbis)}）已自动忽略。";
            warning = string.IsNullOrEmpty(warning) ? abiNote : $"{abiNote} {warning}";
        }

        var libInfo = new FileInfo(libTargetPath);
        var metaInfo = new FileInfo(metadataTargetPath);
        return new PackageExtractionResult(
            Success: true,
            ErrorCode: null,
            ErrorMessage: null,
            PackageFileName: fileName,
            PackageFormat: format,
            AppName: appName ?? Path.GetFileNameWithoutExtension(fileName),
            PackageId: packageId,
            AppVersion: appVersion,
            UnityVersion: unityVersion,
            DetectedAbis: abiList,
            SelectedAbi: "arm64-v8a",
            IgnoredAbis: ignoredAbis,
            LibIl2CppPath: libTargetPath,
            LibIl2CppSize: libInfo.Length,
            MetadataPath: metadataTargetPath,
            MetadataSize: metaInfo.Length,
            MetadataVersion: metaVersion,
            ElfMachine: elfMachine,
            ElapsedMs: clock.ElapsedMilliseconds,
            WarningMessage: warning);
    }

    private static void ScanArchive(
        ZipArchive archive,
        HashSet<string> detectedAbis,
        HashSet<string> monoAbis,
        string libTargetPath,
        string metadataTargetPath,
        ref bool extractedArm64,
        ref bool extractedMetadata,
        ref string? unityVersion)
    {
        foreach (var entry in archive.Entries)
        {
            var normalized = entry.FullName.Replace('\\', '/');
            if (normalized.EndsWith("/libil2cpp.so", StringComparison.OrdinalIgnoreCase))
            {
                var abi = ExtractAbiFromPath(normalized);
                if (!string.IsNullOrEmpty(abi))
                {
                    detectedAbis.Add(abi);
                }

                if (!extractedArm64 && string.Equals(abi, "arm64-v8a", StringComparison.OrdinalIgnoreCase))
                {
                    entry.ExtractToFile(libTargetPath, overwrite: true);
                    extractedArm64 = true;
                }
            }
            else if (normalized.Contains("/libmono", StringComparison.OrdinalIgnoreCase)
                && normalized.EndsWith(".so", StringComparison.OrdinalIgnoreCase))
            {
                var abi = ExtractAbiFromPath(normalized);
                if (!string.IsNullOrEmpty(abi))
                {
                    monoAbis.Add(abi);
                }
            }
            else if (!extractedMetadata
                && (normalized.EndsWith("/global-metadata.dat", StringComparison.OrdinalIgnoreCase)
                    || string.Equals(normalized, "global-metadata.dat", StringComparison.OrdinalIgnoreCase)))
            {
                entry.ExtractToFile(metadataTargetPath, overwrite: true);
                extractedMetadata = true;
            }
            else if (unityVersion is null
                && (normalized.EndsWith("/globalgamemanagers", StringComparison.OrdinalIgnoreCase)
                    || normalized.EndsWith("/data.unity3d", StringComparison.OrdinalIgnoreCase)
                    || normalized.EndsWith("/unity default resources", StringComparison.OrdinalIgnoreCase)))
            {
                unityVersion = TryReadUnityVersion(entry);
            }
        }
    }

    private static string? ExtractAbiFromPath(string normalizedPath)
    {
        var parts = normalizedPath.Split('/', StringSplitOptions.RemoveEmptyEntries);
        for (var i = 0; i < parts.Length - 2; i++)
        {
            if (string.Equals(parts[i], "lib", StringComparison.OrdinalIgnoreCase))
            {
                return parts[i + 1];
            }
        }

        return parts.Length >= 2 ? parts[^2] : null;
    }

    private static void TryParseXapkManifest(
        ZipArchiveEntry entry,
        out string? appName,
        out string? packageId,
        out string? appVersion)
    {
        appName = null;
        packageId = null;
        appVersion = null;
        try
        {
            using var stream = entry.Open();
            using var doc = JsonDocument.Parse(stream);
            var root = doc.RootElement;
            if (root.TryGetProperty("name", out var nameEl) && nameEl.ValueKind == JsonValueKind.String)
            {
                appName = nameEl.GetString();
            }

            if (root.TryGetProperty("package_name", out var pkgEl) && pkgEl.ValueKind == JsonValueKind.String)
            {
                packageId = pkgEl.GetString();
            }

            if (root.TryGetProperty("version_name", out var verEl) && verEl.ValueKind == JsonValueKind.String)
            {
                appVersion = verEl.GetString();
            }
        }
        catch
        {
            // manifest.json 解析失败不影响主解包流程
        }
    }

    private static string? TryReadUnityVersion(ZipArchiveEntry entry)
    {
        try
        {
            using var stream = entry.Open();
            var buffer = new byte[Math.Min(entry.Length, 4096)];
            var total = 0;
            while (total < buffer.Length)
            {
                var read = stream.Read(buffer, total, buffer.Length - total);
                if (read <= 0)
                {
                    break;
                }

                total += read;
            }

            var text = Encoding.ASCII.GetString(buffer, 0, total);
            var match = UnityVersionRegex().Match(text);
            return match.Success ? match.Value : null;
        }
        catch
        {
            return null;
        }
    }

    private static (bool Ok, string MachineName, string Error) ValidateAArch64Elf(string elfPath)
    {
        Span<byte> header = stackalloc byte[20];
        using (var fs = File.OpenRead(elfPath))
        {
            if (fs.Read(header) < 20)
            {
                return (false, "Invalid", "提取出的 libil2cpp.so 文件过小，不是合法的 ELF 可执行库。");
            }
        }

        if (header[0] != 0x7F || header[1] != (byte)'E' || header[2] != (byte)'L' || header[3] != (byte)'F')
        {
            return (false, "Non-ELF", "提取出的 libil2cpp.so 不是有效的 ELF 格式（可能已加壳或加密）。");
        }

        var eiClass = header[4]; // 1 = 32-bit, 2 = 64-bit
        var eiData = header[5];  // 1 = little-endian, 2 = big-endian
        var machine = eiData == 2
            ? BinaryPrimitives.ReadUInt16BigEndian(header[18..20])
            : BinaryPrimitives.ReadUInt16LittleEndian(header[18..20]);

        var machineName = machine switch
        {
            183 => "AArch64 (ARM64)",
            40 => "ARM (32-bit)",
            3 => "x86 (32-bit)",
            62 => "x86_64",
            243 => "RISC-V",
            _ => $"ELF Machine #{machine}"
        };

        if (eiClass != 2 || machine != ElfMachineAArch64)
        {
            return (
                false,
                machineName,
                $"校验 libil2cpp.so ELF 头失败：实际架构为 {machineName}（{(eiClass == 2 ? "64位" : "32位")}）。Khymics 当前仅支持 Android ARM64 (AArch64) 架构，暂不支持其他架构。");
        }

        return (true, machineName, string.Empty);
    }

    private static (int? Version, string? Warning) InspectMetadataHeader(string metadataPath)
    {
        Span<byte> header = stackalloc byte[8];
        using var fs = File.OpenRead(metadataPath);
        if (fs.Read(header) < 8)
        {
            return (null, "global-metadata.dat 文件头不完整，可能经过加密或混淆。");
        }

        var magic = BinaryPrimitives.ReadUInt32LittleEndian(header[0..4]);
        var version = BinaryPrimitives.ReadInt32LittleEndian(header[4..8]);
        if (magic != Il2CppMetadataMagic)
        {
            return (null, $"检测到 global-metadata.dat 头部魔数异常（0x{magic:X8}，标准应为 0xFAB11BAF），该包可能对元数据进行了加密或魔改。");
        }

        return (version, null);
    }

    private static string FormatAbiLabel(string abi) => abi.ToLowerInvariant() switch
    {
        "armeabi-v7a" => "armeabi-v7a (32位 ARM)",
        "armeabi" => "armeabi (32位 ARM)",
        "x86" => "x86 (32位)",
        "x86_64" => "x86_64 (64位 x86)",
        "arm64-v8a" => "arm64-v8a (64位 ARM64)",
        _ => abi
    };

    private static PackageExtractionResult Failure(
        string code,
        string message,
        string fileName,
        string format,
        long elapsedMs,
        string? appName = null,
        string? packageId = null,
        string? appVersion = null,
        string? unityVersion = null,
        IReadOnlyList<string>? abis = null,
        string? selectedAbi = null,
        string? elfMachine = null) =>
        new(
            Success: false,
            ErrorCode: code,
            ErrorMessage: message,
            PackageFileName: fileName,
            PackageFormat: format,
            AppName: appName,
            PackageId: packageId,
            AppVersion: appVersion,
            UnityVersion: unityVersion,
            DetectedAbis: abis ?? [],
            SelectedAbi: selectedAbi,
            IgnoredAbis: [],
            LibIl2CppPath: null,
            LibIl2CppSize: 0,
            MetadataPath: null,
            MetadataSize: 0,
            MetadataVersion: null,
            ElfMachine: elfMachine,
            ElapsedMs: elapsedMs);

    private static void TryDelete(string path)
    {
        try
        {
            if (File.Exists(path))
            {
                File.Delete(path);
            }
        }
        catch
        {
            // ignore cleanup error
        }
    }
}
