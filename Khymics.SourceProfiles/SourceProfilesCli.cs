using System.Globalization;
using System.Text;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Profiles;

namespace Khymics.SourceProfiles;

internal static class SourceProfilesCli
{
    private static readonly UTF8Encoding Utf8 = new(false);

    public static int Run(string[] args)
    {
        try
        {
            return args.FirstOrDefault() switch
            {
                "generate" => Generate(args),
                "scan" => Scan(args),
                "catalog" => Catalog(args),
                "resolve" => Resolve(args),
                "ingest-probe" => IngestProbe(args),
                _ => Usage()
            };
        }
        catch (Exception exception)
        {
            Console.Error.WriteLine($"错误：{exception.Message}");
            return 1;
        }
    }

    private static int Generate(string[] args)
    {
        if (!TryExtractTargetOptions(args, out var positional, out var abiSpec, out var targetTriple)
            || positional.Count != 4)
        {
            return Usage();
        }

        var sourceRoot = Path.GetFullPath(positional[1]);
        var unityVersion = positional[2];
        var outputDirectory = Path.GetFullPath(positional[3]);
        Directory.CreateDirectory(outputDirectory);

        var catalog = new UnitySourceCatalog(sourceRoot);
        if (catalog.TryGetVersion(unityVersion) is null)
        {
            var resolved = catalog.Resolve(unityVersion);
            Console.Error.WriteLine(
                $"未找到精确版本 {unityVersion}，使用最近邻源码 {resolved.UnityVersion} "
                + $"(metadata {resolved.MetadataVersion})。");
            unityVersion = resolved.UnityVersion;
        }

        var generator = new SourceProfileGenerator();
        var profile = generator.Generate(sourceRoot, unityVersion, abiSpec);
        var leaf = catalog.GetRequiredVersion(unityVersion).DirectoryPath;
        var prefix = Path.Combine(outputDirectory, unityVersion);
        var profilePath = prefix + ".profile.json";
        var probePath = prefix + ".probe.cpp";
        var probeOutputPath = prefix + ".probe";
        var commandPath = prefix + ".probe-command.json";

        var probe = new ClangProbeGenerator().Generate(
            profile,
            leaf,
            probePath,
            probeOutputPath,
            "clang++",
            abiSpec,
            targetTriple);
        File.WriteAllText(
            profilePath,
            SourceProfileJson.Serialize(profile) + Environment.NewLine,
            Utf8);
        File.WriteAllText(probePath, probe.Source, Utf8);
        File.WriteAllText(
            commandPath,
            SourceProfileJson.Serialize(probe.Command) + Environment.NewLine,
            Utf8);

        Console.WriteLine($"已生成画像：{profilePath}");
        Console.WriteLine($"已生成探针源码：{probePath}");
        Console.WriteLine($"已生成编译命令描述：{commandPath}");
        Console.WriteLine("未执行任何 C++ 编译。");
        return 0;
    }

    private static int IngestProbe(string[] args)
    {
        if (!TryExtractTargetOptions(args, out var positional, out var abiSpec, out _)
            || positional.Count != 4)
        {
            return Usage();
        }

        var profile = SourceProfileJson.Deserialize<SourceProfileBundle>(
            File.ReadAllText(positional[1]));
        var updated = ClangProbeResultParser.Attach(
            profile,
            File.ReadAllText(positional[2]),
            abiSpec);

        var outputPath = Path.GetFullPath(positional[3]);
        Directory.CreateDirectory(Path.GetDirectoryName(outputPath)!);
        File.WriteAllText(
            outputPath,
            SourceProfileJson.Serialize(updated) + Environment.NewLine,
            Utf8);
        Console.WriteLine($"已写入带实测布局的画像：{outputPath}");
        return 0;
    }

    private static bool TryExtractTargetOptions(
        string[] args,
        out List<string> positional,
        out TargetAbiSpec? abiSpec,
        out string? targetTriple)
    {
        positional = [];
        abiSpec = null;
        targetTriple = null;
        string? abiName = null;
        int? pointerSize = null;

        for (var i = 0; i < args.Length; i++)
        {
            var arg = args[i];
            if (arg is "--abi" or "-a")
            {
                if (i + 1 >= args.Length)
                {
                    return false;
                }

                abiName = args[++i];
                continue;
            }

            if (arg is "--target" or "-t")
            {
                if (i + 1 >= args.Length)
                {
                    return false;
                }

                targetTriple = args[++i];
                continue;
            }

            if (arg is "--pointer-size" or "-p")
            {
                if (i + 1 >= args.Length
                    || !int.TryParse(args[++i], NumberStyles.Integer, CultureInfo.InvariantCulture, out var parsed)
                    || parsed is not (4 or 8))
                {
                    return false;
                }

                pointerSize = parsed;
                continue;
            }

            positional.Add(arg);
        }

        if (abiName is not null)
        {
            if (!TryResolveAbi(abiName, out var resolvedSpec))
            {
                throw new ArgumentException($"未知目标 ABI：\"{abiName}\"。");
            }

            abiSpec = resolvedSpec;
        }
        else if (targetTriple is not null)
        {
            abiSpec = InferAbiFromTriple(targetTriple, pointerSize);
        }
        else if (pointerSize is { } ptr)
        {
            abiSpec = TargetAbiSpec.ForPointerSize(ptr);
        }

        return true;
    }

    private static bool TryResolveAbi(string name, out TargetAbiSpec spec)
    {
        var normalized = name.Trim().Replace('-', '_').ToLowerInvariant();
        switch (normalized)
        {
            case "aapcs64" or "arm64" or "aarch64" or "lp64":
                spec = TargetAbiSpec.Aapcs64;
                return true;
            case "applearm64" or "apple_arm64" or "ios" or "darwin_arm64":
                spec = TargetAbiSpec.From(TargetAbi.AppleArm64);
                return true;
            case "winarm64" or "win_arm64":
                spec = TargetAbiSpec.From(TargetAbi.WinArm64);
                return true;
            case "aapcs32" or "arm32" or "armv7" or "armeabi_v7a" or "ilp32":
                spec = TargetAbiSpec.From(TargetAbi.Aapcs32);
                return true;
            case "win64" or "llp64" or "x64_win" or "win_x64":
                spec = TargetAbiSpec.From(TargetAbi.Win64);
                return true;
            case "sysv_x64" or "x64" or "x86_64" or "amd64":
                spec = TargetAbiSpec.From(TargetAbi.SysV_x64);
                return true;
            case "x86_cdecl" or "x86" or "i686":
                spec = TargetAbiSpec.From(TargetAbi.X86_Cdecl);
                return true;
            case "x86_stdcall" or "win32":
                spec = TargetAbiSpec.From(TargetAbi.X86_Stdcall, isWindowsX86: normalized == "win32");
                return true;
            case "riscv64" or "riscv_lp64d" or "rv64":
                spec = TargetAbiSpec.From(TargetAbi.RiscV_LP64D);
                return true;
            case "riscv32" or "riscv_ilp32d" or "rv32":
                spec = TargetAbiSpec.From(TargetAbi.RiscV_ILP32D);
                return true;
            default:
                spec = default!;
                return false;
        }
    }

    private static TargetAbiSpec InferAbiFromTriple(string triple, int? pointerSize)
    {
        var lower = triple.ToLowerInvariant();
        if (lower.Contains("windows", StringComparison.Ordinal) || lower.Contains("msvc", StringComparison.Ordinal) || lower.Contains("mingw", StringComparison.Ordinal))
        {
            if (lower.Contains("aarch64", StringComparison.Ordinal) || lower.Contains("arm64", StringComparison.Ordinal))
            {
                return TargetAbiSpec.From(TargetAbi.WinArm64);
            }

            if (lower.Contains("i386", StringComparison.Ordinal) || lower.Contains("i686", StringComparison.Ordinal) || lower.Contains("x86", StringComparison.Ordinal) && !lower.Contains("x86_64", StringComparison.Ordinal))
            {
                return TargetAbiSpec.From(TargetAbi.X86_Cdecl, isWindowsX86: true);
            }

            return TargetAbiSpec.From(TargetAbi.Win64);
        }

        if (lower.Contains("apple", StringComparison.Ordinal) || lower.Contains("darwin", StringComparison.Ordinal) || lower.Contains("ios", StringComparison.Ordinal))
        {
            return TargetAbiSpec.From(TargetAbi.AppleArm64);
        }

        if (lower.Contains("armv7", StringComparison.Ordinal) || lower.Contains("arm", StringComparison.Ordinal) && !lower.Contains("arm64", StringComparison.Ordinal))
        {
            return TargetAbiSpec.From(TargetAbi.Aapcs32);
        }

        if (lower.Contains("x86_64", StringComparison.Ordinal) || lower.Contains("amd64", StringComparison.Ordinal))
        {
            return TargetAbiSpec.From(TargetAbi.SysV_x64);
        }

        if (lower.Contains("i386", StringComparison.Ordinal) || lower.Contains("i686", StringComparison.Ordinal))
        {
            return TargetAbiSpec.From(TargetAbi.X86_Cdecl);
        }

        if (lower.Contains("riscv64", StringComparison.Ordinal))
        {
            return TargetAbiSpec.From(TargetAbi.RiscV_LP64D);
        }

        if (lower.Contains("riscv32", StringComparison.Ordinal))
        {
            return TargetAbiSpec.From(TargetAbi.RiscV_ILP32D);
        }

        return TargetAbiSpec.ForPointerSize(pointerSize ?? 8);
    }

    private static int Scan(string[] args)
    {
        if (args.Length != 3)
        {
            return Usage();
        }

        var sourceRoot = Path.GetFullPath(args[1]);
        var outputPath = Path.GetFullPath(args[2]);
        Directory.CreateDirectory(Path.GetDirectoryName(outputPath)!);
        var result = new SourceProfileGenerator().Scan(sourceRoot);
        File.WriteAllText(
            outputPath,
            SourceProfileJson.Serialize(result) + Environment.NewLine,
            Utf8);
        Console.WriteLine(
            $"已扫描 {result.Profiles.Count} 个 Unity 版本：{outputPath}");
        return 0;
    }

    private static int Catalog(string[] args)
    {
        if (args.Length != 3)
        {
            return Usage();
        }

        var catalog = new UnitySourceCatalog(Path.GetFullPath(args[1]));
        var outputPath = Path.GetFullPath(args[2]);
        Directory.CreateDirectory(Path.GetDirectoryName(outputPath)!);
        var rows = catalog.Versions
            .Select(item => new SourceCatalogEntry(
                item.UnityVersion,
                item.MetadataVersion,
                UnityVersionComparer.Family(item.UnityVersion),
                item.DirectoryPath))
            .ToList();
        File.WriteAllText(
            outputPath,
            SourceProfileJson.Serialize(rows) + Environment.NewLine,
            Utf8);
        Console.WriteLine($"已编目 {rows.Count} 个 Unity 版本：{outputPath}");
        return 0;
    }

    private static int Resolve(string[] args)
    {
        if (args.Length is < 3 or > 4)
        {
            return Usage();
        }

        int? metadata = null;
        if (args.Length == 4)
        {
            if (!int.TryParse(args[3], NumberStyles.Integer, CultureInfo.InvariantCulture, out var parsed) || parsed <= 0)
            {
                Console.Error.WriteLine($"错误：无效的 metadata 版本号 \"{args[3]}\"。");
                return Usage();
            }

            metadata = parsed;
        }

        var catalog = new UnitySourceCatalog(Path.GetFullPath(args[1]));
        var version = catalog.Resolve(args[2], metadata);
        Console.WriteLine($"{version.UnityVersion} metadata={version.MetadataVersion}");
        Console.WriteLine(version.DirectoryPath);
        return 0;
    }

    private static int Usage()
    {
        Console.Error.WriteLine("用法：");
        Console.Error.WriteLine(
            "  Khymics.SourceProfiles generate <源码根目录> <Unity版本> <输出目录> [--abi <名称>] [--target <三元组>] [--pointer-size <4|8>]");
        Console.Error.WriteLine(
            "  Khymics.SourceProfiles catalog <源码根目录> <输出JSON>");
        Console.Error.WriteLine(
            "  Khymics.SourceProfiles resolve <源码根目录> <Unity版本> [metadata版本]");
        Console.Error.WriteLine(
            "  Khymics.SourceProfiles scan <源码根目录> <输出JSON>");
        Console.Error.WriteLine(
            "  Khymics.SourceProfiles ingest-probe <画像JSON> <探针输出> <输出画像JSON> [--abi <名称>] [--target <三元组>] [--pointer-size <4|8>]");
        return 2;
    }
}

file sealed record SourceCatalogEntry(
    string UnityVersion,
    int MetadataVersion,
    string? Family,
    string DirectoryPath);
