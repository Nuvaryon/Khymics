using System.Text;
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
        if (args.Length != 4)
        {
            return Usage();
        }

        var sourceRoot = Path.GetFullPath(args[1]);
        var unityVersion = args[2];
        var outputDirectory = Path.GetFullPath(args[3]);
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
        var profile = generator.Generate(sourceRoot, unityVersion);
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
            probeOutputPath);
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
        if (args.Length != 4)
        {
            return Usage();
        }

        var profile = SourceProfileJson.Deserialize<SourceProfileBundle>(
            File.ReadAllText(args[1]));
        var updated = ClangProbeResultParser.Attach(
            profile,
            File.ReadAllText(args[2]));
        var outputPath = Path.GetFullPath(args[3]);
        Directory.CreateDirectory(Path.GetDirectoryName(outputPath)!);
        File.WriteAllText(
            outputPath,
            SourceProfileJson.Serialize(updated) + Environment.NewLine,
            Utf8);
        Console.WriteLine($"已写入带实测布局的画像：{outputPath}");
        return 0;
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

        var catalog = new UnitySourceCatalog(Path.GetFullPath(args[1]));
        int? metadata = args.Length == 4 ? int.Parse(args[3]) : null;
        var version = catalog.Resolve(args[2], metadata);
        Console.WriteLine($"{version.UnityVersion} metadata={version.MetadataVersion}");
        Console.WriteLine(version.DirectoryPath);
        return 0;
    }

    private static int Usage()
    {
        Console.Error.WriteLine("用法：");
        Console.Error.WriteLine(
            "  Khymics.SourceProfiles generate <源码根目录> <Unity版本> <输出目录>");
        Console.Error.WriteLine(
            "  Khymics.SourceProfiles catalog <源码根目录> <输出JSON>");
        Console.Error.WriteLine(
            "  Khymics.SourceProfiles resolve <源码根目录> <Unity版本> [metadata版本]");
        Console.Error.WriteLine(
            "  Khymics.SourceProfiles scan <源码根目录> <输出JSON>");
        Console.Error.WriteLine(
            "  Khymics.SourceProfiles ingest-probe <画像JSON> <探针输出> <输出画像JSON>");
        return 2;
    }
}

file sealed record SourceCatalogEntry(
    string UnityVersion,
    int MetadataVersion,
    string? Family,
    string DirectoryPath);
