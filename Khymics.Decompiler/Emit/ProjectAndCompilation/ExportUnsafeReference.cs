using Microsoft.CodeAnalysis;

namespace Khymics.Decompiler.Emit;

/// <summary>Roslyn 与导出的 .NET Standard 工程使用同一份兼容 DLL，离线构建无需再还原包。</summary>
internal static class ExportUnsafeReference
{
    private const string Name = "System.Runtime.CompilerServices.Unsafe";
    private const string FileName = Name + ".dll";
    private const string LicenseName = Name + ".LICENSE.txt";
    private static readonly Lazy<byte[]> Image = new(() => ReadResource(FileName));
    private static readonly Lazy<MetadataReference> Reference = new(() =>
        MetadataReference.CreateFromImage(Image.Value, filePath: FileName));

    internal static void AddToTarget(string framework, List<MetadataReference> references)
    {
        if (NeedsReference(framework, references.Select(r => r.Display)))
        {
            references.Add(Reference.Value);
        }
    }

    internal static IReadOnlyList<string> WriteForProject(string directory, ExportProjectOptions options)
    {
        var references = options.AssemblyReferences ?? [];
        if (!NeedsReference(options.TargetFramework, references))
        {
            return references;
        }

        // 工程生成早于编译诊断修复，修复阶段还可能引入 Unsafe.SizeOf<T>()。
        var output = Directory.CreateDirectory(Path.Combine(directory, "Refs")).FullName;
        File.WriteAllBytes(Path.Combine(output, LicenseName), ReadResource(LicenseName));
        File.WriteAllBytes(Path.Combine(output, FileName), Image.Value);
        return [.. references, Path.Combine("Refs", FileName)];
    }

    private static bool NeedsReference(string framework, IEnumerable<string?> references) =>
        framework.Equals("netstandard2.1", StringComparison.OrdinalIgnoreCase)
        && !references.Any(path =>
            string.Equals(Path.GetFileName(path), FileName, StringComparison.OrdinalIgnoreCase)
            || string.Equals(path, Name, StringComparison.OrdinalIgnoreCase));

    private static byte[] ReadResource(string name)
    {
        using var resource = typeof(ExportUnsafeReference).Assembly.GetManifestResourceStream(name)
            ?? throw new InvalidOperationException($"Missing embedded export dependency {name}.");
        var bytes = new byte[resource.Length];
        resource.ReadExactly(bytes);
        return bytes;
    }
}
