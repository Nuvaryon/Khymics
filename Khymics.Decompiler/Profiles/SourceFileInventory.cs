namespace Khymics.Decompiler.Profiles;

internal sealed record SourceFileInventory(
    string MetadataHeader,
    List<string> LayoutHeaders,
    string RegistrationHeader,
    List<string> CodegenHeaders,
    List<string> CodegenImplementations,
    List<string> VmImplementations,
    string CodegenEpoch)
{
    public IEnumerable<string> EvidenceFiles =>
        LayoutHeaders
            .Append(MetadataHeader)
            .Append(RegistrationHeader)
            .Concat(CodegenHeaders)
            .Concat(CodegenImplementations)
            .Concat(VmImplementations)
            .Distinct(StringComparer.Ordinal);

    public static SourceFileInventory Discover(string leaf)
    {
        var metadataHeader = FirstContaining(
            leaf,
            "Il2CppGlobalMetadataHeader",
            "vm/GlobalMetadataFileInternals.h",
            "il2cpp-metadata.h",
            "metadata/il2cpp-metadata.h",
            "metadata.h");

        var registrationHeader = FirstContaining(
            leaf,
            "Il2CppCodeRegistration",
            "il2cpp-class-internals.h",
            "class-internals.h",
            "il2cpp-runtime-metadata.h",
            "metadata.h");

        var layoutHeaders = Existing(
            leaf,
            "il2cpp-object-internals.h",
            "object-internals.h",
            "il2cpp-class-internals.h",
            "class-internals.h",
            "Il2CppDefaults.h",
            "il2cpp-runtime-metadata.h",
            "il2cpp-metadata.h",
            "metadata.h",
            "vm/GlobalMetadataFileInternals.h");

        var codegenDirectory = Path.Combine(leaf, "codegen");
        List<string> codegenHeaders = Directory.Exists(codegenDirectory)
            ? Directory.EnumerateFiles(
                    codegenDirectory, "*.h", SearchOption.TopDirectoryOnly)
                .Where(path =>
                    Path.GetFileName(path)!.Contains(
                        "codegen", StringComparison.OrdinalIgnoreCase))
                .OrderBy(path => path, StringComparer.Ordinal)
                .ToList()
            : [];
        List<string> codegenImplementations = Directory.Exists(codegenDirectory)
            ? Directory.EnumerateFiles(
                    codegenDirectory, "*.cpp", SearchOption.TopDirectoryOnly)
                .Where(path =>
                    Path.GetFileName(path)!.Contains(
                        "codegen", StringComparison.OrdinalIgnoreCase))
                .OrderBy(path => path, StringComparer.Ordinal)
                .ToList()
            : [];

        var vmImplementations = Existing(
            leaf,
            "vm/Object.cpp",
            "vm/Array.cpp",
            "vm/Exception.cpp",
            "vm/Class.cpp",
            "vm/Runtime.cpp",
            "vm/String.cpp",
            "vm/MetadataCache.cpp",
            "vm/GlobalMetadata.cpp",
            "vm/Thread.cpp",
            "vm/Monitor.cpp",
            "metadata/GenericMetadata.cpp",
            "gc/GarbageCollector.cpp");

        return new(
            metadataHeader,
            layoutHeaders,
            registrationHeader,
            codegenHeaders,
            codegenImplementations,
            vmImplementations,
            DetectEpoch(codegenHeaders, codegenImplementations));
    }

    private static string DetectEpoch(
        IReadOnlyCollection<string> headers,
        IReadOnlyCollection<string> implementations)
    {
        if (headers.Count == 0)
        {
            return "missing";
        }

        var names = headers
            .Select(path => Path.GetFileName(path)!)
            .ToHashSet(StringComparer.OrdinalIgnoreCase);
        if (names.Contains("il2cpp-codegen-common-big.h") ||
            names.Contains("il2cpp-codegen-common-small.h"))
        {
            return "size-specialized";
        }

        if (names.Contains("il2cpp-codegen-il2cpp.h") ||
            names.Contains("il2cpp-codegen-mono.h"))
        {
            return "backend-split";
        }

        // Unity 2023.2–6000.6 保留了 `il2cpp-codegen.h` 中的 `inline void il2cpp_codegen_register`，
        // 但已统一为带 `il2cpp-codegen.cpp` 的运行时架构，必须先于 legacy-inline 判定。
        if (implementations.Any(path =>
                string.Equals(
                    Path.GetFileName(path),
                    "il2cpp-codegen.cpp", StringComparison.OrdinalIgnoreCase)))
        {
            return "unified-runtime";
        }

        var main = headers.FirstOrDefault(path =>
            string.Equals(
                Path.GetFileName(path),
                "il2cpp-codegen.h", StringComparison.OrdinalIgnoreCase));
        if (main is not null)
        {
            var text = File.ReadAllText(main);
            // Unity 6000.5/6000.6 即使在仅提供头文件的扫描路径下，也含 unified-runtime 专属声明（受限调用两步协议 / box_unbox / il2cpp-codegen-common.h）。
            if (text.Contains("il2cpp_codegen_get_runtime_constrained_call_data", StringComparison.Ordinal)
                || text.Contains("il2cpp_codegen_box_unbox", StringComparison.Ordinal)
                || names.Contains("il2cpp-codegen-common.h"))
            {
                return "unified-runtime";
            }

            if (text.Contains("inline void il2cpp_codegen_register", StringComparison.Ordinal))
            {
                return "legacy-inline";
            }
        }

        return "declaration-only";
    }

    private static string FirstContaining(
        string root,
        string marker,
        params string[] relativePaths)
    {
        foreach (var path in Existing(root, relativePaths))
        {
            if (File.ReadAllText(path).Contains(marker, StringComparison.Ordinal))
            {
                return path;
            }
        }

        throw new FileNotFoundException($"未找到包含 {marker} 的源码头文件。");
    }

    private static List<string> Existing(string root, params string[] relativePaths) =>
        relativePaths
            .Select(path => Path.Combine(
                root,
                path.Replace('/', Path.DirectorySeparatorChar)))
            .Where(File.Exists)
            .Distinct(StringComparer.Ordinal)
            .OrderBy(path => path, StringComparer.Ordinal)
            .ToList();
}
