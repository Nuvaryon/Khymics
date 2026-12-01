using System.Buffers.Binary;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using System.Xml.Linq;
using Khymics.Decompiler.Metadata;

namespace Khymics.Decompiler.Emit;

/// <summary>可构建导出工程的生成选项。</summary>
public sealed record ExportProjectOptions(
    string TargetFramework = "netstandard2.1",
    string LangVersion = "latest",
    bool AllowUnsafeBlocks = true,
    bool EmitAsmdef = true,
    IReadOnlyList<string>? AssemblyReferences = null,
    IReadOnlyList<string>? ProjectReferences = null);

/// <summary>
/// 导出目录的工程文件与跨平台文件名治理：
/// <list type="bullet">
/// <item>跨平台安全文件名（拦截 Windows 保留设备名 <c>CON</c>/<c>PRN</c>/<c>AUX</c>/<c>NUL</c>/<c>COM1–9</c>/<c>LPT1–9</c> 与非法字符）；</item>
/// <item>按需生成 <c>Il2CppIntrinsics.g.cs</c>（任何导出的 <c>.cs</c> 引用了 <c>Il2CppIntrinsics</c> 即写出，避免 CS0103）；</item>
/// <item>生成可直接 <c>dotnet build</c> 的 SDK 风格 <c>.csproj</c> 与 Unity <c>.asmdef</c>。</item>
/// </list>
/// </summary>
public static class ExportProjectWriter
{
    private static readonly HashSet<string> WindowsReservedNames = new(StringComparer.OrdinalIgnoreCase)
    {
        "CON", "PRN", "AUX", "NUL",
        "COM1", "COM2", "COM3", "COM4", "COM5", "COM6", "COM7", "COM8", "COM9",
        "LPT1", "LPT2", "LPT3", "LPT4", "LPT5", "LPT6", "LPT7", "LPT8", "LPT9"
    };

    private static readonly HashSet<char> InvalidChars =
        Path.GetInvalidFileNameChars()
            .Concat(['<', '>', '`', '|', ':', '*', '?', '"', '\\', '/', ',', '[', ']'])
            .ToHashSet();

    /// <summary>
    /// 跨平台安全文件名段（不含扩展名）。拦截 Unix/Windows 非法字符、控制字符、首尾空白、尾部点号，
    /// 以及 Windows 设备保留名（混淆器常见将类命名为 <c>Con</c> / <c>Aux</c> / <c>Prn</c> / <c>Nul</c>）。
    /// </summary>
    public static string SafeFileName(string? value, string fallback = "Unknown")
    {
        if (string.IsNullOrWhiteSpace(value))
        {
            return fallback;
        }

        var builder = new StringBuilder(value.Length);
        foreach (var ch in value)
        {
            builder.Append(InvalidChars.Contains(ch) || char.IsControl(ch) ? '_' : ch);
        }

        // Windows 禁止文件名以空格或点结尾。
        var sanitized = builder.ToString().Trim().TrimEnd('.');
        if (sanitized.Length == 0)
        {
            return fallback;
        }

        // 检查主干名（第一个点之前）是否命中 Windows 保留设备名（例如 "CON" 或 "CON.txt"）。
        var dot = sanitized.IndexOf('.');
        var stem = dot >= 0 ? sanitized[..dot] : sanitized;
        if (WindowsReservedNames.Contains(stem))
        {
            sanitized = "_" + sanitized;
        }

        // 限制单段文件名/目录名长度（防混淆超长名触发 Unix NAME_MAX=255 或 Windows MAX_PATH=260 崩溃）。
        const int maxSegmentLength = 120;
        if (sanitized.Length > maxSegmentLength)
        {
            var hash = Convert.ToHexString(SHA256.HashData(Encoding.UTF8.GetBytes(value)))[..8];
            sanitized = $"{sanitized[..(maxSegmentLength - 9)]}_{hash}";
        }

        return sanitized;
    }

    /// <summary>
    /// 若输出目录内任意导出的 <c>.cs</c> 文件引用了 <c>Il2CppIntrinsics</c>，写出 <c>Il2CppIntrinsics.g.cs</c>。
    /// 返回是否写出。
    /// </summary>
    public static bool WriteIntrinsicsIfNeeded(string outputDirectory)
    {
        ArgumentNullException.ThrowIfNull(outputDirectory);
        if (!Directory.Exists(outputDirectory))
        {
            return false;
        }

        var intrinsicsPath = Path.Combine(outputDirectory, "Il2CppIntrinsics.g.cs");
        var needsIntrinsics = false;
        foreach (var file in Directory.EnumerateFiles(outputDirectory, "*.cs", SearchOption.AllDirectories))
        {
            if (string.Equals(Path.GetFullPath(file), Path.GetFullPath(intrinsicsPath), StringComparison.OrdinalIgnoreCase))
            {
                continue;
            }

            if (File.ReadAllText(file).Contains("Il2CppIntrinsics", StringComparison.Ordinal))
            {
                needsIntrinsics = true;
                break;
            }
        }

        if (!needsIntrinsics)
        {
            return false;
        }

        File.WriteAllText(intrinsicsPath, IntrinsicSupportSource.Source + Environment.NewLine);
        return true;
    }

    /// <summary>写出 SDK 风格的 <c>&lt;AssemblyName&gt;.csproj</c>。</summary>
    public static string WriteCsproj(string outputDirectory, string assemblyName, ExportProjectOptions? options = null)
    {
        ArgumentNullException.ThrowIfNull(outputDirectory);
        Directory.CreateDirectory(outputDirectory);
        options ??= new ExportProjectOptions();

        var cleanName = SafeFileName(StripExtension(assemblyName), "ExportedAssembly");
        var propertyGroup = new XElement(
            "PropertyGroup",
            new XElement("TargetFramework", options.TargetFramework),
            new XElement("AssemblyName", cleanName),
            new XElement("RootNamespace", cleanName),
            new XElement("LangVersion", options.LangVersion),
            new XElement("AllowUnsafeBlocks", options.AllowUnsafeBlocks ? "true" : "false"),
            new XElement("ImplicitUsings", "disable"),
            new XElement("Nullable", "disable"),
            new XElement("GenerateAssemblyInfo", "false"),
            new XElement("EnableDefaultCompileItems", "true"),
            new XElement("NoWarn", "$(NoWarn);SYSLIB0011;SYSLIB0014;SYSLIB0021;SYSLIB0022;SYSLIB0023;SYSLIB0050;SYSLIB0051"));

        var project = new XElement(
            "Project",
            new XAttribute("Sdk", "Microsoft.NET.Sdk"),
            propertyGroup);

        if (options.AssemblyReferences is { Count: > 0 } refs)
        {
            var itemGroup = new XElement("ItemGroup");
            foreach (var reference in refs.Where(r => !string.IsNullOrWhiteSpace(r)).Distinct(StringComparer.OrdinalIgnoreCase))
            {
                if (reference.EndsWith(".dll", StringComparison.OrdinalIgnoreCase))
                {
                    itemGroup.Add(new XElement(
                        "Reference",
                        new XAttribute("Include", Path.GetFileNameWithoutExtension(reference)),
                        new XElement("HintPath", reference)));
                }
                else
                {
                    itemGroup.Add(new XElement("Reference", new XAttribute("Include", reference)));
                }
            }

            if (itemGroup.HasElements)
            {
                project.Add(itemGroup);
            }
        }

        if (options.ProjectReferences is { Count: > 0 } projectRefs)
        {
            var projGroup = new XElement("ItemGroup");
            foreach (var projectRef in projectRefs.Where(r => !string.IsNullOrWhiteSpace(r)).Distinct(StringComparer.OrdinalIgnoreCase))
            {
                projGroup.Add(new XElement("ProjectReference", new XAttribute("Include", projectRef)));
            }

            if (projGroup.HasElements)
            {
                project.Add(projGroup);
            }
        }

        var path = Path.Combine(outputDirectory, $"{cleanName}.csproj");
        var doc = new XDocument(project);
        File.WriteAllText(path, doc.ToString() + Environment.NewLine);
        return path;
    }

    /// <summary>为多程序集导出目录写出可直接 <c>dotnet build</c> 的解决方案文件 <c>&lt;SolutionName&gt;.sln</c>。</summary>
    public static string WriteSolution(
        string outputDirectory,
        string solutionName,
        IReadOnlyList<(string Name, string RelativeCsprojPath)> projects)
    {
        ArgumentNullException.ThrowIfNull(outputDirectory);
        ArgumentNullException.ThrowIfNull(projects);
        Directory.CreateDirectory(outputDirectory);

        var cleanSolution = SafeFileName(solutionName, "ExportedSolution");
        var sb = new StringBuilder();
        sb.AppendLine("Microsoft Visual Studio Solution File, Format Version 12.00");
        sb.AppendLine("# Visual Studio Version 17");
        sb.AppendLine("VisualStudioVersion = 17.0.31903.59");
        sb.AppendLine("MinimumVisualStudioVersion = 10.0.40219.1");

        const string csprojTypeGuid = "{FAE04EC0-301F-11D3-BF4B-00C04F79EFBC}";
        var guids = new List<(string Name, string Path, string Guid)>(projects.Count);
        foreach (var (name, relativePath) in projects)
        {
            var guid = DeterministicGuid(name).ToString("B").ToUpperInvariant();
            var normalized = relativePath.Replace('/', '\\');
            guids.Add((name, normalized, guid));
            sb.AppendLine($"Project(\"{csprojTypeGuid}\") = \"{name}\", \"{normalized}\", \"{guid}\"");
            sb.AppendLine("EndProject");
        }

        sb.AppendLine("Global");
        sb.AppendLine("\tGlobalSection(SolutionConfigurationPlatforms) = preSolution");
        sb.AppendLine("\t\tDebug|Any CPU = Debug|Any CPU");
        sb.AppendLine("\t\tRelease|Any CPU = Release|Any CPU");
        sb.AppendLine("\tEndGlobalSection");
        sb.AppendLine("\tGlobalSection(ProjectConfigurationPlatforms) = postSolution");
        foreach (var (_, _, guid) in guids)
        {
            sb.AppendLine($"\t\t{guid}.Debug|Any CPU.ActiveCfg = Debug|Any CPU");
            sb.AppendLine($"\t\t{guid}.Debug|Any CPU.Build.0 = Debug|Any CPU");
            sb.AppendLine($"\t\t{guid}.Release|Any CPU.ActiveCfg = Release|Any CPU");
            sb.AppendLine($"\t\t{guid}.Release|Any CPU.Build.0 = Release|Any CPU");
        }

        sb.AppendLine("\tEndGlobalSection");
        sb.AppendLine("EndGlobal");

        var slnPath = Path.Combine(outputDirectory, $"{cleanSolution}.sln");
        File.WriteAllText(slnPath, sb.ToString());
        return slnPath;
    }

    private static Guid DeterministicGuid(string seed)
    {
        var bytes = System.Security.Cryptography.SHA256.HashData(Encoding.UTF8.GetBytes(seed));
        var guidBytes = new byte[16];
        Array.Copy(bytes, guidBytes, 16);
        guidBytes[6] = (byte)((guidBytes[6] & 0x0F) | 0x50);
        guidBytes[8] = (byte)((guidBytes[8] & 0x3F) | 0x80);
        return new Guid(guidBytes);
    }

    /// <summary>写出 Unity 程序集定义文件 <c>&lt;AssemblyName&gt;.asmdef</c>。</summary>
    public static string WriteAsmdef(
        string outputDirectory,
        string assemblyName,
        bool allowUnsafeCode = true,
        IReadOnlyList<string>? references = null)
    {
        ArgumentNullException.ThrowIfNull(outputDirectory);
        Directory.CreateDirectory(outputDirectory);

        var cleanName = SafeFileName(StripExtension(assemblyName), "ExportedAssembly");
        var payload = new
        {
            name = cleanName,
            rootNamespace = string.Empty,
            references = references?.Where(r => !string.IsNullOrWhiteSpace(r)).Distinct(StringComparer.Ordinal).ToArray() ?? [],
            includePlatforms = Array.Empty<string>(),
            excludePlatforms = Array.Empty<string>(),
            allowUnsafeCode,
            overrideReferences = false,
            precompiledReferences = Array.Empty<string>(),
            autoReferenced = true,
            defineConstraints = Array.Empty<string>(),
            versionDefines = Array.Empty<object>(),
            noEngineReferences = false
        };

        var json = JsonSerializer.Serialize(payload, new JsonSerializerOptions { WriteIndented = true });
        var path = Path.Combine(outputDirectory, $"{cleanName}.asmdef");
        File.WriteAllText(path, json + Environment.NewLine);
        return path;
    }

    /// <summary>
    /// 落盘 <c>[assembly: InternalsVisibleTo("...")]</c> 到 <c>Properties/AssemblyInfo.g.cs</c>，
    /// 使跨程序集织入/友元内部字段在磁盘 <c>dotnet build</c> 时保持与运行期一致的可见性。
    /// </summary>
    public static bool WriteAssemblyInfoIfNeeded(string outputDirectory, IReadOnlyCollection<string>? friendTargets)
    {
        ArgumentNullException.ThrowIfNull(outputDirectory);
        if (friendTargets is null || friendTargets.Count == 0)
        {
            return false;
        }

        var ordered = friendTargets
            .Where(name => !string.IsNullOrWhiteSpace(name))
            .Select(StripPublicKeyAndExtension)
            .Where(name => !string.IsNullOrWhiteSpace(name))
            .Distinct(StringComparer.OrdinalIgnoreCase)
            .OrderBy(name => name, StringComparer.Ordinal)
            .ToArray();
        if (ordered.Length == 0)
        {
            return false;
        }

        var propsDir = Path.Combine(outputDirectory, "Properties");
        Directory.CreateDirectory(propsDir);
        var sb = new StringBuilder();
        sb.AppendLine("// <auto-generated />");
        foreach (var target in ordered)
        {
            var escaped = target.Replace("\\", "\\\\", StringComparison.Ordinal).Replace("\"", "\\\"", StringComparison.Ordinal);
            sb.AppendLine($"[assembly: System.Runtime.CompilerServices.InternalsVisibleTo(\"{escaped}\")]");
        }

        File.WriteAllText(Path.Combine(propsDir, "AssemblyInfo.g.cs"), sb.ToString());
        return true;
    }

    private static string StripPublicKeyAndExtension(string name)
    {
        var comma = name.IndexOf(',');
        var simple = (comma >= 0 ? name[..comma] : name).Trim();
        return StripExtension(simple);
    }

    /// <summary>多程序集真实依赖解析结果：按依赖拓扑序排列（被依赖者在前）及各工程的无环同级引用表。</summary>
    public sealed record AssemblyDependencyPlan(
        IReadOnlyList<string> OrderedImages,
        IReadOnlyDictionary<string, IReadOnlyList<string>> PeerDependencies);

    /// <summary>
    /// 基于元数据真实程序集引用表（<c>assemblies</c> + <c>referencedAssemblies</c>）与 <see cref="Il2CppTypeGraph"/> 类型边
    /// 构建跨程序集真实依赖图并做 Kahn 拓扑排序（破除 IL 级罕见环路以杜绝 MSBuild MSB4006），
    /// 彻底取代易把真实依赖颠倒的纯字典序方案。
    /// </summary>
    public static AssemblyDependencyPlan ComputeAssemblyDependencies(
        GlobalMetadata? metadata,
        MetadataMemberModel model,
        Il2CppTypeGraph? graph,
        IReadOnlyList<string> exportedImages)
    {
        ArgumentNullException.ThrowIfNull(model);
        ArgumentNullException.ThrowIfNull(exportedImages);

        var distinctImages = exportedImages
            .Distinct(StringComparer.OrdinalIgnoreCase)
            .ToList();
        if (distinctImages.Count <= 1)
        {
            var singleMap = new Dictionary<string, IReadOnlyList<string>>(StringComparer.OrdinalIgnoreCase);
            foreach (var img in distinctImages)
            {
                singleMap[img] = [];
            }

            return new AssemblyDependencyPlan(distinctImages, singleMap);
        }

        var exportedSet = new HashSet<string>(distinctImages, StringComparer.OrdinalIgnoreCase);
        var imageByIndex = new Dictionary<int, string>();
        var imageByAssemblyIndex = new Dictionary<int, string>();
        foreach (var img in model.Images)
        {
            imageByIndex.TryAdd(img.Index, img.Name);
            imageByAssemblyIndex.TryAdd(img.AssemblyIndex, img.Name);
        }

        // deps[A] = { B | A depends on B }，仅限 exportedImages 内部边。
        var deps = new Dictionary<string, HashSet<string>>(StringComparer.OrdinalIgnoreCase);
        foreach (var img in distinctImages)
        {
            deps[img] = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        }

        // 1) 从 global-metadata.dat 的 assemblies + referencedAssemblies 表读取真实程序集引用边（v24–v108 通用校验）。
        if (metadata is not null)
        {
            TryCollectMetadataAssemblyEdges(metadata, model, imageByIndex, imageByAssemblyIndex, exportedSet, deps);
        }

        // 2) 补充从 MetadataMemberModel + Il2CppTypeGraph 提取的跨程序集类型引用边（兼容无原始字节的合成模型及任意新版本）。
        if (graph is not null)
        {
            CollectTypeGraphEdges(model, graph, exportedSet, deps);
        }

        // 3) 若两程序集之间无显式边但其中一个是 Assembly-CSharp-firstpass，让 Assembly-CSharp 仍保留传统 Unity firstpass 依赖。
        if (exportedSet.Contains("Assembly-CSharp.dll")
            && exportedSet.Contains("Assembly-CSharp-firstpass.dll")
            && !deps["Assembly-CSharp-firstpass.dll"].Contains("Assembly-CSharp.dll"))
        {
            deps["Assembly-CSharp.dll"].Add("Assembly-CSharp-firstpass.dll");
        }

        static int TieLayer(string name) =>
            string.Equals(name, "Assembly-CSharp-firstpass.dll", StringComparison.OrdinalIgnoreCase) ? 0
            : string.Equals(name, "Assembly-CSharp.dll", StringComparison.OrdinalIgnoreCase) ? 2
            : 1;

        // Kahn 拓扑排序（被依赖的程序集排在前面；若存在 IL 环路，按确定性层级与名字破环，保证严格 DAG）。
        var remaining = new HashSet<string>(distinctImages, StringComparer.OrdinalIgnoreCase);
        var ordered = new List<string>(distinctImages.Count);
        var position = new Dictionary<string, int>(StringComparer.OrdinalIgnoreCase);
        while (remaining.Count > 0)
        {
            var ready = remaining
                .Where(img => deps[img].All(dep => !remaining.Contains(dep)))
                .OrderBy(TieLayer)
                .ThenBy(name => name, StringComparer.OrdinalIgnoreCase)
                .FirstOrDefault();
            if (ready is null)
            {
                // 环路破环：优先挑入度（未满足依赖数）最少、层级最低的节点先行放出。
                ready = remaining
                    .OrderBy(img => deps[img].Count(dep => remaining.Contains(dep)))
                    .ThenBy(TieLayer)
                    .ThenBy(name => name, StringComparer.OrdinalIgnoreCase)
                    .First();
            }

            position[ready] = ordered.Count;
            ordered.Add(ready);
            remaining.Remove(ready);
        }

        // 仅保留指向拓扑序更前节点的边，确保无环；保留真实依赖边顺序。
        var acyclicPeers = new Dictionary<string, IReadOnlyList<string>>(StringComparer.OrdinalIgnoreCase);
        foreach (var img in ordered)
        {
            var myPos = position[img];
            var peers = deps[img]
                .Where(dep => position.TryGetValue(dep, out var depPos) && depPos < myPos)
                .OrderBy(dep => position[dep])
                .ToList();
            acyclicPeers[img] = peers;
        }

        return new AssemblyDependencyPlan(ordered, acyclicPeers);
    }

    private static void TryCollectMetadataAssemblyEdges(
        GlobalMetadata metadata,
        MetadataMemberModel model,
        Dictionary<int, string> imageByIndex,
        Dictionary<int, string> imageByAssemblyIndex,
        HashSet<string> exportedSet,
        Dictionary<string, HashSet<string>> deps)
    {
        if (!metadata.TryGetTableSlice("assemblies", out var asmSlice)
            || !metadata.TryGetTableSlice("referencedAssemblies", out var refSlice)
            || asmSlice.Length <= 0
            || refSlice.Length <= 0
            || refSlice.Length % 4 != 0
            || model.Images.Length == 0)
        {
            return;
        }

        var assemblyCount = model.Images.Length;
        if (asmSlice.Length % assemblyCount != 0)
        {
            return;
        }

        var entrySize = asmSlice.Length / assemblyCount;
        // v24.5–v108 为 64 字节，v24.0–v24.4（含 hashValueIndex）为 68 字节。
        if (entrySize is not (64 or 68))
        {
            return;
        }

        var refSpan = refSlice.Span;
        var refCount = refSpan.Length / 4;
        var asmSpan = asmSlice.Span;
        for (var i = 0; i < assemblyCount; i++)
        {
            var offset = i * entrySize;
            var imageIdx = BinaryPrimitives.ReadInt32LittleEndian(asmSpan.Slice(offset, 4));
            var refStart = BinaryPrimitives.ReadInt32LittleEndian(asmSpan.Slice(offset + 8, 4));
            var refLen = BinaryPrimitives.ReadInt32LittleEndian(asmSpan.Slice(offset + 12, 4));
            if (imageIdx < 0
                || !imageByIndex.TryGetValue(imageIdx, out var fromName)
                || !exportedSet.Contains(fromName)
                || refStart < 0
                || refLen <= 0
                || refStart + refLen > refCount)
            {
                continue;
            }

            for (var r = 0; r < refLen; r++)
            {
                var targetAsmIdx = BinaryPrimitives.ReadInt32LittleEndian(refSpan.Slice((refStart + r) * 4, 4));
                if (imageByAssemblyIndex.TryGetValue(targetAsmIdx, out var targetName)
                    && exportedSet.Contains(targetName)
                    && !string.Equals(fromName, targetName, StringComparison.OrdinalIgnoreCase))
                {
                    deps[fromName].Add(targetName);
                }
            }
        }
    }

    private static void CollectTypeGraphEdges(
        MetadataMemberModel model,
        Il2CppTypeGraph graph,
        HashSet<string> exportedSet,
        Dictionary<string, HashSet<string>> deps)
    {
        var typeToImageName = new Dictionary<int, string>(model.Types.Length);
        foreach (var image in model.Images)
        {
            for (var i = image.TypeStart; i < image.TypeStart + image.TypeCount; i++)
            {
                typeToImageName[i] = image.Name;
            }
        }

        void RecordNode(string fromImage, Il2CppTypeNode? node)
        {
            if (node is null)
            {
                return;
            }

            if (node.TypeDefinitionIndex is { } defIdx
                && typeToImageName.TryGetValue(defIdx, out var targetImage)
                && exportedSet.Contains(targetImage)
                && !string.Equals(fromImage, targetImage, StringComparison.OrdinalIgnoreCase))
            {
                deps[fromImage].Add(targetImage);
            }

            if (node.Element is not null)
            {
                RecordNode(fromImage, node.Element);
            }

            foreach (var arg in node.Arguments)
            {
                RecordNode(fromImage, arg);
            }
        }

        void RecordTypeRef(string fromImage, int typeIndex, HashSet<int> visitedTypes)
        {
            if (typeIndex < 0 || !visitedTypes.Add(typeIndex))
            {
                return;
            }

            RecordNode(fromImage, graph.Decode(typeIndex));
        }

        foreach (var image in model.Images)
        {
            if (!exportedSet.Contains(image.Name))
            {
                continue;
            }

            var visited = new HashSet<int>();
            for (var t = image.TypeStart; t < image.TypeStart + image.TypeCount; t++)
            {
                if (model.TypeAt(t) is not { } type)
                {
                    continue;
                }

                RecordTypeRef(image.Name, type.ParentTypeIndex, visited);
                for (var i = Math.Max(0, type.Interfaces.Start); i < type.Interfaces.End && i < model.InterfaceTypeIndices.Length; i++)
                {
                    RecordTypeRef(image.Name, model.InterfaceTypeIndices[i], visited);
                }

                for (var f = Math.Max(0, type.Fields.Start); f < type.Fields.End && f < model.Fields.Length; f++)
                {
                    RecordTypeRef(image.Name, model.Fields[f].TypeIndex, visited);
                }

                for (var m = Math.Max(0, type.Methods.Start); m < type.Methods.End && m < model.Methods.Length; m++)
                {
                    var method = model.Methods[m];
                    RecordTypeRef(image.Name, method.ReturnTypeIndex, visited);
                    for (var p = Math.Max(0, method.ParameterStart); p < method.ParameterStart + method.ParameterCount && p < model.Parameters.Length; p++)
                    {
                        RecordTypeRef(image.Name, model.Parameters[p].TypeIndex, visited);
                    }
                }
            }
        }
    }

    /// <summary>
    /// 基于确定性拓扑序构建严格无环（DAG）的跨程序集引用图（无元数据依赖边时的兜底），彻底根治多程序集导出全互联导致的 MSBuild MSB4006 循环引用错误：
    /// <c>Assembly-CSharp-firstpass</c>（层级 0）&lt; 独立 <c>.asmdef</c>（层级 1，按字典序）&lt; <c>Assembly-CSharp</c>（层级 2）。
    /// 仅允许较高层级引用较低层级，保证严格无环。
    /// </summary>
    public static IReadOnlyList<string> AcyclicPeerAssemblies(
        string imageName,
        IReadOnlyList<string> allImages)
    {
        ArgumentNullException.ThrowIfNull(imageName);
        ArgumentNullException.ThrowIfNull(allImages);

        static int Layer(string name) =>
            string.Equals(name, "Assembly-CSharp-firstpass.dll", StringComparison.OrdinalIgnoreCase) ? 0
            : string.Equals(name, "Assembly-CSharp.dll", StringComparison.OrdinalIgnoreCase) ? 2
            : 1;

        var ordered = allImages
            .Distinct(StringComparer.OrdinalIgnoreCase)
            .OrderBy(Layer)
            .ThenBy(name => name, StringComparer.OrdinalIgnoreCase)
            .ToList();
        var myIndex = ordered.FindIndex(name => string.Equals(name, imageName, StringComparison.OrdinalIgnoreCase));
        if (myIndex <= 0)
        {
            return [];
        }

        return ordered.Take(myIndex).ToList();
    }

    private static string StripExtension(string name) =>
        name.EndsWith(".dll", StringComparison.OrdinalIgnoreCase)
            ? name[..^4]
            : name;
}
