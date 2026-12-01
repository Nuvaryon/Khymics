using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Metadata;

public sealed partial class GlobalMetadata
{
    public const uint ExpectedSanity = 0xFAB11BAF;
    private const int StrictAlignmentGap = 16;
    private const int RelaxedAlignmentGap = 4096;

    // v29–v39+ 标准 31 表目录
    private static readonly ImmutableArray<string> KnownTableNames =
    [
        "stringLiteral",
        "stringLiteralData",
        "string",
        "events",
        "properties",
        "methods",
        "parameterDefaultValues",
        "fieldDefaultValues",
        "fieldAndParameterDefaultValueData",
        "fieldMarshaledSizes",
        "parameters",
        "fields",
        "genericParameters",
        "genericParameterConstraints",
        "genericContainers",
        "nestedTypes",
        "interfaces",
        "vtableMethods",
        "interfaceOffsets",
        "typeDefinitions",
        "images",
        "assemblies",
        "fieldRefs",
        "referencedAssemblies",
        "attributeData",
        "attributeDataRange",
        "unresolvedIndirectCallParameterTypes",
        "unresolvedIndirectCallParameterRanges",
        "windowsRuntimeTypeNames",
        "windowsRuntimeStrings",
        "exportedTypeDefinitions"
    ];

    // v106–v107 (Unity 6000.5)：32 表，在 typeDefinitions 后插入 typeInlineArrays
    private static readonly ImmutableArray<string> V106TableNames =
    [
        .. KnownTableNames.Insert(KnownTableNames.IndexOf("typeDefinitions") + 1, "typeInlineArrays")
    ];

    // v108 (Unity 6000.6)：41 表，在 exportedTypeDefinitions 后追加 methodSpecs / genericMethodFunctionsDefinitions / rgctx 等 9 表
    private static readonly ImmutableArray<string> V108TableNames =
    [
        .. V106TableNames,
        "methodSpecsOnGenericType",
        "genericMethodSpecsOnType",
        "methodSpecs",
        "genericMethodFunctionsDefinitions",
        "genericMethodFunctionsDefinitionsWithAdjustor",
        "invokerIndices",
        "rgctxRanges",
        "rgctxValues",
        "staticConstructorTypeIndices"
    ];

    // v27 (Unity 2020.2–2021.1)：31 表，自定义特性表名为 attributesInfo / attributeTypes
    private static readonly ImmutableArray<string> V27TableNames =
    [
        "stringLiteral",
        "stringLiteralData",
        "string",
        "events",
        "properties",
        "methods",
        "parameterDefaultValues",
        "fieldDefaultValues",
        "fieldAndParameterDefaultValueData",
        "fieldMarshaledSizes",
        "parameters",
        "fields",
        "genericParameters",
        "genericParameterConstraints",
        "genericContainers",
        "nestedTypes",
        "interfaces",
        "vtableMethods",
        "interfaceOffsets",
        "typeDefinitions",
        "images",
        "assemblies",
        "fieldRefs",
        "referencedAssemblies",
        "attributesInfo",
        "attributeTypes",
        "unresolvedIndirectCallParameterTypes",
        "unresolvedIndirectCallParameterRanges",
        "windowsRuntimeTypeNames",
        "windowsRuntimeStrings",
        "exportedTypeDefinitions"
    ];

    // v24 (Unity 2019–2020.1)：32 表（assemblies 后含 metadataUsageLists / metadataUsagePairs，无 windowsRuntimeStrings）
    private static readonly ImmutableArray<string> V24TableNames =
    [
        "stringLiteral",
        "stringLiteralData",
        "string",
        "events",
        "properties",
        "methods",
        "parameterDefaultValues",
        "fieldDefaultValues",
        "fieldAndParameterDefaultValueData",
        "fieldMarshaledSizes",
        "parameters",
        "fields",
        "genericParameters",
        "genericParameterConstraints",
        "genericContainers",
        "nestedTypes",
        "interfaces",
        "vtableMethods",
        "interfaceOffsets",
        "typeDefinitions",
        "images",
        "assemblies",
        "metadataUsageLists",
        "metadataUsagePairs",
        "fieldRefs",
        "referencedAssemblies",
        "attributesInfo",
        "attributeTypes",
        "unresolvedIndirectCallParameterTypes",
        "unresolvedIndirectCallParameterRanges",
        "windowsRuntimeTypeNames",
        "exportedTypeDefinitions"
    ];

    // v24.x 含 windowsRuntimeStrings 的 33 表变体
    private static readonly ImmutableArray<string> V24WithWinRtStringsTableNames =
    [
        .. V24TableNames.Insert(V24TableNames.Length - 1, "windowsRuntimeStrings")
    ];

    private readonly LittleEndianView _view;
    private readonly ImmutableDictionary<string, GlobalMetadataTable> _tablesByName;

    private GlobalMetadata(ReadOnlyMemory<byte> data, string sourceName)
    {
        SourceName = sourceName;
        _view = new LittleEndianView(data.ToArray());
        Diagnostics = new DiagnosticBag();

        var sanity = _view.U32(0, "metadata sanity");
        if (sanity != ExpectedSanity)
        {
            throw new InvalidDataException(
                $"不是 global-metadata.dat：sanity=0x{sanity:X8}。");
        }

        Version = _view.I32(4, "metadata version");
        if (Version < 24 || Version > 255)
        {
            throw new InvalidDataException($"global metadata version 不合理：{Version}。");
        }

        if (Version > 108)
        {
            Diagnostics.Warn(
                "METADATA_VERSION_NEW",
                $"metadata version {Version} 高于已知版本 108；仅接受目录自洽的事实。");
        }

        var candidates = ParseDirectoryCandidates(StrictAlignmentGap);
        if (candidates.Count == 0)
        {
            // 对齐填充或页对齐的自定义/加固 metadata：放宽段间对齐间隙重试，仍严格校验单调不重叠与边界。
            candidates = ParseDirectoryCandidates(RelaxedAlignmentGap);
        }

        if (candidates.Count == 0)
        {
            throw new InvalidDataException(
                "global metadata 表目录不满足两字段或三字段布局约束。");
        }

        if (candidates.Count != 1)
        {
            throw new InvalidDataException(
                "global metadata 表目录同时匹配多种布局，拒绝选择不确定结果。");
        }

        var selected = candidates[0];
        DirectoryStride = selected.Stride;
        Tables = selected.Tables;
        _tablesByName = Tables.ToImmutableDictionary(
            table => table.Name,
            StringComparer.Ordinal);

        if (Version >= 38 && DirectoryStride != 3)
        {
            Diagnostics.Warn(
                "METADATA_DIRECTORY_LEGACY",
                $"metadata version {Version} 使用两字段目录；已按内容约束接受，但未假定其等同标准 v38+/v39。");
        }
        else if (Version < 38 && DirectoryStride == 3)
        {
            Diagnostics.Warn(
                "METADATA_DIRECTORY_NEW",
                $"metadata version {Version} 使用三字段目录；第三字段只保留为原始事实。");
        }
    }

    public string SourceName { get; }

    public int Version { get; }

    public int DirectoryStride { get; }

    public ImmutableArray<GlobalMetadataTable> Tables { get; }

    public static IReadOnlyList<string> TableNames => KnownTableNames;

    public DiagnosticBag Diagnostics { get; }

    public ReadOnlyMemory<byte> Data => _view.Memory;

    public static GlobalMetadata Load(string path)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(path);
        return new GlobalMetadata(File.ReadAllBytes(path), Path.GetFullPath(path));
    }

    public static GlobalMetadata Parse(
        ReadOnlyMemory<byte> data,
        string sourceName = "<memory>") =>
        new(data, sourceName);

    public bool TryGetTable(string name, out GlobalMetadataTable? table)
    {
        ArgumentNullException.ThrowIfNull(name);
        return _tablesByName.TryGetValue(name, out table);
    }

    public GlobalMetadataTable GetTable(string name)
    {
        ArgumentNullException.ThrowIfNull(name);
        if (!_tablesByName.TryGetValue(name, out var table))
        {
            throw new KeyNotFoundException($"metadata 中没有表“{name}”。");
        }

        return table;
    }

    public ReadOnlyMemory<byte> GetTableSlice(string name)
    {
        var table = GetTable(name);
        return _view.SliceMemory(
            checked((ulong)table.Offset),
            checked((ulong)table.Size),
            $"metadata 表 {name}");
    }

    public bool TryGetTableSlice(string name, out ReadOnlyMemory<byte> bytes)
    {
        ArgumentNullException.ThrowIfNull(name);
        if (!_tablesByName.TryGetValue(name, out var table))
        {
            bytes = default;
            return false;
        }

        bytes = _view.SliceMemory(
            checked((ulong)table.Offset),
            checked((ulong)table.Size),
            $"metadata 表 {name}");
        return true;
    }

    public string? StringAt(int index)
    {
        if (!_tablesByName.TryGetValue("string", out var table)
            || index < 0
            || index >= table.Size)
        {
            return null;
        }

        try
        {
            return _view.ReadUtf8CString(
                checked((ulong)(table.Offset + index)),
                checked((ulong)table.End),
                table.Size - index,
                "metadata 字符串");
        }
        catch (InvalidDataException)
        {
            return null;
        }
    }

    private List<DirectoryCandidate> ParseDirectoryCandidates(int maxAlignmentGap)
    {
        var candidates = new List<DirectoryCandidate>(2);
        foreach (var stride in new[] { 2, 3 })
        {
            var candidate = TryParseDirectory(stride, maxAlignmentGap);
            if (candidate is not null)
            {
                candidates.Add(candidate);
            }
        }

        return candidates;
    }

    private ImmutableArray<string> SelectTableNames(int stride)
    {
        if (Version <= 24)
        {
            // v24 依据 stringLiteralOffset 反推表数（32 或 33 表）
            var firstOffset = _view.Length >= 12 ? _view.I32(8, "first table offset") : 0;
            var inferred = firstOffset > 8 && (firstOffset - 8) % (stride * 4) == 0
                ? (firstOffset - 8) / (stride * 4)
                : 0;
            if (inferred == V24WithWinRtStringsTableNames.Length)
            {
                return V24WithWinRtStringsTableNames;
            }

            if (inferred == V24TableNames.Length)
            {
                return V24TableNames;
            }

            return V24TableNames;
        }

        if (Version < 29)
        {
            return V27TableNames;
        }

        // 按实际表数量优先对齐（兼容 md38/md39 的 31 表、md105/md106/md107 中段插入 typeInlineArrays 的 32 表、md108+ 迁入注册表的 41 表），
        // 避免未来或中间版本仅因版本号阈值导致中段插入表移位。
        var inferredCount = _view.Length >= 12
            && _view.I32(8, "first table offset") is var firstOff
            && firstOff > 8
            && (firstOff - 8) % (stride * 4) == 0
                ? (firstOff - 8) / (stride * 4)
                : 0;
        var baseTables = inferredCount == V108TableNames.Length
            ? V108TableNames
            : inferredCount == V106TableNames.Length && Version >= 38
                ? V106TableNames
                : inferredCount == KnownTableNames.Length && Version < 108
                    ? KnownTableNames
                    : Version >= 108
                        ? V108TableNames
                        : Version >= 106
                            ? V106TableNames
                            : KnownTableNames;

        // 未来版本若在末尾新增表项，按 stringLiteralOffset 自动扩展未知表名而不直接崩溃。
        if (Version >= 38 && inferredCount > baseTables.Length && inferredCount <= 64)
        {
            var builder = baseTables.ToBuilder();
            for (var extra = baseTables.Length; extra < inferredCount; extra++)
            {
                builder.Add($"extensionTable{extra}");
            }

            return builder.ToImmutable();
        }

        return baseTables;
    }

    private DirectoryCandidate? TryParseDirectory(int stride, int maxAlignmentGap)
    {
        var tableNames = SelectTableNames(stride);
        var headerBytes = checked(8 + tableNames.Length * stride * 4);
        if (headerBytes > _view.Length)
        {
            return null;
        }

        var tables = ImmutableArray.CreateBuilder<GlobalMetadataTable>(tableNames.Length);
        var cursor = 8;
        var previousEnd = headerBytes;
        for (var index = 0; index < tableNames.Length; index++)
        {
            var offset = _view.I32(checked((ulong)cursor), "metadata table offset");
            var size = _view.I32(checked((ulong)(cursor + 4)), "metadata table size");
            var extras = ImmutableArray.CreateBuilder<int>(stride - 2);
            for (var field = 2; field < stride; field++)
            {
                extras.Add(_view.I32(
                    checked((ulong)(cursor + field * 4)),
                    "metadata table extra"));
            }

            if (offset < headerBytes
                || size < 0
                || offset > _view.Length
                || size > _view.Length - offset)
            {
                return null;
            }

            if (index == 0)
            {
                var firstGap = offset - headerBytes;
                if (firstGap < 0 || firstGap > (maxAlignmentGap == StrictAlignmentGap ? 0 : maxAlignmentGap))
                {
                    return null;
                }
            }

            var gap = offset - previousEnd;
            if (gap < 0 || gap > maxAlignmentGap)
            {
                return null;
            }

            if (stride == 3)
            {
                var count = extras[0];
                if (count < 0 || (size == 0 && count != 0) || count > size)
                {
                    return null;
                }
            }

            tables.Add(new GlobalMetadataTable(
                index,
                tableNames[index],
                offset,
                size,
                extras.MoveToImmutable()));
            previousEnd = checked(offset + size);
            cursor += stride * 4;
        }

        if (_view.Length - previousEnd > maxAlignmentGap)
        {
            return null;
        }

        return new DirectoryCandidate(stride, tables.MoveToImmutable());
    }

    private sealed record DirectoryCandidate(
        int Stride,
        ImmutableArray<GlobalMetadataTable> Tables);
}
