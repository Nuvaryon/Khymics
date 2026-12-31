using System.Buffers.Binary;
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

        var usedOutOfOrderFallback = false;
        if (candidates.Count == 0)
        {
            // 表序重排或大对齐间隙（>4KB）的合法 metadata：按非重叠区间与必需表完备性做第二遍解析。
            candidates = ParseDirectoryCandidates(int.MaxValue, allowOutOfOrder: true);
            usedOutOfOrderFallback = candidates.Count > 0;
        }

        if (candidates.Count == 0)
        {
            throw new InvalidDataException(
                "global metadata 表目录不满足两字段或三字段布局约束。");
        }

        if (usedOutOfOrderFallback && candidates.Count > 1)
        {
            var preferredStride = Version >= 38 ? 3 : 2;
            var preferred = candidates.Where(candidate => candidate.Stride == preferredStride).ToList();
            if (preferred.Count == 1)
            {
                Diagnostics.Warn(
                    "METADATA_DIRECTORY_AMBIGUOUS_STRIDE",
                    $"乱序/大间隙 metadata v{Version} 同时匹配多种目录步长，按版本优先选择 stride={preferredStride}。");
                candidates = preferred;
            }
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

    /// <summary>
    /// 读取 <c>assemblies</c> 与 <c>referencedAssemblies</c> 表的跨程序集引用边（兼容 Unity 2020.1–6000.6 / md24–md108）：
    /// <list type="bullet">
    /// <item>md &lt; 39（Unity 2020.1–6000.2）：<c>referencedAssemblyStart</c> 在 +8、<c>referencedAssemblyCount</c> 在 +12，条目 64B（md24.5–31）或 68B（md24 含 <c>hashValueIndex</c>）；</item>
    /// <item>md &gt;= 39（Unity 6000.3–6000.6）：新增 <c>moduleToken</c> 在 +8，<c>referencedAssemblyStart</c> 在 +12、<c>referencedAssemblyCount</c> 在 +16，条目 68B。</item>
    /// </list>
    /// </summary>
    public ImmutableDictionary<int, ImmutableArray<int>> ReadAssemblyReferences(int expectedAssemblyCount = 0)
    {
        if (!TryGetTable("assemblies", out var asmTable)
            || asmTable is null
            || !TryGetTableSlice("assemblies", out var asmSlice)
            || !TryGetTableSlice("referencedAssemblies", out var refSlice)
            || asmSlice.Length <= 0
            || refSlice.Length <= 0
            || refSlice.Length % 4 != 0)
        {
            return ImmutableDictionary<int, ImmutableArray<int>>.Empty;
        }

        var declaredCount = DirectoryStride == 3 && !asmTable.ExtraFields.IsEmpty
            ? asmTable.ExtraFields[0]
            : 0;
        var assemblyCount = declaredCount > 0 && asmSlice.Length % declaredCount == 0
            ? declaredCount
            : expectedAssemblyCount > 0 && asmSlice.Length % expectedAssemblyCount == 0
                ? expectedAssemblyCount
                : 0;
        if (assemblyCount <= 0)
        {
            var defaultSize = Version >= 39 ? 68 : 64;
            if (asmSlice.Length % defaultSize == 0)
            {
                assemblyCount = asmSlice.Length / defaultSize;
            }
            else if (Version < 39 && asmSlice.Length % 68 == 0)
            {
                assemblyCount = asmSlice.Length / 68;
            }
            else
            {
                return ImmutableDictionary<int, ImmutableArray<int>>.Empty;
            }
        }

        if (declaredCount > 0 && expectedAssemblyCount > 0 && declaredCount != expectedAssemblyCount)
        {
            return ImmutableDictionary<int, ImmutableArray<int>>.Empty;
        }

        var entrySize = asmSlice.Length / assemblyCount;
        var hasModuleToken = Version >= 39;
        var refStartOffset = hasModuleToken ? 12 : 8;
        var refLenOffset = hasModuleToken ? 16 : 12;
        var anameOffset = hasModuleToken ? 20 : 16;
        // 最小必须覆盖到 aname 首字段（nameIndex），标准条目为 64B（md24.5-md31）或 68B（md24/md39+）。
        if (entrySize < anameOffset + 4)
        {
            return ImmutableDictionary<int, ImmutableArray<int>>.Empty;
        }

        var stringTableSize = TryGetTable("string", out var strTable) && strTable is not null ? strTable.Size : -1;
        var asmSpan = asmSlice.Span;
        var refSpan = refSlice.Span;
        var refCount = refSpan.Length / 4;
        var builder = ImmutableDictionary.CreateBuilder<int, ImmutableArray<int>>();

        for (var i = 0; i < assemblyCount; i++)
        {
            var offset = i * entrySize;
            var imageIdx = BinaryPrimitives.ReadInt32LittleEndian(asmSpan.Slice(offset, 4));
            var refStart = BinaryPrimitives.ReadInt32LittleEndian(asmSpan.Slice(offset + refStartOffset, 4));
            var refLen = BinaryPrimitives.ReadInt32LittleEndian(asmSpan.Slice(offset + refLenOffset, 4));
            var anameNameIndex = BinaryPrimitives.ReadInt32LittleEndian(asmSpan.Slice(offset + anameOffset, 4));

            if (imageIdx < 0
                || imageIdx >= assemblyCount
                || anameNameIndex < 0
                || (stringTableSize > 0 && anameNameIndex >= stringTableSize)
                || refStart < 0
                || refLen <= 0
                || (long)refStart + refLen > refCount)
            {
                continue;
            }

            var refs = ImmutableArray.CreateBuilder<int>(refLen);
            for (var r = 0; r < refLen; r++)
            {
                var targetAsmIdx = BinaryPrimitives.ReadInt32LittleEndian(refSpan.Slice((refStart + r) * 4, 4));
                if (targetAsmIdx >= 0 && targetAsmIdx < assemblyCount)
                {
                    refs.Add(targetAsmIdx);
                }
            }

            if (refs.Count > 0)
            {
                builder[i] = refs.DrainToImmutable();
            }
        }

        return builder.ToImmutable();
    }

    private List<DirectoryCandidate> ParseDirectoryCandidates(int maxAlignmentGap, bool allowOutOfOrder = false)
    {
        var candidates = new List<DirectoryCandidate>(2);
        foreach (var stride in new[] { 2, 3 })
        {
            var candidate = TryParseDirectory(stride, maxAlignmentGap, allowOutOfOrder);
            if (candidate is not null)
            {
                candidates.Add(candidate);
            }
        }

        return candidates;
    }

    private ImmutableArray<string> SelectTableNames(int stride, bool allowOutOfOrder = false)
    {
        if (Version <= 24)
        {
            // v24 依据 stringLiteralOffset 反推表数（32 或 33 表）
            var firstOffset = _view.Length >= 12 ? _view.I32(8, "first table offset") : 0;
            var inferred = firstOffset > 8 && (firstOffset - 8) % (stride * 4) == 0
                ? (firstOffset - 8) / (stride * 4)
                : 0;
            if (inferred == V24WithWinRtStringsTableNames.Length
                && (!allowOutOfOrder || AllNonEmptyOffsetsAtOrAfter(
                    V24TableNames.Length,
                    stride,
                    8 + V24WithWinRtStringsTableNames.Length * stride * 4)))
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
        // 乱序或大首表间隙回退时必须同时校验版本门槛与所有基础表非空偏移位于目标目录之后，避免 v29 乱序表把 336 错认成 41 表 v108。
        var inferredCount = _view.Length >= 12
            && _view.I32(8, "first table offset") is var firstOff
            && firstOff > 8
            && (firstOff - 8) % (stride * 4) == 0
                ? (firstOff - 8) / (stride * 4)
                : 0;
        var baseTables = inferredCount == V108TableNames.Length && Version >= 108
            ? V108TableNames
            : inferredCount == V106TableNames.Length
              && Version is >= 106 and < 108
              && (!allowOutOfOrder || AllNonEmptyOffsetsAtOrAfter(
                  KnownTableNames.Length,
                  stride,
                  8 + V106TableNames.Length * stride * 4))
                ? V106TableNames
                : inferredCount == KnownTableNames.Length && Version < 108
                    ? KnownTableNames
                    : Version >= 108
                        ? V108TableNames
                        : Version >= 106
                            ? V106TableNames
                            : KnownTableNames;

        // 未来版本若在末尾新增表项，按 stringLiteralOffset 自动扩展未知表名而不直接崩溃。
        // 乱序回退时 table[0] 可能被搬到靠后偏移，仅当所有基础表非空偏移均位于扩展目录之后且新增槽位为有效表项（非零填充）才扩展。
        if (Version >= 38 && inferredCount > baseTables.Length && inferredCount <= 64)
        {
            var extendedHeaderBytes = 8 + inferredCount * stride * 4;
            if ((!allowOutOfOrder || AllNonEmptyOffsetsAtOrAfter(baseTables.Length, stride, extendedHeaderBytes))
                && HasValidExtensionEntries(baseTables.Length, inferredCount, stride, extendedHeaderBytes, allowOutOfOrder))
            {
                var builder = baseTables.ToBuilder();
                for (var extra = baseTables.Length; extra < inferredCount; extra++)
                {
                    builder.Add($"extensionTable{extra}");
                }

                return builder.ToImmutable();
            }
        }

        return baseTables;
    }

    private bool HasValidExtensionEntries(
        int startTable,
        int endTable,
        int stride,
        int minOffset,
        bool allowOutOfOrder)
    {
        if (minOffset > _view.Length)
        {
            return false;
        }

        var hasAnyPositionedEntry = false;
        var cursor = 8 + startTable * stride * 4;
        for (var i = startTable; i < endTable; i++)
        {
            if (cursor + stride * 4 > _view.Length)
            {
                return false;
            }

            var off = _view.I32(checked((ulong)cursor), "metadata table offset");
            var size = _view.I32(checked((ulong)(cursor + 4)), "metadata table size");
            if (size < 0 || (size > 0 && (off < minOffset || off > _view.Length || size > _view.Length - off)))
            {
                return false;
            }

            if (stride == 3)
            {
                var count = _view.I32(checked((ulong)(cursor + 8)), "metadata table extra");
                if (count < 0 || (size == 0 && count != 0) || count > size)
                {
                    return false;
                }
            }

            if (!allowOutOfOrder && (off < minOffset || off > _view.Length))
            {
                return false;
            }

            if (size > 0 || off >= minOffset)
            {
                hasAnyPositionedEntry = true;
            }

            cursor += stride * 4;
        }

        return hasAnyPositionedEntry;
    }

    private bool AllNonEmptyOffsetsAtOrAfter(int tableCount, int stride, int minOffset)
    {
        if (minOffset > _view.Length)
        {
            return false;
        }

        var cursor = 8;
        for (var i = 0; i < tableCount; i++)
        {
            if (cursor + stride * 4 > _view.Length)
            {
                return false;
            }

            var off = _view.I32(checked((ulong)cursor), "metadata table offset");
            var size = _view.I32(checked((ulong)(cursor + 4)), "metadata table size");
            if (size > 0 && off < minOffset)
            {
                return false;
            }

            cursor += stride * 4;
        }

        return true;
    }

    private DirectoryCandidate? TryParseDirectory(int stride, int maxAlignmentGap, bool allowOutOfOrder = false)
    {
        var tableNames = SelectTableNames(stride, allowOutOfOrder);
        var headerBytes = checked(8 + tableNames.Length * stride * 4);
        if (headerBytes > _view.Length)
        {
            return null;
        }

        var tables = ImmutableArray.CreateBuilder<GlobalMetadataTable>(tableNames.Length);
        var intervals = allowOutOfOrder ? new List<(int Offset, int End)>(tableNames.Length) : null;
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

            if (size < 0)
            {
                return null;
            }

            if (allowOutOfOrder)
            {
                if (size == 0)
                {
                    if (offset != 0 && (offset < headerBytes || offset > _view.Length))
                    {
                        return null;
                    }
                }
                else
                {
                    if (offset < headerBytes
                        || offset > _view.Length
                        || size > _view.Length - offset)
                    {
                        return null;
                    }

                    intervals!.Add((offset, checked(offset + size)));
                }
            }
            else
            {
                if (offset < headerBytes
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

        if (allowOutOfOrder)
        {
            intervals!.Sort(static (left, right) =>
            {
                var byOffset = left.Offset.CompareTo(right.Offset);
                return byOffset != 0 ? byOffset : left.End.CompareTo(right.End);
            });
            for (var i = 0; i + 1 < intervals.Count; i++)
            {
                if (intervals[i].End > intervals[i + 1].Offset)
                {
                    return null;
                }
            }

            if (!HasRequiredTables(tables))
            {
                return null;
            }
        }
        else if (_view.Length - previousEnd > maxAlignmentGap)
        {
            return null;
        }

        return new DirectoryCandidate(stride, tables.MoveToImmutable());
    }

    private static bool HasRequiredTables(ImmutableArray<GlobalMetadataTable>.Builder tables)
    {
        var hasString = false;
        var hasTypes = false;
        var hasImages = false;
        for (var i = 0; i < tables.Count; i++)
        {
            var t = tables[i];
            if (t.Size <= 0)
            {
                continue;
            }

            switch (t.Name)
            {
                case "string":
                    hasString = true;
                    break;
                case "typeDefinitions":
                    hasTypes = true;
                    break;
                case "images":
                    hasImages = true;
                    break;
            }
        }

        return hasString && hasTypes && hasImages;
    }

    private sealed record DirectoryCandidate(
        int Stride,
        ImmutableArray<GlobalMetadataTable> Tables);
}
