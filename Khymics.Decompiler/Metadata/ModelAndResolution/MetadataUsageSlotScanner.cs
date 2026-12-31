using System.Buffers.Binary;
using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Evidence;

namespace Khymics.Decompiler.Metadata;

/// <summary>
/// 每种 usage kind 所指表的元素个数。越界判据是这套扫描唯一的强约束，因此这些计数
/// 必须全部来自目标自身——metadata 目录的计数字段，或 MetadataRegistration 的表计数。
/// 计数为 0 表示该 kind 没有可信上界，对应的槽一律不接受。
/// </summary>
public readonly record struct MetadataUsageBounds(
    ulong TypeCount,
    ulong MethodCount,
    ulong FieldRefCount,
    ulong StringLiteralCount,
    ulong MethodSpecCount,
    bool AcceptFieldRva = false)
{
    public bool TryGetLimit(MetadataUsageKind kind, out ulong limit)
    {
        limit = kind switch
        {
            MetadataUsageKind.TypeInfo or MetadataUsageKind.Type => TypeCount,
            MetadataUsageKind.Method => MethodCount,
            MetadataUsageKind.Field => FieldRefCount,
            // FieldRva 与 FieldInfo 都走 GetFieldInfoFromIndex → fieldRefs。
            // 2020.3（metadata 27）枚举没有这一项；2021.3 起才有。
            MetadataUsageKind.FieldData => AcceptFieldRva ? FieldRefCount : 0,
            MetadataUsageKind.String => StringLiteralCount,
            MetadataUsageKind.GenericMethod => MethodSpecCount,
            _ => 0
        };
        return limit > 0;
    }

    /// <summary>该 kind 的上界是否来自 MetadataRegistration（而非 metadata 目录）。</summary>
    public static bool ComesFromRegistration(MetadataUsageKind kind) =>
        kind is MetadataUsageKind.TypeInfo
            or MetadataUsageKind.Type
            or MetadataUsageKind.GenericMethod;
}

public sealed record MetadataUsageSlot(ulong Address, MetadataUsage Usage);

public sealed record MetadataUsageSlotScan(
    ImmutableArray<MetadataUsageSlot> Slots,
    int TokenCandidates,
    int RejectedByBounds,
    int RejectedByRelocation)
{
    public static MetadataUsageSlotScan Empty { get; } = new([], 0, 0, 0);
}

/// <summary>
/// 扫描可写数据段里的 metadata usage 槽。
///
/// 从 metadata v27 起 usage 槽不再由 <c>MetadataRegistration.metadataUsages</c> 集中列出
/// （v39 上该表计数为 0），而是散布在数据段：每个槽先存一个编码 token，运行期才被替换成
/// 真正的指针。识别只用三条目标侧不变量，没有任何阈值或形状假设：
///
/// 1. 槽值按 <see cref="MetadataUsageEncoding"/> 重新编码后与原值逐位相同；
/// 2. 解出的 index 小于该 kind 所指表的元素个数（<see cref="MetadataUsageBounds"/>）；
/// 3. 槽位于可写、非可执行、有文件内容的 PT_LOAD 段，且自身没有重定位——带重定位的槽
///    存的是真指针，不可能同时是待替换的 token。
/// </summary>
public static class MetadataUsageSlotScanner
{
    private const int ChunkBytes = 1 << 20;

    /// <summary>
    /// <c>Il2CppFieldRef</c> 在 2020–6000 源码里都是 <c>TypeIndex</c> + <c>FieldIndex</c>
    /// 两个 int32。两字段目录没有计数字段，只能靠这个宽度换算条数。
    /// </summary>
    public const int Il2CppFieldRefEntrySize = 8;

    /// <summary>
    /// <c>kIl2CppMetadataUsageFieldRva</c> 从 Unity 2021.2 / metadata 29 进入枚举。
    /// 2020.3（v27）的 <c>InitializeRuntimeMetadata</c> 没有这一支。
    /// </summary>
    public const int MinimumFieldRvaMetadataVersion = 29;

    public static MetadataUsageBounds DeriveBounds(
        GlobalMetadata metadata,
        MetadataRegistration registration,
        IMetadataCodec? codec = null,
        int? fieldRefEntrySize = null)
    {
        ArgumentNullException.ThrowIfNull(metadata);
        ArgumentNullException.ThrowIfNull(registration);
        var literals = metadata.StringLiteralCount > 0
            ? (ulong)metadata.StringLiteralCount
            : TableCount(metadata, "stringLiteral", null);
        var fieldRefs = TableCount(
            metadata,
            "fieldRefs",
            fieldRefEntrySize ?? ResolveFieldRefEntrySize(metadata));
        return new MetadataUsageBounds(
            registration.Types?.Count ?? 0,
            TableCount(metadata, "methods", codec?.Layout.Methods.EntrySize),
            fieldRefs,
            literals,
            registration.MethodSpecs?.Count
                ?? (TableCount(metadata, "methodSpecsOnGenericType", null)
                    + TableCount(metadata, "genericMethodSpecsOnType", null)
                    + TableCount(metadata, "methodSpecs", null)),
            AcceptFieldRva: metadata.Version >= MinimumFieldRvaMetadataVersion
                && fieldRefs > 0);
    }

    public static MetadataUsageSlotScan Scan(
        IBinaryImage image,
        MetadataUsageBounds bounds,
        MetadataUsageEncoding? encoding = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        var rules = encoding ?? MetadataUsageEncoding.TopThreeBits;
        var stride = image.PointerSize;
        var slots = ImmutableArray.CreateBuilder<MetadataUsageSlot>();
        var candidates = 0;
        var outOfBounds = 0;
        var relocated = 0;

        foreach (var segment in image.MemoryRanges)
        {
            if (!segment.IsReadable || !segment.IsWritable || segment.IsExecutable || segment.FileSize == 0)
            {
                continue;
            }

            var length = segment.FileSize - segment.FileSize % (ulong)stride;
            for (ulong start = 0; start < length; start += ChunkBytes)
            {
                var take = checked((int)Math.Min((ulong)ChunkBytes, length - start));
                var window = image
                    .ReadBytes(checked(segment.VirtualAddress + start), take)
                    .Span;
                for (var offset = 0; offset + stride <= take; offset += stride)
                {
                    var raw = stride == 8
                        ? (image.IsLittleEndian
                            ? BinaryPrimitives.ReadUInt64LittleEndian(window[offset..])
                            : BinaryPrimitives.ReadUInt64BigEndian(window[offset..]))
                        : (image.IsLittleEndian
                            ? BinaryPrimitives.ReadUInt32LittleEndian(window[offset..])
                            : BinaryPrimitives.ReadUInt32BigEndian(window[offset..]));
                    if (raw == 0
                        || raw > uint.MaxValue
                        || !rules.TryDecode((uint)raw, out var usage))
                    {
                        continue;
                    }

                    candidates++;
                    if (!bounds.TryGetLimit(usage.Kind, out var limit)
                        || usage.Index >= limit)
                    {
                        outOfBounds++;
                        continue;
                    }

                    var address = checked(
                        segment.VirtualAddress + start + (ulong)offset);
                    // PT_GNU_RELRO / 只读节在加载期重定位后只读；运行期懒初始化的 usage 槽绝不可能位于只读区。
                    if (image.IsReadOnlyVirtualAddress(address))
                    {
                        continue;
                    }

                    if (image.HasRelocationAt(address))
                    {
                        relocated++;
                        continue;
                    }

                    slots.Add(new MetadataUsageSlot(address, usage));
                }
            }
        }

        return new MetadataUsageSlotScan(
            slots.ToImmutable(),
            candidates,
            outOfBounds,
            relocated);
    }

    public static int Bind(
        IBinaryImage image,
        GlobalMetadata metadata,
        ProvenFact<MetadataRegistration> registration,
        FactDb facts,
        IMetadataCodec? codec = null,
        int? fieldRefEntrySize = null,
        ulong? excludedSlotAddress = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(metadata);
        ArgumentNullException.ThrowIfNull(registration);
        ArgumentNullException.ThrowIfNull(facts);

        // metadata v24（Unity 2019–2020.1）不在 .data 中存放编码 token，全部 usage 由 metadataUsageLists +
        // metadataUsagePairs + MetadataRegistration.metadataUsages 确定性绑定（RegistrationMetadataUsageBinder）；
        // LegacyV24 的 RequiredMask == 0，若盲扫 .data 会把大量普通整数常量误识别为 usage 槽。
        if (metadata.Version <= 24)
        {
            return 0;
        }

        var bounds = DeriveBounds(
            metadata,
            registration.Value,
            codec,
            fieldRefEntrySize);
        var missing = MissingBoundKinds(bounds);
        if (missing.Length > 0)
        {
            facts.Diagnostics.Warn(
                "METADATA_USAGE_BOUNDS",
                $"缺少 {string.Join("、", missing)} 的目标侧表计数；对应 usage 槽不予接受。");
        }

        var encoding = metadata.Version >= 108
            ? MetadataUsageEncoding.V108
            : MetadataUsageEncoding.TopThreeBits;
        var scan = Scan(image, bounds, encoding);
        var pointerSize = (ulong)image.PointerSize;
        var bound = 0;

        if (!scan.Slots.IsEmpty)
        {
            var boundsEvidence = new EvidenceRef(
                EvidenceSourceKind.Metadata,
                EvidenceConfidence.Fact,
                "metadata.usage-slot.bounds",
                $"kind 上界取自目标：types={bounds.TypeCount}、methods={bounds.MethodCount}、"
                + $"fieldRefs={bounds.FieldRefCount}、stringLiteral={bounds.StringLiteralCount}、"
                + $"methodSpecs={bounds.MethodSpecCount}");
            foreach (var slot in scan.Slots)
            {
                // 已由 MetadataRegistration（如 v108 alwaysInitMetadataUsages 或 v27/v29 registration 表）确定绑定的地址不重复覆盖。
                if (facts.MetadataUsages.ContainsKey(slot.Address)
                    || (excludedSlotAddress is { } excluded && slot.Address == excluded))
                {
                    continue;
                }
                var fromRegistration =
                    MetadataUsageBounds.ComesFromRegistration(slot.Usage.Kind);
                var evidence = new EvidenceSet(
                [
                    boundsEvidence,
                    new EvidenceRef(
                        EvidenceSourceKind.Derived,
                        EvidenceConfidence.Fact,
                        "metadata.usage-slot.encoded-token",
                        $"可写数据段槽存 token 0x{slot.Usage.EncodedToken:X8}："
                        + $"重编码逐位自洽，kind={slot.Usage.Kind}、"
                        + $"index={slot.Usage.Index} 在目标表计数内，且该槽无重定位",
                        AddressStart: slot.Address,
                        AddressEnd: checked(slot.Address + pointerSize))
                ]);
                var confidence = EvidenceConfidence.Fact;
                if (fromRegistration)
                {
                    evidence = evidence.Union(registration.Evidence);
                    confidence = registration.Confidence;
                }

                if (facts.AddMetadataUsage(
                        slot.Address,
                        new ProvenFact<MetadataUsage>(slot.Usage, confidence, evidence)))
                {
                    bound++;
                }
            }
        }

        bound += BindSymbolicGotDataSlots(image, facts, pointerSize, excludedSlotAddress);
        return bound;
    }

    /// <summary>
    /// Registers pointer-aligned <c>.got -&gt; .data</c> (writable non-executable, non-relocated) metadata slots
    /// whose initial word is <c>0</c> or fails <c>EncodedToken</c> decoding (e.g. protector-encrypted slots)
    /// as <see cref="MetadataUsageKind.SymbolicSlot"/> so downstream <c>MetadataSlotDerefFolding</c> and
    /// <c>UnifiedTypeConstraintSolver</c> can recover their concrete <c>TypeKey</c> / <c>MethodKey</c> from usage sinks.
    /// </summary>
    private static int BindSymbolicGotDataSlots(
        IBinaryImage image,
        FactDb facts,
        ulong pointerSize,
        ulong? excludedSlotAddress)
    {
        if (pointerSize is not (4 or 8))
        {
            return 0;
        }

        var added = 0;
        foreach (var section in image.Sections)
        {
            if (!string.Equals(section.Name, ".got", StringComparison.Ordinal) || section.Size < pointerSize)
            {
                continue;
            }

            var end = section.VirtualAddress + section.Size;
            for (var gotSlot = section.VirtualAddress; gotSlot + pointerSize <= end; gotSlot += pointerSize)
            {
                if (!image.TryGetRelocationTarget(gotSlot, out var targetVa)
                    || targetVa == 0
                    || (targetVa % pointerSize) != 0
                    || (excludedSlotAddress is { } excluded && targetVa == excluded)
                    || facts.MetadataUsages.ContainsKey(targetVa)
                    || image.IsReadOnlyVirtualAddress(targetVa)
                    || image.HasRelocationAt(targetVa)
                    || !IsWritableDataSectionSlot(image, targetVa, pointerSize))
                {
                    continue;
                }

                var evidence = new EvidenceSet(
                [
                    new EvidenceRef(
                        EvidenceSourceKind.Registration,
                        EvidenceConfidence.Fact,
                        "metadata.usage-slot.symbolic-got",
                        $"GOT 槽 0x{gotSlot:X} 指向未明文解码的可写数据槽 0x{targetVa:X}（无自身重定位），登记为符号化元数据槽",
                        AddressStart: targetVa,
                        AddressEnd: checked(targetVa + pointerSize))
                ]);
                if (facts.AddMetadataUsage(
                        targetVa,
                        new ProvenFact<MetadataUsage>(
                            MetadataUsage.Symbolic(targetVa),
                            EvidenceConfidence.Fact,
                            evidence)))
                {
                    added++;
                }
            }
        }

        return added;
    }

    private static bool IsWritableDataSectionSlot(IBinaryImage image, ulong address, ulong pointerSize)
    {
        foreach (var sec in image.Sections)
        {
            if (address < sec.VirtualAddress || address + pointerSize > sec.VirtualAddress + sec.Size)
            {
                continue;
            }

            return string.Equals(sec.Name, ".data", StringComparison.Ordinal);
        }

        return false;
    }

    private static string[] MissingBoundKinds(MetadataUsageBounds bounds) =>
        new[]
        {
            (Name: "types", Value: bounds.TypeCount),
            (Name: "methods", Value: bounds.MethodCount),
            (Name: "fieldRefs", Value: bounds.FieldRefCount),
            (Name: "stringLiteral", Value: bounds.StringLiteralCount),
            (Name: "methodSpecs", Value: bounds.MethodSpecCount)
        }
        .Where(item => item.Value == 0)
        .Select(item => item.Name)
        .ToArray();

    /// <summary>
    /// 表元素个数。三字段目录（v39）直接给出计数，用 <c>size % count == 0</c> 复核它确实
    /// 是定宽表的计数；两字段目录只能靠调用方提供的元素宽度换算，换算不整除就返回 0。
    /// </summary>
    private static ulong TableCount(
        GlobalMetadata metadata,
        string name,
        int? entrySize)
    {
        if (!metadata.TryGetTable(name, out var table)
            || table is null
            || table.Size <= 0)
        {
            return 0;
        }

        if (!table.ExtraFields.IsDefaultOrEmpty
            && table.ExtraFields[0] > 0
            && table.Size % table.ExtraFields[0] == 0)
        {
            return (ulong)table.ExtraFields[0];
        }

        return entrySize is > 0 && table.Size % entrySize.Value == 0
            ? (ulong)(table.Size / entrySize.Value)
            : 0;
    }

    internal static int ResolveFieldRefEntrySize(GlobalMetadata metadata)
    {
        ArgumentNullException.ThrowIfNull(metadata);
        if (metadata.TryGetTable("fieldRefs", out var table)
            && table is not null
            && table.Size > 0
            && !table.ExtraFields.IsDefaultOrEmpty
            && table.ExtraFields[0] > 0
            && table.Size % table.ExtraFields[0] == 0)
        {
            return table.Size / table.ExtraFields[0];
        }

        return Il2CppFieldRefEntrySize;
    }
}
