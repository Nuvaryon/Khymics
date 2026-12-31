namespace Khymics.Decompiler.Metadata;

public enum MetadataUsageKind
{
    Invalid = 0,
    TypeInfo = 1,
    Type = 2,
    Method = 3,
    Field = 4,
    String = 5,
    GenericMethod = 6,
    FieldData = 7,
    SymbolicSlot = 8
}

public readonly record struct MetadataUsage(
    MetadataUsageKind Kind,
    uint Index,
    uint EncodedToken)
{
    public ulong SlotAddress { get; init; }

    public bool IsType => Kind is MetadataUsageKind.TypeInfo or MetadataUsageKind.Type or MetadataUsageKind.SymbolicSlot;

    public static MetadataUsage Symbolic(ulong slotAddress) =>
        new(MetadataUsageKind.SymbolicSlot, 0, 0) { SlotAddress = slotAddress };
}

public sealed record MetadataUsageEncoding
{
    public static MetadataUsageEncoding TopThreeBits { get; } = new(
        kindMask: 0xE0000000,
        kindShift: 29,
        indexMask: 0x1FFFFFFE,
        indexShift: 1,
        requiredMask: 1,
        requiredValue: 1);

    /// <summary>Unity 6000.6+ (metadata v108)：移除了 <c>kIl2CppMetadataUsageIl2CppType</c>，2–6 依次前移为 Method/Field/String/GenericMethod/FieldData。</summary>
    public static MetadataUsageEncoding V108 { get; } = new(
        kindMask: 0xE0000000,
        kindShift: 29,
        indexMask: 0x1FFFFFFE,
        indexShift: 1,
        requiredMask: 1,
        requiredValue: 1,
        omitIl2CppType: true);

    /// <summary>Unity 2019–2020.1 (metadata v24)：无 bit0 标记位，低 29 位直接存索引（<c>indexShift = 0</c>）。</summary>
    public static MetadataUsageEncoding LegacyV24 { get; } = new(
        kindMask: 0xE0000000,
        kindShift: 29,
        indexMask: 0x1FFFFFFF,
        indexShift: 0,
        requiredMask: 0,
        requiredValue: 0);

    public MetadataUsageEncoding(
        uint kindMask,
        int kindShift,
        uint indexMask,
        int indexShift,
        uint requiredMask = 0,
        uint requiredValue = 0,
        bool omitIl2CppType = false)
    {
        ValidateMask(kindMask, kindShift, nameof(kindMask));
        ValidateMask(indexMask, indexShift, nameof(indexMask));
        if ((kindMask & indexMask) != 0)
        {
            throw new ArgumentException("kind mask 与 index mask 不能重叠。");
        }

        if ((requiredValue & ~requiredMask) != 0)
        {
            throw new ArgumentException("required value 不能设置 mask 之外的位。");
        }

        if ((requiredMask & (kindMask | indexMask)) != 0)
        {
            throw new ArgumentException("required mask 不能与 kind/index mask 重叠。");
        }

        KindMask = kindMask;
        KindShift = kindShift;
        IndexMask = indexMask;
        IndexShift = indexShift;
        RequiredMask = requiredMask;
        RequiredValue = requiredValue;
        OmitIl2CppType = omitIl2CppType;
    }

    public uint KindMask { get; }

    public int KindShift { get; }

    public uint IndexMask { get; }

    public int IndexShift { get; }

    public uint RequiredMask { get; }

    public uint RequiredValue { get; }

    public bool OmitIl2CppType { get; }

    /// <summary>按 metadata 版本选择对应的编码规则（v24 → LegacyV24，v27–v107 → TopThreeBits，v108+ → V108）。</summary>
    public static MetadataUsageEncoding ForVersion(int metadataVersion) =>
        metadataVersion >= 108
            ? V108
            : metadataVersion <= 24
                ? LegacyV24
                : TopThreeBits;

    public bool TryDecode(uint token, out MetadataUsage usage)
    {
        if ((token & RequiredMask) != RequiredValue)
        {
            usage = default;
            return false;
        }

        var rawKind = (token & KindMask) >> KindShift;
        var kind = OmitIl2CppType
            ? rawKind switch
            {
                1 => MetadataUsageKind.TypeInfo,
                2 => MetadataUsageKind.Method,
                3 => MetadataUsageKind.Field,
                4 => MetadataUsageKind.String,
                5 => MetadataUsageKind.GenericMethod,
                6 => MetadataUsageKind.FieldData,
                _ => MetadataUsageKind.Invalid
            }
            : rawKind switch
            {
                1 => MetadataUsageKind.TypeInfo,
                2 => MetadataUsageKind.Type,
                3 => MetadataUsageKind.Method,
                4 => MetadataUsageKind.Field,
                5 => MetadataUsageKind.String,
                6 => MetadataUsageKind.GenericMethod,
                7 => MetadataUsageKind.FieldData,
                _ => MetadataUsageKind.Invalid
            };
        if (kind == MetadataUsageKind.Invalid)
        {
            usage = default;
            return false;
        }

        var index = (token & IndexMask) >> IndexShift;
        usage = new MetadataUsage(kind, index, token);
        return true;
    }

    public MetadataUsage Decode(uint token)
    {
        if (!TryDecode(token, out var usage))
        {
            throw new InvalidDataException(
                $"metadata usage token 0x{token:X8} 不满足当前编码策略。");
        }

        return usage;
    }

    public uint Encode(MetadataUsageKind kind, uint index)
    {
        uint rawKind;
        if (OmitIl2CppType)
        {
            rawKind = kind switch
            {
                MetadataUsageKind.TypeInfo => 1u,
                MetadataUsageKind.Method => 2u,
                MetadataUsageKind.Field => 3u,
                MetadataUsageKind.String => 4u,
                MetadataUsageKind.GenericMethod => 5u,
                MetadataUsageKind.FieldData => 6u,
                _ => throw new ArgumentOutOfRangeException(nameof(kind), "v108 编码不支持该 usage kind。")
            };
        }
        else if (kind is not (
            MetadataUsageKind.TypeInfo
            or MetadataUsageKind.Type
            or MetadataUsageKind.Method
            or MetadataUsageKind.Field
            or MetadataUsageKind.String
            or MetadataUsageKind.GenericMethod
            or MetadataUsageKind.FieldData))
        {
            throw new ArgumentOutOfRangeException(nameof(kind), "不能编码未知 usage kind。");
        }
        else
        {
            rawKind = checked((uint)kind);
        }

        var kindBits = EncodeComponent(rawKind, KindShift, KindMask, "kind");
        var indexBits = EncodeComponent(index, IndexShift, IndexMask, "index");
        return RequiredValue | kindBits | indexBits;
    }

    private static uint EncodeComponent(uint value, int shift, uint mask, string context)
    {
        var shifted = checked((ulong)value << shift);
        if (shifted > uint.MaxValue || (checked((uint)shifted) & ~mask) != 0)
        {
            throw new ArgumentOutOfRangeException(
                context,
                $"{context}={value} 超过编码 mask 可表达范围。");
        }

        return checked((uint)shifted) & mask;
    }

    private static void ValidateMask(uint mask, int shift, string parameter)
    {
        if (mask == 0)
        {
            throw new ArgumentOutOfRangeException(parameter, "编码 mask 不能为零。");
        }

        if (shift is < 0 or > 31)
        {
            throw new ArgumentOutOfRangeException(parameter, "编码 shift 必须在 0..31。");
        }

        var lowerBits = shift == 0 ? 0U : checked((1U << shift) - 1);
        if ((mask & lowerBits) != 0)
        {
            throw new ArgumentException("编码 mask 在 shift 以下仍有置位。", parameter);
        }
    }
}
