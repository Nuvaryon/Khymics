using System.Collections.Immutable;

namespace Khymics.Decompiler.Metadata;

/// <summary>
/// 一个类型在 metadata 里的全部成员范围与标志位。这些是"外壳"所需的全部事实：反编译得出的
/// 是方法体，成员表决定的是一个 <c>.cs</c> 里该有哪些成员——两者不能混为一谈，能不能反编译
/// 出方法体，不影响这个方法必须出现在类型里。
/// </summary>
public sealed record MetadataTypeMembers(
    int Index,
    string Name,
    string Namespace,
    int ByvalTypeIndex,
    int DeclaringTypeIndex,
    int ParentTypeIndex,
    int GenericContainerIndex,
    uint Flags,
    uint Bitfield,
    uint Token,
    DefinitionRange Fields,
    DefinitionRange Methods,
    DefinitionRange Events,
    DefinitionRange Properties,
    DefinitionRange NestedTypes,
    DefinitionRange Interfaces)
{
    public DefinitionRange VTableMethods { get; init; }

    public DefinitionRange InterfaceOffsets { get; init; }

    public bool IsValueType => (Bitfield & 1) != 0;

    public bool IsEnum => ((Bitfield >> 1) & 1) != 0;

    public bool HasFinalize => ((Bitfield >> 2) & 1) != 0;

    public bool HasCctor => ((Bitfield >> 3) & 1) != 0;

    public bool IsBlittable => ((Bitfield >> 4) & 1) != 0;

    /// <summary>Unity 2021.2+ (metadata v29+) <c>Il2CppTypeDefinition.bitfield</c> bit 16 (<c>kBitIsByRefLike</c>)。</summary>
    public bool IsByRefLikeBit => ((Bitfield >> 16) & 1) != 0;

    /// <summary>Unity 6000.5+ (metadata v106+) <c>Il2CppTypeDefinition.bitfield</c> bit 17 (<c>kBitHasInlineArray</c>)。</summary>
    public bool HasInlineArrayBit => ((Bitfield >> 17) & 1) != 0;

    /// <summary>ECMA-335 TypeAttributes.ExplicitLayout (0x10)。</summary>
    public bool IsExplicitLayout => (Flags & 0x18) == 0x10;

    /// <summary>ECMA-335 TypeAttributes.SequentialLayout (0x08)。</summary>
    public bool IsSequentialLayout => (Flags & 0x18) == 0x08;

    /// <summary>ECMA-335 TypeAttributes.Serializable (0x2000)。</summary>
    public bool IsSerializable => (Flags & 0x2000) != 0;

    /// <summary>
    /// 从 <c>Il2CppTypeDefinition.bitfield</c> 解出的 PackingSize（0, 1, 2, 4, 8, 16, 32, 64, 128）：
    /// bit 6..9 为有效打包大小索引（0 表示默认/未指定）。
    /// </summary>
    public int PackingSize => ((Bitfield >> 6) & 0xF) switch
    {
        1 => 1,
        2 => 2,
        3 => 4,
        4 => 8,
        5 => 16,
        6 => 32,
        7 => 64,
        8 => 128,
        _ => 0
    };

    public string FullName => string.IsNullOrEmpty(Namespace) ? Name : $"{Namespace}.{Name}";
}

public sealed record MetadataMethodMember(
    int Index,
    string Name,
    int DeclaringTypeIndex,
    int ReturnTypeIndex,
    int ParameterStart,
    int ParameterCount,
    int GenericContainerIndex,
    uint Token,
    ushort Flags,
    ushort ImplementationFlags,
    ushort Slot);

public sealed record MetadataFieldMember(
    int Index,
    string Name,
    int TypeIndex,
    uint Token);

public sealed record MetadataParameterMember(
    int Index,
    string Name,
    int TypeIndex,
    uint Token);

public sealed record MetadataPropertyMember(
    int Index,
    string Name,
    int Get,
    int Set,
    uint Attributes,
    uint Token);

public sealed record MetadataEventMember(
    int Index,
    string Name,
    int TypeIndex,
    int Add,
    int Remove,
    int Raise,
    uint Token);

public sealed record MetadataGenericContainer(
    int Index,
    int OwnerIndex,
    int TypeArgumentCount,
    int IsMethod,
    int GenericParameterStart);

public sealed record MetadataGenericParameter(
    int Index,
    int OwnerIndex,
    string Name,
    int ConstraintsStart,
    int ConstraintsCount,
    int Number,
    int Flags);

public sealed record MetadataImage(
    int Index,
    string Name,
    int AssemblyIndex,
    int TypeStart,
    int TypeCount)
{
    /// <summary>这个镜像的特性在 <c>attributeDataRange</c> 里的起点与条数（v29 起）；读不到时起点为 -1。</summary>
    public int CustomAttributeStart { get; init; } = -1;

    public int CustomAttributeCount { get; init; }

    /// <summary>v108（Unity 6000.6+）起该镜像在 <c>rgctxRanges</c> 表里的起点与条数；读不到时起点为 -1。</summary>
    public int RgctxRangesStart { get; init; } = -1;

    public int RgctxRangesCount { get; init; }
}

/// <summary>字段或形参的默认值：类型下标 + 默认值数据段里的偏移。</summary>
public sealed record MetadataDefaultValue(int TypeIndex, int DataIndex);

public readonly record struct MetadataInterfaceOffset(int InterfaceTypeIndex, int Offset);

/// <summary>
/// metadata 里成员表的一份完整读出结果。<see cref="AdaptiveMetadataCodec"/> 只取反编译要用的
/// 那几列（名字、宿主、形参），发射类型外壳还需要标志位、返回类型、属性/事件/嵌套/接口/虚表/接口偏移表。
/// </summary>
public sealed record MetadataMemberModel(
    int Version,
    ImmutableArray<MetadataTypeMembers> Types,
    ImmutableArray<MetadataMethodMember> Methods,
    ImmutableArray<MetadataFieldMember> Fields,
    ImmutableArray<MetadataParameterMember> Parameters,
    ImmutableArray<MetadataPropertyMember> Properties,
    ImmutableArray<MetadataEventMember> Events,
    ImmutableArray<MetadataGenericContainer> GenericContainers,
    ImmutableArray<MetadataGenericParameter> GenericParameters,
    ImmutableArray<int> GenericParameterConstraints,
    ImmutableArray<int> NestedTypeIndices,
    ImmutableArray<int> InterfaceTypeIndices,
    ImmutableArray<MetadataImage> Images,
    ImmutableDictionary<int, MetadataDefaultValue> FieldDefaults,
    ImmutableDictionary<int, MetadataDefaultValue> ParameterDefaults,
    ImmutableArray<byte> DefaultValueData)
{
    /// <summary>metadata <c>vtableMethods</c> 表（EncodedMethodIndex）：支持 C# 8+ 默认/静态接口方法分派。</summary>
    public ImmutableArray<uint> VTableMethodTokens { get; init; } = [];

    /// <summary>metadata <c>interfaceOffsets</c> 表（<c>Il2CppInterfaceOffsetPair</c>）：每个类型实现的接口 vtable 起始槽位。</summary>
    public ImmutableArray<MetadataInterfaceOffset> InterfaceOffsetPairs { get; init; } = [];

    /// <summary>
    /// v106+ (Unity 6000.5+) <c>typeInlineArrays</c> 表（<c>Il2CppInlineArrayLength</c>）：<c>TypeIndex -> length</c>。
    /// </summary>
    public ImmutableDictionary<int, int> InlineArrayLengths { get; init; } = ImmutableDictionary<int, int>.Empty;

    /// <summary>
    /// metadata <c>assemblies</c> + <c>referencedAssemblies</c> 表解析出的跨程序集引用图（Unity 2020.1–6000.6）：
    /// <c>AssemblyIndex -&gt; 被引用的 AssemblyIndex 列表</c>。
    /// </summary>
    public ImmutableDictionary<int, ImmutableArray<int>> AssemblyReferences { get; init; } = ImmutableDictionary<int, ImmutableArray<int>>.Empty;

    /// <summary>
    /// 显式布局类型（<c>ExplicitLayout</c>）实例字段在运行时 <c>g_FieldOffsets</c> 表里的相对字节偏移（<c>FieldIndex -&gt; Offset</c>）：
    /// CLI 的 <c>[FieldOffset]</c> 是伪自定义特性（ECMA-335 II.21.2.4），IL2CPP 编译进 <c>FieldOffsets</c> 表而非特性流。
    /// </summary>
    public ImmutableDictionary<int, int> ExplicitFieldOffsets { get; init; } = ImmutableDictionary<int, int>.Empty;

    /// <summary>编译器生成的固定缓冲区嵌套结构体的未装箱字节数，来自注册表。</summary>
    public ImmutableDictionary<int, int> FixedBufferSizes { get; init; } = ImmutableDictionary<int, int>.Empty;

    /// <summary>嵌套类型的外层：<c>nestedTypes</c> 表反过来查，比 declaringTypeIndex 少一跳。</summary>
    public ImmutableDictionary<int, int> DeclaringTypes { get; } = Build(Types, NestedTypeIndices);

    public MetadataTypeMembers? TypeAt(int index) =>
        index >= 0 && index < Types.Length ? Types[index] : null;

    private static ImmutableDictionary<int, int> Build(
        ImmutableArray<MetadataTypeMembers> types,
        ImmutableArray<int> nested)
    {
        var builder = ImmutableDictionary.CreateBuilder<int, int>();
        foreach (var type in types)
        {
            for (var slot = type.NestedTypes.Start; slot < type.NestedTypes.End; slot++)
            {
                if (slot >= 0 && slot < nested.Length)
                {
                    builder[nested[slot]] = type.Index;
                }
            }
        }

        return builder.ToImmutable();
    }
}
