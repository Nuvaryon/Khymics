using System.Collections.Immutable;

namespace Khymics.Decompiler.Metadata;

public readonly record struct DefinitionRange(int Start, int Count)
{
    public int End
    {
        get
        {
            if (Start < 0 || Count < 0)
            {
                throw new InvalidOperationException("定义范围不能含负数。");
            }

            return checked(Start + Count);
        }
    }

    public bool Contains(int index) =>
        Start >= 0 && Count >= 0 && index >= Start && index - Start < Count;
}

public sealed record TypeModel(
    int Index,
    byte Kind,
    int? TypeDefinitionIndex,
    int? GenericDefinitionIndex,
    ImmutableArray<int> GenericArgumentTypeIndices,
    /// <summary>
    /// SZARRAY 的元素类型在同一张 types 表里的下标。多维 ARRAY 也用这一格，
    /// 元素类型从 <c>Il2CppArrayType.etype</c> 解出来。
    /// </summary>
    int? ElementTypeIndex = null,
    /// <summary>
    /// <c>Il2CppType.attrs</c> 位域。字段的 static/literal 之类的修饰符存在它「自己类型」的
    /// attrs 里，运行时也是这么判的（il2cpp 源码 <c>il2cpp-api.cpp</c>：
    /// <c>(type->attrs &amp; FIELD_ATTRIBUTE_STATIC) != 0</c>）。
    /// </summary>
    int Attributes = 0,
    /// <summary>
    /// <c>Il2CppType.byref</c> 位（位域 bit 29）。现代 il2cpp 经常把 BYREF 标在底层
    /// VALUETYPE/CLASS 上，而不是再包一层 <c>IL2CPP_TYPE_BYREF</c>。
    /// </summary>
    bool ByRef = false,
    /// <summary>
    /// <c>IL2CPP_TYPE_VAR/MVAR</c> 的 <c>genericParameterIndex</c>。method_inst 里的
    /// <c>T</c> 是这种槽，不是 typeDefinition。
    /// </summary>
    int? GenericParameterIndex = null,
    /// <summary>
    /// <c>IL2CPP_TYPE_ARRAY</c> 的 <c>Il2CppArrayType.rank</c>。一维 SZARRAY 与
    /// 非数组都是 0——维数决定元素怎么寻址（多维要先过 <c>bounds</c>），
    /// 不能只看"是不是数组"。
    /// </summary>
    int ArrayRank = 0);

public sealed record TypeDefinition(
    int Index,
    string Name,
    string Namespace,
    string AssemblyName,
    uint? Token,
    int? ParentTypeIndex,
    DefinitionRange Methods,
    DefinitionRange Fields,
    /// <summary>
    /// 嵌套类型的外层类型下标，来自 metadata 的 <c>nestedTypes</c> 反查。
    /// 和 <see cref="ParentTypeIndex"/>（基类）不是一回事：
    /// <c>GrabHandler.&lt;&gt;c__DisplayClass10_0</c> 的基类是 <c>object</c>，外层才是
    /// <c>GrabHandler</c>。
    /// </summary>
    int? DeclaringTypeIndex = null,
    /// <summary>
    /// libil2cpp <c>Il2CppTypeDefinitionSizes.instance_size</c>。类是带
    /// <c>Il2CppObject</c> 头的对象体积；值类型同样是装箱体积，未装箱大小要减掉头。
    /// </summary>
    int? InstanceSize = null,
    /// <summary>
    /// <c>Il2CppTypeDefinition.bitfield</c> 的 valuetype 位（自 2017 起各版本都在 bit 0）。有它就不用靠
    /// "基类是 System.ValueType" 猜——基类列的启发式对 mscorlib 的嵌套泛型结构体（<c>List&lt;T&gt;.Enumerator</c>）
    /// 会连不上。
    /// </summary>
    bool? IsValueTypeFlag = null,
    /// <summary>
    /// metadata 的 <c>Il2CppTypeDefinition.parentIndex</c>，指向 types 表（<c>Il2CppType</c>），
    /// 不是 typedef 表。DetectParents 只能在 byval 对得上时填 <see cref="ParentTypeIndex"/>；
    /// <c>class Foo : Bar&lt;T&gt;</c> 的 GENERICINST 基类对不上 typedef，虚槽却记在泛型定义上。
    /// 2020–6000 都是这个形状。
    /// </summary>
    int? ParentTypeSpecIndex = null,
    /// <summary>
    /// <c>Il2CppTypeDefinition.flags</c> 的 <c>TYPE_ATTRIBUTE_INTERFACE</c>（0x20，ECMA-335 II.23.1.15）。
    /// </summary>
    bool? IsInterfaceFlag = null,
    /// <summary>
    /// <c>Il2CppTypeDefinition.flags</c> 的可见性位（<c>TYPE_ATTRIBUTE_VISIBILITY_MASK</c> 0x07，ECMA-335 II.23.1.15）：
    /// 0 NotPublic、1 Public，嵌套类型 2 NestedPublic、3 NestedPrivate、4 NestedFamily、5 NestedAssembly、
    /// 6 NestedFamANDAssem、7 NestedFamORAssem。
    /// </summary>
    int? Visibility = null,
    /// <summary>
    /// metadata <c>vtableMethods</c> 表中属于该类型的槽位区间（<c>vtableStart..vtableStart+vtable_count</c>），
    /// 供 <see cref="FactDbVirtualDispatchResolver"/> 按 <c>libil2cpp</c> 运行时同源逻辑解出协变返回/泛型基类/接口映射槽。
    /// </summary>
    DefinitionRange VTableMethods = default)
{
    /// <summary>是否为 <c>ref struct</c>（v29+ <c>Il2CppTypeDefinition.bitfield</c> bit 16）。</summary>
    public bool? IsByRefLike { get; init; }

    /// <summary>
    /// C# 12 <c>[InlineArray(N)]</c> 元素重复次数（v106+ 来自 <c>typeInlineArrays</c> 表，v29–v105 来自 <c>[InlineArrayAttribute]</c>）。
    /// 非内联数组类型为 null。
    /// </summary>
    public int? InlineArrayLength { get; init; }

    /// <summary>ECMA-335 伪特性 <c>TypeAttributes.ExplicitLayout</c>（0x10）。</summary>
    public bool IsExplicitLayout { get; init; }

    /// <summary>ECMA-335 伪特性 <c>TypeAttributes.SequentialLayout</c>（0x08）。</summary>
    public bool IsSequentialLayout { get; init; }

    /// <summary>ECMA-335 伪特性 <c>[StructLayout(Pack = N)]</c>（来自 <c>Il2CppTypeDefinition.bitfield</c> bit 6..9；0 表示默认对齐）。</summary>
    public int PackingSize { get; init; }

    /// <summary>ECMA-335 <c>TypeAttributes.Abstract</c>（0x80）。</summary>
    public bool IsAbstract { get; init; }

    /// <summary>
    /// metadata <c>interfaceOffsets</c> 表中属于该类型的接口偏移区间（<c>interfaceOffsetsStart..+count</c>），
    /// 供 <see cref="FactDbVirtualDispatchResolver"/> 在具体接收者上精确索引接口虚表槽。
    /// </summary>
    public DefinitionRange InterfaceOffsets { get; init; }
}

public sealed record MethodDefinition(
    int Index,
    string Name,
    int DeclaringTypeIndex,
    uint? Token,
    int? ReturnTypeIndex,
    DefinitionRange Parameters,
    ulong? NativeAddress,
    bool? IsStatic = null,
    ImmutableArray<int> ParameterTypeIndices = default,
    ImmutableArray<string> ParameterNames = default,
    /// <summary>
    /// metadata 里的 <c>slot</c>。虚方法是它在 <c>Il2CppClass.vtable</c> 里的下标；
    /// 非虚方法是 <c>kInvalidIl2CppMethodSlot</c>（65535），此时为 <see langword="null"/>。
    /// </summary>
    ushort? Slot = null,
    /// <summary>
    /// 泛型方法的类型参数个数，来自 <c>Il2CppGenericContainer.type_argc</c>；非泛型方法是 0。
    /// 少了它，<c>Array.Empty&lt;T&gt;</c> 这类方法会被当成非泛型发射，两头都编不过。
    /// </summary>
    int GenericArity = 0,
    /// <summary>
    /// <c>Il2CppMethodDefinition.flags</c> 的访问位（<c>METHOD_ATTRIBUTE_MEMBER_ACCESS_MASK</c> 0x07，ECMA-335 II.23.1.10，
    /// 取值与字段的访问位相同）：1 private、2 private protected、3 internal、4 protected、5 protected internal、6 public。
    /// </summary>
    int? Access = null)
{
    /// <summary>原始 ECMA-335 MethodAttributes 标志（含 <c>PinvokeImpl = 0x2000</c> 等）。</summary>
    public int? Flags { get; init; }

    /// <summary>原始 MethodImplAttributes；缺失时不能推断 Runtime / InternalCall。</summary>
    public ushort? ImplementationFlags { get; init; }

    /// <summary>各形参对应的 ECMA-335 ParamDef Token（用于精确区分真正的只读 <c>in T</c> 与互操作可变 <c>[In] ref T</c>）。</summary>
    public ImmutableArray<uint> ParameterTokens { get; init; } = default;
}

public sealed record FieldDefinition(
    int Index,
    string Name,
    int DeclaringTypeIndex,
    uint? Token,
    int? TypeIndex,
    int? Offset);

/// <summary>
/// <c>Il2CppMethodSpec</c>：泛型实例化方法。表在二进制里，由
/// <see cref="MetadataRegistration.MethodSpecs"/> 指向，每项三个 int32
/// （il2cpp 源码 <c>il2cpp-metadata.h</c>）。<c>GenericMethod</c> 类的 usage 槽
/// 存的是这张表的下标，必须经它才能落到 methodDef。
/// </summary>
public sealed record MethodSpec(
    int Index,
    int MethodDefinitionIndex,
    int ClassInstIndex,
    int MethodInstIndex);

/// <summary>
/// <c>Il2CppGenericInst</c>：<c>{ uint32 type_argc; const Il2CppType** type_argv; }</c>
/// （il2cpp 源码 <c>il2cpp-runtime-metadata.h</c>）。
/// <c>Il2CppMethodSpec.classIndexIndex</c> 指向这张表；不解它，泛型方法 usage
/// 就只剩定义名 <c>StaticInstance`1::get_Instance</c>，T 永远定不下来。
/// <paramref name="TypeIndices"/> 是 types 表下标，与 typeDefinitions 不是同一空间。
/// </summary>
public sealed record GenericInst(
    int Index,
    ImmutableArray<int> TypeIndices);

/// <summary>
/// CodeGenModule RGCTX 的一项。libil2cpp <c>Il2CppRGCTXDefinition</c>：
/// <c>type</c> 是 <c>Il2CppRGCTXDataType</c>，<c>data</c> 指向
/// <c>Il2CppRGCTXDefinitionData</c>（<c>__typeIndex</c> 或 <c>__methodIndex</c>）。
/// METHOD 的下标是 methodSpec，TYPE/CLASS 的下标是 Il2CppType 表。
/// </summary>
public readonly record struct RgctxSlot(int Kind, int DataIndex, int ConstrainedType = -1)
{
    public bool IsEmpty => Kind == 0;
}

/// <summary>libil2cpp <c>Il2CppRGCTXDataType</c>（<c>il2cpp-metadata.h</c>）。</summary>
public static class Il2CppRgctxDataType
{
    public const int Invalid = 0;
    public const int Type = 1;
    public const int Class = 2;
    public const int Method = 3;
    public const int Array = 4;
    public const int Constrained = 5;
    public const int FieldOffset = 7;
}

public readonly record struct RegistrationTable(ulong Count, ulong Address)
{
    public bool IsEmpty => Count == 0;
}

public sealed record CodeRegistration(
    ulong Address,
    RegistrationTable? ReversePInvokeWrappers,
    RegistrationTable? GenericMethodPointers,
    RegistrationTable? InvokerPointers,
    RegistrationTable? CodeGenModules,
    RegistrationTable? GenericAdjustorThunks = null);

public sealed record MetadataRegistration(
    ulong Address,
    RegistrationTable? GenericClasses,
    RegistrationTable? GenericInstantiations,
    RegistrationTable? GenericMethodTable,
    RegistrationTable? Types,
    RegistrationTable? MethodSpecs,
    RegistrationTable? FieldOffsets,
    RegistrationTable? TypeDefinitionSizes,
    RegistrationTable? MetadataUsages,
    RegistrationTable? AlwaysInitMetadataUsages = null);

public sealed record CodeGenModule(
    ulong Address,
    string Name,
    RegistrationTable MethodPointers,
    RegistrationTable? AdjustorThunks,
    RegistrationTable? InvokerIndices,
    RegistrationTable? RgctxRanges,
    RegistrationTable? RgctxDefinitions);
