using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Ir;

/// <summary>
/// 单维数组类型在这里就是"名字后面带 <c>[]</c> 的托管引用"。
///
/// il2cpp 给每个 <c>T[]</c> 生成一个独立的 <c>Il2CppClass</c>，它没有 typeDefinition，
/// 只有 <c>Il2CppType.data.type</c> 指向元素类型；类型格里再加一个变体会波及所有 switch，
/// 而数组要参与的判断只有两条——"是不是数组"和"元素是什么"——用名字承载就够，且发射端
/// 直接就能写出 <c>Transform[]</c>。
/// </summary>
public static class ManagedArrayType
{
    private const string Suffix = "[]";
    private const string CoreLib = "System.Private.CoreLib";

    /// <summary>
    /// 64 位 <c>Il2CppArray</c>：<c>bounds</c>@16 之后就是 <c>max_length</c>。
    /// </summary>
    public const int LengthOffset = 24;

    /// <summary>
    /// 64 位元素区起点。<c>il2cpp-object-internals.h</c> 里
    /// <c>Il2CppArraySize.vector[]</c> 紧跟 <c>max_length</c>。
    /// </summary>
    public const int VectorOffset = 32;

    /// <summary>
    /// <c>Il2CppArray.bounds</c>，紧跟 <c>Il2CppObject</c>（64 位 16 字节）。
    /// szarray 这里是 NULL，只有多维数组才会去解引用。
    /// </summary>
    public const int BoundsOffset = 16;

    /// <summary>
    /// <c>Il2CppArrayBounds{ il2cpp_array_size_t length; il2cpp_array_lower_bound_t lower_bound; }</c>
    /// 的大小：64 位下 8 字节 length 加 4 字节 lower_bound，按 8 对齐后是 16。
    /// <c>length</c> 在首位，所以第 k 维长度就在 <c>bounds + k * 16</c>。
    /// 这份布局从 2020 到 6000 没有变过。
    /// </summary>
    public const int BoundsStride = 16;

    /// <summary>按 ABI 指针宽度参数化的托管数组头部与维度表布局。</summary>
    public readonly record struct ManagedArrayLayout(
        int BoundsOffset,
        int LengthOffset,
        int VectorOffset,
        int BoundsStride)
    {
        public static readonly ManagedArrayLayout Ilp32 = new(8, 12, 16, 8);

        public static readonly ManagedArrayLayout Lp64 = new(16, 24, 32, 16);
    }

    public static ManagedArrayLayout LayoutFor(int pointerSize = 8) =>
        pointerSize == 4 ? ManagedArrayLayout.Ilp32 : ManagedArrayLayout.Lp64;

    public static ManagedArrayLayout LayoutFor(TargetAbi? abi) =>
        LayoutFor(abi?.PointerSize ?? 8);

    public static ManagedArrayLayout LayoutFor(TargetAbiSpec? spec) =>
        LayoutFor(spec?.PointerSize ?? 8);

    public static int BoundsOffsetFor(int pointerSize = 8) => LayoutFor(pointerSize).BoundsOffset;

    public static int LengthOffsetFor(int pointerSize = 8) => LayoutFor(pointerSize).LengthOffset;

    public static int VectorOffsetFor(int pointerSize = 8) => LayoutFor(pointerSize).VectorOffset;

    public static int BoundsStrideFor(int pointerSize = 8) => LayoutFor(pointerSize).BoundsStride;

    public static bool TryCreate(TypeConstraint element, out TypeKey array) =>
        TryCreate(element, 1, out array);

    /// <summary>
    /// <paramref name="rank"/> 大于 1 时造多维数组名（<c>T[,]</c>）。C# 与 metadata
    /// 都按逗号个数记维数，<see cref="MetadataTypeNaming"/> 渲染的也是这个形状。
    /// </summary>
    public static bool TryCreate(TypeConstraint element, int rank, out TypeKey array)
    {
        if (rank >= 1
            && ElementKey(element) is { } key
            && !string.IsNullOrEmpty(key.Name))
        {
            array = key with { Name = key.Name + RankSuffix(rank) };
            return true;
        }

        array = default;
        return false;
    }

    /// <summary>
    /// 分配出来的一维数组的类型：声明给的已经是数组类型就用它；否则（运行时助手声明的返回是 <c>Il2CppArray*</c>，落成 object
    /// 或无键引用）就是 <c>T[]</c>，按元素类型拼（与 SZArrayNew 那条降层一致）。原来局部按 object 声明，
    /// <c>object x0 = new object[1]; x0[0] = …</c> 编不过（CS0021）。元素类型名写不出来时退回声明的类型。
    /// </summary>
    public static TypeConstraint Allocated(TypeKey element, TypeConstraint? declared, EvidenceSet evidence) =>
        declared is { } known && IsArray(known)
            ? known
            : TryCreate(new TypeConstraint.ManagedReference(element, evidence), out var array)
                ? new TypeConstraint.ManagedReference(array, evidence)
                : declared ?? new TypeConstraint.ManagedReference(null, evidence);

    /// <summary><c>[]</c> / <c>[,]</c> / <c>[,,]</c> …</summary>
    public static string RankSuffix(int rank) =>
        rank <= 1 ? Suffix : "[" + new string(',', rank - 1) + "]";

    private static TypeKey? ArrayTypeKey(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => key,
            TypeConstraint.ManagedByRef { Type: { } byref } => byref,
            _ => null
        };

    public static bool IsArray(TypeConstraint type) =>
        ArrayTypeKey(type) is { } key && IsArrayName(key.Name);

    public static bool IsArray(TypeKey type) => IsArrayName(type.Name);

    /// <summary>
    /// 数组对象只能当 <c>System.Array</c> / <c>System.Object</c> 上那些实例方法的
    /// <c>this</c>。用户类型上的虚方法出现在数组指针上，是 AAPCS64 上一次算元素
    /// 地址时留在 x0 的残渣，不是源码接收者。
    /// </summary>
    public static bool IsArrayApi(TypeKey type) =>
        IsArray(type)
        || type.Namespace == "System" && type.Name is "Array" or "Object";

    public static bool IsLeftoverArrayThis(TypeConstraint receiver, TypeKey declaring) =>
        IsArray(receiver) && !IsArrayApi(declaring);

    /// <summary>
    /// 一维数组名。多维（<c>T[,]</c>）的元素寻址要先过 <c>bounds</c>，
    /// 和 szarray 的 <c>vector + i * stride</c> 不是同一套协议，
    /// 只认一维的地方必须把它排除掉。
    /// </summary>
    public static bool IsSingleDimensional(TypeConstraint type) =>
        ArrayTypeKey(type) is { } key
        && key.Name.EndsWith(Suffix, StringComparison.Ordinal);

    /// <summary>数组的维数；不是数组时为 0。</summary>
    public static int RankOf(TypeConstraint type) =>
        ArrayTypeKey(type) is { } key ? RankOf(key.Name) : 0;

    public static int RankOf(string? name)
    {
        if (string.IsNullOrEmpty(name)
            || name[^1] != ']'
            || name.LastIndexOf('[') is not (var open and >= 0))
        {
            return 0;
        }

        var rank = 1;
        for (var index = open + 1; index < name.Length - 1; index++)
        {
            if (name[index] != ',')
            {
                return 0;
            }

            rank++;
        }

        return rank;
    }

    private static bool IsArrayName(string? name) => RankOf(name) >= 1;

    /// <summary>数组的元素类型；不是数组时返回 <c>false</c>。多维同样适用。</summary>
    public static bool TryElement(TypeConstraint type, out TypeConstraint element) =>
        TryElement(type, isValueType: null, out element);

    /// <summary>
    /// 数组的元素类型（支持元数据值类型查询）：基元回落标量，值类型结构体（如 <c>Vector3[]</c>）落成
    /// <see cref="TypeConstraint.ManagedValue"/>，其余为 <see cref="TypeConstraint.ManagedReference"/>。
    /// </summary>
    public static bool TryElement(
        TypeConstraint type,
        Func<TypeKey, bool?>? isValueType,
        out TypeConstraint element)
    {
        if (ArrayTypeKey(type) is not { } key
            || RankOf(key.Name) is not (var rank and >= 1))
        {
            element = new TypeConstraint.Unknown(type.Evidence);
            return false;
        }

        var name = key.Name[..^RankSuffix(rank).Length];
        var elementKey = key with { Name = name };
        element = ConstraintOf(elementKey, type.Evidence, isValueType);
        return true;
    }

    public static TypeKey? KeyOf(TypeConstraint type) => ElementKey(type);

    /// <summary>类型键对应的约束：基元落成标量，其余先按引用（是不是值类型要问 metadata）。<see cref="KeyOf"/> 的反方向。</summary>
    public static TypeConstraint ConstraintOf(TypeKey key, Evidence.EvidenceSet evidence) =>
        Primitive(key, evidence) ?? new TypeConstraint.ManagedReference(key, evidence);

    /// <summary>
    /// 类型键对应的约束（带值类型查询）：基元落成标量；元数据确认是值类型（且不是数组）时落成
    /// <see cref="TypeConstraint.ManagedValue"/>；否则落成 <see cref="TypeConstraint.ManagedReference"/>。
    /// </summary>
    public static TypeConstraint ConstraintOf(
        TypeKey key,
        Evidence.EvidenceSet evidence,
        Func<TypeKey, bool?>? isValueType)
    {
        if (Primitive(key, evidence) is { } primitive)
        {
            return primitive;
        }

        if (!IsArray(key) && isValueType?.Invoke(key) is true)
        {
            return new TypeConstraint.ManagedValue(key, evidence);
        }

        return new TypeConstraint.ManagedReference(key, evidence);
    }

    /// <summary>
    /// 已知是值类型的类型键对应的约束：基元（<c>System.Byte</c>、<c>System.Single</c>…）落成标量，其余是值类型。
    /// 泛型实参代换进来的 <c>byte</c> 写成 <c>ManagedValue(System.Byte)</c> 的话，按宽度 / 有无符号判的趟都认不出它
    /// （Mirror <c>ReadBlittable&lt;byte&gt;()</c> 的结果按 i32 落局部，<c>switch (op &amp; 255)</c>）。
    /// </summary>
    public static TypeConstraint ValueConstraintOf(TypeKey key, Evidence.EvidenceSet evidence) =>
        Primitive(key, evidence) ?? new TypeConstraint.ManagedValue(key, evidence);

    private static TypeKey? ElementKey(TypeConstraint element) => element switch
    {
        TypeConstraint.ManagedReference { Type: { } key } => key,
        TypeConstraint.ManagedValue value => value.Type,
        TypeConstraint.Enum value => value.Type,
        TypeConstraint.Integer { IsNativeInteger: true } native =>
            new TypeKey(CoreLib, "System", native.Signedness == Signedness.Unsigned ? "UIntPtr" : "IntPtr"),
        TypeConstraint.Integer integer => new TypeKey(
            CoreLib,
            "System",
            integer.Width switch
            {
                1 => "Boolean",
                8 => integer.Signedness == Signedness.Unsigned ? "Byte" : "SByte",
                // ECMA 的 CHAR（0x03）与 U2（0x07）是两个元素类型：char 落成 IsCharacter 的 16 位整数（见 Primitive），拼回来仍是 Char。
                16 => integer.IsCharacter ? "Char" : integer.Signedness == Signedness.Unsigned ? "UInt16" : "Int16",
                32 => integer.Signedness == Signedness.Unsigned ? "UInt32" : "Int32",
                64 => integer.Signedness == Signedness.Unsigned ? "UInt64" : "Int64",
                _ => "IntPtr"
            }),
        TypeConstraint.Float { Width: 32 } => new TypeKey(CoreLib, "System", "Single"),
        TypeConstraint.Float => new TypeKey(CoreLib, "System", "Double"),
        _ => null
    };

    /// <summary>
    /// 元素名回落成基元类型约束：<c>int[]</c> 的元素要参与算术，落成托管引用就没法用。
    /// </summary>
    private static TypeConstraint? Primitive(TypeKey key, Evidence.EvidenceSet evidence) =>
        key.FullName switch
        {
            "System.Boolean" => new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
            "System.Byte" => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
            "System.SByte" => new TypeConstraint.Integer(8, Signedness.Signed, evidence),
            "System.Char" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, IsCharacter: true),
            "System.UInt16" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence),
            "System.Int16" => new TypeConstraint.Integer(16, Signedness.Signed, evidence),
            "System.UInt32" => new TypeConstraint.Integer(32, Signedness.Unsigned, evidence),
            "System.Int32" => new TypeConstraint.Integer(32, Signedness.Signed, evidence),
            "System.UInt64" => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence),
            "System.Int64" => new TypeConstraint.Integer(64, Signedness.Signed, evidence),
            "System.Single" => new TypeConstraint.Float(32, evidence),
            "System.Double" => new TypeConstraint.Float(64, evidence),
            "System.Decimal" => new TypeConstraint.ManagedValue(key, evidence),
            "System.IntPtr" => new TypeConstraint.ManagedValue(key, evidence),
            "System.UIntPtr" => new TypeConstraint.ManagedValue(key, evidence),
            _ => null
        };
}
