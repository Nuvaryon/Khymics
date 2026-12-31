using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 把 <see cref="LinearAddress"/> 按 metadata 布局解释成托管左值：对象字段、数组元素、
/// 元素里的值类型字段、值类型字段里的字段……逐层组合，不认任何指令形状。
/// 访问宽度 / 种类与字段类型对不上时拒绝（那是分段拷贝或位重解释，留给别的趟）。
/// </summary>
internal sealed class AccessPathResolver(IInstanceFieldLookup lookup, TypeKey? context, TargetAbi? abi = null)
{
    private readonly int? _pointerBytesOverride;

    internal AccessPathResolver(IInstanceFieldLookup lookup, TypeKey? context, int pointerBytes)
        : this(lookup, context, abi: null)
    {
        _pointerBytesOverride = pointerBytes;
    }

    /// <summary>布局查询（给按引用传的值类型形参之类的 ABI 判定用）。</summary>
    public IInstanceFieldLookup Lookup => lookup;

    /// <summary>当前方法的声明类型上下文。</summary>
    public TypeKey? Context => context;

    /// <summary>目标 ABI（未显式传入时退到 <see cref="IStaticFieldLookup.PointerSize"/> 或 8 字节）。</summary>
    public TargetAbi? Abi { get; init; } = abi;

    internal int PointerBytes =>
        _pointerBytesOverride
        ?? Abi?.PointerSize
        ?? ((lookup as IAbiLayoutClassifier)?.PointerSize is > 0 and var abiPtr && lookup is IAbiLayoutClassifier
            ? abiPtr
            : (lookup as IStaticFieldLookup)?.PointerSize is > 0 and var p
                ? (int)p
                : 8);

    internal ManagedArrayType.ManagedArrayLayout ArrayLayout => ManagedArrayType.LayoutFor(PointerBytes);

    internal bool ImplicitZeroExtend32To64 =>
        Abi is { } targetAbi
            ? TargetAbiDescriptor.For(targetAbi).ImplicitZeroExtend32To64
            : PointerBytes == 8;

    internal string CoreLibAssembly(TypeKey? hint = null) =>
        hint is { Assembly: var asm } && TypeKey.IsCoreLibAssembly(asm)
            ? asm
            : context is { Assembly: var ctxAsm } && TypeKey.IsCoreLibAssembly(ctxAsm)
                ? ctxAsm
                : "mscorlib.dll";

    private const int MaxNesting = 6;

    /// <summary>写一次局部的定义；二维数组要认出 <c>len1 = arr.GetLength(1)</c>。</summary>
    public Func<int, SemanticExpression?>? Definition { get; set; }

    /// <summary>方法内观测到的多维数组维数证据（按需延迟计算）。</summary>
    public Func<IReadOnlyDictionary<int, int>>? ArrayRankWitnesses { get; set; }

    /// <summary>
    /// 整颗 ≤16 字节值类型的读（<c>ldr q</c> = load.compound）：槽是值类型且放得进一次 16 字节访问时算命中，
    /// 访问种类不看（compound 结果本身没有可靠类型）。
    /// </summary>
    public bool Aggregate { get; set; }

    /// <summary>
    /// 这次访存指令的字节宽度（0 = 不知道）。访问种类未知又正落在值类型元素 / 字段起点时，本来分不清整颗还是首成员；
    /// 宽度比那颗值类型窄就不是整颗，往里走到首个叶子，叶子宽度必须正好等于它（8 字节读 Vector3 起点是 x、y 两个字段，不是 x）。
    /// </summary>
    public int AccessBytes { get; set; }

    /// <summary>
    /// 这次解析是要一个读写得出值的字段（不是只问这段字节从哪个位置起）：按 <see cref="AccessBytes"/> 越过标量叶子、越过的字节上还有别的字段的不收
    /// （见 <see cref="SpillsPastLeaf"/>）。块拷贝 / 跨度覆盖的检查只要位置，不开。
    /// </summary>
    public bool ExactWidth { get; set; }

    /// <summary>一维、元素是值类型的数组：元素类型与元素宽（按布局）。</summary>
    public (TypeKey Element, long Stride)? ElementLayout(TypeConstraint arrayType)
    {
        if (!ManagedArrayType.IsSingleDimensional(arrayType) || !ManagedArrayType.TryElement(arrayType, out var parsed))
        {
            return null;
        }

        var element = ArrayAddressing.RefineValueElement(parsed, lookup, context);
        return element is TypeConstraint.ManagedValue { Type: var key }
            && ArrayAddressing.TryElementStride(element, lookup, context, out var stride, PointerBytes) && stride > 0
                ? (key, stride)
                : null;
    }

    /// <summary>种类未知、宽度正好是值类型 <paramref name="key"/> 的大小：整颗读写。</summary>
    private bool WholeWidth(TypeKey key) => AccessBytes > 0 && ValueSize(key) == AccessBytes;

    /// <summary>种类未知、宽度已知且比值类型 <paramref name="key"/> 窄：不是整颗读写。</summary>
    private bool NarrowerThan(TypeKey key) => AccessBytes > 0 && ValueSize(key) is { } size && AccessBytes < size;

    /// <summary>按宽度往里走到的叶子：宽度对不上（一次读压在几个字段上）就不是字段访问。</summary>
    private SemanticExpression? LeafOfWidth(SemanticExpression? leaf, ref string? failure)
    {
        if (leaf is null || SlotBytes(leaf.Type) == AccessBytes)
        {
            return leaf;
        }

        failure = "access-width";
        return null;
    }

    /// <summary>槽的字节宽度（标量按位宽、引用 8、值类型按布局）；不知道为 null。</summary>
    public int? SlotWidth(TypeConstraint type) => SlotBytes(type);

    private int? SlotBytes(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: > 0 and var width } => Math.Max(1, width / 8),
        TypeConstraint.Enum { Underlying.Width: > 0 and var width } => Math.Max(1, width / 8),
        TypeConstraint.Float { Width: var width } => width / 8,
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.FunctionPointer => PointerBytes,
        TypeConstraint.ManagedValue { Type: var key } => ValueSize(key),
        _ => null
    };

    /// <summary>按指令宽度（<see cref="AccessBytes"/>）这次访问越过了叶子 <paramref name="leaf"/>（标量或 ≤8B 访存覆盖多个窄值类型如 <c>Nullable&lt;bool&gt;</c>），越过的字节上有 <paramref name="owner"/> 的别的字段或已越出值类型容器边界（落入下一数组元素 / 外层相邻字段）。</summary>
    private bool SpillsPastLeaf(TypeKey owner, long offset, TypeConstraint leaf)
    {
        if (!ExactWidth
            || AccessBytes <= 0
            || (leaf is TypeConstraint.ManagedValue && Aggregate)
            || SlotBytes(leaf) is not { } bytes
            || bytes >= AccessBytes)
        {
            return false;
        }

        // 值类型容器（数组元素或嵌套结构体字段）上，若访存末端越过整个值类型体积，说明该宽读写跨入了下一个数组元素或外层相邻字段
        // （如 `str q0` 同时写 `array[7].z` 与 `array[8]`）：绝不能坍缩成单字段读写。
        if (IsValueOwner(owner) && ValueSize(owner) is { } ownerSize && offset + AccessBytes > ownerSize)
        {
            return true;
        }

        for (var at = offset + bytes; at < offset + AccessBytes; at++)
        {
            if (lookup.FindInstanceField(owner, at, context) is not null)
            {
                return true;
            }
        }

        return false;
    }

    private bool FitsSlot(TypeConstraint slot, TypeConstraint access)
    {
        if (Aggregate)
        {
            return slot is TypeConstraint.ManagedValue { Type: var key } && ValueSize(key) is > 0 and <= 16;
        }

        // 窄访存指令（如 ldrb/strb AccessBytes=1、ldrh/strh AccessBytes=2）落在更宽的整数/枚举槽（如 4B int）上：
        // 仅读写低字节，绝不是整槽读写（读侧交由 ResolveFieldInterior 还原 (byte)x，写侧绝不静默扩宽成整槽覆盖）。
        if (AccessBytes > 0
            && slot is TypeConstraint.Integer or TypeConstraint.Enum
            && SlotBytes(slot) is { } slotBytes
            && AccessBytes < slotBytes)
        {
            return false;
        }

        return AccessPathTyping.Fits(slot, access, PointerBytes);
    }

    /// <summary>值类型 <paramref name="owner"/> 的值 <paramref name="receiver"/> 上偏移处的字段（可嵌套）。</summary>
    public SemanticExpression? ResolveValueField(
        SemanticExpression receiver,
        TypeKey owner,
        long offset,
        TypeConstraint access,
        EvidenceSet evidence) =>
        ResolveField(receiver, owner, offset, access, evidence, 1, out _);

    /// <summary>
    /// 一次读比 byte[] 的元素宽：clang 把 <c>b[i] | b[i + 1] &lt;&lt; 8</c> 并成 <c>ldrh</c>（小端）。逐元素拼回去，收成 <c>b[i]</c> 就把高字节丢了。
    /// 仅限无符号 <c>byte[]</c>：有符号 <c>sbyte[]</c> 直接按位或会触发符号扩展，污染全部高位字节。
    /// </summary>
    public SemanticExpression? ResolveMergedBytes(LinearAddress address, int width, TypeConstraint type, EvidenceSet evidence)
    {
        var view = new TypeConstraint.Integer(8, Signedness.Unsigned, evidence);
        var shift = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        var bitWidth = width * 8;
        var unsignedAccum = new TypeConstraint.Integer(Math.Max(32, bitWidth), Signedness.Unsigned, evidence);
        var resultType = type is TypeConstraint.Integer { Width: > 0 }
            ? type
            : new TypeConstraint.Integer(bitWidth, Signedness.Unsigned, evidence);
        var needsUnsignedCast = width >= 4
            && (width == 8 || resultType is TypeConstraint.Integer { Width: >= 64 } or TypeConstraint.Integer { Signedness: Signedness.Unsigned });
        SemanticExpression? merged = null;
        for (var at = 0; at < width; at++)
        {
            if (Resolve(address with { Offset = unchecked(address.Offset + at) }, view, evidence, out _)
                is not SemanticExpression.ArrayElement { Type: TypeConstraint.Integer { Width: 8, Signedness: Signedness.Unsigned } } element)
            {
                return null;
            }

            // 在 32/64 位拼字节时避免在有符号 int 中左移 24 位触发第 31 位符号扩展污染高位。
            SemanticExpression piece = width == 8
                ? new SemanticExpression.Unary("cast", element, new TypeConstraint.Integer(64, Signedness.Unsigned, evidence), evidence)
                : needsUnsignedCast
                    ? new SemanticExpression.Unary("cast", element, new TypeConstraint.Integer(32, Signedness.Unsigned, evidence), evidence)
                    : element;
            if (at > 0)
            {
                piece = new SemanticExpression.Binary("<<", piece, new SemanticExpression.Constant((long)(at * 8), shift, evidence), unsignedAccum, evidence);
            }

            merged = merged is null ? piece : new SemanticExpression.Binary("|", merged, piece, unsignedAccum, evidence);
        }

        if (merged is null)
        {
            return null;
        }

        // 有符号窄读（ldrsh / ldrsw）需先转成对应宽度的有符号类型以保留符号扩展语义。
        if (type is TypeConstraint.Integer { Signedness: Signedness.Signed } signedTarget)
        {
            if (bitWidth < 64)
            {
                var narrowSigned = new TypeConstraint.Integer(bitWidth, Signedness.Signed, evidence);
                merged = new SemanticExpression.Unary("cast", merged, narrowSigned, evidence);
                if (signedTarget.Width > bitWidth)
                {
                    merged = new SemanticExpression.Unary("cast", merged, signedTarget, evidence);
                }
            }
            else
            {
                merged = new SemanticExpression.Unary("cast", merged, signedTarget, evidence);
            }
        }
        else if (width == 8 && type is TypeConstraint.Integer { Signedness: Signedness.Unsigned })
        {
            // 已是 ulong
        }
        else if (bitWidth < 32 && resultType is TypeConstraint.Integer { Width: var targetWidth } && targetWidth == bitWidth)
        {
            merged = new SemanticExpression.Unary("cast", merged, resultType, evidence);
        }

        return merged;
    }

    /// <summary>
    /// 一次读比它落进的那个标量字段窄：clang 把 <c>(byte)m_Flags</c> 收窄成 <c>ldrb w8, [x0, #48]</c>，
    /// 把 <c>(m_Flags &amp; 0x18000000) != 0</c> 收窄成 <c>ldrb w8, [x0, #51]</c> 只测一个字节（Uri 的 m_Flags 在 48、8 字节）。
    /// AArch64 小端，读到的是字段从第 k 字节起的 width 字节：<c>(byte)((ulong)m_Flags &gt;&gt; 8k)</c>（k==0 时为 <c>(byte)m_Flags</c>），逐位相同。
    /// 只给读用（写要读改写，不在这里）；字段得是更宽的整数 / 枚举且整段读都在它里面，否则不认。
    /// </summary>
    public SemanticExpression? ResolveFieldInterior(LinearAddress address, int width, TypeConstraint loadType, EvidenceSet evidence)
    {
        if (width is not (1 or 2 or 4))
        {
            return null;
        }

        var saved = (AccessBytes, ExactWidth);
        ExactWidth = false;
        try
        {
            for (var back = 0; back < 8; back++)
            {
                // 起点在 back 字节之前、盖得住整段读且严格更宽的字段只能是 2 / 4 / 8 字节宽的整数或枚举：按那个宽度当整颗读去探，
                // 字段种类由解析自己核（宽度、种类合得上才给）。
                foreach (var bytes in (ReadOnlySpan<int>)[2, 4, 8])
                {
                    if (bytes <= width || back + width > bytes)
                    {
                        continue;
                    }

                    AccessBytes = bytes;
                    var probe = new TypeConstraint.Integer(bytes * 8, Signedness.Unknown, evidence);
                    var field = Resolve(address with { Offset = unchecked(address.Offset - back) }, probe, evidence, out _);
                    if (field is not (SemanticExpression.Field or SemanticExpression.ArrayElement)
                        || IntegralBytes(field.Type) != bytes)
                    {
                        continue;
                    }

                    SemanticExpression source = field;
                    if (back > 0)
                    {
                        var shift = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
                        source = new SemanticExpression.Binary(
                            ">>u",
                            field,
                            new SemanticExpression.Constant((long)(back * 8), shift, evidence),
                            new TypeConstraint.Integer(bytes * 8, Signedness.Unsigned, evidence),
                            evidence);
                    }

                    var signedness = loadType is TypeConstraint.Integer { Signedness: Signedness.Signed } ? Signedness.Signed : Signedness.Unsigned;
                    return new SemanticExpression.Unary(
                        "truncate",
                        source,
                        new TypeConstraint.Integer(width * 8, signedness, evidence),
                        evidence);
                }
            }

            return null;
        }
        finally
        {
            (AccessBytes, ExactWidth) = saved;
        }
    }

    /// <summary>整数 / 枚举字段的字节宽度（枚举也可能以值类型的形式出现，按 metadata 判是不是枚举）；别的为 0。</summary>
    private int IntegralBytes(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: var bits, IsCharacter: false } => bits / 8,
        TypeConstraint.Enum { Underlying.Width: var bits } => bits / 8,
        TypeConstraint.ManagedValue { Type: var key }
            when lookup is FactDbSemanticAdapters facts && facts.IsEnumValue(type) => lookup.UnboxedInstanceSize(key, context) ?? 0,
        _ => 0
    };

    /// <summary>左值是数组的 Length（只读）。</summary>
    public static bool IsArrayLength(SemanticExpression lvalue) =>
        lvalue is SemanticExpression.Field { Key.Name: "Length", Receiver.Type: var owner } && ManagedArrayType.IsArray(owner);

    /// <summary>左值是只读运行时结构成员（数组 Length、字符串 _stringLength、ReadOnlySpan 元素，或 GetLength/get_Name 等方法调用），不可作赋值目标。</summary>
    public static bool IsReadOnlyRuntimeMember(SemanticExpression lvalue) =>
        IsArrayLength(lvalue)
        || lvalue is SemanticExpression.Field { Key.Name: "_stringLength", Receiver.Type: TypeConstraint.ManagedReference { Type.FullName: "System.String" } }
        || lvalue is SemanticExpression.Call
        || IsReadOnlySpanElement(lvalue);

    private static bool IsReadOnlySpanElement(SemanticExpression expr)
    {
        var cur = expr;
        while (cur is SemanticExpression.Field { IsStatic: false, Receiver: { } r })
        {
            cur = r;
        }

        return cur is SemanticExpression.ArrayElement { Array.Type: TypeConstraint.ManagedValue { Type: var k } }
            && k.Namespace == "System"
            && (k.Name == "ReadOnlySpan`1" || k.Name.StartsWith("ReadOnlySpan<", StringComparison.Ordinal));
    }

    /// <summary>值类型存储 / byref / 值类型 this 在位移 0 处的整颗值解引用：不得向下钻取首字段。</summary>
    private bool IsWholeValueDeref(SemanticExpression baseValue, TypeKey valueKey, long offset, TypeConstraint access) =>
        offset == 0
        && baseValue is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.ArrayElement
        && access is TypeConstraint.ManagedValue { Type: { } readValueKey }
        && TypeKey.SameDefinition(readValueKey, valueKey)
        && (AccessBytes == 0 || ValueSize(valueKey) == AccessBytes);

    /// <summary>值类型未装箱体积；量不到为 null。</summary>
    public int? ValueSize(TypeKey key) => lookup.UnboxedInstanceSize(key, context);

    /// <summary>值类型 <paramref name="key"/> 有没有（顶层）字段压在字节 [<paramref name="start"/>, <paramref name="end"/>) 上；字段表量不到时当作有。</summary>
    public bool HasValueFieldWithin(TypeKey key, long start, long end) =>
        lookup.ValueTypeInstanceFields(key, context) is not { } fields
        || fields.Any(field => field.Offset < end && field.Offset + (SlotBytes(field.Type) ?? 1) > start);

    /// <summary>普通类（不是字符串、不是值类型）：字段偏移按对象布局。</summary>
    public bool IsPlainClass(TypeKey key) => key.FullName != "System.String" && lookup.IsValueType(key, context) is false;

    /// <summary>
    /// 类型形参 T 带类约束（DOTween 的 <c>SetUpdate&lt;T&gt;(this T t, …) where T : Tween</c>）：实参只能是那个类或它的派生，都是引用类型，
    /// 共享实现里 <c>t.active</c> 按约束类的布局编出来（字段按约束解见 <see cref="IInstanceFieldLookup.FindInstanceField"/>）。
    /// <c>where T : Enum</c> 的实参可以是枚举（值类型），不算。
    /// </summary>
    private bool ConstrainedToClass(TypeKey key) =>
        lookup.ConstraintClassOf(key) is { } constraint
        && constraint is not { Namespace: "System", Name: "Enum" }
        && IsPlainClass(constraint);

    /// <summary>
    /// 对象引用 <paramref name="key"/> 的字段按哪个类的布局排：普通类是它自己；带类约束的类型形参是约束类（见 <see cref="ConstrainedToClass"/>）。
    /// 宽写 / 宽读按字节切叶子时要的是这份布局，只认普通类就切不开 <c>t.loops = a.loops; t.loopType = a.loopType;</c> 那种一条 8 字节拷贝。
    /// </summary>
    public TypeKey? ObjectLayoutOwner(TypeKey key) =>
        IsPlainClass(key) ? key
        : ConstrainedToClass(key) ? lookup.ConstraintClassOf(key)
        : null;

    /// <summary>值类型：字段偏移按未装箱布局。</summary>
    public bool IsValueOwner(TypeKey key) => lookup.IsValueType(key, context) is true;

    /// <summary>值类型实例方法的 this（<c>Parameter.Index &lt; 0</c>，标成 <c>ref T</c>、T 是值类型）：指向未装箱的值。</summary>
    public bool IsValueThis(SemanticExpression expression, TypeKey key) =>
        expression is SemanticExpression.Parameter { Index: < 0 } && IsValueOwner(key);

    public SemanticExpression? Resolve(
        LinearAddress address,
        TypeConstraint access,
        EvidenceSet evidence,
        out string? failure)
    {
        failure = null;
        if (address.Base is not { } baseValue)
        {
            failure = address.Terms.Length == 0 ? "base-missing:constant" : "base-missing";
            return null;
        }

        // 来源引擎说基址是静态存储块：块内位移上是那个类的静态字段（值类型字段可以再往里）。
        if (Analysis.Origins.OriginScope.KindOf(baseValue) is { Runtime: Analysis.Origins.RuntimeKind.StaticStorage, Subject: { } holder })
        {
            if (address.Terms.Length != 0)
            {
                failure = "static-indexed";
                return null;
            }

            return ResolveStatic(holder, address.Offset, access, evidence, out failure);
        }

        // Il2CppArray.bounds[k].length（64 位 Il2CppArray.bounds@16，每维 16 字节，Unity 2020–6000 通用）：
        // 多维数组 bounds[k].length 就是 arr.GetLength(k)。
        if (!Aggregate && address.Terms.Length == 0 && TryResolveArrayBoundsLength(baseValue, address.Offset, access, evidence) is { } dimLength)
        {
            return dimLength;
        }

        // Il2CppClass.name / namespaze（typeof(T).Name / Namespace，偏移来自运行时画像，Unity 2020–6000 通用）。
        if (!Aggregate && address.Terms.Length == 0 && TryResolveClassReflection(baseValue, address.Offset, evidence) is { } reflected)
        {
            return reflected;
        }

        // 语义层静默/内联后的静态存储指针（如 async/iterator MoveNext 拷进宿主后脱离 SSA OriginScope）：
        // load(TypeInfo, static_fields) + offset 直接按静态布局解。
        if (address.Terms.Length == 0 && TrySemanticStaticStorageOwner(baseValue) is { } semanticStaticHolder)
        {
            return ResolveStatic(semanticStaticHolder, address.Offset, access, evidence, out failure);
        }

        // 运行时描述符基址（Il2CppClass* / call.unknown TLS 块 / 裸 NewObject TLS 块 / load(...)）：
        // 绝不落入托管实例字段布局分支（防止 metadata.type:T 被错解成 T 的实例字段）；只再尝试 ThreadStatic。
        if (address.RuntimeDescriptorOnly || PeelTypeInfo(baseValue) is not null)
        {
            if (address.Terms.Length == 0 && TryResolveThreadStatic(baseValue, address.Offset, access, evidence) is { } runtimeTls)
            {
                failure = null;
                return runtimeTls;
            }

            failure = "base:runtime-descriptor";
            return null;
        }

        // 防御陈旧使用点类型标注：若基址是单定义局部、其唯一定义已收成具体值类型字段，
        // 而使用点仍残留旧的宿主引用类型（如 ptr.add(off, owner) 改写成 owner.structField 后未同步使用点），
        // 以唯一定义的值类型为准，绝不把结构体内部偏移解成外层宿主的字段。
        if (baseValue is SemanticExpression.Local staleBase
            && baseValue.Type is TypeConstraint.ManagedReference
            && Definition?.Invoke(staleBase.Id) is SemanticExpression.Field { Type: TypeConstraint.ManagedValue definedValueType })
        {
            baseValue = staleBase with { Type = definedValueType };
        }

        SemanticExpression? resolved = null;
        switch (baseValue.Type)
        {
            case TypeConstraint.ManagedReference { Type: { } key } when ManagedArrayType.IsArray(baseValue.Type):
                resolved = ResolveArray(baseValue, key, address, access, evidence, out failure);
                break;
            case TypeConstraint.ManagedReference { Type: { } key }:
                if (address.Terms.Length != 0)
                {
                    failure = "object-indexed";
                    return null;
                }

                // Il2CppString._stringLength 紧跟 2 * PointerSize 对象头（64 位 16、32 位 8）。
                if (key.FullName == "System.String")
                {
                    if (!Aggregate && address.Offset == RuntimeStructureQueries.StringLengthOffsetFor(PointerBytes)
                        && access is TypeConstraint.Unknown or TypeConstraint.Integer { Width: 32 or 64 })
                    {
                        return new SemanticExpression.Field(
                            new FieldKey(key, "_stringLength"),
                            baseValue,
                            false,
                            new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                            evidence);
                    }

                    failure = "string-member";
                    return null;
                }

                // 值类型实例方法的 this：il2cpp 传的是指向未装箱值本身的 T*（没有对象头），降层却标成了 `ref T`。
                // 按值类型布局解；整颗解引用（位移 0、访问类型与宽度匹配 T 本身）直接返回 this，不能向下钻成首字段。
                // 别的「指向值类型的对象引用」才是装箱对象，照旧拒绝。
                if (IsValueThis(baseValue, key))
                {
                    return IsWholeValueDeref(baseValue, key, address.Offset, access)
                        ? baseValue
                        : ResolveField(baseValue, key, address.Offset, access, evidence, 0, out failure);
                }

                if (lookup.IsValueType(key, context) is not false && !ConstrainedToClass(key))
                {
                    failure = "object-kind";
                    break;
                }

                resolved = ResolveField(baseValue, key, address.Offset, access, evidence, 0, out failure);
                break;
            case TypeConstraint.ManagedByRef { Type: { } key }:
                if (address.Terms.Length != 0)
                {
                    failure = "byref-indexed";
                    return null;
                }

                if (lookup.IsValueType(key, context) is true)
                {
                    return IsWholeValueDeref(baseValue, key, address.Offset, access)
                        ? baseValue
                        : ResolveField(baseValue, key, address.Offset, access, evidence, 0, out failure);
                }

                // ref/out 指向**数组**：槽里是一格对象引用，`(*slot)->max_length`
                // 就是 C# 的 `arr.Length`（ref 参数在 C# 里自带解引用，写出来就是
                // `triangles.Length`）。被指类型按 ManagedReference 解——秩与元素
                // 都从名字后缀得到。数组头布局与静态位移同源，2020–6000 一致。
                if (ManagedArrayType.IsArray(key))
                {
                    var dereferenced = baseValue with
                    {
                        Type = new TypeConstraint.ManagedReference(key, baseValue.Type.Evidence)
                    };
                    return ResolveArray(dereferenced, key, address, access, evidence, out failure);
                }

                // ref/out 指向普通类或带类约束的泛型形参（如 `where TQueue : Queue<TValue>`）：
                // 位移 0 是槽本身的解引用；非零位移是经解引用后访问托管对象的实例字段（C# 里 ref 参数自带解引用）。
                if (address.Offset > 0 && (IsPlainClass(key) || ConstrainedToClass(key)))
                {
                    var dereferenced = baseValue with
                    {
                        Type = new TypeConstraint.ManagedReference(key, baseValue.Type.Evidence)
                    };
                    return ResolveField(dereferenced, key, address.Offset, access, evidence, 0, out failure);
                }

                failure = "byref-kind";
                return null;
            // 值类型左值的存储（帧变量恢复留下的槽局部、值类型字段、元素）：按它的布局解，没有下标项。
            // 但装在通用寄存器里的 ≤16 字节值类型（如 x0:x1 返回的 CustomBlendable / ArraySegment<T>）持有的是第 0 个字的值，
            // 绝不是 &struct；对它解引用是对第 0 个引用 / 指针字段解引用（位移 0 是该对象的 ->klass，不能吃成首字段本身）。
            // 注意：方法自身的 ref/out 值类型形参（ByRefParameterAccessFolding.IsByRef）类型栏也标成 ManagedValue，但寄存器里装的正是 &struct，不在此列。
            case TypeConstraint.ManagedValue { Type: { } valueKey }
                when !ManagedArrayType.IsArray(valueKey)
                && lookup.IsValueType(valueKey, context) is true:
                // ByReference<T> 在 CLR / IL2CPP 中永远是装在单个通用寄存器里的受控内部指针值（ref T），绝非栈上 &ByReference<T>：
                // 对它做地址偏移解引用是对目标元素 T 解引用（若来自 span._pointer 则是 span[index]），绝不可误解成读取 IntPtr _value 字段！
                if (ArrayAddressing.IsByReferenceType(valueKey))
                {
                    var derefByRefBase = DerefLocal(baseValue);
                    SemanticExpression? contiguousSpanOwner = derefByRefBase switch
                    {
                        SemanticExpression.Field { IsStatic: false, Key.Name: "_pointer", Receiver: { } fieldSpanOwner } => fieldSpanOwner,
                        SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part" or RegisterLanes.Load,
                            Arguments: [var laneSpanOwner, var laneZeroExpr]
                        } when SemanticConstants.TryInt64(laneZeroExpr, out var laneZero) && laneZero == 0 => laneSpanOwner,
                        _ => null
                    };
                    if (contiguousSpanOwner is not null
                        && TryExtractContiguousBufferElement(contiguousSpanOwner.Type, out var ownerElem))
                    {
                        return ResolveContiguousElementBuffer(contiguousSpanOwner, ownerElem, address, access, evidence, out failure);
                    }

                    if (TryExtractByReferenceElement(valueKey, out var byRefElem))
                    {
                        return ResolveByReferenceTarget(baseValue, valueKey, byRefElem, address, access, evidence, out failure);
                    }

                    failure = "byreference-open";
                    return null;
                }

                if ((Analysis.Origins.OriginScope.IsRegisterHeldValue(baseValue)
                        || baseValue is SemanticExpression.Parameter { Index: >= 0 } byValParam
                            && !ByRefParameterAccessFolding.IsByRef(byValParam)
                            && !FullySharedGenericAbi.LayoutVariesWithShared(valueKey, lookup, context))
                    && ValueSize(valueKey) is > 0 and <= 16)
                {
                    // AAPCS64 下按值装在两寄存器里的 Span<T> / ReadOnlySpan<T> / NativeArray<T> 第 0 个寄存器字正是连续元素缓冲区首址（无 32B 数组头）：
                    // 对其按线性地址访存即是 `span[index]`（或 `span[index].field`），绝不可下钻到 ByReference<T>._value 把 `x[0]` 静默错编成 `ToPointer(x)`！
                    if (TryExtractContiguousBufferElement(baseValue.Type, out var bufferElem))
                    {
                        return ResolveContiguousElementBuffer(baseValue, bufferElem, address, access, evidence, out failure);
                    }

                    if (LeadingPointerField(baseValue, valueKey, evidence) is { } leading)
                    {
                        return Resolve(address with { Base = leading }, access, evidence, out failure);
                    }

                    failure = "register-value-not-pointer";
                    return null;
                }

                if (address.Terms.Length != 0)
                {
                    if (TryResolveFixedBufferIndexed(baseValue, valueKey, address, access, evidence) is { } fixedValueIndexed)
                    {
                        return fixedValueIndexed;
                    }

                    failure = "value-indexed";
                    return null;
                }

                // 位移 0、访问类型与槽值类型相同且宽度未记或正好等于整颗体积：整颗值读写，不向下钻取首成员。
                if (IsWholeValueDeref(baseValue, valueKey, address.Offset, access))
                {
                    return baseValue;
                }

                return ResolveField(baseValue, valueKey, address.Offset, access, evidence, 0, out failure);
            // byref 形参指向数组时在语义层可能被记为 ManagedValue(T[])，与 ManagedByRef(T[]) 同样按数组头与元素布局解。
            case TypeConstraint.ManagedValue { Type: { } arrayValueKey }
                when ManagedArrayType.IsArray(arrayValueKey):
            {
                var dereferenced = baseValue with
                {
                    Type = new TypeConstraint.ManagedReference(arrayValueKey, baseValue.Type.Evidence)
                };
                return ResolveArray(dereferenced, arrayValueKey, address, access, evidence, out failure);
            }
            // ref/out 形参（类型栏保留为 ManagedValue(T)，靠 param.byref 证据标明按引用传入）指向普通类或带类约束的泛型形参
            // （如 `SerializeImplementation(ref TQueue value)` where `TQueue : Queue<TValue>`）：位移 > 0 时按托管对象实例字段解。
            case TypeConstraint.ManagedValue { Type: { } byRefClassKey }
                when address.Terms.Length == 0
                && address.Offset > 0
                && baseValue is SemanticExpression.Parameter byRefParam
                && ByRefParameterAccessFolding.IsByRef(byRefParam)
                && (IsPlainClass(byRefClassKey) || ConstrainedToClass(byRefClassKey)):
            {
                var dereferenced = baseValue with
                {
                    Type = new TypeConstraint.ManagedReference(byRefClassKey, baseValue.Type.Evidence)
                };
                return ResolveField(dereferenced, byRefClassKey, address.Offset, access, evidence, 0, out failure);
            }
            default:
                failure = "base-type";
                break;
        }

        if (resolved is not null)
        {
            return resolved;
        }

        // ThreadStatic 块（il2cpp_codegen_get_thread_static_data(klass)，vm/Field.cpp 2020–6000 通用）：
        // 只在常规对象/字段解析均未命中时按 TLS 布局尝试解析，绝不抢占普通托管对象的实例字段。
        if (address.Terms.Length == 0 && TryResolveThreadStatic(baseValue, address.Offset, access, evidence) is { } threadStatic)
        {
            failure = null;
            return threadStatic;
        }

        return null;
    }

    private SemanticExpression DerefLocal(SemanticExpression expression)
    {
        var current = expression;
        for (var depth = 0; depth < 8 && current is SemanticExpression.Local local && Definition?.Invoke(local.Id) is { } defined; depth++)
        {
            if (ReferenceEquals(defined, current))
            {
                break;
            }

            current = defined;
        }

        return current;
    }

    /// <summary>
    /// 多维数组的 <c>load(load(arr, bounds@16), k*16)</c> → <c>arr.GetLength(k)</c>、
    /// <c>load(load(arr, bounds@16), k*16 + 8)</c> → <c>arr.GetLowerBound(k)</c>（Il2CppArray.bounds，64 位 2020–6000 不变量）。
    /// 一维 szarray 的 bounds 为 NULL，只在维度合法且可证为多维数组（或 k ≥ 1）时解。
    /// 同样支持 clang 把 <c>&amp;bounds[k]</c> 写成 <c>load(bounds, k*16)</c> 再加 8 的二次解引用形式。
    /// </summary>
    private SemanticExpression? TryResolveArrayBoundsLength(
        SemanticExpression baseValue,
        long offset,
        TypeConstraint access,
        EvidenceSet evidence)
    {
        var layout = ArrayLayout;
        var lowerBoundOffset = PointerBytes;
        if (offset < 0
            || offset > layout.BoundsStride * 32 + lowerBoundOffset
            || access is not (TypeConstraint.Unknown or TypeConstraint.Integer { Width: 32 or 64 }))
        {
            return null;
        }

        var effectiveOffset = offset;
        var deref = DerefLocal(baseValue);
        // 自底向上改写时，clang 把 &bounds[k] 写成 load(bounds, k*BoundsStride) 可能已被内层先收成 arr.GetLength(k)；
        // 外层对它 +PointerBytes 解引用正是同一维的 lower_bound（GetLowerBound(k)）。
        if (offset == lowerBoundOffset
            && deref is SemanticExpression.Call
            {
                DisplayName: "GetLength",
                Receiver: { } lenArray,
                Arguments: [var dimExpr]
            }
            && AccessPathFacts.TryInteger(dimExpr, out var dim)
            && dim is >= 0 and < 32)
        {
            var arraySys = new TypeKey(CoreLibAssembly(), "System", "Array");
            var i32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
            return new SemanticExpression.Call(
                new MethodKey(arraySys, "GetLowerBound"),
                "GetLowerBound",
                lenArray,
                [new SemanticExpression.Constant((int)dim, i32, evidence)],
                CallDispatch.Direct,
                i32,
                evidence);
        }

        if (!TryBoundsPointerLoad(deref, out var array))
        {
            // load(load(bounds, k*BoundsStride), lowerBoundOffset) → bounds[k].lower_bound（GetLowerBound(k)）。
            if (deref is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments: [var entryBase, var entryDisp, ..]
                }
                && AccessPathFacts.TryInteger(entryDisp, out var entryOffset)
                && entryOffset >= 0
                && entryOffset % layout.BoundsStride == 0
                && entryOffset <= layout.BoundsStride * 32
                && TryBoundsPointerLoad(DerefLocal(entryBase), out array)
                && entryOffset + offset <= layout.BoundsStride * 32 + lowerBoundOffset)
            {
                effectiveOffset = entryOffset + offset;
            }
            else
            {
                return null;
            }
        }

        var remainder = effectiveOffset % layout.BoundsStride;
        string? methodName = remainder == 0
            ? "GetLength"
            : remainder == lowerBoundOffset
                ? "GetLowerBound"
                : null;
        if (methodName is null)
        {
            return null;
        }

        var derefArray = DerefLocal(array);
        var rank = Math.Max(ManagedArrayType.RankOf(array.Type), ManagedArrayType.RankOf(derefArray.Type));
        if (rank < 2 && ArrayRankWitnesses?.Invoke() is { Count: > 0 } witnesses)
        {
            if (array is SemanticExpression.Local arrayLocal && witnesses.TryGetValue(arrayLocal.Id, out var w1))
            {
                rank = Math.Max(rank, w1);
            }

            if (derefArray is SemanticExpression.Local innerLocal && witnesses.TryGetValue(innerLocal.Id, out var w2))
            {
                rank = Math.Max(rank, w2);
            }
        }

        var dimension = (int)(effectiveOffset / layout.BoundsStride);
        var isArray = ManagedArrayType.IsArray(array.Type) || ManagedArrayType.IsArray(derefArray.Type);
        if (rank < 2 && !(isArray && dimension >= 1))
        {
            return null;
        }

        if (dimension >= 32)
        {
            return null;
        }

        var systemArray = new TypeKey(CoreLibAssembly(), "System", "Array");
        var int32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        return new SemanticExpression.Call(
            new MethodKey(systemArray, methodName),
            methodName,
            array,
            [new SemanticExpression.Constant(dimension, int32, evidence)],
            CallDispatch.Direct,
            int32,
            evidence);
    }

    private bool TryBoundsPointerLoad(SemanticExpression candidate, out SemanticExpression array)
    {
        array = null!;
        var boundsOff = ArrayLayout.BoundsOffset;
        if (candidate is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [var owner, var disp, ..]
            }
            || !AccessPathFacts.TryInteger(disp, out var boundsOffset)
            || boundsOffset != boundsOff)
        {
            return false;
        }

        // 防止把 load(load(arr, boundsOff), boundsOff)（bounds[1]）误当成再取一次 bounds。
        if (DerefLocal(owner) is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [_, var innerDisp, ..]
            }
            && AccessPathFacts.TryInteger(innerDisp, out var innerOffset)
            && innerOffset == boundsOff)
        {
            return false;
        }

        array = owner;
        return true;
    }

    /// <summary><c>klass-&gt;name</c> / <c>klass-&gt;namespaze</c> → <c>typeof(T).Name</c> / <c>typeof(T).Namespace</c>。</summary>
    private SemanticExpression? TryResolveClassReflection(
        SemanticExpression baseValue,
        long offset,
        EvidenceSet evidence)
    {
        if (lookup is not IStaticFieldLookup staticLookup)
        {
            return null;
        }

        string? accessor = null;
        if (offset == staticLookup.ClassNameDisplacement)
        {
            accessor = "get_Name";
        }
        else if (offset == staticLookup.ClassNamespaceDisplacement)
        {
            accessor = "get_Namespace";
        }

        if (accessor is null)
        {
            return null;
        }

        var peeled = PeelTypeInfo(baseValue);
        if (peeled is null)
        {
            return null;
        }

        // 若基址局部已被标注为某个具体非 System.Type 宿主类型且该宿主在该偏移声明了 [ThreadStatic] 字段，
        // 绝不能将 TLS 块上的字段读静默错解为 Il2CppClass.name / namespaze（typeof(T).Name / Namespace）。
        if (TypeInfoFromExpression(peeled) is { } ownerType
            && baseValue.Type is TypeConstraint.ManagedReference { Type: { } baseRefType }
            && !(baseRefType.Namespace == "System" && baseRefType.Name is "Type" or "RuntimeType")
            && staticLookup.FindThreadStaticField(ownerType, offset, context) is not null)
        {
            return null;
        }

        var coreLib = CoreLibAssembly();
        var systemType = new TypeKey(coreLib, "System", "Type");
        return new SemanticExpression.Call(
            new MethodKey(systemType, accessor),
            accessor,
            peeled,
            [],
            CallDispatch.Direct,
            new TypeConstraint.ManagedReference(new TypeKey(coreLib, "System", "String"), evidence),
            evidence);
    }

    /// <summary>剥开单实参或零位移的槽解引用，认出 <c>metadata.type:*</c> 或 <c>typeof:*</c>。</summary>
    private SemanticExpression? PeelTypeInfo(SemanticExpression expression)
    {
        var current = DerefLocal(expression);
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is SemanticExpression.RuntimeIntrinsic { Name: var name }
                && (name.StartsWith("metadata.type:", StringComparison.Ordinal)
                    || name.StartsWith("typeof:", StringComparison.Ordinal)))
            {
                return current;
            }

            if (current is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: { Length: >= 1 and <= 2 } args }
                && (args.Length == 1 || AccessPathFacts.TryInteger(args[1], out var zero) && zero == 0))
            {
                current = DerefLocal(args[0]);
                continue;
            }

            break;
        }

        return null;
    }

    /// <summary>语义层静态存储块指针（<c>load(metadata.type:T, static_fields)</c>）：不依赖 SSA OriginScope，状态机内联后同样有效。</summary>
    internal TypeKey? TrySemanticStaticStorageOwner(SemanticExpression baseValue)
    {
        if (lookup is not IStaticFieldLookup { StaticFieldsDisplacement: { } sfOff })
        {
            return null;
        }

        var deref = DerefLocal(baseValue);
        if (deref is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var ownerExpr, var disp, ..] }
            && AccessPathFacts.TryInteger(disp, out var displacement)
            && displacement == sfOff)
        {
            return TypeInfoFromExpression(PeelTypeInfo(ownerExpr) ?? DerefLocal(ownerExpr));
        }

        return null;
    }

    private static TypeKey? TypeInfoFromExpression(SemanticExpression expression)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: var name }
            && (name.StartsWith("metadata.type:", StringComparison.Ordinal)
                || name.StartsWith("typeof:", StringComparison.Ordinal)))
        {
            // 若表达式已携带具体目标类型（而非 typeof 语义下的 System.Type / System.RuntimeType / System.Object），保留完整泛型 TypeKey。
            var fromType = expression.Type switch
            {
                TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } key }
                    when !(key.Namespace == "System" && key.Name is "Type" or "RuntimeType" or "Object") => (TypeKey?)key,
                TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } key } => key,
                _ => null
            };
            if (fromType is not null)
            {
                return fromType;
            }

            // metadata.type:<assembly>:<Namespace.TypeName> 或 typeof:<assembly>:<Namespace.TypeName>：
            // 仅在尖括号深度为 0 处按 '.' 拆分命名空间，避免封闭泛型实参里的 '.'（如 Box`1<System.Int32>）损坏拆分。
            var prefixLen = name.StartsWith("metadata.type:", StringComparison.Ordinal) ? "metadata.type:".Length : "typeof:".Length;
            var payload = name[prefixLen..];
            var colon = payload.IndexOf(':');
            if (colon >= 0)
            {
                var assembly = payload[..colon];
                var full = payload[(colon + 1)..];
                if (TryParseQualifiedType(assembly, full) is { } parsed)
                {
                    return parsed;
                }
            }
        }

        return null;
    }

    private static TypeKey? TryParseQualifiedType(string assembly, string full)
    {
        if (string.IsNullOrEmpty(full))
        {
            return null;
        }

        var depth = 0;
        var lastTopDot = -1;
        var openAngle = -1;
        for (var i = 0; i < full.Length; i++)
        {
            var ch = full[i];
            if (ch == '<')
            {
                if (depth == 0 && openAngle < 0)
                {
                    openAngle = i;
                }

                depth++;
            }
            else if (ch == '>')
            {
                if (depth > 0)
                {
                    depth--;
                }
            }
            else if (ch == '.' && depth == 0)
            {
                lastTopDot = i;
            }
        }

        var head = openAngle > 0 && full[^1] == '>' ? full[..openAngle] : full;
        var dot = lastTopDot >= 0 && lastTopDot < head.Length ? lastTopDot : head.LastIndexOf('.');
        var ns = dot > 0 ? head[..dot] : string.Empty;
        var typeName = dot > 0 ? head[(dot + 1)..] : head;
        if (typeName.Length == 0)
        {
            return null;
        }

        if (openAngle <= 0 || full[^1] != '>')
        {
            return new TypeKey(assembly, ns, typeName);
        }

        var argsText = full[(openAngle + 1)..^1];
        var argsBuilder = ImmutableArray.CreateBuilder<TypeKey>();
        var start = 0;
        depth = 0;
        for (var i = 0; i <= argsText.Length; i++)
        {
            if (i < argsText.Length)
            {
                if (argsText[i] == '<') depth++;
                else if (argsText[i] == '>') depth--;
            }

            if (i == argsText.Length || (argsText[i] == ',' && depth == 0))
            {
                var part = argsText[start..i].Trim();
                if (part.Length > 0)
                {
                    var partColon = part.IndexOf(':');
                    var partAsm = partColon >= 0 ? part[..partColon] : string.Empty;
                    var partName = partColon >= 0 ? part[(partColon + 1)..] : part;
                    if (TryParseQualifiedType(partAsm, partName) is { } parsedArg)
                    {
                        argsBuilder.Add(parsedArg);
                    }
                }

                start = i + 1;
            }
        }

        return new TypeKey(assembly, ns, typeName, argsBuilder.ToImmutable());
    }

    /// <summary>
    /// ThreadStatic 块（<c>il2cpp_codegen_get_thread_static_data(klass)</c>，<c>vm/Field.cpp</c> 2020–6000）：
    /// 识别携带 TypeInfo 的 helper 调用结果（以及被误收成无参 <c>new T()</c> 的无对象头 TLS 块），按 TLS 位移表解析静态字段。
    /// 绝不把带构造实参的 <c>new Foo(x)</c> 或带非 TypeInfo 实参的普通 <c>call.unknown(a, b)</c> 误当成当前类的 TLS 块。
    /// </summary>
    private SemanticExpression? TryResolveThreadStatic(
        SemanticExpression baseValue,
        long offset,
        TypeConstraint access,
        EvidenceSet evidence)
    {
        if (lookup is not IStaticFieldLookup staticLookup || offset < 0)
        {
            return null;
        }

        var deref = DerefLocal(baseValue);
        TypeKey? tlsOwner = deref switch
        {
            SemanticExpression.NewObject
            {
                Arguments.IsDefaultOrEmpty: true,
                Members.IsDefaultOrEmpty: true,
                CollectionItems.IsDefaultOrEmpty: true
            } created => created.ObjectType,
            SemanticExpression.RuntimeIntrinsic
            {
                Operation: RuntimeOperation.ThreadStaticData
            } boundTls =>
                boundTls.Arguments.Select(arg => TypeInfoFromExpression(PeelTypeInfo(arg) ?? DerefLocal(arg))).FirstOrDefault(key => key is not null)
                    ?? (boundTls.Arguments.IsDefaultOrEmpty && context is { Name.Length: > 0 } ? context : null),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "call.indirect" or "object_new" or "il2cpp.thread_static_data",
                Operation: null or RuntimeOperation.ThreadStaticData
            } call =>
                call.Arguments.Select(arg => TypeInfoFromExpression(PeelTypeInfo(arg) ?? DerefLocal(arg))).FirstOrDefault(key => key is not null)
                    ?? (call.Arguments.IsDefaultOrEmpty && context is { Name.Length: > 0 } ? context : null),
            _ => null
        };
        if (tlsOwner is null || staticLookup.FindThreadStaticField(tlsOwner.Value, offset, context) is not { } field)
        {
            return null;
        }

        return field.Type is TypeConstraint.Unknown || FitsSlot(field.Type, access)
            ? new SemanticExpression.Field(field.Key, null, true, field.Type, evidence)
            : null;
    }

    /// <summary>
    /// 通用寄存器里 ≤16 字节值类型的第 0 个字若是一个托管引用 / 指针字段（允许沿偏移 0 钻过嵌套值类型），给出那条字段链。
    /// </summary>
    private SemanticExpression.Field? LeadingPointerField(SemanticExpression baseValue, TypeKey valueKey, EvidenceSet evidence)
    {
        var current = baseValue;
        var owner = valueKey;
        for (var depth = 0; depth < 4; depth++)
        {
            if (lookup.FindInstanceField(owner, 0, context) is not { } field)
            {
                return null;
            }

            var member = new SemanticExpression.Field(field.Key, current, false, field.Type, evidence);
            switch (field.Type)
            {
                case TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer:
                    return member;
                case TypeConstraint.ManagedValue { Type: { } inner } when lookup.IsValueType(inner, context) is true:
                    current = member;
                    owner = inner;
                    continue;
                default:
                    return null;
            }
        }

        return null;
    }

    /// <summary>
    /// 静态存储块里位移 <paramref name="offset"/> 上的访问：正好是一个静态字段且宽度 / 种类对得上，就是那个字段；
    /// 落在值类型静态字段内部（或只访问它的一段）时按它的布局往里解。位移上没有字段、访问跨出字段的不解。
    /// </summary>
    private SemanticExpression? ResolveStatic(TypeKey holder, long offset, TypeConstraint access, EvidenceSet evidence, out string? failure)
    {
        failure = "static-field-missing";
        if (offset < 0 || lookup is not (IRuntimeStructureFacts or IStaticFieldLookup))
        {
            return null;
        }

        var runtime = lookup as IRuntimeStructureFacts;
        var staticLookup = lookup as IStaticFieldLookup;

        // 优先经 CompleteStaticFields 直接查包含 offset 的静态字段（无 4096 字节上限，支持超大静态结构体/定长缓冲）。
        InstanceFieldBinding? foundBinding = null;
        long foundStart = -1;
        if (staticLookup?.CompleteStaticFields(holder) is { Length: > 0 } allStatic)
        {
            foreach (var sf in allStatic)
            {
                if (sf.Offset <= offset && sf.Offset > foundStart)
                {
                    foundStart = sf.Offset;
                    foundBinding = new InstanceFieldBinding(sf.Key, sf.Type);
                }
            }
        }
        else
        {
            for (var start = offset; start >= 0; start--)
            {
                var candidate = runtime?.StaticFieldAt(holder, start, context ?? holder)
                    ?? staticLookup?.FindStaticField(holder, start);
                if (candidate is not null)
                {
                    foundStart = start;
                    foundBinding = candidate;
                    break;
                }
            }
        }

        if (foundBinding is null)
        {
            return null;
        }

        var storage = new SemanticExpression.Field(foundBinding.Key, null, true, foundBinding.Type, evidence);
        if (foundStart == offset && FitsSlot(foundBinding.Type, access))
        {
            // 检查宽访存是否越过当前静态字段并覆及下一个相邻静态字段（如 ldr x 跨两个 4B static int 或 16B aggregate 跨 8B struct）。
            if (AccessBytes > 0
                && SlotBytes(foundBinding.Type) is { } staticBytes
                && staticBytes < AccessBytes)
            {
                for (var at = foundStart + staticBytes; at < foundStart + AccessBytes; at++)
                {
                    if ((runtime?.StaticFieldAt(holder, at, context ?? holder) ?? staticLookup?.FindStaticField(holder, at)) is not null)
                    {
                        failure = "wider-than-static-field";
                        return null;
                    }
                }
            }

            failure = null;
            return storage;
        }

        return foundBinding.Type is TypeConstraint.ManagedValue { Type: var valueKey } && lookup.IsValueType(valueKey, context) is true
            ? ResolveField(storage, valueKey, offset - foundStart, access, evidence, 1, out failure)
            : null;
    }

    private SemanticExpression? ResolveArray(
        SemanticExpression array,
        TypeKey arrayKey,
        LinearAddress address,
        TypeConstraint access,
        EvidenceSet evidence,
        out string? failure)
    {
        failure = null;
        var layout = ArrayLayout;
        // Il2CppArray.max_length 在 LengthOffset（64 位 24、32 位 12）：读它就是 C# 的 Length。
        // clang 向量化转浮点前常直接 `ld1 {v0.s}[k], [arr + 24]` / `ldr s0, [arr, #24]` 再 `scvtf`，
        // 降层访问类型为 f32 / f64；位移 LengthOffset 永不为浮点字段，同样是 Length。
        if (!Aggregate && address.Terms.Length == 0 && address.Offset == layout.LengthOffset
            && access is TypeConstraint.Unknown
                or TypeConstraint.Integer { Width: 32 or 64 }
                or TypeConstraint.Float { Width: 32 or 64 })
        {
            return new SemanticExpression.Field(
                new FieldKey(arrayKey, "Length"),
                array,
                false,
                new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                evidence);
        }

        if (ManagedArrayType.RankOf(array.Type) is >= 2 and var rank)
        {
            return ResolveMultiDimensional(array, rank, address, access, evidence, out failure);
        }

        if (!ManagedArrayType.IsSingleDimensional(array.Type)
            || !ManagedArrayType.TryElement(array.Type, out var parsedElement))
        {
            failure = "array-element-unknown";
            return null;
        }

        var element = ArrayAddressing.RefineValueElement(parsedElement, lookup, context);
        if (!ArrayAddressing.TryElementStride(element, lookup, context, out var stride, PointerBytes) || stride <= 0)
        {
            failure = "array-element-unknown";
            return null;
        }

        // 下标拆成了几项（循环外算好的起点 k 加循环里的 i：`ldr x9, [arr + 32 + (k << 3), i, lsl #3]`）：
        // 每项都是元素宽的整数倍时，下标就是它们按倍数的和。
        if (address.Terms.Length > 1)
        {
            if (address.Terms.Any(term => term.Scale <= 0 || term.Scale % stride != 0))
            {
                failure = "array-multi-term";
                return null;
            }

            // 地址项可能混合 32 位起点和 64 位归纳变量。按每一项的位宽求和，不能只取左侧类型。
            var summed = Sum(address.Terms.Select(term => ((SemanticExpression?)term.Index, term.Scale / stride)), 0, evidence);
            address = address with { Terms = [new ScaledTerm(summed, stride)] };
        }

        if (address.Offset < long.MinValue + layout.VectorOffset)
        {
            failure = "array-offset-overflow";
            return null;
        }
        var relative = address.Offset - layout.VectorOffset;
        var whole = Math.DivRem(relative, stride, out var remainder);
        if (remainder < 0)
        {
            whole -= 1;
            remainder += stride;
        }

        SemanticExpression index;
        if (address.Terms.Length == 0)
        {
            if (whole < 0)
            {
                failure = "array-header";
                return null;
            }

            index = new SemanticExpression.Constant(
                whole,
                new TypeConstraint.Integer(whole <= int.MaxValue ? 32 : 64, Signedness.Signed, evidence),
                evidence);
        }
        else
        {
            var term = address.Terms[0];
            if (term.Scale != stride || whole == long.MinValue)
            {
                failure = "array-stride";
                return null;
            }

            // 负的平移写成减法（`i − 1`，不是 `i + -1`）。
            index = whole == 0
                ? term.Index
                : new SemanticExpression.Binary(
                    whole > 0 ? "+" : "-",
                    term.Index,
                    new SemanticExpression.Constant(Math.Abs(whole), term.Index.Type, evidence),
                    term.Index.Type,
                    evidence);
        }

        var item = new SemanticExpression.ArrayElement(array, index, element, evidence);
        // 一次比数组元素宽或跨出当前元素步长的读写（包括 Aggregate 读如 16B 读取 8B Vector2[]）：绝不是单元素 arr[i]。
        if (AccessBytes > 0
            && (((SlotBytes(element) ?? stride) is var elementBytes && AccessBytes > elementBytes)
                || remainder + AccessBytes > stride))
        {
            failure = "array-access-width";
            return null;
        }

        if (remainder == 0 && FitsSlot(element, access))
        {
            return item;
        }

        if (element is TypeConstraint.ManagedValue { Type: { } valueType }
            && (remainder != 0 || access is not TypeConstraint.Unknown))
        {
            return ResolveField(item, valueType, remainder, access, evidence, 1, out failure);
        }

        if (element is TypeConstraint.ManagedValue { Type: { } narrowed } && NarrowerThan(narrowed))
        {
            return LeafOfWidth(ResolveField(item, narrowed, 0, access, evidence, 1, out failure), ref failure);
        }

        if (element is TypeConstraint.ManagedValue { Type: { } entire } && remainder == 0 && WholeWidth(entire))
        {
            return item;
        }

        failure = remainder == 0 ? "array-access-type" : "array-interior";
        return null;
    }

    /// <summary>
    /// 通用多维矩形数组 <c>T[,]</c> / <c>T[,,]</c> / …（rank ≥ 2）：
    /// IL2CPP 2020–6000 行主序布局 <c>arr + VectorOffset + ((((i0·L1 + i1)·L2 + i2)…)·L_{r-1} + i_{r-1})·stride</c>，其中 <c>Lk = arr.GetLength(k)</c>。
    /// 按每项所乘维长度后缀集合 <c>{L_{d+1}, …, L_{r-1}}</c> 拆出各维下标（支持局部化的 <c>rowBase = i * L1</c>、负常偏移如 <c>arr[i, j - 1]</c> 及 3D+ <c>ExtraIndices</c>）。
    /// </summary>
    private SemanticExpression? ResolveMultiDimensional(
        SemanticExpression array,
        int rank,
        LinearAddress address,
        TypeConstraint access,
        EvidenceSet evidence,
        out string? failure)
    {
        failure = null;
        if (!ManagedArrayType.TryElement(array.Type, out var parsed))
        {
            failure = "array2d-element-unknown";
            return null;
        }

        // 数组类型名不带值类型性：ObscuredInt[,] 解出来是 ref ObscuredInt。按 metadata 改回值类型，步长才对。
        var element = ArrayAddressing.RefineValueElement(parsed, lookup, context);
        if (!ArrayAddressing.TryElementStride(element, lookup, context, out var stride, PointerBytes) || stride <= 0)
        {
            failure = "array2d-element-unknown";
            return null;
        }

        if (address.Offset < long.MinValue + ArrayLayout.VectorOffset)
        {
            failure = "array2d-offset-overflow";
            return null;
        }

        var relative = address.Offset - ArrayLayout.VectorOffset;
        // 欧几里得除法支持带负常偏移的下标（如 `arr[i, j - 1]` -> relative = -stride, whole = -1, within = 0）。
        var whole = Math.DivRem(relative, stride, out var within);
        if (within < 0)
        {
            whole -= 1;
            within += stride;
        }

        if ((address.Terms.Length == 0 && whole < 0) || (within != 0 && element is not TypeConstraint.ManagedValue))
        {
            failure = "array2d-offset";
            return null;
        }

        var dimTerms = new List<(SemanticExpression? Factor, long Count)>[rank];
        for (var d = 0; d < rank; d++)
        {
            dimTerms[d] = [];
        }

        var dims = new SemanticExpression[rank];
        try
        {
            foreach (var term in address.Terms)
            {
                if (term.Scale % stride != 0)
                {
                    failure = "array2d-stride";
                    return null;
                }

                var count = term.Scale / stride;
                if (!ClassifyMultiDimTerm(term.Index, count, array, rank, dimTerms, evidence, depth: 0))
                {
                    failure = "array2d-dim-factor";
                    return null;
                }
            }

            for (var d = 0; d < rank; d++)
            {
                var constant = d == rank - 1 ? whole : 0L;
                dims[d] = Sum(dimTerms[d], constant, evidence);
            }
        }
        catch (OverflowException)
        {
            failure = "array2d-offset-overflow";
            return null;
        }

        var extra = rank > 2 ? dims.Skip(2).ToImmutableArray() : ImmutableArray<SemanticExpression>.Empty;
        var item = new SemanticExpression.ArrayElement(array, dims[0], element, evidence, dims[1])
        {
            ExtraIndices = extra
        };
        if (AccessBytes > 0
            && (((SlotBytes(element) ?? stride) is var rectElementBytes && AccessBytes > rectElementBytes)
                || within + AccessBytes > stride))
        {
            failure = "array2d-access-width";
            return null;
        }

        if (within == 0 && FitsSlot(element, access))
        {
            return item;
        }

        // 值类型元素的字段（同一维数组那一支）：元素内位移 + 读宽解到字段上，解不出照旧报原因。
        if (element is TypeConstraint.ManagedValue { Type: { } valueType }
            && (within != 0 || access is not TypeConstraint.Unknown))
        {
            return ResolveField(item, valueType, within, access, evidence, 1, out failure);
        }

        if (element is TypeConstraint.ManagedValue { Type: { } narrowed } && NarrowerThan(narrowed))
        {
            return LeafOfWidth(ResolveField(item, narrowed, 0, access, evidence, 1, out failure), ref failure);
        }

        if (element is TypeConstraint.ManagedValue { Type: { } entire } && within == 0 && WholeWidth(entire))
        {
            return item;
        }

        failure = within == 0 ? "array2d-access-type" : "array2d-interior";
        return null;
    }

    private bool ClassifyMultiDimTerm(
        SemanticExpression expr,
        long count,
        SemanticExpression array,
        int rank,
        List<(SemanticExpression? Factor, long Count)>[] dimTerms,
        EvidenceSet evidence,
        int depth)
    {
        if (depth > 8)
        {
            return false;
        }

        var unwrapped = UnwrapIndexDefinition(expr);
        // 展开未分配的乘法和，例如 `((i * L1 + j) * L2)`（3D+ 常见霍纳形式）。
        if (unwrapped is SemanticExpression.Binary { Operator: "+" or "-" } sum)
        {
            var rightCount = sum.Operator == "-" ? checked(-count) : count;
            return ClassifyMultiDimTerm(sum.Left, count, array, rank, dimTerms, evidence, depth + 1)
                && ClassifyMultiDimTerm(sum.Right, rightCount, array, rank, dimTerms, evidence, depth + 1);
        }

        if (unwrapped is SemanticExpression.Binary { Operator: "*" } mul)
        {
            var left = UnwrapIndexDefinition(mul.Left);
            var right = UnwrapIndexDefinition(mul.Right);
            if (left is SemanticExpression.Binary { Operator: "+" or "-" } leftSum)
            {
                var rightCount = leftSum.Operator == "-" ? checked(-count) : count;
                var a = new SemanticExpression.Binary("*", leftSum.Left, mul.Right, mul.Type, evidence);
                var b = new SemanticExpression.Binary("*", leftSum.Right, mul.Right, mul.Type, evidence);
                return ClassifyMultiDimTerm(a, count, array, rank, dimTerms, evidence, depth + 1)
                    && ClassifyMultiDimTerm(b, rightCount, array, rank, dimTerms, evidence, depth + 1);
            }

            if (right is SemanticExpression.Binary { Operator: "+" or "-" } rightSum)
            {
                var rightCount = rightSum.Operator == "-" ? checked(-count) : count;
                var a = new SemanticExpression.Binary("*", mul.Left, rightSum.Left, mul.Type, evidence);
                var b = new SemanticExpression.Binary("*", mul.Left, rightSum.Right, mul.Type, evidence);
                return ClassifyMultiDimTerm(a, count, array, rank, dimTerms, evidence, depth + 1)
                    && ClassifyMultiDimTerm(b, rightCount, array, rank, dimTerms, evidence, depth + 1);
            }
        }

        // 扁平化乘法因子：挑出该数组的 GetLength(1..rank-1) 因子，核对其构成精确后缀 {d+1..rank-1}。
        var factors = new List<SemanticExpression>();
        FlattenProduct(unwrapped, factors, 0);
        var seenDims = new HashSet<int>();
        var remainder = new List<SemanticExpression>();
        var factorConst = 1L;
        foreach (var factor in factors)
        {
            if (TryDimensionLength(factor, array, rank, out var dim) && dim >= 1 && seenDims.Add(dim))
            {
                continue;
            }

            if (AccessPathFacts.TryInteger(factor, out var c))
            {
                factorConst = checked(factorConst * c);
                continue;
            }

            remainder.Add(factor);
        }

        // 确定该项归属维度 d：seenDims 必须是 {d+1, d+2, ..., rank-1}。
        var targetDim = rank - 1 - seenDims.Count;
        if (targetDim < 0)
        {
            return false;
        }

        for (var needed = targetDim + 1; needed < rank; needed++)
        {
            if (!seenDims.Contains(needed))
            {
                return false;
            }
        }

        SemanticExpression? combined = remainder.Count switch
        {
            0 => null,
            1 => remainder[0],
            _ => remainder.Aggregate((l, r) => new SemanticExpression.Binary("*", l, r, l.Type, evidence))
        };
        dimTerms[targetDim].Add((combined, checked(count * factorConst)));
        return true;
    }

    private SemanticExpression UnwrapIndexDefinition(SemanticExpression expression)
    {
        var current = expression;
        for (var i = 0; i < 4; i++)
        {
            if (current is SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" } widen)
            {
                current = widen.Operand;
                continue;
            }

            if (current is SemanticExpression.Local local
                && Definition?.Invoke(local.Id) is { } defined
                && !ReferenceEquals(defined, current)
                && (defined is SemanticExpression.Binary { Operator: "*" or "+" or "-" }
                    || defined is SemanticExpression.Call { DisplayName: "GetLength" }
                    || defined is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" }
                    || defined is SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" }))
            {
                current = defined;
                continue;
            }

            break;
        }

        return current;
    }

    private void FlattenProduct(SemanticExpression expression, List<SemanticExpression> factors, int depth)
    {
        if (depth > 8)
        {
            factors.Add(expression);
            return;
        }

        var unwrapped = UnwrapIndexDefinition(expression);
        if (unwrapped is SemanticExpression.Binary { Operator: "*" } product)
        {
            FlattenProduct(product.Left, factors, depth + 1);
            FlattenProduct(product.Right, factors, depth + 1);
            return;
        }

        factors.Add(expression);
    }

    private bool TryDimensionLength(SemanticExpression expression, SemanticExpression array, int rank, out int dimensionIndex)
    {
        dimensionIndex = -1;
        expression = UnwrapIndexDefinition(expression);

        if (expression is SemanticExpression.Call
            {
                DisplayName: "GetLength",
                Receiver: { } receiver,
                Arguments: [var dimension]
            }
            && AccessPathFacts.TryInteger(dimension, out var which)
            && which >= 0 && which < rank
            && AccessPathFacts.SameValue(receiver, array))
        {
            dimensionIndex = (int)which;
            return true;
        }

        // 同趟里 bounds[k].length 可能还未折成 GetLength(k)：load.unknown(load.unknown(arr, 16), k * 16) 是同一个量。
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [var boundsExpr, .. var rest]
            }
            && rest.Length <= 1)
        {
            var layout = ArrayLayout;
            var lengthOffset = rest.Length == 1 && AccessPathFacts.TryInteger(rest[0], out var off) ? off : 0L;
            if (lengthOffset >= 0
                && lengthOffset % layout.BoundsStride == 0
                && lengthOffset / layout.BoundsStride is var dim && dim < rank)
            {
                var bounds = boundsExpr is SemanticExpression.Local boundsLocal
                    && Definition?.Invoke(boundsLocal.Id) is { } boundsDef
                        ? boundsDef
                        : boundsExpr;
                if (bounds is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown" or "load.compound",
                        Arguments: [var owner, var boundsOffsetExpr]
                    }
                    && AccessPathFacts.TryInteger(boundsOffsetExpr, out var boundsOffset)
                    && boundsOffset == layout.BoundsOffset
                    && AccessPathFacts.SameValue(owner, array))
                {
                    dimensionIndex = (int)dim;
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>Σ factor·count + constant；factor 为 null 表示常数项 count。</summary>
    private static SemanticExpression Sum(
        IEnumerable<(SemanticExpression? Factor, long Count)> parts,
        long constant,
        EvidenceSet evidence)
    {
        var int32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        var int64 = new TypeConstraint.Integer(64, Signedness.Signed, evidence);
        static SemanticExpression IntConst(
            long value,
            TypeConstraint.Integer int32Type,
            TypeConstraint.Integer int64Type,
            EvidenceSet ev) =>
            value is >= int.MinValue and <= int.MaxValue
                ? new SemanticExpression.Constant(unchecked((int)value), int32Type, ev)
                : new SemanticExpression.Constant(value, int64Type, ev);

        SemanticExpression? total = null;
        foreach (var (factor, count) in parts)
        {
            if (factor is null)
            {
                constant = checked(constant + count);
                continue;
            }

            SemanticExpression part;
            if (count == 1)
            {
                part = factor;
            }
            else
            {
                var countExpr = IntConst(count, int32, int64, evidence);
                var partType = countExpr.Type is TypeConstraint.Integer { Width: 64 }
                    || factor.Type is TypeConstraint.Integer { Width: 64 }
                    ? int64
                    : int32;
                part = new SemanticExpression.Binary("*", factor, countExpr, partType, evidence);
            }

            if (total is null)
            {
                total = part;
            }
            else
            {
                var sumType = total.Type is TypeConstraint.Integer { Width: 64 }
                    || part.Type is TypeConstraint.Integer { Width: 64 }
                    ? int64
                    : int32;
                total = new SemanticExpression.Binary("+", total, part, sumType, evidence);
            }
        }

        if (total is null)
        {
            return IntConst(constant, int32, int64, evidence);
        }

        if (constant == 0)
        {
            return total;
        }

        var constExpr = IntConst(constant, int32, int64, evidence);
        var finalType = total.Type is TypeConstraint.Integer { Width: 64 }
            || constExpr.Type is TypeConstraint.Integer { Width: 64 }
            ? int64
            : int32;
        return new SemanticExpression.Binary("+", total, constExpr, finalType, evidence);
    }

    /// <summary>值类型 <paramref name="owner"/> 里字段 <paramref name="name"/> 的起点（未装箱坐标）；找不到为 null。</summary>
    public long? OffsetOf(TypeKey owner, FieldKey field) =>
        (!IsValueOwner(owner)
            ? (lookup.InstanceFieldOffset(owner, field, context) ?? lookup.InstanceFieldOffset(field))
            : null)
        ?? OffsetOf(owner, field.Name);

    public long? OffsetOf(TypeKey owner, string name)
    {
        if (!IsValueOwner(owner)
            && lookup.InstanceFieldOffset(owner, new FieldKey(owner, name), context) is { } objectOffset)
        {
            return objectOffset;
        }

        if (lookup.UnboxedInstanceSize(owner, context) is not { } size)
        {
            return null;
        }

        for (long offset = 0; offset < size; offset++)
        {
            if (lookup.FindInstanceField(owner, offset, context) is { } binding && binding.Key.Name == name)
            {
                return offset;
            }

            if (lookup.InstanceFieldsAt(owner, offset, context).Any(member => member.Key.Name == name))
            {
                return offset;
            }
        }

        return null;
    }

    /// <summary>
    /// 值类型 <paramref name="owner"/> 里字段 <paramref name="name"/> 占的字节：起点（未装箱坐标）与宽度。联合里叠在同一位移上的成员也找得到；
    /// 找不到、宽度说不清为 null。
    /// </summary>
    public (long Offset, int Width)? ExtentOf(TypeKey owner, string name)
    {
        if (lookup.UnboxedInstanceSize(owner, context) is not { } size)
        {
            return null;
        }

        for (long offset = 0; offset < size; offset++)
        {
            var binding = lookup.FindInstanceField(owner, offset, context) is { } sole && sole.Key.Name == name
                ? sole
                : lookup.InstanceFieldsAt(owner, offset, context).FirstOrDefault(member => member.Key.Name == name);
            if (binding is null)
            {
                continue;
            }

            var width = binding.Type switch
            {
                TypeConstraint.ManagedValue { Type: var inner } => lookup.UnboxedInstanceSize(inner, context),
                _ => JointSolver.UnifiedMemoryFacts.Width(binding.Type)
            };
            return width is > 0 ? (offset, width.Value) : null;
        }

        return null;
    }

    /// <summary>
    /// 恰好落在 <c>[start, start+width)</c> 里的字段（按布局顺序）。区间中途落在某个字段内部、或有字段跨出区间就返回 null；
    /// 区间超出结构体尾部的部分只能是填充。
    /// </summary>
    public List<InstanceFieldBinding>? FieldsInSpan(TypeKey owner, long start, int width)
    {
        if (lookup.UnboxedInstanceSize(owner, context) is not { } size)
        {
            return null;
        }

        var fields = new List<InstanceFieldBinding>();
        var end = start + width;
        for (var cursor = start; cursor < end && cursor < size;)
        {
            if (lookup.FindInstanceField(owner, cursor, context) is { } binding)
            {
                var fieldWidth = binding.Type switch
                {
                    TypeConstraint.ManagedValue { Type: var inner } => lookup.UnboxedInstanceSize(inner, context),
                    _ => JointSolver.UnifiedMemoryFacts.Width(binding.Type)
                };
                if (fieldWidth is not { } known || known <= 0 || cursor + known > end)
                {
                    return null;
                }

                fields.Add(binding);
                cursor += known;
                continue;
            }

            if (lookup.FindEnclosingValueField(owner, cursor, out _, context) is not null)
            {
                return null;
            }

            cursor++;
        }

        return fields.Count == 0 ? null : fields;
    }

    /// <summary>一段叶子：起点（<c>owner</c> 的坐标）、字节数、从 <c>owner</c> 走到它的字段链。</summary>
    public sealed record SpanPiece(long Offset, int Width, IReadOnlyList<InstanceFieldBinding> Path);

    /// <summary>
    /// <c>[start, start+width)</c> 里的叶子字段链（按布局顺序）：整颗落在区间里的字段原样给出；值类型字段只有一部分在区间里
    /// （跨出区间尾、或区间起点落在它内部）时下钻到它的字段。区间切进标量字段中间就返回 null；字段之间与尾部的空档只能是填充。
    /// </summary>
    public List<IReadOnlyList<InstanceFieldBinding>>? LeavesInSpan(TypeKey owner, long start, int width) =>
        PiecesInSpan(owner, start, width)?.Select(piece => piece.Path).ToList();

    /// <summary>找出类型 <paramref name="owner"/> 里覆盖偏移 <paramref name="offset"/> 的直接实例字段及其起止宽度。</summary>
    public (InstanceFieldBinding Field, long Start, int Width)? FindFieldCovering(TypeKey owner, long offset)
    {
        if (lookup.FindInstanceField(owner, offset, context) is { } direct)
        {
            var width = direct.Type is TypeConstraint.ManagedValue { Type: var inner }
                ? lookup.UnboxedInstanceSize(inner, context)
                : JointSolver.UnifiedMemoryFacts.Width(direct.Type);
            return width is > 0 ? (direct, offset, width.Value) : null;
        }

        if (lookup.FindEnclosingValueField(owner, offset, out var enclosingStart, context) is
            {
                Type: TypeConstraint.ManagedValue { Type: var enclosing }
            } enclosingField
            && lookup.UnboxedInstanceSize(enclosing, context) is > 0 and var enclosingWidth)
        {
            return (enclosingField, enclosingStart, enclosingWidth);
        }

        for (var probe = offset - 1; probe >= 0 && probe >= offset - 16; probe--)
        {
            if (lookup.FindInstanceField(owner, probe, context) is { } before)
            {
                var width = before.Type is TypeConstraint.ManagedValue { Type: var inner }
                    ? lookup.UnboxedInstanceSize(inner, context)
                    : JointSolver.UnifiedMemoryFacts.Width(before.Type);
                if (width is > 0 && probe + width.Value > offset)
                {
                    return (before, probe, width.Value);
                }

                break;
            }
        }

        return null;
    }

    /// <summary><c>[start, end)</c> 里没有任何字段（超出尾部的也算）：这几个字节只是填充。</summary>
    public bool IsPadding(TypeKey owner, long start, long end)
    {
        // 伸出值类型末尾的字节不是它的填充，是包着它的存储里后面的东西：`ldr s1, [this, #0x94]`（Vector2 sizeMin 的 y，Vector2 在 0x90、8 字节）
        // 之后 `stp q1, q0` 整个 q 寄存器溢出到栈上，按「y 后面 12 字节是 Vector2 的填充」就当成了从 y 起整块搬 16 字节，帧上切出 sizeMax、
        // 几个 bool（g9 MUI_Scroll.Clamp，静默错码；那 12 字节其实是 ldr s 清的零）。
        if (IsValueOwner(owner) && ValueSize(owner) is { } size && end > size)
        {
            return false;
        }

        for (var offset = start; offset < end; offset++)
        {
            if (lookup.FindInstanceField(owner, offset, context) is not null
                || lookup.InstanceFieldsAt(owner, offset, context).Count > 0
                || lookup.FindEnclosingValueField(owner, offset, out _, context) is not null)
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>值类型最后一个字段的尾（尾部填充不算）；说不清或出现递归环时是 <see cref="long.MaxValue"/>。</summary>
    public long UsedExtent(TypeKey owner) => UsedExtentCore(owner, [], 0);

    private long UsedExtentCore(TypeKey owner, HashSet<TypeKey> active, int depth)
    {
        if (depth > MaxNesting || !active.Add(owner))
        {
            return long.MaxValue;
        }

        try
        {
            if (lookup.UnboxedInstanceSize(owner, context) is not { } size || size <= 0)
            {
                return long.MaxValue;
            }

            for (var offset = size - 1L; offset >= 0; offset--)
            {
                if (lookup.FindInstanceField(owner, offset, context) is { } binding)
                {
                    var width = binding.Type switch
                    {
                        TypeConstraint.ManagedValue { Type: var inner } => UsedExtentCore(inner, active, depth + 1),
                        _ => JointSolver.UnifiedMemoryFacts.Width(binding.Type) ?? long.MaxValue
                    };
                    return width == long.MaxValue ? width : offset + width;
                }
            }

            return size;
        }
        finally
        {
            active.Remove(owner);
        }
    }

    /// <summary><see cref="LeavesInSpan"/> 带上每段的位置。</summary>
    public List<SpanPiece>? PiecesInSpan(TypeKey owner, long start, int width, int depth = 0)
    {
        if (depth > MaxNesting || width <= 0)
        {
            return null;
        }

        var knownSize = lookup.UnboxedInstanceSize(owner, context)
            ?? (lookup is IValueTypePartLookup hfaParts ? HomogeneousFloatSize(owner, hfaParts) : null);
        // 最小桩 lookup 对引用类未提供 instance_size 时，仍可沿精确声明的字段边界扫描区间，
        // 但严格不允许最后一个字段后出现超过对齐填充的未声明尾部。
        var unknownClassSize = knownSize is null && depth == 0 && lookup.IsValueType(owner, context) is not true;
        if (knownSize is null && !unknownClassSize)
        {
            return null;
        }

        var size = knownSize ?? (start + width);
        // 从值类型中间（start > 0）起笔却越过值类型末尾的宽写跨进了外层/下一元素，越出的字节绝不是填充。
        if (knownSize is { } valueLimit && start > 0 && start + width > valueLimit)
        {
            return null;
        }

        // 起点切在一个标量字段中间：那几个字节属于它，拆不开（之后每次都跳过整个字段，只有起点会切进去）。
        for (var probe = start - 1; probe >= 0 && probe >= start - 16; probe--)
        {
            if (lookup.FindInstanceField(owner, probe, context) is { } before)
            {
                if (before.Type is not TypeConstraint.ManagedValue
                    && JointSolver.UnifiedMemoryFacts.Width(before.Type) is { } beforeWidth
                    && probe + beforeWidth > start)
                {
                    return null;
                }

                break;
            }
        }

        var pieces = new List<SpanPiece>();
        var end = start + width;
        // 联合成员盖住的字节到哪里为止：这之前逐字节跳过的是成员的字节，不是填充。
        var unionEnd = start;
        var lastPieceEnd = start;
        for (var cursor = start; cursor < end && cursor < size;)
        {
            // 显式布局的联合在同一位移上有几个成员（Decimal 的 lo 与 8 字节的 ulomidLE，Color32 的 r 与 rgba），FindInstanceField 那里是歧义：
            // 这几个字节属于字段，不是填充，不能逐字节跳过去（以前 Nullable<decimal> 的 [16, 24) 只切出 mid，lo 那 4 字节就没搬）。
            // 取最窄的成员接着往后铺（lo 之后是 mid，r 之后是 g、b、a）；铺不满（成员盖住的字节里有一段没有字段）就说不清。
            var member = lookup.FindInstanceField(owner, cursor, context)
                ?? ((depth > 0 || lookup.IsValueType(owner, context) is true) && cursor >= 0 && cursor % 4 == 0 && lookup is IValueTypePartLookup layoutParts
                    && layoutParts.FindInstanceFieldByLayoutIndex(owner, (int)(cursor / 4), context) is { Type: TypeConstraint.Float { Width: 32 } } hfaMember
                        ? hfaMember
                        : null);
            if (member is null && lookup.InstanceFieldsAt(owner, cursor, context) is { Count: >= 1 } overlapping)
            {
                var widths = overlapping
                    .Select(field => (Field: field, Width: field.Type is TypeConstraint.ManagedValue { Type: var inner } ? lookup.UnboxedInstanceSize(inner, context) : JointSolver.UnifiedMemoryFacts.Width(field.Type)))
                    .Where(item => item.Width is > 0)
                    .ToList();
                if (widths.Count != overlapping.Count)
                {
                    return null;
                }

                unionEnd = Math.Max(unionEnd, cursor + widths.Max(item => item.Width!.Value));
                member = widths.Where(item => cursor + item.Width <= end).OrderBy(item => item.Width).Select(item => item.Field).FirstOrDefault();
                if (member is null)
                {
                    return null;
                }
            }

            if (member is { } binding)
            {
                var fieldWidth = binding.Type switch
                {
                    TypeConstraint.ManagedValue { Type: var inner } => lookup.UnboxedInstanceSize(inner, context)
                        ?? (lookup is IValueTypePartLookup nestedHfa ? HomogeneousFloatSize(inner, nestedHfa) : null),
                    _ => JointSolver.UnifiedMemoryFacts.Width(binding.Type)
                };
                if (fieldWidth is not { } known || known <= 0)
                {
                    return null;
                }

                // 只切掉尾部填充的值类型字段还是整颗（UsedExtent 不可用时返回 long.MaxValue，必须防加溢出）。
                if (cursor + known <= end
                    || binding.Type is TypeConstraint.ManagedValue { Type: var padded }
                        && UsedExtent(padded) is < long.MaxValue and var used
                        && cursor + used <= end)
                {
                    pieces.Add(new SpanPiece(cursor, known, [binding]));
                    cursor += known;
                    lastPieceEnd = cursor;
                    continue;
                }

                if (binding.Type is not TypeConstraint.ManagedValue { Type: { } nested }
                    || PiecesInSpan(nested, 0, (int)(end - cursor), depth + 1) is not { } partial)
                {
                    return null;
                }

                var at = cursor;
                pieces.AddRange(partial.Select(piece => new SpanPiece(at + piece.Offset, piece.Width, [binding, .. piece.Path])));
                cursor = end;
                lastPieceEnd = end;
                continue;
            }

            if (lookup.FindEnclosingValueField(owner, cursor, out var fieldStart, context) is
                { Type: TypeConstraint.ManagedValue { Type: { } enclosing } } container)
            {
                if (lookup.UnboxedInstanceSize(enclosing, context) is not { } enclosingSize
                    || enclosingSize <= 0
                    || PiecesInSpan(enclosing, cursor - fieldStart, (int)(Math.Min(end, fieldStart + enclosingSize) - cursor), depth + 1)
                        is not { } inner)
                {
                    return null;
                }

                pieces.AddRange(inner.Select(piece => new SpanPiece(fieldStart + piece.Offset, piece.Width, [container, .. piece.Path])));
                cursor = Math.Min(end, fieldStart + enclosingSize);
                lastPieceEnd = cursor;
                continue;
            }

            if (cursor < unionEnd)
            {
                return null;
            }

            cursor++;
        }

        if (pieces.Count == 0)
        {
            return null;
        }

        // 未给出类大小时，最后一个声明字段之后不能留有 ≥4 字节的未声明空洞（否则可能是未建模字段，如 ShadowMap +44 或 LongThenInt +736）。
        if (unknownClassSize && end - lastPieceEnd >= 4)
        {
            return null;
        }

        return pieces;
    }

    private int? HomogeneousFloatSize(TypeKey owner, IValueTypePartLookup parts)
    {
        var count = 0;
        while (count < 4 && parts.FindInstanceFieldByLayoutIndex(owner, count, context) is { Type: TypeConstraint.Float { Width: 32 } })
        {
            count++;
        }

        return count > 0 ? count * 4 : null;
    }

    /// <summary>类的静态存储区（<c>klass-&gt;static_fields</c>）在 [<paramref name="start"/>, <paramref name="start"/> + <paramref name="width"/>) 内的叶子字段。</summary>
    internal List<SpanPiece>? StaticPiecesInSpan(TypeKey owner, long start, int width)
    {
        if (width <= 0
            || start < 0
            || lookup is not IStaticFieldLookup statics
            || statics.CompleteStaticFields(owner) is not { IsDefaultOrEmpty: false } layout)
        {
            return null;
        }

        var end = start + width;
        var pieces = new List<SpanPiece>();
        foreach (var entry in layout)
        {
            var fieldWidth = entry.Type switch
            {
                TypeConstraint.ManagedValue { Type: var inner } => lookup.UnboxedInstanceSize(inner, context),
                _ => JointSolver.UnifiedMemoryFacts.Width(entry.Type)
            };
            if (fieldWidth is not (> 0 and var known))
            {
                if (entry.Offset < end)
                {
                    return null;
                }

                continue;
            }

            var fieldEnd = entry.Offset + known;
            if (fieldEnd <= start || entry.Offset >= end)
            {
                continue;
            }

            var binding = new InstanceFieldBinding(entry.Key, entry.Type);
            if (entry.Offset >= start && fieldEnd <= end)
            {
                pieces.Add(new SpanPiece(entry.Offset, known, [binding]));
                continue;
            }

            if (entry.Type is not TypeConstraint.ManagedValue { Type: var nested })
            {
                return null;
            }

            var innerStart = Math.Max(start, entry.Offset) - entry.Offset;
            var innerEnd = Math.Min(end, fieldEnd) - entry.Offset;
            if (PiecesInSpan(nested, innerStart, (int)(innerEnd - innerStart), depth: 1) is not { Count: > 0 } nestedPieces)
            {
                return null;
            }

            pieces.AddRange(nestedPieces.Select(piece => new SpanPiece(entry.Offset + piece.Offset, piece.Width, [binding, .. piece.Path])));
        }

        return pieces.Count == 0 ? null : [.. pieces.OrderBy(piece => piece.Offset)];
    }

    private SemanticExpression? ResolveField(
        SemanticExpression receiver,
        TypeKey owner,
        long offset,
        TypeConstraint access,
        EvidenceSet evidence,
        int nesting,
        out string? failure)
    {
        failure = null;
        if (nesting > MaxNesting)
        {
            failure = "nesting";
            return null;
        }

        // C# unsafe fixed 缓冲区（`<Field>e__FixedBuffer` 内嵌唯一实例字段 `FixedElementField`）：
        // 偏移 0、elemSize、2*elemSize ... 均是同一连续内联数组的元素，直接解为 `receiver[index]`。
        if (TryResolveFixedBufferElement(receiver, owner, offset, access, evidence) is { } fixedElement)
        {
            return fixedElement;
        }

        if (lookup.FindInstanceField(owner, offset, context) is { } binding)
        {
            var field = new SemanticExpression.Field(
                binding.Key,
                receiver,
                false,
                binding.Type,
                UnknownMemoryProof.ForField(
                    evidence,
                    receiver,
                    owner,
                    offset,
                    binding.Type,
                    lookup,
                    context,
                    AccessWidth(access),
                    binding.Key.Name));
            if (FitsSlot(binding.Type, access))
            {
                // 指令比这个字段宽、多出来的字节上还压着别的字段：这次访问搬的是好几个字段，不是这一个。
                // Guid 两寄存器里的第二个字是 _d…_k 八个字节，按访问种类收成 `_d` 就把另外七个丢了（写丢、读成一个字节再移位）。
                // 显式布局联合（如 Color32 的 r 与 rgba 同在偏移 0）里，更宽的重叠字段（rgba）本身就能完整盖住这次访问，优先改挑它。
                // 多出来的只是填充（高半没有字段的寄存器字）照旧是这个字段。
                if (SpillsPastLeaf(owner, offset, binding.Type))
                {
                    if (TryOverlappingField(receiver, owner, offset, access, evidence) is { } widerUnion)
                    {
                        return widerUnion;
                    }

                    failure = "wider-than-field";
                    return null;
                }

                return field;
            }

            // 访问落在值类型字段的起点、宽度只够它的首个成员：继续往里走。
            // 访问种类未知时分不清整颗还是首成员，不走。
            if (binding.Type is TypeConstraint.ManagedValue { Type: { } inner }
                && access is not TypeConstraint.Unknown)
            {
                // 枚举只有一个实例字段 value__（编译器生成）：整数访问读写的就是这颗枚举值本身，
                // 源码是 `x.Kind`，不是 `x.Kind.value__`。
                if (lookup.FindInstanceField(inner, 0, context) is { Key.Name: "value__", Type: var underlying }
                    && AccessPathTyping.Fits(underlying, access, PointerBytes))
                {
                    return field;
                }

                // 往里走只到首个成员；按指令宽度这次访问正好盖住整颗值类型字段时（8 字节寄存器字读 `{ int a; int b; }`）它就是整颗，
                // 收成首成员会把后面的成员丢掉。
                return ResolveField(field, inner, 0, access, evidence, nesting + 1, out failure)
                    ?? (ExactWidth && WholeWidth(inner) ? field : null);
            }

            // 种类未知但宽度比这个值类型字段窄：是它的首个叶子；正好一样宽：是整颗（一个 x 寄存器搬一颗 8 字节结构体）。
            if (binding.Type is TypeConstraint.ManagedValue { Type: { } narrowed } && NarrowerThan(narrowed))
            {
                return LeafOfWidth(ResolveField(field, narrowed, 0, access, evidence, nesting + 1, out failure), ref failure);
            }

            if (binding.Type is TypeConstraint.ManagedValue { Type: { } whole } && access is TypeConstraint.Unknown && WholeWidth(whole))
            {
                return field;
            }

            // 显式布局联合（ECMA-335 [StructLayout(LayoutKind.Explicit)]）：FindInstanceField 按顺序先返回了另一成员
            // （如 Color32 偏移 0 的 4 字节 rgba），但这次访问匹配同偏移的另一重叠成员（如 1 字节 r）。
            if (TryOverlappingField(receiver, owner, offset, access, evidence) is { } matchedUnion)
            {
                return matchedUnion;
            }

            failure = "field-access-type";
            return null;
        }

        if (lookup.FindEnclosingValueField(owner, offset, out var start, context) is { } enclosing
            && enclosing.Type is TypeConstraint.ManagedValue { Type: { } nested })
        {
            // 显式布局的联合里罩住这个位移的值类型成员不止一个（UIElements StyleValue：length 与 color 都从 8 起，位移 12 是 length.unit 也是 color.g）：
            // 按查询给的第一个往里钻，会把 4 字节浮点读解成整数枚举 length.unit 再转成 float（`new Color(sv.number, (int)sv.length.unit, …)`，值不对）。
            // 逐个往里钻，取叶子与这次访问种类合得上的那个；同一位置、种类合得上的成员位相同，取哪个读到的都是那几个字节。
            if (access is not TypeConstraint.Unknown
                && UnionEnclosers(owner, offset, enclosing) is { Count: > 0 } alternatives)
            {
                foreach (var (candidate, candidateStart, candidateType) in alternatives.Prepend((enclosing, start, nested)))
                {
                    var attempt = ResolveField(Outer(candidate, candidateStart), candidateType, offset - candidateStart, access, evidence, nesting + 1, out var attemptFailure);
                    if (attempt is not null && AccessPathTyping.Fits(attempt.Type, access, PointerBytes))
                    {
                        failure = attemptFailure;
                        return attempt;
                    }
                }
            }

            return ResolveField(Outer(enclosing, start), nested, offset - start, access, evidence, nesting + 1, out failure);
        }

        SemanticExpression.Field Outer(InstanceFieldBinding field, long fieldStart) =>
            new(
                field.Key,
                receiver,
                false,
                field.Type,
                UnknownMemoryProof.ForField(
                    evidence,
                    receiver,
                    owner,
                    fieldStart,
                    field.Type,
                    lookup,
                    context,
                    AccessWidth(access),
                    field.Key.Name));

        // 显式布局的联合：同一偏移上不止一个字段（Color32 的 rgba 与 r），按这次访问挑唯一种类合得上、宽度正好的那个。
        if (TryOverlappingField(receiver, owner, offset, access, evidence) is { } overlappingField)
        {
            return overlappingField;
        }

        failure = "field-missing";
        return null;
    }

    private SemanticExpression.Field? TryOverlappingField(
        SemanticExpression receiver,
        TypeKey owner,
        long offset,
        TypeConstraint access,
        EvidenceSet evidence,
        int nesting = 0)
    {
        if (lookup.InstanceFieldsAt(owner, offset, context) is not { Count: >= 2 } overlapping)
        {
            return null;
        }

        if (OverlappingMember(overlapping, access) is { } member)
        {
            return new SemanticExpression.Field(
                member.Key,
                receiver,
                false,
                member.Type,
                UnknownMemoryProof.ForField(
                    evidence,
                    receiver,
                    owner,
                    offset,
                    member.Type,
                    lookup,
                    context,
                    AccessWidth(access),
                    member.Key.Name));
        }

        // 显式布局的联合在起始偏移上存在多个重叠的值类型成员（如 UIElements StyleValue 偏移 8 处的 position/length/color/size），
        // 直接成员都比访问宽，但其中一个值类型成员的首叶子精确匹配访问类型（如 sv.position.keyword : BackgroundPositionKeyword）：
        // 向下钻一层，优先选精确同型叶子，其次选唯一类型相容的叶子。
        if (access is not TypeConstraint.Unknown && nesting < MaxNesting)
        {
            SemanticExpression.Field? exactMatch = null;
            var exactCount = 0;
            SemanticExpression.Field? fitMatch = null;
            var fitCount = 0;
            foreach (var candidate in overlapping)
            {
                if (candidate.Type is not TypeConstraint.ManagedValue { Type: { } nested })
                {
                    continue;
                }

                var outer = new SemanticExpression.Field(
                    candidate.Key,
                    receiver,
                    false,
                    candidate.Type,
                    UnknownMemoryProof.ForField(
                        evidence,
                        receiver,
                        owner,
                        offset,
                        candidate.Type,
                        lookup,
                        context,
                        AccessWidth(access),
                        candidate.Key.Name));
                var attempt = ResolveField(outer, nested, 0, access, evidence, nesting + 1, out _);
                if (attempt is not SemanticExpression.Field attemptField || !AccessPathTyping.Fits(attemptField.Type, access, PointerBytes))
                {
                    continue;
                }

                fitMatch = attemptField;
                fitCount++;
                if (IsSameConcreteType(attemptField.Type, access))
                {
                    exactMatch = attemptField;
                    exactCount++;
                }
            }

            if (exactCount == 1)
            {
                return exactMatch;
            }

            if (fitCount == 1)
            {
                return fitMatch;
            }
        }

        return null;
    }

    private static bool IsSameConcreteType(TypeConstraint left, TypeConstraint right) =>
        (left, right) switch
        {
            (TypeConstraint.ManagedValue a, TypeConstraint.ManagedValue b) => AccessPathFacts.SameType(a.Type, b.Type),
            (TypeConstraint.Enum a, TypeConstraint.Enum b) => AccessPathFacts.SameType(a.Type, b.Type),
            (TypeConstraint.Enum a, TypeConstraint.ManagedValue b) => AccessPathFacts.SameType(a.Type, b.Type),
            (TypeConstraint.ManagedValue a, TypeConstraint.Enum b) => AccessPathFacts.SameType(a.Type, b.Type),
            (TypeConstraint.Float a, TypeConstraint.Float b) => a.Width == b.Width,
            (TypeConstraint.Integer a, TypeConstraint.Integer b) => a.Width == b.Width && a.Signedness == b.Signedness && a.IsCharacter == b.IsCharacter,
            _ => false
        };

    /// <summary>除 <paramref name="first"/> 之外也罩住 <paramref name="offset"/> 的值类型字段（显式布局的联合）。字段表不完整时为空。</summary>
    private List<(InstanceFieldBinding Field, long Start, TypeKey Type)> UnionEnclosers(TypeKey owner, long offset, InstanceFieldBinding first)
    {
        var found = new List<(InstanceFieldBinding, long, TypeKey)>();
        if (lookup.CompleteUnboxedInstanceFields(owner, context) is not { } fields)
        {
            return found;
        }

        foreach (var (fieldStart, field) in fields)
        {
            if (FieldKey.TokenCompatibleEquals(field.Key, first.Key)
                || fieldStart > offset
                || field.Type is not TypeConstraint.ManagedValue { Type: { } type }
                || lookup.UnboxedInstanceSize(type, context) is not { } size
                || offset >= fieldStart + size)
            {
                continue;
            }

            found.Add((field, fieldStart, type));
        }

        return found;
    }

    /// <summary>重叠字段里唯一种类合得上、宽度等于这次访问的那个；多候选时优先唯一精确类型匹配（如 int 优先于 enum / uint）。</summary>
    private InstanceFieldBinding? OverlappingMember(IReadOnlyList<InstanceFieldBinding> fields, TypeConstraint access)
    {
        var width = AccessBytes > 0 ? AccessBytes : AccessWidth(access);
        if (width <= 0)
        {
            return null;
        }

        var fitting = fields.Where(field => FitsSlot(field.Type, access) && SlotBytes(field.Type) == width).ToList();
        if (fitting.Count == 1)
        {
            return fitting[0];
        }

        if (fitting.Count > 1 && access is not TypeConstraint.Unknown)
        {
            var exact = fitting.Where(field => IsSameConcreteType(field.Type, access)).ToList();
            if (exact.Count == 1)
            {
                return exact[0];
            }
        }

        return null;
    }

    private static bool IsFixedBufferTypeName(string name) =>
        name.Contains("e__FixedBuffer", StringComparison.Ordinal);

    private bool TryGetFixedBufferElement(TypeKey owner, out TypeConstraint elementType, out int elementSize, out int? totalSize)
    {
        elementType = null!;
        elementSize = 0;
        totalSize = null;
        if (!IsFixedBufferTypeName(owner.Name))
        {
            return false;
        }

        if (lookup.FindInstanceField(owner, 0, context) is not { Key.Name: "FixedElementField", Type: var elem }
            || SlotBytes(elem) is not (> 0 and var elemBytes))
        {
            return false;
        }

        elementType = elem;
        elementSize = elemBytes;
        totalSize = ValueSize(owner);
        return true;
    }

    private SemanticExpression? TryResolveFixedBufferElement(
        SemanticExpression receiver,
        TypeKey owner,
        long offset,
        TypeConstraint access,
        EvidenceSet evidence)
    {
        if (offset < 0
            || !TryGetFixedBufferElement(owner, out var elemType, out var elemSize, out var totalSize)
            || offset % elemSize != 0
            || (totalSize is > 0 && offset + elemSize > totalSize.Value)
            || !FitsSlot(elemType, access))
        {
            return null;
        }

        var index = (int)(offset / elemSize);
        var i32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        return new SemanticExpression.ArrayElement(
            receiver,
            new SemanticExpression.Constant(index, i32, evidence),
            elemType,
            evidence);
    }

    private SemanticExpression? TryResolveFixedBufferIndexed(
        SemanticExpression receiver,
        TypeKey owner,
        LinearAddress address,
        TypeConstraint access,
        EvidenceSet evidence)
    {
        if (address.Terms.Length == 0 || address.Offset < 0)
        {
            return null;
        }

        // 先检查 owner 自身就是 fixed buffer，或者 address.Offset 落在 owner 的某个 fixed buffer 字段起点/内部。
        SemanticExpression bufferExpr;
        TypeKey bufferType;
        long baseOffset;
        if (IsFixedBufferTypeName(owner.Name))
        {
            bufferExpr = receiver;
            bufferType = owner;
            baseOffset = address.Offset;
        }
        else if ((lookup.FindInstanceField(owner, address.Offset, context) is { Type: TypeConstraint.ManagedValue { Type: var directType } } direct
                && IsFixedBufferTypeName(directType.Name)))
        {
            bufferExpr = new SemanticExpression.Field(direct.Key, receiver, false, direct.Type, evidence);
            bufferType = directType;
            baseOffset = 0;
        }
        else if (lookup.FindEnclosingValueField(owner, address.Offset, out var fieldStart, context) is { Type: TypeConstraint.ManagedValue { Type: var encType } } enclosing
            && IsFixedBufferTypeName(encType.Name))
        {
            bufferExpr = new SemanticExpression.Field(enclosing.Key, receiver, false, enclosing.Type, evidence);
            bufferType = encType;
            baseOffset = address.Offset - fieldStart;
        }
        else
        {
            return null;
        }

        if (!TryGetFixedBufferElement(bufferType, out var elemType, out var elemSize, out var totalSize)
            || baseOffset < 0
            || baseOffset % elemSize != 0
            || (totalSize is > 0 && baseOffset >= totalSize.Value)
            || !FitsSlot(elemType, access)
            || !address.Terms.All(term => term.Scale % elemSize == 0))
        {
            return null;
        }

        var i32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        var i64 = new TypeConstraint.Integer(64, Signedness.Signed, evidence);
        static SemanticExpression IntConst(
            long value,
            TypeConstraint.Integer int32Type,
            TypeConstraint.Integer int64Type,
            EvidenceSet ev) =>
            value is >= int.MinValue and <= int.MaxValue
                ? new SemanticExpression.Constant(unchecked((int)value), int32Type, ev)
                : new SemanticExpression.Constant(value, int64Type, ev);

        SemanticExpression? indexExpr = null;
        foreach (var term in address.Terms)
        {
            var factor = term.Scale / elemSize;
            SemanticExpression piece;
            if (factor == 1)
            {
                piece = term.Index;
            }
            else
            {
                var factorConst = IntConst(factor, i32, i64, evidence);
                var pieceType = term.Index.Type is TypeConstraint.Integer { Width: 64 }
                    || factorConst.Type is TypeConstraint.Integer { Width: 64 }
                    ? i64
                    : i32;
                piece = new SemanticExpression.Binary("*", term.Index, factorConst, pieceType, evidence);
            }

            if (indexExpr is null)
            {
                indexExpr = piece;
            }
            else
            {
                var sumType = indexExpr.Type is TypeConstraint.Integer { Width: 64 }
                    || piece.Type is TypeConstraint.Integer { Width: 64 }
                    ? i64
                    : i32;
                indexExpr = new SemanticExpression.Binary("+", indexExpr, piece, sumType, evidence);
            }
        }

        if (baseOffset > 0 && indexExpr is not null)
        {
            var baseConst = IntConst(baseOffset / elemSize, i32, i64, evidence);
            var finalType = indexExpr.Type is TypeConstraint.Integer { Width: 64 }
                || baseConst.Type is TypeConstraint.Integer { Width: 64 }
                ? i64
                : i32;
            indexExpr = new SemanticExpression.Binary(
                "+",
                indexExpr,
                baseConst,
                finalType,
                evidence);
        }

        return indexExpr is null
            ? null
            : new SemanticExpression.ArrayElement(bufferExpr, indexExpr, elemType, evidence);
    }

    private static bool TryExtractContiguousBufferElement(TypeConstraint? containerType, out TypeKey elementKey)
    {
        elementKey = default;
        if (containerType is not TypeConstraint.ManagedValue { Type: var key })
        {
            return false;
        }

        var normalized = PrintedGenericTypeKeys.TryParse(key, out var parsed) ? parsed : key;
        if ((ArrayAddressing.IsSpanType(normalized) || ArrayAddressing.IsNativeArrayValue(new TypeConstraint.ManagedValue(normalized, EvidenceSet.Empty)))
            && normalized.Arguments is [var elem]
            && AbiTypeKeys.IsFullyBound(elem))
        {
            elementKey = elem;
            return true;
        }

        return false;
    }

    private static bool TryExtractByReferenceElement(TypeKey byRefKey, out TypeKey elementKey)
    {
        elementKey = default;
        var normalized = PrintedGenericTypeKeys.TryParse(byRefKey, out var parsed) ? parsed : byRefKey;
        if (ArrayAddressing.IsByReferenceType(normalized)
            && normalized.Arguments is [var elem]
            && AbiTypeKeys.IsFullyBound(elem))
        {
            elementKey = elem;
            return true;
        }

        return false;
    }

    private TypeConstraint ContiguousElementConstraint(TypeKey key, EvidenceSet evidence)
    {
        if (key.Namespace == "System")
        {
            switch (key.Name)
            {
                case "Byte": return new TypeConstraint.Integer(8, Signedness.Unsigned, evidence);
                case "SByte": return new TypeConstraint.Integer(8, Signedness.Signed, evidence);
                case "Int16": return new TypeConstraint.Integer(16, Signedness.Signed, evidence);
                case "UInt16": return new TypeConstraint.Integer(16, Signedness.Unsigned, evidence);
                case "Char": return new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, IsCharacter: true);
                case "Int32": return new TypeConstraint.Integer(32, Signedness.Signed, evidence);
                case "UInt32": return new TypeConstraint.Integer(32, Signedness.Unsigned, evidence);
                case "Int64": return new TypeConstraint.Integer(64, Signedness.Signed, evidence);
                case "UInt64": return new TypeConstraint.Integer(64, Signedness.Unsigned, evidence);
                case "Single": return new TypeConstraint.Float(32, evidence);
                case "Double": return new TypeConstraint.Float(64, evidence);
                case "Boolean": return new TypeConstraint.Integer(1, Signedness.Unsigned, evidence);
            }
        }

        return lookup.IsValueType(key, context) == false
            ? new TypeConstraint.ManagedReference(key, evidence)
            : new TypeConstraint.ManagedValue(key, evidence);
    }

    private SemanticExpression? ResolveContiguousElementBuffer(
        SemanticExpression container,
        TypeKey elementKey,
        LinearAddress address,
        TypeConstraint access,
        EvidenceSet evidence,
        out string? failure)
    {
        failure = null;
        var element = ArrayAddressing.RefineValueElement(ContiguousElementConstraint(elementKey, evidence), lookup, context);
        if (!ArrayAddressing.TryElementStride(element, lookup, context, out var stride, PointerBytes) || stride <= 0)
        {
            failure = "buffer-element-unknown";
            return null;
        }

        if (address.Terms.Length > 1)
        {
            if (address.Terms.Any(term => term.Scale <= 0 || term.Scale % stride != 0))
            {
                failure = "buffer-multi-term";
                return null;
            }

            var summed = Sum(address.Terms.Select(term => ((SemanticExpression?)term.Index, term.Scale / stride)), 0, evidence);
            address = address with { Terms = [new ScaledTerm(summed, stride)] };
        }

        var whole = Math.DivRem(address.Offset, stride, out var remainder);
        if (remainder < 0)
        {
            whole -= 1;
            remainder += stride;
        }

        SemanticExpression index;
        if (address.Terms.Length == 0)
        {
            if (whole < 0)
            {
                failure = "buffer-negative-index";
                return null;
            }

            index = new SemanticExpression.Constant(
                whole <= int.MaxValue ? (object)(int)whole : whole,
                new TypeConstraint.Integer(whole <= int.MaxValue ? 32 : 64, Signedness.Signed, evidence),
                evidence);
        }
        else
        {
            var term = address.Terms[0];
            if (term.Scale != stride || whole == long.MinValue)
            {
                failure = "buffer-stride";
                return null;
            }

            index = whole == 0
                ? term.Index
                : new SemanticExpression.Binary(
                    whole > 0 ? "+" : "-",
                    term.Index,
                    new SemanticExpression.Constant(Math.Abs(whole), term.Index.Type, evidence),
                    term.Index.Type,
                    evidence);
        }

        var item = new SemanticExpression.ArrayElement(container, index, element, evidence);
        if (AccessBytes > 0
            && (((SlotBytes(element) ?? stride) is var elementBytes && AccessBytes > elementBytes)
                || remainder + AccessBytes > stride))
        {
            failure = "buffer-access-width";
            return null;
        }

        if (remainder == 0 && FitsSlot(element, access))
        {
            return item;
        }

        if (element is TypeConstraint.ManagedValue { Type: { } valueType }
            && (remainder != 0 || access is not TypeConstraint.Unknown))
        {
            return ResolveField(item, valueType, remainder, access, evidence, 1, out failure);
        }

        if (element is TypeConstraint.ManagedValue { Type: { } narrowed } && NarrowerThan(narrowed))
        {
            return LeafOfWidth(ResolveField(item, narrowed, 0, access, evidence, 1, out failure), ref failure);
        }

        if (element is TypeConstraint.ManagedValue { Type: { } entire } && remainder == 0 && WholeWidth(entire))
        {
            return item;
        }

        failure = remainder == 0 ? "buffer-access-type" : "buffer-interior";
        return null;
    }

    private SemanticExpression? ResolveByReferenceTarget(
        SemanticExpression byRefExpr,
        TypeKey byRefKey,
        TypeKey elementKey,
        LinearAddress address,
        TypeConstraint access,
        EvidenceSet evidence,
        out string? failure)
    {
        failure = null;
        var element = ArrayAddressing.RefineValueElement(ContiguousElementConstraint(elementKey, evidence), lookup, context);
        if (!ArrayAddressing.TryElementStride(element, lookup, context, out var stride, PointerBytes) || stride <= 0)
        {
            failure = "byref-stride";
            return null;
        }

        var elemByRef = new TypeConstraint.ManagedByRef(elementKey, evidence);
        var valueField = new SemanticExpression.Field(new FieldKey(byRefKey, "Value"), byRefExpr, false, elemByRef, evidence);
        if (address.Terms.Length == 0 && address.Offset == 0)
        {
            if (FitsSlot(element, access))
            {
                return valueField with { Type = element };
            }

            if (element is TypeConstraint.ManagedValue { Type: { } vt })
            {
                return ResolveField(valueField, vt, 0, access, evidence, 1, out failure);
            }
        }

        failure = "byref-indexed";
        return null;
    }

    private int AccessWidth(TypeConstraint access) => access switch
    {
        TypeConstraint.Integer { Width: > 0 } integer => (integer.Width + 7) / 8,
        TypeConstraint.Float { Width: > 0 } real => (real.Width + 7) / 8,
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.FunctionPointer => PointerBytes,
        TypeConstraint.ManagedValue { Type: { } key } => lookup.UnboxedInstanceSize(key, context) ?? 0,
        TypeConstraint.Enum { Underlying.Width: > 0 } enumeration => (enumeration.Underlying.Width + 7) / 8,
        _ => 0
    };
}
