using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record SemanticParameterModel(
    int Index,
    string Name,
    TypeConstraint Type,
    SsaValueId? SourceValue,
    /// <summary>
    /// 该参数占用的全部入口寄存器对应的 SSA 值。标量参数只有一个（等于
    /// <see cref="SourceValue"/>）；struct/HFA 参数散在多个寄存器上（<c>Color</c> 占 v0-v3）。
    /// </summary>
    ImmutableArray<SsaValueId> ComponentValues = default);

public sealed record SemanticMethodModel(
    bool IsStatic,
    TypeConstraint ReturnType,
    ImmutableArray<SemanticParameterModel> Parameters,
    SsaValueId? ReceiverValue = null,
    /// <summary>
    /// il2cpp 每个托管方法最后那个隐藏的 <c>const MethodInfo* method</c>
    /// （libil2cpp codegen 调用约定）。不是 C# 形参，lowering 只把它绑成
    /// <c>runtime.methodinfo</c>，好让 <c>method-&gt;klass / rgctx_data</c> 有根。
    /// </summary>
    SsaValueId? RuntimeMethodValue = null,
    /// <summary>
    /// 完整泛型共享返回 <c>T</c> 时，紧挨 <c>MethodInfo*</c> 前面那个
    /// <c>void* il2cppRetVal</c>。不是 C# 形参，也不能标成 MethodInfo。
    /// </summary>
    SsaValueId? SharedGenericReturnValue = null,
    /// <summary>
    /// AAPCS64 大于 16 字节非 HFA 值类型返回的隐藏入口 <c>x8</c>。
    /// clang 随后把 <c>x8</c> 当草稿，<c>ret</c> 时寄存器里不再是这个指针。
    /// </summary>
    SsaValueId? StructureReturnValue = null,
    /// <summary>
    /// 整型实参寄存器被前面的实参占满时，隐藏的 <c>MethodInfo*</c> 落在入口栈上：相对入口 sp 的位移。
    /// 在寄存器里（<see cref="RuntimeMethodValue"/>）时为空。
    /// </summary>
    long? RuntimeMethodStackOffset = null,
    /// <summary>同上，完全共享的 <c>il2cppRetVal</c> 落在入口栈上时相对入口 sp 的位移。</summary>
    long? SharedGenericReturnStackOffset = null,
    /// <summary>该入口在二进制中是否为完全共享泛型（FGS）实例化体。</summary>
    bool IsFullySharedGeneric = false)
{
    /// <summary>
    /// 完全共享返回 T：结果写进调用方给的 <c>il2cppRetVal</c>（寄存器里或入口栈上都一样），<c>ret</c> 不交值。
    /// 只看寄存器那一种时，落在栈上的方法（LightLambda.Run7…Run15）把返回前那次 memcpy 留在 x0 里的目的地址当成了返回值。
    /// </summary>
    public bool ReturnsThroughSharedBuffer => SharedGenericReturnValue is not null || SharedGenericReturnStackOffset is not null;
}

public sealed record SemanticConstant(object? Value, TypeConstraint Type);

/// <summary>
/// lowering 只依赖此最小类型视图，不要求具体 TypeModel 实现。
/// </summary>
public interface ISemanticTypeModel
{
    SemanticMethodModel DescribeMethod(SsaMethod method);

    ProvenFact<SemanticConstant>? ResolveConstant(
        SsaMethod method,
        SsaValue value);
}

public enum MetadataUsageKind
{
    Type,
    Method,
    Field,
    StringLiteral,
    RuntimeGenericContext,
    Unknown
}

public sealed record MetadataUsageBinding(
    MetadataUsageKind Kind,
    string DisplayName,
    TypeKey? Type = null,
    MethodKey? Method = null,
    FieldKey? Field = null,
    object? Constant = null)
{
    /// <summary>
    /// 这次访存得到的是 usage 槽的<b>地址</b>而不是槽里的值：PIC 里 <c>ldr x, [GOT 槽]</c> 读出的是
    /// 重定位填进去的 <c>&amp;TypeInfo_var</c>，还要再读一次才是 klass。
    /// </summary>
    public bool IsSlotAddress { get; init; }

    /// <summary>
    /// 来自 RGCTX 的约束调用项（<c>IL2CPP_RGCTX_DATA_CONSTRAINED</c>）：这个方法只经 <c>il2cpp_codegen_runtime_constrained_call</c>
    /// 调，按 <c>constrained. T callvirt</c> 是实例调用，接收者是 objBuffer 指着的那颗 T。
    /// </summary>
    public bool ConstrainedCall { get; init; }
}

public sealed record GotBinding(
    ulong SlotAddress,
    ulong? TargetAddress,
    string DisplayName);

public sealed record FieldOffsetBinding(
    FieldKey Field,
    long Offset,
    bool IsStatic,
    int? ReceiverInputIndex,
    int? ValueInputIndex,
    TypeConstraint? FieldType = null,
    /// <summary>
    /// 分解地址链之后的<b>真宿主</b>值。旧值常常是"字段指针"局部——ARM64 的
    /// <c>str x0, [x19, #96]!</c> 把 <c>x19</c> 留成 <c>this + 96</c>，之后的
    /// <c>[x19, #-8]</c> 才是 <c>this._tileParts</c>。字段是按名字发射的，名字已经决定地址，
    /// 接收者必须回到 <c>this</c>，否则产物里出现 <c>object x20 = Invoke("arm64.store_writeback",…)</c>
    /// 后面跟着 <c>x20._tileParts</c>——指针指向字段而不是对象。
    /// </summary>
    SsaValueId? BaseReceiver = null,
    /// <summary>
    /// 字段的<b>元数据存储宽度</b>（字节），0 表示取不到。宽访存要判"字段宽度 == 访问宽度"，
    /// 而结构体字段的宽度只能从类型布局算——必须在这里带出来，事后从 TypeConstraint 反推
    /// 对结构体只会得到 0，判据就永远命不中它该命中的地方。
    /// </summary>
    int StoredWidth = 0);

/// <summary>
/// 经 <c>invoker_method</c> 调一个已知方法时，那个方法按标准调用约定的摆法（实参各段进哪个寄存器、结果从哪个寄存器出）。
/// 答得出就同时登记一个身份（摆法里的 Token）：之后带着 <c>managed-call</c> 属性的调用按它绑定到这个方法（<see cref="ICallTargetResolver"/>）。
/// 签名里有摆法说不准的类型（大小算不出的值类型、要经栈传的实参……）时不答。
/// </summary>
public interface IInvokedCallPlanner
{
    Disassembly.InvokedCallLayout? PlanInvokedCall(MethodKey method, bool viaVirtualSlot = false);

    /// <summary>
    /// 在 <paramref name="receiverType"/> 的基类链上找到的方法（键上的声明类型是泛型定义）换成接收者类型看到的那个实例化：
    /// <c>Foo : Bar&lt;int&gt;</c> 上的 <c>Bar&lt;T&gt;.M(T)</c> 是 <c>Bar&lt;int&gt;.M</c>。找不到对应的超类型时原样返回。
    /// </summary>
    MethodKey InstantiateOn(TypeKey receiverType, MethodKey method) => method;
}

public sealed record CallTargetBinding(
    MethodKey? Method,
    string DisplayName,
    CallDispatch Dispatch,
    int? ReceiverInputIndex,
    ImmutableArray<int> ArgumentInputIndices,
    TypeConstraint? ReturnType = null,
    ImmutableArray<TypeConstraint> ParameterTypes = default)
{
    /// <summary>
    /// 被调方隐藏的 <c>MethodInfo*</c>（生成的 C 函数最后一个形参）按 AAPCS64 落在栈上时的位移（相对调用时的 sp）；在寄存器里、
    /// 或签名不确切（实参不是按 ABI 排出来的）时为空。它说的是这次调用的实例：在寄存器里的降层当场认，在栈上的要到出参区这一格里取。
    /// </summary>
    public long? RuntimeMethodStackOffset { get; init; }

    /// <summary>
    /// 被调方经完全泛型共享的隐藏缓冲 <c>void* il2cppRetVal</c> 交回返回值时，该指针落在哪个通用寄存器输入下标（x0–x7）；
    /// 不走共享缓冲或落在栈上时为空。
    /// </summary>
    public int? SharedGenericReturnInputIndex { get; init; }

    /// <summary>
    /// 同上，完全共享的 <c>il2cppRetVal</c> 落在调用出参区栈上时的位移（相对调用时的 sp）；在寄存器里或不走共享缓冲时为空。
    /// </summary>
    public long? SharedGenericReturnStackOffset { get; init; }

    /// <summary>
    /// 原生被调入口是完全泛型共享实现（<c>__Il2CppFullySharedGenericType</c> / Unity 6000.4 md39 默认 FGS）：
    /// 非 FGS 调用方调用此入口时同样必须解包按 <c>void*</c> 指针传入的值类型栈槽与隐藏 <c>il2cppRetVal</c> 返回缓冲。
    /// </summary>
    public bool IsFullySharedCallee { get; init; }

    /// <summary>
    /// 若该调用本身等价于一个原生二元运算符（如 <c>fmod</c> / <c>fmodf</c> 对应 <c>"%"</c>），
    /// 语义降层直接发射 <see cref="Ir.SemanticExpression.Binary"/> 而不再生成合成方法调用节点。
    /// </summary>
    public string? LoweredBinaryOperator { get; init; }

    /// <summary>
    /// 位 <c>i</c> 置 1 表示该 FGS 被调方的第 <c>i</c> 个用户形参在原生 ABI 中按 <c>void*</c> 数据指针传值
    /// （开放 <c>T</c> 或布局随 <c>T</c> 变的值类型）。当调用点实参实例为值类型/基元/枚举时，机器码里实参是指向临时栈槽的指针。
    /// </summary>
    public System.Numerics.BigInteger SharedGenericPointerParamBits { get; init; }

    public ulong SharedGenericPointerParamMask
    {
        get => (ulong)(SharedGenericPointerParamBits & ulong.MaxValue);
        init => SharedGenericPointerParamBits = (SharedGenericPointerParamBits & ~new System.Numerics.BigInteger(ulong.MaxValue)) | value;
    }
}

/// <summary>
/// 以下接口均返回带置信度的事实，因而可由 metadata、注册表或外部分析器实现。
/// Semantics 层不引用任何 parser。
/// </summary>
public interface IOperationAddressResolver
{
    ProvenFact<ulong>? ResolveAddress(SsaMethod method, SsaOperation operation);
}

public interface IMetadataUsageResolver
{
    ProvenFact<MetadataUsageBinding>? ResolveUsage(
        SsaMethod method,
        SsaOperation operation);
}

public interface IGotResolver
{
    ProvenFact<GotBinding>? ResolveGot(
        SsaMethod method,
        SsaOperation operation);
}

public interface IFieldOffsetResolver
{
    ProvenFact<FieldOffsetBinding>? ResolveField(
        SsaMethod method,
        SsaOperation operation);

    /// <summary>
    /// 按 (聚合类型, 偏移) 找实例字段。lane 访问的还原要用它：一个宽寄存器被读第 i 条 lane
    /// 时，源码里那是聚合类型的成员，而"第 i 条 lane 在哪个偏移"是元数据布局的事实。
    /// 默认实现返回 null，不认识字段布局的实现照旧可用。
    /// </summary>
    InstanceFieldBinding? FindInstanceField(
        TypeKey owner,
        long offset,
        TypeKey? contextDeclaringType = null) => null;

    /// <summary>
    /// 这颗 SSA 值装的是 <c>Il2CppClass*</c>（TypeInfo 槽里读出来的、类初始化守卫汇合的、<c>method-&gt;klass</c>）。
    /// 它上面的读写是运行时类结构，不是托管对象的实例字段——哪怕这颗值为了 <c>object_new(klass)</c> 被定成了 <c>ref T</c>。
    /// </summary>
    bool IsRuntimeClassPointer(SsaMethod method, SsaValueId value) => false;

    /// <summary>
    /// 这颗 SSA 值是从 metadata usage 槽（或 RGCTX 表项）里读出来的运行时结构指针：方法 usage 是 <c>MethodInfo*</c>、字段 usage 是
    /// <c>FieldInfo*</c>、类型 usage 是 <c>Il2CppClass*</c> / <c>Il2CppType*</c>；读的是槽地址本身时同样不是对象。字符串字面量槽里才是
    /// 托管对象（<c>Il2CppString*</c>）。它上面的读写是运行时结构（<c>M-&gt;slot</c>、<c>M-&gt;invoker_method</c>），不是托管对象的实例字段——
    /// 哪怕 usage 的值形被定成了 <c>ref T</c>（只有一个类型实参的方法 usage 把那个实参放在类型格里，好让 <c>GetComponent&lt;T&gt;</c> 拿到返回类型）。
    /// </summary>
    bool IsRuntimeMetadataPointer(SsaMethod method, SsaValueId value) => false;

    /// <summary>
    /// 尝试把可能带非零常量偏移的内部地址（<c>Add</c>、<c>Subtract</c>、回写输出、<c>Phi</c> 或来源引擎单根）
    /// 拆回真正宿主与累计偏移，供嵌套值类型字段解析使用。
    /// </summary>
    bool TryDecomposeAddress(
        SsaMethod method,
        SsaValueId address,
        int offset,
        out SsaValueId host,
        out int totalOffset,
        out TypeKey? owner)
    {
        host = default;
        totalOffset = offset;
        owner = null;
        return false;
    }

    /// <summary>判定 SSA 值是否明确为带非零位移的内部指针（<c>Add</c>、<c>Subtract</c>、回写、或全非零臂 <c>Phi</c>）。</summary>
    bool IsInteriorAddress(SsaMethod method, SsaValueId value) => false;
}

public interface ICallTargetResolver
{
    ProvenFact<CallTargetBinding>? ResolveCall(
        SsaMethod method,
        SsaOperation operation);
}

/// <summary>
/// 被调函数入口上哪几个 AAPCS64 传参寄存器的值会被用到。
/// </summary>
/// <param name="General">位 i = xi（x0–x8，x8 是间接结果寄存器）：入口那颗值可能被读。</param>
/// <param name="Vector">位 i = vi（v0–v7）。</param>
/// <param name="ReturnedGeneral">没被读、但可能原样留到返回的返回寄存器（x0 / x1）：调用方读结果时读到的就是它传进去的那颗。</param>
/// <param name="ReturnedVector">同上，v0–v3。</param>
/// <param name="WrittenGeneral">某条路上返回前被被调方写过的返回寄存器（x0 / x1）：结果是它算出来放在那儿的。</param>
/// <param name="WrittenVector">同上，v0–v3。</param>
public readonly record struct EntryRegisterUse(uint General, uint Vector, uint ReturnedGeneral, uint ReturnedVector, uint WrittenGeneral = 0, uint WrittenVector = 0)
{
    /// <summary>间接结果寄存器。</summary>
    public const int IndirectResult = 8;

    /// <summary>传参寄存器名（<c>x0</c>–<c>x8</c>、<c>v0</c>–<c>v7</c>）上的那颗值被调方读不读；别的名字不归这里管，算读。</summary>
    public bool Reads(string register) => Bit(register, General, Vector);

    /// <summary>这颗寄存器被调方没读，但可能原样带回。</summary>
    public bool Returns(string register) => Bit(register, ReturnedGeneral, ReturnedVector) && !Reads(register);

    /// <summary>
    /// 原样带回、却只是没碰：被调方的结果算在另一类返回寄存器里（写了 x0 的 helper 不碰 v0，写了 v0 的不碰 x 寄存器）。
    /// 那颗值是调用方自己留着的状态，不是交给被调方再拿回来的实参——<c>T Identity(T x)</c> 那种什么都不写、原样带回的才可能是。
    /// </summary>
    public bool OnlyPreserves(string register) =>
        Returns(register)
        && register.Length == 2
        && (register[0] == 'v' ? (WrittenGeneral & 1) != 0 : register[0] == 'x' && (WrittenVector & 1) != 0);

    private static bool Bit(string register, uint general, uint vector) =>
        register.Length != 2 || register[1] is < '0' or > '8'
        || register[0] switch
        {
            'x' => (general & 1u << register[1] - '0') != 0,
            'v' when register[1] != '8' => (vector & 1u << register[1] - '0') != 0,
            _ => true
        };
}

/// <summary>
/// 被调函数用哪几个传参寄存器，按它自己的机器码判，判不出为 null（当全用）。
/// 调用点上还活着的寄存器不等于实参：自己的形参还待在入口寄存器里、上一句算的临时量没被覆盖，被调方都不会去读。
/// x8 同理——调用前 x8 里留着一个帧地址不说明那是结果缓冲，大帧里够不着的溢出格（<c>sub x8, x29, #0xa8; ldur x22, [x8, #-0x100]</c>）
/// 也拿它当临时基址。
/// </summary>
public interface IEntryRegisterUse
{
    EntryRegisterUse? EntryUse(ulong target);
}

/// <summary>
/// 被调函数读不读它入口栈上的实参区（AAPCS64 的 NSAA 区，相对它入口 sp 的 [<c>offset</c>, <c>offset + size</c>)），按它自己的机器码判。
/// 链接时把被调方用不到的实参的准备一并删掉之后，调用点上就找不到那一格的出参写：被调方不读，传什么都一样。
/// </summary>
public interface IEntryStackArgumentUse
{
    /// <returns>false：哪条路（含异常落地点）都不读这一段；true：读了或可能读；判不出也是 true。</returns>
    bool ReadsIncoming(ulong target, int offset, int size);
}

public sealed record SemanticResolverSet(
    IOperationAddressResolver? Addresses = null,
    IMetadataUsageResolver? MetadataUsages = null,
    IGotResolver? Got = null,
    IFieldOffsetResolver? Fields = null,
    ICallTargetResolver? Calls = null,
    IAbiLayoutClassifier? Abi = null,
    IConstantMemoryReader? Constants = null,
    IImportedSymbolResolver? ImportedSymbols = null,
    IEntryRegisterUse? EntryUses = null,
    IEntryStackArgumentUse? EntryStackArguments = null);

/// <summary>
/// 按 <c>.plt</c> 桩地址查导入函数名。
///
/// il2cpp 生成的代码调 C++ 运行时（<c>__cxa_begin_catch</c>、<c>__cxa_throw</c> 之类）
/// 走的是 PLT，<c>bl</c> 的是桩地址而不是函数本体。桩地址在动态符号表里查不到——
/// 名字挂在 <c>.rela.plt</c> 的重定位项上，所以这些调用一律落成 <c>call.unknown(x)</c>，
/// 读的人看不出调用了谁。
///
/// PLT 加重定位是 ELF 的标准机制，与 Unity 版本、metadata 版本都无关。
/// </summary>
public interface IImportedSymbolResolver
{
    bool TryGetName(ulong address, out string name);
}

/// <summary>
/// 从镜像里按虚拟地址读只读常量。il2cpp 把 <c>0.15f</c> 这类字面量放进 rodata，
/// 代码是 <c>adrp + ldr s</c>，语义层看到的是 <c>load.unknown(页基址, 位移)</c>。
/// </summary>
public interface IConstantMemoryReader
{
    bool TryRead(ulong address, int size, out byte[] data);

    /// <summary>
    /// 读一个 8 字节指针格，按加载时的重定位算出它的值：PIE 镜像里 rodata / GOT 里的指针在文件里是 0
    /// （或只有 addend），真正的地址在 <c>.rela.dyn</c> 的 <c>R_AARCH64_RELATIVE</c> 项里。没有重定位项就按原文读。
    /// </summary>
    bool TryReadPointer(ulong address, out ulong target)
    {
        target = 0;
        if (!TryRead(address, 8, out var bytes) || bytes.Length < 8)
        {
            return false;
        }

        target = System.Buffers.Binary.BinaryPrimitives.ReadUInt64LittleEndian(bytes);
        return true;
    }

    bool TryReadPointer(ulong address, int pointerSize, out ulong target)
    {
        if (pointerSize == 4)
        {
            target = 0;
            if (!TryRead(address, 4, out var bytes) || bytes.Length < 4)
            {
                return false;
            }

            target = System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(bytes);
            return true;
        }

        return TryReadPointer(address, out target);
    }

    /// <summary>[address, address+size) 整段落在不可写的加载段里：那里的字节运行时不会变，读到的就是编译期常量。</summary>
    bool IsReadOnly(ulong address, int size) => false;
}

/// <summary>
/// 把被 il2cpp 内联掉的无参实例 getter 找回来。源码写
/// <c>PlayerManager.Instance.GetPlayerObject()</c>，二进制里只剩
/// <c>Instance._spawnedPlayerObject</c>。按「返回类型唯一对应字段」或名字后缀配对，
/// 对不上就不动——绝不能只凭字段名猜。
/// </summary>
public interface IInlinedGetterLookup
{
    MethodKey? FindGetter(TypeKey owner, string fieldName);

    /// <summary>
    /// 对称的单实参 setter：<c>SetXxx(v)</c> / <c>set_Xxx(v)</c> 被内联成字段写。
    /// 对不上就返回 <c>null</c>。
    /// </summary>
    MethodKey? FindSetter(TypeKey owner, string fieldName) => null;

    /// <summary>
    /// <paramref name="wrapper"/> 是只有一个引用字段的值类型（<c>ParticleSystem.VelocityOverLifetimeModule { ParticleSystem m_ParticleSystem; }</c>），
    /// <paramref name="owner"/> 的实例能放进那个字段时：<paramref name="owner"/>（或它的基类链）上唯一一个返回它的无参实例属性取值器
    /// （<c>velocityOverLifetime =&gt; new VelocityOverLifetimeModule(this)</c>）。这种取值器内联之后一条指令都不剩，值就是那个引用本身。
    /// 不唯一、或布局对不上时返回 <c>null</c>。
    /// </summary>
    MethodKey? FindWrappingGetter(TypeKey owner, TypeKey wrapper) => null;
}

/// <summary>
/// 把语义类型收成 AAPCS64 传递形状。值类型能否走 HFA，只能由字段事实判定。
/// </summary>
public interface IAbiLayoutClassifier
{
    TargetAbiDescriptor AbiDescriptor => TargetAbiDescriptor.Aapcs64;

    int PointerSize => AbiDescriptor.PointerSize;

    Disassembly.IAbiClassifier? AbiClassifier => null;

    Aapcs64Type Classify(TypeConstraint type);

    /// <summary>
    /// 值类型返回的已验收布局。HFA 走 v0；由字段事实验收的 ≤8 字节聚合走 x0。
    /// 事实不足时必须返回 null——<see cref="Classify"/> 对未知值类型会兜底成 Pointer，
    /// 那不是验收，不能拿来当返回寄存器。
    /// </summary>
    Aapcs64Type? TryClassifyValueTypeReturn(TypeConstraint type) =>
        Classify(type) is { IsHomogeneousFloatingAggregate: true } layout
            ? layout
            : null;

    /// <summary>
    /// 按值传的实参在 AAPCS64 里的形状（B.3 / C.10）：不是 HFA 的 9–16 字节值类型占连续两个通用寄存器，
    /// 与按值返回同一条规则（泛型实例按实参重排体积）。<see cref="Classify"/> 对它们给的是一枚指针（有地方按那个
    /// 当存储宽度用），实参绑定按那个排会让其后的实参与隐藏的 <c>MethodInfo*</c> 整排错一位。
    /// 类型里还有没绑定的类型形参 / 完整共享占位时，共享实现按指针传，照旧。
    /// </summary>
    Aapcs64Type ClassifyParameter(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type: var key }
        && AbiTypeKeys.IsFullyBound(key)
        && TryClassifyValueTypeReturn(type) is { } byValue
        && Metadata.ValueTypeAbiLayout.IsTwoRegisterAggregate(byValue)
            ? byValue
            : Classify(type);
}

/// <summary>ABI 分类用到的类型键判断。</summary>
public static class AbiTypeKeys
{
    /// <summary>
    /// 类型（连同各级类型实参）都已绑定：没有类型形参（键里不带程序集的 <c>T</c>），
    /// 也不是完整泛型共享的占位（<c>__Il2CppFullySharedGeneric…</c>）。
    /// </summary>
    public static bool IsFullyBound(TypeKey key) =>
        !string.IsNullOrEmpty(key.Assembly)
        && !key.Name.StartsWith("__Il2CppFullyShared", StringComparison.Ordinal)
        && (key.Arguments.IsDefaultOrEmpty || key.Arguments.All(IsFullyBound));
}

/// <summary>
/// 被虚/接口分发折叠还原出的目标方法：调用点只能给出（接口/类型，slot），真正的名字与
/// 签名要回 metadata 查。<paramref name="ParameterCount"/> 不含 <c>this</c> 与 il2cpp 隐藏
/// 的 <c>MethodInfo*</c>，用来从内联调用的实参里切出真正的用户参数。
/// </summary>
public sealed record DispatchMethodInfo(
    MethodKey Method,
    string Name,
    int ParameterCount,
    bool ReturnsVoid,
    ImmutableArray<TypeConstraint> ParameterTypes,
    bool? IsStatic = null,
    TypeConstraint? ReturnType = null);

/// <summary>接口派发要用的运行时布局事实（来自画像 compiled_layouts）。语义层不直接引用 Profiles。</summary>
public sealed record InterfaceDispatchFacts(
    long InterfaceOffsetsCount,
    long InterfaceOffsets,
    long Vtable,
    long InterfaceOffsetPairSize);

/// <summary>
/// 委托 <c>Invoke</c> 内联调用要用的运行时布局事实（来自画像 compiled_layouts 的
/// <c>Il2CppDelegate</c>）。语义层不直接引用 Profiles。
/// </summary>
public sealed record DelegateInvokeFacts(
    long InvokeImpl,
    long Method,
    long? InvokeImplThis,
    long? MethodPtr = null,
    long? Target = null);

/// <summary>
/// 把「接口类型 + interface slot」解析成具体方法。IL2CPP 接口的 slot 就是方法在该接口
/// 方法表里的声明顺序，所以只要拿到接口类型定义就能定位。实现在 metadata 侧，语义层
/// 不直接引用 parser。
/// </summary>
public interface IVirtualDispatchResolver
{
    /// <param name="interfaceFullName">
    /// 形如 <c>IHoldable</c> 或 <c>DG.Tweening.TweenCallback</c> 的接口全名（含命名空间、
    /// 不含程序集）。取自调用点旁边的 <c>metadata.type</c> 用法名。
    /// </param>
    DispatchMethodInfo? ResolveInterfaceMethod(string interfaceFullName, int slot);

    /// <summary>
    /// 接口 <paramref name="interfaceType"/> 自己的第 <paramref name="slot"/> 个方法（接口方法表里的槽号，就是接口派发用的那个）。
    /// 类型找不到、不是接口、槽号越界为空。
    /// </summary>
    DispatchMethodInfo? ResolveInterfaceMethod(TypeKey interfaceType, int slot) => null;

    /// <summary>
    /// 嵌套接口在 metadata 里经常只有短名，而同程序集里会有多份
    /// （<c>Outer.IFoo</c> / <c>Other.IFoo</c>）。
    /// <paramref name="contextDeclaringType"/> 是当前方法的声明类型，用来按外层类型消歧。
    /// </summary>
    DispatchMethodInfo? ResolveInterfaceMethod(
        string interfaceFullName,
        int slot,
        TypeKey? contextDeclaringType) =>
        ResolveInterfaceMethod(interfaceFullName, slot);

    /// <summary>
    /// usage 槽带程序集时（<c>metadata.type:mscorlib.dll:…IList`1</c>），
    /// 同名接口出现在多个 image 里只认那一个，不猜。
    /// </summary>
    DispatchMethodInfo? ResolveInterfaceMethod(
        string interfaceFullName,
        int slot,
        TypeKey? contextDeclaringType,
        string? assembly) =>
        ResolveInterfaceMethod(interfaceFullName, slot, contextDeclaringType);

    /// <summary>
    /// 在已知具体接收者类型 <paramref name="receiverType"/> 上按 metadata <c>interfaceOffsets</c> + <c>vtableMethods</c>
    /// 解析接口方法实现；无法索引时退回接口定义自身槽位。
    /// </summary>
    DispatchMethodInfo? ResolveInterfaceMethodOnType(
        TypeKey receiverType,
        TypeKey interfaceType,
        int interfaceSlot) =>
        ResolveInterfaceMethod(interfaceType, interfaceSlot);

    /// <summary>接口派发快路径所需的运行时布局事实；缺了它快路径折叠不做。</summary>
    InterfaceDispatchFacts? DispatchLayout => null;

    /// <summary>委托 Invoke 内联所需的运行时布局事实；缺了它委托折叠不做。</summary>
    DelegateInvokeFacts? DelegateLayout => null;

    /// <summary>
    /// 显示类捕获字段的类型。虚调用的接收者经常是
    /// <c>load.unknown(display, off)</c>，静态类型还没写上；按字段声明类型定槽。
    /// </summary>
    IInstanceFieldLookup? InstanceFields => null;

    /// <summary>
    /// 按接收者的静态类型 + 类 vtable 槽定位虚方法。IL2CPP 对具体类型上的虚调用
    /// （含类上的接口实现）会写成 <c>klass-&gt;vtable[slot]</c>，槽号就是
    /// metadata 方法表里的 <c>slot</c>，沿基类链从近到远找第一个命中。
    /// UnityEngine 一类不导出的类型也要能定名：调用点在游戏程序集里，目标方法
    /// 的事实仍在 metadata 里。对不上或同槽不唯一就返回 <see langword="null"/>。
    /// </summary>
    DispatchMethodInfo? ResolveVirtualMethod(TypeKey receiverType, int vtableSlot) =>
        null;

    /// <summary>
    /// 只沿 <paramref name="receiverType"/> 的基类链找这个槽。<see cref="ResolveVirtualMethod"/> 现在也只沿链找
    /// （到派生类里找「唯一同槽方法」的猜测 11-19 删了），两者相同；留着这个名字是为了调用点写明「不收窄就不解」。
    /// 类型测试收窄出的精确类型只在静态类型的链上找不到槽时才用：找得到就是源码 callvirt 的目标
    /// （派生类同槽的是它的覆写），不必因为收窄多出一次强转。
    /// </summary>
    DispatchMethodInfo? ResolveVirtualMethodAlongChain(TypeKey receiverType, int vtableSlot) =>
        ResolveVirtualMethod(receiverType, vtableSlot);

    /// <summary>
    /// 静态类型确切（实例方法里的 <c>this</c> 一定是声明类型的实例，vtable 以它的为前缀）时，只沿它自己的基类链定槽，
    /// 不走"静态类型可能错了"的保守分支（单例包装一类）。
    /// </summary>
    DispatchMethodInfo? ResolveVirtualMethodOnOwnChain(TypeKey receiverType, int vtableSlot) =>
        ResolveVirtualMethodAlongChain(receiverType, vtableSlot);

    /// <summary>
    /// 当前类型是否自己声明了这个实例方法（不含从基类继承的）。
    /// IL2CPP 对 <c>base.M()</c> 是直接 <c>bl</c> 到基类实现；若当前类型也声明了同名
    /// 方法，再写成 <c>this.M()</c> 就会走进覆写、甚至递归。对不上就当普通直接调用。
    /// </summary>
    bool TypeDeclaresInstanceMethod(TypeKey type, string name) => false;

    /// <summary>Null means that the metadata cannot prove or disprove strict inheritance.</summary>
    bool? IsDeclaredOnBase(MethodKey caller, MethodKey callee) => null;

    /// <summary>
    /// <paramref name="type"/> 自身是否声明了名为 <paramref name="name"/> 的虚实例方法（非接口、非静态、具备有效 vtable 槽）。
    /// 用于识别中间派生类（<c>Mid : Base</c>，未覆写 <c>M</c>，但子类 <c>Leaf : Mid</c> 可能覆写）里对基类虚方法的
    /// 直接调用 <c>base.M()</c>，避免错发成虚派发 <c>this.M()</c>。
    /// </summary>
    bool IsVirtualInstanceMethod(TypeKey type, string name) => false;

}

/// <summary>
/// 把 <c>metadata.method::Type::Name</c> 这种 usage 名解析成方法事实。IL2CPP 对泛型/
/// 共享方法的调用经常是 <c>call.unknown(receiver, args…, MethodInfo*)</c>，名字已经在
/// 最后一个实参上，缺的只是按签名把隐藏的 <c>MethodInfo*</c> 切掉。
/// </summary>
public interface INamedMethodResolver
{
    IReadOnlyList<DispatchMethodInfo> ResolveNamedMethods(string metadataMethodName);

    /// <summary>
    /// 按类型简单名和方法名查找。同名类型或同名重载多于一个时由调用方再筛，这里全部返回。
    /// 没有这个目录的实现返回空。
    /// </summary>
    IReadOnlyList<DispatchMethodInfo> ResolveSimple(string typeName, string methodName) => [];

    /// <summary>
    /// 按原生入口地址取唯一方法。描出去的清理函数里的 <c>bl</c> 只有地址，
    /// 同址多于一个方法时返回 <see langword="null"/>。
    /// </summary>
    DispatchMethodInfo? MethodAt(ulong nativeAddress) => null;

}

/// <summary>
/// 闭包方法（<c>&lt;&gt;c__DisplayClass.b__0</c>）的方法体。显示类要折成 lambda，
/// 必须拿到那个编译器生成方法的语义 IR，才能把 <c>this.field</c> 换成捕获。
/// </summary>
public interface IClosureMethodResolver
{
    SemanticMethod? ResolveClosure(string metadataMethodUsage, TypeKey enclosingType);

    /// <summary>按声明类型和方法名取唯一方法体。同名多于一个时返回 null。</summary>
    SemanticMethod? ResolveExactMethod(TypeKey owner, string name) => null;

    /// <summary>不在 metadata 里的小原生函数的语义 IR（实参是入口寄存器 live-in）；拿不到返回 null。</summary>
    SemanticMethod? ResolveNativeFunction(ulong address) => null;

    /// <summary>
    /// 同上，返回值按 <paramref name="returnType"/> 的 ABI 寄存器取（没有签名时 <c>ret</c> 默认读 x0；调用点读的是 v0 时要按浮点取）。
    /// </summary>
    SemanticMethod? ResolveNativeFunction(ulong address, TypeConstraint? returnType) =>
        returnType is null ? ResolveNativeFunction(address) : null;

    /// <summary>
    /// 同上，按 <paramref name="laneCount"/> 条浮点返回值寄存器（<c>v0..v(k-1)</c>，<c>2 ≤ k ≤ 4</c>）提升纯数学叶子函数，
    /// 出口返回 <c>abi.return_lanes(v0, …, v(k-1))</c>。
    /// </summary>
    SemanticMethod? ResolveNativeFloatLanes(ulong address, int laneCount) => null;
}

/// <summary>
/// 单方法桩要按 metadata 的 <c>FieldAttributes</c> 写出访问级别。查不到就保持
/// 桩原来的 public，那只是为了文件自洽。
/// </summary>
public interface IDeclaredFieldAccessibility
{
    /// <returns>低 3 位访问掩码；字段不在表里时返回 <c>null</c>。</returns>
    int? FieldAccessMask(TypeKey owner, string fieldName);
}

/// <summary>
/// 字段是不是 <c>readonly</c>（<c>FieldAttributes.InitOnly</c>，ECMA-335 II.23.1.5）：实例字段只有声明类型的实例构造函数写得到，
/// 静态字段只有它的类型构造函数写得到。别处读到的值在两次读之间不会变。
/// </summary>
public interface IInitOnlyFieldLookup
{
    /// <returns>字段不在表里时返回 <c>null</c>。</returns>
    bool? IsInitOnly(FieldKey field);

    /// <summary>
    /// 还没解析成字段的读（<c>ldp x21, x20, [x0, #16]</c> 一次读两个字段）：引用类型 <paramref name="owner"/> 的实例上
    /// [<paramref name="offset"/>, <paramref name="offset"/> + <paramref name="width"/>) 碰到的实例字段全是 readonly 时为 true，碰到一个不是的为 false；
    /// 泛型、值类型、这一段里没有字段时为 null。位移与 <see cref="IInstanceFieldLookup.FindInstanceField"/> 同一口径（含对象头）。
    /// </summary>
    bool? IsInitOnlyRange(TypeKey owner, long offset, int width) => null;
}

/// <summary>
/// 按委托类型查它 <c>Invoke</c> 的形参类型。
///
/// 源码里的 <c>handler(arg)</c> 被 il2cpp 展开成一次 <c>blr</c>，实参到了语义层只剩寄存器里
/// 的整数——形参类型不在调用点上，而在委托类型的 <c>Invoke</c> 上。查到了才写得出
/// <c>handler(true)</c> 而不是 <c>handler(1)</c>。
///
/// 委托的 <c>Invoke</c> 是 runtime-implemented，metadata 的形参表里没有它的条目（实测
/// <c>parameterCount</c> 为 0），所以这份信息只能另找来源。
/// </summary>
public interface IDelegateSignatureLookup
{
    ImmutableArray<TypeConstraint> InvokeParameterTypes(TypeKey delegateType);

    /// <summary>委托 <c>Invoke</c> 的返回类型；说不清或是 void 时为空。</summary>
    TypeConstraint? InvokeReturnType(TypeKey delegateType) => null;

    /// <summary>委托 <c>Invoke</c> 的形参个数（不含 this）；说不清时为空。与 <see cref="InvokeParameterTypes"/> 不同，0 就是确实没有形参。</summary>
    int? InvokeArity(TypeKey delegateType) => null;
}

/// <summary>
/// 按「宿主类型 + 实例字段偏移」找回字段。语义层的 <c>store.unknown(v, obj, off)</c>
/// 已经离开 SSA，位移不在 operation attribute 里了，只能靠类型与偏移再查一次。
/// </summary>
public interface IInstanceFieldLookup
{
    InstanceFieldBinding? FindInstanceField(
        TypeKey owner,
        long offset,
        TypeKey? contextDeclaringType = null);

    /// <summary>
    /// 同一偏移上的全部实例字段。显式布局的联合（Unity 的 <c>Color32</c> 把 <c>int rgba</c> 与 <c>byte r</c> 都放在偏移 0）在
    /// <see cref="FindInstanceField"/> 那里是歧义、返回 null；访问方知道这次读写的宽度与种类，按它在这些里挑。只列本类自己的字段。
    /// </summary>
    IReadOnlyList<InstanceFieldBinding> InstanceFieldsAt(
        TypeKey owner,
        long offset,
        TypeKey? contextDeclaringType = null) => [];

    /// <summary>
    /// 反查：非泛型引用类型上一个实例字段在对象里的位移（含对象头，与 <see cref="FindInstanceField"/> 的位移同一口径）。
    /// 值类型、泛型、声明类型不唯一、对不上字段都返回 <see langword="null"/>。
    /// </summary>
    long? InstanceFieldOffset(FieldKey field) => null;

    /// <summary>
    /// 按宿主实例化类型 <paramref name="owner"/> 反查引用类型实例字段在对象里的位移（含对象头）：
    /// 泛型类（如 <c>StateTuple&lt;WhenAllPromise&lt;T&gt;, UniTask&lt;T&gt;.Awaiter, int&gt;</c>）按实参重排后的真实位移，
    /// 不退回开放定义表（把 T 按 8 字节指针排）的旧位移。
    /// </summary>
    long? InstanceFieldOffset(TypeKey owner, FieldKey field, TypeKey? contextDeclaringType = null) =>
        InstanceFieldOffset(field);

    /// <summary>
    /// 同一类型上，按布局顺序相对 <paramref name="fieldName"/> 再偏
    /// <paramref name="delta"/> 个实例字段。AAPCS64 会把相邻 <c>float</c>
    /// 收进一对寄存器，也会把相邻指针宽槽收进 <c>ldp x,x</c>；
    /// <c>load.compound_part(this.a, 1)</c> 就是下一个字段。
    /// </summary>
    InstanceFieldBinding? FindAdjacentInstanceField(
        TypeKey owner,
        string fieldName,
        int delta,
        TypeKey? contextDeclaringType = null) =>
        null;

    /// <summary>
    /// **容器字段的元素类型**（镜像级事实）：`List&lt;object&gt;` 这类容器，元素声明是 `object`，
    /// 元数据给不出具体类型；但**写进去的地方在代码里**（`Add(x)` / `set_Item(k, x)` 的实参类型
    /// 是事实）。按**容器所在的字段**归并全镜像的写入，所有写入类型一致时给出它。
    /// 分歧或没有写入就返回 <c>null</c>（不许猜）。与脚本、类型名、Unity 版本无关。
    /// </summary>
    TypeConstraint? ContainerElementTypeOf(FieldKey container) => null;

    /// <summary>
    /// 宿主是单例包装（<c>Singleton_object_</c>）时，偏移对不上包装自己的字段。
    /// 使用点已经知道结果被当成 <paramref name="usedAs"/> 用（例如紧接着
    /// <c>Level.GetClosestDistance</c>），就在继承该包装的类型里按「偏移 + 字段类型」
    /// 找唯一字段。对不上或不止一个就不猜。
    /// </summary>
    InstanceFieldBinding? FindInstanceFieldUsedAs(
        TypeKey owner,
        long offset,
        TypeKey usedAs,
        TypeKey? contextDeclaringType = null) =>
        FindInstanceField(owner, offset, contextDeclaringType);

    /// <summary>
    /// 按字段名取声明类型。降层后的 <c>Field.Type</c> 经常还是 Unknown，
    /// 封闭泛型（<c>List&lt;T&gt;</c>）只能从 metadata 补。
    /// </summary>
    InstanceFieldBinding? FindInstanceFieldByName(
        TypeKey owner,
        string fieldName,
        TypeKey? contextDeclaringType = null) =>
        null;

    /// <summary>
    /// <c>klass-&gt;fields[index]</c>：metadata 字段表声明顺序，含静态 / const，
    /// 不是按偏移排过的实例字段。命中静态或字面量就返回 <c>null</c>——
    /// <c>get_instance_field_data_pointer</c> 只处理实例字段。
    /// </summary>
    /// <summary>查询类型的直接基类（供共享泛型剥离 <c>klass-&gt;parent-&gt;fields[i]</c> 继承字段使用）。</summary>
    TypeKey? DirectBaseType(TypeKey type) => null;

    InstanceFieldBinding? FindClassFieldByIndex(
        TypeKey owner,
        int index,
        TypeKey? contextDeclaringType = null) =>
        null;

    /// <summary><c>klass-&gt;fields[index]</c> 是静态字段时的绑定（共享泛型的静态字段经 <c>FieldInfo</c> 取地址）；实例字段、字面量返回 <c>null</c>。</summary>
    InstanceFieldBinding? FindClassStaticFieldByIndex(
        TypeKey owner,
        int index,
        TypeKey? contextDeclaringType = null) =>
        null;

    /// <summary>
    /// 状态机 / 显示类上的 <c>&lt;&gt;4__this</c>。metadata 名可能被洗成
    /// <c>__4__this</c>，按协议片段认；类型对不上或不止一个就不猜。
    /// </summary>
    InstanceFieldBinding? FindThisCaptureField(
        TypeKey owner,
        TypeKey? capturedType = null,
        TypeKey? contextDeclaringType = null)
    {
        foreach (var name in new[] { "<>4__this", "4__this", "_4__this", "__4__this" })
        {
            if (FindInstanceFieldByName(owner, name, contextDeclaringType) is { } binding)
            {
                return binding;
            }
        }

        return null;
    }

    /// <summary>
    /// 迭代器 / async 状态机上的 <c>&lt;&gt;1__state</c>。metadata 名可能被洗成
    /// <c>__1__state</c>，按协议片段认；对不上或不止一个就不猜。
    /// </summary>
    InstanceFieldBinding? FindStateField(
        TypeKey owner,
        TypeKey? contextDeclaringType = null)
    {
        foreach (var name in new[] { "<>1__state", "1__state", "_1__state", "__1__state" })
        {
            if (FindInstanceFieldByName(owner, name, contextDeclaringType) is { } binding)
            {
                return binding;
            }
        }

        if (FindClassFieldByIndex(owner, 0, contextDeclaringType) is { } first
            && CompilerGeneratedNames.IsStateMachineField(first.Key.Name)
            && first.Key.Name.Contains("1__state", StringComparison.Ordinal))
        {
            return first;
        }

        return null;
    }

    /// <summary>
    /// 值类型未装箱体积。libil2cpp <c>Il2CppTypeDefinitionSizes.instance_size</c>
    /// 含 <c>Il2CppObject</c> 头，这里已经把头减掉。量不到返回 <c>null</c>，
    /// 不得把某个 Unity 叶子的 <c>UIVertex=108</c> 写死。
    /// </summary>
    /// <summary>值类型的全部实例字段。表不完整时返回 null，调用方保持原存储。</summary>
    IReadOnlyList<(long Offset, InstanceFieldBinding Field)>? CompleteUnboxedInstanceFields(
        TypeKey owner,
        TypeKey? contextDeclaringType = null) => null;

    /// <summary>
    /// 类型是不是不含任何实例字段的空结构体（ISO C++ / IL2CPP 中占 1 字节，AAPCS64 按单字节寄存器传递/返回）。
    /// 在值特化泛型体里，开放类型形参 <c>T</c> 按当前实例实参判断。
    /// </summary>
    bool IsEmptyValueType(TypeKey owner, TypeKey? contextDeclaringType = null) =>
        IsValueType(owner, contextDeclaringType) == true
        && CompleteUnboxedInstanceFields(owner, contextDeclaringType) is { Count: 0 };

    int? UnboxedInstanceSize(
        TypeKey owner,
        TypeKey? contextDeclaringType = null) =>
        null;

    /// <summary>
    /// 类型是不是值类型（父类是 <c>System.ValueType</c> / <c>System.Enum</c>）。
    /// 数组元素的步长靠它区分：值类型按实例布局，引用类型是一枚指针。
    /// 事实不足返回 <c>null</c>。
    /// </summary>
    bool? IsValueType(TypeKey owner, TypeKey? contextDeclaringType = null) => null;

    /// <summary>
    /// 值类型的全部实例字段（按布局顺序，带相对起点的位移与类型）。不是值类型、定义不唯一、事实不足返回 <see langword="null"/>。
    /// 逐字段拷贝是不是整颗拷贝，要看抄到的字段是不是正好这些；两个值类型能不能按同一块存储互看，要看位移与类型对不对得上。
    /// </summary>
    ImmutableArray<ValueTypeField>? ValueTypeInstanceFields(TypeKey owner, TypeKey? contextDeclaringType = null) => null;

    /// <summary>
    /// <paramref name="type"/> 的实例能不能当 <paramref name="target"/> 用：同一定义，或在它的超类型闭包里
    /// （基类链、各环声明的接口、数组协变）。两边都要在 metadata 里查得到、链上没有断；算不出返回 <see langword="null"/>。
    /// </summary>
    bool? IsAssignableTo(TypeKey type, TypeKey target, TypeKey? contextDeclaringType = null) => null;

    /// <summary>
    /// 几个引用类型的最小公共超类型（不是 <c>object</c> 的那个）；说不清或只剩 <c>object</c> 返回 <see langword="null"/>。
    /// </summary>
    TypeKey? CommonSupertype(
        IReadOnlyList<TypeKey> types,
        TypeKey? contextDeclaringType = null) => null;

    /// <summary>
    /// 几个引用类型的最小公共超类型（不是 <c>object</c> 的那个）；若提供使用点逆变上界 <paramref name="requiredUpperBounds"/>，
    /// 优先收敛到同时满足所有使用点上界的极小公共超类型（如公共接口 <c>IUseable</c>）。默认委托给二参重载，确保仅实现二参重载的类型自动兼容三参查询。
    /// </summary>
    TypeKey? CommonSupertype(
        IReadOnlyList<TypeKey> types,
        TypeKey? contextDeclaringType,
        IReadOnlyList<TypeKey>? requiredUpperBounds) =>
        CommonSupertype(types, contextDeclaringType);

    /// <summary>
    /// 当前方法上类型形参 <paramref name="parameter"/>（键里只有名字的 <c>T</c>）的类约束：共享实现里 T 上的字段与虚调用
    /// 按它的布局与 vtable 编出来。没有类约束时为空。
    /// </summary>
    TypeKey? ConstraintClassOf(TypeKey parameter) => null;

    /// <summary>
    /// 当前方法上类型形参 <paramref name="parameter"/> 的实参是不是只能是值类型（<c>where T : struct / unmanaged / Enum</c>：
    /// 约束表里有 <c>System.ValueType</c> 或 <c>System.Enum</c>）。这种形参不能按引用类型实例化。
    /// </summary>
    bool HasValueTypeConstraint(TypeKey parameter) => false;

    /// <summary>metadata 的类型标志里是不是接口；不认识这个类型时返回 null。</summary>
    bool? IsInterface(TypeKey type, TypeKey? contextDeclaringType = null) => null;

    /// <summary>metadata 的类型标志里是不是抽象类（ECMA-335 TypeAttributes.Abstract 0x80）；不认识这个类型时返回 null。</summary>
    bool? IsAbstractType(TypeKey type, TypeKey? contextDeclaringType = null) => null;

    /// <summary>
    /// 按 metadata 实例字段图判断值类型 <paramref name="type"/> 的内存布局是否随开放/完全共享泛型参数变化。
    /// 返回 <see langword="null"/> 表示当前无 metadata 视图，调用方退回 <see cref="FullySharedGenericAbi.LayoutVariesWithShared(TypeKey)"/>。
    /// </summary>
    bool? LayoutVariesWithGenericParameter(TypeKey type, TypeKey? contextDeclaringType = null) => null;

    /// <summary>
    /// 偏移不是任何字段的起点、却落在某个值类型字段的体积之内时，返回包住它的那个字段，
    /// 并给出该字段自己的起点。<c>ldr x8, [this, #120]</c> 读的是 <c>this.price.hiddenValue</c>：
    /// <c>price</c> 在 112、体积 24。事实不足（没体积、不是值类型）返回 <c>null</c>。
    /// </summary>
    InstanceFieldBinding? FindEnclosingValueField(
        TypeKey owner,
        long offset,
        out long fieldOffset,
        TypeKey? contextDeclaringType = null)
    {
        if (ValueTypeInstanceFields(owner, contextDeclaringType) is { Length: > 0 } fields)
        {
            for (var i = fields.Length - 1; i >= 0; i--)
            {
                var f = fields[i];
                if (f.Offset <= offset
                    && f.Type is TypeConstraint.ManagedValue { Type: var inner }
                    && UnboxedInstanceSize(inner, contextDeclaringType) is > 0 and var size
                    && offset < f.Offset + size)
                {
                    fieldOffset = f.Offset;
                    return new InstanceFieldBinding(f.Key, f.Type);
                }
            }
        }

        fieldOffset = 0;
        return null;
    }

    /// <summary>metadata 的方法标志是否带 ECMA-335 <c>MethodAttributes.PinvokeImpl</c>（<c>0x2000</c>，即 <c>[DllImport]</c> <c>extern</c> 方法）。</summary>
    bool IsPInvokeMethod(MethodKey method) => false;
}

/// <summary>容器写入的登记口（镜像级事实由适配器持有，跨方法累加）。</summary>
public interface IContainerElementSink
{
    void ObserveContainerElement(FieldKey container, TypeConstraint element);

    TypeConstraint? ContainerElementTypeOf(FieldKey container);
}

/// <summary>
/// 按方法键取 metadata 里的返回类型，并把声明类型的类型形参换成键上带的实参：
/// <c>List&lt;ItemTileSlot&gt;.GetEnumerator()</c> 返回 <c>List&lt;ItemTileSlot&gt;.Enumerator</c>，
/// 不是共享形里的 <c>Enumerator&lt;object&gt;</c>。找不到唯一方法、或返回类型里还有换不掉的形参时返回 <see langword="null"/>。
/// </summary>
public interface IMethodReturnTypeLookup
{
    TypeConstraint? MethodReturnType(MethodKey method);

    /// <summary>直接按值返回 VAR 或 MVAR 时，取声明作用域中的类型形参，保留类与方法的区别。</summary>
    TypeKey? DeclaredReturnParameter(MethodKey method) => null;

    /// <summary>同 <see cref="MethodReturnType"/>，实参可以是调用方自己的类型形参（rgctx 里的 <c>CreateInstance&lt;G&gt;</c> 返回 G）。</summary>
    TypeConstraint? MethodReturnTypeInScope(MethodKey method) => null;

    /// <summary>把接收者上的泛型实参代进返回类型。没有这张表时不猜。</summary>
    TypeConstraint? MethodReturnTypeExact(MethodKey method, TypeKey receiver) => null;

    /// <summary>
    /// <paramref name="type"/>（泛型实例）的超类型闭包里 <paramref name="definition"/> 那个泛型定义的闭合实例：
    /// <c>IGrouping&lt;Vector3, KeyValuePair&lt;Vector3, int&gt;&gt;</c> 实现 <c>IEnumerable&lt;KeyValuePair&lt;Vector3, int&gt;&gt;</c>。
    /// 闭包求不出、没有或有不止一种实例化时为空。
    /// </summary>
    TypeKey? ClosedSupertype(TypeKey type, TypeKey definition) => null;

    /// <summary>
    /// 返回类型的定义（GENERICINST 取泛型定义，不代换实参）。共享泛型的调用点（<c>Task&lt;object&gt;::GetAwaiter</c>）
    /// 常常没有可代换的实参，但「返回的是哪个类型定义」足够回答布局问题。
    /// </summary>
    TypeKey? MethodReturnTypeDefinition(MethodKey method) => null;

    /// <summary>
    /// 声明的返回类型里用到了声明类型的类型形参（<c>TValue get_Current()</c>、<c>ValueCollection&lt;TKey, TValue&gt; get_Values()</c>）：
    /// 返回什么全由接收者是哪份实例决定。调用点记下的类型要是来自同一定义的别的实例（相同代码折叠、完全共享的代表实例），
    /// 光看形状认不出——<c>Enumerator&lt;long, long&gt;.Current</c> 记成的 <c>long</c> 就是一个普通的 long。
    /// </summary>
    bool ReturnTypeVariesWithInstance(MethodKey method) => false;

    /// <summary>
    /// 声明的返回类型里没有任何类型形参（VAR / MVAR 都没有）时，就是那个类型：返回什么与实例无关。
    /// <c>object GetData&lt;T&gt;(string key)</c> 返回的是源码里写的 object，不是擦掉的 T——共享实现的 C++ 签名和代换过的
    /// 签名里两者都是 <c>Il2CppObject*</c> / object，分不出来，只有定义自己的 Il2CppType 说得清。带类型形参、或查不到方法时为空。
    /// </summary>
    TypeConstraint? FixedReturnType(MethodKey method) => null;

    /// <summary>
    /// 形参类型，类型形参按 <paramref name="method"/> 的声明类型 / 方法类型实参代换。共享泛型的调用点只带擦过的实参
    /// （枚举键擦成 int、引用擦成 object），按接收者的静态类型重新代换才是源码里的签名。代换不了时为空。
    /// </summary>
    ImmutableArray<TypeConstraint>? MethodParameterTypes(MethodKey method) => null;

    /// <summary>同 <see cref="MethodParameterTypes"/>，实参可以是调用方自己的类型形参、或含它们的实例（<c>self.core</c> 是
    /// <c>UniTaskCompletionSourceCore&lt;ValueTuple&lt;int, T1, T2&gt;&gt;</c>，<c>TrySetResult</c> 的形参就是那颗元组）。</summary>
    ImmutableArray<TypeConstraint>? MethodParameterTypesInScope(MethodKey method) => null;

    /// <summary>元数据里方法是不是静态方法；找不到唯一方法时为空。</summary>
    bool? MethodIsStatic(MethodKey method) => null;
}

/// <summary>Direct by-value VAR or MVAR in the callee's declaration, before substitution.</summary>
internal interface IParameterSlotLookup
{
    ScopedGenericParameter? ParameterSlot(MethodKey target, int argumentCount, int index);
}

/// <summary>
/// 按声明类型 + 用户实参个数取唯一实例 <c>.ctor</c> 的形参类型。
/// metadata 里构造器不含 <c>this</c>（il2cpp 2020–6000 都是这样），
/// 个数对不上或同 arity 有重载时返回 <see langword="null"/>，不猜。
/// </summary>
public interface IConstructorSignatureLookup
{
    ImmutableArray<TypeConstraint>? ConstructorParameterTypes(
        TypeKey owner,
        int argumentCount);

    /// <summary>
    /// 有没有 <paramref name="argumentCount"/> 个用户形参的实例 <c>.ctor</c>（同 arity 的重载也算有）。
    /// 类型在 metadata 里对不上唯一定义时返回 <see langword="null"/>。
    /// </summary>
    bool? HasInstanceConstructor(TypeKey owner, int argumentCount) => null;

    /// <summary><paramref name="from"/> 到 <paramref name="to"/> 有用户定义的转换运算符（声明在其中任一个类型上）。</summary>
    bool HasConversionOperator(TypeKey from, TypeKey to) => false;

    /// <summary><paramref name="owner"/> 的唯一 <paramref name="argumentCount"/> 元实例构造器在 <paramref name="context"/> 处是否直接可见。</summary>
    bool CanCallUniqueConstructorDirectly(TypeKey owner, int argumentCount, TypeKey context) => true;
}

/// <summary>
/// 值类型的平凡构造器：<paramref name="arity"/> 元的实例构造器唯一，体里只有「第 k 个形参原样写进 this 的一个字段」各一次。
/// 给出每个形参写进的字段（按形参位置）；不平凡、有重载、提升不出体时返回 <see langword="null"/>。
/// </summary>
public interface ITrivialConstructorLookup
{
    ImmutableArray<FieldKey>? TrivialConstructorFields(TypeKey owner, int arity);
}

/// <summary>
/// 值类型按字段声明顺序（即 il2cpp 布局顺序）取第 N 个实例字段。
/// <c>ldp</c> 拆出来的 <c>load.compound_part(v, i)</c> 就是这个下标，不是某个游戏的字段名。
/// </summary>
public interface IValueTypePartLookup
{
    InstanceFieldBinding? FindInstanceFieldByLayoutIndex(
        TypeKey owner,
        int index,
        TypeKey? contextDeclaringType = null);
}

/// <summary>
/// 按「宿主类型 + 静态存储偏移」找回字段。il2cpp 取静态字段是
/// <c>klass-&gt;static_fields + offset</c>（<c>vm/Field.cpp</c>），语义层看到的是
/// <c>load.unknown(load.unknown(metadata.type:T, static_fields), fieldOff)</c>。
/// </summary>
public interface IStaticFieldLookup
{
    /// <summary>
    /// 画像量出的 <c>Il2CppClass.static_fields</c> 位移。量不到就不认这条链。
    /// </summary>
    long? StaticFieldsDisplacement { get; }

    /// <summary>
    /// 画像量出的 <c>Il2CppDefaults.string_class</c>。2020.3 是 136，2021–6000 是 144。
    /// codegen 读 <c>string.Empty</c> 经常是
    /// <c>defaults-&gt;string_class-&gt;static_fields-&gt;Empty</c>，不是 TypeInfo 槽。
    /// 量不到就不收。和 <c>Il2CppClass</c> 上同号的字段不是一回事。
    /// </summary>
    long? DefaultsStringClassDisplacement => null;

    /// <summary>
    /// <c>Il2CppDefaults</c> 上某个 <c>*_class</c> 槽对应的密封类型。
    /// 位移随 Unity 版本变，对不上返回 <c>null</c>。
    /// </summary>
    TypeKey? DefaultsClassAt(long offset) => null;

    /// <summary>
    /// 画像量出的 <c>Il2CppClass.cast_class</c> 位移。枚举/值类型装箱走
    /// <c>Box(type-&gt;cast_class, &amp;value)</c>；量不到就不折这条链。
    /// </summary>
    long? CastClassDisplacement => null;

    /// <summary>
    /// 画像量出的 <c>Il2CppClass.typeHierarchy</c>。内联 <c>IsInstClass</c> /
    /// <c>CastclassClass</c> 会读这张表；量不到就不折那条链。
    /// </summary>
    long? TypeHierarchyDisplacement => null;

    /// <summary>
    /// 画像量出的 <c>Il2CppClass.typeHierarchyDepth</c>。
    /// </summary>
    long? TypeHierarchyDepthDisplacement => null;

    /// <summary>
    /// 画像量出的 <c>MethodInfo.klass</c>。共享泛型的隐藏 <c>MethodInfo*</c>
    /// 走 <c>method-&gt;klass</c> 才到膨胀类；量不到就不跟这条链。
    /// </summary>
    long? MethodInfoKlassDisplacement => null;

    /// <summary>
    /// 画像量出的 <c>Il2CppClass.rgctx_data</c>。
    /// </summary>
    long? ClassRgctxDataDisplacement => null;

    /// <summary>
    /// 画像量出的 <c>MethodInfo.rgctx_data</c>。泛型方法（method_inst）走这条，
    /// 不是 <c>klass-&gt;rgctx_data</c>。
    /// </summary>
    long? MethodInfoRgctxDataDisplacement => null;

    /// <summary>
    /// 画像量出的 <c>MethodInfo.methodPointer</c>。共享泛型 / constrained 的
    /// <c>InvokerMethod</c> 第一格是这个指针；量不到就不按位移认。
    /// </summary>
    long? MethodInfoMethodPointerDisplacement => null;

    /// <summary>
    /// 画像量出的 <c>MethodInfo.invoker_method</c>。2020 在 +8，2021+ 在 +16。
    /// <c>call.indirect</c> 的 blr 目标经常是 <c>load(method, 此位移)</c>。
    /// </summary>
    long? MethodInfoInvokerMethodDisplacement => null;

    /// <summary>
    /// 画像量出的 <c>MethodInfo.virtualMethodPointer</c>。2020 没有这个域。
    /// </summary>
    long? MethodInfoVirtualMethodPointerDisplacement => null;

    /// <summary>
    /// 目标 Unity 版本的 InvokerMethod 协议是否带独立 <c>void* returnValue</c> 指针（2020.1–2021.1 为 false，2021.2–6000.6 为 true）。
    /// 必须由画像显式判定，不可把 2021.1 的 <c>virtualMethodPointer</c> 错当成 5 参 Invoker。
    /// </summary>
    bool? MethodInfoInvokerHasReturnPointer => null;

    /// <summary>
    /// 目标指针宽度。RGCTX 槽是 <c>i * pointerSize</c>；没有就不按槽下标剥。
    /// </summary>
    long? PointerSize => null;

    /// <summary>
    /// 画像量出的 <c>Il2CppClass.interface_offsets_count</c> / <c>interfaceOffsets</c> / <c>vtable</c>：
    /// 内联的接口慢路径与虚派发从 klass 上读的位移。只用来判定"这个局部被当 klass 用"。
    /// </summary>
    long? InterfaceOffsetsCountDisplacement => null;

    long? InterfaceOffsetsDisplacement => null;

    long? VtableDisplacement => null;

    /// <summary>
    /// 画像量出的 <c>Il2CppClass.stack_slot_size</c>。2022+ 的
    /// <c>il2cpp_codegen_sizeof</c> 就是读这个域；2020/2021 没有，量不到
    /// 就不按「开 T 的栈槽」收，绝不能把 2022 的 252 套到
    /// <c>actual_size</c> 上。
    /// </summary>
    long? ClassStackSlotSizeDisplacement => null;

    /// <summary>
    /// 画像量出的 <c>Il2CppClass.instance_size</c>。2021 的 sizeof 是
    /// <c>instance_size - sizeof(Il2CppObject)</c>，不是 <c>stack_slot_size</c>。
    /// </summary>
    long? ClassInstanceSizeDisplacement => null;

    /// <summary>
    /// 画像量出的 <c>Il2CppClass.fields</c>。<c>FieldInfo*</c> 数组；共享泛型
    /// 读实例字段是 <c>get_instance_field_data_pointer(obj, &amp;klass-&gt;fields[i])</c>。
    /// 2020–6000 都有这个域，量不到就不按字段表下标收。
    /// </summary>
    long? ClassFieldsDisplacement => null;

    /// <summary>画像量出的 <c>Il2CppClass.parent</c>（共享泛型沿基类取继承字段 <c>klass-&gt;parent-&gt;fields[i]</c>）。</summary>
    long? ClassParentDisplacement => null;

    /// <summary>
    /// 画像量出的 <c>Il2CppClass.name</c>。TypeInfo 上这一读是
    /// <c>typeof(T).Name</c>，不是数组下标。量不到就不按名字收。
    /// </summary>
    long? ClassNameDisplacement => null;

    /// <summary>
    /// 画像量出的 <c>Il2CppClass.namespaze</c>（源码头就是这个拼写）。
    /// TypeInfo 上这一读是 <c>typeof(T).Namespace</c>。量不到就不按命名空间收。
    /// </summary>
    long? ClassNamespaceDisplacement => null;

    /// <summary>
    /// 画像量出的 <c>Il2CppClass.element_class</c>。内联 UnBox 比较的是
    /// <c>obj-&gt;klass-&gt;element_class</c> 和 <c>typeof(T)-&gt;element_class</c>。
    /// 量不到就不按这条守卫收。
    /// </summary>
    long? ClassElementClassDisplacement => null;

    /// <summary>
    /// 画像量出的 <c>Il2CppClass.element_size</c>。完整泛型共享的数组元素地址是
    /// <c>arr + kIl2CppSizeOfArray + i * arr-&gt;klass-&gt;element_size</c>；量不到就不按下标收。
    /// </summary>
    long? ClassElementSizeDisplacement => null;

    /// <summary>
    /// 声明类型上恰好一个 const 字段，类型和 <paramref name="valueType"/> 对得上。
    /// il2cpp 把 <c>AD_RATE.ToString()</c> 编成先装箱再调 <c>object.ToString</c>，
    /// 槽上的立即数经常在 SSA 里就被 DCE 掉；metadata 里的字面量字段还在。
    /// 对不上或不止一个返回 <c>null</c>。
    /// </summary>
    InstanceFieldBinding? UniqueLiteralField(TypeKey owner, TypeKey valueType) => null;

    /// <summary>
    /// 画像量出的 <c>sizeof(FieldInfo)</c>。下标是
    /// <c>(ptr - klass-&gt;fields) / sizeof(FieldInfo)</c>；量不到或为 0 就不除。
    /// </summary>
    long? FieldInfoSize => null;

    /// <summary>
    /// 画像量出的 <c>FieldInfo.offset</c>。内联
    /// <c>instance + field-&gt;offset</c> 时用；量不到就只认 helper 调用形。
    /// </summary>
    long? FieldInfoOffsetDisplacement => null;

    /// <summary>画像量出的 <c>FieldInfo.parent</c>（静态字段 <c>field-&gt;parent-&gt;static_fields + field-&gt;offset</c>）。</summary>
    long? FieldInfoParentDisplacement => null;

    /// <summary>
    /// 画像量出的 <c>Il2CppClass.byval_arg</c>。开放 T 的 valuetype 位在
    /// <c>byval_arg.valuetype</c>（<c>Il2CppType</c> 打包字的符号位）。
    /// </summary>
    long? ClassByvalArgDisplacement => null;

    /// <summary>
    /// 画像量出的 <c>Il2CppType.valuetype</c> 在类型字里的位移。和
    /// <see cref="ClassByvalArgDisplacement"/> 相加才是 klass 上那一读。
    /// </summary>
    long? TypeValuetypeDisplacement => null;

    /// <summary>
    /// <c>klass-&gt;byval_arg.valuetype</c> 所在字相对 klass 的位移。
    /// 2020–6000 的 <c>Il2CppType</c> 都把 valuetype 放在 32 位打包字的 MSB，
    /// 所以 <c>(int32)load(klass, 此位移) &lt; 0</c> 就是「T 是值类型」。
    /// </summary>
    long? ClassValueTypeWordDisplacement =>
        ClassByvalArgDisplacement is { } byval && TypeValuetypeDisplacement is { } valuetype
            ? byval + valuetype
            : null;

    /// <summary>
    /// 画像量出的 <c>Il2CppDelegate.target</c>。源码里的
    /// <c>handler.Target</c> 就是这一读；量不到就不按委托目标收。
    /// </summary>
    long? DelegateTargetDisplacement => null;

    /// <summary>
    /// 当前方法 CodeGenModule RGCTX 表的第 <paramref name="slotIndex"/> 项。
    /// libil2cpp <c>GenericMethod::InflateRGCTXLocked</c> 用
    /// <c>methodDefinition-&gt;token</c> 填 <c>method-&gt;rgctx_data</c>。
    /// 量不到或 token 对不上就返回 <c>null</c>，不许按槽下标猜，也不许拿
    /// <c>klass-&gt;rgctx_data</c> 那张表来凑。
    /// </summary>
    MetadataUsageBinding? FindRgctxSlot(MethodKey method, int slotIndex) => null;

    int RgctxSlotCount(MethodKey method) => 64;

    /// <summary>
    /// 当前类型 CodeGenModule RGCTX 表的第 <paramref name="slotIndex"/> 项。
    /// libil2cpp <c>Class::InitLocked</c> 用 <c>klass-&gt;token</c> 填
    /// <c>klass-&gt;rgctx_data</c>，和 <see cref="FindRgctxSlot"/> 不是同一张表。
    /// 2020–6000 都是这个约定。量不到或类型 token 对不上就返回 <c>null</c>。
    /// </summary>
    MetadataUsageBinding? FindClassRgctxSlot(TypeKey owner, int slotIndex) => null;

    int ClassRgctxSlotCount(TypeKey owner) => 64;

    /// <summary>
    /// 画像量出的 <c>Il2CppObject</c> 体积。Unity 的 <c>m_CachedPtr</c> 紧跟对象头；
    /// 量不到就不按头大小去认假空，绝不写死 16/32。
    /// </summary>
    long? ObjectHeaderSize => null;

    InstanceFieldBinding? FindStaticField(TypeKey owner, long offset);

    /// <summary>静态字段在 <c>klass-&gt;static_fields</c> 里的偏移（与 <see cref="FindStaticField(TypeKey, long)"/> 同一坐标）；说不清时为空。</summary>
    long? StaticFieldOffset(FieldKey field) => null;

    /// <summary>
    /// 宿主类型静态存储（<c>klass-&gt;static_fields</c>）里的全部字段，坐标与 <see cref="FindStaticField(TypeKey, long)"/> 相同。
    /// 有占这块存储的字段说不清偏移或类型就返回 null——调用方据此判断「这几个字节不属于任何字段」，表不完整时不能下这个结论。
    /// 字面量常量与 ThreadStatic 不占这块存储，不在表里。
    /// </summary>
    ImmutableArray<ValueTypeField>? CompleteStaticFields(TypeKey owner) => null;

    /// <summary>
    /// 嵌套编译器类型（<c>&lt;&gt;c</c>）会撞名。宿主方法的声明类型能唯一钉住
    /// 外层时再查一次；默认仍走 <see cref="FindStaticField(TypeKey, long)"/>。
    /// </summary>
    InstanceFieldBinding? FindStaticField(
        TypeKey owner,
        long offset,
        TypeKey? contextDeclaringType) =>
        FindStaticField(owner, offset);

    /// <summary>
    /// ThreadStatic 字段的存储不在 <c>klass-&gt;static_fields</c>。
    /// metadata 偏移带 <c>THREAD_LOCAL_STATIC_MASK</c>（0x80000000，
    /// libil2cpp 2020–6000 <c>il2cpp-class-internals.h</c>），TLS 块内位移是
    /// <c>offset &amp; ~MASK</c>（<c>MetadataCache::GetFieldOffsetFromIndexLocked</c>）。
    /// codegen 走 <c>il2cpp_codegen_get_thread_static_data</c>，常被收成
    /// <c>new T()</c> 再 <c>load.unknown(..., tlsOff)</c>。对不上就返回
    /// <see langword="null"/>，不把普通静态字段或实例字段凑进来。
    /// </summary>
    InstanceFieldBinding? FindThreadStaticField(
        TypeKey owner,
        long offset,
        TypeKey? contextDeclaringType = null) =>
        null;

    /// <summary>
    /// 该类型是否声明了 ThreadStatic 字段。codegen 的
    /// <c>get_thread_static_data</c> 常被收成未读的 <c>new T()</c>；
    /// 只有宿主类型真有 TLS 槽时才能把那句分配当残留删掉。
    /// 默认没有——不得凭类型名猜。
    /// </summary>
    bool HasThreadStaticFields(TypeKey owner, TypeKey? contextDeclaringType = null) =>
        false;

    /// <summary>
    /// <c>klass-&gt;static_fields</c> 上相对 <paramref name="fieldName"/> 再偏
    /// <paramref name="delta"/> 个占用存储的静态字段。ARM64 <c>ldp x,x</c>
    /// 一次装两个相邻指针宽槽；对不上偏移或不是指针宽就返回
    /// <see langword="null"/>，不猜字段名，也不把中间隔了标量的邻居收进来。
    /// il2cpp 2020–6000 的静态布局都是这份偏移表。
    /// </summary>
    InstanceFieldBinding? FindAdjacentStaticField(
        TypeKey owner,
        string fieldName,
        int delta,
        TypeKey? contextDeclaringType = null) =>
        null;
}

/// <summary>
/// 按运行时槽地址找回 usage。lowering 时 <c>adrp; ldr [page,#off]</c>
/// 的页基址还在同一条访存上；jump table 落到中段之后，语义层只剩
/// <c>load.unknown(页常量, 位移)</c>。地址算法和 GOT 跟随与 lowering
/// 相同，对不上就返回 <c>null</c>，不许猜类型名。
/// </summary>
public interface IUsageAddressLookup
{
    MetadataUsageBinding? FindUsageAt(ulong address);
}

/// <summary>
/// <c>fieldRefs[index]</c> 指向的字段 RVA 初值。长度必须正好是调用方要的字节数。
/// </summary>
public interface IFieldInitializerData
{
    bool TryGet(int fieldRefIndex, int byteCount, out ReadOnlyMemory<byte> bytes);

    FieldKey? ResolveFieldRef(int fieldRefIndex) => null;
}

public sealed record InstanceFieldBinding(FieldKey Key, TypeConstraint Type)
{
    /// <summary>泛型定义视图保留源码里的 T。机器码访问的字段按闭合实例的实际类型量度。</summary>
    public TypeConstraint? StorageType { get; init; }
}

/// <summary>值类型的一个实例字段：键、相对值起点的位移、类型。</summary>
public sealed record ValueTypeField(FieldKey Key, int Offset, TypeConstraint Type);
