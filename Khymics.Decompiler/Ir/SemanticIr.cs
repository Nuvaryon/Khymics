using System.Collections.Immutable;
using System.Numerics;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Ir;

public enum UnknownKind
{
    Unspecified = 0,
    CallerSavedClobber,
    UnboundLiveIn,
    UndefinedLocal,
    UnsupportedOperation,
    Other
}

public abstract record SemanticExpression(TypeConstraint Type, EvidenceSet Evidence)
{
    public sealed record Constant(
        object? Value,
        TypeConstraint Type,
        EvidenceSet Evidence) : SemanticExpression(Type, Evidence)
    {
        /// <summary>调用前真写进实参寄存器的常数（<c>movi d3, #0</c>），和给没值的 lane 填的占位 0 不是一回事。</summary>
        public bool WrittenToRegister { get; init; }
    }

    public sealed record Parameter(
        int Index,
        string Name,
        TypeConstraint Type,
        EvidenceSet Evidence) : SemanticExpression(Type, Evidence);

    public sealed record Local(
        int Id,
        string? PreferredName,
        TypeConstraint Type,
        EvidenceSet Evidence) : SemanticExpression(Type, Evidence)
    {
        /// <summary>
        /// SSA 身份：降层时由一颗 SSA 值造出来的局部带着（哪个方法的来源事实, 值号）；别的局部为 0。
        /// 「这颗语义局部就是那颗 SSA 值」只凭它认（<see cref="Analysis.Origins.OriginScope.TryValue"/>），不凭编号碰巧落在 SSA 值表里、寄存器名又对得上——
        /// 后面的趟新起的局部（拆网时沿用原寄存器名）、并进来的被调方体里换过号的局部，编号都可能撞上本方法另一颗同名的 SSA 值。
        /// 身份里记着值号：<c>with { Id = … }</c> 换号之后自然对不上；新造的结点没有它。不参与相等比较（它不是这颗表达式「是什么」的一部分）。
        /// </summary>
        public long SsaIdentity { get; init; }

        // 状态机内联后同一存储可能还会从共享泛型访存恢复。和 SSA 来源一样不参与局部身份比较。
        internal Field? IteratorStorage { get; init; }

        // 分支事实只约束这一次读取。声明、拷贝等价类和重算均从未收窄的类型出发。
        internal sealed record ReadRefinement(int LocalId, long Identity, TypeConstraint Storage, TypeConstraint Tested);
        internal ReadRefinement? Refinement { get; init; }
        internal TypeConstraint StorageType => Refinement is { } proof && proof.LocalId == Id
            && proof.Identity == SsaIdentity && ReferenceEquals(Type, proof.Tested) ? proof.Storage : Type;

        internal Local WithoutRefinement() =>
            Refinement is null ? this : this with { Type = StorageType, Refinement = null };

        internal Local AtRead(TypeConstraint tested) =>
            this with { Type = tested, Refinement = new(Id, SsaIdentity, StorageType, tested) };

        public bool Equals(Local? other) =>
            other is not null
            && EqualityContract == other.EqualityContract
            && Id == other.Id
            && string.Equals(PreferredName, other.PreferredName, StringComparison.Ordinal)
            && TypeConstraintShape.Same(Type, other.Type);

        public override int GetHashCode() =>
            HashCode.Combine(EqualityContract, Id, PreferredName, TypeConstraintShape.Hash(Type));

        /// <summary>文本形式也不带身份记号（有的趟拿记录的文本当键 / 排序依据，记号按方法分析的先后编号，带上它次序就跟着变）。</summary>
        protected override bool PrintMembers(System.Text.StringBuilder builder)
        {
            if (base.PrintMembers(builder))
            {
                builder.Append(", ");
            }

            builder.Append("Id = ").Append(Id).Append(", PreferredName = ").Append(PreferredName);
            return true;
        }
    }

    public sealed record Binary(
        string Operator,
        SemanticExpression Left,
        SemanticExpression Right,
        TypeConstraint Type,
        EvidenceSet Evidence) : SemanticExpression(Type, Evidence);

    public sealed record Unary(
        string Operator,
        SemanticExpression Operand,
        TypeConstraint Type,
        EvidenceSet Evidence) : SemanticExpression(Type, Evidence);

    /// <param name="ParameterTypes">
    /// 被调方法声明的形参类型，按位对应 <paramref name="Arguments"/>；解不出签名时为空。
    /// 实参在寄存器里的样子往往比这更粗（一律是 64 位整数），写出来要按这个转换。
    /// </param>
    /// <param name="StructureReturn">
    /// 大于 16 字节的聚合走 sret：调用前 <c>x8</c> 里是调用方栈上的结果槽。
    /// 返回值写在槽里，随后按这个地址的 load 就是字段。不是用户实参，发射时不写出来。
    /// </param>
    public sealed record Call(
        MethodKey? Method,
        string DisplayName,
        SemanticExpression? Receiver,
        ImmutableArray<SemanticExpression> Arguments,
        CallDispatch Dispatch,
        TypeConstraint Type,
        EvidenceSet Evidence,
        ImmutableArray<TypeConstraint> ParameterTypes = default,
        SemanticExpression? StructureReturn = null)
        : SemanticExpression(Type, Evidence)
    {
        /// <summary>
        /// 由内联访问器折回的调用（<see cref="Semantics.InlinedGetterFolding"/> /
        /// <see cref="Semantics.InlinedSetterFolding"/>）：二进制里只有一次字段读 / 写，
        /// 不是一次 <c>bl</c>。读一侧按纯加载处理，与 <see cref="Field"/> 同账。
        /// </summary>
        public InlinedAccessorKind InlinedAccessor { get; init; }

        /// <summary>内联访问器读写的那个实例字段（<see cref="InlinedAccessor"/> 为 None 时为空）。</summary>
        public FieldKey? InlinedField { get; init; }

        /// <summary>
        /// 隐藏 <c>MethodInfo*</c> 的来路不唯一：两条臂各装一个实例、汇合后调一次（<c>if (c) F&lt;A&gt;(); else F&lt;B&gt;();</c>，clang 把相同的尾巴合了）。
        /// 这次调用说不清是哪个实例，记下装它的值，由 <see cref="Semantics.SunkCallSplitting"/> 拆回各臂。只活到那一趟。
        /// </summary>
        public SemanticExpression? HiddenMethodInfo { get; init; }

        /// <summary>
        /// 隐藏的 <c>MethodInfo*</c>（直接 ABI 的末个实参）按 AAPCS64 排在栈上（八个整型寄存器被 this 和形参占满）：相对调用时 sp 的位移（NSAA）。
        /// 降层按被调方的签名算出来，这次调用是哪个实例还没定时记在这里：实例要到出参区的这一格里取
        /// （<see cref="Semantics.StackArgumentBinding.BindStackPassedInstances"/>）。出参区的写在落实参时已经收走的，写进这一格的那颗值
        /// 先挂在 <see cref="HiddenMethodInfo"/> 上（它只有一个来路，不是几条臂汇合来的，不归 <see cref="Semantics.SunkCallSplitting"/> 拆）。
        /// 定出实例、或者到那一趟之前还认不出来时去掉。
        /// </summary>
        public long? RuntimeMethodStackOffset { get; init; }

        /// <summary>The ABI's stack arguments, including a stack-passed method token, have explicit operands.</summary>
        public bool StackArgumentsBound { get; init; }

        /// <summary>
        /// <see cref="MethodKey.GenericArguments"/> 是证明出来的方法实例（形参类型、缓存类的类型实参、MethodSpec 的 method_inst），
        /// 不是按共享实现地址反查出来的擦除形态：实参是 <c>object</c> 时它就是 <c>object</c>（<c>params object[]</c> 的空实参
        /// <c>Array.Empty&lt;object&gt;()</c>），发射端照写。
        /// </summary>
        public bool GenericArgumentsProven { get; init; }

        /// <summary>
        /// 隐藏 <c>MethodInfo*</c> 实参证明的方法实例（MethodSpec 的 class_inst / method_inst）返回的闭合值类型：
        /// 共享实现 <c>Dictionary&lt;object, object&gt;.GetEnumerator</c> 这一次调用的是 <c>Dictionary&lt;string, string&gt;</c> 的实例，
        /// 返回 <c>Dictionary&lt;string, string&gt;.Enumerator</c>。值类型走寄存器还是 sret 由调用点定，降层不拿它改调用的类型；
        /// 给 sret 缓冲定型的趟读这里。
        /// </summary>
        public TypeKey? InstanceValueReturn { get; init; }

        /// <summary>
        /// 隐藏 <c>MethodInfo*</c> 的 usage 说的方法实例（MethodSpec）：声明类型的实参、方法实参都在键上
        /// （<c>StateTuple.Create&lt;WhenAllPromise&lt;T1, T2&gt;, UniTask&lt;T1&gt;.Awaiter&gt;</c>）。
        /// 机器码按共享签名收实参（随 T 变的值一律传地址），所以折出调用时形参类型留着定义的 <c>T</c>——按地址传值的那套值模型靠它认；
        /// 值模型处理完之后 <see cref="Semantics.GenericReceiverSignatureTyping"/> 按这把键把形参和返回值换成实例的。
        /// </summary>
        public MethodKey? UsageInstance { get; init; }

        /// <summary>约束虚调用协议给出的接收者类型。方法所属接口及接收者表达式的表面类型都不能替代它。</summary>
        public TypeKey? ConstrainedType { get; init; }

        /// <summary>
        /// 这次调用的声明类型，按调用点的实例：usage（MethodSpec）写明了声明类型的实参、又和方法键是同一个定义时，是那个闭合类型
        /// （<c>ValueTuple&lt;T7&gt;..ctor</c>——方法键是按名字查出来的定义，只有 <c>ValueTuple`1</c>）；否则就是方法键上的声明类型。
        /// 实例方法的接收者指着的那颗值、构造出来的那颗值是这个类型。没有方法键时为空。
        /// </summary>
        public TypeKey? DeclaringInstance =>
            Method is not { DeclaringType: var declaring }
                ? null
                : UsageInstance is { DeclaringType: { IsConstructed: true } instance } && TypeKey.SameDefinition(instance, declaring)
                    ? instance
                    : declaring;

        /// <summary>
        /// 被调方的机器码读不读接收者那颗寄存器（它的入口上 x0 是不是活的）：false 是不读——链接时的死实参消除之后调用点不再给 this 准备值，
        /// 寄存器里是什么对这次调用没有意义；true 是读，寄存器里的就是接收者；null 是不知道（间接调用、没有被调方的机器码）。
        /// 降层按被调方的入口定，之后的趟不改它。按类型 / 形状认「接收者是垃圾」的趟靠它把住：被调方读 this 时类型看着不对是定型的事，不能换接收者。
        /// </summary>
        public bool? ReceiverRead { get; init; }

        /// <summary>
        /// 比较 + 选择收成的 <c>Min</c> / <c>Max</c>：实参按「比较成立时取的那一臂在前」排（<c>Mathf.Min(a, b)</c> 就是
        /// <c>a &lt; b ? a : b</c>，含 NaN 都与选择逐位相同；源码 <c>Mathf.Min(x, minX)</c> 内联成 <c>minX &gt; x ? x : minX</c>），
        /// 这里记被限的那颗值（不是界）是第几个实参。夹取的合成（<c>Max(Min(v, hi), lo)</c> → <c>Clamp(v, lo, hi)</c>）按它认 v，
        /// 不按位置。源码里的调用、按指令（<c>fmin</c> / <c>smax</c>）造的为空：照旧按第 0 个算。
        /// </summary>
        public int? LimitedArgument { get; init; }

        /// <summary>
        /// 原生被调入口是否为完全泛型共享体（<c>__Il2CppFullySharedGenericType</c> / FGS 泛型委托 <c>Invoke</c>）：
        /// 用于双向 FGS 解包引擎在普通（非 FGS）调用方中也精准解包 FGS 栈槽参数与 <c>il2cppRetVal</c> 返回缓冲。
        /// </summary>
        public bool IsFullySharedCallee { get; init; }

        /// <summary>
        /// 位 <c>i</c> 置 1 表示该 FGS 被调方的第 <c>i</c> 个实参在原生 ABI 中按 <c>void*</c> 数据指针传值（需对值类型实例解包临时栈槽）。
        /// 使用 <see cref="BigInteger"/> 支撑超过 64 个形参的共享泛型方法，同时保留低 64 位 <see cref="SharedGenericPointerParamMask"/> 兼容属性。
        /// </summary>
        private readonly BigInteger _sharedGenericPointerParamBits;

        public BigInteger SharedGenericPointerParamBits
        {
            get => _sharedGenericPointerParamBits;
            init => _sharedGenericPointerParamBits = value;
        }

        public ulong SharedGenericPointerParamMask
        {
            get => (ulong)(_sharedGenericPointerParamBits & ulong.MaxValue);
            init => _sharedGenericPointerParamBits =
                (_sharedGenericPointerParamBits & ~new BigInteger(ulong.MaxValue)) | value;
        }

        public bool HasSharedGenericPointerParams => !_sharedGenericPointerParamBits.IsZero;

        public bool IsSharedGenericPointerParam(int index) =>
            index >= 0 && (_sharedGenericPointerParamBits & (BigInteger.One << index)) != 0;

        public Call WithSharedGenericPointerParam(int index, bool isPointer = true)
        {
            ArgumentOutOfRangeException.ThrowIfNegative(index);
            var bit = BigInteger.One << index;
            var next = isPointer
                ? (_sharedGenericPointerParamBits | bit)
                : (_sharedGenericPointerParamBits & ~bit);
            return this with { SharedGenericPointerParamBits = next };
        }
    }

    public sealed record Field(
        FieldKey Key,
        SemanticExpression? Receiver,
        bool IsStatic,
        TypeConstraint Type,
        EvidenceSet Evidence) : SemanticExpression(Type, Evidence);

    public sealed record ArrayElement(
        SemanticExpression Array,
        SemanticExpression Index,
        TypeConstraint Type,
        EvidenceSet Evidence,
        SemanticExpression? Second = null) : SemanticExpression(Type, Evidence)
    {
        /// <summary>三维及以上多维数组（<c>T[,,]</c>…）第 3 维起的各维下标；1D/2D 为空。</summary>
        public ImmutableArray<SemanticExpression> ExtraIndices { get; init; } = [];

        public int Rank =>
            1 + (Second is not null ? 1 : 0) + (ExtraIndices.IsDefaultOrEmpty ? 0 : ExtraIndices.Length);

        public IEnumerable<SemanticExpression> Indices =>
            Second is null
                ? ExtraIndices.IsDefaultOrEmpty ? [Index] : [Index, .. ExtraIndices]
                : ExtraIndices.IsDefaultOrEmpty ? [Index, Second] : [Index, Second, .. ExtraIndices];
    }

    /// <summary>一等 <c>stackalloc T[count]</c> 表达式，替代脆弱的 <c>sp - ((n + 15) &amp; ~15)</c> 原始算术。</summary>
    public sealed record StackAlloc(
        TypeConstraint ElementType,
        SemanticExpression Count,
        TypeConstraint Type,
        EvidenceSet Evidence) : SemanticExpression(Type, Evidence);

    /// <summary>一等非托管指针解引用 <c>*ptr</c>。</summary>
    public sealed record Dereference(
        SemanticExpression Pointer,
        TypeConstraint Type,
        EvidenceSet Evidence) : SemanticExpression(Type, Evidence);

    /// <summary>一等取地址表达式 <c>&amp;target</c>。</summary>
    public sealed record AddressOf(
        SemanticExpression Target,
        TypeConstraint Type,
        EvidenceSet Evidence) : SemanticExpression(Type, Evidence);

    public sealed record NewObject(
        TypeKey ObjectType,
        ImmutableArray<SemanticExpression> Arguments,
        TypeConstraint Type,
        EvidenceSet Evidence,
        ImmutableArray<TypeConstraint> ParameterTypes = default) : SemanticExpression(Type, Evidence)
    {
        /// <inheritdoc cref="Call.StackArgumentsBound"/>
        public bool StackArgumentsBound { get; init; }

        /// <summary>
        /// 非空时是对象初始化器 <c>new T { Members[i] = Arguments[i] }</c>：值类型不调构造器，从零开始按顺序写这些字段；
        /// 引用类型（<see cref="Structuring.StructuredObjectInitializerPass"/>）先调无参构造器，再按顺序写。
        /// <see cref="ParameterTypes"/> 是各成员的类型。成员值仍放在 <see cref="Arguments"/> 里，遍历与改写照常经过它们。
        /// </summary>
        public ImmutableArray<FieldKey> Members { get; init; }

        /// <summary>
        /// 非空时是集合初始化器 <c>new T(…) { a, { b, c }, … }</c>：构造之后按顺序对每一项调一次 Add。各项的实参依次接在构造实参之后
        /// 放在 <see cref="Arguments"/> 里（遍历与改写照常经过它们），<see cref="ParameterTypes"/> 同样接上各项 Add 的形参类型；
        /// 这里按顺序记每一项调的方法和实参个数，构造实参是 <see cref="Arguments"/> 去掉各项之后前面剩下的那些。
        /// </summary>
        public ImmutableArray<CollectionInitializerItem> CollectionItems { get; init; }

        /// <summary>
        /// 初始化器的形式是不是一样：同样的成员（对象初始化器）、同样的项（集合初始化器）。实参只是各成员 / 各项的值，
        /// 类型和实参逐个相同而成员不同的两次构造（<c>new T { a = v }</c> 与 <c>new T { b = v }</c>）不是同一个表达式：
        /// 手写的判等比完类型和实参还要问这一条。
        /// </summary>
        public bool SameInitializerForm(NewObject other) =>
            SameItems(Members, other.Members) && SameItems(CollectionItems, other.CollectionItems);

        private static bool SameItems<T>(ImmutableArray<T> left, ImmutableArray<T> right) =>
            left.IsDefaultOrEmpty ? right.IsDefaultOrEmpty : !right.IsDefaultOrEmpty && left.SequenceEqual(right);
    }

    public sealed record NewArray(
        TypeKey ElementType,
        SemanticExpression Length,
        TypeConstraint Type,
        EvidenceSet Evidence) : SemanticExpression(Type, Evidence)
    {
        /// <summary>
        /// 多维数组（<c>T[,]</c>，il2cpp 的 <c>GenArrayNew(klass, dimensions)</c>）第 2 维起的各维长度；
        /// 一维数组为空。<see cref="Length"/> 始终是第 1 维。
        /// </summary>
        public ImmutableArray<SemanticExpression> ExtraLengths { get; init; } = [];

        /// <summary>
        /// 数组初始化器 <c>new T[] { e0, e1, … }</c> 的各元素，按下标序；没有初始化器时为空。
        /// 只用于一维数组，元素个数等于 <see cref="Length"/> 的常量值。
        /// </summary>
        public ImmutableArray<SemanticExpression> Elements { get; init; } = [];

        /// <summary>
        /// 大型一维静态 <c>byte[]</c> 初始化器（例如 <c>UnitySourceGeneratedAssemblyMonoScriptTypes_v1</c> 的数十万字节表）
        /// 的紧致原始字节存储：避免在语义层与结构化层的数十趟遍历中反复分配和扫描数十万个 <see cref="Constant"/> 节点，
        /// 仅在最终 C# 发射时直接输出等价的 <c>new byte[] { ... }</c>。
        /// </summary>
        public ImmutableArray<byte> RawByteElements { get; init; } = [];

        public bool HasInitializer => !Elements.IsDefaultOrEmpty || !RawByteElements.IsDefaultOrEmpty;

        /// <summary>全部维度的长度，按维序。</summary>
        public IEnumerable<SemanticExpression> Lengths =>
            ExtraLengths.IsDefaultOrEmpty ? [Length] : [Length, .. ExtraLengths];

        public int Rank => 1 + (ExtraLengths.IsDefaultOrEmpty ? 0 : ExtraLengths.Length);

        /// <summary>
        /// 全部子表达式，按求值次序：各维长度，再是初始化器的各元素。手写的遍历要经过它们全部——只走 <see cref="Length"/> 的话，
        /// 只在第 2 维长度或初始化器里出现的局部就成了「没人用」。
        /// </summary>
        public IEnumerable<SemanticExpression> Operands =>
            Elements.IsDefaultOrEmpty ? Lengths : Lengths.Concat(Elements);

        /// <summary>各维长度与初始化器的各元素逐个换一遍（按求值次序）；一个都没变时返回自己。</summary>
        public NewArray MapOperands(Func<SemanticExpression, SemanticExpression> map)
        {
            ArgumentNullException.ThrowIfNull(map);
            var length = map(Length);
            var extra = MapAll(ExtraLengths, map);
            var elements = MapAll(Elements, map);
            return ReferenceEquals(length, Length) && extra == ExtraLengths && elements == Elements
                ? this
                : this with { Length = length, ExtraLengths = extra, Elements = elements };
        }

        private static ImmutableArray<SemanticExpression> MapAll(
            ImmutableArray<SemanticExpression> items,
            Func<SemanticExpression, SemanticExpression> map)
        {
            if (items.IsDefaultOrEmpty)
            {
                return items;
            }

            ImmutableArray<SemanticExpression>.Builder? changed = null;
            for (var index = 0; index < items.Length; index++)
            {
                var mapped = map(items[index]);
                if (!ReferenceEquals(mapped, items[index]))
                {
                    changed ??= items.ToBuilder();
                    changed[index] = mapped;
                }
            }

            return changed is null ? items : changed.ToImmutable();
        }
    }

    /// <summary>
    /// 闭包显示类折回来的 lambda。形参是委托的用户参数（不含 this/显示类），
    /// 方法体已经把 <c>this.field</c> 换成捕获表达式。
    /// </summary>
    public sealed record Lambda(
        TypeKey? DelegateType,
        ImmutableArray<SemanticExpression.Parameter> Parameters,
        ImmutableArray<SemanticStatement> Body,
        TypeConstraint Type,
        EvidenceSet Evidence) : SemanticExpression(Type, Evidence)
    {
        /// <summary>
        /// 体不是直线时的块图形式：闭包方法替换掉捕获、局部重编号之后的整个 CFG。此时 <see cref="Body"/> 为空，
        /// 结构化阶段对它递归结构化写进 <see cref="StructuredBody"/>，发射按结构化体发。局部编号与外层方法不重叠。
        /// </summary>
        public SemanticMethod? Graph { get; init; }

        /// <summary>由 <see cref="Graph"/> 结构化出来的体（<c>Structuring.StructuredStatement.Block</c>），结构化阶段之后才有。</summary>
        public Structuring.StructuredStatement.Block? StructuredBody { get; init; }

        /// <summary>泛型局部函数的类型形参名（如 <c>["T"]</c>）；非泛型局部函数或 lambda 为空。</summary>
        public ImmutableArray<string> TypeParameters { get; init; }

        /// <summary>体的语句根（直线体的语句，或块图各块的语句）。</summary>
        public IEnumerable<SemanticStatement> BodyStatements =>
            Graph is { } graph
                ? graph.Blocks.SelectMany(block => block.Statements)
                : Body;
    }

    /// <summary>
    /// async 状态机折回来的 <c>await expr</c>。
    /// </summary>
    public sealed record Await(
        SemanticExpression Expression,
        TypeConstraint Type,
        EvidenceSet Evidence) : SemanticExpression(Type, Evidence);

    /// <param name="Operation">
    /// 这次调用已由全程序 helper 识别绑到的运行时操作。名字仍写 <c>call.unknown</c>，让按形状认 il2cpp 调用惯用形的
    /// 各趟照常工作；形状趟没收掉的，最后由 <see cref="Semantics.BoundHelperFolding"/> 按操作精确处理。
    /// </param>
    public sealed record RuntimeIntrinsic(
        string Name,
        ImmutableArray<SemanticExpression> Arguments,
        TypeConstraint Type,
        EvidenceSet Evidence,
        Semantics.RuntimeOperation? Operation = null,
    /// <summary>
    /// 这条宽访存（compound）已解析出的语义：字段 + 字段存储宽度 + 访问宽度。
    /// 名字与形状保持不变——69 处精确名字匹配横跨 33 个折叠趟（前缀匹配 0 处），
    /// 改名字等于让它们集体静默失效；语义只能挂在名字旁边，消费者改读这里。
    /// </summary>
    ResolvedAccess? Access = null) : SemanticExpression(Type, Evidence)
    {
        /// <summary>强类型内建原语分类，避免各趟反复做散落字符串比对。</summary>
        public SemanticIntrinsicKind Kind => SemanticIntrinsicClassifier.Classify(Name);

        // An evidence union can contain nested calls and multiple native addresses.
        public (ulong Target, string Caller)? DirectCallSite { get; init; }

        /// <summary>该原子操作还对同一地址执行 GC 写屏障，只有托管引用槽能保留这一效果。</summary>
        public bool MarksReference { get; init; }

        /// <summary>
        /// metadata usage 的<b>槽地址</b>（<c>adrp + add</c> 算出 <c>&amp;TypeInfo_var</c>），不是槽里的值。
        /// 名字与值形（<c>ldr</c> 读出的 klass / MethodInfo*）相同，只有降层知道是哪一个；
        /// <see cref="Semantics.MetadataSlotDerefFolding"/> 把对它的零偏移读收成值形。
        /// </summary>
        public bool IsSlotAddress { get; init; }

        /// <summary>访存指令的字节宽度（ldrb=1 … ldr q=16），降层时从指令取；0 表示不知道。</summary>
        public int AccessWidth { get; init; }

        /// <summary>
        /// 还没解析出目标的调用（<c>call.indirect</c> 等）经 x8 写回 sret 结果的目的地（指向本方法栈帧时才记）。
        /// 实参表里不放 x8：它不是用户实参。解析成具名调用时搬到 <see cref="Call.StructureReturn"/> 上。
        /// </summary>
        public SemanticExpression? StructureReturn { get; init; }

        /// <summary>接口派发的 helper 自己查完槽接着调了方法（<c>InterfaceFuncInvoker</c>），结果就是方法的返回值；不是把 invoke data 交回来的查询。</summary>
        public bool CallsResolvedMethod { get; init; }

        /// <summary>该间接调用由尾调用指令（如 ARM64 <c>br</c>）降级而来，其栈传实参位于本方法入口栈帧（入参区）。</summary>
        public bool IsTailCall { get; init; }

        /// <summary>
        /// 还没解析出目标的间接调用发生时 v0、v1… 里装着的、上一次调用留下的值（下标就是寄存器号，没有的是 <see cref="Unknown.FloatRegisterHole"/>）。
        /// 签名定下来之前不知道它们是不是实参（AAPCS64：浮点实参从 v0 起排），所以不放进实参表；
        /// 虚分派解出签名后按 NSRN 取用，剩下的在最后一趟分派之后丢掉。
        /// </summary>
        public ImmutableArray<SemanticExpression> FloatRegisters { get; init; }

        /// <summary>
        /// 还没解析出目标的调用里，每个实参来自哪个寄存器（<c>x0</c>…<c>x7</c>、<c>v0</c>…<c>v7</c>；调用目标记 <c>target</c>），
        /// 与 <see cref="Arguments"/> 一一对齐。降层丢掉了未定义 / 被调用破坏的寄存器，剩下的按位置已看不出是第几个实参寄存器；
        /// 签名解出来之后按 AAPCS64 把每个形参落到寄存器上，再按寄存器号到这里取值。改过实参表的趟不维护它，
        /// 长度对不上就当没有。
        /// </summary>
        public ImmutableArray<string> ArgumentRegisters { get; init; }

        /// <summary>
        /// 方法 usage 的值形（<c>metadata.method:M</c>）指的那个方法实例：MethodSpec 的声明类型实参、方法实参都在键上。
        /// 名字里只有方法定义，<see cref="SemanticExpression.Type"/> 那一格只装得下恰好一个类型实参；
        /// 多个实参的实例（<c>StateTuple.Create&lt;TPromise, TAwaiter&gt;</c>）、声明类型带实参的实例靠它认签名。
        /// 目前只有从运行时结构（RGCTX 表项）解出来的 usage 带着它。
        /// </summary>
        public MethodKey? UsageMethod { get; init; }

        /// <summary>类型令牌指代的类型。表达式定型为 System.Type 后，名称中没有各级泛型实参的程序集。</summary>
        public TypeKey? UsageType { get; init; }

        /// <summary>
        /// 字段 RVA 数据 usage（Unity 2021.2–6000 <c>kIl2CppMetadataUsageFieldRva</c> / <c>fieldData[n]</c>）对应的静态字段键。
        /// 运行时 GOT 槽直接装入指向该静态字段映射 RVA 字节的 <c>void*</c>。
        /// </summary>
        public FieldKey? UsageField { get; init; }
    }

    public sealed record Unknown(
        string Reason,
        ulong? Address,
        TypeConstraint Type,
        EvidenceSet Evidence) : SemanticExpression(Type, Evidence)
    {
        public UnknownKind Kind { get; init; }

        public string? Register { get; init; }

        public int? LiveInVersion { get; init; }

        /// <summary>次返回寄存器被读时尚未解出的调用结果局部。仍须按 SSA 来源、ABI 和到达定义核对。</summary>
        public int? PendingReturnWordOf { get; init; }

        /// <summary><see cref="RuntimeIntrinsic.FloatRegisters"/> 里的空位：这个寄存器的值在实参表里，或者没有记下来。</summary>
        public static readonly Unknown FloatRegisterHole = new("浮点寄存器空位", null, new TypeConstraint.Unknown(EvidenceSet.Empty), EvidenceSet.Empty);

        public static bool IsFloatRegisterHole(SemanticExpression expression) => ReferenceEquals(expression, FloatRegisterHole);
    }
}

/// <summary>集合初始化器的一项（<see cref="SemanticExpression.NewObject.CollectionItems"/>）：调的 Add 和它的实参个数，实参本身在 NewObject 的实参里。</summary>
public sealed record CollectionInitializerItem(MethodKey? Method, int Arity);

public enum CallDispatch
{
    Direct,
    Virtual,
    Interface,
    Delegate,
    Recovered,
    /// <summary>非虚基类调用：C# 的 <c>base.M()</c>。async 的 <c>n__N</c> 包装就是这个。</summary>
    Base,
    /// <summary>
    /// 局部函数调用：<c>Name(args)</c>。由 <c>display.&lt;M&gt;g__Name|k_0(args)</c> 折回来，Method 为空，
    /// 名字在 DisplayName；声明由同一方法体开头的 <c>local.function:Name</c> 语句给出。
    /// </summary>
    LocalFunction
}

public enum MemoryFenceKind
{
    Full,
    Acquire,
    Release
}

public abstract record SemanticStatement(EvidenceSet Evidence)
{
    /// <summary>一等内存屏障语句（<c>Thread.MemoryBarrier()</c> / ARM64 <c>dmb</c>/<c>dsb</c>），绝不被静默删除。</summary>
    public sealed record MemoryFence(
        MemoryFenceKind Kind,
        EvidenceSet Evidence) : SemanticStatement(Evidence);

    public sealed record Assign(
        SemanticExpression Target,
        SemanticExpression Value,
        EvidenceSet Evidence) : SemanticStatement(Evidence)
    {
        /// <summary>SSA 边搬运局部所存的地址，本身不写穿指针。</summary>
        public bool IsPhiTransfer { get; init; }

        internal bool WritesThroughLocal => Target is SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
            && !IsPhiTransfer
            && !(Value is SemanticExpression.Call
            {
                StructureReturn: null,
                Type: TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } result }
            } && TypeKey.IsCoreLibAssembly(result.Assembly));
    }

    public sealed record Expression(
        SemanticExpression Value,
        EvidenceSet Evidence) : SemanticStatement(Evidence);

    public sealed record Return(
        SemanticExpression? Value,
        EvidenceSet Evidence) : SemanticStatement(Evidence);

    /// <param name="RuntimeRaised">
    /// 由运行时抛出 helper（<c>il2cpp_codegen_raise_null_reference_exception</c> 一类，全程序 helper 识别已定名）
    /// 发出的抛出，不是源码里的 <c>throw</c>：隐式检查折叠与 C++ 落地点处理把它当运行时抛出看，
    /// 不能因为它 <c>new</c> 了一个异常对象就当成用户代码。
    /// </param>
    public sealed record Throw(
        SemanticExpression Value,
        EvidenceSet Evidence,
        bool RuntimeRaised = false) : SemanticStatement(Evidence)
    {
        /// <summary>
        /// 为 true 时表示 C# 裸重抛 <c>throw;</c>（保留原始异常堆栈，而非重置堆栈的 <c>throw ex;</c>）。
        /// </summary>
        public bool IsRethrow { get; init; }

        /// <summary>
        /// 为 true 时表示降层为已证不返回调用补出的合成终结符（不依赖中文消息文本识别）。
        /// </summary>
        public bool IsSyntheticNoreturn { get; init; }

        public static Throw BareRethrow(EvidenceSet evidence) =>
            new(new SemanticExpression.Constant(null, new TypeConstraint.Unknown(evidence), evidence), evidence)
            {
                IsRethrow = true
            };
    }

    public sealed record StoreIntrinsic(
        string Name,
        ImmutableArray<SemanticExpression> Arguments,
        EvidenceSet Evidence) : SemanticStatement(Evidence)
    {
        /// <summary>强类型存储原语分类。</summary>
        public SemanticIntrinsicKind Kind => SemanticIntrinsicClassifier.Classify(Name);

        /// <summary>写指令的字节宽度（strb=1 … str q=16），降层时从指令取；0 表示不知道。</summary>
        public int AccessWidth { get; init; }

        /// <summary>
        /// 实参表前几个是写下去的值（<c>str</c> 1 个、<c>stp</c> 2 个，按 lane 展开的向量照展开后的个数），其余是地址（基址，后面可能跟位移或下标）。
        /// 降层时从指令取；0 表示不知道（各趟自己造的写）。只看实参表分不清 <c>[值, 基址, 下标]</c>（<c>str x0, [x8, x24, lsl #3]</c>）
        /// 和 <c>[值, 值, 基址]</c>（<c>stp x1, x0, [x21]</c>）：都是三个实参、最后一个不是常量。
        /// </summary>
        public int ValueCount { get; init; }

        /// <summary>地址从实参表的第几个开始；不知道值的个数时为 null（各趟照旧约定猜：值在前，基址随后，最后可能还有一个常量位移）。</summary>
        public int? KnownAddressStart => ValueCount > 0 && ValueCount < Arguments.Length ? ValueCount : null;

        /// <summary>当 <see cref="ValueCount"/> 已知时，按切片返回写入的值表达式；否则返回空跨度。</summary>
        public ReadOnlySpan<SemanticExpression> KnownValues =>
            ValueCount > 0 && ValueCount < Arguments.Length ? Arguments.AsSpan(0, ValueCount) : [];

        /// <summary>当 <see cref="ValueCount"/> 已知时，按切片返回地址组成部分表达式；否则返回空跨度。</summary>
        public ReadOnlySpan<SemanticExpression> KnownAddressParts =>
            ValueCount > 0 && ValueCount < Arguments.Length ? Arguments.AsSpan(ValueCount..) : [];

        /// <summary>
        /// 写下去的第 <see cref="ZeroFrom"/> 个字节起（到 <see cref="AccessWidth"/>）全是 0：<c>str q0</c> 写的寄存器每个到达定义都只写了 s 视图
        /// （<c>ldr s0</c>、<c>fmov s0</c>、标量浮点运算），写 SIMD&amp;FP 寄存器的标量视图时高位清零（ARM ARM）。0 表示不知道 / 不适用。
        /// 只是这条写的事实，不当类型证据：多半是跨调用按整条寄存器溢出一个标量，高位是填充（见 SemanticLoweringSession.WithZeroUpperLane）。
        /// </summary>
        public int ZeroFrom { get; init; }
    }

    public sealed record Branch(
        int TargetBlock,
        EvidenceSet Evidence) : SemanticStatement(Evidence);

    public sealed record ConditionalBranch(
        SemanticExpression Condition,
        int TrueBlock,
        int FalseBlock,
        EvidenceSet Evidence) : SemanticStatement(Evidence);

    public sealed record IndirectBranch(
        SemanticExpression Target,
        EvidenceSet Evidence) : SemanticStatement(Evidence);
}

public sealed record SemanticBlock(
    int Id,
    ImmutableArray<SemanticStatement> Statements,
    ImmutableArray<int> ExceptionSuccessors = default)
{
    /// <summary>
    /// 本块抛出时可能到达的落地点块。终结符推不出这种后继——它来自 LSDA 调用点表，
    /// 必须单独带着走，否则落地点会被判成不可达而整段丢失。
    /// </summary>
    public ImmutableArray<int> ExceptionSuccessors { get; init; } =
        ExceptionSuccessors.IsDefault ? [] : ExceptionSuccessors;
}

/// <summary>LSDA 调用点表里指向该落地点块的动作元数据（是否纯 cleanup / 动作偏移）。</summary>
public sealed record LandingPadMetadata(bool IsCleanupOnly, ulong ActionOffset);

public sealed class SemanticMethod(
    MethodKey method,
    bool isStatic,
    TypeConstraint returnType,
    IEnumerable<SemanticExpression.Parameter> parameters)
{
    private readonly List<SemanticBlock> _blocks = [];
    private readonly HashSet<int> _allocatedLambdaBuckets = [];
    private int _nextLambdaBucket;

    public MethodKey Method { get; } = method;

    public bool IsStatic { get; } = isStatic;

    public TypeConstraint ReturnType { get; } = returnType;

    public ImmutableArray<SemanticExpression.Parameter> Parameters { get; } =
        parameters.ToImmutableArray();

    public IReadOnlyList<SemanticBlock> Blocks => _blocks;

    public int EntryBlockId { get; set; }

    public TargetAbi Abi { get; set; } = TargetAbi.Aapcs64;

    /// <summary>该入口在二进制中是否为 Unity 2021.2+ 完全共享泛型（FGS）实例化体（含导出为开放泛型定义 T 的情形）。</summary>
    public bool IsFullySharedGeneric { get; set; }

    /// <summary>单测 `includeDeadCode: false` 模式下抑制子趟内部独立调用 `PruneDeadPureLocalsIncremental` 删除未返回的合成赋值语句。</summary>
    internal bool SuppressDeadCodePruning { get; set; }

    /// <summary>方法级局部符号表：集中记录每个局部变量的权威声明类型、命名偏好与作用域段号。</summary>
    public SemanticLocalTable Locals { get; } = new();

    /// <summary>由 LSDA 透传下来的落地点块元数据（cleanup vs catch 动作偏移），供后续 EH 趟直接消费。</summary>
    public Dictionary<int, LandingPadMetadata> LandingPads { get; } = [];

    public DiagnosticBag Diagnostics { get; } = new();

    public void AddBlock(SemanticBlock block) => _blocks.Add(block);

    /// <summary>在本方法内确定性分配下一段互不重叠的嵌套 lambda 局部编号基址（不受全局静态计数器溢出或并行顺序影响）。</summary>
    public int AllocateLambdaBucketBase()
    {
        const int minBucket = SemanticLocalRenumbering.MinBucket;
        const int maxBucket = SemanticLocalRenumbering.MaxBucket;
        var usedBuckets = new HashSet<int>(_allocatedLambdaBuckets);
        var maxExisting = Math.Max(_nextLambdaBucket, minBucket - 1);
        foreach (var allocated in _allocatedLambdaBuckets)
        {
            if (allocated > maxExisting)
            {
                maxExisting = allocated;
            }
        }

        foreach (var block in _blocks)
        {
            foreach (var statement in block.Statements)
            {
                foreach (var expr in SemanticExpressionWalk.All(statement))
                {
                    if (expr is SemanticExpression.Local { Id: >= SemanticLocalRenumbering.NestedBase } local)
                    {
                        var bucket = SemanticLocalRenumbering.Bucket(local.Id);
                        usedBuckets.Add(bucket);
                        if (bucket > maxExisting)
                        {
                            maxExisting = bucket;
                        }
                    }
                }
            }
        }

        foreach (var id in Locals.Symbols.Keys)
        {
            if (id >= SemanticLocalRenumbering.NestedBase)
            {
                var bucket = SemanticLocalRenumbering.Bucket(id);
                usedBuckets.Add(bucket);
                if (bucket > maxExisting)
                {
                    maxExisting = bucket;
                }
            }
        }

        if (maxExisting < maxBucket)
        {
            _nextLambdaBucket = maxExisting + 1;
            _allocatedLambdaBuckets.Add(_nextLambdaBucket);
            return _nextLambdaBucket * SemanticLocalRenumbering.RangeSize;
        }

        var start = _nextLambdaBucket >= minBucket && _nextLambdaBucket < maxBucket
            ? _nextLambdaBucket + 1
            : minBucket;
        for (var offset = 0; offset < SemanticLocalRenumbering.UsableBuckets; offset++)
        {
            var candidate = minBucket + ((start - minBucket + offset) % SemanticLocalRenumbering.UsableBuckets);
            if (!usedBuckets.Contains(candidate))
            {
                _nextLambdaBucket = candidate;
                _allocatedLambdaBuckets.Add(candidate);
                return candidate * SemanticLocalRenumbering.RangeSize;
            }
        }

        throw new InvalidOperationException("嵌套 lambda 局部段号空间已耗尽。");
    }

    /// <summary>从旧方法拷贝局部符号表、诊断与嵌套 lambda 段号状态。</summary>
    public void CopyMetadataFrom(SemanticMethod source, bool copyDiagnostics = false)
    {
        ArgumentNullException.ThrowIfNull(source);
        Abi = source.Abi;
        IsFullySharedGeneric |= source.IsFullySharedGeneric;
        SuppressDeadCodePruning |= source.SuppressDeadCodePruning;
        Locals.CopyFrom(source.Locals);
        foreach (var (padId, metadata) in source.LandingPads)
        {
            LandingPads.TryAdd(padId, metadata);
        }

        foreach (var bucket in source._allocatedLambdaBuckets)
        {
            _allocatedLambdaBuckets.Add(bucket);
        }

        if (source._nextLambdaBucket > _nextLambdaBucket)
        {
            _nextLambdaBucket = source._nextLambdaBucket;
        }

        if (copyDiagnostics)
        {
            foreach (var diagnostic in source.Diagnostics.Items)
            {
                Diagnostics.Add(diagnostic);
            }
        }
    }

    /// <summary>按当前块图与异常后继计算每个基本块的前驱集合（含普通控制流边与异常边）。</summary>
    public IReadOnlyDictionary<int, ImmutableArray<int>> ComputePredecessors()
    {
        var map = new Dictionary<int, List<int>>(_blocks.Count);
        foreach (var block in _blocks)
        {
            map[block.Id] = [];
        }

        void Link(int from, int to)
        {
            if (map.TryGetValue(to, out var preds) && !preds.Contains(from))
            {
                preds.Add(from);
            }
        }

        for (var i = 0; i < _blocks.Count; i++)
        {
            var block = _blocks[i];
            foreach (var ex in block.ExceptionSuccessors)
            {
                Link(block.Id, ex);
            }

            if (block.Statements.IsDefaultOrEmpty)
            {
                continue;
            }

            switch (block.Statements[^1])
            {
                case SemanticStatement.Branch branch:
                    Link(block.Id, branch.TargetBlock);
                    break;
                case SemanticStatement.ConditionalBranch cond:
                    Link(block.Id, cond.TrueBlock);
                    Link(block.Id, cond.FalseBlock);
                    break;
            }
        }

        return map.ToDictionary(pair => pair.Key, pair => pair.Value.ToImmutableArray());
    }
}


/// <summary>
/// 宽访存（compound）解析出的语义载荷。<see cref="FieldWidth"/> 来自元数据的字段布局，
/// 与 <see cref="AccessWidth"/> 相等时这次访存就是那个字段的整体取/赋值。
/// </summary>
public readonly record struct ResolvedAccess(FieldKey Field, int FieldWidth, int AccessWidth);
