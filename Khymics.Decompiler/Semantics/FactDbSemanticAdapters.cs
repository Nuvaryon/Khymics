using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Profiles;
using NativeMetadataUsageKind = Khymics.Decompiler.Metadata.MetadataUsageKind;
using SemanticUsageKind = Khymics.Decompiler.Semantics.MetadataUsageKind;

namespace Khymics.Decompiler.Semantics;

public sealed partial class FactDbSemanticAdapters :
    ISemanticTypeModel,
    IOperationAddressResolver,
    IMetadataUsageResolver,
    IFieldOffsetResolver,
    ICallTargetResolver,
    IInstanceFieldLookup,
    IStaticFieldLookup,
    IUsageAddressLookup,
    IValueTypePartLookup,
    IInlinedGetterLookup,
    IAbiLayoutClassifier,
    IDeclaredFieldAccessibility,
    IInitOnlyFieldLookup,
    IConstructorSignatureLookup,
    IMethodReturnTypeLookup,
    IFieldInitializerData,
    IEmptyMethodLookup,
    IDelegateTypeLookup,
    IGenericConstraintLookup
{
    /// <summary>
    /// <c>FIELD_ATTRIBUTE_STATIC</c>（il2cpp 源码 <c>il2cpp-tabledefs.h</c>）。字段的
    /// static 修饰符存在它自己类型的 <c>attrs</c> 里，运行时也是这么判的。
    /// </summary>
    private const int FieldAttributeStatic = 0x0010;

    /// <summary>
    /// <c>FIELD_ATTRIBUTE_PUBLIC</c>。源码可以直接读公开字段；不要把它收成旁边那个
    /// 同类型属性（<c>_gameState</c> / <c>gameState</c>）。
    /// </summary>
    private const int FieldAttributePublic = 0x0006;

    /// <summary>
    /// <c>FIELD_ATTRIBUTE_FIELD_ACCESS_MASK</c>。
    /// </summary>
    private const int FieldAttributeFieldAccessMask = 0x0007;

    /// <summary><c>FIELD_ATTRIBUTE_INIT_ONLY</c>：C# 的 <c>readonly</c>。</summary>
    private const int FieldAttributeInitOnly = 0x0020;

    /// <summary>
    /// <c>FIELD_ATTRIBUTE_LITERAL</c>。const 字段也标 static，偏移表里经常和真正的
    /// 静态存储挤在 0，但它们不占 <c>static_fields</c>（值在 metadata 默认值里）。
    /// 不排除的话 <c>Vector3.zeroVector</c> 和 <c>kEpsilon</c> 同偏移，候选不唯一。
    /// </summary>
    private const int FieldAttributeLiteral = 0x0040;

    /// <summary>
    /// <c>THREAD_LOCAL_STATIC_MASK</c>。2020–6000 的
    /// <c>il2cpp-class-internals.h</c> 都是这个值。
    /// </summary>
    private readonly FactDb _facts;
    private readonly bool _defaultIsStatic;
    private readonly Func<uint, ProvenFact<string>?>? _stringLiterals;
    private readonly Func<ulong, ulong?>? _gotTargets;
    private readonly Il2CppRuntimeLayout? _runtimeLayout;
    private readonly Func<ulong, uint?>? _readCode;

    /// <summary>原生函数的终点（按 <c>.eh_frame</c> 的 FDE，起点恰是某条 FDE 的起点时）；宿主不给时为 null。</summary>
    private readonly Func<ulong, ulong?>? _functionEnd;
    private readonly FieldRvaTable? _fieldRva;

    /// <summary>可选的通用自定义特性目录（用于泛型静态布局排除 <c>[ThreadStatic]</c> 等元数据判定）。</summary>
    public CustomAttributeCatalog? CustomAttributes { get; set; }
    private readonly PerMethodCache<SsaMethod, SsaValueId?> _receiverValues = new();
    private readonly PerMethodCache<SsaMethod, ImmutableDictionary<SsaValueId, TypeConstraint>> _parameterValues = new();
    private readonly PerMethodCache<SsaMethod, SemanticMethodModel> _describedMethods = new();
    private readonly PerMethodCache<SsaMethod, Dictionary<string, SsaValueId?>> _inputValues = new();

    // 字段解析是纯函数：同一 (方法, 操作, 深度) 会被不同使用方反复问到——地址 φ 逐臂、
    // 回写展开、声明类型链都会重复落到同一子问题上。不记忆化的话，巨型方法上的调用树按
    // 臂数反复展开（InitializeNameParts 因此跑几十分钟）。失败答案同样值得缓存：它被问得更多。
    // 按方法分桶：装上本方法的类型提示（InstallValueTypeHints）时整桶作废——提示装上之前算出来的答案没用到它。
    private readonly PerMethodCache<SsaMethod, Dictionary<(OperationId Operation, int Depth), ProvenFact<FieldOffsetBinding>?>> _resolvedFields = new();

    private readonly PerMethodCache<SsaMethod, Dictionary<(SsaValueId Value, int Depth), TypeKey?>> _loadedFieldTypes = new();

    // 值 → 使用点（操作）的反查表，按方法缓存。消歧要看"载入值被用在哪"，逐查询重建
    // 使用表就是 O(查询次数 × 全场)；挂在实例级 PerMethodCache 上避免 ThreadStatic 钉留方法。
    private readonly PerMethodCache<SsaMethod, Dictionary<SsaValueId, List<SsaOperation>>> _useMaps = new();

    private Dictionary<SsaValueId, List<SsaOperation>> Uses(SsaMethod method)
    {
        if (!_useMaps.TryGetValue(method, out var map))
        {
            map = new Dictionary<SsaValueId, List<SsaOperation>>();
            foreach (var block in method.Blocks.Values)
            {
                foreach (var operation in block.Operations)
                {
                    foreach (var input in operation.Inputs)
                    {
                        if (!map.TryGetValue(input, out var list))
                        {
                            list = [];
                            map[input] = list;
                        }

                        list.Add(operation);
                    }

                    foreach (var phi in operation.PhiInputs)
                    {
                        if (!map.TryGetValue(phi.Value, out var list))
                        {
                            list = [];
                            map[phi.Value] = list;
                        }

                        list.Add(operation);
                    }
                }
            }

            _useMaps[method] = map;
        }

        return map;
    }

    // 解析失败原因的聚合直方图（IL2CPP_RESOLUTION_CENSUS=1）：出口与各主要闸门各计一次，
    // 每 5000 次调用往 stderr 打一份。几千个残留到底卡在哪个闸门，一次看清——逐例追查
    // 是线性成本，直方图让每轮修的都是当前最大项。
    private static readonly Dictionary<string, long> ResolutionCensus = new(StringComparer.Ordinal);
    private static readonly Lock ResolutionCensusLock = new();
    private static long _resolutionCensusCalls;

    private static void CensusBump(string cause)
    {
        if (Environment.GetEnvironmentVariable("IL2CPP_RESOLUTION_CENSUS") != "1")
        {
            return;
        }

        lock (ResolutionCensusLock)
        {
            ResolutionCensus[cause] = ResolutionCensus.GetValueOrDefault(cause) + 1;
            if (++_resolutionCensusCalls % 5000 == 0)
            {
                Console.Error.WriteLine(
                    "[census] "
                    + string.Join(
                        "  ",
                        ResolutionCensus.OrderByDescending(pair => pair.Value).Select(pair => $"{pair.Key}={pair.Value}")));
                Console.Error.Flush();
            }
        }
    }

    private readonly PerMethodCache<SsaMethod, SsaValueId?> _runtimeMethodValues = new();
    private readonly PerMethodCache<SsaMethod, int?> _selfTypes = new();
    private readonly PerMethodCache<SsaMethod, Dictionary<SsaValueId, SsaOperation>> _definitions = new();
    private readonly Dictionary<TypeKey, ImmutableArray<TypeKey>> _typeChains = [];
    private readonly Dictionary<int, ImmutableArray<int>> _typeChainIndices = [];
    // 按偏移的实例字段候选与它按声明类型的分组：每次字段解析都要，候选表本身只由元数据决定。
    // 不缓存时一次解析要把全程序同偏移的几千个字段筛两遍（2170 个内联 List.Add 的方法因此超过单方法预算）。
    private readonly Dictionary<long, ProvenFact<FieldDefinition>[]> _instanceFieldsAt = [];
    private readonly Dictionary<ProvenFact<FieldDefinition>[], ILookup<int, ProvenFact<FieldDefinition>>> _fieldsByDeclaringType =
        new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<ProvenFact<FieldDefinition>[], Dictionary<TypeKey, ProvenFact<FieldDefinition>[]>> _fieldsByUnresolvedType =
        new(ReferenceEqualityComparer.Instance);
    private Dictionary<string, int>? _typeDefinitions;
    private Dictionary<ulong, ProvenFact<MethodDefinition>>? _methodsByAddress;
    private readonly Func<ulong, IReadOnlyList<(string Image, uint Token)>?>? _scriptTargets;

    /// <summary>入口地址 → 那份代码是哪个泛型实例（类 / 方法实参的 Il2CppType 下标）；不是泛型实例、或同址几个实例说法不一时为空。</summary>
    private readonly Func<ulong, (ImmutableArray<int> Class, ImmutableArray<int> Method)?>? _instanceArguments;
    private IReadOnlyDictionary<(string Image, uint Token), ProvenFact<MethodDefinition>>? _methodsByTokenAndImage;
    private IReadOnlyDictionary<ulong, ProvenFact<MethodDefinition>[]>? _methodsByAddressMulti;
    private Dictionary<long, ProvenFact<FieldDefinition>[]>? _instanceFields;
    private Dictionary<(int Type, string Field), MethodKey>? _inlinedGetters;
    private Dictionary<(int Type, string Field), MethodKey>? _inlinedSetters;

    /// <summary>沿字段链往回追的跳数上限。链在 SSA 里无环，这只是防病态输入。</summary>
    private const int FieldChainLimit = 4;

    public FactDbSemanticAdapters(
        FactDb facts,
        bool defaultIsStatic = false,
        Func<uint, ProvenFact<string>?>? stringLiterals = null,
        Func<ulong, ulong?>? gotTargets = null,
        Il2CppRuntimeLayout? runtimeLayout = null,
        Func<ulong, uint?>? readCode = null,
        FieldRvaTable? fieldRva = null,
        Func<ulong, IReadOnlyList<(string Image, uint Token)>?>? scriptTargets = null,
        Func<ulong, ulong?>? functionEnd = null,
        Func<ulong, (ImmutableArray<int> Class, ImmutableArray<int> Method)?>? instanceArguments = null)
    {
        _facts = facts ?? throw new ArgumentNullException(nameof(facts));
        _instanceArguments = instanceArguments;
        _functionEnd = functionEnd;
        _defaultIsStatic = defaultIsStatic;
        _stringLiterals = stringLiterals;
        _gotTargets = gotTargets;
        _runtimeLayout = runtimeLayout;
        _readCode = readCode;
        _scriptTargets = scriptTargets;
        _fieldRva = fieldRva;
    }

    /// <summary>
    /// 解析调用用的解析器，晚绑：宿主通常会装一个知道 script.json 的实现（本类自己只认
    /// 事实库里带地址的方法），而那个实现又要拿本类当类型模型，构造上成环，只能事后装。
    /// 装上之后字段的宿主类型也能从调用的返回类型反推出来。
    /// </summary>
    public ICallTargetResolver? CallResolver { get; set; }

    private readonly AsyncLocal<(SsaMethod? Method, IReadOnlyDictionary<SsaValueId, TypeConstraint>? Hints)> _valueTypeHints = new();

    /// <summary>
    /// 当前正在 lower 的那个方法里，<see cref="SemanticLoweringSession"/> 沿
    /// "this / 形参 / 字段读 / 调用返回"推出来的托管类型。使用 <see cref="AsyncLocal{T}"/>
    /// 隔离每条分析调用链，避免共享会话实例下的竞态与强引用钉留。
    /// </summary>
    public IReadOnlyDictionary<SsaValueId, TypeConstraint>? ValueTypeHints
    {
        get => _valueTypeHints.Value.Hints;
        set => _valueTypeHints.Value = (_valueTypeHints.Value.Method, value);
    }

    /// <summary>上面那份提示属于哪个方法。</summary>
    public SsaMethod? ValueTypeHintsMethod
    {
        get => _valueTypeHints.Value.Method;
        set => _valueTypeHints.Value = (value, _valueTypeHints.Value.Hints);
    }

    /// <summary>
    /// 装上 <paramref name="method"/> 的类型提示。会话推类型（InferManagedTypes）时已经按"没有提示"把本方法的字段问过一遍，
    /// 那些答案记在缓存里；不作废的话，降层再问同一条访存只会拿回旧答案，提示永远用不上。
    /// </summary>
    public void InstallValueTypeHints(SsaMethod method, IReadOnlyDictionary<SsaValueId, TypeConstraint> hints)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(hints);
        _valueTypeHints.Value = (method, hints);
        _resolvedFields.Remove(method);
        _loadedFieldTypes.Remove(method);
    }

    /// <summary>记录当前线程/异步流上激活的类型提示快照，供嵌套降层按栈保存与恢复。</summary>
    internal (SsaMethod? Method, IReadOnlyDictionary<SsaValueId, TypeConstraint>? Hints) SnapshotValueTypeHints() =>
        _valueTypeHints.Value;

    /// <summary>恢复先前保存的类型提示快照，并清理本次方法的字段缓存桶。</summary>
    internal void RestoreValueTypeHints(
        SsaMethod currentMethod,
        (SsaMethod? Method, IReadOnlyDictionary<SsaValueId, TypeConstraint>? Hints) previous)
    {
        if (ReferenceEquals(_valueTypeHints.Value.Method, currentMethod))
        {
            _valueTypeHints.Value = previous;
        }
    }

    /// <summary>降层结束时释放本方法的类型提示，避免钉留最后一颗 <see cref="SsaMethod"/> 及其字典。</summary>
    public void ClearValueTypeHints(SsaMethod method)
    {
        if (ReferenceEquals(_valueTypeHints.Value.Method, method))
        {
            _valueTypeHints.Value = (null, null);
        }
    }

    /// <summary>
    /// SSA 值目前已知的类型：优先用 session 推出来的托管类型（它能穿过 φ / select / 拷贝链，
    /// 而寄存器类型只到宽度），没有才退回 SSA 自带的机器类型。
    /// </summary>
    private TypeConstraint? KnownType(SsaMethod method, SsaValueId value) =>
        _valueTypeHints.Value is { Hints: { } hints, Method: var owner }
        && ReferenceEquals(owner, method)
        && hints.TryGetValue(value, out var hinted)
            ? hinted
            : method.Values.GetValueOrDefault(value)?.Type;

    public SemanticResolverSet ResolverSet => new(
        Addresses: this,
        MetadataUsages: this,
        Fields: this,
        Calls: this,
        Abi: this);

    /// <summary>
    /// 按 metadata 类型下标给出约束。接口派发还原调用时要用声明的返回类型，
    /// 否则 <c>bool</c> 方法会带着寄存器宽度走进 <c>(x &amp; 1) == 0</c>。
    /// </summary>
    public TypeConstraint TypeFromIndex(int typeIndex) => ResolveType(typeIndex);

    public InstanceFieldBinding? FindInstanceField(
        TypeKey owner,
        long offset,
        TypeKey? contextDeclaringType = null) =>
        FindInstanceFieldCore(owner, offset, contextDeclaringType);

    public long? InstanceFieldOffset(FieldKey field)
    {
        if (LooksGeneric(field.DeclaringType)
            || MatchUniqueType(field.DeclaringType) is not { } declaring
            || IsValueType(declaring))
        {
            return null;
        }

        long? found = null;
        for (var index = declaring.Fields.Start; index < declaring.Fields.End; index++)
        {
            if (!_facts.Fields.TryGetValue(index, out var candidate)
                || IsStaticField(candidate.Value)
                || candidate.Value.Offset is not { } stored
                || stored < 0
                || !(field.Token is { } token ? candidate.Value.Token == token : candidate.Value.Name == field.Name))
            {
                continue;
            }

            if (found is not null)
            {
                return null;
            }

            found = EffectiveInstanceOffset(declaring, candidate.Value);
        }

        return found;
    }

    public long? InstanceFieldOffset(TypeKey owner, FieldKey field, TypeKey? contextDeclaringType = null)
    {
        if (LooksGeneric(owner))
        {
            if (GenericClassLayout(owner, allowOpenTypeParameterAsReference: true) is not { } layout)
            {
                return null;
            }

            long? found = null;
            foreach (var candidate in layout.Fields)
            {
                if (!(field.Token is { } token
                        ? candidate.Field.Token == token
                        : string.Equals(candidate.Field.Name, field.Name, StringComparison.Ordinal)))
                {
                    continue;
                }

                if (found is not null)
                {
                    return null;
                }

                found = candidate.Offset;
            }

            return found;
        }

        return InstanceFieldOffset(field);
    }

    private InstanceFieldBinding? FindInstanceFieldCore(
        TypeKey owner,
        long offset,
        TypeKey? contextDeclaringType)
    {
        // 基元类型的「字段」是运行时的内部实现——`System.Int32` 里那个 `m_value` 就是。源码
        // 里写不出 `someInt.m_value`，按偏移查回来只会造出编译不过的成员访问。基元的值本身
        // 就是全部内容，没有可写的字段。
        if (IsPrimitiveValueType(owner))
        {
            return null;
        }

        // 类型形参 T 上的字段：共享实现按 T 的类约束的布局编出来（`where T : Base` 里 IL 的 ldfld 写的就是 Base 的字段）。
        // 先按约束解析，不落到「名字像 T 的类型」「单例客户端」那类按偏移猜的路上（会猜成别的类的同偏移字段）。
        if (LayoutOwner(owner) is var constraint && !constraint.Equals(owner))
        {
            return FindInstanceFieldCore(constraint, offset, contextDeclaringType);
        }

        // 泛型值类型 / 闭泛型类实例：定义表里的偏移是按 T = 指针宽度排的，得按实参重新布局。
        // 算得出布局就只认布局里的字段，算不出才退回定义表。
        if (LooksGeneric(owner)
            && (GenericValueLayout(owner, allowOpenTypeParameterAsReference: true) is not null
                || GenericClassLayout(owner, allowOpenTypeParameterAsReference: true) is not null))
        {
            return BindGenericInstanceField(owner, offset);
        }

        var types = TypesMatching(owner, contextDeclaringType);
        if (types.Length == 0 && !string.IsNullOrEmpty(owner.Assembly))
        {
            types = TypesMatching(owner with { Assembly = string.Empty }, contextDeclaringType);
        }

        if (types.Length == 1)
        {
            return CloseOwnOrInherited(types[0], offset, owner);
        }

        if (types.Length == 0)
        {
            var named = TypesNamedLike(owner);
            if (contextDeclaringType is { Assembly.Length: > 0 } context)
            {
                var sameAssembly = named
                    .Where(type => AssemblyCompatible(type.AssemblyName, context.Assembly))
                    .ToArray();
                if (sameAssembly.Length == 1)
                {
                    return CloseOwnOrInherited(sameAssembly[0], offset, owner);
                }

                if (sameAssembly.Length > 1)
                {
                    named = sameAssembly;
                }
            }

            return UniqueInstanceFieldAtOffset(named, offset, owner);
        }

        return UniqueInstanceFieldAtOffset(types, offset, owner);
    }

    private static readonly HashSet<string> PrimitiveValueTypes = new(StringComparer.Ordinal)
    {
        "Boolean", "Byte", "SByte", "Char", "Int16", "UInt16", "Int32", "UInt32",
        "Int64", "UInt64", "Single", "Double", "IntPtr", "UIntPtr"
    };

    /// <summary>
    /// 基元值类型。<c>Object</c> 与 <c>String</c> 不算——它们的头部访问另有用途。
    /// </summary>
    internal static bool IsPrimitiveValueType(TypeKey type) =>
        string.Equals(type.Namespace, "System", StringComparison.Ordinal)
        && PrimitiveValueTypes.Contains(type.Name);

    /// <summary>
    /// 按实例布局查询时的宿主：带类约束的类型形参 T 按约束类查（共享实现里对 T 的字段访问就是按约束类的布局编的，见 <see cref="ConstraintClassOf"/>）。
    /// 每个按布局查的入口都要过这一步——只在 <see cref="FindInstanceField"/> 里换的话，落进 T 上值类型字段内部的访问
    /// （罩住偏移的那个字段、联合成员、按名字 / 相邻字段）全查不到（UIElements <c>PointerEventBase&lt;T&gt;.GetPooled</c> 里
    /// 写 <c>position</c> / <c>radius</c> 的 <c>stp</c> 一律 field-missing）。
    /// </summary>
    private TypeKey LayoutOwner(TypeKey owner) =>
        IsBareTypeParameter(owner) && ConstraintClassOf(owner) is { } constraint ? constraint : owner;

    /// <summary>
    /// 按使用点类型找字段。以前包装类型（按名字认的 Singleton）上对不上时，在单例客户端、再在全部可改写类型里找
    /// 「这个位移上类型正是使用点类型的唯一字段」——全程序按位移撞字段，11-19 删掉；现在就是按宿主类型查。
    /// </summary>
    public InstanceFieldBinding? FindInstanceFieldUsedAs(
        TypeKey owner,
        long offset,
        TypeKey usedAs,
        TypeKey? contextDeclaringType = null) =>
        FindInstanceField(owner, offset, contextDeclaringType);

    private InstanceFieldBinding? BindInstanceFieldWithHeader(TypeDefinition declaring, long offset)
    {
        if (!IsValueType(declaring)
            || _runtimeLayout?.ObjectHeaderSize is not { } header)
        {
            return BindInstanceField(declaring, offset);
        }

        // il2cpp 的 fieldOffsets 对值类型是装箱布局，含 Il2CppObject 头。
        // 数组元素、栈上、内嵌结构体的位移是未装箱的。Marshal.cpp 也是
        // field->offset - sizeof(Il2CppObject)。
        // 表已经是装箱时绝不能再按未装箱位移去撞：未装箱 16/32 会命中
        // transform/radius 的装箱偏移。只有表里出现小于头的偏移时，才按
        // 未装箱表查。
        return ValueTypeOffsetsAreBoxed(declaring, header)
            ? BindInstanceField(declaring, offset + header)
            : BindInstanceField(declaring, offset);
    }

    /// <summary>
    /// 派生类对象里基类字段仍在原来的偏移上（il2cpp 2020–6000 的对象布局都是基类字段在前）。
    /// <c>impressionInfo.AdNetworkName</c> 这种通过派生类型引用读基类字段的访问，只查本类字段表
    /// 是查不到的，得沿父类链往上找。泛型基类走 <see cref="NextParentTypeIndex"/>。
    /// 值类型没有继承，不走这里。
    /// </summary>
    private InstanceFieldBinding? BindInheritedInstanceField(
        TypeDefinition declaring,
        long offset,
        TypeKey owner)
    {
        if (IsValueType(declaring))
        {
            return null;
        }

        // 祖先是布局随实参变的泛型实例时，那一层的字段按它的实例布局认（定义上那份位移是引用共享实例的）。
        var placed = ArgumentDependentAncestorField(declaring, owner, offset, out var ancestor);
        if (ancestor is not null)
        {
            return placed is null
                ? null
                : new InstanceFieldBinding(
                    new FieldKey(DeclaringTypeKey(ancestor.Definition), placed.Field.Name, placed.Field.Token),
                    placed.Type);
        }

        foreach (var link in TypeChainIndices(declaring.Index).Skip(1))
        {
            if (_facts.Types.TryGetValue(link, out var parent)
                && BindInstanceField(parent.Value, offset) is { } inherited)
            {
                return CloseGenericField(inherited, declaring, parent.Value, owner);
            }
        }

        return null;
    }

    /// <summary>
    /// 先查本类再沿父类。命中泛型定义上的 <c>T</c> 字段时，用查询类型上的
    /// GENERICINST 实参（或 TypeKey 上已带的实参）收成闭类型。
    /// </summary>
    private InstanceFieldBinding? CloseOwnOrInherited(
        TypeDefinition declaring,
        long offset,
        TypeKey owner)
    {
        if (BindInstanceFieldWithHeader(declaring, offset) is { } own)
        {
            return CloseGenericField(own, declaring, declaring, owner);
        }

        return BindInheritedInstanceField(declaring, offset, owner);
    }

    /// <summary>
    /// 字段的声明类型键：嵌套类型带外层全名作命名空间（<c>List`1.Enumerator</c>），短名 <c>Enumerator</c> 在
    /// List / Dictionary / HashSet 之间不唯一，getter 配对、字段宿主匹配都会撞。
    /// </summary>
    private TypeKey DeclaringTypeKey(TypeDefinition declaring) =>
        TypeKeyFor(declaring.Index) ?? new TypeKey(declaring.AssemblyName, declaring.Namespace, declaring.Name);

    private bool ValueTypeOffsetsAreBoxed(TypeDefinition declaring, long header)
    {
        for (var index = declaring.Fields.Start; index < declaring.Fields.End; index++)
        {
            if (!_facts.Fields.TryGetValue(index, out var field)
                || IsStaticField(field.Value)
                || field.Value.Offset is not { } stored
                || stored < 0)
            {
                continue;
            }

            if (stored < header)
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>这个值类型是不是枚举（<see cref="TypeConstraint.Enum"/>，或 metadata 里父类是 System.Enum 的值类型）。</summary>
    internal bool IsEnumValue(TypeConstraint type) => IsEnumTypedField(type);

    private bool IsEnumTypedField(TypeConstraint type)
    {
        if (type is TypeConstraint.Enum)
        {
            return true;
        }

        if (type is not TypeConstraint.ManagedValue { Type: { } key })
        {
            return false;
        }

        var definition = MatchUniqueType(key);
        return definition is not null && IsEnumType(definition);
    }

    private bool IsEnumType(TypeDefinition type) =>
        EnumFlags?.Invoke(type.Index)
        ?? (type.ParentTypeIndex is { } parent
            && _facts.Types.TryGetValue(parent, out var fact)
            && fact.Value.Namespace == "System"
            && fact.Value.Name == "Enum");

    public bool? IsInterface(TypeKey type, TypeKey? contextDeclaringType = null) =>
        MatchUniqueType(type)?.IsInterfaceFlag;

    /// <summary>委托：父类链上有 System.MulticastDelegate（ECMA-335 II.14.6）。走到 System.Object 还没有就不是；类型或链上某环查不到为 null。</summary>
    public bool? IsDelegate(TypeKey type)
    {
        if ((MatchUniqueType(type with { GenericArguments = default }) ?? MatchUniqueType(type)) is not { } current)
        {
            return null;
        }

        var seen = new HashSet<int>();
        while (seen.Add(current.Index))
        {
            if (current is { Namespace: "System", Name: "MulticastDelegate" })
            {
                return true;
            }

            if (current.ParentTypeIndex is not { } parent)
            {
                return false;
            }

            if (!_facts.Types.TryGetValue(parent, out var fact))
            {
                return null;
            }

            current = fact.Value;
        }

        return null;
    }

    /// <summary>委托的 <c>Invoke</c> 方法的形参个数（编译器给委托生成的调用签名）。</summary>
    public int? InvokeParameterCount(TypeKey type)
    {
        if (IsDelegate(type) != true
            || (MatchUniqueType(type with { GenericArguments = default }) ?? MatchUniqueType(type)) is not { } definition)
        {
            return null;
        }

        for (var index = definition.Methods.Start; index < definition.Methods.End; index++)
        {
            if (_facts.Methods.TryGetValue(index, out var method) && method.Value.Name == "Invoke")
            {
                return method.Value.Parameters.Count;
            }
        }

        return null;
    }

    public bool? IsAssignableTo(TypeKey type, TypeKey target, TypeKey? contextDeclaringType = null)
    {
        if (TypeKey.SameDefinition(type, target)
            || !AreDistinctMetadataTypes(type, target)
                && CompilerGeneratedNames.SameTypeNameAllowingStrippedArity(type.FullName, target.FullName))
        {
            // 同定义但双方均为已构造泛型实例时必须校验实参（含协变/逆变）：
            // List<int> 绝不可赋给 List<string>！
            if (type.IsConstructed && target.IsConstructed)
            {
                return SameOrVariantInstantiation(type, target);
            }

            return true;
        }

        // 带约束的类型形参（where T : C, I 或传递约束 where T : U where U : C, I）可以隐式转换到约束类型及其基类与接口
        // （ECMA-334 §10.2.12「涉及类型形参的隐式转换」，ECMA-335 II.10.1.7）。
        // 答不能时不下结论（返回 null）——T 的实参可以是约束的任何派生 / 实现。
        if (IsBareTypeParameter(type)
            && ConstraintTypesOf(type).Any(constraint =>
                !TypeKey.SameDefinition(constraint, type)
                && (IsBareTypeParameter(constraint)
                    ? TypeKey.SameDefinition(constraint, target)
                    : IsAssignableTo(constraint, target, contextDeclaringType) == true)))
        {
            return true;
        }

        // 接口实现（含泛型实参代换与型变）、数组、泛型实例的父类：按超类型闭包（FactDbSemanticAdapters.Hierarchy）。
        if (AssignableByHierarchy(type, target) is true)
        {
            return true;
        }

        var current = MatchUniqueType(type);
        if (current is null)
        {
            return null;
        }

        // 接口可以隐式转换到 System.Object；对于互不继承的两个已知接口，闭包不含目标时明确返回 false。
        if (current.IsInterfaceFlag is true)
        {
            if (IsSystemObject(target))
            {
                return true;
            }

            if (MatchUniqueType(target) is { } targetDef && Supertypes(type) is { } ifaceClosure)
            {
                if (ifaceClosure.Any(super => SameOrVariantInstantiation(super, target)))
                {
                    return true;
                }

                if (targetDef.IsInterfaceFlag is true)
                {
                    return false;
                }
            }
        }

        var seen = new HashSet<int>();
        while (seen.Add(current.Index))
        {
            if (SameTypeDefinition(current, target))
            {
                // 目标是已构造泛型时，不能仅靠定义名匹配就判 true（如 Derived : Base<int> 不能赋给 Base<string>），
                // AssignableByHierarchy 已经做过实参代换校验；此处交由 NotInClosure 判定是否确定不兼容。
                if (!target.IsConstructed)
                {
                    return true;
                }

                return NotInClosure(type, target);
            }

            if (current.ParentTypeIndex is not { } parent)
            {
                // 到了 System.Object（或接口 / 没记父类的类型）：只有 Object 才算走完整条链。
                return current is { Namespace: "System", Name: "Object" } ? false : NotInClosure(type, target);
            }

            if (_facts.Types.TryGetValue(parent, out var fact))
            {
                current = fact.Value;
                continue;
            }

            // 泛型基类（GENERICINST）那一环：优先 ParentTypeSpecIndex（TypeIndex）；仅当 ParentTypeSpecIndex 为空且 ParentTypeIndex 不是有效 TypeDefinitionIndex 时兼容旧夹具。
            var parentSpecIndex = current.ParentTypeSpecIndex
                ?? (!_facts.Types.ContainsKey(parent) ? parent : (int?)null);
            if (parentSpecIndex is { } parentSpec
                && TypeKeyForTypeIndex(parentSpec) is { } instantiated)
            {
                if (!AreDistinctMetadataTypes(instantiated, target)
                    && CompilerGeneratedNames.SameTypeNameAllowingStrippedArity(instantiated.FullName, target.FullName))
                {
                    if (!target.IsConstructed || SameOrVariantInstantiation(instantiated, target))
                    {
                        return true;
                    }
                }

                if (TryParsePrintedGenericDefinition(instantiated) is { } definition)
                {
                    current = definition;
                    continue;
                }
            }

            return NotInClosure(type, target);
        }

        return null;
    }

    /// <summary>
    /// 两个键在 metadata 里分别落到不同的 TypeDefinition（典型如非泛型基类 <c>Serializer</c>/<c>Task</c> 与
    /// 泛型派生类 <c>Serializer&lt;T&gt;</c>/<c>Task&lt;T&gt;</c>）：按 ECMA-335 II.10.7.2 它们是不同类型，
    /// 不能因为剥掉 <c>`N</c> 后同名就把基类误判成可赋给派生类。
    /// </summary>
    private bool AreDistinctMetadataTypes(TypeKey left, TypeKey right) =>
        MatchUniqueType(left) is { } leftDef
        && MatchUniqueType(right) is { } rightDef
        && leftDef.Index != rightDef.Index;

    /// <summary>
    /// 泛型基类那一环 typedef 表里连不上（<c>class BrickModel : ModelBase&lt;BrickModel&gt;</c> 的 parentIndex 指 GENERICINST）：按超类型闭包回答。
    /// 闭包一直走到了 object、里面没有目标的定义，就是确定不能赋；有同一定义（实参对不上）或闭包不完整就不下结论。
    /// </summary>
    private bool? NotInClosure(TypeKey type, TypeKey target)
    {
        if (Supertypes(type) is not { } closure || !closure.Any(IsSystemObject))
        {
            return null;
        }

        var sameDef = closure.Where(super =>
            TypeKey.SameDefinition(super, target)
            || !AreDistinctMetadataTypes(super, target)
                && CompilerGeneratedNames.SameTypeNameAllowingStrippedArity(super.FullName, target.FullName)).ToList();
        if (sameDef.Count == 0)
        {
            return false;
        }

        // 若闭包里只有同定义但实参全部已闭合且均不兼容（例如 Derived : Base<int> 对 Base<string>），可确定返回 false。
        if (target.IsConstructed
            && sameDef.All(super => super.IsConstructed && !SameOrVariantInstantiation(super, target)))
        {
            return false;
        }

        return null;
    }

    private bool SameTypeDefinition(TypeDefinition definition, TypeKey target) =>
        string.Equals(definition.Name, target.Name, StringComparison.Ordinal)
        && string.Equals(definition.Namespace ?? string.Empty, target.Namespace ?? string.Empty, StringComparison.Ordinal)
        || (MatchUniqueType(target) is not { } targetDef || targetDef.Index == definition.Index)
            && CompilerGeneratedNames.SameTypeNameAllowingStrippedArity(
                string.IsNullOrEmpty(definition.Namespace) ? definition.Name : definition.Namespace + "." + definition.Name,
                target.FullName);

    private InstanceFieldBinding? UniqueInstanceFieldAtOffset(
        IReadOnlyList<TypeDefinition> types,
        long offset,
        TypeKey owner)
    {
        InstanceFieldBinding? found = null;
        foreach (var type in types)
        {
            if (BindInstanceFieldWithHeader(type, offset) is not { } binding)
            {
                continue;
            }

            binding = CloseGenericField(binding, type, type, owner);
            if (found is not null)
            {
                if (!string.Equals(
                    found.Key.Name,
                    binding.Key.Name,
                    StringComparison.Ordinal))
                {
                    return null;
                }

                continue;
            }

            found = binding;
        }

        return found;
    }

    private InstanceFieldBinding? BindInstanceField(TypeDefinition declaring, long offset) =>
        InstanceFieldsAtOffset(declaring, offset) is [var only] ? only : null;

    private List<InstanceFieldBinding> InstanceFieldsAtOffset(TypeDefinition declaring, long offset)
    {
        var found = new List<InstanceFieldBinding>();
        for (var index = declaring.Fields.Start; index < declaring.Fields.End; index++)
        {
            if (!_facts.Fields.TryGetValue(index, out var field)
                || field.Value.Offset is null
                || EffectiveInstanceOffset(declaring, field.Value) != offset
                || IsStaticField(field.Value))
            {
                continue;
            }

            found.Add(new InstanceFieldBinding(
                new FieldKey(
                    DeclaringTypeKey(declaring),
                    field.Value.Name,
                    field.Value.Token),
                field.Value.TypeIndex is { } typeIndex
                    ? ResolveType(typeIndex)
                    : new TypeConstraint.Unknown(field.Evidence)));
        }

        return found;
    }

    public IReadOnlyList<InstanceFieldBinding> InstanceFieldsAt(
        TypeKey owner,
        long offset,
        TypeKey? contextDeclaringType = null)
    {
        owner = LayoutOwner(owner);
        if (IsPrimitiveValueType(owner) || LooksGeneric(owner))
        {
            return [];
        }

        var types = TypesMatching(owner, contextDeclaringType);
        if (types.Length == 0 && !string.IsNullOrEmpty(owner.Assembly))
        {
            types = TypesMatching(owner with { Assembly = string.Empty }, contextDeclaringType);
        }

        if (types.Length != 1)
        {
            return [];
        }

        // 偏移口径与 BindInstanceFieldWithHeader 相同：值类型的字段表若按装箱布局记，先加上对象头。
        var declaring = types[0];
        var at = IsValueType(declaring) && _runtimeLayout?.ObjectHeaderSize is { } header && ValueTypeOffsetsAreBoxed(declaring, header)
            ? offset + header
            : offset;
        return InstanceFieldsAtOffset(declaring, at)
            .Select(binding => CloseGenericField(binding, declaring, declaring, owner))
            .ToList();
    }

    /// <summary>
    /// 泛型定义上的字段类型经常是 <c>T</c>。闭包派生类
    /// <c>Foo : Bar&lt;Closed&gt;</c> 的对象里，这个字段已经是 <c>Closed</c>。
    /// GENERICINST 实参来自父类 spec（DetectParents 填不上 ParentTypeIndex
    /// 的 2020–6000 都这样），或查询 TypeKey 自己带的实参。
    /// </summary>
    private InstanceFieldBinding CloseGenericField(
        InstanceFieldBinding binding,
        TypeDefinition queried,
        TypeDefinition fieldOwner,
        TypeKey owner)
    {
        if (ClosedGenericArguments(queried, fieldOwner, owner) is not { Length: > 0 } arguments)
        {
            return binding;
        }

        var closed = SubstituteTypeParameters(binding.Type, arguments);
        return ReferenceEquals(closed, binding.Type)
            ? binding
            : binding with { Type = closed };
    }

    private ImmutableArray<TypeKey>? ClosedGenericArguments(
        TypeDefinition queried,
        TypeDefinition fieldOwner,
        TypeKey owner)
    {
        if (owner.IsConstructed
            && TypeKeyFor(fieldOwner.Index) is { } definition
            && TypeKey.SameDefinition(owner, definition))
        {
            return owner.Arguments;
        }

        // Derived : Mid<Closed> : Base<T>。闭包实参只在最外层 GENERICINST 上，
        // 中间层父类 spec 仍是开放 T（UserLut 的 RenderTexture<T> : Component<T>）。
        // 带着已收拢的实参往基类走，VAR 用 GenericParameterPositions 对到槽位。
        ImmutableArray<TypeKey>? environment = null;
        var environmentOwner = -1;
        if (owner.IsConstructed
            && TypeKeyFor(queried.Index) is { } queriedKey
            && TypeKey.SameDefinition(owner, queriedKey))
        {
            environment = owner.Arguments;
            environmentOwner = queried.Index;
        }

        foreach (var index in TypeChainIndices(queried.Index))
        {
            if (!_facts.Types.TryGetValue(index, out var type))
            {
                continue;
            }

            if (type.Value.Index == fieldOwner.Index)
            {
                return environment is { Length: > 0 } ready && AreClosed(ready)
                    ? ready
                    : null;
            }

            if (!TryParentGenericInst(type.Value, out var genericDefinition, out var argumentIndices))
            {
                continue;
            }

            ImmutableArray<TypeKey>? closed = null;
            if (environment is { } current && type.Value.Index == environmentOwner)
            {
                closed = CloseArgumentIndices(argumentIndices, current);
            }
            else if (CloseArgumentIndices(argumentIndices, []) is { } raw && AreClosed(raw))
            {
                closed = raw;
            }

            if (closed is not { Length: > 0 } next)
            {
                continue;
            }

            environment = next;
            environmentOwner = genericDefinition;
            if (genericDefinition == fieldOwner.Index)
            {
                return next;
            }
        }

        return environment is { Length: > 0 } leftover
            && environmentOwner == fieldOwner.Index
            && AreClosed(leftover)
                ? leftover
                : null;
    }

    private bool TryParentGenericInst(
        TypeDefinition type,
        out int definition,
        out ImmutableArray<int> argumentIndices)
    {
        definition = 0;
        argumentIndices = default;
        foreach (var spec in ParentSpecIndices(type))
        {
            if (!_facts.TypeModels.TryGetValue(spec, out var model)
                || !model.CanRewrite
                || model.Value.Kind != 0x15
                || model.Value.GenericArgumentTypeIndices.IsDefaultOrEmpty)
            {
                continue;
            }

            var found = model.Value.GenericDefinitionIndex ?? model.Value.TypeDefinitionIndex;
            if (found is not { } index || !_facts.Types.ContainsKey(index))
            {
                continue;
            }

            definition = index;
            argumentIndices = model.Value.GenericArgumentTypeIndices;
            return true;
        }

        return false;
    }

    private ImmutableArray<TypeKey>? CloseArgumentIndices(
        ImmutableArray<int> indices,
        ImmutableArray<TypeKey> environment)
    {
        var closed = ImmutableArray.CreateBuilder<TypeKey>(indices.Length);
        foreach (var index in indices)
        {
            if (!_facts.TypeModels.TryGetValue(index, out var model) || !model.CanRewrite)
            {
                return null;
            }

            if (model.Value.Kind is 0x13 or 0x1E)
            {
                if (TypeParameterPosition(model.Value) is not { } position
                    || position < 0
                    || position >= environment.Length)
                {
                    return null;
                }

                closed.Add(environment[position]);
                continue;
            }

            if (model.Value.Kind == 0x15)
            {
                if (InstantiatedTypeKeyWithSubstitution(
                    model.Value,
                    environment,
                    model.Evidence,
                    0) is { } nested)
                {
                    closed.Add(nested);
                    continue;
                }

                if (InstantiatedTypeKey(model.Value, model.Evidence) is { IsConstructed: true } raw
                    && AreClosed(raw.Arguments))
                {
                    closed.Add(raw);
                    continue;
                }

                return null;
            }

            if (ManagedArrayType.KeyOf(ResolveType(index)) is not { } key)
            {
                return null;
            }

            closed.Add(key);
        }

        return closed.ToImmutable();
    }

    private bool AreClosed(ImmutableArray<TypeKey> arguments)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return false;
        }

        foreach (var argument in arguments)
        {
            if (TypeParameterSlot(argument) is not null)
            {
                return false;
            }

            if (argument.IsConstructed && !AreClosed(argument.Arguments))
            {
                return false;
            }
        }

        return true;
    }

    private static IEnumerable<int> ParentSpecIndices(TypeDefinition type)
    {
        if (type.ParentTypeSpecIndex is { } spec)
        {
            yield return spec;
        }

        if (type.ParentTypeIndex is { } parent && parent != type.ParentTypeSpecIndex)
        {
            yield return parent;
        }
    }

    private TypeConstraint SubstituteTypeParameters(
        TypeConstraint type,
        ImmutableArray<TypeKey> arguments)
    {
        return type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } reference
                when SubstituteKey(key, arguments) is { } closed =>
                ClosedConstraint(closed, reference.Evidence),
            TypeConstraint.ManagedValue { Type: { } key } value
                when SubstituteKey(key, arguments) is { } closed =>
                ClosedConstraint(closed, value.Evidence),
            TypeConstraint.ManagedByRef { Type: { } key } byRef
                when SubstituteKey(key, arguments) is { } closed =>
                byRef with { Type = closed },
            _ => type
        };
    }

    private TypeKey? SubstituteKey(TypeKey key, ImmutableArray<TypeKey> arguments)
    {
        // 数组（ECMA-335 SZARRAY / ARRAY）：元素照样代换，维数不变——List&lt;T&gt;._items 的 T[] 在 List&lt;S&gt; 里是 S[]。
        if (ManagedArrayType.RankOf(key.Name) is var rank and >= 1)
        {
            var suffix = ManagedArrayType.RankSuffix(rank);
            return SubstituteKey(key with { Name = key.Name[..^suffix.Length] }, arguments) is { } element
                ? element with { Name = element.Name + suffix }
                : null;
        }

        if (TypeParameterSlot(key) is { } slot)
        {
            return slot < arguments.Length ? arguments[slot] : null;
        }

        if (!key.IsConstructed)
        {
            return null;
        }

        var closed = ImmutableArray.CreateBuilder<TypeKey>(key.Arguments.Length);
        var changed = false;
        foreach (var argument in key.Arguments)
        {
            if (SubstituteKey(argument, arguments) is { } next)
            {
                closed.Add(next);
                changed = true;
            }
            else
            {
                closed.Add(argument);
            }
        }

        return changed ? key with { GenericArguments = closed.ToImmutable() } : null;
    }

    /// <summary>
    /// <see cref="TypeParameterKey"/> 把类级 VAR 写成 <c>T</c> / <c>T1</c> / <c>T2</c>，
    /// 把双泛型 <c>C&lt;T&gt;.M&lt;U&gt;</c> 的方法级 MVAR 写成 <c>TM</c> / <c>TM1</c> / <c>TM2</c>。
    /// 命名空间和程序集都空，避免把 <c>Texture</c> 这种名字误当成类型参数。
    /// metadata 有时仍带着全局下标（<c>T2438</c>），用
    /// <see cref="FactDb.GenericParameterPositions"/> 收回容器内槽位。
    /// </summary>
    private int? TypeParameterSlot(TypeKey key)
    {
        if (key.Assembly.Length != 0 || key.Namespace.Length != 0 || key.IsConstructed)
        {
            return null;
        }

        if (PositionalMethodTypeParameter(key) is { } methodSlot)
        {
            return methodSlot;
        }

        if (key.Name == "T")
        {
            return 0;
        }

        if (!key.Name.StartsWith("T", StringComparison.Ordinal)
            || !int.TryParse(key.Name.AsSpan(1), out var index))
        {
            return null;
        }

        // 小数字就是容器内位置：TypeParameterKey 查得到位置时写的是位置，查不到时小下标也按位置写。先拿它当全局下标查表，
        // 碰上别的容器里那个形参的位置就错了位（ValueTuple`8.Rest 的 T7 被代成第 1 个实参）。只有查不到位置的大下标才是全局下标。
        if (index < 16)
        {
            return index;
        }

        return _facts.GenericParameterPositions.TryGetValue(index, out var position) ? position : null;
    }

    /// <summary>双泛型 <c>C&lt;T&gt;.M&lt;U&gt;</c> 的方法级类型形参键（<c>TM</c> / <c>TM1</c> / <c>TM2</c>…）在方法容器内的槽位。</summary>
    internal static int? PositionalMethodTypeParameter(TypeKey key) =>
        key.Assembly.Length == 0 && key.Namespace.Length == 0 && !key.IsConstructed
            ? PositionalMethodTypeParameterName(key.Name)
            : null;

    internal static int? PositionalMethodTypeParameterName(string name)
    {
        if (name == "TM")
        {
            return 0;
        }

        return name.StartsWith("TM", StringComparison.Ordinal)
            && name.Length > 2
            && int.TryParse(name.AsSpan(2), System.Globalization.NumberStyles.None, System.Globalization.CultureInfo.InvariantCulture, out var position)
            && position > 0
                ? position
                : null;
    }

    private TypeConstraint ClosedConstraint(TypeKey key, EvidenceSet evidence)
    {
        // 实参是基元：和 ResolveType 读元数据一样落成标量。落成 System.Single 这颗值类型，`ValueTuple<PathNode, float>.Item2 < radius`
        // 就成了两个非数值比大小，写出来是 `(int)_.Item2 < (int)radius`。
        if (ManagedArrayType.ConstraintOf(key, evidence) is not TypeConstraint.ManagedReference and var primitive)
        {
            return primitive;
        }

        if (TypeDefinitionOf(key) is { } definition)
        {
            return IsValueType(definition)
                ? new TypeConstraint.ManagedValue(key, evidence)
                : new TypeConstraint.ManagedReference(key, evidence);
        }

        return new TypeConstraint.ManagedReference(key, evidence);
    }

    private TypeDefinition? TypeDefinitionOf(TypeKey key)
    {
        var types = TypesMatching(key, null);
        return types.Length == 1 ? types[0] : null;
    }

    public InstanceFieldBinding? FindClassFieldByIndex(
        TypeKey owner,
        int index,
        TypeKey? contextDeclaringType = null)
    {
        if (index < 0)
        {
            return null;
        }

        var types = TypesMatching(owner, contextDeclaringType);
        if (types.Length == 0 && !string.IsNullOrEmpty(owner.Assembly))
        {
            types = TypesMatching(owner with { Assembly = string.Empty }, contextDeclaringType);
        }

        if (types.Length != 1 && LooksGeneric(owner)
            && TryParsePrintedGenericDefinition(owner) is { } definition)
        {
            types = [definition];
        }

        InstanceFieldBinding? found = null;
        foreach (var declaring in types)
        {
            if (BindClassInstanceField(declaring, index) is not { } binding)
            {
                continue;
            }

            binding = CloseGenericField(binding, declaring, declaring, owner);
            if (found is not null
                && !string.Equals(found.Key.Name, binding.Key.Name, StringComparison.Ordinal))
            {
                return null;
            }

            found = binding;
        }

        return found;
    }

    /// <inheritdoc cref="IInstanceFieldLookup.FindClassStaticFieldByIndex"/>
    public InstanceFieldBinding? FindClassStaticFieldByIndex(
        TypeKey owner,
        int index,
        TypeKey? contextDeclaringType = null)
    {
        if (index < 0)
        {
            return null;
        }

        var types = TypesMatching(owner, contextDeclaringType);
        if (types.Length == 0 && !string.IsNullOrEmpty(owner.Assembly))
        {
            types = TypesMatching(owner with { Assembly = string.Empty }, contextDeclaringType);
        }

        if (types.Length != 1 && LooksGeneric(owner)
            && TryParsePrintedGenericDefinition(owner) is { } definition)
        {
            types = [definition];
        }

        return types is [var declaring] && BindClassInstanceField(declaring, index, wantStatic: true) is { } binding
            ? CloseGenericField(binding, declaring, declaring, owner)
            : null;
    }

    private InstanceFieldBinding? BindClassInstanceField(TypeDefinition declaring, int index, bool wantStatic = false)
    {
        var slot = declaring.Fields.Start + index;
        if (slot < declaring.Fields.Start
            || slot >= declaring.Fields.End
            || !_facts.Fields.TryGetValue(slot, out var field)
            || IsStaticField(field.Value) != wantStatic
            || IsLiteralField(field.Value))
        {
            return null;
        }

        return new InstanceFieldBinding(
            new FieldKey(
                DeclaringTypeKey(declaring),
                field.Value.Name,
                field.Value.Token),
            field.Value.TypeIndex is { } typeIndex
                ? ResolveType(typeIndex)
                : new TypeConstraint.Unknown(field.Evidence));
    }

    public InstanceFieldBinding? FindInstanceFieldByName(
        TypeKey owner,
        string fieldName,
        TypeKey? contextDeclaringType = null)
    {
        if (string.IsNullOrEmpty(fieldName))
        {
            return null;
        }

        owner = LayoutOwner(owner);

        var types = TypesMatching(owner, contextDeclaringType);
        if (types.Length == 0 && !string.IsNullOrEmpty(owner.Assembly))
        {
            types = TypesMatching(owner with { Assembly = string.Empty }, contextDeclaringType);
        }

        if (types.Length != 1
            && (LooksGeneric(owner) || CompilerGeneratedNames.LooksLikeCompilerGeneratedType(owner.Name))
            && TryParsePrintedGenericDefinition(owner) is { } definition)
        {
            types = [definition];
        }

        if (types.Length == 1)
        {
            return BindInstanceFieldByName(types[0], fieldName) is { } own
                ? CloseGenericField(own, types[0], types[0], owner)
                : BindInheritedInstanceFieldByName(types[0], fieldName, owner);
        }

        InstanceFieldBinding? found = null;
        foreach (var type in types)
        {
            if (BindInstanceFieldByName(type, fieldName) is not { } binding)
            {
                continue;
            }

            binding = CloseGenericField(binding, type, type, owner);
            if (found is not null)
            {
                return null;
            }

            found = binding;
        }

        return found;
    }

    public int? UnboxedInstanceSize(
        TypeKey owner,
        TypeKey? contextDeclaringType = null)
    {
        // 不带程序集的短名正是这份实例体的一个实参（打印形）：按那个类型量。
        if (string.IsNullOrEmpty(owner.Assembly) && !owner.IsConstructed && ResolvePrintedArgument(owner, bodyOnly: true) is { } printed)
        {
            owner = printed;
        }

        if (LooksGeneric(owner))
        {
            if (GenericValueLayout(owner, allowOpenTypeParameterAsReference: true) is { } genericLayout)
            {
                return (int)genericLayout.Size;
            }

            // 构造泛型值类型算不出布局时绝不能退回开放定义的占位大小（会造成 Nullable<byte>/Nullable<Rect> 等严重错位）；
            // 仅当处于非值特化的泛型方法上下文且全部实参为无 struct 约束的裸类型形参 / __Il2CppFullySharedGenericType 时才允许回退。
            if (ShouldRejectOpenGenericValueFallback(owner))
            {
                return null;
            }
        }

        var types = TypesMatching(owner, contextDeclaringType);
        if (types.Length == 0 && !string.IsNullOrEmpty(owner.Assembly))
        {
            types = TypesMatching(owner with { Assembly = string.Empty }, contextDeclaringType);
        }

        if (types.Length != 1
            || types[0].InstanceSize is not { } boxed
            || boxed <= 0)
        {
            // 嵌套结构体（JSONNode.KeyEnumerator）短名会撞车，TypesMatching 不唯一；
            // TypeDefinitionFor 按「外层.短名」能对上，装箱 instance_size 仍可用。
            if (TypeDefinitionFor(owner) is not { } index
                || !_facts.Types.TryGetValue(index, out var found)
                || found.Value.InstanceSize is not { } fallback
                || fallback <= 0
                || !IsValueType(found.Value))
            {
                return null;
            }

            boxed = fallback;
            var nestedHeader = _runtimeLayout?.ObjectHeaderSize ?? 0;
            return nestedHeader > 0 && boxed > nestedHeader
                ? boxed - (int)nestedHeader
                : boxed;
        }

        if (!IsValueType(types[0]))
        {
            return boxed;
        }

        var header = _runtimeLayout?.ObjectHeaderSize ?? 0;
        return header > 0 && boxed > header ? boxed - (int)header : boxed;
    }

    /// <summary>
    /// 值类型的全部实例字段（未装箱位移、类型）。泛型实例按实参重新布局；普通值类型取唯一定义的字段表，
    /// fieldOffsets 是装箱布局时减掉对象头。有任何一个实例字段缺位移或类型就返回 null——调用方据此判断「这几个字节
    /// 不属于任何字段」，表不完整时不能下这个结论。
    /// </summary>
    public IReadOnlyList<(long Offset, InstanceFieldBinding Field)>? CompleteUnboxedInstanceFields(
        TypeKey owner,
        TypeKey? contextDeclaringType = null)
    {
        if (string.IsNullOrEmpty(owner.Assembly) && !owner.IsConstructed && ResolvePrintedArgument(owner, bodyOnly: true) is { } printed)
        {
            owner = printed;
        }

        if (LooksGeneric(owner))
        {
            if (GenericValueLayout(owner, allowOpenTypeParameterAsReference: true) is { } layout)
            {
                return [.. layout.Fields.Select(field => (field.Offset, new InstanceFieldBinding(
                    new FieldKey(DeclaringTypeKey(layout.Definition), field.Field.Name, field.Field.Token),
                    field.Type)))];
            }

            if (ShouldRejectOpenGenericValueFallback(owner))
            {
                return null;
            }
        }

        var types = TypesMatching(owner, contextDeclaringType);
        TypeDefinition? declaring = types.Length == 1
            ? types[0]
            : TypeDefinitionFor(owner) is { } index && _facts.Types.TryGetValue(index, out var found)
                ? found.Value
                : null;
        if (declaring is null || !IsValueType(declaring) || _runtimeLayout?.ObjectHeaderSize is not { } header)
        {
            return null;
        }

        var boxed = ValueTypeOffsetsAreBoxed(declaring, header);
        var fields = new List<(long Offset, InstanceFieldBinding Field)>();
        for (var fieldIndex = declaring.Fields.Start; fieldIndex < declaring.Fields.End; fieldIndex++)
        {
            if (!_facts.Fields.TryGetValue(fieldIndex, out var field) || !field.CanRewrite)
            {
                return null;
            }

            if (IsStaticField(field.Value))
            {
                continue;
            }

            if (field.Value.Offset is not { } offset || field.Value.TypeIndex is not { } typeIndex)
            {
                return null;
            }

            fields.Add((
                boxed ? offset - header : offset,
                new InstanceFieldBinding(
                    new FieldKey(DeclaringTypeKey(declaring), field.Value.Name, field.Value.Token),
                    ResolveType(typeIndex, field.Evidence))));
        }

        return fields;
    }

    public bool IsEmptyValueType(TypeKey owner, TypeKey? contextDeclaringType = null)
    {
        var resolved = BodyInstanceOf(owner) ?? owner;
        if (string.IsNullOrEmpty(resolved.Assembly)
            && !resolved.IsConstructed
            && ResolvePrintedArgument(resolved, bodyOnly: true) is { } printed)
        {
            resolved = printed;
        }

        return IsValueType(resolved, contextDeclaringType) == true
            && CompleteUnboxedInstanceFields(resolved, contextDeclaringType) is { Count: 0 };
    }

    public bool? IsValueType(TypeKey owner, TypeKey? contextDeclaringType = null)
    {
        // 数组（T[]、T[,]）总是引用类型（ECMA-335 I.8.9.1）：metadata 里没有叫这个名字的类型定义，按名字查不到不等于判不出。
        // sanandreas WorldSystemWithDistanceLevels 的 `TryGetValue(id, out FocusPoint[] value)`：out 槽判不出值类型性就量不出宽，没收成局部。
        if (ManagedArrayType.IsArray(owner))
        {
            return false;
        }

        // 不带程序集的短名正是这份实例体的一个实参（打印形）：按那个类型判。
        if (string.IsNullOrEmpty(owner.Assembly) && !owner.IsConstructed && ResolvePrintedArgument(owner, bodyOnly: true) is { } printed)
        {
            owner = printed;
        }

        // 泛型实例（含 script.json 那种把实参写进名字的 `Enumerator<object>`）：算得出值类型布局就是值类型。
        if (LooksGeneric(owner) && GenericValueLayout(owner) is not null)
        {
            return true;
        }

        var types = TypesMatching(owner, contextDeclaringType);
        if (types.Length == 0 && !string.IsNullOrEmpty(owner.Assembly))
        {
            types = TypesMatching(owner with { Assembly = string.Empty }, contextDeclaringType);
        }

        if (types.Length != 1 && LooksGeneric(owner) && TryParsePrintedGenericDefinition(owner) is { } definition)
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1")
            {
                Console.Error.WriteLine($"[frame] IsValueType({owner}) 定义={definition.Namespace}.{definition.Name} parent={definition.ParentTypeIndex} → {IsValueType(definition)}");
            }

            return IsValueType(definition);
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1")
        {
            Console.Error.WriteLine($"[frame] IsValueType({owner}) matched={string.Join(",", types.Select(type => type.Namespace + "." + type.Name))} generic={LooksGeneric(owner)}");
        }

        return types.Length == 1 ? IsValueType(types[0]) : null;
    }

    public InstanceFieldBinding? FindEnclosingValueField(
        TypeKey owner,
        long offset,
        out long fieldOffset,
        TypeKey? contextDeclaringType = null)
    {
        fieldOffset = 0;
        owner = LayoutOwner(owner);
        // 泛型值类型 / 闭泛型类：按重算的布局找罩住该偏移的值类型字段。
        if (LooksGeneric(owner)
            && (GenericValueLayout(owner, allowOpenTypeParameterAsReference: true)
                ?? GenericClassLayout(owner, allowOpenTypeParameterAsReference: true)) is { } genericLayout)
        {
            foreach (var field in genericLayout.Fields)
            {
                if (field.Type is TypeConstraint.ManagedValue { Type: { } nestedType }
                    && !IsPrimitiveValueType(nestedType)
                    && field.Offset < offset
                    && offset < field.Offset + field.Size)
                {
                    fieldOffset = field.Offset;
                    return new InstanceFieldBinding(
                        new FieldKey(
                            DeclaringTypeKey(genericLayout.Definition),
                            field.Field.Name,
                            field.Field.Token),
                        field.Type);
                }
            }

            // 本类字段区间之前的是父类实例的字段（值类型没有继承）。
            if (IsValueType(genericLayout.Definition) || offset >= genericLayout.Fields[0].Offset)
            {
                return null;
            }

            foreach (var link in TypeChainIndices(genericLayout.Definition.Index).Skip(1))
            {
                if (_facts.Types.TryGetValue(link, out var parent)
                    && TryEnclosingOnType(parent.Value, owner, offset, contextDeclaringType, out fieldOffset) is { } inherited)
                {
                    return inherited;
                }
            }

            return null;
        }

        var types = TypesMatching(owner, contextDeclaringType);
        if (types.Length == 0 && !string.IsNullOrEmpty(owner.Assembly))
        {
            types = TypesMatching(owner with { Assembly = string.Empty }, contextDeclaringType);
        }

        // TweenerCore`3 这种闭泛型类在表里有很多实例化，按定义只有一份字段表。
        // 多个匹配时钉到那份定义，再用 owner 上的实参把 TPlugOptions 收成闭类型量体积。
        TypeDefinition declaring;
        if (types.Length == 1)
        {
            declaring = types[0];
        }
        else if (LooksGeneric(owner) && TryParsePrintedGenericDefinition(owner) is { } definition)
        {
            declaring = definition;
        }
        else
        {
            return null;
        }

        if (TryEnclosingOnType(declaring, owner, offset, contextDeclaringType, out fieldOffset) is { } own)
        {
            return own;
        }

        if (IsValueType(declaring))
        {
            return null;
        }

        foreach (var link in TypeChainIndices(declaring.Index).Skip(1))
        {
            if (!_facts.Types.TryGetValue(link, out var parent)
                || TryEnclosingOnType(
                    parent.Value,
                    owner,
                    offset,
                    contextDeclaringType,
                    out fieldOffset) is not { } inherited)
            {
                continue;
            }

            return inherited;
        }

        return null;
    }

    private InstanceFieldBinding? TryEnclosingOnType(
        TypeDefinition declaring,
        TypeKey owner,
        long offset,
        TypeKey? contextDeclaringType,
        out long fieldOffset)
    {
        fieldOffset = 0;
        var adjust = IsValueType(declaring)
            && _runtimeLayout?.ObjectHeaderSize is { } header
            && ValueTypeOffsetsAreBoxed(declaring, header)
                ? header
                : 0L;
        var target = offset + adjust;
        InstanceFieldBinding? best = null;
        var bestStart = -1L;
        for (var index = declaring.Fields.Start; index < declaring.Fields.End; index++)
        {
            if (!_facts.Fields.TryGetValue(index, out var field)
                || IsStaticField(field.Value)
                || field.Value.Offset is null
                || field.Value.TypeIndex is not { } typeIndex)
            {
                continue;
            }

            var start = EffectiveInstanceOffset(declaring, field.Value);
            if (start >= target || start <= bestStart)
            {
                continue;
            }

            if (ResolveType(typeIndex) is not TypeConstraint.ManagedValue type)
            {
                continue;
            }

            var closed = CloseGenericField(
                new InstanceFieldBinding(
                    new FieldKey(
                        DeclaringTypeKey(declaring),
                        field.Value.Name,
                        field.Value.Token),
                    type),
                declaring,
                declaring,
                owner);
            if (closed.Type is not TypeConstraint.ManagedValue { Type: { } fieldType }
                || IsPrimitiveValueType(fieldType)
                || UnboxedInstanceSize(fieldType, owner) is not { } size
                || target >= start + size)
            {
                continue;
            }

            best = closed;
            bestStart = start;
        }

        if (best is null)
        {
            return null;
        }

        fieldOffset = bestStart - adjust;
        return best;
    }

    private InstanceFieldBinding? BindInstanceFieldByName(TypeDefinition declaring, string fieldName)
    {
        InstanceFieldBinding? found = null;
        for (var index = declaring.Fields.Start; index < declaring.Fields.End; index++)
        {
            if (!_facts.Fields.TryGetValue(index, out var field)
                || IsStaticField(field.Value)
                || !CompilerGeneratedNames.SameField(field.Value.Name, fieldName))
            {
                continue;
            }

            if (found is not null)
            {
                return null;
            }

            found = new InstanceFieldBinding(
                new FieldKey(
                    DeclaringTypeKey(declaring),
                    field.Value.Name,
                    field.Value.Token),
                field.Value.TypeIndex is { } typeIndex
                    ? ResolveType(typeIndex)
                    : new TypeConstraint.Unknown(field.Evidence));
        }

        return found;
    }

    /// <summary>
    /// 按名字沿父类链找字段。派生类上的 <c>model</c> 实际在
    /// <c>PostProcessingComponent&lt;T&gt;</c> 上，只查本类表是空的。
    /// </summary>
    private InstanceFieldBinding? BindInheritedInstanceFieldByName(
        TypeDefinition declaring,
        string fieldName,
        TypeKey owner)
    {
        if (IsValueType(declaring))
        {
            return null;
        }

        foreach (var link in TypeChainIndices(declaring.Index).Skip(1))
        {
            if (_facts.Types.TryGetValue(link, out var parent)
                && BindInstanceFieldByName(parent.Value, fieldName) is { } inherited)
            {
                return CloseGenericField(inherited, declaring, parent.Value, owner);
            }
        }

        return null;
    }

    public InstanceFieldBinding? FindStateField(
        TypeKey owner,
        TypeKey? contextDeclaringType = null)
    {
        var types = OwnerTypes(owner, contextDeclaringType);
        InstanceFieldBinding? found = null;
        foreach (var type in types)
        {
            if (BindProtocolField(type, "1__state") is not { } binding)
            {
                continue;
            }

            if (found is not null)
            {
                return null;
            }

            found = binding;
        }

        return found;
    }

    public InstanceFieldBinding? FindThisCaptureField(
        TypeKey owner,
        TypeKey? capturedType = null,
        TypeKey? contextDeclaringType = null)
    {
        var types = OwnerTypes(owner, contextDeclaringType);
        InstanceFieldBinding? found = null;
        foreach (var type in types)
        {
            if (BindThisCaptureField(type, capturedType) is not { } binding)
            {
                continue;
            }

            if (found is not null)
            {
                return null;
            }

            found = binding;
        }

        return found;
    }

    private TypeDefinition[] OwnerTypes(TypeKey owner, TypeKey? contextDeclaringType)
    {
        var types = TypesMatching(owner, contextDeclaringType);
        if (types.Length == 0 && !string.IsNullOrEmpty(owner.Assembly))
        {
            types = TypesMatching(owner with { Assembly = string.Empty }, contextDeclaringType);
        }

        if (types.Length > 0)
        {
            return types;
        }

        var named = _facts.Types.Values
            .Where(fact => fact.CanRewrite && MatchesOwner(
                fact.Value,
                owner with { Assembly = string.Empty }))
            .Select(fact => fact.Value)
            .ToArray();
        if (contextDeclaringType is { Assembly.Length: > 0 } context)
        {
            var sameAssembly = named
                .Where(type => AssemblyCompatible(type.AssemblyName, context.Assembly))
                .ToArray();
            if (sameAssembly.Length > 0)
            {
                return sameAssembly;
            }
        }

        return named;
    }

    private InstanceFieldBinding? BindProtocolField(TypeDefinition declaring, string marker)
    {
        InstanceFieldBinding? found = null;
        for (var index = declaring.Fields.Start; index < declaring.Fields.End; index++)
        {
            if (!_facts.Fields.TryGetValue(index, out var field)
                || IsStaticField(field.Value)
                || !CompilerGeneratedNames.ContainsNormalized(field.Value.Name, marker))
            {
                continue;
            }

            if (found is not null)
            {
                return null;
            }

            found = new InstanceFieldBinding(
                new FieldKey(
                    DeclaringTypeKey(declaring),
                    field.Value.Name,
                    field.Value.Token),
                field.Value.TypeIndex is { } typeIndex
                    ? ResolveType(typeIndex)
                    : new TypeConstraint.Unknown(field.Evidence));
        }

        return found;
    }

    private InstanceFieldBinding? BindThisCaptureField(
        TypeDefinition declaring,
        TypeKey? capturedType)
    {
        InstanceFieldBinding? found = null;
        for (var index = declaring.Fields.Start; index < declaring.Fields.End; index++)
        {
            if (!_facts.Fields.TryGetValue(index, out var field)
                || IsStaticField(field.Value)
                || !CompilerGeneratedNames.ContainsNormalized(field.Value.Name, "4__this"))
            {
                continue;
            }

            var binding = new InstanceFieldBinding(
                new FieldKey(
                    DeclaringTypeKey(declaring),
                    field.Value.Name,
                    field.Value.Token),
                field.Value.TypeIndex is { } typeIndex
                    ? ResolveType(typeIndex)
                    : new TypeConstraint.Unknown(field.Evidence));
            if (capturedType is { } expected
                && ManagedTypeOf(binding.Type) is { } fieldType
                && !TypeKey.SameDefinition(fieldType, expected)
                && !CompilerGeneratedNames.SameTypeName(fieldType.Name, expected.Name)
                && !CompilerGeneratedNames.SameTypeName(fieldType.FullName, expected.FullName))
            {
                continue;
            }

            if (found is not null)
            {
                return null;
            }

            found = binding;
        }

        return found;
    }

    public InstanceFieldBinding? FindInstanceFieldByLayoutIndex(
        TypeKey owner,
        int index,
        TypeKey? contextDeclaringType = null)
    {
        if (index < 0)
        {
            return null;
        }

        var fields = LayoutInstanceFields(owner, contextDeclaringType);
        if (index < fields.Count)
        {
            return fields[index].Binding;
        }

        // 开放泛型结构体（如 KeyedPriorityQueue`3.HeapNode`3）在元数据里没有具体字节位移，
        // 按 ECMA-335 顺序布局规则，实例字段声明顺序即布局序号（显式布局除外）。
        if (fields.Count == 0 && FindDeclaredInstanceFieldByIndex(owner, index, contextDeclaringType) is { } declared)
        {
            return declared;
        }

        return null;
    }

    private InstanceFieldBinding? FindDeclaredInstanceFieldByIndex(
        TypeKey owner,
        int index,
        TypeKey? contextDeclaringType)
    {
        var types = TypesMatching(owner, contextDeclaringType);
        if (types.Length == 0 && !string.IsNullOrEmpty(owner.Assembly))
        {
            types = TypesMatching(owner with { Assembly = string.Empty }, contextDeclaringType);
        }

        if (types.Length != 1
            && TypeDefinitionFor(owner) is { } nested
            && _facts.Types.TryGetValue(nested, out var nestedFact)
            && IsValueType(nestedFact.Value))
        {
            types = [nestedFact.Value];
        }

        if (types.Length != 1)
        {
            return null;
        }

        var declaring = types[0];
        // 仅对开放泛型定义启用声明顺序回退（ECMA-335 / CLR 禁止泛型类型使用 ExplicitLayout）。
        if (GenericParameterCount(declaring) <= 0)
        {
            return null;
        }

        var current = 0;
        for (var slot = declaring.Fields.Start; slot < declaring.Fields.End; slot++)
        {
            if (!_facts.Fields.TryGetValue(slot, out var field) || IsStaticField(field.Value))
            {
                continue;
            }

            if (current == index)
            {
                return new InstanceFieldBinding(
                    new FieldKey(
                        DeclaringTypeKey(declaring),
                        field.Value.Name,
                        field.Value.Token),
                    field.Value.TypeIndex is { } typeIndex
                        ? ResolveType(typeIndex)
                        : new TypeConstraint.Unknown(field.Evidence));
            }

            current++;
        }

        return null;
    }

    public InstanceFieldBinding? FindAdjacentInstanceField(
        TypeKey owner,
        string fieldName,
        int delta,
        TypeKey? contextDeclaringType = null)
    {
        if (delta == 0 || string.IsNullOrEmpty(fieldName))
        {
            return null;
        }

        var fields = LayoutInstanceFields(LayoutOwner(owner), contextDeclaringType);
        var index = fields.FindIndex(field =>
            CompilerGeneratedNames.Same(field.Binding.Key.Name, fieldName));
        if (index < 0)
        {
            return null;
        }

        var next = index + delta;
        if (next < 0 || next >= fields.Count)
        {
            return null;
        }

        var current = fields[index];
        var adjacent = fields[next];
        // ldp s,s 只配对紧挨着的 float。float 后面隔了 padding 再跟引用，
        // 不是这一对。
        if (current.Binding.Type is TypeConstraint.Float)
        {
            if (adjacent.Binding.Type is not TypeConstraint.Float
                || adjacent.Offset != current.Offset + delta * InstanceOffsetFields.Float32Stride)
            {
                return null;
            }
        }

        // ldp w,w / ldr q 搬相邻同宽的 4/8 字节槽。枚举在类型模型里常是
        // ManagedValue，体积仍是底层整数，和前面的 int 差一个槽宽就是同一包。
        if (PackedLaneBytes(current.Binding.Type) is { } stride)
        {
            if (PackedLaneBytes(adjacent.Binding.Type) is not { } adjacentStride
                || adjacentStride != stride
                || adjacent.Offset != current.Offset + delta * stride)
            {
                return null;
            }
        }

        return adjacent.Binding;
    }

    /// <summary>
    /// 一个字段占几个字节才算进 SIMD / 宽读的 lane。整数和枚举按宽度，
    /// 其它值类型按未装箱体积。类引用不算。
    /// </summary>
    private int? PackedLaneBytes(TypeConstraint type)
    {
        var bits = type switch
        {
            TypeConstraint.Integer { Width: > 0 and var width } => width,
            TypeConstraint.Float { Width: 32 } => 32,
            TypeConstraint.Enum { Underlying: { Width: > 0 and var width } } => width,
            TypeConstraint.Enum => 32,
            _ => 0
        };
        if (bits > 0)
        {
            return InstanceOffsetFields.IntegerByteStride(bits);
        }

        return type is TypeConstraint.ManagedValue { Type: { } key }
            && IsValueType(key) == true
            && UnboxedInstanceSize(key) is { } size
            && size is 1 or 2 or 4 or 8
            ? size
            : null;
    }

    private List<(int Offset, InstanceFieldBinding Binding)> LayoutInstanceFields(
        TypeKey owner,
        TypeKey? contextDeclaringType)
    {
        if (LooksGeneric(owner))
        {
            if ((GenericValueLayout(owner, allowOpenTypeParameterAsReference: true)
                    ?? GenericClassLayout(owner, allowOpenTypeParameterAsReference: true)) is { } genericLayout)
            {
                var declaringKey = DeclaringTypeKey(genericLayout.Definition);
                return genericLayout.Fields
                    .Select(field => (
                        (int)field.Offset,
                        new InstanceFieldBinding(new FieldKey(declaringKey, field.Field.Name, field.Field.Token), field.Type)))
                    .ToList();
            }

            if (ShouldRejectOpenGenericValueFallback(owner))
            {
                return [];
            }
        }

        var types = TypesMatching(owner, contextDeclaringType);
        if (types.Length == 0 && !string.IsNullOrEmpty(owner.Assembly))
        {
            types = TypesMatching(owner with { Assembly = string.Empty }, contextDeclaringType);
        }

        if (types.Length != 1
            && TypeDefinitionFor(owner) is { } nested
            && _facts.Types.TryGetValue(nested, out var nestedFact)
            && IsValueType(nestedFact.Value))
        {
            // 嵌套结构体的 TypeKey 命名空间是「外层全名」，TypesMatching 对不上
            // metadata 里的短命名空间。体积查询已经用这张表，字段布局也要走同一条。
            types = [nestedFact.Value];
        }

        if (types.Length != 1)
        {
            return [];
        }

        var declaring = types[0];
        var fields = new List<(int Offset, InstanceFieldBinding Binding)>();
        for (var slot = declaring.Fields.Start; slot < declaring.Fields.End; slot++)
        {
            if (!_facts.Fields.TryGetValue(slot, out var field)
                || IsStaticField(field.Value)
                || field.Value.Offset is not { } offset)
            {
                continue;
            }

            fields.Add((
                offset,
                new InstanceFieldBinding(
                    new FieldKey(
                        DeclaringTypeKey(declaring),
                        field.Value.Name,
                        field.Value.Token),
                    field.Value.TypeIndex is { } typeIndex
                        ? ResolveType(typeIndex)
                        : new TypeConstraint.Unknown(field.Evidence))));
        }

        fields.Sort((left, right) => left.Offset.CompareTo(right.Offset));
        return fields;
    }

    public long? StaticFieldsDisplacement => _runtimeLayout?.StaticFields;

    public long? DefaultsStringClassDisplacement => _runtimeLayout?.DefaultsStringClass;

    public TypeKey? DefaultsClassAt(long offset) =>
        _runtimeLayout?.DefaultsClasses is { } classes && classes.TryGetValue(offset, out var type)
            ? type
            : null;

    public long? CastClassDisplacement => _runtimeLayout?.CastClass;

    public long? TypeHierarchyDisplacement => _runtimeLayout?.TypeHierarchy;

    public long? TypeHierarchyDepthDisplacement => _runtimeLayout?.TypeHierarchyDepth;

    public long? MethodInfoKlassDisplacement => _runtimeLayout?.MethodInfoKlass;

    public long? ClassRgctxDataDisplacement => _runtimeLayout?.ClassRgctxData;

    public long? MethodInfoRgctxDataDisplacement => _runtimeLayout?.MethodInfoRgctxData;

    public long? MethodInfoMethodPointerDisplacement =>
        _runtimeLayout?.MethodInfoInvoke?.MethodPointer;

    public long? MethodInfoInvokerMethodDisplacement =>
        _runtimeLayout?.MethodInfoInvoke?.InvokerMethod;

    public long? MethodInfoVirtualMethodPointerDisplacement =>
        _runtimeLayout?.MethodInfoInvoke?.VirtualMethodPointer;

    public bool? MethodInfoInvokerHasReturnPointer =>
        _runtimeLayout?.MethodInfoInvoke?.HasReturnPointer;

    public long? PointerSize => _runtimeLayout?.PointerSize;

    public long? InterfaceOffsetsCountDisplacement => _runtimeLayout?.InterfaceDispatch?.InterfaceOffsetsCount;

    public long? InterfaceOffsetsDisplacement => _runtimeLayout?.InterfaceDispatch?.InterfaceOffsets;

    public long? VtableDisplacement => _runtimeLayout?.InterfaceDispatch?.Vtable;

    public long? ClassStackSlotSizeDisplacement => _runtimeLayout?.StackSlotSize;

    public long? ClassInstanceSizeDisplacement => _runtimeLayout?.InstanceSize;

    public long? ClassFieldsDisplacement => _runtimeLayout?.ClassFields;

    public long? ClassParentDisplacement => _runtimeLayout?.ClassParent;

    public TypeKey? DirectBaseType(TypeKey type)
    {
        var matches = TypesMatching(type, contextDeclaringType: null);
        if (matches.Length == 0 && !string.IsNullOrEmpty(type.Assembly))
        {
            matches = TypesMatching(type with { Assembly = string.Empty }, contextDeclaringType: null);
        }

        if (matches.Length != 1 || matches[0].ParentTypeIndex is not { } parentIndex)
        {
            return null;
        }

        if (!_facts.Types.TryGetValue(parentIndex, out var parentFact))
        {
            return null;
        }

        return DeclaringTypeKey(parentFact.Value);
    }

    public long? ClassNameDisplacement => _runtimeLayout?.ClassName;

    public long? ClassNamespaceDisplacement => _runtimeLayout?.ClassNamespace;

    public long? ClassElementClassDisplacement => _runtimeLayout?.ClassElementClass;

    public long? ClassElementSizeDisplacement => _runtimeLayout?.ClassElementSize;

    public InstanceFieldBinding? UniqueLiteralField(TypeKey owner, TypeKey valueType)
    {
        var types = TypesMatching(owner, contextDeclaringType: null);
        if (types.Length != 1)
        {
            return null;
        }

        var declaring = types[0];
        InstanceFieldBinding? found = null;
        for (var index = declaring.Fields.Start; index < declaring.Fields.End; index++)
        {
            if (!_facts.Fields.TryGetValue(index, out var field)
                || !IsLiteralField(field.Value)
                || field.Value.TypeIndex is not { } typeIndex)
            {
                continue;
            }

            var fieldType = ResolveType(typeIndex, field.Evidence);
            if (!LiteralTypeMatches(fieldType, valueType))
            {
                continue;
            }

            if (found is not null)
            {
                return null;
            }

            var key = DeclaringTypeKey(declaring);
            found = new InstanceFieldBinding(
                new FieldKey(key, field.Value.Name, field.Value.Token),
                fieldType);
        }

        return found;
    }

    private static bool LiteralTypeMatches(TypeConstraint fieldType, TypeKey valueType)
    {
        if (string.Equals(valueType.Name, "Int32", StringComparison.Ordinal)
            || string.Equals(valueType.Name, "int", StringComparison.Ordinal))
        {
            return fieldType is TypeConstraint.Integer { Width: 32 }
                || fieldType is TypeConstraint.ManagedValue { Type.Name: "Int32" or "int" };
        }

        if (string.Equals(valueType.Name, "Int64", StringComparison.Ordinal)
            || string.Equals(valueType.Name, "long", StringComparison.Ordinal))
        {
            return fieldType is TypeConstraint.Integer { Width: 64 }
                || fieldType is TypeConstraint.ManagedValue { Type.Name: "Int64" or "long" };
        }

        if (string.Equals(valueType.Name, "Boolean", StringComparison.Ordinal)
            || string.Equals(valueType.Name, "bool", StringComparison.Ordinal))
        {
            return fieldType is TypeConstraint.Integer { Width: 1 }
                || fieldType is TypeConstraint.ManagedValue { Type.Name: "Boolean" or "bool" };
        }

        return fieldType switch
        {
            TypeConstraint.ManagedValue { Type: { } key } =>
                TypeKey.SameDefinition(key, valueType),
            TypeConstraint.ManagedReference { Type: { } key } =>
                TypeKey.SameDefinition(key, valueType),
            TypeConstraint.Enum { Type: { } key } =>
                TypeKey.SameDefinition(key, valueType),
            TypeConstraint.Float { Width: 32 } =>
                valueType.Name is "Single" or "float",
            TypeConstraint.Float =>
                valueType.Name is "Double" or "double",
            _ => string.Equals(fieldType.ToString(), valueType.Name, StringComparison.Ordinal)
        };
    }

    public long? FieldInfoSize => _runtimeLayout?.FieldInfoSize;

    public long? FieldInfoOffsetDisplacement => _runtimeLayout?.FieldInfoOffset;

    public long? FieldInfoParentDisplacement => _runtimeLayout?.FieldInfoParent;

    public long? ClassByvalArgDisplacement => _runtimeLayout?.ByvalArg;

    public long? TypeValuetypeDisplacement => _runtimeLayout?.TypeValuetype;

    public long? ObjectHeaderSize => _runtimeLayout?.ObjectHeaderSize;

    public long? DelegateTargetDisplacement => _runtimeLayout?.DelegateInvoke?.Target;

    public MetadataUsageBinding? FindRgctxSlot(MethodKey method, int slotIndex)
    {
        if (method.Token is not { } token)
        {
            return null;
        }

        var module = ResolveMethodModule(method);
        var context = ResolveMethodRgctxContext(method);
        return BindingFromRgctx(module, token, slotIndex, context);
    }

    public int RgctxSlotCount(MethodKey method) =>
        method.Token is { } token
            ? _facts.RgctxSlotCount(ResolveMethodModule(method), token)
            : 0;

    private string ResolveMethodModule(MethodKey method)
    {
        if (!string.IsNullOrWhiteSpace(method.DeclaringType.Assembly))
        {
            return method.DeclaringType.Assembly;
        }

        var matched = MatchUniqueType(method.DeclaringType)
            ?? (PrintedGenericTypeKeys.TryParse(method.DeclaringType, out var parsed) ? MatchUniqueType(parsed.Definition) : null);
        return matched?.AssemblyName ?? string.Empty;
    }

    /// <summary>
    /// 一个地址是不是 metadata usage 槽（或指向槽的 GOT 项）以及槽的种类。给 helper 绑定按调用点实参来源分类用：
    /// 从 TypeInfo 槽读出的是 klass、从 Method 槽读出的是 MethodInfo*。
    /// </summary>
    public HelperWrapperBinder.UsageSlotDescription? DescribeUsageSlot(ulong address)
    {
        if (_facts.MetadataUsages.TryGetValue(address, out var direct))
        {
            return new HelperWrapperBinder.UsageSlotDescription(false, direct.Value.Kind);
        }

        if (_gotTargets?.Invoke(address) is { } target && _facts.MetadataUsages.TryGetValue(target, out var relocated))
        {
            return new HelperWrapperBinder.UsageSlotDescription(true, relocated.Value.Kind);
        }

        return null;
    }

    public MetadataUsageBinding? FindUsageAt(ulong address)
    {
        var evidence = EvidenceSet.Empty;
        if (!TryResolveUsageAt(address, ref evidence, out var usage))
        {
            return null;
        }

        if (usage.Value.Kind == NativeMetadataUsageKind.String)
        {
            var literal = _stringLiterals?.Invoke(usage.Value.Index);
            return literal is { CanRewrite: true }
                ? new MetadataUsageBinding(
                    SemanticUsageKind.StringLiteral,
                    literal.Value,
                    Constant: literal.Value)
                : null;
        }

        var binding = CreateUsageBinding(usage.Value);
        return binding.Kind switch
        {
            SemanticUsageKind.Type when binding.Type is not null => binding,
            SemanticUsageKind.Method when binding.Method is not null => binding,
            _ => null
        };
    }

    public MetadataUsageBinding? FindClassRgctxSlot(TypeKey owner, int slotIndex)
    {
        if (MatchUniqueType(owner) is not { Token: { } token } type)
        {
            return null;
        }

        var module = string.IsNullOrWhiteSpace(type.AssemblyName)
            ? owner.Assembly
            : type.AssemblyName;
        return BindingFromRgctx(module, token, slotIndex);
    }

    public int ClassRgctxSlotCount(TypeKey owner)
    {
        if (MatchUniqueType(owner) is not { Token: { } token } type)
        {
            return 0;
        }

        var module = string.IsNullOrWhiteSpace(type.AssemblyName)
            ? owner.Assembly
            : type.AssemblyName;
        return _facts.RgctxSlotCount(module, token);
    }

    /// <summary>
    /// CodeGenModule 的 RGCTX 按 <c>(image, token)</c> 索引。类表和方法表
    /// 共用这套解码，只是 token 来源不同，不能混查。
    /// </summary>
    /// <summary>
    /// RGCTX 槽里的方法是 MethodSpec 指定的那一个方法定义：显示名照 <see cref="MethodKey.ToString"/> 带上它的 token，
    /// 按名字解析 usage 时才能在同名、同泛型元数的重载里定到它（g2 Extensions 的 <c>ValueAtIndexExists&lt;T&gt;(T[], int)</c> /
    /// <c>(ICollection&lt;T&gt;, int)</c>）。名字解析（<see cref="FactDbVirtualDispatchResolver.TryParseUsageName"/>）照旧剥掉 <c>[…]</c>。
    /// </summary>
    private static MetadataUsageBinding WithMethodToken(MetadataUsageBinding binding) =>
        binding.Method is { Token: { } methodToken } && !binding.DisplayName.EndsWith("]", StringComparison.Ordinal)
            ? binding with { DisplayName = $"{binding.DisplayName}[0x{methodToken:X8}]" }
            : binding;

    private MetadataUsageBinding? BindingFromRgctx(string? module, uint token, int slotIndex, MethodKey? context = null)
    {
        if (string.IsNullOrWhiteSpace(module)
            || slotIndex < 0
            || !_facts.TryGetRgctx(module, token, slotIndex, out var entry))
        {
            return null;
        }

        if (entry.Value.Kind is Il2CppRgctxDataType.Type or Il2CppRgctxDataType.Class
            && context is { } inflated
            && _facts.TypeModels.TryGetValue(entry.Value.DataIndex, out var model)
            && SubstitutedType(entry.Value.DataIndex, model, inflated, model.Evidence, parametersInScope: true) is { } substituted
            && ManagedArrayType.KeyOf(substituted) is { } closed)
        {
            return new MetadataUsageBinding(SemanticUsageKind.Type, closed.ToString(), Type: closed);
        }

        return entry.Value.Kind switch
        {
            Il2CppRgctxDataType.Type or Il2CppRgctxDataType.Array =>
                CreateUsageBinding(
                    new MetadataUsage(
                        NativeMetadataUsageKind.Type,
                        checked((uint)entry.Value.DataIndex),
                        0)),
            Il2CppRgctxDataType.Class =>
                CreateUsageBinding(
                    new MetadataUsage(
                        NativeMetadataUsageKind.TypeInfo,
                        checked((uint)entry.Value.DataIndex),
                        0)),
            Il2CppRgctxDataType.Method =>
                WithMethodToken(context is { } scope
                    ? GenericMethodUsage(checked((uint)entry.Value.DataIndex), scope)
                    : CreateUsageBinding(
                        new MetadataUsage(
                            NativeMetadataUsageKind.GenericMethod,
                            checked((uint)entry.Value.DataIndex),
                            0))),
            // 约束调用项：槽里是被调的方法（带 Token 消歧重载并标明 ConstrainedCall = true）。
            Il2CppRgctxDataType.Constrained when RgctxBinder.DecodedConstrainedMethod(entry.Value.DataIndex, _facts.MetadataVersion) is var (usage, index) =>
                WithMethodToken((usage == NativeMetadataUsageKind.GenericMethod && context is { } constrainedScope
                    ? GenericMethodUsage(checked((uint)index), constrainedScope)
                    : CreateUsageBinding(new MetadataUsage(usage, checked((uint)index), 0))) with { ConstrainedCall = true }),
            Il2CppRgctxDataType.FieldOffset => FieldOffsetRgctxBinding(entry.Value, context),
            _ => null
        };
    }

    public InstanceFieldBinding? FindStaticField(TypeKey owner, long offset) =>
        FindStaticField(owner, offset, null);

    public InstanceFieldBinding? FindStaticField(
        TypeKey owner,
        long offset,
        TypeKey? contextDeclaringType)
    {
        var types = TypesMatching(owner, contextDeclaringType);
        if (types.Length == 0 && !string.IsNullOrEmpty(owner.Assembly))
        {
            types = TypesMatching(owner with { Assembly = string.Empty }, contextDeclaringType);
        }

        if (types.Length != 1 && contextDeclaringType is not null)
        {
            var unconstrained = TypesMatching(owner, contextDeclaringType: null);
            if (unconstrained.Length == 1)
            {
                types = unconstrained;
            }
            else if (unconstrained.Length > 1)
            {
                types = unconstrained;
            }
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STATICS") == "1")
        {
            Console.Error.WriteLine(
                $"[statics-field] {owner} +{offset} 候选 {types.Length}："
                + string.Join(" | ", types.Take(3).Select(type => $"{type.Namespace}|{type.Name}#{type.Index}["
                    + string.Join(",", Enumerable.Range(type.Fields.Start, Math.Max(0, type.Fields.End - type.Fields.Start))
                        .Select(index => _facts.Fields.TryGetValue(index, out var field) && OccupiesStaticStorage(field.Value) ? $"{field.Value.Name}@{field.Value.Offset}" : null)
                        .Where(text => text is not null)
                        .Take(6))
                    + "]")));
        }

        if (types.Length == 1)
        {
            return OnInstance(BindStaticField(types[0], offset, owner, contextDeclaringType), owner);
        }

        if (types.Length == 0)
        {
            var named = TypesNamedLike(owner);
            if (contextDeclaringType is { Assembly.Length: > 0 } context)
            {
                var sameAssembly = named
                    .Where(type => AssemblyCompatible(type.AssemblyName, context.Assembly))
                    .ToArray();
                if (sameAssembly.Length == 1)
                {
                    return BindStaticField(sameAssembly[0], offset);
                }

                if (sameAssembly.Length > 1)
                {
                    named = sameAssembly;
                }
            }

            return UniqueStaticFieldAtOffset(named, offset);
        }

        return UniqueStaticFieldAtOffset(types, offset);
    }

    /// <summary>
    /// 泛型类型的静态存储每个封闭实例各有一份（运行时每个实例一个 klass、一块 static_fields）：经封闭的宿主查到的静态字段，
    /// 键上的声明类型带着那个实例的实参，字段类型里的类型形参按同一组实参代换。只留定义的话 <c>C&lt;A&gt;.f</c> 与 <c>C&lt;B&gt;.f</c> 是同一把键，
    /// 发射时只能按元数补 object 写成 <c>C&lt;object&gt;.f</c>——另一个变量（Entities 的 <c>SharedTypeIndex&lt;T&gt;.Ref</c> 815 个实例全写成了一个）。
    /// 实参里还有类型形参的宿主（共享代码里经 RGCTX 拿到的 <c>C&lt;T&gt;</c>）是正在反编译的泛型定义自己，照旧按定义写。
    /// 只在宿主唯一对上一个类型定义、字段就是在那个定义上查到的时候挂：按名字猜出来的候选不是这个实例的字段。
    /// </summary>
    private InstanceFieldBinding? OnInstance(InstanceFieldBinding? binding, TypeKey owner)
    {
        if (binding is null
            || !owner.IsConstructed
            || binding.Key.DeclaringType.IsConstructed
            || !AreClosed(owner.Arguments))
        {
            return binding;
        }

        return new InstanceFieldBinding(
            binding.Key with { DeclaringType = owner },
            SubstituteTypeParameters(binding.Type, owner.Arguments));
    }

    /// <summary>
    /// mscorlib / netstandard 会各有一份 <c>String</c>。TypeInfo 常是
    /// <c>typeof:String</c>，<see cref="TypesMatching"/> 对不上唯一 typedef。
    /// 各份在同一偏移上的静态字段名一致才认——那是 BCL 自己的存储，不是某个游戏。
    /// </summary>
    private InstanceFieldBinding? UniqueStaticFieldAtOffset(
        IReadOnlyList<TypeDefinition> types,
        long offset)
    {
        InstanceFieldBinding? found = null;
        foreach (var type in types)
        {
            if (BindStaticField(type, offset) is not { } binding)
            {
                continue;
            }

            if (found is not null)
            {
                if (!string.Equals(found.Key.Name, binding.Key.Name, StringComparison.Ordinal))
                {
                    return null;
                }

                continue;
            }

            found = binding;
        }

        return found;
    }

    public ImmutableArray<ValueTypeField>? CompleteStaticFields(TypeKey owner)
    {
        if (MatchUniqueType(owner) is not { } declaring)
        {
            return null;
        }

        var key = DeclaringTypeKey(declaring);
        if (GenericStaticLayout(declaring, owner, contextDeclaringType: null) is { } staticLayout)
        {
            var closedFields = ImmutableArray.CreateBuilder<ValueTypeField>(staticLayout.Fields.Length);
            foreach (var field in staticLayout.Fields)
            {
                var declaredType = field.Field.TypeIndex is { } fieldTypeIndex
                    ? ResolveType(fieldTypeIndex)
                    : field.Type;
                closedFields.Add(new ValueTypeField(
                    new FieldKey(key, StaticAccessName(field.Field.Name, key), field.Field.Token),
                    checked((int)field.Offset),
                    declaredType));
            }

            return closedFields.ToImmutable();
        }

        var fields = ImmutableArray.CreateBuilder<ValueTypeField>();
        for (var index = declaring.Fields.Start; index < declaring.Fields.End; index++)
        {
            if (!_facts.Fields.TryGetValue(index, out var field))
            {
                return null;
            }

            if (!OccupiesStaticStorage(field.Value))
            {
                continue;
            }

            if (field.Value.Offset is not { } stored || field.Value.TypeIndex is not { } typeIndex)
            {
                return null;
            }

            if (Il2CppFieldOffsets.IsThreadLocalStatic(stored))
            {
                continue;
            }

            fields.Add(new ValueTypeField(
                new FieldKey(key, StaticAccessName(field.Value.Name, key), field.Value.Token),
                stored,
                ResolveType(typeIndex)));
        }

        return fields.ToImmutable();
    }

    public long? StaticFieldOffset(FieldKey field)
    {
        if (MatchUniqueType(field.DeclaringType) is not { } declaring)
        {
            return null;
        }

        if (GenericStaticLayout(declaring, field.DeclaringType, contextDeclaringType: null) is { } staticLayout)
        {
            long? genericFound = null;
            foreach (var candidate in staticLayout.Fields)
            {
                if (!(field.Token is { } token ? candidate.Field.Token == token : candidate.Field.Name == field.Name))
                {
                    continue;
                }

                if (genericFound is not null)
                {
                    return null;
                }

                genericFound = candidate.Offset;
            }

            return genericFound;
        }

        long? found = null;
        for (var index = declaring.Fields.Start; index < declaring.Fields.End; index++)
        {
            if (!_facts.Fields.TryGetValue(index, out var candidate)
                || candidate.Value.Offset is not { } stored
                || Il2CppFieldOffsets.IsThreadLocalStatic(stored)
                || !OccupiesStaticStorage(candidate.Value)
                || !(field.Token is { } token ? candidate.Value.Token == token : candidate.Value.Name == field.Name))
            {
                continue;
            }

            if (found is not null)
            {
                return null;
            }

            found = stored;
        }

        return found;
    }

    private InstanceFieldBinding? BindStaticField(
        TypeDefinition declaring,
        long offset,
        TypeKey? owner = null,
        TypeKey? contextDeclaringType = null)
    {
        var key = DeclaringTypeKey(declaring);
        if (owner is { } ownerKey && GenericStaticLayout(declaring, ownerKey, contextDeclaringType) is { } staticLayout)
        {
            GenericLayoutField? matched = null;
            foreach (var field in staticLayout.Fields)
            {
                if (field.Offset != offset)
                {
                    continue;
                }

                if (matched is not null)
                {
                    return null;
                }

                matched = field;
            }

            if (matched is null)
            {
                return null;
            }

            // 布局偏移按具体泛型实参算出；字段类型保持开放声明类型（与非泛型分支一致），
            // 由外层 OnInstance / StaticFieldAt 仅在宿主自身是闭泛型构造键时才代换实参，
            // 避免把引用共享泛型体（如 MonoSingleton<object>::get_Instance）的 T 静态字段错定成 object。
            var declaredType = matched.Field.TypeIndex is { } matchedTypeIndex
                ? ResolveType(matchedTypeIndex)
                : matched.Type;
            return new InstanceFieldBinding(
                new FieldKey(key, StaticAccessName(matched.Field.Name, key), matched.Field.Token),
                declaredType);
        }

        InstanceFieldBinding? found = null;
        for (var index = declaring.Fields.Start; index < declaring.Fields.End; index++)
        {
            if (!_facts.Fields.TryGetValue(index, out var field)
                || field.Value.Offset is not { } stored
                || Il2CppFieldOffsets.IsThreadLocalStatic(stored)
                || stored != offset
                || !OccupiesStaticStorage(field.Value))
            {
                continue;
            }

            if (found is not null)
            {
                return null;
            }

            found = new InstanceFieldBinding(
                new FieldKey(key, StaticAccessName(field.Value.Name, key), field.Value.Token),
                field.Value.TypeIndex is { } typeIndex
                    ? ResolveType(typeIndex)
                    : new TypeConstraint.Unknown(field.Evidence));
        }

        return found;
    }

    public InstanceFieldBinding? FindThreadStaticField(
        TypeKey owner,
        long offset,
        TypeKey? contextDeclaringType = null)
    {
        var types = TypesMatching(owner, contextDeclaringType);
        if (types.Length == 0 && !string.IsNullOrEmpty(owner.Assembly))
        {
            types = TypesMatching(owner with { Assembly = string.Empty }, contextDeclaringType);
        }

        if (types.Length != 1 && contextDeclaringType is not null)
        {
            types = TypesMatching(owner, contextDeclaringType: null);
        }

        if (types.Length != 1)
        {
            return null;
        }

        var declaring = types[0];
        InstanceFieldBinding? found = null;
        for (var index = declaring.Fields.Start; index < declaring.Fields.End; index++)
        {
            if (!_facts.Fields.TryGetValue(index, out var field)
                || !OccupiesStaticStorage(field.Value)
                || field.Value.Offset is not { } stored
                || !IsThreadLocalStaticOffset(stored)
                || ThreadLocalStorageOffset(stored) != offset)
            {
                continue;
            }

            if (found is not null)
            {
                return null;
            }

            var key = DeclaringTypeKey(declaring);
            found = new InstanceFieldBinding(
                new FieldKey(key, StaticAccessName(field.Value.Name, key), field.Value.Token),
                field.Value.TypeIndex is { } typeIndex
                    ? ResolveType(typeIndex)
                    : new TypeConstraint.Unknown(field.Evidence));
        }

        if (found is not null)
        {
            return found;
        }

        // 泛型定义不写入 fieldOffsets 的 THREAD_LOCAL_STATIC_MASK（0x80000000），
        // 按 [ThreadStatic] 特性及 FieldLayout::LayoutFields 的自然对齐从 0 起顺序推算偏移。
        if (CustomAttributes is not null)
        {
            var cursor = 0L;
            var args = owner.Arguments;
            var typeKey = DeclaringTypeKey(declaring);
            for (var index = declaring.Fields.Start; index < declaring.Fields.End; index++)
            {
                if (!_facts.Fields.TryGetValue(index, out var field)
                    || !OccupiesStaticStorage(field.Value)
                    || field.Value.Token is not { } token
                    || !CustomAttributes.IsThreadStatic(declaring.Index, token))
                {
                    continue;
                }

                var sizeAlign = field.Value.TypeIndex is { } tIdx
                    ? SizeAlignOfType(tIdx, args, allowOpenTypeParameterAsReference: true, depth: 0)
                    : null;
                var size = sizeAlign?.Size ?? 8;
                var align = Math.Max(1, sizeAlign?.Alignment ?? 8);
                cursor = (cursor + align - 1) / align * align;
                if (cursor == offset)
                {
                    return new InstanceFieldBinding(
                        new FieldKey(typeKey, StaticAccessName(field.Value.Name, typeKey), field.Value.Token),
                        field.Value.TypeIndex is { } typeIndex
                            ? ResolveType(typeIndex)
                            : new TypeConstraint.Unknown(field.Evidence));
                }

                cursor += size;
            }
        }

        return null;
    }

    public bool HasThreadStaticFields(TypeKey owner, TypeKey? contextDeclaringType = null)
    {
        var types = TypesMatching(owner, contextDeclaringType);
        if (types.Length == 0 && !string.IsNullOrEmpty(owner.Assembly))
        {
            types = TypesMatching(owner with { Assembly = string.Empty }, contextDeclaringType);
        }

        if (types.Length != 1 && contextDeclaringType is not null)
        {
            types = TypesMatching(owner, contextDeclaringType: null);
        }

        if (types.Length != 1)
        {
            return false;
        }

        var declaring = types[0];
        for (var index = declaring.Fields.Start; index < declaring.Fields.End; index++)
        {
            if (_facts.Fields.TryGetValue(index, out var field)
                && OccupiesStaticStorage(field.Value)
                && ((field.Value.Offset is { } stored && IsThreadLocalStaticOffset(stored))
                    || (field.Value.Token is { } token && CustomAttributes?.IsThreadStatic(declaring.Index, token) == true)))
            {
                return true;
            }
        }

        return false;
    }

    public InstanceFieldBinding? FindAdjacentStaticField(
        TypeKey owner,
        string fieldName,
        int delta,
        TypeKey? contextDeclaringType = null)
    {
        if (delta == 0 || string.IsNullOrEmpty(fieldName))
        {
            return null;
        }

        var fields = LayoutStaticFields(owner, contextDeclaringType);
        var index = fields.FindIndex(field =>
            CompilerGeneratedNames.Same(field.Binding.Key.Name, fieldName));
        if (index < 0)
        {
            return null;
        }

        var next = index + delta;
        if (next < 0 || next >= fields.Count)
        {
            return null;
        }

        var current = fields[index];
        var adjacent = fields[next];
        // ldp s,s / ldr d 一次搬两个 float 静态：只配对紧挨着的 float（与实例字段同一条规则）。
        if (current.Binding.Type is TypeConstraint.Float { Width: 32 })
        {
            return adjacent.Binding.Type is TypeConstraint.Float { Width: 32 }
                && adjacent.Offset == current.Offset + delta * InstanceOffsetFields.Float32Stride
                ? adjacent.Binding
                : null;
        }

        if (current.Binding.Type is TypeConstraint.Integer { Width: var bits })
        {
            var integerStride = InstanceOffsetFields.IntegerByteStride(bits);
            return adjacent.Binding.Type is TypeConstraint.Integer { Width: var adjacentBits }
                && adjacentBits == bits
                && adjacent.Offset == current.Offset + delta * integerStride
                ? adjacent.Binding
                : null;
        }

        // ldp x,x 只配对紧挨着的指针宽槽。中间隔了 int / padding
        // 再跟另一个引用，不是这一对。
        if (PointerSize is not { } stride
            || stride <= 0
            || adjacent.Offset != current.Offset + delta * (int)stride
            || !IsPointerSizedStorage(current.Binding.Type)
            || !IsPointerSizedStorage(adjacent.Binding.Type))
        {
            return null;
        }

        return adjacent.Binding;
    }

    private List<(int Offset, InstanceFieldBinding Binding)> LayoutStaticFields(
        TypeKey owner,
        TypeKey? contextDeclaringType)
    {
        var types = TypesMatching(owner, contextDeclaringType);
        if (types.Length == 0 && !string.IsNullOrEmpty(owner.Assembly))
        {
            types = TypesMatching(owner with { Assembly = string.Empty }, contextDeclaringType);
        }

        if (types.Length != 1 && contextDeclaringType is not null)
        {
            types = TypesMatching(owner, contextDeclaringType: null);
        }

        if (types.Length != 1)
        {
            return [];
        }

        var declaring = types[0];
        var key = DeclaringTypeKey(declaring);
        if (GenericStaticLayout(declaring, owner, contextDeclaringType) is { } staticLayout)
        {
            return [.. staticLayout.Fields
                .OrderBy(field => field.Offset)
                .Select(field => (
                    checked((int)field.Offset),
                    new InstanceFieldBinding(
                        new FieldKey(key, StaticAccessName(field.Field.Name, key), field.Field.Token),
                        field.Type)))];
        }

        var fields = new List<(int Offset, InstanceFieldBinding Binding)>();
        for (var slot = declaring.Fields.Start; slot < declaring.Fields.End; slot++)
        {
            if (!_facts.Fields.TryGetValue(slot, out var field)
                || !OccupiesStaticStorage(field.Value)
                || field.Value.Offset is not { } offset
                || offset < 0)
            {
                continue;
            }

            fields.Add((
                offset,
                new InstanceFieldBinding(
                    new FieldKey(key, StaticAccessName(field.Value.Name, key), field.Value.Token),
                    field.Value.TypeIndex is { } typeIndex
                        ? ResolveType(typeIndex)
                        : new TypeConstraint.Unknown(field.Evidence))));
        }

        fields.Sort((left, right) => left.Offset.CompareTo(right.Offset));
        return fields;
    }

    private static bool IsPointerSizedStorage(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer;

    public MethodKey? FindGetter(TypeKey owner, string fieldName)
    {
        if (string.IsNullOrEmpty(fieldName)
            || fieldName.Contains("k__BackingField", StringComparison.Ordinal))
        {
            return null;
        }

        var map = _inlinedGetters ??= BuildInlinedGetters();
        // 泛型实例（List<T>.Enumerator<ItemTileSlot>）的 getter 在泛型定义上：按定义找。
        var type = MatchUniqueType(owner) ?? (LooksGeneric(owner) ? TryParsePrintedGenericDefinition(owner) : null);

        if (type is not null)
        {
            return map.TryGetValue((type.Index, fieldName), out var getter) ? getter : null;
        }

        // 嵌套类型的短名（Enumerator）不唯一：在同名类型里找"有这个字段且有配对 getter"的那一个，唯一才认。
        MethodKey? found = null;
        foreach (var candidate in TypesNamedLike(owner))
        {
            if (!map.TryGetValue((candidate.Index, fieldName), out var getter))
            {
                continue;
            }

            if (found is not null && !found.Value.Equals(getter))
            {
                return null;
            }

            found = getter;
        }

        return found;
    }

    /// <inheritdoc cref="IInlinedGetterLookup.FindWrappingGetter"/>
    public MethodKey? FindWrappingGetter(TypeKey owner, TypeKey wrapper)
    {
        if (ValueTypeInstanceFields(wrapper) is not [{ Type: TypeConstraint.ManagedReference { Type: { } held } }]
            || IsAssignableTo(owner, held) != true
            || MatchUniqueType(owner) is not { } current)
        {
            return null;
        }

        // 最派生的那一层先找；这一层没有才沿父类链往上。同一层里有两个返回它的取值器就说不清是哪一个。
        var seen = new HashSet<int>();
        while (seen.Add(current.Index))
        {
            MethodKey? found = null;
            for (var index = current.Methods.Start; index < current.Methods.End; index++)
            {
                if (!_facts.Methods.TryGetValue(index, out var method)
                    || method.Value.IsStatic == true
                    || method.Value.Parameters.Count != 0
                    || !method.Value.Name.StartsWith("get_", StringComparison.Ordinal)
                    || method.Value.ReturnTypeIndex is not { } returnIndex
                    || ResolveType(returnIndex) is not TypeConstraint.ManagedValue { Type: { } returned }
                    || !TypeKey.SameDefinition(returned, wrapper))
                {
                    continue;
                }

                var key = new MethodKey(
                    DeclaringTypeKey(current),
                    method.Value.Name,
                    method.Value.Token);
                if (found is { } existing && !existing.Equals(key))
                {
                    return null;
                }

                found = key;
            }

            if (found is not null)
            {
                return found;
            }

            if (current.ParentTypeIndex is not { } parent || !_facts.Types.TryGetValue(parent, out var fact))
            {
                return null;
            }

            current = fact.Value;
        }

        return null;
    }

    public MethodKey? FindSetter(TypeKey owner, string fieldName)
    {
        if (string.IsNullOrEmpty(fieldName)
            || fieldName.Contains("k__BackingField", StringComparison.Ordinal))
        {
            return null;
        }

        var map = _inlinedSetters ??= BuildInlinedSetters();
        if (MatchUniqueType(owner) is not { } type)
        {
            return null;
        }

        return map.TryGetValue((type.Index, fieldName), out var setter)
            ? setter
            : null;
    }

    public int? FieldAccessMask(TypeKey owner, string fieldName)
    {
        if (string.IsNullOrEmpty(fieldName) || MatchUniqueType(owner) is not { } type)
        {
            return null;
        }

        for (var index = type.Fields.Start; index < type.Fields.End; index++)
        {
            if (!_facts.Fields.TryGetValue(index, out var field)
                || !string.Equals(field.Value.Name, fieldName, StringComparison.Ordinal))
            {
                continue;
            }

            return FieldAccess(field.Value);
        }

        return null;
    }

    /// <summary>
    /// 字段在 metadata 中的原始 <see cref="Il2CppType.Kind"/>（如 <c>0x0A</c>=I8/<c>long</c>，<c>0x18</c>=I/<c>nint</c>），
    /// 用于区分在 IR 中同降为 64 位整数的 <c>long</c> 与 <c>IntPtr</c>（例如显式布局联合体 <c>UnityEngine.jvalue</c> 的 <c>j</c> 与 <c>l</c>）。
    /// </summary>
    public byte? FieldMetadataTypeKind(TypeKey owner, string fieldName)
    {
        if (string.IsNullOrEmpty(fieldName) || MatchUniqueType(owner) is not { } type)
        {
            return null;
        }

        for (var index = type.Fields.Start; index < type.Fields.End; index++)
        {
            if (!_facts.Fields.TryGetValue(index, out var field)
                || !string.Equals(field.Value.Name, fieldName, StringComparison.Ordinal)
                || field.Value.TypeIndex is not { } typeIndex
                || !_facts.TypeModels.TryGetValue(typeIndex, out var model))
            {
                continue;
            }

            return model.Value.Kind;
        }

        return null;
    }

    public bool? IsInitOnly(FieldKey field)
    {
        // 带 token 的键按 token 认（嵌套类型的键只有短名，按名字可能认到同名的另一个类型）。
        var definition = field.Token is { } token
            ? OutliningFieldByToken(field.DeclaringType.Assembly, token)
            : null;
        definition ??= MatchUniqueType(field.DeclaringType) is { } owner ? FieldNamed(owner, field.Name) : null;
        return definition is { TypeIndex: { } typeIndex }
            && string.Equals(definition.Name, field.Name, StringComparison.Ordinal)
            && _facts.TypeModels.TryGetValue(typeIndex, out var model)
                ? (model.Value.Attributes & FieldAttributeInitOnly) != 0
                : null;
    }

    public bool? IsInitOnlyRange(TypeKey owner, long offset, int width)
    {
        // 泛型定义上的位移只是粗排（实例的布局按实参重算），说不清这一段落在哪个字段上。
        if (width <= 0
            || !owner.GenericArguments.IsDefaultOrEmpty
            || MatchUniqueType(owner) is not { } type
            || IsValueType(type)
            || type.Name.Contains('`', StringComparison.Ordinal))
        {
            return null;
        }

        var overlaps = 0;
        foreach (var link in TypeChainIndices(type.Index))
        {
            if (!_facts.Types.TryGetValue(link, out var declaring))
            {
                continue;
            }

            for (var index = declaring.Value.Fields.Start; index < declaring.Value.Fields.End; index++)
            {
                if (!_facts.Fields.TryGetValue(index, out var field)
                    || IsStaticField(field.Value)
                    || field.Value.Offset is not { } stored
                    || stored < 0
                    || FieldStoredWidth(field.Value) is not int size
                    || size <= 0)
                {
                    continue;
                }

                var start = EffectiveInstanceOffset(declaring.Value, field.Value);
                if (start >= offset + width || start + size <= offset)
                {
                    continue;
                }

                if (field.Value.TypeIndex is not { } typeIndex
                    || !_facts.TypeModels.TryGetValue(typeIndex, out var model)
                    || (model.Value.Attributes & FieldAttributeInitOnly) == 0)
                {
                    return false;
                }

                overlaps++;
            }
        }

        return overlaps > 0 ? true : null;
    }

    public ImmutableArray<TypeConstraint>? ConstructorParameterTypes(
        TypeKey owner,
        int argumentCount)
    {
        if (argumentCount < 0)
        {
            return null;
        }

        var types = TypesMatching(owner, contextDeclaringType: null);
        if (types.Length == 0 && !string.IsNullOrEmpty(owner.Assembly))
        {
            types = TypesMatching(owner with { Assembly = string.Empty }, contextDeclaringType: null);
        }

        ImmutableArray<TypeConstraint>? found = null;
        foreach (var type in types)
        {
            if (BindConstructorParameters(type, argumentCount) is not { } bound)
            {
                continue;
            }

            if (found is not null)
            {
                return null;
            }

            found = bound;
        }

        return found;
    }

    /// <inheritdoc cref="IConstructorSignatureLookup.HasInstanceConstructor"/>
    public bool? HasInstanceConstructor(TypeKey owner, int argumentCount)
    {
        var types = TypesMatching(owner, contextDeclaringType: null);
        if (types.Length == 0 && !string.IsNullOrEmpty(owner.Assembly))
        {
            types = TypesMatching(owner with { Assembly = string.Empty }, contextDeclaringType: null);
        }

        if (types.Length != 1)
        {
            return null;
        }

        var declaring = types[0];
        for (var index = declaring.Methods.Start; index < declaring.Methods.End; index++)
        {
            if (!_facts.Methods.TryGetValue(index, out var method)
                || method.Value.Name != ".ctor"
                || method.Value.IsStatic == true)
            {
                continue;
            }

            var indices = method.Value.ParameterTypeIndices;
            var count = !indices.IsDefaultOrEmpty ? indices.Length : method.Value.Parameters.Count;
            if (count == argumentCount)
            {
                return true;
            }
        }

        return false;
    }

    /// <inheritdoc cref="IConstructorSignatureLookup.HasConversionOperator"/>
    public bool HasConversionOperator(TypeKey from, TypeKey to)
    {
        foreach (var owner in TypesMatching(from, contextDeclaringType: null).Concat(TypesMatching(to, contextDeclaringType: null)))
        {
            for (var index = owner.Methods.Start; index < owner.Methods.End; index++)
            {
                if (_facts.Methods.TryGetValue(index, out var method)
                    && method.Value.Name is "op_Implicit" or "op_Explicit"
                    && method.Value.ReturnTypeIndex is { } result
                    && method.Value.ParameterTypeIndices is [var parameter]
                    && ResolveType(result, method.Evidence) is TypeConstraint.ManagedValue { Type: var returned }
                    && ResolveType(parameter, method.Evidence) is TypeConstraint.ManagedValue { Type: var taken }
                    && TypeKey.SameDefinition(returned, to)
                    && TypeKey.SameDefinition(taken, from))
                {
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>该类型是否声明了任意用户自定义转换运算符（<c>op_Implicit</c> / <c>op_Explicit</c>）。</summary>
    public bool HasAnyUserConversionOperator(TypeKey owner)
    {
        foreach (var type in TypesMatching(owner, contextDeclaringType: null))
        {
            for (var index = type.Methods.Start; index < type.Methods.End; index++)
            {
                if (_facts.Methods.TryGetValue(index, out var method)
                    && method.Value.Name is "op_Implicit" or "op_Explicit" or "op_CheckedExplicit")
                {
                    return true;
                }
            }
        }

        return false;
    }

    private ImmutableArray<TypeConstraint>? BindConstructorParameters(
        TypeDefinition declaring,
        int argumentCount)
    {
        ImmutableArray<TypeConstraint>? found = null;
        for (var index = declaring.Methods.Start; index < declaring.Methods.End; index++)
        {
            if (!_facts.Methods.TryGetValue(index, out var method)
                || method.Value.Name != ".ctor"
                || method.Value.IsStatic == true)
            {
                continue;
            }

            var indices = method.Value.ParameterTypeIndices;
            var count = !indices.IsDefaultOrEmpty
                ? indices.Length
                : method.Value.Parameters.Count;
            if (count != argumentCount
                || indices.IsDefaultOrEmpty
                || indices.Length != argumentCount)
            {
                continue;
            }

            var bound = indices
                .Select(typeIndex => ResolveType(typeIndex, method.Evidence))
                .ToImmutableArray();
            if (found is not null)
            {
                return null;
            }

            found = bound;
        }

        return found;
    }

    public SemanticMethodModel DescribeMethod(SsaMethod method)
    {
        if (_describedMethods.TryGetValue(method, out var cached))
        {
            return cached;
        }

        var described = DescribeMethod(method, default, default);
        _describedMethods[method] = described;
        return described;
    }

    /// <summary>
    /// 方法的返回值是否经隐藏的 <c>il2cppRetVal</c> 交回：完全共享的方法体里返回值的体积随 T 变（T 本身，或按值装着 T 的值类型）。
    /// 这一格在不在，决定了排在它后面的隐藏 <c>MethodInfo*</c> 落在哪：入口一侧排入参和调用一侧排出参用的是这同一条。
    /// 混合共享（如 <c>ObservablePrefDictionary&lt;TObservable, TValue&gt; where TObservable : ObservablePref&lt;TValue&gt;</c> 实例化为
    /// <c>&lt;object, __Il2CppFullySharedGenericType&gt;</c>）时，按入口登记的实参表与元数据引用类型约束逐位区分：
    /// <c>TObservable</c> 恒为 8 字节引用指针走 <c>x0</c>，只有真正落到完全共享占位 / 布局随占位变化的值类型才走 <c>il2cppRetVal</c>。
    /// </summary>
    internal bool ReturnsThroughSharedBuffer(MethodKey method, TypeConstraint returnType, int? returnTypeIndex, ulong? entryAddress = null)
    {
        if (method.Name is ".ctor" or ".cctor"
            || returnType is TypeConstraint.ManagedByRef
            || !(FullySharedGenericAbi.IsFullySharedGenericMethod(method)
                || entryAddress is { } entry && IsFullySharedEntry(entry)))
        {
            return false;
        }

        if (returnTypeIndex is { } index)
        {
            var (classArgs, methodArgs) = entryAddress is { } addr && _instanceArguments?.Invoke(addr) is { } inst
                ? inst
                : (default(ImmutableArray<int>), default(ImmutableArray<int>));
            return LayoutDependsOnGenericParameter(index, 0, classArgs, methodArgs, method);
        }

        if (returnType is TypeConstraint.ManagedReference { Type: { } refKey }
            && IsBareTypeParameter(refKey)
            && IsReferenceConstrainedInMethod(method, refKey.Name))
        {
            return false;
        }

        return FullySharedGenericAbi.IsOpenSharedReturn(returnType);
    }

    /// <summary>入口上登记的泛型实例是完全共享的那一份代码（实参里有完全共享占位）。</summary>
    private bool IsFullySharedEntry(ulong entry) =>
        _instanceArguments?.Invoke(entry) is var (classArguments, methodArguments)
        && classArguments.Concat(methodArguments).Any(argument => TypeKeyForTypeIndex(argument) is { } key && FullySharedGenericAbi.IsFullySharedGenericType(key));

    internal bool ReturnsThroughSharedBuffer(MethodKey method, int returnTypeIndex, EvidenceSet evidence, ulong? entryAddress) =>
        ReturnsThroughSharedBuffer(method, ResolveType(returnTypeIndex, evidence), returnTypeIndex, entryAddress);

    /// <summary>
    /// 同上，按入口地址和方法键认定义：与这个入口自己被反编译时（<see cref="DescribeMethod(SsaMethod, ImmutableArray{int}, ImmutableArray{int})"/>）是同一个答案。
    /// </summary>
    internal bool ReturnsThroughSharedBuffer(MethodKey method, ulong? entryAddress)
    {
        if (method.Name is ".ctor" or ".cctor"
            || !FullySharedGenericAbi.IsFullySharedGenericMethod(method) && !(entryAddress is { } entry && IsFullySharedEntry(entry)))
        {
            return false;
        }

        var definition = FindMethodAt(entryAddress) ?? FindMethod(method);
        var proven = definition is { CanRewrite: true } ? definition : null;
        var returnType = proven?.Value.ReturnTypeIndex is { } returnIndex
            ? ResolveType(returnIndex, proven.Evidence)
            : proven is null && NativeReturn(entryAddress) is { } native
                ? native
                : Unknown(proven?.Evidence);
        return ReturnsThroughSharedBuffer(method, returnType, proven?.Value.ReturnTypeIndex, entryAddress);
    }

    /// <param name="classArguments">这份入口是哪个泛型实例的（MethodSpec 的类实参，Il2CppType 下标）；不知道时为空。</param>
    /// <param name="methodArguments">同上，方法实参。</param>
    /// <remarks>
    /// 机器码是按实例的布局编的：<c>List&lt;Vector3&gt;.Add(T item)</c> 的 item 走 v0–v2，<c>List&lt;ValueTuple&lt;object, Int32Enum&gt;&gt;.Add</c> 的占两个通用寄存器，
    /// <c>List&lt;Matrix4x4&gt;.get_Item</c> 经 x8 返回。照定义里的 T 当一枚指针排，其后的形参连同隐藏的 <c>MethodInfo*</c> 整排错位。
    /// 这里只让寄存器的排法跟着实例走；报出去的形参类型照旧（引用共享的实例里 T 就是源码的 T）。实参是引用 / 完全共享占位的那几位
    /// 代出来不是值，排法不变。
    /// </remarks>
    public SemanticMethodModel DescribeMethod(SsaMethod method, ImmutableArray<int> classArguments, ImmutableArray<int> methodArguments)
    {
        var definition = FindMethodAt(method.EntryAddress) ?? FindMethod(method.Method);
        var provenDefinition = definition is { CanRewrite: true } ? definition : null;
        var isConstructor = method.Method.Name is ".ctor" or ".cctor";
        var isStatic = method.Method.Name == ".cctor"
            || method.Method.Name != ".ctor"
            && (provenDefinition is not null
                ? provenDefinition.Value.IsStatic ?? _defaultIsStatic
                : _defaultIsStatic);
        var receiver = isStatic ? null : FindInput(method, "x0");
        var parameterTypes = provenDefinition is null
            || provenDefinition.Value.ParameterTypeIndices.IsDefault
            ? ImmutableArray<int>.Empty
            : provenDefinition.Value.ParameterTypeIndices;
        var parameterCount = parameterTypes.Length != 0
            ? parameterTypes.Length
            : Math.Max(0, provenDefinition?.Value.Parameters.Count ?? 0);
        var names = provenDefinition is null || provenDefinition.Value.ParameterNames.IsDefault
            ? ImmutableArray<string>.Empty
            : provenDefinition.Value.ParameterNames;
        var resolvedParameterTypes = Enumerable.Range(0, parameterCount)
            .Select(index => index < parameterTypes.Length
                ? ResolveType(parameterTypes[index], provenDefinition?.Evidence)
                : Unknown(provenDefinition?.Evidence))
            .ToArray();
        var returnType = isConstructor
            ? new TypeConstraint.ManagedValue(
                new TypeKey("System.Private.CoreLib", "System", "Void"),
                EvidenceSet.Empty)
            : provenDefinition?.Value.ReturnTypeIndex is { } returnIndex
                ? ResolveType(returnIndex, provenDefinition.Evidence)
                : provenDefinition is null && NativeReturn(method.EntryAddress) is { } native
                    ? native
                    : Unknown(provenDefinition?.Evidence);
        // 返回值是布局随 T 变的值类型（`UniTask<T>`：字段里有 T）时同样体积未知、走 il2cppRetVal——形参那边按同一条判据传指针。
        // 只认 T 本身的话，`UniTask<T> get_Task()` 的 MethodInfo* 会落到返回缓冲那一格上（x1），真正的 x2 成了没人认的 live-in。
        // 反过来，值类型只是实参表里带着 T、字段里没有按值放的 T（`RentArray<T>`：`T[]`、int、`ArrayPool<T>`）体积是定的，照常按 AAPCS64 返回：
        // 有声明的返回类型时按布局判，不按「名字里有 T」判——那样 `Materialize<T>` 的 MethodInfo*（x1）被当成返回缓冲，RGCTX 全读在它上面。
        var sharedGenericReturn = ReturnsThroughSharedBuffer(
            method.Method,
            returnType,
            provenDefinition?.Value.ReturnTypeIndex,
            method.EntryAddress);
        classArguments = classArguments.IsDefault ? [] : classArguments;
        methodArguments = methodArguments.IsDefault ? [] : methodArguments;
        var instantiated = classArguments.Length + methodArguments.Length > 0;
        // 实例的实参把这一位（T 本身，或带着 T 的值类型）代成了值：它的布局才是这份机器码的排法。
        TypeConstraint? ValueOfInstance(int typeIndex, TypeConstraint declared) =>
            instantiated
            && ResolveInstantiatedType(typeIndex, classArguments, methodArguments, provenDefinition?.Evidence ?? EvidenceSet.Empty)
                is (TypeConstraint.ManagedValue or TypeConstraint.Enum or TypeConstraint.Integer or TypeConstraint.Float) and var closed
            && !TypeConstraintShape.Same(closed, declared)
                ? closed
                : null;
        var isFullyShared = FullySharedGenericAbi.IsFullySharedGenericMethod(method.Method)
            || method.EntryAddress is { } entryAddress && IsFullySharedEntry(entryAddress);
        // NativeCalleeInlining 提升的无元数据原生函数（<native>::sub_...）没有 IL2CPP 方法签名，
        // 绝不能把入口 x1 伪造成隐藏的 const MethodInfo*（否则会被当成无用元数据指针清零或剥离，
        // 破坏多寄存器参数的高位字如 ReadOnlySpan._length）；留成 live-in x1#0 交由内联点按实参寄存器替换。
        var isSyntheticNative = provenDefinition is null
            && method.Method.DeclaringType is { Assembly: "", Name: "<native>" };
        var abiReturnType = sharedGenericReturn
            ? Aapcs64Type.Void
            : TryClassifyValueTypeReturn(returnType) ?? Aapcs64Type.Pointer;
        var abiLayout = Aapcs64Abi.Instance.Classify(
            new Aapcs64MethodSignature(
                abiReturnType,
                resolvedParameterTypes.Select((type, index) =>
                    new Aapcs64Parameter(
                        index < names.Length ? names[index] : $"arg{index}",
                        index < parameterTypes.Length
                            ? ValueOfInstance(parameterTypes[index], type) is { } closed
                                ? ClassifyParameter(closed)
                                : AbiTypeForModel(
                                    parameterTypes[index],
                                    type,
                                    genericParametersAreReferences: !isFullyShared,
                                    classArguments,
                                    methodArguments,
                                    method.Method)
                            : AbiType(type))),
                hasThis: !isStatic,
                hasRuntimeMethod: !isSyntheticNative,
                hasSharedGenericReturn: sharedGenericReturn));
        var argumentLayouts = abiLayout.Parameters
            .Where(layout =>
                layout.Parameter.HiddenKind == Aapcs64HiddenArgumentKind.None)
            .ToArray();
        var parameters = ImmutableArray.CreateBuilder<SemanticParameterModel>();
        for (var index = 0; index < parameterCount; index++)
        {
            // struct/HFA 参数占多个寄存器（Color 占 v0-v3）。把它们全部收集成分量，lowering
            // 把首寄存器绑成整颗参数、其余绑成 compound_part；标量参数只有一个寄存器。
            var registers = index < argumentLayouts.Length
                ? argumentLayouts[index].Location.Registers
                : ImmutableArray<string>.Empty;
            var components = registers
                .Select(register => FindInput(method, register))
                .Where(value => value is not null)
                .Select(value => value!.Value)
                .ToImmutableArray();
            parameters.Add(new SemanticParameterModel(
                index,
                index < names.Length && !string.IsNullOrWhiteSpace(names[index])
                    ? names[index]
                    : $"arg{index}",
                resolvedParameterTypes[index],
                components.Length > 0 ? components[0] : null,
                components));
        }

        var runtimeParameter = abiLayout.Parameters
            .FirstOrDefault(layout => layout.Parameter.HiddenKind
                == Aapcs64HiddenArgumentKind.RuntimeMethod);
        SsaValueId? runtimeMethodValue = null;
        if (runtimeParameter?.Location.Registers is { Length: > 0 } runtimeRegisters)
        {
            runtimeMethodValue = FindInput(method, runtimeRegisters[0]);
        }

        var sharedReturnParameter = abiLayout.Parameters
            .FirstOrDefault(layout => layout.Parameter.HiddenKind
                == Aapcs64HiddenArgumentKind.SharedGenericReturn);
        SsaValueId? sharedGenericReturnValue = null;
        if (sharedReturnParameter?.Location.Registers is { Length: > 0 } sharedRegisters)
        {
            sharedGenericReturnValue = FindInput(method, sharedRegisters[0]);
        }

        // 本方法自己的 sret：入口 live-in x8，不是调用点给被调方的那一格。
        // 参数布局仍按 Pointer 返回排（x8 不占 GPR 形参），这里只把入口 x8 记下来。
        SsaValueId? structureReturnValue = null;
        var returnedValue = !isConstructor && provenDefinition?.Value.ReturnTypeIndex is { } closedReturnIndex
            ? ValueOfInstance(closedReturnIndex, returnType) ?? returnType
            : returnType;
        if (!sharedGenericReturn
            && ValueTypeAbiLayout.IsIndirectStructureReturn(TryClassifyValueTypeReturn(returnedValue)))
        {
            structureReturnValue = FindInput(method, "x8");
        }

        return new SemanticMethodModel(
            isStatic,
            returnType,
            parameters.ToImmutable(),
            receiver,
            runtimeMethodValue,
            sharedGenericReturnValue,
            structureReturnValue,
            StackOffset(runtimeParameter),
            StackOffset(sharedReturnParameter));

        // 指针宽的隐藏实参排到了栈上（x0–x7 被前面的实参占满）：相对入口 sp 的位移。
        static long? StackOffset(Aapcs64ParameterLayout? hidden) =>
            hidden is { Location: { Kind: Aapcs64LocationKind.Stack, StackOffset: { } offset } } ? offset : null;
    }

    public ProvenFact<SemanticConstant>? ResolveConstant(
        SsaMethod method,
        SsaValue value)
    {
        if (value.Constant is not { } constant)
        {
            return null;
        }

        var confidence = value.Evidence.Confidence;
        return new ProvenFact<SemanticConstant>(
            new SemanticConstant(constant, value.Type),
            confidence,
            value.Evidence);
    }

    public ProvenFact<ulong>? ResolveAddress(
        SsaMethod method,
        SsaOperation operation)
    {
        if (TryAttributeAddress(operation, "target", out var target))
        {
            return Fact(target, operation.Evidence);
        }

        // A direct branch carries an explicit `target`.  For an indirect call,
        // only the operand marked by the lifter as `target-input-index` is a
        // function pointer; constants in ordinary ABI lanes are user values
        // (often zero) and must never be reinterpreted as an address.
        if (operation.Attributes?.GetValueOrDefault("indirect") == "true"
            && operation.Attributes.GetValueOrDefault("target-input-index") is { } text
            && int.TryParse(text, NumberStyles.Integer, CultureInfo.InvariantCulture, out var index)
            && index >= 0
            && index < operation.Inputs.Length
            && method.Values.TryGetValue(operation.Inputs[index], out var targetValue)
            && targetValue.Constant is { } indirectTarget
            && indirectTarget != 0)
        {
            return Fact(indirectTarget, operation.Evidence);
        }

        return null;
    }

    public ProvenFact<MetadataUsageBinding>? ResolveUsage(
        SsaMethod method,
        SsaOperation operation)
    {
        var evidence = operation.Evidence;
        ProvenFact<MetadataUsage>? usage = null;
        var viaGot = false;
        foreach (var candidate in CandidateSlots(method, operation))
        {
            if (TryResolveUsageAt(candidate, ref evidence, out var found, out viaGot))
            {
                usage = found;
                break;
            }
        }

        // 访存本身落在 GOT 槽上：读出来的是重定位写进去的 usage 槽地址，不是槽值。
        // SlotBehindAddress 那条路是对已算出的地址再读一次，读到的总是槽值。
        var slotAddress = viaGot && operation.Opcode == MachineOpcode.Load;
        usage ??= SlotBehindAddress(method, operation, ref evidence);
        if (usage is null)
        {
            return TryResolveRgctxUsage(method, operation);
        }

        var binding = CreateUsageBinding(usage.Value);
        var confidence = usage.Confidence;
        evidence = usage.Evidence.Union(evidence);
        if (usage.Value.Kind == NativeMetadataUsageKind.String)
        {
            var literal = _stringLiterals?.Invoke(usage.Value.Index);
            if (literal is { CanRewrite: true })
            {
                binding = binding with
                {
                    DisplayName = literal.Value,
                    Constant = literal.Value
                };
                evidence = evidence.Union(literal.Evidence);
                confidence = Min(confidence, literal.Confidence);
            }
            else
            {
                confidence = EvidenceConfidence.Candidate;
            }
        }
        else if (binding is { Type: null, Method: null, Field: null })
        {
            // 槽的 kind 与 index 是事实，但还没有能把它翻成名字的表。名字没落地就不能当
            // Fact 用，否则下游会把 `methodSpec[123]` 这种占位当成已恢复的符号。
            confidence = EvidenceConfidence.Candidate;
        }

        return new ProvenFact<MetadataUsageBinding>(
            slotAddress ? binding with { IsSlotAddress = true } : binding,
            confidence,
            evidence);
    }

    /// <summary>
    /// 槽里装的是「被引用的那个东西」的指针，所以从槽地址读一次读到的还是同一个引用：
    /// 字符串字面量槽读出来是 <c>Il2CppString*</c>，<c>TypeInfo</c> 槽读出来是
    /// <c>Il2CppClass*</c>。<c>adrp; add; ldr [x,#0]</c> 这种写法把槽地址算在了另一条
    /// 指令上，访存本身没有常量输入可查，得回到算地址那条指令上去查。
    ///
    /// 只认位移为 0 的一跳：再往里就是在读被引用对象自己的字段（比如
    /// <c>klass-&gt;image</c>），那和这个槽引用的是不同的东西。
    /// </summary>
    private ProvenFact<MetadataUsage>? SlotBehindAddress(
        SsaMethod method,
        SsaOperation operation,
        ref EvidenceSet evidence)
    {
        if (operation.Opcode != MachineOpcode.Load
            || !TryAttributeInt(operation, "displacement", out var displacement)
            || displacement != 0
            || AddressInput(operation) is not { } address)
        {
            return null;
        }

        return UsageProducedBy(method, address, ref evidence);
    }

    /// <summary>
    /// 算出这个值的那条指令落在哪个 usage 槽上。值是 φ 时按相等网（<see cref="PhiWeb"/>）看各个来源：clang 在大方法里（迭代器、状态分派）
    /// 常把同一个槽地址在几条路上各取一次再合流（colordots BoosterUI 的 <c>&lt;StartUnlockSequence&gt;d__99.MoveNext</c> 里 x10 有三处赋值），
    /// 循环里还会经好几颗互为入值的 φ 转手；来源全落在同一个槽上就是它。
    /// </summary>
    private ProvenFact<MetadataUsage>? UsageProducedBy(
        SsaMethod method,
        SsaValueId value,
        ref EvidenceSet evidence)
    {
        var gathered = evidence;
        if (!PhiWeb.TryAgree<ProvenFact<MetadataUsage>>(
                value,
                id => Producer(method, id),
                (_, producer) =>
                {
                    if (producer is not null)
                    {
                        foreach (var candidate in CandidateSlots(method, producer))
                        {
                            if (TryResolveUsageAt(candidate, ref gathered, out var found))
                            {
                                return PhiWebStep<ProvenFact<MetadataUsage>>.Known(found);
                            }
                        }
                    }

                    return PhiWebStep<ProvenFact<MetadataUsage>>.Unknown;
                },
                static (left, right) => left.Value == right.Value,
                out var usage))
        {
            return null;
        }

        evidence = gathered;
        return usage;
    }

    /// <summary>
    /// 这条访存可能落在哪些槽地址上。`adrp x0,page; ldr x0,[x0,#off]` 会把页基址和位移
    /// 分成两个常量输入，<see cref="ResolveAddress"/> 因为不唯一而放弃，所以这里直接按
    /// 「常量输入 + 访存位移」以及「每个常量输入」枚举候选。
    ///
    /// 带位移时读到的地址只能是基址 + 位移，裸基址不是这条访存读的地址，连退路也不是——
    /// usage 槽是连片排布的数组，编译器又爱把一个基址提出来给一整串偏移复用（实测一个
    /// `add x8,x8,#0x400` 底下挂了八九个不同偏移），于是裸基址本身几乎总能命中另一个合法槽；
    /// adrp 的页基址自己也常是一个 GOT 槽。先试裸基址会把整张表上的每一次读都认成表里的头一项；
    /// 后试也一样错，只是错在「基址 + 位移」认不出来的那些读上（warplane 的 TypeInfo 槽被 PairIP
    /// 加密，`ldr x20, [P, #0x418]` 落空后拿页 P 去查，查到的是一个字符串槽）。
    /// </summary>
    private static IEnumerable<ulong> CandidateSlots(
        SsaMethod method,
        SsaOperation operation)
    {
        // 带寄存器下标的访存（`ldr x8, [表, w8, sxtw #3]`）读到哪一项要看下标：基址只是表头，当槽就把整张表都认成了第一项（UIUtils.PlaySound 的音效名全成了第一个）。
        if (operation.Attributes?.ContainsKey("indexInput") == true)
        {
            yield break;
        }

        var displacement = TryAttributeInt(operation, "displacement", out var value)
            ? (long)value
            : 0L;
        var bases = TryAttributeAddress(operation, "target", out var target)
            ? [target]
            : Array.Empty<ulong>();
        bases = [.. bases
            .Concat(operation.Inputs
                .Select(input => method.Values.GetValueOrDefault(input)?.Constant)
                .Where(item => item is not null)
                .Select(item => item!.Value))
            .Distinct()];

        foreach (var effective in bases
            .Select(origin => unchecked(origin + (ulong)displacement))
            .Distinct())
        {
            yield return effective;
        }
    }

    /// <summary>
    /// 槽地址 → usage 事实。代码里 `adrp/ldr` 读到的常常是 GOT 槽：槽本身不是 usage 槽，
    /// 但它的重定位指向 usage 槽（本机 72,603 条带重定位的 GOT 槽里 98.9% 如此）。
    /// 少了这一层间接，绝大多数类型 / 方法 / 字符串引用就永远停在 <c>load.unknown</c>。
    /// </summary>
    private bool TryResolveUsageAt(
        ulong slot,
        ref EvidenceSet evidence,
        out ProvenFact<MetadataUsage> usage) =>
        TryResolveUsageAt(slot, ref evidence, out usage, out _);

    /// <param name="viaGot">命中的是 GOT 槽（其重定位指向 usage 槽），而不是 usage 槽本身。</param>
    private bool TryResolveUsageAt(
        ulong slot,
        ref EvidenceSet evidence,
        out ProvenFact<MetadataUsage> usage,
        out bool viaGot)
    {
        viaGot = false;
        if (_facts.MetadataUsages.TryGetValue(slot, out usage!))
        {
            return true;
        }

        viaGot = true;
        if (_gotTargets?.Invoke(slot) is { } target
            && _facts.MetadataUsages.TryGetValue(target, out usage!))
        {
            evidence = evidence.Add(new EvidenceRef(
                EvidenceSourceKind.Registration,
                EvidenceConfidence.Fact,
                "got.relocation-to-usage-slot",
                $"GOT 槽 0x{slot:X} 的重定位指向 usage 槽 0x{target:X}",
                AddressStart: slot,
                AddressEnd: target));
            return true;
        }

        viaGot = false;
        usage = null!;
        return false;
    }

    public ProvenFact<FieldOffsetBinding>? ResolveField(
        SsaMethod method,
        SsaOperation operation) =>
        ResolveField(method, operation, 0);

    /// <param name="depth">
    /// 沿字段链往回追的跳数。<c>a.b.c</c> 里每一跳的宿主类型都来自前一跳的字段类型，所以这
    /// 里会递归回来；链本身在 SSA 里无环，跳数只是防病态输入的上限。
    /// </param>
    private ProvenFact<FieldOffsetBinding>? ResolveField(
        SsaMethod method,
        SsaOperation operation,
        int depth)
    {
        if (!_resolvedFields.TryGetValue(method, out var resolvedInMethod))
        {
            resolvedInMethod = [];
            _resolvedFields[method] = resolvedInMethod;
        }

        var key = (operation.SourceOperation, depth);
        if (resolvedInMethod.TryGetValue(key, out var cached))
        {
            return cached;
        }

        var resolved = ResolveFieldCore(method, operation, depth);
        resolvedInMethod[key] = resolved;
        return resolved;
    }

    private ProvenFact<FieldOffsetBinding>? ResolveFieldCore(
        SsaMethod method,
        SsaOperation operation,
        int depth)
    {
        if (!TryAttributeInt(operation, "displacement", out var offset))
        {
            CensusBump("no-displacement");
            return null;
        }

        // 寄存器偏移 `[xn, xm{, lsl #k}]`：地址是 xn + displacement + (xm << k)。下标是常量就并进位移；不是常量
        // （csel 选出的两个静态字段位移、数组下标）就不是某一个固定字段，不能按位移 0 认——那会把
        // `cond ? s_a : s_b` 写成 s_a。
        if (TryAttributeInt(operation, "indexInput", out var indexInput))
        {
            if (indexInput < 0
                || indexInput >= operation.Inputs.Length
                || !method.Values.TryGetValue(operation.Inputs[indexInput], out var indexValue)
                || indexValue.Constant is not { } index
                || index > int.MaxValue)
            {
                CensusBump("gate-register-offset");
                return null;
            }

            var indexShift = TryAttributeInt(operation, "index-shift", out var shiftAmount) ? shiftAmount : 0;
            if (indexShift is < 0 or > 4
                || index > ((ulong)int.MaxValue >> indexShift)
                || !SafeNumerics.TryAddInt32(offset, (int)(index << indexShift), out offset))
            {
                CensusBump("gate-register-offset");
                return null;
            }
        }

        var receiverIndex = TryAttributeInt(operation, "addressInput", out var addressInput)
            ? addressInput
            : 0;
        var valueIndex = TryAttributeInt(operation, "valueInput", out var valueInput)
            ? valueInput
            : (int?)null;
        if (ResolveStaticField(method, operation, offset, receiverIndex, valueIndex)
            is { } staticField)
        {
            return staticField;
        }

        var receiver = receiverIndex >= 0 && receiverIndex < operation.Inputs.Length
            ? operation.Inputs[receiverIndex]
            : (SsaValueId?)null;

        // 接收者是 Il2CppClass*（TypeInfo 槽里读出来的、类初始化守卫汇合的、method->klass）：读写的是运行时类结构
        // （cctor_finished、static_fields、vtable…），不是托管对象的实例字段。这颗值在 SSA 里常被定成 `ref T`
        // （好让 object_new(klass) 的结果带上 T），按 T 的实例字段查位移会把 `klass->cctor_finished_or_no_cctor`
        // 解成 `T.new_week.hiddenValue`，类初始化守卫随之认不出来，冷路径的 Class::Init 被写成 `new T()`。
        if (receiver is { } klassPointer && IsRuntimeClassPointer(method, klassPointer))
        {
            CensusBump("gate-klass-pointer");
            return null;
        }

        // 同理，接收者是 usage 槽里读出来的 MethodInfo* 等运行时结构：泛型虚派发读 `M->slot`，按 usage 值形上的 `ref T` 查位移会把它
        // 解成 `T` 的字段（MoreMountains FindAutomatedTarget<MMWiggle> 的 `_positionInternalProperties.newValue`），查找从此认不出，
        // 又被当成一次以 M 为隐藏实参的调用（输出里多出一次假的 `….FindAutomatedTarget<MMWiggle>()`）。
        if (receiver is { } metadataPointer && IsRuntimeMetadataPointer(method, metadataPointer))
        {
            CensusBump("gate-metadata-pointer");
            return null;
        }

        // 接收者是装在通用寄存器里的 ≤16 字节值类型（非 ValuePointer，如 x0:x1 返回的 CustomBlendable / ArraySegment<T>）：
        // 寄存器里装的是第 0 个字的值而不是这块值的存储地址，对它做无位移 ldr 读的是首字对象的 ->klass，不是结构体的 0 号字段。
        if (receiver is { } registerHeld
            && Analysis.Origins.OriginScope.Current is { } originFacts
            && ReferenceEquals(originFacts.Method, method)
            && Analysis.Origins.OriginScope.CurrentTypes is { } originTypes
            && method.Values.TryGetValue(registerHeld, out var registerValue)
            && registerValue.Width == 64
            && Analysis.Origins.CallResultRoles.Register(registerValue.Variable) is (false, _)
            && originFacts.Classify(originTypes.Through(originFacts.FormOf(registerHeld))) is { Kind: Analysis.Origins.AddressKind.Rooted, Offset: 0, Base: var registerRoot }
            && originTypes.TypeOf(registerRoot) is { Runtime: null, Type: TypeConstraint.ManagedValue { Type: { } heldValue } }
            && UnboxedInstanceSize(heldValue, method.Method.DeclaringType) is > 0 and <= 16)
        {
            CensusBump("gate-register-value");
            return null;
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESOLVE") == "1"
            && receiver is { } dbgReceiver)
        {
            var dbgValue = method.Values.GetValueOrDefault(dbgReceiver);
            var dbgDef = Definition(method, dbgReceiver);
            var dbgAdds = dbgDef is { Opcode: MachineOpcode.Add, Inputs.Length: 2 } dbgAdd
                ? $" addInputs=[{dbgAdd.Inputs[0]}x{method.Values.GetValueOrDefault(dbgAdd.Inputs[0])?.Constant}"
                    + $",{dbgAdd.Inputs[1]}x{method.Values.GetValueOrDefault(dbgAdd.Inputs[1])?.Constant}]"
                : string.Empty;
            Console.Error.WriteLine(
                $"[resolve] {operation.SourceOperation} off={offset} recv={dbgReceiver} def={dbgDef?.Opcode.ToString() ?? "-"}"
                + $" type={dbgValue?.Type}{dbgAdds}"
                + (dbgDef is { Opcode: MachineOpcode.Nop } nop
                    ? " nopattrs=" + string.Join(
                        ',',
                        (nop.Attributes ?? ImmutableDictionary<string, string>.Empty)
                            .Where(pair => pair.Key is "mnemonic" or "operand-text" or "target" or "family")
                            .Select(pair => $"{pair.Key}={pair.Value}"))
                    : string.Empty));
        }

        // 值类型宿主被提前算成地址：`add x, localStruct, #72` 之后再 `ldr [x]`；地址经 φ
        // 汇合的也认（各臂同类型 + 同常量）。得在 frame/画像检查【之前】做：
        //  · 栈上结构体副本的地址链常被 IsStackPointerDerived 认成帧地址而整条退出；
        //  · off=0 的读又会被 IsIl2CppClassLayoutOffset(0) 拦掉。
        // 还原后宿主是【有类型的值本地】（ManagedValue 守卫），不是原始栈槽，两个检查的
        // 初衷（别把裸栈槽当对象）都还成立，随后按【精确偏移】再判。
        TypeKey? decomposedDeclaring = null;
        SsaValueId? decomposedBase = null;
        if (receiver is { } structAddress)
        {
            if (DecomposeStructAddress(method, structAddress, offset, depth, out var decomposedOwner) is { } decomposed)
            {
                receiver = decomposed.Receiver;
                offset = decomposed.Offset;
                decomposedDeclaring = decomposedOwner;
                decomposedBase = decomposed.Receiver != structAddress ? decomposed.Receiver : null;
            }
            else if (Analysis.Origins.OriginScope.Current is { } addressOriginFacts
                && ReferenceEquals(addressOriginFacts.Method, method)
                && addressOriginFacts.FormOf(structAddress).TrySingleRoot(out var originRoot, out var originDelta)
                && originDelta != 0
                && originRoot.Value != structAddress)
            {
                // 接收者已证为 `originRoot + originDelta`（非零内部指针，例如经 φ 汇合的 `&this.<result>5__2`）：
                // 若能定出起点宿主类型则把位移折回起点；否则严禁按 receiver 自身携带的基类型从偏移 0 错解字段。
                if (DeclaredTypeOfHost(method, originRoot.Value, depth) is { } originHost
                    && originDelta is >= int.MinValue and <= int.MaxValue
                    && SafeNumerics.TryAddInt32(offset, (int)originDelta, out var combinedOriginOffset))
                {
                    receiver = originRoot.Value;
                    offset = combinedOriginOffset;
                    decomposedDeclaring = originHost;
                    decomposedBase = originRoot.Value;
                }
                else
                {
                    CensusBump("gate-interior-pointer");
                    return null;
                }
            }
            else if (IsNonZeroInteriorAddress(method, structAddress))
            {
                // `ptr.add(base, nonzero)` 或各臂均带非零位移的 φ 未能回到单一宿主时，绝不可拿它自带的基类型当偏移 0 起点。
                CensusBump("gate-interior-pointer");
                return null;
            }
        }

        // 基址是栈指针（或由它加减常数得到的帧地址）时访问的是本方法的栈槽，不是任何对象
        // 的字段。大帧上 `str x8, [sp, #2128]` 这种大位移全程序里往往恰好只有一个类型有
        // 同偏移字段，会凭空得到一个 field_candidate。
        if (receiver is { } frame && IsStackPointerDerived(method, frame))
        {
            CensusBump("gate-frame");
            return null;
        }

        // 基址是镜像里的编译期常量（adrp 页、usage 槽、rodata）时读的也不是 GC 对象。
        // 全程序碰巧只有一个类型有该位移的字段时，会把 TypeInfo 槽收成
        // load.field_candidate，后面的 klass 走（byval_arg / static_fields）就全丢了。
        // 2020–6000 的 TypeInfo 都是 `adrp; ldr [page,#off]`。
        if (receiver is { } image && IsImageAddressDerived(method, image))
        {
            CensusBump("gate-image");
            return null;
        }

        // 接收者是托管数组（ref T[] / T[]）时访问的是数组元素本体：数组没有用户字段，
        // 偏移上碰巧唯一的实例字段只是巧合。`cachedIntegers[132] = "132"` 的
        // [x0, #1088] 曾把 System.Xml.Schema.SchemaNames::QnXsdExtension 认成候选。
        if (receiver is { } arrayReceiver
            && method.Values.GetValueOrDefault(arrayReceiver)?.Type is { } receiverConstraint
            && ManagedArrayType.IsArray(receiverConstraint))
        {
            CensusBump("gate-array");
            return null;
        }

        // 基址是对象头的第一个字（托管引用偏移 0 处读出来的 Il2CppObject::klass）时，读的是运行时类结构
        // （vtable 槽、static_fields、typeHierarchy……），不是任何托管对象的字段。全程序碰巧只有一个类型在这个
        // 位移上有字段时，会把 vtable 槽收成 field_candidate，虚调用就认不出来了。2020–6000 的对象头都是 klass 在前。
        if (receiver is { } klassValue && IsObjectHeaderRead(method, klassValue))
        {
            CensusBump("gate-klass");
            return null;
        }

        // 接收者是本方法的 this 时，宿主类型是已知事实。只看 SSA 值的类型拿不到它
        // ——寄存器只带宽度——于是候选退化成“全程序所有该偏移的字段”，几乎不可能唯一，
        // 字段名就永远恢复不出来。
        var isSelf = receiver is { } self && ReceiverDeclaringType(method, self) is not null;
        var declaringType = decomposedDeclaring
            ?? (receiver is { } id
                ? ManagedTypeOf(KnownType(method, id))
                    ?? ReceiverDeclaringType(method, id)
                    ?? ParameterDeclaringType(method, id)
                    ?? CallResultType(method, id)
                    ?? LoadedFieldType(method, id, depth)
                : null);
        // Il2CppClass 画像位移不是 C# 实例字段。接口慢路径读 interface_offsets_count 时，
        // 基址还是「对象→klass」的未知指针，全程序碰巧同偏移的游戏字段会变成假候选。
        // 这条只对【类型未知】的接收者成立：有声明类型的是用户对象，读的是它自己的字段表
        // ——klass 指针在 SSA 里从来不带托管类型；0x48 在 klass 上是 typeHierarchy，在
        // 用户类型上就是常规字段（appOpenAdUnit 即在此）。
        if (declaringType is null && IsIl2CppClassLayoutOffset(offset))
        {
            CensusBump("gate-klass-layout");
            return null;
        }

        // 接收者既不是本方法的 this、类型也说不清时，位移本身不是证据：以前拿「全程序所有类型在这个位移上的实例字段」当候选，
        // 唯一就给一个 Candidate 置信度的绑定——降层只收 Fact（CanRewrite），这份结果从来没被用过，却要为每次没定型的访存扫一遍全程序字段表、
        // 再做用法消歧。宿主类型由后面按值流定型的趟（UnknownLoadFolding / AccessPathFolding）再认。
        if (declaringType is null && !isSelf)
        {
            CensusBump("unresolved-unknown-receiver");
            TraceResidue(method, operation, receiver, offset, declaringType, isSelf, 0);
            return null;
        }

        // 闭泛型类型（类或值类型）的实例字段位移随实参变：定义上只有一份引用共享实例的位移，实参是值类型时 il2cpp 运行时的
        // FieldLayout::LayoutFields 按实参重排（TweenerCore<Vector3, Vector3, SpiralOptions> 的 plugOptions 压在定义表
        // getter 的位移上；ValueTuple<int, int, int> 的 Item3 在 8，定义上那里是 Item2）。本类字段区间只按实例布局认：起点上的
        // 字段（值类型字段由降层收窄到被访问的叶子）；落在字段内部的不解，交给嵌套字段那条路。父类区间仍按父类的定义表。
        if (declaringType is { } constructedType
            && ArgumentDependentLayout(constructedType) is { } instanceLayout
            && offset >= instanceLayout.Fields[0].Offset)
        {
            CensusBump("generic-instance");
            return GenericInstanceField(method, operation, instanceLayout, offset, receiverIndex, valueIndex, decomposedBase, constructedType);
        }

        // 祖先里有布局随实参变的泛型实例（AxisControl : InputControl<float>）：位移落在那一层的字段区间里时按它的实例布局认，
        // 定义上那份位移是引用共享实例的，对不上。
        if (declaringType is { } chainType
            && (isSelf ? SelfDeclaringType(method) : TypeDefinitionFor(chainType)) is { } chainIndex
            && _facts.Types.TryGetValue(chainIndex, out var chainDefinition)
            && !IsValueType(chainDefinition.Value))
        {
            _ = ArgumentDependentAncestorField(chainDefinition.Value, chainType, offset, out var ancestorLayout);
            if (ancestorLayout is not null)
            {
                CensusBump("generic-ancestor");
                return GenericInstanceField(method, operation, ancestorLayout, offset, receiverIndex, valueIndex, decomposedBase);
            }
        }

        // 静态字段的偏移是相对 static_fields 存储算的，和实例字段不在同一地址空间：
        // 两者同偏移撞车时，把静态的留在实例候选里只会制造假命中或让候选不唯一。
        var matched = InstanceFieldsAt(offset);
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESOLVE") == "1"
            && (decomposedDeclaring is not null || offset != 0))
        {
            Console.Error.WriteLine(
                $"[resolve:post] {operation.SourceOperation} off={offset} recv={receiver}"
                + $" declaring={declaringType?.ToString() ?? "-"} matched={matched.Length}");
        }
        var candidates = Candidates(method, matched, declaringType, isSelf);
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FIELD") == "1"
            && offset is >= 180 and <= 250)
        {
            Console.Error.WriteLine(
                $"[field] {operation.SourceOperation} off={offset}"
                + $"\tdecl={(declaringType is { } traceType ? traceType.Name : "-")}"
                + $"\tisSelf={isSelf}\tmatched={matched.Length}\tchain={candidates.Length}");
        }

        if (candidates.Length == 0
            && declaringType is { } staticType
            && TypeDefinitionFor(staticType) is { } staticIndex)
        {
            // 接收者的运行时类型可能是静态类型的【后代】——`is Sub x` 内联后接收者寄存器
            // 不变，字段全落在子类上（OnImpressionTrackedEvent 的 impressionInfo 静态类型
            // 是基类 ImpressionAnalyticsInfo，adgroup 字段都在子类
            // IronSourceImpressionAnalyticsInfo 的 184..248）。祖先链上没有的偏移，
            // 在后代里唯一命中时就是后代字段。
            candidates = matched
                .Where(field => TypeChainIndices(field.Value.DeclaringTypeIndex).Contains(staticIndex))
                .ToArray();

            // 有泛型后代（TweenerCore<T1, T2, TPlugOptions> : Tween）在这个位移上也有字段时整个不猜：它的实参说不清，定义上那份位移是引用共享实例的
            // （值类型实参会按实参重排，见 ArgumentDependentLayout），可能就是它；把它剔掉再看剩下的「唯一」更不行——DOTween PathGetPoint 的
            // `pathTween.endValue` 那样被认成了另一个后代 `((Sequence)t).lastTweenInsertTime`（静默错码）。交给类型测试收窄出的闭合实例
            // （TypeFlow 的 `(TweenerCore<Vector3, Path, PathOptions>)t`），GotoWaypoint 的 `changeValue.wps.Length` 也是这样解出来的。
            if (candidates.Any(field => _facts.Types.TryGetValue(field.Value.DeclaringTypeIndex, out var owner) && GenericParameterCount(owner.Value) > 0))
            {
                candidates = [];
            }

            // 多个后代同偏移（@208 同时压在 IronSource.InstanceId(8B) 和
            // AdLoadedEventAnalyticsInfo.RewardedVideoCpm(16B) 上）：按「字段存储宽度 ==
            // 访问宽度」再筛一层——8 字节的 ldr 读不了 16 字节的 Nullable 字段。
            if (candidates.Length > 1
                && TryAttributeInt(operation, "size", out var accessSize)
                && accessSize > 0)
            {
                var widthMatched = candidates
                    .Where(field => FieldStoredWidth(field.Value) == accessSize)
                    .ToArray();
                if (widthMatched.Length > 0)
                {
                    candidates = widthMatched;
                }
            }
        }

        // 宽度筛完仍多候选：用用法约束消歧（返回值/被写字段/调用接收者）。
        if (candidates.Length > 1
            && TryDisambiguateByUses(method, operation, depth, candidates) is { } narrowedByUses)
        {
            candidates = narrowedByUses;
        }

        if (candidates.Length != 1)
        {
            CensusBump(candidates.Length == 0 ? "unresolved-none" : "unresolved-multi");
            TraceResidue(method, operation, receiver, offset, declaringType, isSelf, candidates.Length);
            return null;
        }

        if (TypeKeyFor(candidates[0].Value.DeclaringTypeIndex) is not { } named)
        {
            CensusBump("unresolved-notype");
            return null;
        }

        CensusBump("resolved-ok");

        // 字段键的声明类型只有一种写法：metadata 的定义键。以前字段落在本方法所属类型上时按方法自己的写法记
        // （script.json 的 `Foo<object>`、`<Run>d__5<object>`），后面几趟经 FindInstanceField 拿到的却是定义键——
        // 泛型实例的方法里同一个字段就有了两把不相等的键，按键相等判「这次写碰不碰那次读」的趟全是瞎的
        // （`awaiter = this.u__1; this.u__1 = default;` 的读被代到清零之后）。发射端认本类字段用的是 TypeKey.SameDefinition，两种写法都认。
        var owner = named;

        var candidate = candidates[0];
        var fieldType = candidate.Value.TypeIndex is { } typeIndex
            ? ResolveType(typeIndex, candidate.Evidence)
            : Unknown(candidate.Evidence);
        TraceFieldType(candidate.Value, fieldType);
        // 字段声明在泛型基类上（T target）：接收者静态类型沿基类链把 T 收成实参
        // （Derived : GenericBase<Closed> 读出来的是 Closed），与 FindInstanceField 走同一条 GENERICINST 链。
        if (declaringType is { } receiverType
            && TypeDefinitionFor(receiverType) is { } queriedIndex
            && _facts.Types.TryGetValue(queriedIndex, out var queried)
            && _facts.Types.TryGetValue(candidate.Value.DeclaringTypeIndex, out var fieldOwner)
            && ClosedGenericArguments(queried.Value, fieldOwner.Value, receiverType) is { Length: > 0 } closedArguments)
        {
            fieldType = SubstituteTypeParameters(fieldType, closedArguments);
        }

        var confidence = declaringType is null
            ? EvidenceConfidence.Candidate
            : candidate.Confidence;
        return new ProvenFact<FieldOffsetBinding>(
            new FieldOffsetBinding(
                new FieldKey(owner, candidate.Value.Name, candidate.Value.Token),
                offset,
                false,
                receiverIndex,
                valueIndex,
                fieldType,
                decomposedBase,
                FieldStoredWidth(candidate.Value) ?? 0),
            confidence,
            candidate.Evidence.Union(operation.Evidence));
    }

    /// <summary>闭泛型实例布局上起点正好在 <paramref name="offset"/> 的字段；不在任何字段起点上就是 null。</summary>
    private ProvenFact<FieldOffsetBinding>? GenericInstanceField(
        SsaMethod method,
        SsaOperation operation,
        GenericValueLayoutInfo layout,
        long offset,
        int receiverIndex,
        int? valueIndex,
        SsaValueId? decomposedBase,
        TypeKey? instance = null)
    {
        if (layout.Fields.FirstOrDefault(field => field.Offset == offset) is not { } placed)
        {
            return null;
        }

        // 本类字段经布局随实参变的实例读写时，键的声明类型记那个实例（见 BindGenericInstanceField）；祖先层的字段照旧记定义。
        var owner = instance ?? TypeKeyFor(layout.Definition.Index) ?? DeclaringTypeKey(layout.Definition);
        return new ProvenFact<FieldOffsetBinding>(
            new FieldOffsetBinding(
                new FieldKey(owner, placed.Field.Name, placed.Field.Token),
                offset,
                false,
                receiverIndex,
                valueIndex,
                placed.Type,
                decomposedBase,
                (int)placed.Size),
            EvidenceConfidence.Fact,
            operation.Evidence);
    }

    /// <summary>访存的基址输入值；<c>addressInput</c> 缺省即第 0 个。</summary>
    private static SsaValueId? AddressInputOf(SsaMethod method, SsaOperation operation)
    {
        var index = TryAttributeInt(operation, "addressInput", out var addressInput)
            ? addressInput
            : 0;
        return index >= 0 && index < operation.Inputs.Length ? operation.Inputs[index] : null;
    }

    /// <summary>
    /// 字段解析失败时（→ <c>load.unknown</c> / <c>store.unknown</c>）把接收者的"来路"打成
    /// 一行，用来按族统计残留学成因。只在 <c>IL2CPP_TRACE_RESIDUE=1</c> 时输出，
    /// 与 Unity / metadata 版本无关，纯 SSA 结构。
    /// </summary>
    private void TraceResidue(
        SsaMethod method,
        SsaOperation operation,
        SsaValueId? receiver,
        int offset,
        TypeKey? declaringType,
        bool isSelf,
        int candidates)
    {
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESIDUE") != "1")
        {
            return;
        }

        var path = new List<string>();
        var current = receiver;
        var variable = "-";
        var hops = 0;
        while (current is { } id && hops < 40)
        {
            hops++;
            if (!method.Values.TryGetValue(id, out var value))
            {
                path.Add("missing");
                break;
            }

            variable = value.Variable;
            if (Definition(method, id) is not { } definition)
            {
                // 入口值：x0 是 this、x1..x7 是形参；认不出来的是调用者残值。
                path.Add(
                    value.Version != 0
                        ? "undef"
                        : ReceiverDeclaringType(method, id) is not null
                            ? "root:this"
                            : ParameterDeclaringType(method, id) is not null
                                ? "root:param"
                                : $"root:entry-{value.Variable}");
                break;
            }

            if (definition.Opcode == MachineOpcode.Nop)
            {
                // 生产者被折叠/删掉了：常量折叠保留了值本身，值上带着常量；死代码删除留下的
                // 是"没有来源"的值。两者要分开数——前者其实是镜像地址，后者是断链。
                path.Add(value.Constant is null ? "root:nop-dead" : "root:nop-const");
                break;
            }

            switch (definition.Opcode)
            {
                case MachineOpcode.Copy when definition.Inputs.Length == 1:
                    path.Add("copy");
                    current = definition.Inputs[0];
                    continue;
                case MachineOpcode.Load:
                    path.Add(
                        "load"
                        + (TryAttributeInt(definition, "displacement", out var loadOffset)
                            ? $":{loadOffset}"
                            : string.Empty));
                    current = AddressInputOf(method, definition);
                    continue;
                case MachineOpcode.Phi when definition.PhiInputs.Length > 0:
                    path.Add($"phi{definition.PhiInputs.Length}");
                    current = definition.PhiInputs[0].Value;
                    continue;
                case MachineOpcode.Select when definition.Inputs.Length > 1:
                    path.Add("select");
                    current = definition.Inputs[1];
                    continue;
                case MachineOpcode.Add or MachineOpcode.Subtract when definition.Inputs.Length == 2:
                    path.Add("arith");
                    current = method.Values.GetValueOrDefault(definition.Inputs[0])?.Constant is null
                        ? definition.Inputs[0]
                        : definition.Inputs[1];
                    continue;
                case MachineOpcode.Call or MachineOpcode.TailCall:
                    path.Add("root:call");
                    break;
                case MachineOpcode.Address:
                    path.Add("root:stack");
                    break;
                default:
                    path.Add(
                        "root:"
                        + (definition.Opcode == MachineOpcode.Opaque
                            ? definition.Attributes?.GetValueOrDefault("mnemonic") ?? "opaque"
                            : definition.Opcode.ToString().ToLowerInvariant()));
                    break;
            }

            break;
        }

        var size = TryAttributeInt(operation, "size", out var accessSize) ? accessSize : 0;
        var self = receiver is { } probe && ReceiverDeclaringType(method, probe) is not null;
        var typed = receiver is { } component && ParameterDeclaringType(method, component) is not null;
        var asm = operation.Attributes?.GetValueOrDefault("operand-text") ?? "-";
        Console.Error.WriteLine(
            $"[resid] {method.Method.DeclaringType.Name}::{method.Method.Name}"
            + $" asm={asm.Replace('\t', ' ')}"
            + $" off={offset} size={size} op={operation.SourceOperation}"
            + $" decl={(declaringType is { } knownType ? knownType.Name : "-")}"
            + $" self={(isSelf || self ? 1 : 0)} paramType={(typed ? 1 : 0)} cand={candidates}"
            + $" hops={hops} var={variable} path={string.Join('>', path)}");
    }

    /// <summary>
    /// 认出 il2cpp 取静态字段的形状：先从 <c>TypeInfo</c> 槽拿到 <c>Il2CppClass*</c>，
    /// 读它的 <c>static_fields</c> 得到该类型的静态存储基址，再按字段偏移访存
    /// （il2cpp 源码 <c>vm/Field.cpp</c>：<c>((char*)field->parent->static_fields) + field->offset</c>）。
    /// 类型是从槽位认出来的事实，所以候选只在这个类型自己的静态字段里找——静态字段不随
    /// 继承进到派生类的存储里，取基类的静态字段用的是基类自己的 <c>TypeInfo</c> 槽。
    ///
    /// 共享泛型还有第二条来路：usage 给出膨胀方法的 <c>MethodInfo*</c>，codegen 走
    /// <c>method->klass</c>（必要时再经 <c>klass->rgctx_data[i]</c>）才到
    /// <c>static_fields</c>。类指针不是 TypeInfo 槽，T 来自 methodSpec 的 class_inst。
    /// </summary>
    private ProvenFact<FieldOffsetBinding>? ResolveStaticField(
        SsaMethod method,
        SsaOperation operation,
        long offset,
        int receiverIndex,
        int? valueIndex)
    {
        if (_runtimeLayout is not { } layout
            || receiverIndex < 0
            || receiverIndex >= operation.Inputs.Length)
        {
            return null;
        }

        var storage = operation.Inputs[receiverIndex];
        if (StorageOwner(method, storage, layout.StaticFields)
            is not { } klass
            || TypeKeyFor(klass.Value) is not { } named)
        {
            return TryMethodRgctxNestedStaticField(
                method,
                operation,
                offset,
                receiverIndex,
                valueIndex);
        }

        // 同一个类型在两条来路上拼法不同：script.json 的签名把外层类型放在命名空间位
        // （`BenchPressObject.<>c`），metadata 的 typeDefinitions 只留嵌套名（`<>c`）。
        // 发射本方法所在的类用的是前者，静态访问必须跟着它，否则 `Type.field` 会指到
        // 另一个同名类型上去，字段声明也落不进本类。同一性按类型定义下标判，不按名字。
        // 本方法自己的类按定义视图写：方法体取自共享实例时键上的实参全是占位（`StatePool<FGS, FGS>`），占位认不出是第几个形参——
        // 换成定义自己的类型形参（按位置的 T、T1…），和类 RGCTX 膨胀出来的类型是同一套写法。
        var namedOwner = SelfDeclaringType(method) == klass.Value
            ? OwnClassView(method.Method.DeclaringType) ?? method.Method.DeclaringType
            : named;

        var closed = ClosedStorageInstance(method, storage, layout.StaticFields, klass.Value);
        ProvenFact<FieldDefinition>? matchedCandidate = null;
        GenericLayoutField? matchedGenericField = null;
        if (_facts.Types.TryGetValue(klass.Value, out var klassDefinition)
            && GenericStaticLayout(klassDefinition.Value, closed ?? namedOwner, method.Method.DeclaringType) is { } staticLayout)
        {
            var layoutMatches = staticLayout.Fields.Where(field => field.Offset == offset).ToArray();
            if (layoutMatches.Length == 1 && _facts.Fields.TryGetValue(layoutMatches[0].Field.Index, out var fieldFact))
            {
                matchedCandidate = fieldFact;
                matchedGenericField = layoutMatches[0];
            }
            else
            {
                return TryMethodRgctxNestedStaticField(
                    method,
                    operation,
                    offset,
                    receiverIndex,
                    valueIndex);
            }
        }
        else
        {
            var candidates = _facts.Fields.Values
                .Where(field => field.Value.Offset == offset
                    && field.Value.DeclaringTypeIndex == klass.Value
                    && OccupiesStaticStorage(field.Value))
                .ToArray();
            if (candidates.Length != 1)
            {
                return TryMethodRgctxNestedStaticField(
                    method,
                    operation,
                    offset,
                    receiverIndex,
                    valueIndex);
            }

            matchedCandidate = candidates[0];
        }

        var candidate = matchedCandidate;
        var accessName = StaticAccessName(candidate.Value.Name, namedOwner);
        var owner = FieldOwner(namedOwner, closed, accessName);
        var fieldType = ClosedStaticFieldType(closed, candidate)
            ?? (matchedGenericField is not null && closed is null && !ContainsTypeParameter(namedOwner) && namedOwner.IsConstructed
                ? matchedGenericField.Type
                : null)
            ?? (candidate.Value.TypeIndex is { } typeIndex
                ? ResolveType(typeIndex, candidate.Evidence)
                : Unknown(candidate.Evidence));
        return new ProvenFact<FieldOffsetBinding>(
            new FieldOffsetBinding(
                new FieldKey(owner, accessName, candidate.Value.Token),
                offset,
                true,
                null,
                valueIndex,
                fieldType,
                StoredWidth: matchedGenericField is not null ? (int)matchedGenericField.Size : (FieldStoredWidth(candidate.Value) ?? 0)),
            Min(candidate.Confidence, klass.Confidence),
            candidate.Evidence.Union(klass.Evidence).Union(operation.Evidence));
    }

    /// <summary>
    /// 顺着这个值查出它是哪个类型的静态存储基址，也就是 <c>klass-&gt;static_fields</c>。
    /// 类初始化守卫会让两侧各读一次，汇合成 φ，所以 φ 各路一致时也认。
    /// </summary>
    private ProvenFact<int>? StorageOwner(
        SsaMethod method,
        SsaValueId value,
        long staticFields,
        int depth = 0)
    {
        if (depth > 4 || Producer(method, value) is not { } definition)
        {
            return null;
        }

        if (definition.Opcode == MachineOpcode.Phi)
        {
            return MergeWeb(method, value, (source, _) => StorageOwner(method, source, staticFields, depth + 1));
        }

        if (definition.Opcode != MachineOpcode.Load
            || !TryAttributeInt(definition, "displacement", out var displacement)
            || displacement != staticFields
            || AddressInput(definition) is not { } klass)
        {
            return null;
        }

        return KlassOwner(method, klass);
    }

    /// <summary>
    /// 顺着这个值查出它装的是哪个类型的 <c>Il2CppClass*</c>。类指针的来路有三种：
    /// 直接从 <c>TypeInfo</c> 槽读出来；经类初始化守卫的 φ 汇合——守卫两侧读的是同一个槽，
    /// 所以只在各路一致时才认；或者从膨胀方法的 <c>MethodInfo*</c> 走到
    /// <c>method->klass</c>，必要时再经 <c>klass->rgctx_data[i]</c>（共享泛型取
    /// 膨胀类，见 libil2cpp <c>il2cpp_rgctx_data</c>）。
    /// 认的是 <c>TypeInfo</c> 槽（存 <c>Il2CppClass*</c>）而不是 <c>Type</c> 槽
    /// （存 <c>Il2CppType*</c>）：只有前者才有 <c>static_fields</c>。MethodInfo 那条
    /// 必须带得上 class_inst，否则 T 不定，宁可不认。
    /// </summary>
    /// <summary>
    /// 不穿过调用：<c>object_new(klass)</c> 同样是「首个实参是 klass 的调用」，它返回的是新对象，不是 klass——
    /// 把它当 klass 会挡掉新对象上的每一次字段写。2022 起类初始化慢路径之后从槽里重读 klass，守卫的 φ 两路都是槽读。
    /// </summary>
    /// <inheritdoc cref="IFieldOffsetResolver.IsRuntimeClassPointer"/>
    public bool IsRuntimeClassPointer(SsaMethod method, SsaValueId value) =>
        KlassOwner(method, value, 0, followCalls: false) is not null;

    /// <inheritdoc cref="IFieldOffsetResolver.IsRuntimeMetadataPointer"/>
    public bool IsRuntimeMetadataPointer(SsaMethod method, SsaValueId value) =>
        Producer(method, value) is { Opcode: MachineOpcode.Load } load
        && ResolveUsage(method, load) is { Value: var binding }
        && (binding.IsSlotAddress || binding.Kind is not (MetadataUsageKind.StringLiteral or MetadataUsageKind.Unknown));

    /// <summary>
    /// 类指针经 φ 与类初始化助手转手：按相等网（<see cref="PhiWeb"/>）看各来源。循环体里的类初始化守卫
    /// （<c>k = φ(klass, k')</c>、<c>k' = φ(k, Init(k))</c>）绕回来的那几路不带新信息；以前整颗 φ 因递归到深度上限而认不出，klass 上的
    /// <c>cctor_finished</c> 被当成用户字段（TournamentManager 循环里的 <c>type.new_week.hiddenValue</c>）。
    /// 类初始化助手：实参是 Il2CppClass*，返回值还是它（libil2cpp ClassInlines::InitFromCodegenSlow）。
    /// 只穿过被调方机器码证明原样返回 x0 的调用：<c>object_new(klass)</c> 同样是「首个实参是 klass」，返回的却是新对象，
    /// 当成 klass 的话新对象 +184 那个字段会被认成这个类的静态存储块，再往下读就成了它的静态字段（静默错码）。
    /// </summary>
    private ProvenFact<int>? KlassOwner(
        SsaMethod method,
        SsaValueId value,
        int depth = 0,
        bool followCalls = true) =>
        depth > 6
            ? null
            : MergeWeb(
                method,
                value,
                (source, definition) => definition is null ? null : KlassOwnerOf(method, definition, depth),
                followCalls ? definition => definition.Opcode == MachineOpcode.Call ? PassedFirstArgument(method, definition) : null : null);

    private ProvenFact<int>? KlassOwnerOf(SsaMethod method, SsaOperation definition, int depth)
    {
        if (definition.Opcode != MachineOpcode.Load)
        {
            return null;
        }

        var slot = TypeInfoSlot(method, definition);
        // `adrp; add; ldr [x,#0]` 把槽地址算在了另一条指令上，这条访存自己没有常量输入可查。
        // 位移为 0 时那条指令算出的就是槽地址，可以拿它去查。
        if (slot is null
            && TryAttributeInt(definition, "displacement", out var displacement)
            && displacement == 0
            && AddressInput(definition) is { } address
            && Producer(method, address) is { } producer)
        {
            slot = TypeInfoSlot(method, producer);
        }

        // 认的是类型定义下标而不是名字：编译器生成的嵌套类型（闭包的 `<>c` 之类）在每个
        // 宿主类里都叫同一个名字，按名字比对会把整个程序里同名类型的字段混成一堆候选。
        if (slot is not null
            && _facts.TypeModels.TryGetValue(checked((int)slot.Value.Index), out var model)
            && (model.Value.TypeDefinitionIndex ?? model.Value.GenericDefinitionIndex)
                is { } declaring)
        {
            return new ProvenFact<int>(declaring, slot.Confidence, slot.Evidence);
        }

        return MethodInfoKlassOwner(method, definition)
            ?? RgctxKlassOwner(method, definition, depth);
    }

    /// <summary>
    /// 类型下标按相等网（<see cref="PhiWeb"/>）合并：各来源都得认出、指向同一个类型；只要有一路认不出或指向别的类型，整颗 φ 就
    /// 不能当成某个类型的东西用。<paramref name="same"/> 给出原样转手的那一步（类初始化助手的返回值就是它的实参）。
    /// </summary>
    private ProvenFact<int>? MergeWeb(
        SsaMethod method,
        SsaValueId value,
        Func<SsaValueId, SsaOperation?, ProvenFact<int>?> resolve,
        Func<SsaOperation, SsaValueId?>? same = null) =>
        PhiWeb.TryAgree<ProvenFact<int>>(
            value,
            id => Producer(method, id),
            (source, definition) =>
                definition is not null && same?.Invoke(definition) is { } passed
                    ? PhiWebStep<ProvenFact<int>>.SameAs(passed)
                    : resolve(source, definition) is { } found
                        ? PhiWebStep<ProvenFact<int>>.Known(found)
                        : PhiWebStep<ProvenFact<int>>.Unknown,
            static (left, right) => left.Value == right.Value,
            out var merged,
            static (left, right) => new ProvenFact<int>(
                left.Value,
                Min(left.Confidence, right.Confidence),
                left.Evidence.Union(right.Evidence)))
            ? merged
            : null;

    /// <summary>
    /// 共享泛型把 usage 里的 <c>MethodInfo*</c> 当类型饼干：<c>ldr klass,[method,#klass]</c>。
    /// 当前方法自己的隐藏 <c>MethodInfo*</c> 就是本方法的声明类型，不必再经 GOT usage。
    /// GOT 那条必须是 GenericMethod 且 class_inst 解得出 T，否则这只是某个方法指针，
    /// 不能当类用。
    /// </summary>
    private ProvenFact<int>? MethodInfoKlassOwner(SsaMethod method, SsaOperation definition)
    {
        if (_runtimeLayout?.MethodInfoKlass is not { } klassOffset
            || !TryAttributeInt(definition, "displacement", out var displacement)
            || displacement != klassOffset
            || AddressInput(definition) is not { } methodInfo)
        {
            return null;
        }

        if (IsCurrentMethodInfo(method, methodInfo)
            && SelfDeclaringType(method) is { } self)
        {
            return new ProvenFact<int>(self, EvidenceConfidence.Fact, definition.Evidence);
        }

        if (MethodUsageOf(method, methodInfo) is not { } usage
            || !TryInflatedGenericMethod(usage, out var declaring, out _))
        {
            return null;
        }

        return new ProvenFact<int>(declaring, usage.Confidence, usage.Evidence);
    }

    /// <summary>
    /// <c>il2cpp_rgctx_data(InitializedTypeInfo(method-&gt;klass)-&gt;rgctx_data, i)</c>。
    /// 槽里是第 i 项的类型（<c>&lt;&gt;c</c>、膨胀类、ObjectPool 都有），不是表所在的
    /// 声明类型。libil2cpp <c>Class::InitLocked</c> 按 <c>klass-&gt;token</c> 填这张表。
    /// </summary>
    private ProvenFact<int>? RgctxKlassOwner(
        SsaMethod method,
        SsaOperation definition,
        int depth)
    {
        if (_runtimeLayout is not { PointerSize: var pointer }
            || pointer <= 0
            || !TryAttributeInt(definition, "displacement", out var displacement)
            || displacement < 0
            || displacement % pointer != 0
            || displacement / pointer >= 4096
            || AddressInput(definition) is not { } table
            || !TryClassRgctxTable(method, table, out var klass)
            || KlassOwner(method, klass, depth + 1) is not { } tableOwner)
        {
            return null;
        }

        var slotIndex = checked((int)(displacement / pointer));
        var ownerKey = SelfDeclaringType(method) == tableOwner.Value
            ? method.Method.DeclaringType
            : TypeKeyFor(tableOwner.Value);
        if (ownerKey is not { } key
            || TypeDefinitionIndexFromClassRgctx(key, slotIndex) is not { } slotType)
        {
            return null;
        }

        return new ProvenFact<int>(
            slotType,
            tableOwner.Confidence,
            tableOwner.Evidence.Union(definition.Evidence));
    }

    /// <summary>
    /// 类 RGCTX 槽的 Type/Class/Array 项落到 typeDef 下标。Method 槽不是类指针。
    /// </summary>
    private int? TypeDefinitionIndexFromClassRgctx(TypeKey owner, int slotIndex)
    {
        if (MatchUniqueType(owner) is not { Token: { } token } type)
        {
            return null;
        }

        var module = string.IsNullOrWhiteSpace(type.AssemblyName)
            ? owner.Assembly
            : type.AssemblyName;
        if (string.IsNullOrWhiteSpace(module)
            || !_facts.TryGetRgctx(module, token, slotIndex, out var entry)
            || entry.Value.Kind is not (
                Il2CppRgctxDataType.Type
                or Il2CppRgctxDataType.Class
                or Il2CppRgctxDataType.Array)
            || !_facts.TypeModels.TryGetValue(entry.Value.DataIndex, out var model))
        {
            return null;
        }

        return model.Value.TypeDefinitionIndex ?? model.Value.GenericDefinitionIndex;
    }

    /// <summary>
    /// 表指针是 <c>load(klass, Il2CppClass.rgctx_data)</c>。表指针会经 φ、拷贝转手；要跟到那条 load，不能只看直接生产者。
    /// 按相等网（<see cref="PhiWeb"/>）各来源都得是同一个 klass 值上的那条 load。调用只穿过被调方机器码证明原样返回 x0 的
    /// （<see cref="PassedFirstArgument"/>）：以前任何调用的结果都当成它的首个实参，返回新东西的调用也被穿过去。
    /// </summary>
    private bool TryClassRgctxTable(
        SsaMethod method,
        SsaValueId table,
        out SsaValueId klass)
    {
        var found = PhiWeb.TryAgree<SsaValueId>(
            table,
            id => Producer(method, id),
            (_, definition) => definition switch
            {
                { Opcode: MachineOpcode.Call } call => PassedFirstArgument(method, call) is { } passed
                    ? PhiWebStep<SsaValueId>.SameAs(passed)
                    : PhiWebStep<SsaValueId>.Unknown,
                { Opcode: MachineOpcode.Load } load
                    when _runtimeLayout?.ClassRgctxData is { } rgctxOffset
                        && TryAttributeInt(load, "displacement", out var displacement)
                        && displacement == rgctxOffset
                        && AddressInput(load) is { } address => PhiWebStep<SsaValueId>.Known(address),
                _ => PhiWebStep<SsaValueId>.Unknown
            },
            static (left, right) => left == right,
            out var owner);
        klass = found ? owner : table;
        return found;
    }

    private ProvenFact<MetadataUsage>? MethodUsageOf(SsaMethod method, SsaValueId value)
    {
        if (Producer(method, value) is not { } definition)
        {
            return null;
        }

        var evidence = definition.Evidence;
        foreach (var candidate in CandidateSlots(method, definition))
        {
            if (TryResolveUsageAt(candidate, ref evidence, out var found)
                && found.Value.Kind is NativeMetadataUsageKind.Method
                    or NativeMetadataUsageKind.GenericMethod)
            {
                return found;
            }
        }

        return SlotBehindAddress(method, definition, ref evidence) is { } behind
            && behind.Value.Kind is NativeMetadataUsageKind.Method
                or NativeMetadataUsageKind.GenericMethod
            ? behind
            : null;
    }

    /// <summary>
    /// 泛型方法的 RGCTX 在 <c>method-&gt;rgctx_data</c> 上（libil2cpp
    /// <c>il2cpp_rgctx_data(method-&gt;rgctx_data, i)</c>），槽里经常是本方法所属类型的
    /// 编译器嵌套类（<c>&lt;&gt;c__N&lt;T&gt;</c>）。槽位对应哪一项要查 CodeGenModule
    /// 的 RGCTX 表；还没绑那张表时，只在「外层类型的嵌套类型里，该偏移的静态字段唯一」
    /// 时才认——这是字段偏移表给出的事实，不是猜名字。
    /// </summary>
    private ProvenFact<FieldOffsetBinding>? TryMethodRgctxNestedStaticField(
        SsaMethod method,
        SsaOperation operation,
        long offset,
        int receiverIndex,
        int? valueIndex)
    {
        if (_runtimeLayout is not { } layout
            || receiverIndex < 0
            || receiverIndex >= operation.Inputs.Length
            || !TryStaticStorageKlass(method, operation.Inputs[receiverIndex], out var klass)
            || !TryRgctxSlotLoad(method, klass, out var rgctx, out var slotOffset))
        {
            return null;
        }

        if (RgctxClassStaticField(method, operation, offset, rgctx, slotOffset, valueIndex) is { } tabled)
        {
            if (TraceRgctxStatics)
            {
                Console.Error.WriteLine($"[rgctx-static] table {method.Method} +{offset} -> {tabled.Value.Field} current={IsCurrentMethodRgctx(method, rgctx)}");
            }

            return tabled;
        }

        // 以前表里查不到类 / 类型项时，再到「本方法所属类型的嵌套类型」里找该位移唯一的静态字段——「唯一就算猜中」：
        // 表明说那一槽是方法（UniTask.WhenAll<T1…T6> 的 FGS 体读 rgctx[23] 是 GetAwaiter 的 MethodInfo，184 恰好等于 static_fields 位移）
        // 也照猜，`MethodInfo->invoker_method` 被解成 WaitForEndOfFramePromise.waitForEndOfFrameYieldInstruction，Invoker 协议认不出、
        // obj 错成 args 数组（以前帧格读回挡着才没露出来）。槽是什么只认 CodeGenModule 的 RGCTX 表（上面 RgctxClassStaticField），查不到就不认。
        if (TraceRgctxStatics)
        {
            Console.Error.WriteLine($"[rgctx-static] 表里不是类 / 类型，不认 {method.Method} +{offset} current={IsCurrentMethodRgctx(method, rgctx)}");
        }

        return null;
    }

    private static readonly bool TraceRgctxStatics = Environment.GetEnvironmentVariable("IL2CPP_TRACE_RGCTXSTATIC") == "1";

    /// <summary>
    /// RGCTX 槽按 CodeGenModule 的表查（libil2cpp <c>MetadataCache::GetRGCTXs</c>）：当前方法自己的，或经 usage 认得出的
    /// 被调泛型方法的 <c>MethodInfo*</c>（内联进来的 <c>Array.Empty&lt;object&gt;</c>）。槽是 CLASS / TYPE 时，那个类型的定义上
    /// 该偏移的静态字段唯一就是它（<c>EmptyArray&lt;T&gt;.Value</c>）。
    /// </summary>
    private ProvenFact<FieldOffsetBinding>? RgctxClassStaticField(
        SsaMethod method,
        SsaOperation operation,
        long offset,
        SsaValueId rgctx,
        long slotOffset,
        int? valueIndex)
    {
        if (_runtimeLayout is not { PointerSize: var pointer }
            || pointer <= 0
            || slotOffset < 0
            || slotOffset % pointer != 0
            || RgctxOwnerToken(method, rgctx) is not var (module, token)
            || !_facts.TryGetRgctx(module, token, checked((int)(slotOffset / pointer)), out var entry)
            || entry.Value.Kind is not (Il2CppRgctxDataType.Class or Il2CppRgctxDataType.Type)
            || !_facts.TypeModels.TryGetValue(entry.Value.DataIndex, out var model)
            || (model.Value.TypeDefinitionIndex ?? model.Value.GenericDefinitionIndex) is not { } declaring
            || TypeKeyFor(declaring) is not { } named)
        {
            return null;
        }

        var inflated = model.Value.Kind != 0x15
            ? null
            : IsCurrentMethodRgctx(method, rgctx)
                ? ResolveType(entry.Value.DataIndex, entry.Evidence)
                : UsageRgctxInstance(method, rgctx) is { } owned
                    ? SubstitutedType(entry.Value.DataIndex, model, owned, model.Evidence, parametersInScope: true)
                    : null;
        TypeKey? inflatedInstance = inflated switch
        {
            TypeConstraint.ManagedReference { Type: { } reference } => reference,
            TypeConstraint.ManagedValue { Type: var value } => value,
            _ => (TypeKey?)null
        };
        if (inflatedInstance is { IsConstructed: true } concreteInstance
            && TypeKey.SameDefinition(concreteInstance, named)
            && concreteInstance.Arguments.All(argument => !FullySharedGenericAbi.IsFullySharedGenericType(argument) && !IsBareTypeParameter(argument)))
        {
            // 仅对闭合具体实例（如 Cache<Vector3>）走 GenericStaticLayout 查膨胀后的偏移，并保留 concreteInstance 作为声明类型（不丢泛型实参）。
            if (FindStaticField(concreteInstance, offset, method.Method.DeclaringType) is { } genericStatic)
            {
                var access = StaticAccessName(genericStatic.Key.Name, concreteInstance);
                return new ProvenFact<FieldOffsetBinding>(
                    new FieldOffsetBinding(
                        new FieldKey(concreteInstance, access, genericStatic.Key.Token),
                        offset,
                        true,
                        null,
                        valueIndex,
                        genericStatic.Type,
                        StoredWidth: 0),
                    entry.Confidence,
                    entry.Evidence.Union(operation.Evidence));
            }
        }

        var candidates = _facts.Fields.Values
            .Where(field => field.Value.Offset == offset
                && field.Value.DeclaringTypeIndex == declaring
                && OccupiesStaticStorage(field.Value))
            .ToArray();
        if (candidates.Length != 1)
        {
            return null;
        }

        var candidate = candidates[0];
        var fieldType = candidate.Value.TypeIndex is { } typeIndex
            ? ResolveType(typeIndex, candidate.Evidence)
            : Unknown(candidate.Evidence);
        if (inflatedInstance is { IsConstructed: true } instance
            && TypeKey.SameDefinition(instance, named)
            && instance.Arguments.All(argument => !FullySharedGenericAbi.IsFullySharedGenericType(argument)))
        {
            named = instance;
            if (candidate.Value.TypeIndex is { } declaredType
                && _facts.TypeModels.TryGetValue(declaredType, out var declaredModel)
                && SubstitutedType(declaredType, declaredModel, new MethodKey(instance, ".cctor"), declaredModel.Evidence, parametersInScope: true) is { } substituted)
            {
                fieldType = substituted;
            }
        }

        var accessName = StaticAccessName(candidate.Value.Name, named);
        return new ProvenFact<FieldOffsetBinding>(
            new FieldOffsetBinding(
                new FieldKey(named, accessName, candidate.Value.Token),
                offset,
                true,
                null,
                valueIndex,
                fieldType,
                StoredWidth: FieldStoredWidth(candidate.Value) ?? 0),
            Min(candidate.Confidence, entry.Confidence),
            candidate.Evidence.Union(entry.Evidence).Union(operation.Evidence));
    }

    /// <summary>
    /// RGCTX（<c>method-&gt;rgctx_data</c>）属于哪个方法定义：当前方法本身，或 usage 认得出的被调方法（泛型实例落到它的 methodDef）。
    /// 给出 RGCTX 表按 (镜像, token) 查要用的那一对。
    /// </summary>
    private (string Module, uint Token)? RgctxOwnerToken(SsaMethod method, SsaValueId rgctx) =>
        Agreed(method, rgctx, definition =>
        {
            if (definition.Opcode != MachineOpcode.Load
                || _runtimeLayout?.MethodInfoRgctxData is not { } rgctxOffset
                || !TryAttributeInt(definition, "displacement", out var displacement)
                || displacement != rgctxOffset
                || AddressInput(definition) is not { } methodInfo)
            {
                return null;
            }

            if (IsCurrentMethodInfo(method, methodInfo))
            {
                return method.Method.Token is { } own ? (method.Method.DeclaringType.Assembly, own) : ((string Module, uint Token)?)null;
            }

            if (MethodUsageOf(method, methodInfo) is not { } usage)
            {
                return null;
            }

            var definitionIndex = usage.Value.Kind switch
            {
                NativeMetadataUsageKind.GenericMethod
                    when _facts.MethodSpecs.TryGetValue(checked((int)usage.Value.Index), out var spec) => spec.Value.MethodDefinitionIndex,
                NativeMetadataUsageKind.Method => checked((int)usage.Value.Index),
                _ => (int?)null
            };
            return definitionIndex is { } index
                && _facts.Methods.TryGetValue(index, out var callee)
                && callee.Value.Token is { } token
                && _facts.Types.TryGetValue(callee.Value.DeclaringTypeIndex, out var owner)
                    ? (owner.Value.AssemblyName, token)
                    : null;
        });

    /// <summary>
    /// <c>storage = load(klass, static_fields)</c>。类初始化守卫会让 klass 经 φ / Init
    /// 调用汇合，只剥这些记账，不把旁边另一次调用的指针借过来。
    /// </summary>
    private bool TryStaticStorageKlass(
        SsaMethod method,
        SsaValueId storage,
        out SsaValueId klass)
    {
        var found = Agreed(method, storage, definition =>
            definition.Opcode == MachineOpcode.Load
            && TryAttributeInt(definition, "displacement", out var displacement)
            && displacement == _runtimeLayout?.StaticFields
            && AddressInput(definition) is { } address
                ? address
                : (SsaValueId?)null);
        klass = found ?? storage;
        return found is not null;
    }

    /// <summary>
    /// <c>il2cpp_rgctx_data(method-&gt;rgctx_data, i)</c>：当前方法隐藏
    /// <c>MethodInfo*</c> 上的 RGCTX 槽。表在 CodeGenModule 里，按 token 索引。
    /// METHOD 槽是 methodSpec。TYPE/CLASS 仍留给类初始化 / 静态字段那条链，
    /// 过早收成 <c>typeof</c> 会把 Init 钻石重新展开。
    /// </summary>
    private ProvenFact<MetadataUsageBinding>? TryResolveRgctxUsage(
        SsaMethod method,
        SsaOperation operation)
    {
        if (operation.Opcode != MachineOpcode.Load
            || operation.Outputs.Length != 1
            || _runtimeLayout is not { PointerSize: var pointer }
            || pointer <= 0
            || !TryRgctxSlotLoad(method, operation.Outputs[0], out var rgctx, out var slotOffset))
        {
            return null;
        }

        if (!IsCurrentMethodRgctx(method, rgctx))
        {
            return UsageOwnedRgctxMethod(method, operation, rgctx, checked((int)(slotOffset / pointer)));
        }

        if (method.Method.Token is not { } token
            || !_facts.TryGetRgctx(
                ResolveMethodModule(method.Method),
                token,
                checked((int)(slotOffset / pointer)),
                out var entry)
            || entry.Value.Kind is not (Il2CppRgctxDataType.Method or Il2CppRgctxDataType.Constrained or Il2CppRgctxDataType.FieldOffset))
        {
            return null;
        }

        var methodContext = ResolveMethodRgctxContext(method.Method);
        MetadataUsageBinding? binding = entry.Value.Kind switch
        {
            Il2CppRgctxDataType.Method => WithMethodToken(methodContext is { } scope
                ? GenericMethodUsage(checked((uint)entry.Value.DataIndex), scope)
                : CreateUsageBinding(
                    new MetadataUsage(
                        NativeMetadataUsageKind.GenericMethod,
                        checked((uint)entry.Value.DataIndex),
                        0))),
            Il2CppRgctxDataType.Constrained when RgctxBinder.DecodedConstrainedMethod(entry.Value.DataIndex, _facts.MetadataVersion) is var (usage, called) =>
                WithMethodToken((usage == NativeMetadataUsageKind.GenericMethod && methodContext is { } constrainedScope
                    ? GenericMethodUsage(checked((uint)called), constrainedScope)
                    : CreateUsageBinding(new MetadataUsage(usage, checked((uint)called), 0))) with { ConstrainedCall = true }),
            Il2CppRgctxDataType.FieldOffset => FieldOffsetRgctxBinding(entry.Value, methodContext),
            _ => null
        };
        if (binding is null || (binding.Type is null && binding.Method is null && binding.Field is null))
        {
            return null;
        }

        var evidence = operation.Evidence.Union(entry.Evidence).Add(new EvidenceRef(
            EvidenceSourceKind.Registration,
            entry.Confidence,
            "codegen.rgctx-slot",
            $"method token 0x{token:X8} 的 RGCTX[{slotOffset / pointer}]",
            AddressStart: method.EntryAddress,
            AddressEnd: method.EntryAddress));
        if (binding.ConstrainedCall)
        {
            evidence = RgctxTypeFolding.ConstrainedEvidence(evidence);
        }

        return new ProvenFact<MetadataUsageBinding>(binding, entry.Confidence, evidence);
    }

    /// <summary>
    /// 内联进来的泛型方法体用它自己的 <c>MethodInfo*</c>（调用方从 usage 槽读出来、按协议交给它的那个实例）取 RGCTX：
    /// <c>usage-&gt;rgctx_data[i]</c>。表按方法定义记（项里是 T），运行时按这个实例的泛型上下文膨胀（libil2cpp <c>GenericMetadata::InflateRGCTX</c>），
    /// 这里同样按实例代换（<see cref="MethodRgctxEntry"/>）。以前只认当前方法自己的 RGCTX：Mirror 的 WriteVector3Nullable 内联了
    /// <c>WriteBlittableNullable&lt;Vector3&gt;</c>，它经 <c>rgctx_data[5]</c> 交给 <c>WriteBlittable&lt;Vector3&gt;</c> 的隐藏实参认不出，
    /// 没登记的被调方整个成了 <c>call.unknown</c>。只给方法项：类型 / 类项照旧留给类初始化与静态字段那条链。
    /// </summary>
    private int _usageRgctxDepth;

    private ProvenFact<MetadataUsageBinding>? UsageOwnedRgctxMethod(SsaMethod method, SsaOperation operation, SsaValueId rgctx, int index)
    {
        if (UsageRgctxInstance(method, rgctx) is not { } owned
            || MethodRgctxEntry(owned, index) is not { Kind: RuntimeObjectKind.Method, Binding: var binding })
        {
            return null;
        }

        var instanceText = owned.ToString();

        var evidence = operation.Evidence.Add(new EvidenceRef(
            EvidenceSourceKind.Registration,
            EvidenceConfidence.Fact,
            "codegen.rgctx-slot",
            $"{instanceText} 的 RGCTX[{index}]（按实例膨胀）",
            AddressStart: method.EntryAddress,
            AddressEnd: method.EntryAddress));
        return new ProvenFact<MetadataUsageBinding>(binding, EvidenceConfidence.Fact, evidence);
    }

    /// <summary>
    /// <c>rgctx = load(methodInfo, rgctx_data)</c> 的属主是 usage 认得出的泛型实例（不是当前方法自己）时给出那个实例：
    /// 表项要按它的类 / 方法实参膨胀。被内联的方法本身又可能是更外一层内联体经 RGCTX 交来的实例（嵌套内联），
    /// ResolveUsage 会再进来，层数设上限。
    /// </summary>
    private MethodKey? UsageRgctxInstance(SsaMethod method, SsaValueId rgctx)
    {
        if (_runtimeLayout?.MethodInfoRgctxData is not { } rgctxOffset || _usageRgctxDepth >= 4)
        {
            return null;
        }

        _usageRgctxDepth++;
        try
        {
            return Agreed(method, rgctx, definition =>
                definition.Opcode == MachineOpcode.Load
                && TryAttributeInt(definition, "displacement", out var displacement)
                && displacement == rgctxOffset
                && AddressInput(definition) is { } methodInfo
                && !IsCurrentMethodInfo(method, methodInfo)
                && Producer(method, methodInfo) is { } producer
                && ResolveUsage(method, producer) is { CanRewrite: true, Value: { IsSlotAddress: false, Method: { Token: not null } owner } }
                && (owner.IsConstructed || owner.DeclaringType.IsConstructed)
                    ? owner
                    : (MethodKey?)null);
        }
        finally
        {
            _usageRgctxDepth--;
        }
    }

    private bool IsCurrentMethodRgctx(SsaMethod method, SsaValueId rgctx) =>
        Agreed(method, rgctx, definition =>
            definition.Opcode == MachineOpcode.Load
            && _runtimeLayout?.MethodInfoRgctxData is { } rgctxOffset
            && TryAttributeInt(definition, "displacement", out var displacement)
            && displacement == rgctxOffset
            && AddressInput(definition) is { } methodInfo
            && IsCurrentMethodInfo(method, methodInfo)
                ? true
                : (bool?)null) is true;

    /// <summary>
    /// <c>il2cpp_rgctx_data(method-&gt;rgctx_data, i)</c>：<c>load(rgctx, i * pointer)</c>。
    /// 槽上的类指针常再经 <c>Class::Init</c>，所以要穿过 Call / φ。
    /// </summary>
    private bool TryRgctxSlotLoad(
        SsaMethod method,
        SsaValueId value,
        out SsaValueId rgctx,
        out long slotOffset)
    {
        var found = Agreed(method, value, definition =>
            definition.Opcode == MachineOpcode.Load
            && _runtimeLayout is { PointerSize: var pointer }
            && pointer > 0
            && TryAttributeInt(definition, "displacement", out var displacement)
            && displacement >= 0
            && displacement % pointer == 0
            && displacement / pointer < 4096
            && AddressInput(definition) is { } address
                ? (address, (long)displacement)
                : ((SsaValueId Table, long Offset)?)null);
        rgctx = found?.Table ?? value;
        slotOffset = found?.Offset ?? 0;
        return found is not null;
    }

    /// <summary>
    /// 这个值是不是当前方法自己的隐藏 <c>MethodInfo*</c>：按相等网看，经 φ（懒初始化 RGCTX 的两路汇合）、拷贝与原样返回的调用
    /// （<c>InitRgctxFromCodegenSlow(method)</c>）转手的都算，各来源都得是入口那个值。
    /// </summary>
    private bool IsCurrentMethodInfo(SsaMethod method, SsaValueId value) =>
        RuntimeMethodValueOf(method) is { } runtime
        && OriginThroughInit(method, runtime) is var origin
        && Agreed(method, value, (source, _) => OriginThroughInit(method, source) == origin ? true : (bool?)null) is true;

    /// <summary>
    /// 按相等网（<see cref="PhiWeb"/>）求值：φ、拷贝（<see cref="Producer"/> 已穿过）与被调方机器码证明原样返回 x0 的调用
    /// （<see cref="PassedFirstArgument"/>）转手的都是同一个值；每个来源由 <paramref name="resolve"/> 认出且彼此相等才算。
    /// </summary>
    private T? Agreed<T>(SsaMethod method, SsaValueId value, Func<SsaOperation, T?> resolve)
        where T : struct =>
        Agreed(method, value, (_, definition) => definition is null ? null : resolve(definition));

    private T? Agreed<T>(SsaMethod method, SsaValueId value, Func<SsaValueId, SsaOperation?, T?> resolve)
        where T : struct =>
        PhiWeb.TryAgree<T>(
            value,
            id => Producer(method, id),
            (source, definition) =>
                definition is { Opcode: MachineOpcode.Call } call && PassedFirstArgument(method, call) is { } passed
                    ? PhiWebStep<T>.SameAs(passed)
                    : resolve(source, definition) is { } found
                        ? PhiWebStep<T>.Known(found)
                        : PhiWebStep<T>.Unknown,
            static (left, right) => EqualityComparer<T>.Default.Equals(left, right),
            out var agreed)
            ? agreed
            : null;

    /// <summary>
    /// <c>InitRgctxFromCodegenSlow(method)</c> 返回同一个 <c>MethodInfo*</c>。穿过这次
    /// 调用和纯改名，才能把慢路径上的重读认回当前方法。调用只穿过被调方机器码证明原样返回 x0 的（<see cref="PassedFirstArgument"/>）。
    /// </summary>
    private SsaValueId OriginThroughInit(SsaMethod method, SsaValueId value)
    {
        var current = value;
        for (var hops = 0; hops < 16; hops++)
        {
            var definition = Definition(method, current);
            if (definition is { Opcode: MachineOpcode.Copy, Inputs.Length: 1 })
            {
                current = definition.Inputs[0];
                continue;
            }

            if (definition is { Opcode: MachineOpcode.Call } call && PassedFirstArgument(method, call) is { } passed)
            {
                current = passed;
                continue;
            }

            return current;
        }

        return current;
    }

    /// <summary>
    /// 这次调用交回的 x0 就是交进去的 x0 时，交进去的那颗值：被调方机器码证明它原样返回 x0（<see cref="CallReturnsFirstArgument"/>，
    /// libil2cpp 的 <c>InitFromCodegenSlow(klass)</c>、<c>InitRgctxFromCodegenSlow(method)</c> 都是）。证不出来为空——
    /// 「首个实参是 klass / MethodInfo 的调用」不一定交回它（<c>object_new(klass)</c> 交回新对象）。
    /// </summary>
    private SsaValueId? PassedFirstArgument(SsaMethod method, SsaOperation call)
    {
        if (call.Opcode != MachineOpcode.Call
            || call.Evidence.Items.Select(item => item.AddressStart).FirstOrDefault(address => address.HasValue) is not { } site
            || !CallReturnsFirstArgument(site))
        {
            return null;
        }

        foreach (var input in call.Inputs)
        {
            if (method.Values.TryGetValue(input, out var value) && value.Variable is "x0")
            {
                return input;
            }
        }

        return null;
    }

    private SsaValueId? RuntimeMethodValueOf(SsaMethod method)
    {
        if (!_runtimeMethodValues.TryGetValue(method, out var cached))
        {
            cached = DescribeMethod(method).RuntimeMethodValue;
            _runtimeMethodValues[method] = cached;
        }

        return cached;
    }

    private bool TryInflatedGenericMethod(
        ProvenFact<MetadataUsage> usage,
        out int declaringTypeIndex,
        out TypeKey inflated)
    {
        declaringTypeIndex = 0;
        inflated = default;
        if (usage.Value.Kind != NativeMetadataUsageKind.GenericMethod
            || !_facts.MethodSpecs.TryGetValue(checked((int)usage.Value.Index), out var spec)
            || spec.Value.ClassInstIndex < 0
            || !_facts.GenericInsts.TryGetValue(spec.Value.ClassInstIndex, out var inst)
            || inst.Value.TypeIndices.IsDefaultOrEmpty
            || !_facts.Methods.TryGetValue(spec.Value.MethodDefinitionIndex, out var method)
            || TypeKeyFor(method.Value.DeclaringTypeIndex) is not { } owner
            || !TryClassInstArguments(inst.Value, usage.Evidence, out var arguments))
        {
            return false;
        }

        declaringTypeIndex = method.Value.DeclaringTypeIndex;
        inflated = owner with { GenericArguments = arguments };
        return true;
    }

    /// <summary>同 <see cref="TryClassInstArguments"/>；给了实例上下文时，实参里的 VAR / MVAR 按它的类实参 / 方法实参代换。</summary>
    private bool TryInstArguments(
        GenericInst inst,
        EvidenceSet evidence,
        MethodKey? context,
        out ImmutableArray<TypeKey> arguments)
    {
        if (context is not { } scope)
        {
            return TryClassInstArguments(inst, evidence, out arguments);
        }

        var builder = ImmutableArray.CreateBuilder<TypeKey>(inst.TypeIndices.Length);
        foreach (var index in inst.TypeIndices)
        {
            if (SubstitutedKey(index, scope.DeclaringType.Arguments, evidence, 0, scope.Arguments) is not { } argument)
            {
                arguments = default;
                return false;
            }

            builder.Add(argument);
        }

        arguments = builder.ToImmutable();
        return true;
    }

    private bool TryClassInstArguments(
        GenericInst inst,
        EvidenceSet evidence,
        out ImmutableArray<TypeKey> arguments)
    {
        var builder = ImmutableArray.CreateBuilder<TypeKey>(inst.TypeIndices.Length);
        foreach (var index in inst.TypeIndices)
        {
            if (ManagedArrayType.KeyOf(ResolveType(index, evidence)) is not { } argument)
            {
                arguments = default;
                return false;
            }

            builder.Add(argument);
        }

        arguments = builder.ToImmutable();
        return true;
    }

    /// <summary>
    /// 静态字段的限定名：膨胀出来的实例（<c>StaticInstance&lt;GameManager&gt;</c>）。以前字段名是 <c>Instance</c>、实参只有一个时
    /// 改写成 <c>GameManager.Instance</c>——只有 GameManager 确实派生自那个包装（CRTP）、链上又没有别的 Instance 成员时才是同一个字段，
    /// 名字说明不了这些；按名字换宿主和类型的两条 11-19 删掉，写声明它的那个实例。
    /// </summary>
    private static TypeKey FieldOwner(TypeKey named, TypeKey? inflated, string fieldName)
    {
        if (inflated is not { } type)
        {
            return named;
        }

        // class_inst 顺着 MethodInfo 往回走时，会穿过
        // <c>klass-&gt;rgctx_data[i]</c>。槽里若是另一个类型（嵌套 <c>&lt;&gt;c</c>），
        // 外层的膨胀名不能当这个字段的宿主，否则 <c>&lt;&gt;c.&lt;&gt;9</c> 会写成
        // 表所在类的静态字段。
        return CompilerGeneratedNames.SameTypeName(named.Name, type.Name)
            ? type
            : named;
    }

    private ProvenFact<MetadataUsage>? TypeInfoSlot(SsaMethod method, SsaOperation operation)
    {
        var evidence = operation.Evidence;
        foreach (var candidate in CandidateSlots(method, operation))
        {
            if (TryResolveUsageAt(candidate, ref evidence, out var found)
                && found.Value.Kind == NativeMetadataUsageKind.TypeInfo)
            {
                return found;
            }
        }

        return null;
    }

    /// <summary>
    /// 接收者本身是一次认得出的字段读时，宿主类型就是那个字段的类型。<c>a.b.c</c> 这种链上
    /// 只有头一跳能从方法签名或调用的返回类型定下来，后面每一跳都得靠前一跳的结果。
    /// </summary>
    private void TraceFieldType(FieldDefinition field, TypeConstraint fieldType)
    {
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_TYPEKEY") != "1"
            || field.TypeIndex is not { } index
            || !_facts.TypeModels.TryGetValue(index, out var model))
        {
            return;
        }

        Console.Error.WriteLine(
            $"[fieldtype] {field.Name} typeIndex={index} kind=0x{model.Value.Kind:X2} def={model.Value.TypeDefinitionIndex?.ToString() ?? "-"}"
            + $" gdef={model.Value.GenericDefinitionIndex?.ToString() ?? "-"} args={(model.Value.GenericArgumentTypeIndices.IsDefault ? "default" : model.Value.GenericArgumentTypeIndices.Length.ToString())}"
            + $" canRewrite={model.CanRewrite} → {ManagedTypeOf(fieldType)?.ToString() ?? fieldType.GetType().Name} 实参={ManagedTypeOf(fieldType)?.Arguments.Length}");
    }

    private TypeKey? LoadedFieldType(SsaMethod method, SsaValueId value, int depth)
    {
        if (!_loadedFieldTypes.TryGetValue(method, out var loadedInMethod))
        {
            loadedInMethod = [];
            _loadedFieldTypes[method] = loadedInMethod;
        }

        var key = (value, depth);
        if (loadedInMethod.TryGetValue(key, out var cached))
        {
            return cached;
        }

        var resolved = LoadedFieldTypeCore(method, value, depth);
        loadedInMethod[key] = resolved;
        return resolved;
    }

    /// <summary>
    /// 读出来的是字段的字节，不是字段的地址。引用字段读出来就是对象指针，宿主是字段类型；值类型字段读进寄存器的是
    /// 值的一段（ldp 的第 k 个输出是 [k·lane, (k+1)·lane)），拿它当基址时指向的是那一段上的引用字段，不是这个值类型。
    /// </summary>
    private TypeKey? LoadedWordType(SsaOperation load, SsaValueId value, FieldOffsetBinding binding)
    {
        var lane = load.Outputs.IndexOf(value);
        if (binding.FieldType is not TypeConstraint.ManagedValue { Type: { } valueType })
        {
            // `ldp x8, x20, [x0, #0x20]`：第二格是下一个字段，不是这个字段（曾把 x20 当成 scr 的类型，`ldr s2, [x20, #0x10]` 认成 m_CachedPtr）。
            return lane <= 0
                ? ManagedTypeOf(binding.FieldType)
                : FindInstanceField(binding.Field.DeclaringType, binding.Offset + lane * 8L) is { Type: var next } ? ManagedTypeOf(next) : null;
        }

        var size = TryAttributeInt(load, "size", out var accessSize) ? accessSize : 0;
        var laneWidth = load.Attributes?.ContainsKey("pair") == true ? size / 2 : size;
        return lane >= 0 && laneWidth == 8 && ReferenceWordOf(valueType, lane * 8L) is { Type: { } pointee }
            ? pointee
            : null;
    }

    private TypeKey? LoadedFieldTypeCore(SsaMethod method, SsaValueId value, int depth)
    {
        if (depth >= FieldChainLimit)
        {
            return null;
        }

        var trace = depth == 0 && Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESOLVE") == "1";
        if (Producer(method, value) is { Opcode: MachineOpcode.Load } load)
        {
            // 回写输出（`ldr x0, [x3, #72]!` 里的 x3）是地址，不是读出来的值。把这条 load
            // 的字段类型（比如 String）挂到它头上，后续字段解析就会按错类型找候选——
            // 地址链上的宿主解析要的是「它指向哪」，不是「它读出了什么」。
            if (load.Outputs.Length > 0
                && load.Outputs[load.Outputs.Length - 1] == value
                && load.Attributes?.ContainsKey("writeback-offset") == true)
            {
                if (trace)
                {
                    Console.Error.WriteLine($"[loaded] {value} def=Load(writeback-output) no-type");
                }

                return null;
            }

            var binding = ResolveField(method, load, depth + 1);
            if (trace)
            {
                Console.Error.WriteLine(
                    $"[loaded] {value} def=Load binding={binding?.Value.Field.ToString() ?? "null"} type={(binding?.Value.FieldType is { } traced ? ManagedTypeOf(traced)?.ToString() ?? traced.GetType().Name : "-")}");
            }

            // 只接在确实的字段后面。接收者类型不明、全程序恰好只有一个类型在这个位移上有字段时那只是候选（降层自己都不按它写字段）：
            // 拿候选的字段类型当下一级的声明类型，下一级就成了「有声明类型」的确实字段——猜出来的东西洗成了事实。
            // 类 RGCTX 表有一百多项时 `klass->rgctx_data[173]`（位移 1384）正好撞上某个大对象上一个 Action 字段，
            // 再读 `->byval_arg`（+40）就成了 `Delegate.method`，按 T 是不是值类型分叉的那次测试认不出来。
            return binding is { CanRewrite: true } found ? LoadedWordType(load, value, found.Value) : null;
        }

        // 地址经 φ 汇合：各臂都是从【同一个字段】加载出来的指针（两条路各读一遍、汇合后
        // 一起用）。按相等网（<see cref="PhiWeb"/>）各来源传出来的类型一致就取它——宿主类型一致，后面按 (类型, 偏移) 查字段
        // 才有依据；不一致说明信息不足，宁可不认。
        if (Producer(method, value) is { Opcode: MachineOpcode.Phi })
        {
            return PhiWeb.TryAgree<TypeKey>(
                value,
                id => Producer(method, id),
                (source, _) =>
                {
                    var armType = LoadedFieldType(method, source, depth + 1);
                    if (trace)
                    {
                        Console.Error.WriteLine($"[loaded] phi {value} source {source} type={armType?.ToString() ?? "null"}");
                    }

                    return armType is { } found ? PhiWebStep<TypeKey>.Known(found) : PhiWebStep<TypeKey>.Unknown;
                },
                static (left, right) => left.Equals(right),
                out var common)
                ? common
                : null;
        }

        if (trace)
        {
            Console.Error.WriteLine(
                $"[loaded] {value} def={Producer(method, value)?.Opcode.ToString() ?? "-"} no-path");
        }

        return null;
    }

    /// <summary>
    /// 从"该偏移上的所有字段"里挑出属于接收者类型的那些。
    ///
    /// 基类字段在子类对象里占的偏移与在基类里相同，声明它的却是基类：只认宿主自己的字段表
    /// 会把继承来的字段全丢成 load.unknown。按继承链从近到远找，第一层里唯一命中的才算
    /// 恢复成功（同层两个候选说明信息不足，宁可不认）。
    ///
    /// 比对按类型定义下标做，不按名字：嵌套类型两条来路的拼法不同（script.json 写
    /// <c>PlayerHands.&lt;&gt;c__DisplayClass19_0</c>，metadata 只留 <c>&lt;&gt;c__DisplayClass19_0</c>），
    /// 按名字比一个也匹配不上，闭包类的字段就全恢复不出来。下标取不到时才退回按名字比。
    /// </summary>
    private ProvenFact<FieldDefinition>[] Candidates(
        SsaMethod method,
        ProvenFact<FieldDefinition>[] matched,
        TypeKey? declaringType,
        bool isSelf)
    {
        var index = isSelf
            ? SelfDeclaringType(method)
            : declaringType is { } key ? TypeDefinitionFor(key) : null;
        if (index is { } definition)
        {
            if (!_fieldsByDeclaringType.TryGetValue(matched, out var byType))
            {
                byType = matched.ToLookup(field => field.Value.DeclaringTypeIndex);
                _fieldsByDeclaringType[matched] = byType;
            }

            foreach (var link in TypeChainIndices(definition))
            {
                if (byType.Contains(link))
                {
                    return byType[link].ToArray();
                }
            }

            return [];
        }

        if (declaringType is not { } expected)
        {
            return [];
        }

        if (!_fieldsByUnresolvedType.TryGetValue(matched, out var byUnresolved))
        {
            byUnresolved = [];
            _fieldsByUnresolvedType[matched] = byUnresolved;
        }

        if (byUnresolved.TryGetValue(expected, out var cachedUnresolved))
        {
            return cachedUnresolved;
        }

        var resolvedUnresolved = TypeChain(expected)
            .Select(link => matched
                .Where(field => SameDeclaringType(
                    TypeKeyFor(field.Value.DeclaringTypeIndex),
                    link))
                .ToArray())
            .FirstOrDefault(found => found.Length > 0)
            ?? [];
        byUnresolved[expected] = resolvedUnresolved;
        return resolvedUnresolved;
    }

    /// <summary>
    /// 类型自身与它的各级基类的定义下标，从近到远。
    /// <c>class Foo : Bar&lt;T&gt;</c> 时 DetectParents 对不上 GENERICINST，
    /// <see cref="TypeDefinition.ParentTypeIndex"/> 常为空；字段却记在泛型定义上。
    /// 虚槽已经走 <c>ParentTypeSpecIndex</c>，字段链必须同一条，否则
    /// <c>this.model</c> 会永远停在 <c>load.unknown(this, 24)</c>。
    /// </summary>
    private ImmutableArray<int> TypeChainIndices(int index)
    {
        if (_typeChainIndices.TryGetValue(index, out var cached))
        {
            return cached;
        }

        var chain = ImmutableArray.CreateBuilder<int>();
        var seen = new HashSet<int>();
        for (var current = (int?)index;
            current is { } link && seen.Add(link);
            current = _facts.Types.TryGetValue(link, out var definition)
                ? NextParentTypeIndex(definition.Value)
                : null)
        {
            chain.Add(link);
        }

        var result = chain.ToImmutable();
        _typeChainIndices[index] = result;
        return result;
    }

    /// <summary>
    /// 下一层基类的 typedef 下标。先信已经探到的 <c>ParentTypeIndex</c>；
    /// 对不上时按 types 表的 GENERICINST 走到泛型定义——和虚派发同一套
    /// 2020–6000 的 parentIndex 形状。
    /// </summary>
    private int? NextParentTypeIndex(TypeDefinition type)
    {
        if (type.ParentTypeIndex is { } parent && _facts.Types.ContainsKey(parent))
        {
            return parent;
        }

        return TypeDefinitionIndexFromSpec(type.ParentTypeSpecIndex)
            ?? TypeDefinitionIndexFromSpec(type.ParentTypeIndex);
    }

    private int? TypeDefinitionIndexFromSpec(int? spec)
    {
        if (spec is not { } index || !_facts.TypeModels.TryGetValue(index, out var model))
        {
            return null;
        }

        var definition = model.Value.TypeDefinitionIndex ?? model.Value.GenericDefinitionIndex;
        return definition is { } found && _facts.Types.ContainsKey(found)
            ? found
            : null;
    }

    /// <summary>
    /// 画像量出的 <c>Il2CppClass</c> 字段位移。这些格子属于 klass 指针，
    /// 不是托管对象的实例字段；2020–6000 字段名相同，数值跟 profile。
    /// </summary>
    private bool IsIl2CppClassLayoutOffset(long offset)
    {
        if (_runtimeLayout is not { } layout)
        {
            return false;
        }

        return offset == layout.StaticFields
            || offset == layout.ClassRgctxData
            || offset == layout.CastClass
            || offset == layout.TypeHierarchy
            || offset == layout.TypeHierarchyDepth
            || offset == layout.StackSlotSize
            || (layout.InterfaceDispatch is { } dispatch
                && (offset == dispatch.InterfaceOffsetsCount
                    || offset == dispatch.InterfaceOffsets
                    || offset == dispatch.Vtable));
    }

    /// <summary>按偏移取实例字段候选。每次访存都全表扫的话，语料一遍要扫上亿次。</summary>
    private ProvenFact<FieldDefinition>[] InstanceFieldsAt(long offset)
    {
        if (!_instanceFieldsAt.TryGetValue(offset, out var fields))
        {
            fields = InstanceFieldsAtCore(offset);
            _instanceFieldsAt[offset] = fields;
        }

        return fields;
    }

    private ProvenFact<FieldDefinition>[] InstanceFieldsAtCore(long offset)
    {
        var exact = FieldsAtStoredOffset(offset);
        if (_runtimeLayout?.ObjectHeaderSize is not { } header || header <= 0)
        {
            return exact;
        }

        var boxed = FieldsAtStoredOffset(offset + header)
            .Where(field => IsValueType(field.Value.DeclaringTypeIndex))
            .ToArray();
        var unboxedStored = exact
            .Where(field =>
                !IsValueType(field.Value.DeclaringTypeIndex)
                || !TypeOffsetsAreBoxed(field.Value.DeclaringTypeIndex, header))
            .ToArray();
        return boxed.Length == 0
            ? unboxedStored
            : unboxedStored.Length == 0
                ? boxed
                : [.. unboxedStored, .. boxed];
    }

    private bool TypeOffsetsAreBoxed(int declaringTypeIndex, long header) =>
        _facts.Types.TryGetValue(declaringTypeIndex, out var fact)
        && ValueTypeOffsetsAreBoxed(fact.Value, header);

    private ProvenFact<FieldDefinition>[] FieldsAtStoredOffset(long offset) =>
        (_instanceFields ??= _facts.Fields
            .Where(entry => entry.Value.Value.Offset is not null && !IsStaticField(entry.Value.Value))
            // **按字段索引（元数据顺序）排序后再分组**：`_facts.Fields` 是惰性填充的表，
            // 直接枚举 `.Values` 得到的是"桶序 + 插入历史"序 ⇒ 同偏移的候选顺序会随哈希实现/填充历史变化，
            // 进而在"取首/取唯一候选"处改变结果（实测：仅换哈希实现，g3 就差 1 条）。
            // 排序键是元数据里的字段索引 ⇒ 稳定、可复现，与哈希实现和运行环境无关。
            .OrderBy(entry => entry.Key)
            .Select(entry => entry.Value)
            .GroupBy(field => EffectiveInstanceOffset(field.Value))
            .ToDictionary(group => group.Key, group => group.ToArray()))
        .GetValueOrDefault(offset, []);

    /// <summary>
    /// 多候选的类型消歧：看【载入值的用法】反推它该是什么类型——返回值类型、被写字段的
    /// 类型、调用接收者的声明类型都是事实级约束；候选里只有类型与用法相容的那一个能活。
    /// 此前只做了"按偏移查全局唯一"，信息量少一个量级；人（和模型）读代码时正是这样消歧。
    /// </summary>
    private ProvenFact<FieldDefinition>[]? TryDisambiguateByUses(
        SsaMethod method,
        SsaOperation operation,
        int depth,
        ProvenFact<FieldDefinition>[] candidates)
    {
        if (operation.Opcode is not MachineOpcode.Load
            || operation.Outputs.Length == 0
            || !Uses(method).TryGetValue(operation.Outputs[0], out var uses))
        {
            return null;
        }

        CensusBump("disc-attempt");
        var surviving = candidates;
        foreach (var use in uses)
        {
            if (surviving.Length <= 1)
            {
                break;
            }

            if (ExpectedTypeOfUse(method, use, operation.Outputs[0], depth) is not { } expected)
            {
                continue;
            }

            var narrowed = surviving
                .Where(candidate => FieldMatchesExpected(candidate.Value, expected))
                .ToArray();
            if (narrowed.Length > 0)
            {
                surviving = narrowed;
            }
        }

        if (surviving.Length != 1)
        {
            CensusBump(surviving.Length == 0 ? "disc-narrow-none" : "disc-narrow-multi");
            return null;
        }

        CensusBump("disambiguated-by-uses");
        return surviving;
    }

    /// <summary>
    /// 字段是否满足期望类型约束。引用按类型链比；整数/浮点按【类别 + 宽度】比——
    /// 值类型字段此前被 ManagedTypeOf 直接丢成 null，凡是 int/bool/float 参数的约束
    /// 全部收窄不了（实测 621 次期望类型只成功 4 次，主要就卡在这）。
    /// </summary>
    private bool FieldMatchesExpected(FieldDefinition field, TypeConstraint expected)
    {
        if (field.TypeIndex is not { } index)
        {
            return false;
        }

        var fieldType = ResolveType(index, null);
        switch (expected)
        {
            case TypeConstraint.ManagedReference reference:
                return reference.Type is { } expectedReference
                    && ManagedTypeOf(fieldType) is { } fieldKey
                    && TypeIsOrDerivesFrom(fieldKey, expectedReference);
            case TypeConstraint.Integer integer:
                return fieldType is TypeConstraint.Integer candidate
                    && candidate.Width == integer.Width;
            case TypeConstraint.Float single:
                return fieldType is TypeConstraint.Float candidateFloat
                    && candidateFloat.Width == single.Width;
            case TypeConstraint.Enum:
                return fieldType is TypeConstraint.Enum
                    || fieldType is TypeConstraint.Integer;
            default:
                return false;
        }
    }

    private TypeConstraint? ExpectedTypeOfUse(
        SsaMethod method,
        SsaOperation use,
        SsaValueId value,
        int depth)
    {
        switch (use.Opcode)
        {
            case MachineOpcode.Return:
            {
                // 载入值直接是返回值：期望类型 = 本方法声明的返回类型。
                if (FindMethodAt(method.EntryAddress) is { Value.ReturnTypeIndex: { } returnType }
                    && ResolveType(returnType, use.Evidence) is { } declaredReturn)
                {
                    CensusBump("disc-return");
                    return declaredReturn;
                }

                CensusBump("disc-return-miss");
                return null;
            }

            case MachineOpcode.Store:
            {
                // 载入值写进某个字段：期望类型 = 那个字段的类型。
                if (TryAttributeInt(use, "valueInput", out var valueIndex)
                    && valueIndex >= 0
                    && valueIndex < use.Inputs.Length
                    && use.Inputs[valueIndex] == value
                    && ResolveField(method, use, depth + 1) is { } binding
                    && binding.Value.FieldType is { } writtenType)
                {
                    CensusBump("disc-store");
                    return writtenType;
                }

                CensusBump("disc-store-miss");
                return null;
            }

            case MachineOpcode.Call:
            {
                // 注意：不要求 CanRewrite。脚本表解析器对虚调用/接口调用给出的绑定是
                // CanRewrite=false（不能改写为静态直调——没有唯一实现），但 Method /
                // ParameterTypes / ReturnType 这些【契约信息】都在——消歧要的正是它们。
                // 早前用"可改写"当"可解析"，把最大一类约束源（实测 notfound 上万次）全挡掉了。
                if ((CallResolver ?? this).ResolveCall(method, use) is not { } resolved)
                {
                    // 直调解析不出（虚调用/接口调用/泛型实例化都走这里）：退回"按调用目标地址
                    // 找方法定义"——拿不到可重写的被调方法，但【声明类型】本身就是接收者的期望
                    // 类型，对消歧足够。上一轮实测 disc-call-miss 是最大项（7870 次/4 分钟）。
                    // 分类探针：无静态目标 = 间接调用（虚调用/接口调用/泛型实例化，
                    // 方法指针来自寄存器或内存）；有目标但查不到定义 = 地址不在 methods 表。
                    // 这两类的解法完全不同：前者要槽号约束，后者是事实库缺口。
                    if (!TryAttributeAddress(use, "target", out var target))
                    {
                        CensusBump("disc-call-miss-notarget");
                        return null;
                    }

                    if (!MethodsByAddress().TryGetValue(target, out var callee))
                    {
                        // 与流水线同一张目录表：script.json 的全镜像地址（一个地址可对应多个
                        // 方法——thunk / 共享泛型）。方法绑定表缺这个地址不代表解析不了；
                        // 实测输出侧解析健康（19 个未识别目标）而这里 miss 上万，全是表分叉。
                        if (_scriptTargets is { } scriptTargets
                            && scriptTargets(target) is { Count: > 0 } records
                            && MethodsByTokenAndImage() is { } tokenIndex)
                        {
                            foreach (var (recordImage, recordToken) in records)
                            {
                                if (tokenIndex.TryGetValue((recordImage, recordToken), out var scripted))
                                {
                                    CensusBump("disc-call-script");
                                    return ResolveType(scripted.Value.DeclaringTypeIndex, scripted.Evidence);
                                }
                            }
                        }

                        CensusBump(MethodsByAddressMulti().ContainsKey(target)
                            ? "disc-call-miss-shared"
                            : "disc-call-miss-notfound");
                        return null;
                    }

                    CensusBump("disc-call-addr");
                    return ResolveType(callee.Value.DeclaringTypeIndex, callee.Evidence);
                }

                // 载入值用作接收者：受想类型 = 被调方法的声明类型。注意【必须放在实参规则
                // 之前】——接收者输入不在 ArgumentInputIndices 里，顺序错了这条永不触发。
                if (resolved.Value.Method is not null
                    && TryAttributeInt(use, "addressInput", out var receiverIndex)
                    && receiverIndex >= 0
                    && receiverIndex < use.Inputs.Length
                    && use.Inputs[receiverIndex] == value)
                {
                    // 接收者位置取不到"期望类型"的约束形态（方法声明类型是 TypeKey，
                    // 与字段类型比较还要走类型链）；本轮不给约束，留给槽位约束那一刀。
                    CensusBump("disc-receiver-skip");
                    return null;
                }

                // 实参位置：期望类型 = 被调方法对应形参声明的类型。载入值最常见的用法
                // 就是当实参——这条规则命中面最广（字符串拼接过 IsNullOrEmpty、列表
                // 的 Add/IndexOf、helper 的参数等都算）。
                var parameterIndex = 0;
                foreach (var inputIndex in resolved.Value.ArgumentInputIndices)
                {
                    if (inputIndex >= 0
                        && inputIndex < use.Inputs.Length
                        && use.Inputs[inputIndex] == value)
                    {
                        if (parameterIndex < resolved.Value.ParameterTypes.Length
                            && resolved.Value.ParameterTypes[parameterIndex] is { } parameterType)
                        {
                            CensusBump("disc-arg");
                            return parameterType;
                        }

                        CensusBump("disc-arg-miss");
                        return null;
                    }

                    parameterIndex++;
                }

                CensusBump("disc-call-use-miss");
                return null;
            }

            default:
                return null;
        }
    }

    private bool TypeIsOrDerivesFrom(TypeKey fieldType, TypeKey expected)
    {
        if (fieldType.Equals(expected))
        {
            return true;
        }

        return TypeDefinitionFor(fieldType) is { } index
            && TypeDefinitionFor(expected) is { } expectedIndex
            && TypeChainIndices(index).Contains(expectedIndex);
    }

    /// <summary>
    /// 值类型 / 结构体引用宿主被提前算成地址的还原：<c>add x, host, #72</c>、预索引回写
    /// <c>ldr x0, [x, #72]!</c>、以及地址经 φ 汇合（各臂同宿主类型 + 同常量）都算。
    /// 宿主类型先取 SSA 值自带的托管类型；只有宽度时（参数寄存器、<c>mov x23, x20</c> 的 x20）
    /// 按方法签名的声明类型链补——与接收者的推导同一套。
    /// </summary>
    private (SsaValueId Receiver, int Offset)? DecomposeStructAddress(
        SsaMethod method,
        SsaValueId address,
        int offset,
        int depth,
        out TypeKey? ownerKey)
    {
        ownerKey = null;
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESOLVE") == "1")
        {
            var enterDef = Definition(method, address);
            Console.Error.WriteLine(
                $"[decompose] enter {address} offset={offset} def={enterDef?.Opcode.ToString() ?? "-"}"
                + $" outs={enterDef?.Outputs.Length.ToString() ?? "-"}");
        }

        var current = address;
        var delta = 0;
        for (var hops = 0; hops < 8; hops++)
        {
            var definition = Definition(method, current);
            if (definition is { Opcode: MachineOpcode.Copy, Inputs.Length: 1 } copy)
            {
                current = copy.Inputs[0];
                continue;
            }

            // 预/后索引回写：`ldr x0, [x3, #72]!` / `ldr x0, [x3], #72` 里 x3 的新值就是
            // 「旧值 + 72」，但它是这条 Load 的回写输出，不是 Add 指令——不展开的话地址链
            // 到这里就断，后面的 `[x3]` 读只能留成 load.unknown。回写量在 lift 层记进
            // writeback-offset 属性，并回位移、宿主退回基址输入即可。
            if (definition is { Opcode: MachineOpcode.Load or MachineOpcode.Store } writeback
                && writeback.Outputs.Length > 0
                && writeback.Outputs[writeback.Outputs.Length - 1] == current
                && TryAttributeInt(writeback, "writeback-offset", out var writebackDelta)
                && writebackDelta != 0
                && TryAttributeInt(writeback, "addressInput", out var writebackBase)
                && writebackBase >= 0
                && writebackBase < writeback.Inputs.Length)
            {
                delta += writebackDelta;
                current = writeback.Inputs[writebackBase];
                continue;
            }

            if (definition is { Opcode: MachineOpcode.Phi } phi)
            {
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESOLVE") == "1")
                {
                    Console.Error.WriteLine(
                        $"[decompose] phi {current} arms={phi.PhiInputs.Length}");
                }

                int? merged = null;
                TypeKey? armHost = null;
                SsaValueId? sharedBase = null;
                var sameBase = true;
                foreach (var arm in phi.PhiInputs)
                {
                    if (ArmConstantOffset(method, arm.Value) is not { } shifted)
                    {
                        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESOLVE") == "1")
                        {
                            Console.Error.WriteLine(
                                $"[decompose] phi {current} arm {arm.Value} not-shifted"
                                + $" def={Definition(method, arm.Value)?.Opcode.ToString() ?? "-"}");
                        }

                        return null;
                    }

                    if (DeclaredTypeOfHost(method, shifted.Base, depth) is not { } hostKey)
                    {
                        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESOLVE") == "1")
                        {
                            Console.Error.WriteLine(
                                $"[decompose] phi {current} arm {arm.Value} delta={shifted.Delta}"
                                + $" host={shifted.Base} type={method.Values.GetValueOrDefault(shifted.Base)?.Type?.ToString() ?? "null"}");
                        }

                        return null;
                    }

                    if (merged is { } seen && seen != shifted.Delta)
                    {
                        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESOLVE") == "1")
                        {
                            Console.Error.WriteLine(
                                $"[decompose] phi {current} arm {arm.Value} delta-mismatch {seen} vs {shifted.Delta}");
                        }

                        return null;
                    }

                    if (armHost is not null && !armHost.Equals(hostKey))
                    {
                        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESOLVE") == "1")
                        {
                            Console.Error.WriteLine(
                                $"[decompose] phi {current} arm {arm.Value} host-mismatch {armHost} vs {hostKey}");
                        }

                        return null;
                    }

                    var canonicalBase = OriginValue(method, shifted.Base);
                    sameBase &= sharedBase is null || sharedBase == canonicalBase;
                    sharedBase = canonicalBase;
                    merged = shifted.Delta;
                    armHost = hostKey;
                }

                if (merged is not { } mergedDelta || armHost is null)
                {
                    if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESOLVE") == "1")
                    {
                        Console.Error.WriteLine(
                            $"[decompose] phi {current} empty merged={merged?.ToString() ?? "-"}"
                            + $" host={armHost?.ToString() ?? "-"}");
                    }

                    return null;
                }

                // 字段按名字发射，名字已经决定了地址：接收者得是宿主本身，不能是 φ 出来的字段地址（各臂都是「宿主 + 位移」），
                // 否则写成 `p.f` 就又加了一遍位移（g2 TMPro CameraController.GetPlayerInput：两支各 `ldr x0, [x22, #48]!`，
                // 汇合后 `ldr x0, [x22]` 写成了 `cameraController.CameraTarget`，cameraController = this + 48，<b>错码</b>）。
                // 各臂是同一颗宿主值时就是它；宿主各不相同时这里没有一颗值能代表它们，不在这里解，交给语义层的地址 φ 折叠。
                if (!sameBase || sharedBase is not { } host)
                {
                    if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESOLVE") == "1")
                    {
                        Console.Error.WriteLine($"[decompose] phi {current} hosts differ");
                    }

                    return null;
                }

                ownerKey = armHost;
                return (host, offset + mergedDelta);
            }

            if (definition is { Opcode: MachineOpcode.Subtract, Inputs.Length: 2 } sub
                && ConstantLong(method, sub.Inputs[1]) is { } subRight)
            {
                delta -= (int)subRight;
                current = sub.Inputs[0];
                continue;
            }

            if (definition is not { Opcode: MachineOpcode.Add, Inputs.Length: 2 } add)
            {
                break;
            }

            SsaValueId next;
            if (ConstantLong(method, add.Inputs[1]) is { } right)
            {
                next = add.Inputs[0];
                delta += (int)right;
            }
            else if (ConstantLong(method, add.Inputs[0]) is { } left)
            {
                next = add.Inputs[1];
                delta += (int)left;
            }
            else
            {
                break;
            }

            current = next;
        }

        if (delta == 0)
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESOLVE") == "1")
            {
                Console.Error.WriteLine(
                    $"[decompose] {address} no-decomp delta=0"
                    + $" def={Definition(method, current)?.Opcode.ToString() ?? "-"}");
            }

            return null;
        }

        if (DeclaredTypeOfHost(method, current, depth) is not { } declaredHost)
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESOLVE") == "1")
            {
                Console.Error.WriteLine(
                    $"[decompose] {address} no-decomp delta={delta}"
                    + $" host={current} def={Definition(method, current)?.Opcode.ToString() ?? "-"}"
                    + $" type={method.Values.GetValueOrDefault(current)?.Type?.ToString() ?? "null"}");
            }

            return null;
        }

        ownerKey = declaredHost;
        return (current, offset + delta);
    }

    public bool TryDecomposeAddress(
        SsaMethod method,
        SsaValueId address,
        int offset,
        out SsaValueId host,
        out int totalOffset,
        out TypeKey? owner)
    {
        if (DecomposeStructAddress(method, address, offset, 0, out var decomposedOwner) is { } decomposed)
        {
            host = decomposed.Receiver;
            totalOffset = decomposed.Offset;
            owner = decomposedOwner;
            return true;
        }

        if (Analysis.Origins.OriginScope.Current is { } originFacts
            && ReferenceEquals(originFacts.Method, method)
            && originFacts.FormOf(address).TrySingleRoot(out var originRoot, out var originDelta)
            && originDelta != 0
            && originDelta is >= int.MinValue and <= int.MaxValue
            && originRoot.Value != address
            && DeclaredTypeOfHost(method, originRoot.Value, 0) is { } originHost
            && SafeNumerics.TryAddInt32(offset, (int)originDelta, out var combinedTotalOffset))
        {
            host = originRoot.Value;
            totalOffset = combinedTotalOffset;
            owner = originHost;
            return true;
        }

        host = default;
        totalOffset = offset;
        owner = null;
        return false;
    }

    public bool IsInteriorAddress(SsaMethod method, SsaValueId value) =>
        IsNonZeroInteriorAddress(method, value)
        || (Analysis.Origins.OriginScope.Current is { } originFacts
            && ReferenceEquals(originFacts.Method, method)
            && originFacts.FormOf(value).TrySingleRoot(out var originRoot, out var originDelta)
            && originDelta != 0
            && originRoot.Value != value);

    /// <summary>
    /// 判定 SSA 值是否明确是一颗带非零常量位移的内部指针（<c>Add(x, nonZero)</c>、<c>Subtract(x, nonZero)</c>、
    /// 回写输出，或每一臂都带非零位移的 <c>Phi</c>）。
    /// 当 <see cref="DecomposeStructAddress"/> 无法把位移并回单一宿主时，此守卫防止按该值继承的基类型从偏移 0 错解字段。
    /// </summary>
    private bool IsNonZeroInteriorAddress(SsaMethod method, SsaValueId value)
    {
        var origin = OriginValue(method, value);
        var definition = Definition(method, origin);
        if (definition is { Opcode: MachineOpcode.Add, Inputs.Length: 2 } add)
        {
            return (ConstantLong(method, add.Inputs[1]) is { } r && r != 0)
                || (ConstantLong(method, add.Inputs[0]) is { } l && l != 0);
        }

        if (definition is { Opcode: MachineOpcode.Subtract, Inputs.Length: 2 } sub)
        {
            return ConstantLong(method, sub.Inputs[1]) is { } sr && sr != 0;
        }

        if (definition is { Opcode: MachineOpcode.Load or MachineOpcode.Store } writeback
            && writeback.Outputs.Length > 0
            && writeback.Outputs[writeback.Outputs.Length - 1] == origin
            && TryAttributeInt(writeback, "writeback-offset", out var wbDelta)
            && wbDelta != 0)
        {
            return true;
        }

        if (definition is { Opcode: MachineOpcode.Phi, PhiInputs.Length: > 0 } phi)
        {
            return phi.PhiInputs.All(arm => ArmConstantOffset(method, arm.Value) is { Delta: not 0 });
        }

        return false;
    }

    /// <summary>
    /// 地址链宿主的声明类型：SSA 值自带托管类型时直接取；只有宽度（参数寄存器、
    /// <c>mov x23, x20</c> 的 x20）时按方法签名 / 来源链补——与接收者的声明类型推导同一套。
    /// </summary>
    private TypeKey? DeclaredTypeOfHost(SsaMethod method, SsaValueId host, int depth)
    {
        var type = KnownType(method, host);
        if (type is TypeConstraint.ManagedValue or TypeConstraint.ManagedReference)
        {
            return ManagedTypeOf(type);
        }

        return ParameterDeclaringType(method, host)
            ?? ReceiverDeclaringType(method, host)
            ?? LoadedFieldType(method, host, depth + 1);
    }

    /// <summary>φ 臂上的「宿主 + 常量步进」形态：返回臂的偏移与宿主值。</summary>
    private (int Delta, SsaValueId Base)? ArmConstantOffset(SsaMethod method, SsaValueId arm)
    {
        var current = arm;
        var delta = 0;
        for (var hops = 0; hops < 8; hops++)
        {
            var definition = Definition(method, current);
            if (definition is { Opcode: MachineOpcode.Copy, Inputs.Length: 1 } copy)
            {
                current = copy.Inputs[0];
                continue;
            }

            // 回写输出同样算「宿主 + 回写量」（见 DecomposeStructAddress 的说明）。
            if (definition is { Opcode: MachineOpcode.Load or MachineOpcode.Store } writeback
                && writeback.Outputs.Length > 0
                && writeback.Outputs[writeback.Outputs.Length - 1] == current
                && TryAttributeInt(writeback, "writeback-offset", out var writebackDelta)
                && writebackDelta != 0
                && TryAttributeInt(writeback, "addressInput", out var writebackBase)
                && writebackBase >= 0
                && writebackBase < writeback.Inputs.Length)
            {
                delta += writebackDelta;
                current = writeback.Inputs[writebackBase];
                continue;
            }

            if (definition is { Opcode: MachineOpcode.Subtract, Inputs.Length: 2 } sub
                && ConstantLong(method, sub.Inputs[1]) is { } subRight)
            {
                delta -= (int)subRight;
                current = sub.Inputs[0];
                continue;
            }

            if (definition is not { Opcode: MachineOpcode.Add, Inputs.Length: 2 } add)
            {
                break;
            }

            SsaValueId next;
            if (ConstantLong(method, add.Inputs[1]) is { } right)
            {
                next = add.Inputs[0];
                delta += (int)right;
            }
            else if (ConstantLong(method, add.Inputs[0]) is { } left)
            {
                next = add.Inputs[1];
                delta += (int)left;
            }
            else
            {
                break;
            }

            current = next;
        }

        return delta > 0 ? (delta, current) : null;
    }

    private static long? ConstantLong(SsaMethod method, SsaValueId id) =>
        method.Values.TryGetValue(id, out var value) && value.Constant is { } bits
            ? (long)bits
            : null;

    /// <summary>
    /// 容器字段 → 元素类型（镜像级、全方法累加）。写入实参类型一致才成立；
    /// 出现第二种类型就把这个容器作废。键是**字段**，所以"写在 A 方法、读在 B 方法"能对上。
    /// </summary>
    private readonly Dictionary<FieldKey, (TypeConstraint? Agreed, int Count)> _containerElements = [];

    /// <summary>登记一次容器写入（`Add(x)` / `set_Item(k, x)` / `Enqueue` / `Push`）。</summary>
    public void ObserveContainerElement(FieldKey container, TypeConstraint element)
    {
        if (element is not TypeConstraint.ManagedReference { Type: not null })
        {
            return;
        }

        if (_containerElements.TryGetValue(container, out var observed))
        {
            var agreed = observed.Agreed is { } previous
                && TypeConstraintShape.Same(previous, element)
                    ? previous
                    : null;
            _containerElements[container] = (agreed, observed.Count + 1);
            return;
        }

        _containerElements[container] = (element, 1);
    }

    /// <summary>容器字段的元素类型：所有写入一致（≥1）才认。</summary>
    public TypeConstraint? ContainerElementTypeOf(FieldKey container) =>
        _containerElements.TryGetValue(container, out var observed)
        && observed.Agreed is { } agreed
            ? agreed
            : null;

    /// <summary>字段在实例里的存储宽度（字节）：引用 8；值类型按未装箱体积。</summary>
    private int? FieldStoredWidth(FieldDefinition field)
    {
        if (field.TypeIndex is not { } index)
        {
            return null;
        }

        return ResolveType(index, null) switch
        {
            TypeConstraint.ManagedReference => 8,
            TypeConstraint.ManagedValue { Type: { } key } => UnboxedInstanceSize(key),
            TypeConstraint.Integer { Width: var width } when width > 0 => (width + 7) / 8,
            TypeConstraint.Float { Width: var width } when width > 0 => (width + 7) / 8,
            TypeConstraint.Enum { Underlying.Width: var width } when width > 0 => (width + 7) / 8,
            _ => null
        };
    }

    /// <summary>
    /// 实例字段在对象里的位移。非泛型类型就是 <c>fieldOffsets</c> 表里那个数。泛型类定义自己不跑 <c>LayoutFields</c>
    /// （il2cpp <c>Class.cpp</c>：<c>LayoutFieldsLocked</c> 对 <c>Class::IsGeneric</c> 直接返回），表里整列是占位，
    /// <see cref="Metadata.InstanceFieldLayoutBinder"/> 补进去的只是一份粗排（父类当成 Object、结构体字段按体积猜对齐量）：
    /// 这里换成引用共享实例的布局（<see cref="ReferenceInstanceOffsets"/>）——带父类实例的实际体积、按字段真实的对齐量。
    /// 算不出布局时才退回粗排上的老补法。2020–6000 同一套。
    /// </summary>
    private long EffectiveInstanceOffset(FieldDefinition field) =>
        _facts.Types.TryGetValue(field.DeclaringTypeIndex, out var owner)
            ? EffectiveInstanceOffset(owner.Value, field)
            : field.Offset ?? 0;

    private long EffectiveInstanceOffset(TypeDefinition declaring, FieldDefinition field)
    {
        if (ReferenceInstanceOffsets(declaring) is { } placed
            && placed.TryGetValue(field.Index, out var offset))
        {
            return offset;
        }

        return CoarseDefinitionOffset(declaring, field.Offset ?? 0);
    }

    /// <summary>
    /// 布局算不出来的泛型类定义：粗排的位移按「父类是 Object」排，父类体积比该位移大时补上差额。
    /// </summary>
    private long CoarseDefinitionOffset(TypeDefinition declaring, long stored)
    {
        if (stored < 0
            || IsValueType(declaring)
            || !declaring.Name.Contains('`', StringComparison.Ordinal)
            || NextParentTypeIndex(declaring) is not { } parentIndex
            || !_facts.Types.TryGetValue(parentIndex, out var parent)
            || InstanceSizeOf(parent.Value) is not { } parentSize
            || stored >= parentSize)
        {
            return stored;
        }

        var header = ObjectHeaderBytes();
        return parentSize <= header
            ? stored
            : stored + parentSize - header;
    }

    private long ObjectHeaderBytes() =>
        _runtimeLayout?.ObjectHeaderSize is { } header && header > 0
            ? header
            : 16;

    private long? InstanceSizeOf(TypeDefinition type)
    {
        if (type.InstanceSize is > 0 and var sized)
        {
            return sized;
        }

        var header = ObjectHeaderBytes();
        var max = header;
        for (var index = type.Fields.Start; index < type.Fields.End; index++)
        {
            if (!_facts.Fields.TryGetValue(index, out var field)
                || IsStaticField(field.Value)
                || field.Value.Offset is not { } stored
                || stored < 0)
            {
                continue;
            }

            var end = stored + 8;
            if (end > max)
            {
                max = end;
            }
        }

        if (NextParentTypeIndex(type) is { } parent
            && _facts.Types.TryGetValue(parent, out var parentFact)
            && InstanceSizeOf(parentFact.Value) is { } parentSize
            && parentSize > max)
        {
            max = parentSize;
        }

        return max;
    }

    /// <summary>
    /// 先信 metadata 自己的 valuetype 位；没有（旧 codec 路径 / 夹具）再按"基类是 System.ValueType / Enum"判。
    /// </summary>
    private bool IsValueType(TypeDefinition type) =>
        type.IsValueTypeFlag
        ?? (type.ParentTypeIndex is { } parent
            && _facts.Types.TryGetValue(parent, out var fact)
            && fact.Value.Namespace == "System"
            && fact.Value.Name is "ValueType" or "Enum");

    private bool IsValueType(int typeIndex) =>
        _facts.Types.TryGetValue(typeIndex, out var fact) && IsValueType(fact.Value);

    /// <summary>
    /// 值是某次调用的结果时，宿主类型就是被调方法的返回类型。SSA 的类型约束只从本方法
    /// 签名的形参种下，调用结果没有类型，宿主类型未知时字段候选会退化成「全程序所有该
    /// 偏移的字段」——那几乎不可能唯一，字段名就永远恢复不出来。
    /// </summary>
    private TypeKey? CallResultType(SsaMethod method, SsaValueId value)
    {
        if (Producer(method, value) is not { Opcode: MachineOpcode.Call } call)
        {
            return null;
        }

        if ((CallResolver ?? this).ResolveCall(method, call)
            is { CanRewrite: true, Value.ReturnType: { } declared }
            && ManagedTypeOf(declared) is { } named)
        {
            return named;
        }

        return TryAttributeAddress(call, "target", out var target)
            && MethodsByAddress().TryGetValue(target, out var callee)
            && callee.Value.ReturnTypeIndex is { } returnType
                ? ManagedTypeOf(ResolveType(returnType, callee.Evidence))
                : null;
    }

    /// <summary>
    /// 按入口地址找方法定义。token 只在单个程序集里唯一——本机同一个 token 有 71 个方法，
    /// 按 token 查一律落空；地址是全镜像唯一的。
    /// </summary>
    /// <summary>
    /// 入口地址上那个方法定义的声明类型嵌在哪个类型里（metadata <c>nestedTypes</c> 反查）；不是嵌套类型、或地址对不上唯一定义时为 null。
    /// </summary>
    internal TypeKey? EnclosingTypeOfMethodAt(ulong address) =>
        FindMethodAt(address) is { } method
        && _facts.Types.TryGetValue(method.Value.DeclaringTypeIndex, out var declaring)
        && declaring.Value.DeclaringTypeIndex is { } outer
            ? TypeKeyFor(outer)
            : null;

    private ProvenFact<MethodDefinition>? FindMethodAt(ulong? address) =>
        address is { } entry
        && MethodsByAddress().TryGetValue(entry, out var method)
        && method.CanRewrite
            ? method
            : null;

    /// <summary>
    /// 入口地址唯一对应一个方法定义的那些；同址多个说明信息不足，不予收录。
    /// </summary>
    private IReadOnlyDictionary<ulong, ProvenFact<MethodDefinition>> MethodsByAddress() =>
        _methodsByAddress ??= _facts.Methods.Values
            .Where(candidate => candidate.Value.NativeAddress is > 0)
            .GroupBy(candidate => candidate.Value.NativeAddress!.Value)
            .Where(group => group.Count() == 1)
            .ToDictionary(group => group.Key, group => group.First());

    // 与流水线同一张目录表的 token 索引：script.json 记录（全镜像）→ MethodDefinition。
    private IReadOnlyDictionary<(string Image, uint Token), ProvenFact<MethodDefinition>> MethodsByTokenAndImage() =>
        _methodsByTokenAndImage ??= _facts.Methods
            .Values
            .Where(fact => fact.Value.Token is { } token and not 0)
            .GroupBy(fact => (
                TypeKeyFor(fact.Value.DeclaringTypeIndex)?.Assembly ?? string.Empty,
                fact.Value.Token!.Value))
            .Where(group => group.Count() == 1)
            .ToDictionary(group => group.Key, group => group.First());

    // 同址多方法（泛型实例化共享代码最常见）：唯一表把整组剔了，调用目标查不到。
    // 保留多义组，让约束可以按"任一候选相容"放宽。
    private IReadOnlyDictionary<ulong, ProvenFact<MethodDefinition>[]> MethodsByAddressMulti() =>
        _methodsByAddressMulti ??= _facts.Methods.Values
            .Where(candidate => candidate.Value.NativeAddress is > 0)
            .GroupBy(candidate => candidate.Value.NativeAddress!.Value)
            .Where(group => group.Count() > 1)
            .ToDictionary(group => group.Key, group => group.ToArray());

    /// <summary>
    /// 本方法所属类型的定义下标。方法 key 是按 script.json 的签名拼的，嵌套类型在那里
    /// 写成 <c>Outer.Inner</c>，跟 metadata 里的嵌套名对不上，按 key 查不着；入口地址
    /// 是同一件事的唯一标识，查得到。
    /// </summary>
    private int? SelfDeclaringType(SsaMethod method)
    {
        if (_selfTypes.TryGetValue(method, out var cached))
        {
            return cached;
        }

        var byKey = FindMethod(method.Method);
        if (byKey is { CanRewrite: true })
        {
            cached = byKey.Value.DeclaringTypeIndex;
        }
        else if (method.EntryAddress is { } address)
        {
            var matched = MethodsAtAddress(address)
                .Select(candidate => candidate.Value.DeclaringTypeIndex)
                .Distinct()
                .ToArray();
            cached = matched.Length == 1 ? matched[0] : null;
        }
        else
        {
            cached = null;
        }

        _selfTypes[method] = cached;
        return cached;
    }

    private bool IsStaticField(FieldDefinition field) =>
        field.TypeIndex is { } typeIndex
        && _facts.TypeModels.TryGetValue(typeIndex, out var model)
        && (model.Value.Attributes & FieldAttributeStatic) != 0;

    /// <summary>
    /// 公开实例字段在源码里就是字段。旁边即使有同类型的属性，也不能把
    /// <c>_gameState</c> 收成 <c>gameState</c>。
    /// </summary>
    private bool IsPublicField(FieldDefinition field) =>
        FieldAccess(field) == FieldAttributePublic;

    private int? FieldAccess(FieldDefinition field) =>
        field.TypeIndex is { } typeIndex
        && _facts.TypeModels.TryGetValue(typeIndex, out var model)
            ? model.Value.Attributes & FieldAttributeFieldAccessMask
            : null;

    /// <summary>
    /// 真正占 <c>klass-&gt;static_fields</c> 的字段。const 也带 STATIC，但值在
    /// metadata 默认值里，偏移表里的 0 不是存储位置。
    /// </summary>
    private bool OccupiesStaticStorage(FieldDefinition field) =>
        IsStaticField(field) && !IsLiteralField(field);

    private static bool IsThreadLocalStaticOffset(int offset) =>
        Il2CppFieldOffsets.IsThreadLocalStatic(offset);

    private static int ThreadLocalStorageOffset(int offset) =>
        Il2CppFieldOffsets.ThreadLocalStorageOffset(offset);

    private bool IsLiteralField(FieldDefinition field) =>
        field.TypeIndex is { } typeIndex
        && _facts.TypeModels.TryGetValue(typeIndex, out var model)
        && (model.Value.Attributes & FieldAttributeLiteral) != 0;

    /// <summary>
    /// Unity 把 <c>Vector3.zero</c> 编成私有静态字段 <c>zeroVector</c>。源码和可编译
    /// 的公开 API 都是属性名；按「字段名 = 属性 + 类型词尾」收回来，不针对某个脚本。
    /// </summary>
    internal static string StaticAccessName(string fieldName, TypeKey owner)
    {
        if (!string.Equals(owner.Namespace, "UnityEngine", StringComparison.Ordinal)
            || string.IsNullOrEmpty(fieldName))
        {
            return fieldName;
        }

        return TryUnityStaticProperty(fieldName, owner.Name, out var property)
            ? property
            : fieldName;
    }

    private static bool TryUnityStaticProperty(
        string fieldName,
        string typeName,
        out string property)
    {
        property = "";
        ReadOnlySpan<(string Suffix, string TypePrefix)> rules =
        [
            ("Vector", "Vector"),
            ("Color", "Color"),
            ("Quaternion", "Quaternion")
        ];
        foreach (var (suffix, typePrefix) in rules)
        {
            if (fieldName.Length <= suffix.Length
                || !fieldName.EndsWith(suffix, StringComparison.Ordinal)
                || !typeName.StartsWith(typePrefix, StringComparison.Ordinal))
            {
                continue;
            }

            var stem = fieldName[..^suffix.Length];
            if (stem.Length == 0 || !char.IsLower(stem[0]))
            {
                continue;
            }

            property = stem;
            return true;
        }

        return false;
    }

    private static SsaValueId? AddressInput(SsaOperation operation)
    {
        var index = TryAttributeInt(operation, "addressInput", out var addressInput)
            ? addressInput
            : 0;
        return index >= 0 && index < operation.Inputs.Length
            ? operation.Inputs[index]
            : null;
    }

    /// <summary>
    /// 定义这个值的操作，穿过纯改名的 <see cref="MachineOpcode.Copy"/> 链。
    /// </summary>
    private SsaOperation? Producer(SsaMethod method, SsaValueId value)
    {
        var definition = Definition(method, value);
        for (var hops = 0; hops < 16; hops++)
        {
            if (definition is not { Opcode: MachineOpcode.Copy, Inputs.Length: 1 } copy)
            {
                break;
            }

            definition = Definition(method, copy.Inputs[0]);
        }

        return definition;
    }

    /// <summary>
    /// 基址是不是镜像里的编译期地址：值上带着常量、<c>adrp</c> 的 target，
    /// 或由它们加减常数得到。运行时对象指针不会以立即数出现在访存基址上。
    /// </summary>
    private bool IsImageAddressDerived(SsaMethod method, SsaValueId value)
    {
        var current = value;
        for (var depth = 0; depth < 6; depth++)
        {
            if (method.Values.GetValueOrDefault(current)?.Constant is not null)
            {
                return true;
            }

            if (Definition(method, current) is not { } produced)
            {
                return false;
            }

            if (produced.Opcode == MachineOpcode.Address
                && TryAttributeAddress(produced, "target", out _))
            {
                return true;
            }

            if (produced.Opcode == MachineOpcode.Copy && produced.Inputs.Length == 1)
            {
                current = produced.Inputs[0];
                continue;
            }

            if (produced.Opcode is not (MachineOpcode.Add or MachineOpcode.Subtract)
                || produced.Inputs.Length != 2)
            {
                return false;
            }

            SsaValueId? next = null;
            var constants = 0;
            foreach (var input in produced.Inputs)
            {
                if (method.Values.GetValueOrDefault(input)?.Constant is not null)
                {
                    constants++;
                    continue;
                }

                if (next is not null)
                {
                    return false;
                }

                next = input;
            }

            if (next is not { } operand)
            {
                return constants == 2;
            }

            current = operand;
        }

        return false;
    }

    /// <summary>
    /// 这个 SSA 值是不是栈指针本身或由它加减常数算出的帧地址。AAPCS64 里 <c>sp</c>
    /// 只装栈指针；序言 <c>stp x29, x30, [sp, #-N]!</c> 的写回结果和 <c>sub sp, sp, #M</c>
    /// 的结果都还叫 <c>sp</c>，帧内地址 <c>add x8, sp, #off</c> 再往下走一两跳。
    /// </summary>
    private bool IsStackPointerDerived(SsaMethod method, SsaValueId value)
    {
        var current = value;
        for (var depth = 0; depth < 4; depth++)
        {
            if (method.Values.GetValueOrDefault(current)?.Variable is "sp" or "wsp")
            {
                return true;
            }

            if (Definition(method, current) is not
                {
                    Opcode: MachineOpcode.Add or MachineOpcode.Subtract,
                    Inputs.Length: 2
                } arithmetic)
            {
                return false;
            }

            SsaValueId? next = null;
            foreach (var input in arithmetic.Inputs)
            {
                if (method.Values.GetValueOrDefault(input)?.Constant is null)
                {
                    if (next is not null)
                    {
                        return false;
                    }

                    next = input;
                }
            }

            if (next is not { } operand)
            {
                return false;
            }

            current = operand;
        }

        return false;
    }

    private SsaOperation? Definition(SsaMethod method, SsaValueId value)
    {
        if (!_definitions.TryGetValue(method, out var definitions))
        {
            definitions = [];
            foreach (var block in method.Blocks.Values)
            {
                foreach (var operation in block.Operations)
                {
                    foreach (var output in operation.Outputs)
                    {
                        definitions[output] = operation;
                    }
                }
            }

            _definitions[method] = definitions;
        }

        return definitions.GetValueOrDefault(value);
    }

    /// <summary>
    /// 类型自身与它的各级基类，从近到远。泛型基类走
    /// <see cref="NextParentTypeIndex"/>，不能只信 <c>ParentTypeIndex</c>。
    /// </summary>
    private ImmutableArray<TypeKey> TypeChain(TypeKey type)
    {
        if (_typeChains.TryGetValue(type, out var cached))
        {
            return cached;
        }

        var chain = ImmutableArray.CreateBuilder<TypeKey>();
        chain.Add(type);
        var current = TypeDefinitionFor(type);
        var seen = new HashSet<int>();
        while (current is { } index
            && seen.Add(index)
            && _facts.Types.TryGetValue(index, out var definition)
            && NextParentTypeIndex(definition.Value) is { } parent)
        {
            if (TypeKeyFor(parent) is not { } key)
            {
                break;
            }

            chain.Add(key);
            current = parent;
        }

        var result = chain.ToImmutable();
        _typeChains[type] = result;
        return result;
    }

    private readonly HashSet<string> _ambiguousTypeNames = new(StringComparer.Ordinal);

    /// <summary>同名类型定义不止一个时为真（嵌套类型的短名）。</summary>
    private bool IsAmbiguousTypeName(TypeKey type)
    {
        _ = TypeDefinitionByName(type);
        return _ambiguousTypeNames.Contains($"{type.Namespace}.{type.Name}");
    }

    /// <summary>
    /// 键说的类型定义。带着实参的键按 <see cref="DefinitionOfArity"/> 核对类型形参的个数：名字上没写元数的拼法光按名字找，
    /// 找到的可能是同名的另一个类型。
    /// </summary>
    private int? TypeDefinitionFor(TypeKey type)
    {
        var named = TypeDefinitionByName(type);
        return type.IsConstructed ? DefinitionOfArity(named, type.Definition, type.Arguments.Length) : named;
    }

    /// <summary>
    /// 键上写着 <paramref name="arity"/> 个类型实参时它说的是哪个定义：定义连同外层一共有这么多类型形参（ECMA-335 II.10.3.1：嵌套类型把外层的
    /// 形参重新声明一遍，实例的实参表就是照这个排的）。按名字找到的 <paramref name="found"/> 个数对不上——名字上没写元数的拼法去掉实参之后
    /// 和同名的另一个类型是同一把键：<c>("…Tasks.UniTask", "Awaiter", [object])</c> 一字不差对上的是非泛型 <c>UniTask</c> 里的 <c>Awaiter</c>
    /// （字段 task 是非泛型的 UniTask，token 在 8；泛型那个的 result 在 8、token 在 16：共享体里 <c>return task.result</c> 写成了
    /// <c>return task.token</c>），<c>("System", "Nullable", [int])</c> 对上的是静态类 <c>Nullable</c>——就换成叫这个名字、个数对得上的那一个。
    /// 这样的不止一个时不知道是谁（null）；一个都没有（键写的不是全套实参）才留着按名字找到的。
    /// </summary>
    private int? DefinitionOfArity(int? found, TypeKey definitionKey, int arity)
    {
        if (arity <= 0
            || found is { } index && _facts.Types.TryGetValue(index, out var fact) && GenericParameterCount(fact.Value) == arity)
        {
            return found;
        }

        var sized = TypesNamedLike(definitionKey).Where(type => GenericParameterCount(type) == arity).ToArray();
        if (sized.Length > 1 && !string.IsNullOrEmpty(definitionKey.Assembly))
        {
            var local = sized.Where(type => AssemblyCompatible(type.AssemblyName, definitionKey.Assembly)).ToArray();
            sized = local.Length > 0 ? local : sized;
        }

        return sized.Length switch
        {
            0 => found,
            1 => sized[0].Index,
            _ => null
        };
    }

    private int? TypeDefinitionByName(TypeKey type)
    {
        if (_typeDefinitions is null)
        {
            _typeDefinitions = [];
            foreach (var definition in _facts.Types.Values)
            {
                var name = $"{definition.Value.Namespace}.{definition.Value.Name}";
                if (!_typeDefinitions.TryAdd(name, definition.Value.Index))
                {
                    // 嵌套类型的短名：List<T>.Enumerator / Dictionary<K,V>.Enumerator 在这张表里同名，
                    // 先到的那个赢。需要唯一性的调用方（泛型布局）看这张表拒绝。
                    _ambiguousTypeNames.Add(name);

                    // 嵌套类型在 metadata 里命名空间也是空的，短名键会被它先占住（colordots 的顶层 Node 撞上
                    // ConcurrentDictionary`2/Node，字段候选筛成了别人的 _value）。嵌套类型按下面带外层的键登记，
                    // 带空命名空间来查的是顶层那个：让给同名的顶层类型。
                    if (definition.Value.DeclaringTypeIndex is not { } own || own == definition.Value.Index)
                    {
                        if (_facts.Types.TryGetValue(_typeDefinitions[name], out var holder)
                            && holder.Value.DeclaringTypeIndex is { } holderOuter
                            && holderOuter != holder.Value.Index)
                        {
                            _typeDefinitions[name] = definition.Value.Index;
                        }
                    }
                }

                // 嵌套类型另按"外层全名.短名"登记一份（TypeKeyFor 给的就是这种键），这一形式不撞车。
                if (definition.Value.DeclaringTypeIndex is { } outer
                    && outer != definition.Value.Index
                    && TypeKeyFor(definition.Value.Index) is { } nestedKey)
                {
                    _typeDefinitions.TryAdd($"{nestedKey.Namespace}.{nestedKey.Name}", definition.Value.Index);
                }

                var generic = CompilerGeneratedNames.GenericDefinitionName(definition.Value.Name);
                if (!string.Equals(generic, definition.Value.Name, StringComparison.Ordinal))
                {
                    _typeDefinitions.TryAdd(
                        $"{definition.Value.Namespace}.{generic}",
                        definition.Value.Index);
                }
            }
        }

        var exact = $"{type.Namespace}.{type.Name}";
        if (_typeDefinitions.TryGetValue(exact, out var index))
        {
            return index;
        }

        var canonical = CompilerGeneratedNames.GenericDefinitionName(type.Name);
        if (!string.Equals(canonical, type.Name, StringComparison.Ordinal)
            && _typeDefinitions.TryGetValue($"{type.Namespace}.{canonical}", out index))
        {
            return index;
        }

        return MatchUniqueType(type)?.Index;
    }

    /// <summary>
    /// script.json 解析出的 <see cref="MethodKey"/> 不带程序集名，metadata 侧的类型定义
    /// 带（<c>Assembly-CSharp.dll</c>）。严格相等在这里永远为假，字段就永远匹配不上；
    /// 命名空间与类型名一致、且程序集名有一侧为空时按同一类型处理。
    /// </summary>
    /// <summary>
    /// script.json 把 <c>Inputs.PlayerActions</c> 拆成 Namespace=Inputs、Name=PlayerActions；
    /// metadata 里嵌套类型的 Namespace 是空的，外层类型才叫 Inputs。两边都要对上，
    /// 还不能把 Unity 自带的 <c>DefaultInputActions.PlayerActions</c> 认成游戏的那份。
    /// </summary>
    private TypeDefinition? MatchUniqueType(TypeKey owner)
    {
        var enclosing = CompilerGeneratedNames.ScriptEnclosingType(owner);
        var types = TypesMatching(owner, enclosing);
        if (types.Length == 0 && !string.IsNullOrEmpty(owner.Assembly))
        {
            types = TypesMatching(owner with { Assembly = string.Empty }, enclosing);
        }

        if (types.Length == 1)
        {
            return types[0];
        }

        // 同名的泛型 / 非泛型外层各有一个同名嵌套类型（UniTask.Awaiter 与 UniTask`1.Awaiter）：键里带着外层全名，精确相等的才是它。
        // 去 arity 的宽松匹配两个都中，不收的话 RGCTX、布局全查不到。
        // 外层名在键里丢了元数时（`UniTask.WhenAllPromise.<>c<…十一个…>`）「精确相等」的是非泛型外层里的那个：先按键上写的实参个数筛。
        var named = OfWrittenArity(TypesNamedLike(owner), owner);
        if (named.Length == 1)
        {
            return named[0];
        }

        var exact = named
            .Where(type => type.DeclaringTypeIndex is { } outer
                && !string.IsNullOrEmpty(owner.Namespace)
                && string.Equals(TypeKeyFor(outer)?.FullName, owner.Namespace, StringComparison.Ordinal))
            .ToArray();
        return exact.Length == 1 ? exact[0] : OwnerOfCurrentMethod(owner);
    }

    /// <summary>
    /// 键上写着 N 个类型实参（构造键，或实参打印在名字里）时，候选里只留「定义连同外层一共 N 个类型形参」的那些；一个都没有就原样
    /// （键写的不是全套实参）。嵌套类型自己的名字上没有元数，只能这样对。
    /// </summary>
    private TypeDefinition[] OfWrittenArity(TypeDefinition[] candidates, TypeKey owner)
    {
        var written = owner.IsConstructed
            ? owner.Arguments.Length
            : PrintedGenericTypeKeys.TryParse(owner, out var printed) ? printed.Arguments.Length : 0;
        if (written == 0 || candidates.Length <= 1)
        {
            return candidates;
        }

        var sized = candidates.Where(type => GenericParameterCount(type) == written).ToArray();
        return sized.Length > 0 ? sized : candidates;
    }

    private readonly Dictionary<(TypeKey Owner, TypeKey? Context), TypeDefinition[]> _typesMatchingCache = [];
    private readonly Dictionary<TypeKey, TypeDefinition[]> _typesNamedLikeCache = [];
    private int _typesMatchingVersion = -1;

    /// <summary>忽略程序集、只按名字 / 命名空间匹配的全部类型定义（记忆化，同上）。</summary>
    private TypeDefinition[] TypesNamedLike(TypeKey owner)
    {
        if (_typesMatchingVersion != _facts.Types.Count)
        {
            _typesMatchingCache.Clear();
            _typesNamedLikeCache.Clear();
            _typesMatchingVersion = _facts.Types.Count;
        }

        var key = owner with { Assembly = string.Empty };
        if (_typesNamedLikeCache.TryGetValue(key, out var cached))
        {
            return cached;
        }

        var computed = _facts.Types.Values
            .Where(fact => fact.CanRewrite && MatchesOwner(fact.Value, key))
            .Select(fact => fact.Value)
            .ToArray();
        _typesNamedLikeCache[key] = computed;
        return computed;
    }

    /// <summary>
    /// 按名字在全部类型里筛一遍是 O(类型数) 的字符串比较；字段 / 体积查询在大方法里会
    /// 调它几十万次（每个未收的 load 都要按候选 owner 查一次）。同一个 (owner, context) 的
    /// 答案在类型表不变时不变，记住即可；类型表的条数一变就整体作废。
    /// </summary>
    private TypeDefinition[] TypesMatching(TypeKey owner, TypeKey? contextDeclaringType)
    {
        if (_typesMatchingVersion != _facts.Types.Count)
        {
            _typesMatchingCache.Clear();
            _typesNamedLikeCache.Clear();
            _typesMatchingVersion = _facts.Types.Count;
        }

        var key = (owner, contextDeclaringType);
        if (_typesMatchingCache.TryGetValue(key, out var cached))
        {
            return cached;
        }

        var computed = TypesMatchingUncached(owner, contextDeclaringType);
        _typesMatchingCache[key] = computed;
        // 诊断：键上什么元数都没写，按名字却只对上一个泛型定义——这把键丢了元数（<see cref="TypeKey.Definition"/> 去掉了没写元数的拼法的实参，
        // 或者造键的地方就没带）。拿这种键去判「同一个定义」会被当成同名的非泛型类型；这里列出来，是谁造的再去查。
        // 同名的泛型兄弟也有的（Task / Task`1、KeyValuePair / KeyValuePair`2）另列一类：这把键要是其实指泛型那个，查到的就是错的类型。
        if (TraceBareGeneric && owner.Arity == 0 && computed is [var only])
        {
            if (TypeKeyFor(only.Index) is { Arity: > 0 } resolved)
            {
                Console.Error.WriteLine($"[bare-generic]\t{owner}\t{resolved}");
            }
            else if (_facts.Types.Values.Any(fact => fact.Value.DeclaringTypeIndex == only.DeclaringTypeIndex
                && string.Equals(fact.Value.Namespace, only.Namespace, StringComparison.Ordinal)
                && fact.Value.Name.StartsWith(only.Name + "`", StringComparison.Ordinal)))
            {
                Console.Error.WriteLine($"[bare-ambiguous]\t{owner}\t{new System.Diagnostics.StackTrace(1, false).GetFrames().Skip(1).Take(4).Aggregate(string.Empty, (text, frame) => text + (text.Length == 0 ? string.Empty : " < ") + frame.GetMethod()?.DeclaringType?.Name + "." + frame.GetMethod()?.Name)}");
            }
        }

        return computed;
    }

    private static readonly bool TraceBareGeneric = Environment.GetEnvironmentVariable("IL2CPP_TRACE_BAREGENERIC") == "1";

    private TypeDefinition[] TypesMatchingUncached(TypeKey owner, TypeKey? contextDeclaringType)
    {
        // 打印形的构造键（script.json 的 `System.Nullable<int>` 拆成名字 `Nullable` 加一个实参）说的是那个元数的泛型定义 `Nullable`1`，
        // 不是同名的非泛型类型：mscorlib 里两个都有（Nullable / Task / Action / IEnumerable / Comparer……），按光名字精确相等挑到的是
        // 非泛型那个——静态工具类 System.Nullable 没有实例构造，`new int?(x)` 就被当成「没有一个实参的构造」改写成按字段的初始化器。
        // 有带这个元数的定义时只认它们；嵌套在泛型外层里的类型自己不带元数（`List<int>.Enumerator`），查不到就照旧。
        if (owner.IsConstructed && owner.Name.Length > 0 && !owner.Name.Contains('`', StringComparison.Ordinal))
        {
            var definition = owner with { Name = $"{owner.Name}`{owner.Arguments.Length}" };
            if (_facts.Types.Values.Any(fact => fact.CanRewrite && MatchesOwner(fact.Value, definition)))
            {
                owner = definition;
            }
        }

        var types = _facts.Types.Values
            .Where(fact => fact.CanRewrite && MatchesOwner(fact.Value, owner))
            .Select(fact => fact.Value)
            .ToArray();
        if (types.Length <= 1)
        {
            return types;
        }

        // 键带着 N 个类型实参：定义连同外层一共 N 个类型形参的才是它。嵌套类型自己的名字上没有元数，外层的元数在键里又常常丢了
        // （方法表里的声明类型 `UniTask.WhenAllPromise.<>c<…十一个…>`）：照名字，`WhenAllPromise`2`…`15` 和非泛型 `WhenAllPromise` 里的 `<>c` 全是候选，
        // 下面按外层全名一字不差挑中的还是非泛型那个——闭包类的 RGCTX 表整张查错，lambda 体里的类型、方法一个都认不出。
        types = OfWrittenArity(types, owner);
        if (types.Length == 1)
        {
            return types;
        }

        // 键的命名空间位写着外层类型的全名、连元数都带着（类型 usage 的名字：`UniTask.WhenAllPromise`11.<>c`）：外层全名一字不差的那个就是它。
        // 「去掉元数也算同名」（MatchesOwner）是给转储里丢了元数的名字用的；在这里它把非泛型的 `UniTask.WhenAllPromise.<>c` 也放了进来，
        // 两个候选的静态字段只有 0 号同名（<>9），别的偏移上各叫各的（<>9__13_0 / <>9__3_0）：0 号读成了另一个类的字段，其余的认不出。
        var enclosed = types
            .Where(type => type.DeclaringTypeIndex is { } outer
                && TypeKeyFor(outer) is { } parent
                && string.Equals(parent.FullName, owner.Namespace, StringComparison.Ordinal))
            .ToArray();
        if (enclosed.Length == 1)
        {
            return enclosed;
        }

        // NestedSimpleName 会把所有 `Outer+<>c` 收成同一个 `<>c`。槽类型如果已经
        // 是完整嵌套名，先按全名钉住，不要等外层 context。
        var exact = types
            .Where(type => CompilerGeneratedNames.Same(type.Name, owner.Name)
                || CompilerGeneratedNames.Same(type.Name, owner.FullName))
            .ToArray();
        if (exact.Length == 1)
        {
            return exact;
        }

        if (exact.Length > 1)
        {
            types = exact;
        }

        // script.json 的根类型没有命名空间（<c>ObjectPool&lt;object&gt;</c>），
        // metadata 里同名泛型在 UnityEngine.UIElements / Rendering 也有。
        // 空命名空间时先收游戏程序集自己的那份，不要把四个 ObjectPool`1 搅在一起。
        if (string.IsNullOrEmpty(owner.Namespace))
        {
            var global = types
                .Where(type => string.IsNullOrEmpty(type.Namespace))
                .ToArray();
            if (global.Length == 1)
            {
                return global;
            }

            if (global.Length > 1)
            {
                types = global;

                // 嵌套类型在 metadata 里命名空间也是空的：游戏顶层的 Node 与 ConcurrentDictionary`2/Node 同名同「命名空间」。
                // 嵌套类型的键带着外层（TypeKeyFor 把外层全名放进命名空间），空命名空间的键说的是顶层那个。
                // 不分开时按偏移在几个候选里挑，Node 在 0x18 自己没有起始字段（落在 position 里），就挑成了别人的 _value。
                var topLevel = global.Where(type => type.DeclaringTypeIndex is null).ToArray();
                if (topLevel.Length == 1 && !NestedNameInScope(global, owner, contextDeclaringType))
                {
                    return topLevel;
                }
            }
        }

        if (contextDeclaringType is { } context)
        {
            var nested = types
                .Where(type => type.DeclaringTypeIndex is { } outer
                    && SameDeclaringType(TypeKeyFor(outer), context))
                .ToArray();
            if (nested.Length == 1)
            {
                return nested;
            }

            var self = types
                .Where(type => MatchesOwner(type, context))
                .ToArray();
            if (self.Length == 1)
            {
                return self;
            }

            // Unity 和游戏脚本经常撞名（两个 CameraData）。宿主方法所在程序集
            // 能唯一钉住时，不要因为名字撞车就把字段查找废掉。
            // 没有自己方法的值类型可能还没绑上 image 名，空程序集不是“另一个程序集”。
            if (!string.IsNullOrEmpty(context.Assembly))
            {
                var sameAssembly = types
                    .Where(type => AssemblyCompatible(type.AssemblyName, context.Assembly))
                    .ToArray();
                if (sameAssembly.Length > 0)
                {
                    return sameAssembly;
                }
            }
        }

        return [];
    }

    /// <summary>
    /// 短名可能说的是嵌套类型的地方：宿主里嵌着一个同名的（编译器生成类型只带短名），或宿主自己就是同名的嵌套类型。
    /// </summary>
    private bool NestedNameInScope(TypeDefinition[] candidates, TypeKey owner, TypeKey? context) =>
        context is { } host
        && candidates.Any(type => type.DeclaringTypeIndex is { } outer
            && (SameDeclaringType(TypeKeyFor(outer), host)
                || !string.IsNullOrEmpty(host.Namespace) && CompilerGeneratedNames.SameTypeName(host.Name, owner.Name)));

    /// <summary>
    /// script.json 把 <c>&lt;&gt;c&lt;T&gt;</c> 写成带实参的嵌套名，metadata
    /// 定义经常是没有 arity 的 <c>&lt;&gt;c</c>。只对编译器生成类型允许剥 arity，
    /// 避免把普通的 <c>Foo</c> 收成 <c>Foo`1</c>。
    /// </summary>
    private static bool NamesMatch(string factName, string ownerName) =>
        CompilerGeneratedNames.SameTypeName(factName, ownerName)
        || (CompilerGeneratedNames.LooksLikeCompilerGeneratedType(ownerName)
            && CompilerGeneratedNames.SameTypeNameAllowingStrippedArity(factName, ownerName));

    /// <summary>
    /// 事实侧程序集尚未绑定时不要当成与宿主镜像冲突。image 范围补完之前，
    /// 只有带方法的类型才有程序集名。
    /// </summary>
    private static bool AssemblyCompatible(string factAssembly, string expected) =>
        string.IsNullOrEmpty(factAssembly)
        || string.Equals(factAssembly, expected, StringComparison.Ordinal);

    private bool MatchesOwner(TypeDefinition fact, TypeKey owner)
    {
        if (!string.IsNullOrEmpty(owner.Assembly)
            && !string.IsNullOrEmpty(fact.AssemblyName)
            && !string.Equals(fact.AssemblyName, owner.Assembly, StringComparison.Ordinal))
        {
            return false;
        }

        if (owner.Name.Contains('.', StringComparison.Ordinal)
            && MatchesNestedPath(fact, owner))
        {
            return true;
        }

        var nameMatched = NamesMatch(fact.Name, owner.Name)
            || NamesMatch(fact.Name, owner.FullName)
            || (owner.IsConstructed
                && GenericParameterCount(fact) == owner.Arguments.Length
                && (CompilerGeneratedNames.SameTypeNameAllowingStrippedArity(fact.Name, owner.Name)
                    || CompilerGeneratedNames.SameTypeNameAllowingStrippedArity(fact.Name, owner.FullName)));
        if (!nameMatched)
        {
            return false;
        }

        if (string.IsNullOrEmpty(owner.Namespace)
            || string.Equals(fact.Namespace, owner.Namespace, StringComparison.Ordinal))
        {
            return true;
        }

        return fact.DeclaringTypeIndex is { } outer
            && TypeKeyFor(outer) is { } parent
            && (CompilerGeneratedNames.SameTypeName(parent.Name, owner.Namespace)
                || CompilerGeneratedNames.SameTypeNameAllowingStrippedArity(
                    parent.Name,
                    owner.Namespace)
                || CompilerGeneratedNames.SameTypeNameAllowingStrippedArity(
                    parent.FullName,
                    owner.Namespace)
                || string.Equals(parent.FullName, owner.Namespace, StringComparison.Ordinal));
    }

    /// <summary>
    /// 嵌套泛型构造键把外层与内层点拼在 <see cref="TypeKey.Name"/> 里、命名空间留在 <see cref="TypeKey.Namespace"/>
    /// （如 <c>GameInit.Framework : KeyedPriorityQueue.HeapNode&lt;…6 个实参…&gt;</c>），而 metadata 里嵌套类型自身
    /// <see cref="TypeDefinition.Namespace"/> 为空且各层带各自的元数后缀（<c>KeyedPriorityQueue`3</c> / <c>HeapNode`3</c>）。
    /// 按 ECMA-335 嵌套链自内向外逐段对齐，且构造键在末步由 <see cref="OfWrittenArity"/> 校验总元数之和。
    /// </summary>
    private bool MatchesNestedPath(TypeDefinition fact, TypeKey owner)
    {
        var segments = owner.Name.Split('.', StringSplitOptions.RemoveEmptyEntries);
        if (segments.Length < 2)
        {
            return false;
        }

        var allowStrippedArity = owner.IsConstructed || CompilerGeneratedNames.LooksLikeCompilerGeneratedType(owner.Name);
        var current = fact;
        for (var i = segments.Length - 1; i >= 0; i--)
        {
            var expected = segments[i];
            var matched = CompilerGeneratedNames.SameTypeName(current.Name, expected)
                || (allowStrippedArity && CompilerGeneratedNames.SameTypeNameAllowingStrippedArity(current.Name, expected));
            if (!matched)
            {
                return false;
            }

            if (i == 0)
            {
                if (string.IsNullOrEmpty(owner.Namespace)
                    || string.Equals(current.Namespace, owner.Namespace, StringComparison.Ordinal))
                {
                    return true;
                }

                return current.DeclaringTypeIndex is { } outerIdx
                    && TypeKeyFor(outerIdx) is { } outerKey
                    && (string.Equals(outerKey.FullName, owner.Namespace, StringComparison.Ordinal)
                        || CompilerGeneratedNames.SameTypeNameAllowingStrippedArity(outerKey.FullName, owner.Namespace));
            }

            if (current.DeclaringTypeIndex is not { } parentIdx
                || !_facts.Types.TryGetValue(parentIdx, out var parentFact)
                || !parentFact.CanRewrite)
            {
                return false;
            }

            current = parentFact.Value;
        }

        return false;
    }

    private static bool SameDeclaringType(TypeKey? candidate, TypeKey expected) =>
        candidate is { } key
        && (string.IsNullOrEmpty(key.Namespace)
            || string.IsNullOrEmpty(expected.Namespace)
            || string.Equals(key.Namespace, expected.Namespace, StringComparison.Ordinal)
            || CompilerGeneratedNames.SameTypeName(key.Name, expected.Namespace)
            || CompilerGeneratedNames.SameTypeNameAllowingStrippedArity(
                key.Name,
                expected.Namespace))
        && (CompilerGeneratedNames.SameTypeName(key.Name, expected.Name)
            || CompilerGeneratedNames.SameTypeNameAllowingStrippedArity(key.Name, expected.Name))
        && (string.IsNullOrEmpty(key.Assembly)
            || string.IsNullOrEmpty(expected.Assembly)
            || string.Equals(key.Assembly, expected.Assembly, StringComparison.Ordinal));

    private TypeKey? ReceiverDeclaringType(SsaMethod method, SsaValueId value)
    {
        if (!_receiverValues.TryGetValue(method, out var receiver))
        {
            receiver = DescribeMethod(method).ReceiverValue;
            _receiverValues[method] = receiver;
        }

        // ARM64 序言几乎总会 `mov x19, x0` 把 this 拷进 callee-saved。
        // 只认入口的 x0#0 的话，后面 `ldr xt, [x19, #off]` 就永远对不上本类型字段。
        return receiver is { } self && OriginValue(method, value) == OriginValue(method, self)
            ? method.Method.DeclaringType
            : null;
    }

    /// <summary>
    /// 值是对象头的第一个字：从托管引用（类实例、数组、字符串、装箱值）偏移 0 处读出来的 <c>Il2CppObject::klass</c>。
    /// 值类型地址的偏移 0 是它的第一个字段，不算——宿主得是托管引用（会话推出的类型，或本方法的 this）。
    /// </summary>
    private bool IsObjectHeaderRead(SsaMethod method, SsaValueId value)
    {
        // 只认 `ldr xN, [base]`：寄存器偏移的 `[base, xi, lsl #3]` 位移也是 0，读的却是数组元素。
        if (Definition(method, OriginValue(method, value)) is not { Opcode: MachineOpcode.Load, Outputs.Length: 1 } load
            || !TryAttributeInt(load, "displacement", out var displacement) || displacement != 0
            || TryAttributeInt(load, "indexInput", out _)
            || TryAttributeInt(load, "size", out var size) && size != 8)
        {
            return false;
        }

        var baseIndex = TryAttributeInt(load, "addressInput", out var addressInput) ? addressInput : 0;
        if (baseIndex < 0 || baseIndex >= load.Inputs.Length)
        {
            return false;
        }

        // 宿主经纯改名的拷贝来（序言里 `mov x19, x1` 把形参搬进 callee-saved）：回到源头再看，入口值是引用类型形参也算。
        var instance = load.Inputs[baseIndex];
        var origin = OriginValue(method, instance);
        return KnownType(method, instance) is TypeConstraint.ManagedReference
            || KnownType(method, origin) is TypeConstraint.ManagedReference
            || ReceiverDeclaringType(method, instance) is not null
            || DescribeMethod(method).Parameters.Any(parameter =>
                parameter is { Type: TypeConstraint.ManagedReference, SourceValue: { } source } && source == origin);
    }

    /// <summary>穿过纯改名的 <see cref="MachineOpcode.Copy"/>，回到最初那个 SSA 值。</summary>
    private SsaValueId OriginValue(SsaMethod method, SsaValueId value)
    {
        var current = value;
        for (var hops = 0; hops < 16; hops++)
        {
            if (Definition(method, current) is not { Opcode: MachineOpcode.Copy, Inputs.Length: 1 } copy)
            {
                return current;
            }

            current = copy.Inputs[0];
        }

        return current;
    }

    /// <summary>
    /// 形参接收者的托管类型。入口寄存器（x0..x7 的 #0 版本、HFA 分量、大值类型参数
    /// 的指针寄存器）承载的形参类型是签名里的硬事实——和 this 一样硬。以前
    /// <see cref="ReceiverDeclaringType"/> 只认 this，参数接收者的字段访问永远只剩
    /// 「全程序同偏移唯一字段」这种弱证据，撞不唯一就整条退化：
    /// <c>OnImpressionTrackedEvent</c> 的 <c>ldr [x0, #208]</c> 一路都是
    /// <c>load.unknown(impressionInfo, 208)</c>。
    /// </summary>
    private TypeKey? ParameterDeclaringType(SsaMethod method, SsaValueId value)
    {
        var origin = OriginValue(method, value);
        return ParameterValues(method).TryGetValue(origin, out var type)
            ? ManagedTypeOf(type)
            : null;
    }

    private ImmutableDictionary<SsaValueId, TypeConstraint> ParameterValues(SsaMethod method)
    {
        if (_parameterValues.TryGetValue(method, out var cached))
        {
            return cached;
        }

        var builder = ImmutableDictionary.CreateBuilder<SsaValueId, TypeConstraint>();
        foreach (var parameter in DescribeMethod(method).Parameters)
        {
            if (parameter.ComponentValues.IsDefault)
            {
                continue;
            }

            // AAPCS64 按值放进寄存器的值类型（≤16 字节，或 HFA）：第 k 个通用寄存器装的是值的 [8k, 8k+8)，
            // 不是值的地址。拿它当基址时指向的是那一段上的引用字段；那一段不是一整颗引用就说不出指向什么。
            // 超过 16 字节的非 HFA 才按地址传（B.4 / C.10），那颗寄存器是副本的地址，宿主就是这个值类型。
            if (parameter.Type is TypeConstraint.ManagedValue { Type: { } valueType }
                && TryClassifyValueTypeReturn(parameter.Type) is { } abi
                && (abi.IsHomogeneousAggregate || abi.Size <= 16))
            {
                for (var word = 0; word < parameter.ComponentValues.Length; word++)
                {
                    if (ReferenceWordOf(valueType, word * 8L) is { } reference)
                    {
                        builder[parameter.ComponentValues[word]] = reference;
                    }
                }

                continue;
            }

            foreach (var component in parameter.ComponentValues)
            {
                builder[component] = parameter.Type;
            }
        }

        cached = builder.ToImmutable();
        _parameterValues[method] = cached;
        return cached;
    }

    /// <summary>值类型 <paramref name="valueType"/> 的 [offset, offset+8) 恰好是一颗引用字段时，那个字段的类型。</summary>
    private TypeConstraint.ManagedReference? ReferenceWordOf(TypeKey valueType, long offset) =>
        FindInstanceField(valueType, offset) is { Type: TypeConstraint.ManagedReference { Type: not null } reference }
            ? reference
            : null;

    private Dictionary<ulong, ProvenFact<MethodDefinition>[]>? _allMethodsByAddress;
    private int _allMethodsByAddressVersion = -1;

    /// <summary>
    /// 按机器地址找方法定义。全表线性扫是 O(方法数)，每个调用点都要查一次（φ 合并给每路输入
    /// 定类别时还会再查），一个几百个调用的构造函数就是几分钟；按地址建一次索引，方法表条数变了再重建。
    /// </summary>
    private ProvenFact<MethodDefinition>[] MethodsAtAddress(ulong address)
    {
        if (_allMethodsByAddress is null || _allMethodsByAddressVersion != _facts.Methods.Count)
        {
            var index = new Dictionary<ulong, List<ProvenFact<MethodDefinition>>>();
            foreach (var candidate in _facts.Methods.Values)
            {
                if (candidate.Value.NativeAddress is not { } native)
                {
                    continue;
                }

                if (!index.TryGetValue(native, out var list))
                {
                    list = [];
                    index[native] = list;
                }

                list.Add(candidate);
            }

            _allMethodsByAddress = index.ToDictionary(entry => entry.Key, entry => entry.Value.ToArray());
            _allMethodsByAddressVersion = _facts.Methods.Count;
        }

        return _allMethodsByAddress.TryGetValue(address, out var matches) ? matches : [];
    }

    /// <summary>
    /// 入口没登记（值类型实例的泛型方法体不总在方法指针表里）：il2cpp 给泛型方法传的隐藏 <c>MethodInfo*</c> 实参就说明调的是谁
    /// （<c>x2 = WriteBlittable&lt;byte&gt;</c> 的 usage 槽）。初始化块指纹只是猜的，两者不一致时听它的
    /// （sa 的 <c>WriteBlittable&lt;T&gt;</c> 和 <c>EnsureCapacity</c> 初始化块一样，曾一律写成 <c>EnsureCapacity&lt;T&gt;(…)</c>）。
    /// </summary>
    private ProvenFact<MethodDefinition>[] HiddenMethodInfoCandidates(SsaMethod method, SsaOperation operation) =>
        HiddenMethodInfoCandidates(method, operation, out _, out _, out _);

    /// <param name="merged">隐藏实参是几份不同实例的 usage 汇合来的（尾合并：几条臂各调同一个泛型方法的不同实例，同一份共享代码）。</param>
    /// <param name="singleInstance">未汇合时（<paramref name="merged"/> 为 false）唯一的那份泛型实例；否则为 null。</param>
    private ProvenFact<MethodDefinition>[] HiddenMethodInfoCandidates(
        SsaMethod method,
        SsaOperation operation,
        out int input,
        out bool merged,
        out MethodKey? singleInstance)
    {
        merged = false;
        singleInstance = null;
        for (input = 0; input < operation.Inputs.Length; input++)
        {
            var definitions = new HashSet<(uint Token, string Name)>();
            var instances = new HashSet<MethodKey>();
            if (!GenericMethodUsagesProducing(method, operation.Inputs[input], definitions, instances, []) || definitions.Count != 1)
            {
                continue;
            }

            merged = instances.Count >= 2;
            singleInstance = instances.Count == 1 ? instances.Single() : null;

            var (token, name) = definitions.Single();
            var found = _facts.FindMethods(token, name)
                .Where(fact => fact.Value.GenericArity > 0)
                .ToArray();
            if (found.Length > 0)
            {
                return found;
            }
        }

        input = -1;
        return [];
    }

    private bool IsSingleNonPrimitiveValueInstance(MethodKey instance)
    {
        foreach (var arg in instance.DeclaringType.Arguments.AddRange(instance.Arguments))
        {
            if (!FullySharedGenericAbi.IsFullySharedGenericType(arg)
                && IsValueType(arg) == true
                && !IsPrimitiveValueType(arg))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 这枚隐藏 <c>MethodInfo*</c> 恰在 <paramref name="candidate"/> 的协议位置上：生成的 C 函数把它放在用户实参
    /// （完全共享返回 T 时还有 <c>il2cppRetVal</c>）之后，是最后一个形参。运行时 helper 也会拿泛型方法的 usage 当实参
    /// （<c>GetGenericVirtualMethod(槽里的方法, 泛型方法)</c>），位置不对就不是在调这个方法。
    /// </summary>
    private bool PassesRuntimeMethodAt(ProvenFact<MethodDefinition> candidate, int input)
    {
        var isStatic = candidate.Value.IsStatic ?? _defaultIsStatic;
        if (candidate.Value.IsStatic is null
            || candidate.Value.ParameterTypeIndices.IsDefault
            || candidate.Value.ParameterTypeIndices.Length != Math.Max(0, candidate.Value.Parameters.Count))
        {
            return false;
        }

        var abiTypes = candidate.Value.ParameterTypeIndices
            .Select(typeIndex => AbiTypeForModel(typeIndex, ResolveType(typeIndex, candidate.Evidence)))
            .ToArray();
        return Aapcs64CallArgumentMap.RuntimeMethodInputIndex(isStatic, abiTypes) == input
            || Aapcs64CallArgumentMap.RuntimeMethodInputIndex(isStatic, abiTypes, sharedGenericReturn: true) == input;
    }

    /// <summary>
    /// 值的每一个来源都是某个构造过的泛型方法的 usage（MethodInfo*）：记下它们的方法定义。顺着 φ 的各个入值走——几条臂各调同一个泛型方法的
    /// 不同实例、尾部并成一次调用时（UIElements Image.ReadCustomProperties 的三次 <c>SetProperty&lt;…&gt;</c>），隐藏实参是几份 usage 的 φ，
    /// 它们是同一个方法定义的实例，被调的共享代码就是那个定义的。有一个来源不是方法 usage 就不认。
    /// </summary>
    private bool GenericMethodUsagesProducing(
        SsaMethod method,
        SsaValueId value,
        HashSet<(uint Token, string Name)> definitions,
        HashSet<MethodKey> instances,
        HashSet<SsaValueId> visited)
    {
        if (!visited.Add(value))
        {
            return true;
        }

        if (Producer(method, value) is not { } producer)
        {
            return false;
        }

        if (producer.Opcode == MachineOpcode.Phi)
        {
            return producer.PhiInputs.Length > 0
                && producer.PhiInputs.All(input => GenericMethodUsagesProducing(method, input.Value, definitions, instances, visited));
        }

        // 几条路各取各的 GOT 项（usage 槽的地址），汇合之后读一次：读的是 φ 出来的槽地址，每一路都得是方法 usage 的槽。
        if (producer.Opcode == MachineOpcode.Load
            && (!TryAttributeInt(producer, "displacement", out var displacement) || displacement == 0)
            && AddressInputOf(method, producer) is { } address
            && Producer(method, address) is { Opcode: MachineOpcode.Phi } slots)
        {
            return slots.PhiInputs.Length > 0
                && slots.PhiInputs.All(input => GenericMethodUsageSlots(method, input.Value, definitions, instances, visited));
        }

        // 读出来的才是 MethodInfo*；GOT 读出的槽地址（IsSlotAddress）不是。
        if (ResolveUsage(method, producer) is not { CanRewrite: true, Value: { IsSlotAddress: false, Kind: MetadataUsageKind.Method, Method: { Token: { } token, Name: var name } generic } }
            || !generic.IsConstructed)
        {
            return false;
        }

        definitions.Add((token, SharedGenericUseFolding.MethodDefinitionName(name)));
        instances.Add(generic);
        return true;
    }

    /// <summary>同上，但值是 usage 槽的地址（GOT 里读出的 <c>&amp;MethodInfo_var</c>）。</summary>
    private bool GenericMethodUsageSlots(
        SsaMethod method,
        SsaValueId value,
        HashSet<(uint Token, string Name)> definitions,
        HashSet<MethodKey> instances,
        HashSet<SsaValueId> visited)
    {
        if (!visited.Add(value))
        {
            return true;
        }

        if (Producer(method, value) is not { } producer)
        {
            return false;
        }

        if (producer.Opcode == MachineOpcode.Phi)
        {
            return producer.PhiInputs.Length > 0
                && producer.PhiInputs.All(input => GenericMethodUsageSlots(method, input.Value, definitions, instances, visited));
        }

        if (ResolveUsage(method, producer) is not { CanRewrite: true, Value: { IsSlotAddress: true, Kind: MetadataUsageKind.Method, Method: { Token: { } token, Name: var name } generic } }
            || !generic.IsConstructed)
        {
            return false;
        }

        definitions.Add((token, SharedGenericUseFolding.MethodDefinitionName(name)));
        instances.Add(generic);
        return true;
    }

    public ProvenFact<CallTargetBinding>? ResolveCall(
        SsaMethod method,
        SsaOperation operation)
    {
        if (operation.Attributes?.GetValueOrDefault("managed-call") is { } invoked)
        {
            return InvokedCallBinding(invoked, operation);
        }

        if (!TryAttributeAddress(operation, "target", out var target))
        {
            return null;
        }

        var candidates = MethodsAtAddress(target);
        var registered = candidates.Length > 0;
        if (!registered)
        {
            candidates = MethodsWithIdenticalCode(target);
            if (candidates.Length == 0)
            {
                // 没登记的入口（泛型共享实例在调用方编译单元里的本地副本）：协议位置上的隐藏 MethodInfo* 说明调的是谁，
                // 比初始化块指纹（只是猜的）可靠；两者都有时听它的。
                candidates = MethodsWithSameInitialization(target);
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_INITIDENTITY") == "1")
                {
                    var traced = HiddenMethodInfoCandidates(method, operation, out var tracedInput, out var tracedMerged, out _);
                    Console.Error.WriteLine($"[initidentity] 0x{target:X} 隐藏 MethodInfo：{string.Join(" ", traced.Select(item => item.Value.Name))} 输入 {tracedInput} 汇合 {tracedMerged} 位置对 {traced.Any(item => PassesRuntimeMethodAt(item, tracedInput))} 输入数 {operation.Inputs.Length}");
                }

                // 没有指纹候选时只在隐藏实参是几份不同实例汇合来的时候认：几条臂调同一份代码，那是共享代码，按定义的签名绑。
                // 单独一个非基元值类型 / 完全共享实例（如 WriteBlittable<Color32> / WriteBlittable<Ray> / WriteBlittable<Matrix4x4>、
                // UniTask FromResult<AsyncGPUReadbackRequest>）的 ABI 由闭合实例定，即使初始化块指纹撞上了无关方法（如 EnsureCapacity），
                // 也绝不能改绑成开放定义（开放定义把 T 当引用/指针，导致 (T)(object)value 或 ref value）；直接清空指纹误匹配，留给 MethodInfoCallFolding 按闭合实例绑。
                if (HiddenMethodInfoCandidates(method, operation, out var hiddenInput, out var hiddenMerged, out var singleInstance) is { Length: > 0 } hidden)
                {
                    if (!hiddenMerged
                        && singleInstance is { } only
                        && IsSingleNonPrimitiveValueInstance(only))
                    {
                        candidates = [];
                    }
                    else if (candidates.Length > 0 || hiddenMerged && hidden.Any(candidate => PassesRuntimeMethodAt(candidate, hiddenInput)))
                    {
                        candidates = hidden;
                    }
                }
            }
        }

        // A stripped image can list the same metadata definition more than
        // once at a shared native entry (for example an inflated generic row
        // copied into two registration tables).  This is not semantic
        // ambiguity: all rows carry the same declaring type/name/token/arity.
        // Collapse that duplicate identity before consulting ABI witnesses;
        // otherwise a completely typed call would be needlessly downgraded to
        // call.unknown and sent through the broad signature index.
        var equivalent = candidates
            .GroupBy(candidate => (
                candidate.Value.DeclaringTypeIndex,
                candidate.Value.Name,
                candidate.Value.Token,
                candidate.Value.GenericArity))
            .ToArray();
        var selected = equivalent.Length == 1 && equivalent[0].Any()
            ? equivalent[0].First()
            : candidates.Length == 1
                ? candidates[0]
                : SelectCallCandidate(method, operation, candidates);
        if (selected is null
            || TypeKeyFor(selected.Value.DeclaringTypeIndex) is not { } owner)
        {
            return null;
        }

        // codegen 给 Class::Init 一类运行时入口留的是 `b helper` 跳板。
        // 这个地址如果被绑成某个用户方法，每次类初始化都会变成那次调用。
        // 2020–6000 的跳板都是这一条无条件 B，不跟用户方法混。
        // 只防按代码同一性推测出来的候选：方法指针表里登记的入口就是那个方法，哪怕它整个就是一条尾调用
        // （String.op_Equality 是 `b String.Equals`，GameObject.CompareTag 是 `b CompareTag_Internal`）。
        // 以前一律放弃，script.json 没有 C++ 签名时（只有方法表的转储）这些调用全成了 call.unknown。
        if (!registered
            && _readCode?.Invoke(target) is { } first
            && (first >> 26) == 0b000101)
        {
            return null;
        }

        var candidate = selected;
        var isStatic = candidate.Value.IsStatic ?? _defaultIsStatic;
        var parameterTypes = candidate.Value.ParameterTypeIndices.IsDefault
            ? ImmutableArray<int>.Empty
            : candidate.Value.ParameterTypeIndices;
        var exactSignature = candidate.Value.IsStatic is not null
            && parameterTypes.Length == Math.Max(0, candidate.Value.Parameters.Count);
        var declaredTypes = parameterTypes
            .Select(typeIndex => ResolveType(typeIndex, candidate.Evidence))
            .ToArray();
        var arguments = ImmutableArray.CreateBuilder<int>();
        var declared = ImmutableArray.CreateBuilder<TypeConstraint>();
        var abiTypes = parameterTypes
            .Select((typeIndex, index) => AbiTypeForModel(typeIndex, declaredTypes[index]))
            .ToArray();
        // 登记过的入口是某个泛型实例的代码（值特化体）：寄存器按这个实例的确切签名排，形参里直接写着的 T 按实例实参代换后分类。
        // 定义视图里 T 一律是一格指针：StateTuple.Create<WhenAnyLRPromise<T>, UniTask.Awaiter> 的 item2 是 16 字节的 Awaiter，占 x1:x2，
        // 按定义只绑了 x1，后来按实例把形参定成 Awaiter 时 token 那一格早丢了（`(UniTask.Awaiter)((object)rightTask.source)`）。
        if (registered && InstanceSignature(target, parameterTypes, candidate.Evidence) is { } instance)
        {
            for (var index = 0; index < parameterTypes.Length; index++)
            {
                if (instance[index] is var (closedType, closedAbi))
                {
                    declaredTypes[index] = closedType;
                    abiTypes[index] = closedAbi;
                }
            }
        }
        var mappedByAbi = false;
        if (Aapcs64CallArgumentMap.TryMapUserArguments(isStatic, abiTypes, out var mapped)
            || Aapcs64CallArgumentMap.TryMapUserArgumentsWithStack(isStatic, abiTypes, out mapped))
        {
            // 落在栈上的形参是负的输入下标：降层放出参区占位，语义层按调用前写进出参区的值填上。
            arguments.AddRange(mapped);
            declared.AddRange(declaredTypes);
            mappedByAbi = true;
        }
        else
        {
            exactSignature = false;
            var generalRegister = isStatic ? 0 : 1;
            var vectorRegister = 8;
            for (var index = 0; index < parameterTypes.Length; index++)
            {
                var type = declaredTypes[index];
                var inputIndex = type is TypeConstraint.Float
                    ? vectorRegister++
                    : generalRegister++;
                if (inputIndex >= 16)
                {
                    break;
                }

                arguments.Add(inputIndex);
                declared.Add(type);
            }
        }

        var returnType = candidate.Value.ReturnTypeIndex is { } returnIndex
            ? ResolveType(returnIndex, candidate.Evidence)
            : Unknown(candidate.Evidence);
        var callee = new MethodKey(owner, candidate.Value.Name);
        // 隐藏的 MethodInfo* 排在用户实参（返回值体积随 T 变、走 il2cppRetVal 时还有它）之后：寄存器用完时落在出参区，位移按同一份签名算。
        // 返回约定的判据与 DescribeMethod 给方法自己排入参时相同。签名不确切、实参不是按 ABI 排出来的不算。
        long? runtimeMethodStack = null;
        int? sharedGenericReturnInput = null;
        long? sharedGenericReturnStack = null;
        var isFullySharedCallee = FullySharedGenericAbi.IsFullySharedGenericMethod(callee) || IsFullySharedEntry(target);
        ulong sharedGenericPointerParamMask = 0;
        if (isFullySharedCallee && !parameterTypes.IsDefaultOrEmpty)
        {
            var (calleeClassArgs, calleeMethodArgs) = _instanceArguments?.Invoke(target) is { } calleeInst
                ? calleeInst
                : (default(ImmutableArray<int>), default(ImmutableArray<int>));
            var maskCount = Math.Min(parameterTypes.Length, 64);
            for (var pIdx = 0; pIdx < maskCount; pIdx++)
            {
                if (IsFullySharedPointerParameterModel(parameterTypes[pIdx], calleeClassArgs, calleeMethodArgs, callee))
                {
                    sharedGenericPointerParamMask |= 1UL << pIdx;
                }
            }
        }

        if (exactSignature && mappedByAbi)
        {
            var returnsThroughShared = ReturnsThroughSharedBuffer(callee, returnType, candidate.Value.ReturnTypeIndex, target);
            runtimeMethodStack = Aapcs64CallArgumentMap.RuntimeMethodStackOffset(
                isStatic,
                abiTypes,
                returnsThroughShared);
            if (returnsThroughShared)
            {
                sharedGenericReturnInput = Aapcs64CallArgumentMap.SharedGenericReturnInputIndex(isStatic, abiTypes);
                sharedGenericReturnStack = Aapcs64CallArgumentMap.SharedGenericReturnStackOffset(isStatic, abiTypes);
            }
        }

        return new ProvenFact<CallTargetBinding>(
            new CallTargetBinding(
                callee,
                candidate.Value.Name,
                CallDispatch.Direct,
                isStatic ? null : 0,
                arguments.ToImmutable(),
                returnType,
                declared.ToImmutable())
            {
                RuntimeMethodStackOffset = runtimeMethodStack,
                SharedGenericReturnInputIndex = sharedGenericReturnInput,
                SharedGenericReturnStackOffset = sharedGenericReturnStack,
                IsFullySharedCallee = isFullySharedCallee,
                SharedGenericPointerParamMask = sharedGenericPointerParamMask
            },
            exactSignature ? candidate.Confidence : EvidenceConfidence.Candidate,
            candidate.Evidence.Union(operation.Evidence));
    }

    /// <summary>
    /// 判断开放方法定义中的某个形参在完全泛型共享（FGS）原生 ABI 下是否按 <c>void*</c> 数据指针传值：
    /// 开放 <c>VAR</c>/<c>MVAR</c>（排除 <c>ref</c>/<c>out</c>、<c>T*</c> 指针、引用约束与绑定到 <c>object</c>/具体类的混合共享位），
    /// 或布局随完全共享占位变化的值类型（如 <c>Nullable&lt;T&gt;</c>/<c>ValueTuple&lt;T1,T2&gt;</c>）。
    /// </summary>
    private bool IsFullySharedPointerParameterModel(
        int typeModelIndex,
        ImmutableArray<int> classArguments = default,
        ImmutableArray<int> methodArguments = default,
        MethodKey? calleeFallback = null)
    {
        if (!_facts.TypeModels.TryGetValue(typeModelIndex, out var model))
        {
            return false;
        }

        var current = model.Value;
        for (var depth = 0; depth < 4 && current.Kind is 0x1F or 0x20 && current.ElementTypeIndex is { } nextElem; depth++)
        {
            if (!_facts.TypeModels.TryGetValue(nextElem, out var nextModel))
            {
                break;
            }

            current = nextModel.Value;
        }

        if (current.ByRef || current.Kind is 0x0F or 0x10)
        {
            return false;
        }

        return LayoutDependsOnGenericParameter(typeModelIndex, 0, classArguments, methodArguments, calleeFallback);
    }

    /// <summary>
    /// 收集直接调用实参寄存器（x0–x7）里经由 MetadataUsage 证出的 <c>MethodInfo*</c> 方法键。
    /// 用于在多条记录共享同一地址（LLD ICF 合并 <c>SqlInt32..ctor</c> 与 <c>Nullable&lt;int&gt;..ctor</c>、
    /// 或多个泛型实例共用同一入口指针）时按调用点传入的隐藏 <c>MethodInfo*</c> 精确消歧。
    /// </summary>
    internal ImmutableArray<MethodKey> CallSiteMethodUsages(SsaMethod method, SsaOperation operation)
    {
        if (operation.Inputs.IsDefaultOrEmpty)
        {
            return [];
        }

        var limit = Math.Min(8, operation.Inputs.Length);
        var builder = ImmutableArray.CreateBuilder<MethodKey>();
        for (var index = 0; index < limit; index++)
        {
            var input = operation.Inputs[index];
            if (!PhiWeb.TryAgree<MethodKey>(
                    input,
                    id => Producer(method, id),
                    (_, producer) =>
                    {
                        if (producer is null)
                        {
                            return PhiWebStep<MethodKey>.Unknown;
                        }

                        if (ResolveUsage(method, producer) is { CanRewrite: true, Value: { Kind: MetadataUsageKind.Method, IsSlotAddress: false, Method: { } found } })
                        {
                            return PhiWebStep<MethodKey>.Known(found);
                        }

                        if (producer.Inputs.Length == 1)
                        {
                            return PhiWebStep<MethodKey>.SameAs(producer.Inputs[0]);
                        }

                        if (producer.Opcode == MachineOpcode.Call && PassedFirstArgument(method, producer) is { } passed)
                        {
                            return PhiWebStep<MethodKey>.SameAs(passed);
                        }

                        return PhiWebStep<MethodKey>.Unknown;
                    },
                    static (left, right) =>
                        left == right
                        || string.Equals(left.Name, right.Name, StringComparison.Ordinal)
                            && TypeKey.SameDefinition(left.DeclaringType, right.DeclaringType)
                            && left.DeclaringType.Arguments.SequenceEqual(right.DeclaringType.Arguments)
                            && left.Arguments.SequenceEqual(right.Arguments),
                    out var agreed))
            {
                continue;
            }

            if (!builder.Contains(agreed))
            {
                builder.Add(agreed);
            }
        }

        return builder.ToImmutable();
    }

    /// <summary>
    /// A stripped image can contain several metadata rows at one native entry
    /// (shared generic bodies).  Do not pass that entire set to the semantic
    /// layer when the SSA call itself already proves a unique ABI shape.  The
    /// score uses only operation inputs/outputs that are concrete; unknown
    /// registers add no weight, and ties stay unresolved for the later bounded
    /// analyst rather than guessing a managed identity.
    /// </summary>
    private ProvenFact<MethodDefinition>? SelectCallCandidate(
        SsaMethod method,
        SsaOperation operation,
        IReadOnlyList<ProvenFact<MethodDefinition>> candidates)
    {
        var inputsByRegister = new Dictionary<string, SsaValue>(StringComparer.Ordinal);
        var positionalInputs = new List<SsaValue>(operation.Inputs.Length);
        foreach (var id in operation.Inputs)
        {
            if (!method.Values.TryGetValue(id, out var value))
            {
                continue;
            }

            positionalInputs.Add(value);
            if (!string.IsNullOrEmpty(value.Variable))
            {
                inputsByRegister.TryAdd(value.Variable, value);
            }
        }

        var hasRegisterNames = inputsByRegister.Count > 0;
        var output = operation.Outputs.Length == 0
            ? null
            : method.Values.TryGetValue(operation.Outputs[0], out var outVal) ? outVal : null;
        var scored = new List<(ProvenFact<MethodDefinition> Candidate, int Score)>();
        foreach (var candidate in candidates)
        {
            var definition = candidate.Value;
            var parameterCount = definition.Parameters.Count;
            var score = 0;
            var mismatch = false;
            var isStatic = definition.IsStatic ?? _defaultIsStatic;

            // 1) 实例方法优先校验 x0（this）与声明类型的一致性：ICF 共址的不同类同名/空体方法靠此立即可分。
            if (!isStatic && _facts.Types.TryGetValue(definition.DeclaringTypeIndex, out var ownerFact))
            {
                var thisVal = hasRegisterNames
                    ? inputsByRegister.GetValueOrDefault("x0")
                    : positionalInputs.Count > 0 ? positionalInputs[0] : null;
                if (thisVal is not null && thisVal.Type is not TypeConstraint.Unknown)
                {
                    var ownerKey = DeclaringTypeKey(ownerFact.Value);
                    var ownerConstraint = IsValueType(ownerFact.Value.Index)
                        ? (TypeConstraint)new TypeConstraint.ManagedByRef(ownerKey, candidate.Evidence)
                        : new TypeConstraint.ManagedReference(ownerKey, candidate.Evidence);
                    if (TypeConstraintShape.Same(ownerConstraint, thisVal.Type)
                        || (thisVal.Type is TypeConstraint.ManagedReference { Type: { } actualRef }
                            && string.Equals(actualRef.Name, ownerKey.Name, StringComparison.Ordinal)
                            && string.Equals(actualRef.Namespace, ownerKey.Namespace, StringComparison.Ordinal)))
                    {
                        score += 16;
                    }
                    else if (thisVal.Type is TypeConstraint.ManagedReference { Type: { Namespace: var aNs, Name: var aName } }
                        && !(aNs == "System" && aName == "Object"))
                    {
                        score -= 12;
                        mismatch = true;
                    }
                }
            }

            // 2) 返回值类型一致性校验
            if (output is not null && definition.ReturnTypeIndex is { } returnIndex)
            {
                var returnType = ResolveType(returnIndex, candidate.Evidence);
                if (output.Type is not TypeConstraint.Unknown)
                {
                    if (TypeConstraintShape.Same(returnType, output.Type))
                    {
                        score += 8;
                    }
                    else if (returnType is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } }
                        && output.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.ManagedReference)
                    {
                        score -= 4;
                    }
                }
            }

            // 3) 按 AAPCS64 寄存器映射（而非全寄存器 inputs.Length == paramCount！）逐形参核对已知类型
            if (!definition.ParameterTypeIndices.IsDefaultOrEmpty
                && definition.ParameterTypeIndices.Length == parameterCount)
            {
                var gpr = isStatic ? 0 : 1;
                var simd = 0;
                for (var index = 0; index < parameterCount; index++)
                {
                    var declared = ResolveType(definition.ParameterTypeIndices[index], candidate.Evidence);
                    SsaValue? actualVal = null;
                    if (hasRegisterNames)
                    {
                        if (declared is TypeConstraint.Float)
                        {
                            if (simd < 8)
                            {
                                actualVal = inputsByRegister.GetValueOrDefault($"v{simd}")
                                    ?? inputsByRegister.GetValueOrDefault($"s{simd}")
                                    ?? inputsByRegister.GetValueOrDefault($"d{simd}");
                                simd++;
                            }
                        }
                        else if (gpr < 8)
                        {
                            actualVal = inputsByRegister.GetValueOrDefault($"x{gpr}")
                                ?? inputsByRegister.GetValueOrDefault($"w{gpr}");
                            gpr++;
                        }
                    }
                    else
                    {
                        var offset = !isStatic && positionalInputs.Count == parameterCount + 1 ? 1 : 0;
                        if (index + offset < positionalInputs.Count)
                        {
                            actualVal = positionalInputs[index + offset];
                        }
                    }

                    if (actualVal is null || actualVal.Type is TypeConstraint.Unknown)
                    {
                        continue;
                    }

                    if (TypeConstraintShape.Same(declared, actualVal.Type))
                    {
                        score += 4;
                    }
                }
            }

            if (!mismatch || score > 0)
            {
                scored.Add((candidate, score));
            }
        }

        if (scored.Count == 0)
        {
            return null;
        }

        var best = scored.Max(item => item.Score);
        var winners = scored.Where(item => item.Score == best).ToArray();
        return best > 0 && winners.Length == 1 ? winners[0].Candidate : null;
    }

    private ProvenFact<MethodDefinition>? FindMethod(MethodKey key)
    {
        var index = MethodIdentityIndex();
        if (key.Token is { } token)
        {
            var byToken = (index.ByToken.TryGetValue(token, out var withToken) ? withToken : [])
                .Select(method => _facts.Methods[method])
                .Where(method => method.CanRewrite)
                .ToArray();
            if (TryPickUniqueMethod(byToken, key) is { } matched)
            {
                return matched;
            }
        }

        // 方法定义挂在泛型定义上：按实例化（Task<T>）来问时先剥掉类型实参再比，实参只用于之后的返回类型代换。
        var candidates = (index.ByName.TryGetValue(key.Name, out var named) ? named : [])
            .Select(method => _facts.Methods[method])
            .Where(method => method.CanRewrite)
            .Where(method => TypeKeyFor(method.Value.DeclaringTypeIndex) is { } owner
                && (owner == key.DeclaringType
                    || owner == key.DeclaringType.Definition
                    || SameTypeLoosely(owner, key.DeclaringType)
                    || CompilerGeneratedNames.ScriptMentionsType(
                        key.DeclaringType.Name,
                        owner.Name)))
            .ToArray();
        return candidates.Length == 1 ? candidates[0] : null;
    }

    /// <summary>
    /// <see cref="FindMethod"/> 的索引：token / 方法名 → 方法下标，按 FactDb 的遍历顺序。以前每次都把全库方法（g1 二十多万条）
    /// 整表扫一遍，每个方法、每次被调签名 / 返回类型查询都付一遍，占导出四分之一的采样。只存下标，事实本身（绑定地址后会换成新的
    /// 一条）和 CanRewrite 照旧现取；方法数变了（开会话时还在往里加）就重建。
    /// </summary>
    private (Dictionary<uint, List<int>> ByToken, Dictionary<string, List<int>> ByName, int Count) MethodIdentityIndex()
    {
        if (_methodIdentity is { } built && built.Count == _facts.Methods.Count)
        {
            return built;
        }

        var byToken = new Dictionary<uint, List<int>>();
        var byName = new Dictionary<string, List<int>>(StringComparer.Ordinal);
        foreach (var (index, method) in _facts.Methods)
        {
            if (method.Value.Token is { } token)
            {
                if (!byToken.TryGetValue(token, out var withToken))
                {
                    byToken[token] = withToken = [];
                }

                withToken.Add(index);
            }

            if (!byName.TryGetValue(method.Value.Name, out var named))
            {
                byName[method.Value.Name] = named = [];
            }

            named.Add(index);
        }

        _methodIdentity = (byToken, byName, _facts.Methods.Count);
        return _methodIdentity.Value;
    }

    private (Dictionary<uint, List<int>> ByToken, Dictionary<string, List<int>> ByName, int Count)? _methodIdentity;

    /// <summary>
    /// 嵌套类型的键带外层全名作命名空间（<c>TagHolder.&lt;&gt;c__2`1</c>）；调用方按短名（命名空间为空）
    /// 或只带外层名来问时，同名即视为同一类型——候选唯一性由调用方另行保证。
    /// </summary>
    private static bool SameTypeLoosely(TypeKey owner, TypeKey requested)
    {
        if (!string.Equals(owner.Name, requested.Name, StringComparison.Ordinal))
        {
            return false;
        }

        if (string.IsNullOrEmpty(requested.Namespace) || string.IsNullOrEmpty(owner.Namespace))
        {
            return true;
        }

        return owner.Namespace.EndsWith("." + requested.Namespace, StringComparison.Ordinal)
            || requested.Namespace.EndsWith("." + owner.Namespace, StringComparison.Ordinal);
    }

    /// <summary>
    /// token 只在单个 image 里唯一。全库同一 token 有几十个方法；按声明类型所在
    /// 程序集（嵌套编译器类型沿 <c>DeclaringTypeIndex</c> 走到外层）收窄。
    /// 泛型共享方法没有 NativeAddress，只能靠这条，才能把隐藏 MethodInfo* 放到
    /// 真正的最后一个寄存器，而不是把第一个用户形参标成 MethodInfo。
    /// </summary>
    private ProvenFact<MethodDefinition>? TryPickUniqueMethod(
        ProvenFact<MethodDefinition>[] byToken,
        MethodKey key)
    {
        if (byToken.Length == 1)
        {
            return byToken[0];
        }

        if (byToken.Length == 0)
        {
            return null;
        }

        var byAssembly = byToken
            .Where(method => SameAssembly(
                AssemblyNameOf(method.Value.DeclaringTypeIndex),
                key.DeclaringType.Assembly))
            .ToArray();
        if (byAssembly.Length == 1)
        {
            return byAssembly[0];
        }

        var pool = byAssembly.Length > 0 ? byAssembly : byToken;
        var byType = pool
            .Where(method => TypeKeyFor(method.Value.DeclaringTypeIndex) is { } owner
                && (CompilerGeneratedNames.SameTypeName(owner.Name, key.DeclaringType.Name)
                    || CompilerGeneratedNames.ScriptMentionsType(
                        key.DeclaringType.Name,
                        owner.Name)))
            .ToArray();
        if (byType.Length == 1)
        {
            return byType[0];
        }

        // token 在每个 image 里都会从 0x06000001 起跳。多个程序集里的 `<>c`1`
        // 闭包会撞号；再用 script 名里的外层类型（`TMP_ListPool.<>c<object>`）收窄。
        var byEnclosing = (byType.Length > 0 ? byType : pool)
            .Where(method => EnclosingTypeMatches(key.DeclaringType, method.Value.DeclaringTypeIndex))
            .ToArray();
        return byEnclosing.Length == 1 ? byEnclosing[0] : null;
    }

    /// <summary>
    /// script 把嵌套编译器类型写成 <c>Outer.Inner</c>（命名空间末段是外层类型），
    /// metadata 的 <c>DeclaringTypeIndex</c> 才是真正的宿主。
    /// </summary>
    private bool EnclosingTypeMatches(TypeKey scriptType, int declaringTypeIndex)
    {
        var scriptOuter = CompilerGeneratedNames.NestedSimpleName(scriptType.Namespace);
        if (string.IsNullOrEmpty(scriptOuter)
            || !_facts.Types.TryGetValue(declaringTypeIndex, out var nested)
            || nested.Value.DeclaringTypeIndex is not { } outerIndex
            || TypeKeyFor(outerIndex) is not { } outer)
        {
            return false;
        }

        return CompilerGeneratedNames.SameTypeName(scriptOuter, outer.Name)
            || CompilerGeneratedNames.ScriptMentionsEnclosing(
                $"{scriptType.Namespace}.{scriptType.Name}",
                outer.Name);
    }

    private string AssemblyNameOf(int typeIndex)
    {
        var seen = new HashSet<int>();
        for (var current = (int?)typeIndex;
            current is { } index && seen.Add(index);
            current = _facts.Types.TryGetValue(index, out var type)
                ? type.Value.DeclaringTypeIndex
                : null)
        {
            if (_facts.Types.TryGetValue(index, out var definition)
                && !string.IsNullOrEmpty(definition.Value.AssemblyName))
            {
                return definition.Value.AssemblyName;
            }
        }

        return "";
    }

    private static bool SameAssembly(string left, string right)
    {
        if (string.IsNullOrEmpty(left) || string.IsNullOrEmpty(right))
        {
            return false;
        }

        return string.Equals(left, right, StringComparison.Ordinal)
            || string.Equals(TrimDll(left), TrimDll(right), StringComparison.OrdinalIgnoreCase);
    }

    private static string TrimDll(string name) =>
        name.EndsWith(".dll", StringComparison.OrdinalIgnoreCase)
            ? name[..^4]
            : name;

    private TypeConstraint ResolveType(int typeIndex, EvidenceSet? evidence = null) =>
        ResolveType(typeIndex, evidence, 0);

    /// <summary>
    /// 泛型实例方法里某个形参 / 返回值的类型：顶层的 VAR 换成类实参、MVAR 换成方法实参（各按容器内槽位），
    /// 嵌在泛型实例 / 数组里的 VAR 按类实参代换。实参都是 Il2CppType 下标（GenericInst.type_argv）。
    /// </summary>
    public TypeConstraint ResolveInstantiatedType(
        int typeIndex,
        ImmutableArray<int> classArguments,
        ImmutableArray<int> methodArguments,
        EvidenceSet evidence)
    {
        if (!_facts.TypeModels.TryGetValue(typeIndex, out var model) || !model.CanRewrite)
        {
            return new TypeConstraint.Unknown(evidence);
        }

        var arguments = model.Value.Kind switch
        {
            0x13 => classArguments,
            0x1E => methodArguments,
            _ => default
        };
        if (!arguments.IsDefault)
        {
            if (TypeParameterPosition(model.Value) is not { } slot || slot >= arguments.Length)
            {
                return new TypeConstraint.Unknown(evidence);
            }

            var closed = ResolveType(arguments[slot], evidence);
            // genericMethodTable 只列共享后的规范实例：实参 object 是「所有引用类型共用的这份代码」（Singleton<object>.get_Instance
            // 供 Singleton<ConfMgr> 等一切引用类型实参用），具体是哪一个由调用点的 MethodInfo / RGCTX 定。写成 System.Object
            // 就把它钉死了，之后按 MethodInfo 收窄不了，接收者的字段只剩「全程序同偏移唯一」可查（g4 降级输入里
            // ConfMgr.h5Config.Urls 成了 LightCookieManager）。与 Il2CppDumper 签名里的 Il2CppObject* 一样，只说「是个引用」。
            if (closed is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } })
            {
                closed = new TypeConstraint.ManagedReference(null, evidence);
            }

            return model.Value.ByRef ? WrapByRef(closed, model.Value.Attributes, evidence) : closed;
        }

        // 嵌在泛型实例 / 数组里的形参在 Il2CppType 上代换：键上分不出 VAR 与 MVAR（都按位置写成 T / T1），按键只能拿类实参去换，
        // 方法实参换不进去（`AddIfNotNull<int>(…, T? value)` 的形参留成 `Nullable<T>`，按 16 字节排了两格寄存器）。
        if (InstantiatedModelType(typeIndex, classArguments, methodArguments, evidence, 0) is { } instantiated)
        {
            return instantiated;
        }

        var type = ResolveType(typeIndex, evidence);
        if (classArguments.IsDefaultOrEmpty)
        {
            return type;
        }

        var keys = classArguments
            .Select(argument => ManagedTypeOf(ResolveType(argument, evidence)) ?? ManagedArrayType.KeyOf(ResolveType(argument, evidence)))
            .ToArray();
        var substituted = keys.All(key => key is not null)
            ? SubstituteTypeParameters(type, [.. keys.Select(key => key!.Value)])
            : type;
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_TYPEARGS") == "1")
        {
            Console.Error.WriteLine($"[instantiated] {ManagedTypeOf(type)?.FullName ?? type.GetType().Name}<{string.Join(",", (ManagedTypeOf(type)?.Arguments ?? []).Select(argument => argument.Name))}> 实参 [{string.Join(",", keys.Select(key => key?.Name ?? "?"))}] → {ManagedTypeOf(substituted)?.FullName}<{string.Join(",", (ManagedTypeOf(substituted)?.Arguments ?? []).Select(argument => argument.Name))}>");
        }

        return substituted;
    }

    /// <summary>
    /// 泛型实例（GENERICINST）、数组、byref 里的 VAR 换成类实参、MVAR 换成方法实参，任何深度
    /// （<c>Nullable&lt;!!0&gt;</c>、<c>!0[]</c>、<c>Dictionary&lt;!0, List&lt;!!0&gt;&gt;</c>）。这一层没绑定的形参留成原来的占位。
    /// 里面没有形参、或者有一处解不出来时是 null（调用方照旧）。
    /// </summary>
    private TypeConstraint? InstantiatedModelType(
        int typeIndex,
        ImmutableArray<int> classArguments,
        ImmutableArray<int> methodArguments,
        EvidenceSet evidence,
        int depth)
    {
        if (depth >= 8
            || classArguments.IsDefaultOrEmpty && methodArguments.IsDefaultOrEmpty
            || !_facts.TypeModels.TryGetValue(typeIndex, out var model)
            || !model.CanRewrite
            || !MentionsTypeParameter(model.Value, 0))
        {
            return null;
        }

        // 一个实参：形参按它所在那一层的实参表换；嵌套的泛型实例 / 数组递归；其余照 ResolveType。
        TypeConstraint? Part(int index, bool sharedForm)
        {
            if (!_facts.TypeModels.TryGetValue(index, out var part) || !part.CanRewrite)
            {
                return null;
            }

            if (part.Value.Kind is 0x13 or 0x1E)
            {
                var arguments = part.Value.Kind == 0x13 ? classArguments : methodArguments;
                // 实参 object 是「所有引用类型共用的这份代码」的占位（见 ResolveInstantiatedType 顶层那条）：代进去就把 Job<T> 钉成了
                // Job<object>，调用点按 MethodSpec 说得出的实例（RegisterJob<PathResult>）再也收不回来。布局不随实参变的实例这一位留着形参
                // （引用类型都是；值类型里字段不直接装着 T 的也是：Job<T> 的字段全是委托，`WorldSystem<T>.AreaIndexes` 全是 short）。
                // 布局随它变的值类型实例（<paramref name="sharedForm"/>：`List<T>.Enumerator` 里有一个 `T current`）留着形参就量不出体积，
                // 返回值走不走 sret、帧上占几格都说不清，降层按接收者闭合出来的类型还和共用的循环格对不上：这一位写共享形
                // （object：一格引用），与共享代码的实例同一个写法，之后按接收者 / MethodInfo 收窄照旧。
                return !arguments.IsDefaultOrEmpty && TypeParameterPosition(part.Value) is { } slot && slot < arguments.Length
                    && ResolveType(arguments[slot], evidence) is var closed
                    && (sharedForm || closed is not TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } })
                        ? closed
                        : ResolveType(index, evidence);
            }

            return InstantiatedModelType(index, classArguments, methodArguments, evidence, depth + 1) ?? ResolveType(index, evidence);
        }

        TypeConstraint? resolved;
        switch (model.Value.Kind)
        {
            case 0x15 when TypeKeyFor(model.Value.TypeDefinitionIndex ?? model.Value.GenericDefinitionIndex) is { } definition
                && !model.Value.GenericArgumentTypeIndices.IsDefaultOrEmpty:
            {
                var isValueType = (model.Value.GenericDefinitionIndex ?? model.Value.TypeDefinitionIndex) is { } owner && IsValueType(owner);
                var layoutBound = isValueType && LayoutDependsOnGenericParameter(typeIndex, 0);
                var arguments = ImmutableArray.CreateBuilder<TypeKey>(model.Value.GenericArgumentTypeIndices.Length);
                foreach (var index in model.Value.GenericArgumentTypeIndices)
                {
                    if (Part(index, layoutBound) is not { } part || (ManagedTypeOf(part) ?? ManagedArrayType.KeyOf(part)) is not { } key)
                    {
                        return null;
                    }

                    arguments.Add(key);
                }

                var closed = definition with { GenericArguments = arguments.ToImmutable() };
                resolved = isValueType
                    ? new TypeConstraint.ManagedValue(closed, evidence)
                    : new TypeConstraint.ManagedReference(closed, evidence);
                break;
            }

            case 0x1D or 0x14 when model.Value.ElementTypeIndex is { } element:
                resolved = Part(element, false) is { } elementType
                    && ManagedArrayType.TryCreate(elementType, model.Value.Kind == 0x1D ? 1 : Math.Max(model.Value.ArrayRank, 2), out var array)
                        ? new TypeConstraint.ManagedReference(array, evidence)
                        : null;
                break;
            case 0x10 when model.Value.ElementTypeIndex is { } referent:
                return Part(referent, false) is { } pointee ? WrapByRef(pointee, model.Value.Attributes, evidence) : null;
            default:
                return null;
        }

        return resolved is not null && model.Value.ByRef ? WrapByRef(resolved, model.Value.Attributes, evidence) : resolved;
    }

    /// <summary>这个 Il2CppType 里（泛型实参、数组元素、byref 所指）有没有 VAR / MVAR。</summary>
    private bool MentionsTypeParameter(TypeModel model, int depth) =>
        model.Kind is 0x13 or 0x1E
        || depth < 8
            && (model.GenericArgumentTypeIndices.IsDefaultOrEmpty ? [] : model.GenericArgumentTypeIndices)
                .Concat(model.ElementTypeIndex is { } element ? [element] : [])
                .Any(index => _facts.TypeModels.TryGetValue(index, out var part) && MentionsTypeParameter(part.Value, depth + 1));

    /// <summary>某个 Il2CppType 下标解出来的托管类型键（<see cref="ResolveInstantiatedType"/> 的实参判别用）。</summary>
    public TypeKey? ManagedTypeAt(int typeIndex) => ManagedTypeOf(ResolveType(typeIndex));

    private TypeConstraint ResolveType(int typeIndex, EvidenceSet? evidence, int depth)
    {
        var proof = evidence ?? EvidenceSet.Empty;
        if (depth >= 64)
        {
            return new TypeConstraint.Unknown(proof);
        }
        if (!_facts.TypeModels.TryGetValue(typeIndex, out var model)
            || !model.CanRewrite)
        {
            return new TypeConstraint.Unknown(proof);
        }

        proof = proof.Union(model.Evidence);
        var resolved = model.Value.Kind switch
        {
            0x01 => new TypeConstraint.ManagedValue(
                new TypeKey("System.Private.CoreLib", "System", "Void"), proof),
            0x02 => Integer(1, Signedness.Unsigned, proof),
            0x03 => Integer(16, Signedness.Unsigned, proof, isCharacter: true),
            0x04 => Integer(8, Signedness.Signed, proof),
            0x05 => Integer(8, Signedness.Unsigned, proof),
            0x06 => Integer(16, Signedness.Signed, proof),
            0x07 => Integer(16, Signedness.Unsigned, proof),
            0x08 => Integer(32, Signedness.Signed, proof),
            0x09 => Integer(32, Signedness.Unsigned, proof),
            0x0A => Integer(64, Signedness.Signed, proof),
            0x0B => Integer(64, Signedness.Unsigned, proof),
            0x0C => new TypeConstraint.Float(32, proof),
            0x0D => new TypeConstraint.Float(64, proof),
            0x0E => new TypeConstraint.ManagedReference(
                new TypeKey("System.Private.CoreLib", "System", "String"), proof),
            // ELEMENT_TYPE_PTR：元素类型就在 Il2CppType.data.type 上（ECMA-335 II.23.2.12）。`char* p` 的 `load(p, i << 1)` 是 `p[i]`，
            // 没有元素类型就只能写成按字节的整数运算。
            0x0F => new TypeConstraint.NativePointer(
                model.Value.ElementTypeIndex is { } pointee ? ResolveType(pointee, proof, depth + 1) : null,
                MemoryRegion.UnknownHeap,
                proof),
            0x10 => model.Value.ElementTypeIndex is { } element
                ? WrapByRef(ResolveType(element, proof, depth + 1), model.Value.Attributes, proof)
                : new TypeConstraint.ManagedByRef(
                    TypeKeyFor(model.Value.TypeDefinitionIndex),
                    proof,
                    DirectionFrom(model.Value.Attributes)),
            0x11 => ValueType(model.Value.TypeDefinitionIndex, proof),
            0x12 => new TypeConstraint.ManagedReference(
                TypeKeyFor(model.Value.TypeDefinitionIndex),
                proof),
            0x13 or 0x1E => new TypeConstraint.ManagedReference(
                TypeParameterKey(model.Value),
                proof),
            // GENERICINST 是值类型还是引用类型由泛型定义决定：Nullable<T> / KeyValuePair<K,V> /
            // List<T>.Enumerator 这类实例化出来仍是结构体，按引用去型会让"取字段地址再读"被当成对象。
            0x15 => GenericInstanceType(model.Value, proof, depth),
            0x16 => new TypeConstraint.ManagedValue(
                new TypeKey("System.Private.CoreLib", "System", "TypedReference"), proof),
            0x18 => Integer(IntPtr.Size * 8, Signedness.Signed, proof),
            0x19 => Integer(IntPtr.Size * 8, Signedness.Unsigned, proof),
            0x1B => new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, proof),
            0x1C => new TypeConstraint.ManagedReference(
                new TypeKey("System.Private.CoreLib", "System", "Object"), proof),
            0x1D => ArrayType(model.Value.ElementTypeIndex, 1, proof),
            0x14 => ArrayType(
                model.Value.ElementTypeIndex,
                Math.Max(model.Value.ArrayRank, 2),
                proof),
            0x1F or 0x20 => model.Value.ElementTypeIndex is { } modified
                ? ResolveType(modified, proof, depth + 1)
                : new TypeConstraint.Unknown(proof),
            _ => new TypeConstraint.Unknown(proof)
        };
        // KIND_BYREF 已经包过一层。现代 il2cpp 更多是在底层类型上置 byref 位。
        return model.Value.Kind != 0x10 && model.Value.ByRef
            ? WrapByRef(resolved, model.Value.Attributes, proof)
            : resolved;
    }

    private static TypeConstraint WrapByRef(
        TypeConstraint inner,
        int attributes,
        EvidenceSet proof)
    {
        if (inner is TypeConstraint.ManagedByRef)
        {
            return inner;
        }

        // `out int` / `ref float`：被引用的是基元时也要带上类型键（System.Int32），否则栈槽定型、
        // 发射层的 out/ref 都对不上。
        return new TypeConstraint.ManagedByRef(
            ManagedTypeOf(inner) ?? ManagedArrayType.KeyOf(inner),
            proof,
            DirectionFrom(attributes))
        {
            ErasedReference = inner is TypeConstraint.ManagedReference { Type: null }
        };
    }

    private static ByRefDirection DirectionFrom(int attributes)
    {
        const int parameterIn = 0x0001;
        const int parameterOut = 0x0002;
        var incoming = (attributes & parameterIn) != 0;
        var outgoing = (attributes & parameterOut) != 0;
        if (outgoing && !incoming)
        {
            return ByRefDirection.Out;
        }

        if (incoming && !outgoing)
        {
            return ByRefDirection.In;
        }

        return ByRefDirection.Ref;
    }

    /// <summary>
    /// 单维数组。il2cpp 为每个 <c>T[]</c> 都生成独立的 <c>Il2CppClass</c>，元素类型只在
    /// <c>Il2CppType.data.type</c> 里；把它落成名字带 <c>[]</c> 的 <see cref="TypeKey"/>，
    /// 下游才能认出"这是数组"，进而把 <c>+24</c> 读成 <c>Length</c>、下标读成元素访问。
    /// 元素类型解不出来时不假装是数组，仍退回"某个引用"。
    /// </summary>
    private TypeConstraint ArrayType(int? elementTypeIndex, int rank, EvidenceSet evidence)
    {
        if (elementTypeIndex is not { } index)
        {
            return new TypeConstraint.ManagedReference(null, evidence);
        }

        var element = ResolveType(index, evidence, 0);
        return ManagedArrayType.TryCreate(element, rank, out var array)
            ? new TypeConstraint.ManagedReference(array, evidence)
            : new TypeConstraint.ManagedReference(null, evidence);
    }

    private TypeConstraint GenericInstanceType(TypeModel model, EvidenceSet proof, int depth)
    {
        var key = InstantiatedTypeKey(model, proof, depth);
        var definition = model.GenericDefinitionIndex ?? model.TypeDefinitionIndex;
        return key is { } instantiated && definition is { } index && IsValueType(index)
            ? new TypeConstraint.ManagedValue(instantiated, proof)
            : new TypeConstraint.ManagedReference(key, proof);
    }

    private TypeConstraint ValueType(int? definitionIndex, EvidenceSet evidence) =>
        TypeKeyFor(definitionIndex) is { } type
            ? new TypeConstraint.ManagedValue(type, evidence)
            : new TypeConstraint.Unknown(evidence);

    private static TypeConstraint.Integer Integer(
        int width,
        Signedness signedness,
        EvidenceSet evidence,
        bool isCharacter = false) =>
        new(width, signedness, evidence, isCharacter);

    private readonly Dictionary<TypeKey, Aapcs64Type?> _genericHfaCache = [];

    public Aapcs64Type Classify(TypeConstraint type)
    {
        if (type is TypeConstraint.ManagedValue { Type: { } key }
            && ClassifyHomogeneousFloatAggregate(key) is { } aggregate)
        {
            return aggregate;
        }

        return AbiType(type);
    }

    /// <summary>
    /// AAPCS64 §4.3.5 同构浮点聚合（HFA）分类：除普通结构体外，闭合泛型结构体（如
    /// <c>ValueTuple&lt;float, float&gt;</c>、<c>KeyValuePair&lt;float, float&gt;</c>、
    /// <c>ValueTuple&lt;Vector2, float&gt;</c>）在 libil2cpp 生成的 C++ 结构体里同样是连续
    /// 1..4 个同宽 float/double 字段，按 ABI 走 <c>v0..v3</c> 而非 <c>x0</c>/<c>x0+x1</c>/sret。
    /// </summary>
    private Aapcs64Type? ClassifyHomogeneousFloatAggregate(TypeKey key)
    {
        if (!LooksGeneric(key))
        {
            return TypeDefinitionFor(key) is { } definition
                ? ValueTypeAbiLayout.ClassifyHomogeneousFloatAggregate(_facts, definition)
                : null;
        }

        var cacheable = !ContainsTypeParameter(key);
        if (cacheable && _genericHfaCache.TryGetValue(key, out var cached))
        {
            return cached;
        }

        Aapcs64Type? computed = null;
        var components = new List<int>(4);
        if (CollectGenericFloatComponents(key, components, 0, out var totalSize)
            && components.Count is >= 1 and <= 4)
        {
            var elementBits = components[0];
            if (components.All(bits => bits == elementBits)
                && totalSize == (long)components.Count * (elementBits / 8))
            {
                computed = Aapcs64Type.Hfa(
                    elementBits == 64 ? Aapcs64TypeKind.Float64 : Aapcs64TypeKind.Float32,
                    components.Count);
            }
        }

        if (cacheable)
        {
            _genericHfaCache[key] = computed;
        }

        return computed;
    }

    private bool CollectGenericFloatComponents(
        TypeKey key,
        List<int> components,
        int depth,
        out long totalSize)
    {
        totalSize = 0;
        if (depth > 8 || components.Count > 4)
        {
            return false;
        }

        if (!LooksGeneric(key))
        {
            if (TypeDefinitionFor(key) is not { } definition
                || ValueTypeAbiLayout.ClassifyHomogeneousFloatAggregate(_facts, definition) is not { } hfa)
            {
                return false;
            }

            var bits = hfa.HomogeneousElementKind == Aapcs64TypeKind.Float64 ? 64 : 32;
            for (var index = 0; index < hfa.HomogeneousElementCount; index++)
            {
                components.Add(bits);
            }

            totalSize = hfa.Size;
            return components.Count <= 4;
        }

        if (GenericValueLayout(key) is not { Fields.Length: > 0 } layout)
        {
            return false;
        }

        long expectedOffset = 0;
        foreach (var field in layout.Fields)
        {
            if (field.Offset != expectedOffset || field.Size <= 0)
            {
                return false;
            }

            switch (field.Type)
            {
                case TypeConstraint.Float { Width: var width } when width is 32 or 64 && field.Size == width / 8:
                    components.Add(width);
                    break;
                case TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Single" } } when field.Size == 4:
                    components.Add(32);
                    break;
                case TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Double" } } when field.Size == 8:
                    components.Add(64);
                    break;
                case TypeConstraint.ManagedValue { Type: var nested }:
                    if (!CollectGenericFloatComponents(nested, components, depth + 1, out var nestedSize)
                        || nestedSize != field.Size)
                    {
                        return false;
                    }

                    break;
                default:
                    return false;
            }

            if (components.Count > 4)
            {
                return false;
            }

            expectedOffset += field.Size;
        }

        totalSize = layout.Size;
        return expectedOffset == layout.Size;
    }

    /// <summary>
    /// 按值传的实参的形状（见接口）。类型实参里还有没绑定的类型形参时不一概按指针：布局与那些形参无关的值类型体积是定的
    /// （泛型类里的嵌套结构体都带着外层的 T，<c>WorldSystem&lt;T&gt;.AreaIndexes</c> 的字段全是 short，12 字节、两个通用寄存器），照按值的规则排。
    /// 判据是实例布局算得出：<see cref="GenericValueLayout"/> 碰到落在没绑定形参上的字段就放弃，算得出就是与它们无关。
    /// 完整共享的占位（体积运行时才知道）照旧按指针。
    /// </summary>
    public Aapcs64Type ClassifyParameter(TypeConstraint type)
    {
        if (type is TypeConstraint.ManagedValue { Type: var key }
            && (AbiTypeKeys.IsFullyBound(key) || IsLayoutBound(key))
            && TryClassifyValueTypeReturn(type) is { } byValue
            && (ValueTypeAbiLayout.IsTwoRegisterAggregate(byValue)
                || ValueTypeAbiLayout.IsIndirectStructureReturn(byValue)))
        {
            return byValue;
        }

        return Classify(type);
    }

    /// <summary>类型实参没全绑定（留着共享代码自己的 T）、但实例布局与它们无关的泛型值类型。</summary>
    private bool IsLayoutBound(TypeKey key) =>
        key.IsConstructed
        // 完整共享的占位在 metadata 里是个普通的类，按它量出来的是「一格引用」，不能当布局与它无关的凭据。
        && key.Arguments.All(argument => IsBareTypeParameter(argument) || AbiTypeKeys.IsFullyBound(argument))
        && GenericValueLayout(key) is not null;

    public Aapcs64Type? TryClassifyValueTypeReturn(TypeConstraint type)
    {
        // script 把 ≤8 字节 struct 的 C++ 签名写成 int32_t/int64_t 时，
        // Preferred 会先收成 Enum。那仍是同一颗值类型，按字段体积走 AAPCS64。
        if (type is TypeConstraint.Enum { Type: { } enumType } enumeration)
        {
            return TryClassifyValueTypeReturn(
                new TypeConstraint.ManagedValue(enumType, enumeration.Evidence));
        }

        if (type is not TypeConstraint.ManagedValue managed || IsSystemVoid(managed))
        {
            return null;
        }

        if (Classify(managed) is { IsHomogeneousAggregate: true } homogeneous)
        {
            return homogeneous;
        }

        if (IsSystemNumericPrimitive(managed))
        {
            return AbiType(managed);
        }

        // 泛型实例必须先按实参重算体积与对齐。定义表字段还是 VAR，量出来的是
        // 「两个指针」的开定义布局，会把 KVP<int,int> 错收成 16 字节。
        if (LooksGeneric(managed.Type)
            && GenericValueLayout(managed.Type, allowOpenTypeParameterAsReference: true) is { Size: > 0 } genericLayout)
        {
            return ValueTypeAbiLayout.FromUnboxedSize((int)genericLayout.Size, (int)genericLayout.Alignment);
        }

        if (TypeDefinitionFor(managed.Type) is { } definition
            && ValueTypeAbiLayout.TryClassifyManagedValueReturn(_facts, definition) is { } classified)
        {
            return classified;
        }

        return UnboxedInstanceSize(managed.Type) is { } size
            ? ValueTypeAbiLayout.FromUnboxedSize(size)
            : null;
    }

    private static bool IsSystemVoid(TypeConstraint.ManagedValue type) =>
        type.Type.Namespace == "System" && type.Type.Name == "Void";

    private static bool IsSystemNumericPrimitive(TypeConstraint.ManagedValue type) =>
        type.Type.Namespace == "System"
        && type.Type.Name is "Boolean" or "SByte" or "Byte" or "Int16" or "UInt16"
            or "Int32" or "UInt32" or "Int64" or "UInt64" or "IntPtr" or "UIntPtr"
            or "Single" or "Double" or "Char";

    /// <summary>
    /// 从类型模型下标（比 <see cref="TypeConstraint"/> 多保留了 typeDefinition）判断 ABI 形状。
    /// 值类型交给 <see cref="ValueTypeAbiLayout"/> 认 HFA——认出来就按 v 寄存器族分类；认不出
    /// （非 HFA、事实不全）退回按 <see cref="TypeConstraint"/> 的既有逻辑，保持原有行为。
    /// </summary>
    /// <summary>
    /// 入口对应的泛型实例里，直接写成类型形参的那几位形参的闭合类型与寄存器分类（其余位置为空）。实参里有完全共享占位的不算：
    /// 那份代码按完全共享的约定传（T 经指针），不按实例的值布局。
    /// </summary>
    private (TypeConstraint Type, Aapcs64Type Abi)?[]? InstanceSignature(ulong target, ImmutableArray<int> parameterTypes, EvidenceSet evidence)
    {
        if (_instanceArguments?.Invoke(target) is not var (classArguments, methodArguments)
            || classArguments.Concat(methodArguments).Any(argument => TypeKeyForTypeIndex(argument) is { } key && FullySharedGenericAbi.IsFullySharedGenericType(key)))
        {
            return null;
        }

        var result = new (TypeConstraint Type, Aapcs64Type Abi)?[parameterTypes.Length];
        var any = false;
        for (var index = 0; index < parameterTypes.Length; index++)
        {
            if (!_facts.TypeModels.TryGetValue(parameterTypes[index], out var model)
                || !model.CanRewrite
                || model.Value.ByRef
                || model.Value.Kind is not (0x13 or 0x1E)
                || TypeParameterPosition(model.Value) is not { } position)
            {
                continue;
            }

            var bound = model.Value.Kind == 0x13 ? classArguments : methodArguments;
            if (bound.IsDefault || position >= bound.Length)
            {
                continue;
            }

            var closed = ResolveType(bound[position], evidence);
            // 仅对值类型/枚举/标量实参覆写签名与 ABI；引用实参（含单实例引用共享 List<MyClass>.Add）不改变 ABI，绝不把 T 强行具体化。
            if (closed is not (TypeConstraint.ManagedValue or TypeConstraint.Enum or TypeConstraint.Integer or TypeConstraint.Float))
            {
                continue;
            }

            result[index] = (closed, AbiTypeForModel(bound[position], closed));
            any = true;
        }

        return any ? result : null;
    }

    private Aapcs64Type AbiTypeForModel(
        int typeModelIndex,
        TypeConstraint fallback,
        bool genericParametersAreReferences = false,
        ImmutableArray<int> classArguments = default,
        ImmutableArray<int> methodArguments = default,
        MethodKey? methodFallback = null)
    {
        if (_facts.TypeModels.TryGetValue(typeModelIndex, out var model)
            && model.CanRewrite)
        {
            // byref / IL2CPP_TYPE_BYREF 在 ABI 上就是一枚指针。不能再按底层值类型去认 HFA，
            // 否则 `ref Vector3` 会被摊到 v 寄存器。
            if (model.Value.ByRef || model.Value.Kind == 0x10)
            {
                return Aapcs64Type.Pointer;
            }

            if (model.Value.Kind == 0x11
                && model.Value.TypeDefinitionIndex is { } typeDefinition
                && ValueTypeAbiLayout.ClassifyHomogeneousFloatAggregate(_facts, typeDefinition)
                    is { } aggregate)
            {
                return aggregate;
            }

            // 非 HFA 值类型（含泛型实例 ValueTuple<,> / KeyValuePair<,>）按体积走 AAPCS64 B.3/C.10：
            // ≤8 字节一个通用寄存器，9–16 字节两个，>16 字节传副本地址。当成指针会把 9–16 字节的
            // 第二个寄存器让给后面的形参，整排（连同隐藏的 MethodInfo*）错一位。量不出体积才退回旧路。
            // 类型里还有没定的泛型参数时：完全共享代码（__Il2CppFullySharedGenericType）按指针传；
            // 引用共享代码（<object, …>）或混合共享中仅引用位置开放的泛型结构体，每个引用 T 都是 8 字节指针（如 KeyValuePair<TKey, TValue> = 16B = 2 GPR）。
            if (model.Value.Kind is 0x11 or 0x15
                && fallback is TypeConstraint.ManagedValue)
            {
                if (!LayoutDependsOnGenericParameter(typeModelIndex, 0, classArguments, methodArguments, methodFallback))
                {
                    if (TryClassifyValueTypeReturn(fallback) is { } measured)
                    {
                        return measured;
                    }

                    if ((model.Value.GenericDefinitionIndex ?? model.Value.TypeDefinitionIndex) is { } fixedOwner
                        && ValueTypeAbiLayout.TryClassifyReferenceSharedValue(_facts, fixedOwner, model.Value.GenericArgumentTypeIndices) is { } fixedShared)
                    {
                        return fixedShared;
                    }
                }
                else if (genericParametersAreReferences
                    && (model.Value.GenericDefinitionIndex ?? model.Value.TypeDefinitionIndex) is { } genericOwner
                    && ValueTypeAbiLayout.TryClassifyReferenceSharedValue(_facts, genericOwner, model.Value.GenericArgumentTypeIndices) is { } sharedMeasured)
                {
                    return sharedMeasured;
                }
            }
        }

        // AAPCS64：不是 HFA 的值类型 ≤16 字节按值占 ceil(体积/8) 个通用寄存器，>16 字节才传地址（一枚指针）。
        // 9–16 字节的（ValueTuple<引用, 枚举>、Decimal……）占两格；按一枚指针算，其后的实参与隐藏 MethodInfo* 全错一格。
        // 类型里还有没定的泛型参数（共享实现里的 Nullable<T>）时体积编译期不知道，完整泛型共享按指针传，不套这条。
        if (fallback is TypeConstraint.ManagedValue { Type: var valueType }
            && !LayoutDependsOnGenericParameter(typeModelIndex, 0, classArguments, methodArguments, methodFallback)
            && UnboxedInstanceSize(valueType) is > 8 and <= 16 and var size)
        {
            return Aapcs64Type.Aggregate(size);
        }

        return AbiType(fallback);
    }

    /// <summary>
    /// 类型的布局是否随完全共享（FGS）类型参数变：
    /// <ul>
    ///   <li>byref / 指针 / 引用类型（类、数组、string、object、非值泛型类）恒为 8 字节指针，返回 <c>false</c>；</li>
    ///   <li><c>__Il2CppFullySharedGenericType</c> / <c>__Il2CppFullySharedGenericStructType</c> 占位体积未知，返回 <c>true</c>；</li>
    ///   <li><c>VAR</c> / <c>MVAR</c> 若元数据声明了引用类型约束（<c>where T : class</c> 或非接口类约束）或实例实参表（<paramref name="bound"/>/<paramref name="methodBound"/>/方法键实参）
    ///       已将其绑定到非 FGS 类型（如 <c>System.Object</c> 或具体类型），则体积固定、返回 <c>false</c>；否则返回 <c>true</c>；</li>
    ///   <li>值类型（含嵌套结构体与泛型值类型实例）递归按全部非静态实例字段图判定，不依赖任何硬编码类型白名单。</li>
    /// </ul>
    /// </summary>
    private bool LayoutDependsOnGenericParameter(
        int typeModelIndex,
        int depth,
        ImmutableArray<int> bound = default,
        ImmutableArray<int> methodBound = default,
        MethodKey? methodFallback = null)
    {
        if (!MentionsGenericOrFgsPlaceholder(typeModelIndex, 0))
        {
            return false;
        }

        if (depth > 6 || !_facts.TypeModels.TryGetValue(typeModelIndex, out var model))
        {
            return true;
        }

        // byref（ref T）与指针（T*）永远占 8 字节，不随 T 变布局；CMOD_REQD/CMOD_OPT 透传底层元素。
        if (model.Value.ByRef || model.Value.Kind is 0x0F or 0x10)
        {
            return false;
        }

        if (model.Value.Kind is 0x1F or 0x20 && model.Value.ElementTypeIndex is { } unwrapped)
        {
            return LayoutDependsOnGenericParameter(unwrapped, depth + 1, bound, methodBound, methodFallback);
        }

        // 完全共享占位本身体积未知。
        if (IsFgsPlaceholderTypeIndex(typeModelIndex))
        {
            return true;
        }

        // VAR / MVAR：优先看元数据引用约束，再看实例化实参表（混合共享如 <object, __Il2CppFullySharedGenericType>）。
        if (model.Value.Kind is 0x13 or 0x1E)
        {
            return TypeParameterLayoutDepends(typeModelIndex, model.Value, depth, bound, methodBound, methodFallback);
        }

        // string / 非占位 class / array / object / szarray 恒为 8 字节托管引用指针；基元与 Void 体积固定。
        if (model.Value.Kind is 0x0E or 0x12 or 0x14 or 0x1C or 0x1D
            || model.Value.Kind is (>= 0x01 and <= 0x0D) or 0x18 or 0x19)
        {
            return false;
        }

        if ((model.Value.GenericDefinitionIndex ?? model.Value.TypeDefinitionIndex) is not { } definition
            || !_facts.Types.TryGetValue(definition, out var type))
        {
            return true;
        }

        // 泛型类（如 Dictionary<TKey, TValue>、ObservablePref<TValue>）恒为 8 字节堆引用指针。
        if (!IsValueType(definition))
        {
            return false;
        }

        // 这一层实例的实参：里面提到外层的 VAR / MVAR 时先换成外层的实参。
        var arguments = model.Value.GenericArgumentTypeIndices.IsDefaultOrEmpty
            ? bound
            : [.. model.Value.GenericArgumentTypeIndices.Select(argument => Bound(argument, bound, methodBound))];
        // 嵌套值类型（未自带 GenericArgumentTypeIndices）的 VAR 仍沿用外层类的实参表与方法回退。
        var fieldMethodFallback = model.Value.GenericArgumentTypeIndices.IsDefaultOrEmpty ? methodFallback : null;
        for (var index = type.Value.Fields.Start; index < type.Value.Fields.End; index++)
        {
            if (!_facts.Fields.TryGetValue(index, out var field)
                || field.Value.TypeIndex is not { } fieldType
                || !_facts.TypeModels.TryGetValue(fieldType, out var fieldModel))
            {
                return true;
            }

            if (IsStaticField(field.Value))
            {
                continue;
            }

            // 解包 volatile 等 CMOD_REQD/CMOD_OPT 修饰，再优先排除 ref 字段（Span<T>._reference / ByReference<T>._value）与 T* 指针字段：
            // 它们即使 Kind == 0x13 (VAR) 也是固定 8 字节指针，布局绝不随 T 变化！
            var effectiveFieldType = fieldType;
            var effectiveFieldModel = fieldModel.Value;
            for (var modDepth = 0; modDepth < 4 && effectiveFieldModel.Kind is 0x1F or 0x20 && effectiveFieldModel.ElementTypeIndex is { } nextElem; modDepth++)
            {
                if (!_facts.TypeModels.TryGetValue(nextElem, out var nextModel))
                {
                    break;
                }

                effectiveFieldType = nextElem;
                effectiveFieldModel = nextModel.Value;
            }

            if (effectiveFieldModel.ByRef || effectiveFieldModel.Kind is 0x0F or 0x10)
            {
                continue;
            }

            if (effectiveFieldModel.Kind is 0x13 or 0x1E)
            {
                if (TypeParameterLayoutDepends(effectiveFieldType, effectiveFieldModel, depth + 1, arguments, methodBound, fieldMethodFallback))
                {
                    return true;
                }

                continue;
            }

            if (IsFgsPlaceholderTypeIndex(effectiveFieldType))
            {
                return true;
            }

            if ((effectiveFieldModel.GenericDefinitionIndex ?? effectiveFieldModel.TypeDefinitionIndex) is { } fieldDefinition
                && IsValueType(fieldDefinition)
                && LayoutDependsOnGenericParameter(effectiveFieldType, depth + 1, arguments, methodBound, fieldMethodFallback))
            {
                return true;
            }
        }

        return false;
    }

    private bool TypeParameterLayoutDepends(
        int typeModelIndex,
        TypeModel model,
        int depth,
        ImmutableArray<int> classBound,
        ImmutableArray<int> methodBound,
        MethodKey? methodFallback)
    {
        if (IsReferenceConstrainedTypeParameter(model))
        {
            return false;
        }

        if (TypeParameterPosition(model) is { } position && position >= 0)
        {
            if (model.Kind == 0x13)
            {
                if (!classBound.IsDefault && position < classBound.Length)
                {
                    var boundArg = classBound[position];
                    return boundArg == typeModelIndex
                        || ArgumentLayoutDepends(boundArg, depth + 1, classBound, methodBound);
                }

                if (methodFallback is { DeclaringType.Arguments: { IsDefaultOrEmpty: false } ownerArgs }
                    && position < ownerArgs.Length)
                {
                    return TypeKeyArgumentLayoutDepends(ownerArgs[position]);
                }
            }
            else if (model.Kind == 0x1E)
            {
                if (!methodBound.IsDefault && position < methodBound.Length)
                {
                    var boundArg = methodBound[position];
                    return boundArg == typeModelIndex
                        || ArgumentLayoutDepends(boundArg, depth + 1, classBound, methodBound);
                }

                if (methodFallback is { Arguments: { IsDefaultOrEmpty: false } mArgs }
                    && position < mArgs.Length)
                {
                    return TypeKeyArgumentLayoutDepends(mArgs[position]);
                }
            }
        }

        return true;
    }

    private bool TypeKeyArgumentLayoutDepends(TypeKey argument)
    {
        if (ManagedArrayType.IsArray(argument))
        {
            return false;
        }

        if (FullySharedGenericAbi.ContainsMarker(argument.Name)
            || FullySharedGenericAbi.ContainsMarker(argument.Namespace)
            || IsBareTypeParameter(argument))
        {
            return true;
        }

        if (argument.Arguments.IsDefaultOrEmpty)
        {
            return false;
        }

        return LayoutVariesWithGenericParameter(argument) ?? FullySharedGenericAbi.LayoutVariesWithShared(argument);
    }

    /// <summary>实参表里的 VAR / MVAR 换成外层实例的实参；外层没给时原样。</summary>
    private int Bound(int argument, ImmutableArray<int> bound, ImmutableArray<int> methodBound)
    {
        if (!_facts.TypeModels.TryGetValue(argument, out var model)
            || TypeParameterPosition(model.Value) is not { } position
            || position < 0)
        {
            return argument;
        }

        if (model.Value.Kind == 0x13 && !bound.IsDefault && position < bound.Length)
        {
            return bound[position];
        }

        if (model.Value.Kind == 0x1E && !methodBound.IsDefault && position < methodBound.Length)
        {
            return methodBound[position];
        }

        return argument;
    }

    /// <summary>放进字段/返回位置的实参是否让布局随 FGS 变：FGS 占位、未约束的开放类型参数、或布局随 FGS 变的值类型。数组、类、string、object、指针、byref 只是一格引用。</summary>
    private bool ArgumentLayoutDepends(
        int argument,
        int depth,
        ImmutableArray<int> classBound = default,
        ImmutableArray<int> methodBound = default)
    {
        if (depth > 6 || !_facts.TypeModels.TryGetValue(argument, out var model))
        {
            return true;
        }

        if (model.Value.ByRef || model.Value.Kind is 0x0F or 0x10)
        {
            return false;
        }

        if (model.Value.Kind is 0x1F or 0x20 && model.Value.ElementTypeIndex is { } modElem)
        {
            return ArgumentLayoutDepends(modElem, depth + 1, classBound, methodBound);
        }

        if (IsFgsPlaceholderTypeIndex(argument))
        {
            return true;
        }

        return model.Value.Kind switch
        {
            0x13 or 0x1E => !IsReferenceConstrainedTypeParameter(model.Value),
            0x0E or 0x12 or 0x14 or 0x1C or 0x1D => false,
            0x11 or 0x15 => (model.Value.GenericDefinitionIndex ?? model.Value.TypeDefinitionIndex) is { } definition
                && IsValueType(definition)
                && LayoutDependsOnGenericParameter(argument, depth + 1, classBound, methodBound),
            _ => false
        };
    }

    private bool IsFgsPlaceholderTypeIndex(int typeModelIndex) =>
        _facts.TypeModels.TryGetValue(typeModelIndex, out var model)
        && (model.Value.GenericDefinitionIndex ?? model.Value.TypeDefinitionIndex) is { } definition
        && _facts.Types.TryGetValue(definition, out var type)
        && FullySharedGenericAbi.ContainsMarker(type.Value.Name);

    /// <summary>
    /// 元数据中该类型形参是否具备引用类型保证（<c>where T : class</c> 标志位 <c>0x0004</c>，或非接口/非 ValueType 的具体类约束如 <c>where T : ObservablePref&lt;TValue&gt;</c>）。
    /// 在 IL2CPP 中，满足引用约束的类型形参恒以 8 字节 <c>RuntimeObject*</c> 共享，绝不走 FGS <c>void*</c> 或 <c>il2cppRetVal</c>。
    /// </summary>
    private bool IsReferenceConstrainedTypeParameter(TypeModel model, HashSet<int>? visited = null)
    {
        if (model.Kind is not (0x13 or 0x1E)
            || model.GenericParameterIndex is not { } gpIndex
            || !_facts.GenericParameters.TryGetValue(gpIndex, out var gpInfo))
        {
            return false;
        }

        visited ??= [];
        if (!visited.Add(gpIndex))
        {
            return false;
        }

        if (_facts.TryGetGenericParameterFlags(gpInfo.IsMethod, gpInfo.OwnerIndex, gpInfo.Position, out var flags)
            && (flags & (int)GenericParameterConstraintFlags.ReferenceTypeConstraint) != 0)
        {
            return true;
        }

        var ownerConstraints = _facts.GenericConstraints(gpInfo.IsMethod, gpInfo.OwnerIndex);
        if (ownerConstraints is null)
        {
            return false;
        }

        ImmutableArray<int> constraintIndices = default;
        if (!ownerConstraints.TryGetValue(FactDb.PositionalParameterKey(gpInfo.Position), out constraintIndices)
            && !ownerConstraints.TryGetValue(gpInfo.Name, out constraintIndices))
        {
            return false;
        }

        foreach (var constraintIndex in constraintIndices)
        {
            if (!_facts.TypeModels.TryGetValue(constraintIndex, out var cModel))
            {
                continue;
            }

            var current = cModel.Value;
            for (var mod = 0; mod < 4 && current.Kind is 0x1F or 0x20 && current.ElementTypeIndex is { } next; mod++)
            {
                if (!_facts.TypeModels.TryGetValue(next, out var nextModel))
                {
                    break;
                }

                current = nextModel.Value;
            }

            if (current.Kind is 0x13 or 0x1E && IsReferenceConstrainedTypeParameter(current, visited))
            {
                return true;
            }

            if (current.Kind is (0x12 or 0x15)
                && (current.GenericDefinitionIndex ?? current.TypeDefinitionIndex) is { } defIdx
                && _facts.Types.TryGetValue(defIdx, out var defType)
                && defType.Value.IsInterfaceFlag != true
                && !IsValueType(defIdx)
                && !(defType.Value.Namespace == "System" && defType.Value.Name is "Object" or "ValueType" or "Enum"))
            {
                return true;
            }
        }

        return false;
    }

    private bool IsReferenceConstrainedInMethod(MethodKey method, string parameterName)
    {
        if (ResolveScopedParameter(new TypeKey(string.Empty, string.Empty, parameterName), method) is { HasReferenceTypeConstraint: true })
        {
            return true;
        }

        return ConstraintClassUncached(method, parameterName) is { } constraint
            && !(constraint.Namespace == "System" && constraint.Name is "Object" or "ValueType" or "Enum" && constraint.Arguments.IsDefaultOrEmpty);
    }

    /// <summary>types 表里这个类型（含泛型实参、元素类型，逐层）用到了类型参数 VAR / MVAR 或完全共享占位。</summary>
    private bool MentionsGenericOrFgsPlaceholder(int typeModelIndex, int depth)
    {
        if (depth > 8 || !_facts.TypeModels.TryGetValue(typeModelIndex, out var model))
        {
            return false;
        }

        return model.Value.Kind is 0x13 or 0x1E
            || IsFgsPlaceholderTypeIndex(typeModelIndex)
            || model.Value.ElementTypeIndex is { } element && MentionsGenericOrFgsPlaceholder(element, depth + 1)
            || !model.Value.GenericArgumentTypeIndices.IsDefaultOrEmpty
               && model.Value.GenericArgumentTypeIndices.Any(argument => MentionsGenericOrFgsPlaceholder(argument, depth + 1));
    }

    /// <inheritdoc cref="IInstanceFieldLookup.LayoutVariesWithGenericParameter"/>
    public bool? LayoutVariesWithGenericParameter(TypeKey type, TypeKey? contextDeclaringType = null) =>
        LayoutVariesWithGenericParameterCore(type, contextDeclaringType, depth: 0);

    private bool? LayoutVariesWithGenericParameterCore(TypeKey type, TypeKey? contextDeclaringType, int depth)
    {
        if (depth > 6)
        {
            return true;
        }

        if (ManagedArrayType.IsArray(type))
        {
            return false;
        }

        if (FullySharedGenericAbi.ContainsMarker(type.Name) || FullySharedGenericAbi.ContainsMarker(type.Namespace))
        {
            return true;
        }

        if (IsBareTypeParameter(type))
        {
            return SemanticMethodContext.Current is { } currentMethod
                && IsReferenceConstrainedInMethod(currentMethod, type.Name)
                    ? false
                    : true;
        }

        var definition = MatchUniqueType(type);
        if (definition is null
            && TypeDefinitionFor(type) is { } defIdx
            && _facts.Types.TryGetValue(defIdx, out var defFact))
        {
            definition = defFact.Value;
        }

        if (definition is null)
        {
            return null;
        }

        if (!IsValueType(definition.Index))
        {
            return false;
        }

        // 若结构体所有类型实参均为非开放具体类型，且自身不是嵌套在泛型外层内的开放类型，则布局确定。
        var hasOpenArg = !type.Arguments.IsDefaultOrEmpty
            && type.Arguments.Any(arg =>
                IsBareTypeParameter(arg)
                || FullySharedGenericAbi.IsFullySharedGenericType(arg)
                || arg.Arguments.Length > 0);
        if (!hasOpenArg && !TypeHasGenericParameters(definition.Index) && definition.DeclaringTypeIndex is null)
        {
            return false;
        }

        for (var index = definition.Fields.Start; index < definition.Fields.End; index++)
        {
            if (!_facts.Fields.TryGetValue(index, out var field)
                || field.Value.TypeIndex is not { } fieldType
                || !_facts.TypeModels.TryGetValue(fieldType, out var fieldModel))
            {
                return null;
            }

            if (IsStaticField(field.Value))
            {
                continue;
            }

            var effectiveFieldType = fieldType;
            var effectiveFieldModel = fieldModel.Value;
            for (var modDepth = 0; modDepth < 4 && effectiveFieldModel.Kind is 0x1F or 0x20 && effectiveFieldModel.ElementTypeIndex is { } nextElem; modDepth++)
            {
                if (!_facts.TypeModels.TryGetValue(nextElem, out var nextModel))
                {
                    break;
                }

                effectiveFieldType = nextElem;
                effectiveFieldModel = nextModel.Value;
            }

            if (effectiveFieldModel.ByRef || effectiveFieldModel.Kind is 0x0F or 0x10)
            {
                continue;
            }

            if (effectiveFieldModel.Kind is 0x13 or 0x1E)
            {
                if (IsReferenceConstrainedTypeParameter(effectiveFieldModel))
                {
                    continue;
                }

                if (effectiveFieldModel.Kind == 0x13
                    && !type.Arguments.IsDefaultOrEmpty
                    && TypeParameterPosition(effectiveFieldModel) is { } pos
                    && pos >= 0
                    && pos < type.Arguments.Length)
                {
                    var arg = type.Arguments[pos];
                    var argVaries = LayoutVariesWithGenericParameterCore(arg, contextDeclaringType, depth + 1)
                        ?? FullySharedGenericAbi.LayoutVariesWithShared(arg);
                    if (argVaries)
                    {
                        return true;
                    }

                    continue;
                }

                return true;
            }

            if (IsFgsPlaceholderTypeIndex(effectiveFieldType))
            {
                return true;
            }

            if ((effectiveFieldModel.GenericDefinitionIndex ?? effectiveFieldModel.TypeDefinitionIndex) is { } fieldDefIdx
                && IsValueType(fieldDefIdx))
            {
                if (ResolveType(effectiveFieldType) is TypeConstraint.ManagedValue { Type: var nestedVal })
                {
                    // 用外层的 type.Arguments 代换嵌套值类型实参里的开放位置形参。
                    var substituted = SubstituteTypeKeyArguments(nestedVal, type.Arguments);
                    var nestedVaries = LayoutVariesWithGenericParameterCore(substituted, contextDeclaringType, depth + 1)
                        ?? LayoutDependsOnGenericParameter(effectiveFieldType, depth + 1);
                    if (nestedVaries)
                    {
                        return true;
                    }
                }
                else if (LayoutDependsOnGenericParameter(effectiveFieldType, depth + 1))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private TypeKey SubstituteTypeKeyArguments(TypeKey target, ImmutableArray<TypeKey> outerArguments)
    {
        if (outerArguments.IsDefaultOrEmpty)
        {
            return target;
        }

        if (IsBareTypeParameter(target)
            && TypeParameterSlot(target) is { } slot
            && slot >= 0
            && slot < outerArguments.Length)
        {
            return outerArguments[slot];
        }

        if (target.Arguments.IsDefaultOrEmpty)
        {
            return target;
        }

        var changed = false;
        var builder = ImmutableArray.CreateBuilder<TypeKey>(target.Arguments.Length);
        foreach (var arg in target.Arguments)
        {
            var next = SubstituteTypeKeyArguments(arg, outerArguments);
            if (next != arg)
            {
                changed = true;
            }

            builder.Add(next);
        }

        return changed ? target with { GenericArguments = builder.MoveToImmutable() } : target;
    }

    private static Aapcs64Type AbiType(TypeConstraint type) => type switch
    {
        TypeConstraint.Float { Width: 32 } => Aapcs64Type.Float32,
        TypeConstraint.Float => Aapcs64Type.Float64,
        TypeConstraint.Integer integer when integer.Width <= 32 => Aapcs64Type.Int32,
        TypeConstraint.Integer => Aapcs64Type.Int64,
        TypeConstraint.ManagedValue
        {
            Type.Namespace: "System",
            Type.Name: "Single"
        } => Aapcs64Type.Float32,
        TypeConstraint.ManagedValue
        {
            Type.Namespace: "System",
            Type.Name: "Double"
        } => Aapcs64Type.Float64,
        TypeConstraint.ManagedValue
        {
            Type.Namespace: "System",
            Type.Name: "Boolean" or "Char" or "SByte" or "Byte" or "Int16" or "UInt16"
                or "Int32" or "UInt32"
        } => Aapcs64Type.Int32,
        TypeConstraint.ManagedValue
        {
            Type.Namespace: "System",
            Type.Name: "Int64" or "UInt64" or "IntPtr" or "UIntPtr"
        } => Aapcs64Type.Int64,
        _ => Aapcs64Type.Pointer
    };

    private readonly Dictionary<int, TypeKey?> _typeKeyForCache = [];

    /// <summary>
    /// 类型定义的键。嵌套类型（<c>List&lt;T&gt;.Enumerator</c>）的 metadata 命名空间是空的、短名又和
    /// <c>Dictionary&lt;K,V&gt;.Enumerator</c> / <c>HashSet&lt;T&gt;.Enumerator</c> 撞车，所以命名空间位写外层的全名
    /// （<c>System.Collections.Generic.List`1</c>）——与 script.json 把 <c>Inputs.PlayerActions</c> 拆成
    /// Namespace=Inputs 的写法一致，<see cref="MatchesOwner"/> 按 DeclaringTypeIndex 对得上。
    /// </summary>
    private TypeKey? TypeKeyFor(int? definitionIndex)
    {
        if (definitionIndex is not { } index)
        {
            return null;
        }

        if (_typeKeyForCache.TryGetValue(index, out var cached))
        {
            return cached;
        }

        _typeKeyForCache[index] = null;
        TypeKey? result = null;
        if (_facts.Types.TryGetValue(index, out var definition) && definition.CanRewrite)
        {
            var ns = definition.Value.Namespace;
            if (definition.Value.DeclaringTypeIndex is { } outer
                && outer != index
                && TypeKeyFor(outer) is { } parent)
            {
                ns = parent.FullName;
            }

            result = new TypeKey(definition.Value.AssemblyName, ns, definition.Value.Name);
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_TYPEKEY") == "1")
            {
                Console.Error.WriteLine(
                    $"[typekey] idx={index} ns='{definition.Value.Namespace}' name='{definition.Value.Name}'"
                    + $" outer={definition.Value.DeclaringTypeIndex?.ToString() ?? "-"}"
                    + $" inst={definition.Value.InstanceSize?.ToString() ?? "-"}"
                    + $" -> {result}");
            }
        }

        _typeKeyForCache[index] = result;
        return result;
    }

    /// <summary>
    /// 诊断：一个 <see cref="TypeKey"/> 在这张事实表里到底对应哪些类型定义、解析器各自
    /// 挑中了谁。只在 <c>IL2CPP_TRACE_TYPEKEY=1</c> 时被调用，用来判断「键撞车」是不是
    /// 字段/ABI 解析失败的根因，不参与正常路径。
    /// </summary>
    internal string DescribeKey(TypeKey key)
    {
        var types = TypesMatching(key, null);
        var builder = new System.Text.StringBuilder();
        builder.Append($"key={key} matches={types.Length} def={TypeDefinitionFor(key)?.ToString() ?? "-"}");
        foreach (var type in types.Take(4))
        {
            builder.Append(Describe(type));
        }

        var named = TypesNamedLike(key);
        builder.Append($" named={named.Length}");
        foreach (var type in named.Take(6))
        {
            builder.Append(Describe(type));
        }

        return builder.ToString();
    }

    private static string Describe(TypeDefinition type) =>
        $" | idx={type.Index} ns='{type.Namespace}' name='{type.Name}'"
        + $" outer={type.DeclaringTypeIndex?.ToString() ?? "-"}"
        + $" inst={type.InstanceSize?.ToString() ?? "-"}"
        + $" fields={type.Fields.Start}..{type.Fields.End}";

    private static TypeKey? ManagedTypeOf(TypeConstraint? type) => type switch
    {
        TypeConstraint.ManagedReference managed => managed.Type,
        TypeConstraint.ManagedByRef managed => managed.Type,
        TypeConstraint.ManagedValue managed => managed.Type,
        _ => null
    };

    private SsaValueId? FindInput(SsaMethod method, string variable)
    {
        if (!_inputValues.TryGetValue(method, out var inputs))
        {
            inputs = new Dictionary<string, SsaValueId?>(StringComparer.Ordinal);
            foreach (var value in method.Values.Values)
            {
                if (value.Version != 0)
                {
                    continue;
                }

                inputs[value.Variable] = inputs.ContainsKey(value.Variable)
                    ? null
                    : value.Id;
            }

            _inputValues[method] = inputs;
        }

        return inputs.TryGetValue(variable, out var found) ? found : null;
    }

    /// <summary>
    /// <c>fieldRefs[index]</c> 的 RVA 初值。长度必须正好是 <paramref name="byteCount"/>。
    /// </summary>
    public bool TryGet(int fieldRefIndex, int byteCount, out ReadOnlyMemory<byte> bytes)
    {
        bytes = default;
        return _fieldRva is not null
            && _fieldRva.TryRef(fieldRefIndex, out var typeIndex, out var fieldIndex)
            && GlobalFieldIndex(typeIndex, fieldIndex) is { } global
            && _fieldRva.TrySlice(global, byteCount, out bytes);
    }

    private MetadataUsageBinding FieldRefUsage(uint index, string kind)
    {
        var name = $"{kind}[{index}]";
        if (index > int.MaxValue
            || FieldKeyFor(checked((int)index)) is not { } field)
        {
            return new MetadataUsageBinding(SemanticUsageKind.Field, name);
        }

        return new MetadataUsageBinding(SemanticUsageKind.Field, name, Field: field);
    }

    private FieldKey? FieldKeyFor(int fieldRefIndex)
    {
        if (_fieldRva is null
            || !_fieldRva.TryRef(fieldRefIndex, out var typeIndex, out var fieldIndex)
            || GlobalFieldIndex(typeIndex, fieldIndex) is not { } global
            || !_facts.Fields.TryGetValue(global, out var field)
            || !field.CanRewrite
            || TypeKeyFor(field.Value.DeclaringTypeIndex) is not { } owner)
        {
            return null;
        }

        return new FieldKey(owner, field.Value.Name, field.Value.Token);
    }

    private int? GlobalFieldIndex(int typeIndex, int fieldIndex)
    {
        if (!_facts.TypeModels.TryGetValue(typeIndex, out var model) || !model.CanRewrite)
        {
            return null;
        }

        var definition = model.Value.TypeDefinitionIndex ?? model.Value.GenericDefinitionIndex;
        if (definition is null
            || !_facts.Types.TryGetValue(definition.Value, out var type)
            || !type.CanRewrite
            || fieldIndex < 0
            || fieldIndex >= type.Value.Fields.Count)
        {
            return null;
        }

        return type.Value.Fields.Start + fieldIndex;
    }

    // 每种 usage kind 的 index 属于各自的表，互相不能混用：TypeInfo/Type 是 Il2CppType 表
    // 下标，GenericMethod 是 methodSpec 下标。Field 与 FieldRva（2021.2 起）的 index
    // 都是 fieldRefs 下标。解不出类型和字段时仍留 fieldRef[n]，不拿别的表去凑。
    private MetadataUsageBinding CreateUsageBinding(MetadataUsage usage) =>
        usage.Kind switch
        {
            NativeMetadataUsageKind.TypeInfo or NativeMetadataUsageKind.Type =>
                TypeUsage(usage.Index, handle: usage.Kind == NativeMetadataUsageKind.Type),
            NativeMetadataUsageKind.Method => MethodUsage(usage.Index),
            NativeMetadataUsageKind.GenericMethod => GenericMethodUsage(usage.Index),
            NativeMetadataUsageKind.Field => FieldRefUsage(usage.Index, "fieldRef"),
            NativeMetadataUsageKind.FieldData => FieldRefUsage(usage.Index, "fieldData"),
            NativeMetadataUsageKind.String =>
                new MetadataUsageBinding(
                    SemanticUsageKind.StringLiteral,
                    $"string[{usage.Index}]"),
            _ => new MetadataUsageBinding(SemanticUsageKind.Unknown, $"usage[{usage.Index}]")
        };

    /// <param name="handle">Il2CppType* 槽（ldtoken 的类型句柄），不是 klass 槽。</param>
    private MetadataUsageBinding TypeUsage(uint index, bool handle)
    {
        if (index > int.MaxValue)
        {
            return new MetadataUsageBinding(SemanticUsageKind.Type, $"il2cppType[{index}]");
        }

        var signedIndex = (int)index;
        // 先按定义类型认；认不出就走完整的类型解析。
        //
        // 数组、基元这些在 Il2CppType 里没有 typeDefinitionIndex——数组的定义挂在
        // elementType 上，基元根本没有定义项。只查定义索引的话，`new ObscuredInt[3]`
        // 里那个 TypeInfo 槽只能留成 il2cppType[8567]，读的人看不出在建什么。
        // kind 编码是 ECMA-335 的 ELEMENT_TYPE_*，各 Unity 版本、各 metadata 版本都一样。
        var key = TypeKeyForTypeIndex(signedIndex)
            ?? ManagedArrayType.KeyOf(ResolveType(signedIndex));
        if (key is not { } found)
        {
            return new MetadataUsageBinding(SemanticUsageKind.Type, $"il2cppType[{index}]");
        }

        // 句柄指向泛型定义本身（CLASS / VALUETYPE 种类；封闭的 List<int> 是 GENERICINST，实参解不出来时也退成同一个裸定义）：
        // 那是 typeof(List<>)。名字接上空实参表（TypeofName），发射成 typeof(List<>)，不按 arity 补 object 写成另一个（封闭的）
        // 类型 List<object>——g3 TinyJson 的 type.GetGenericTypeDefinition() == typeof(List<object>) 恒假。
        var name = found.ToString();
        if (handle
            && !found.IsConstructed
            && !found.Namespace.Contains('`', StringComparison.Ordinal)
            && GenericArity(found.Name) is > 0 and var arity
            && _facts.TypeModels.TryGetValue(signedIndex, out var model)
            && model.Value.Kind is 0x11 or 0x12)
        {
            name = TypeofName.Open(name, arity);
        }

        return new MetadataUsageBinding(SemanticUsageKind.Type, name, Type: found);
    }

    /// <summary>
    /// kind 6 的 index 是 methodSpec 下标；经 <c>Il2CppMethodSpec.methodDefinitionIndex</c>
    /// 才能落到 methodDef。class_inst 解得出来就把声明类型写成膨胀后的
    /// <c>StaticInstance&lt;GameManager&gt;</c>；method_inst 解得出来就把
    /// <c>GetComponent&lt;T&gt;</c> 的 T 挂到 <see cref="MethodKey.GenericArguments"/>。
    /// </summary>
    /// <param name="context">
    /// 这枚 MethodSpec 是从哪个实例的 RGCTX 表里读出来的。表按泛型定义记，实参里是定义自己的 T；运行时按实例的泛型上下文膨胀
    /// （<c>GenericMetadata::InflateRGCTX</c>），这里同样按位置代换。没有上下文（metadata usage 槽）时实参都是闭合的，照原样解析。
    /// </param>
    private MetadataUsageBinding GenericMethodUsage(uint index, MethodKey? context = null)
    {
        if (index > int.MaxValue
            || !_facts.MethodSpecs.TryGetValue((int)index, out var spec)
            || spec.Value.MethodDefinitionIndex < 0)
        {
            return new MetadataUsageBinding(
                SemanticUsageKind.Method,
                $"methodSpec[{index}]");
        }

        var definition = MethodUsage((uint)spec.Value.MethodDefinitionIndex);
        if (definition.Method is null)
        {
            return definition with { DisplayName = $"methodSpec[{index}]" };
        }

        var method = definition.Method.Value;
        TypeKey? inflatedDeclaring = null;
        if (spec.Value.ClassInstIndex >= 0
            && _facts.GenericInsts.TryGetValue(spec.Value.ClassInstIndex, out var classInst)
            && TryInstArguments(classInst.Value, spec.Evidence, context, out var classArguments))
        {
            inflatedDeclaring = method.DeclaringType with
            {
                GenericArguments = classArguments
            };
            method = method with { DeclaringType = inflatedDeclaring.Value };
        }

        if (spec.Value.MethodInstIndex >= 0
            && _facts.GenericInsts.TryGetValue(spec.Value.MethodInstIndex, out var methodInst)
            && TryInstArguments(methodInst.Value, spec.Evidence, context, out var methodArguments))
        {
            method = method with { GenericArguments = methodArguments };
        }

        if (TraceRgctx && context is { } traced)
        {
            string Show(int instIndex) => instIndex < 0
                ? "无"
                : _facts.GenericInsts.TryGetValue(instIndex, out var shown)
                    ? string.Join(" | ", shown.Value.TypeIndices.Select(typeIndex =>
                        $"#{typeIndex}:{(_facts.TypeModels.TryGetValue(typeIndex, out var shownModel) ? $"kind=0x{shownModel.Value.Kind:X}" : "?")}→{SubstitutedKey(typeIndex, traced.DeclaringType.Arguments, spec.Evidence, 0, traced.Arguments)?.ToString() ?? "换不出"}"))
                    : "表里没有";
            Console.Error.WriteLine($"[runtime] methodSpec[{index}] {method.DeclaringType}::{method.Name} 上下文 {traced} 类实参 [{Show(spec.Value.ClassInstIndex)}] 方法实参 [{Show(spec.Value.MethodInstIndex)}]");
        }

        if (inflatedDeclaring is null && !method.IsConstructed)
        {
            return definition;
        }

        return definition with
        {
            Method = method,
            Type = inflatedDeclaring
        };
    }

    private MetadataUsageBinding MethodUsage(uint index)
    {
        if (index > int.MaxValue
            || !_facts.Methods.TryGetValue((int)index, out var method)
            || TypeKeyFor(method.Value.DeclaringTypeIndex) is not { } owner)
        {
            return new MetadataUsageBinding(SemanticUsageKind.Method, $"method[{index}]");
        }

        // arity 要带上：usage 名里那个 `N 是下游判断「这是不是泛型方法」的唯一依据，
        // 缺了它泛型方法会被当成非泛型发射，方法组和调用两头都编不过。
        var key = new MethodKey(
            owner,
            method.Value.Name,
            GenericArity: method.Value.GenericArity);
        // usage 指的就是这一个方法定义：token 挂在键上，按键查签名（返回 / 形参类型）时才能在同名重载里
        // （GetComponentsInChildren<T>() / (bool) / (List<T>)…）定到它。显示名照旧不带 token，下游按名字解析 usage。
        return new MetadataUsageBinding(
            SemanticUsageKind.Method,
            key.ToString(),
            Method: key with { Token = method.Value.Token });
    }

    private TypeKey? TypeKeyForTypeIndex(int typeIndex) =>
        _facts.TypeModels.TryGetValue(typeIndex, out var model)
            ? InstantiatedTypeKey(model.Value, model.Evidence)
            : null;

    /// <summary>
    /// GENERICINST 要带上 types 表里已经对上的实参。对不齐就退回裸定义
    /// （<c>List`1</c>），不半套实例化。
    /// </summary>
    private TypeKey? InstantiatedTypeKey(
        TypeModel model,
        EvidenceSet evidence,
        int depth = 0)
    {
        if (model.Kind is 0x13 or 0x1E)
        {
            return TypeParameterKey(model);
        }

        var definition = TypeKeyFor(model.TypeDefinitionIndex ?? model.GenericDefinitionIndex);
        if (definition is null
            || model.Kind != 0x15
            || model.GenericArgumentTypeIndices.IsDefaultOrEmpty
            || depth >= 8)
        {
            if (model.Kind == 0x15 && Environment.GetEnvironmentVariable("IL2CPP_TRACE_TYPEKEY") == "1")
            {
                Console.Error.WriteLine(
                    $"[typekey] GENERICINST {definition?.ToString() ?? "-"} 没有实参：args={(model.GenericArgumentTypeIndices.IsDefault ? "default" : model.GenericArgumentTypeIndices.Length.ToString())} depth={depth}");
            }

            return definition;
        }

        var arguments = ImmutableArray.CreateBuilder<TypeKey>(
            model.GenericArgumentTypeIndices.Length);
        foreach (var index in model.GenericArgumentTypeIndices)
        {
            if (ManagedArrayType.KeyOf(ResolveType(index, evidence, depth + 1)) is not { } argument)
            {
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_TYPEKEY") == "1")
                {
                    var argumentModel = _facts.TypeModels.TryGetValue(index, out var fact) ? fact.Value : null;
                    Console.Error.WriteLine(
                        $"[typekey] {definition} 实参 {index} 解不出：kind=0x{argumentModel?.Kind:X2} def={argumentModel?.TypeDefinitionIndex?.ToString() ?? "-"}"
                        + $" resolved={ResolveType(index, evidence, depth + 1).GetType().Name}");
                }

                return definition;
            }

            arguments.Add(argument);
        }

        return definition.Value with { GenericArguments = arguments.ToImmutable() };
    }

    /// <summary>
    /// VAR/MVAR 在 types 表里没有 typeDef。
    /// 单层泛型（仅类泛型 <c>C&lt;T&gt;</c> 或非泛型类上的泛型方法 <c>M&lt;T&gt;</c>）写成 <c>T</c>/<c>T1</c>… 与源码习惯一致；
    /// 双重泛型 <c>C&lt;T&gt;.M&lt;U&gt;</c> 中方法级 <c>MVAR</c>（<c>0x1E</c>）使用独立的 <c>TM</c>/<c>TM1</c>… 命名空间，
    /// 彻底避免类形参 <c>VAR 0</c> 与方法形参 <c>MVAR 0</c> 撞名为同一个 <c>"T"</c>。
    /// </summary>
    private TypeKey TypeParameterKey(TypeModel model)
    {
        var isDoubleGenericMVar = model.Kind == 0x1E && IsDoubleGenericMethodParameter(model);
        var prefix = isDoubleGenericMVar ? "TM" : "T";
        if (TypeParameterPosition(model) is { } position)
        {
            return new(string.Empty, string.Empty, position == 0 ? prefix : $"{prefix}{position}");
        }

        var global = model.GenericParameterIndex ?? 0;
        return new(string.Empty, string.Empty, $"{prefix}{global}");
    }

    private bool IsDoubleGenericMethodParameter(TypeModel model)
    {
        if (model.GenericParameterIndex is { } global
            && _facts.GenericParameters.TryGetValue(global, out var info)
            && info.IsMethod
            && _facts.Methods.TryGetValue(info.OwnerIndex, out var ownerMethod))
        {
            return TypeHasGenericParameters(ownerMethod.Value.DeclaringTypeIndex);
        }

        if (SemanticMethodContext.Current is { } current)
        {
            if (current.DeclaringType.Arity > 0
                || current.DeclaringType.IsConstructed
                || PrintedGenericTypeKeys.TryParse(current.DeclaringType, out _))
            {
                return true;
            }

            if ((MatchUniqueType(current.DeclaringType with { GenericArguments = [] }) ?? MatchUniqueType(current.DeclaringType)) is { } owner
                && TypeHasGenericParameters(owner.Index))
            {
                return true;
            }
        }

        return false;
    }

    private bool TypeHasGenericParameters(int typeIndex)
    {
        if (_facts.HasTypeGenericParameters(typeIndex))
        {
            return true;
        }

        for (int? cur = typeIndex, depth = 0; cur is { } idx && depth < 8; depth++)
        {
            if (_facts.HasTypeGenericParameters(idx))
            {
                return true;
            }

            if (!_facts.Types.TryGetValue(idx, out var fact))
            {
                break;
            }

            if (fact.Value.Name.Contains('`', StringComparison.Ordinal))
            {
                return true;
            }

            cur = fact.Value.DeclaringTypeIndex;
        }

        return false;
    }

    /// <summary>
    /// VAR 的 <c>genericParameterIndex</c> 是 genericParameters 表全局下标。
    /// 落到 GENERICINST 实参要用 <c>Il2CppGenericParameter.num</c>（容器内第几个 T）。
    /// 单测里直接写 0/1/2 这种小槽位，没有 positions 表也对得上。
    /// </summary>
    private int? TypeParameterPosition(TypeModel model)
    {
        if (model.GenericParameterIndex is not { } global)
        {
            return 0;
        }

        if (_facts.GenericParameterPositions.TryGetValue(global, out var position))
        {
            return position;
        }

        return global < 16 ? global : null;
    }

    private Dictionary<(int Type, string Field), MethodKey> BuildInlinedGetters()
    {
        var map = new Dictionary<(int Type, string Field), MethodKey>();
        foreach (var type in _facts.Types.Values.Where(fact => fact.CanRewrite).Select(fact => fact.Value))
        {
            var fields = new List<FieldDefinition>();
            for (var index = type.Fields.Start; index < type.Fields.End; index++)
            {
                if (_facts.Fields.TryGetValue(index, out var field)
                    && !IsStaticField(field.Value)
                    && !field.Value.Name.Contains("k__BackingField", StringComparison.Ordinal))
                {
                    fields.Add(field.Value);
                }
            }

            if (fields.Count == 0)
            {
                continue;
            }

            var claimed = new Dictionary<string, MethodKey>(StringComparer.Ordinal);
            var ambiguous = new HashSet<string>(StringComparer.Ordinal);
            for (var index = type.Methods.Start; index < type.Methods.End; index++)
            {
                if (!_facts.Methods.TryGetValue(index, out var method)
                    || method.Value.IsStatic == true
                    || method.Value.Parameters.Count != 0
                    || GetterStem(method.Value.Name) is not { } stem)
                {
                    continue;
                }

                var typed = fields
                    .Where(field => SameFieldReturnType(field, method.Value))
                    .ToArray();
                var named = typed
                    .Where(field => GetterNameMatches(stem, field.Name))
                    .ToArray();
                var chosen = named.Length == 1
                    ? named[0]
                    : typed.Length == 1
                        ? typed[0]
                        : null;
                if (chosen is null || IsPublicField(chosen))
                {
                    continue;
                }

                var key = new MethodKey(
                    DeclaringTypeKey(type),
                    method.Value.Name,
                    method.Value.Token);
                if (claimed.TryGetValue(chosen.Name, out var existing)
                    && !existing.Equals(key))
                {
                    ambiguous.Add(chosen.Name);
                    continue;
                }

                claimed[chosen.Name] = key;
            }

            foreach (var (field, getter) in claimed)
            {
                if (!ambiguous.Contains(field))
                {
                    map[(type.Index, field)] = getter;
                }
            }
        }

        return map;
    }

    private Dictionary<(int Type, string Field), MethodKey> BuildInlinedSetters()
    {
        var map = new Dictionary<(int Type, string Field), MethodKey>();
        foreach (var type in _facts.Types.Values.Where(fact => fact.CanRewrite).Select(fact => fact.Value))
        {
            var fields = new List<FieldDefinition>();
            for (var index = type.Fields.Start; index < type.Fields.End; index++)
            {
                if (_facts.Fields.TryGetValue(index, out var field)
                    && !IsStaticField(field.Value)
                    && !field.Value.Name.Contains("k__BackingField", StringComparison.Ordinal))
                {
                    fields.Add(field.Value);
                }
            }

            if (fields.Count == 0)
            {
                continue;
            }

            var claimed = new Dictionary<string, MethodKey>(StringComparer.Ordinal);
            var ambiguous = new HashSet<string>(StringComparer.Ordinal);
            for (var index = type.Methods.Start; index < type.Methods.End; index++)
            {
                if (!_facts.Methods.TryGetValue(index, out var method)
                    || method.Value.IsStatic == true
                    || method.Value.Parameters.Count != 1
                    || !IsVoidMethod(method.Value)
                    || SetterStem(method.Value.Name) is not { } stem)
                {
                    continue;
                }

                var typed = fields
                    .Where(field => SameFieldParameterType(field, method.Value))
                    .ToArray();
                var named = typed
                    .Where(field => GetterNameMatches(stem, field.Name))
                    .ToArray();
                var chosen = named.Length == 1
                    ? named[0]
                    : typed.Length == 1
                        ? typed[0]
                        : null;
                if (chosen is null || IsPublicField(chosen))
                {
                    continue;
                }

                var key = new MethodKey(
                    DeclaringTypeKey(type),
                    method.Value.Name,
                    method.Value.Token);
                if (claimed.TryGetValue(chosen.Name, out var existing)
                    && !existing.Equals(key))
                {
                    ambiguous.Add(chosen.Name);
                    continue;
                }

                claimed[chosen.Name] = key;
            }

            foreach (var (field, setter) in claimed)
            {
                if (!ambiguous.Contains(field))
                {
                    map[(type.Index, field)] = setter;
                }
            }
        }

        return map;
    }

    private bool SameFieldReturnType(FieldDefinition field, MethodDefinition method) =>
        SameTypeIndex(field.TypeIndex, method.ReturnTypeIndex);

    private bool SameFieldParameterType(FieldDefinition field, MethodDefinition method) =>
        method.ParameterTypeIndices is { Length: 1 } types
        && SameTypeIndex(field.TypeIndex, types[0]);

    private bool SameTypeIndex(int? left, int? right)
    {
        if (left is { } fieldType && right is { } other && fieldType == other)
        {
            return true;
        }

        if (left is not { } first || right is not { } second)
        {
            return false;
        }

        var leftType = ResolveType(first);
        var rightType = ResolveType(second);
        if (TypeConstraintShape.Same(leftType, rightType)
            && leftType is not TypeConstraint.Unknown)
        {
            return true;
        }

        // CLI：System.Boolean 和 ELEMENT_TYPE_BOOLEAN（宽 1 的无符号整数）是同一种。
        return IsBooleanLike(leftType) && IsBooleanLike(rightType);
    }

    private static bool IsBooleanLike(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: 1 }
        || type is TypeConstraint.ManagedValue { Type.Name: "Boolean", Type.Namespace: "System" }
        || type is TypeConstraint.Enum { Type.Name: "Boolean", Type.Namespace: "System" };

    private bool IsVoidMethod(MethodDefinition method) =>
        method.ReturnTypeIndex is { } index
        && ResolveType(index) is TypeConstraint.ManagedValue { Type.Name: "Void" };

    private static string? GetterStem(string name)
    {
        if (name.StartsWith("get_", StringComparison.Ordinal) && name.Length > 4)
        {
            return name[4..];
        }

        if (name.Length > 3
            && name.StartsWith("Get", StringComparison.Ordinal)
            && char.IsUpper(name[3]))
        {
            return name[3..];
        }

        // IsEnabled / IsActive：C# 里常见的布尔查询，il2cpp 会内联成读 _isEnabled。
        return name.Length > 2
            && name.StartsWith("Is", StringComparison.Ordinal)
            && char.IsUpper(name[2])
                ? name
                : null;
    }

    private static string? SetterStem(string name)
    {
        if (name.StartsWith("set_", StringComparison.Ordinal) && name.Length > 4)
        {
            return name[4..];
        }

        return name.Length > 3
            && name.StartsWith("Set", StringComparison.Ordinal)
            && char.IsUpper(name[3])
                ? name[3..]
                : null;
    }

    private static bool GetterNameMatches(string stem, string field)
    {
        if (field.Equals(stem, StringComparison.OrdinalIgnoreCase)
            || field.Equals("_" + stem, StringComparison.OrdinalIgnoreCase))
        {
            return true;
        }

        // BCL 集合：get_Count 内联成读 _size / _count，不是 _Count。
        if (stem.Equals("Count", StringComparison.Ordinal)
            && field is "_size" or "_count")
        {
            return true;
        }

        if (field.Length > stem.Length
            && field.EndsWith(stem, StringComparison.OrdinalIgnoreCase))
        {
            return true;
        }

        var camel = char.ToLowerInvariant(stem[0]) + stem[1..];
        return field.Equals("_" + camel, StringComparison.Ordinal)
            || field.EndsWith(camel, StringComparison.Ordinal);
    }

    private static TypeConstraint.Unknown Unknown(EvidenceSet? evidence) =>
        new(evidence ?? EvidenceSet.Empty);

    private static ProvenFact<ulong> Fact(ulong value, EvidenceSet evidence) =>
        new(value, evidence.Confidence, evidence);

    private static bool TryAttributeInt(
        SsaOperation operation,
        string key,
        out int value)
    {
        value = 0;
        return operation.Attributes?.TryGetValue(key, out var text) == true
            && int.TryParse(
                text,
                NumberStyles.Integer,
                CultureInfo.InvariantCulture,
                out value);
    }

    private static bool TryAttributeAddress(
        SsaOperation operation,
        string key,
        out ulong value)
    {
        value = 0;
        if (operation.Attributes?.TryGetValue(key, out var text) != true)
        {
            return false;
        }

        var normalized = text.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            ? text[2..]
            : text;
        return ulong.TryParse(
            normalized,
            NumberStyles.AllowHexSpecifier,
            CultureInfo.InvariantCulture,
            out value);
    }

    private static EvidenceConfidence Min(
        EvidenceConfidence left,
        EvidenceConfidence right) =>
        left <= right ? left : right;
}
