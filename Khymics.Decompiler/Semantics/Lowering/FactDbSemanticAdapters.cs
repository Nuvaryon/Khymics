using System.Collections.Concurrent;
using System.Collections.Immutable;
using System.Globalization;
using System.Runtime.CompilerServices;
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
    IParameterSlotLookup,
    IMethodReturnTypeLookup,
    IFieldInitializerData,
    IEmptyMethodLookup,
    IRuntimeDelegateLookup,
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
    private readonly PerMethodCache<SsaMethod, ConcurrentDictionary<(SsaOperation Operation, int Depth), ProvenFact<FieldOffsetBinding>?>> _resolvedFields = new();

    private sealed class SsaOperationDepthComparer : IEqualityComparer<(SsaOperation Operation, int Depth)>
    {
        public static readonly SsaOperationDepthComparer Instance = new();

        public bool Equals((SsaOperation Operation, int Depth) x, (SsaOperation Operation, int Depth) y) =>
            ReferenceEquals(x.Operation, y.Operation) && x.Depth == y.Depth;

        public int GetHashCode((SsaOperation Operation, int Depth) obj) =>
            HashCode.Combine(System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(obj.Operation), obj.Depth);
    }

    private readonly PerMethodCache<SsaMethod, ConcurrentDictionary<(SsaValueId Value, int Depth), TypeKey?>> _loadedFieldTypes = new();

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
    private static readonly ConcurrentDictionary<string, long> ResolutionCensus = new(StringComparer.Ordinal);
    private static long _resolutionCensusCalls;

    private static void CensusBump(string cause)
    {
        if (Environment.GetEnvironmentVariable("IL2CPP_RESOLUTION_CENSUS") != "1")
        {
            return;
        }

        ResolutionCensus.AddOrUpdate(cause, 1, static (_, count) => count + 1);
        if (Interlocked.Increment(ref _resolutionCensusCalls) % 5000 == 0)
        {
            Console.Error.WriteLine(
                "[census] "
                + string.Join(
                    "  ",
                    ResolutionCensus.ToArray().OrderByDescending(pair => pair.Value).Select(pair => $"{pair.Key}={pair.Value}")));
            Console.Error.Flush();
        }
    }

    private readonly PerMethodCache<SsaMethod, SsaValueId?> _runtimeMethodValues = new();
    private readonly PerMethodCache<SsaMethod, int?> _selfTypes = new();
    private readonly PerMethodCache<SsaMethod, Dictionary<SsaValueId, SsaOperation>> _definitions = new();
    private readonly ConcurrentDictionary<TypeKey, ImmutableArray<TypeKey>> _typeChains = new();
    private readonly ConcurrentDictionary<int, ImmutableArray<int>> _typeChainIndices = new();
    // 按偏移的实例字段候选与它按声明类型的分组：每次字段解析都要，候选表本身只由元数据决定。
    // 不缓存时一次解析要把全程序同偏移的几千个字段筛两遍（2170 个内联 List.Add 的方法因此超过单方法预算）。
    private readonly ConcurrentDictionary<long, ProvenFact<FieldDefinition>[]> _instanceFieldsAt = new();
    private readonly ConcurrentDictionary<ProvenFact<FieldDefinition>[], ILookup<int, ProvenFact<FieldDefinition>>> _fieldsByDeclaringType =
        new(ReferenceEqualityComparer.Instance);
    private readonly ConcurrentDictionary<ProvenFact<FieldDefinition>[], ConcurrentDictionary<TypeKey, ProvenFact<FieldDefinition>[]>> _fieldsByUnresolvedType =
        new(ReferenceEqualityComparer.Instance);
    private sealed record TypeDefinitionsSnapshot(int Version, IReadOnlyDictionary<string, int> Map, IReadOnlySet<string> Ambiguous);
    private sealed record MethodsByAddressBundle(
        int Version,
        IReadOnlyDictionary<ulong, ProvenFact<MethodDefinition>> Unique,
        IReadOnlyDictionary<ulong, ProvenFact<MethodDefinition>[]> Multi,
        IReadOnlyDictionary<ulong, ProvenFact<MethodDefinition>[]> All);
    private sealed record MethodsByTokenAndImageSnapshot(
        int Version,
        IReadOnlyDictionary<(string Image, uint Token), ProvenFact<MethodDefinition>> Map);
    private sealed record InstanceFieldsByOffsetSnapshot(
        int Version,
        int PointerSize,
        IReadOnlyDictionary<long, ProvenFact<FieldDefinition>[]> Map);
    private sealed record InlinedAccessorMapSnapshot(
        int TypesCount,
        int FieldsCount,
        int MethodsCount,
        IReadOnlyDictionary<(int Type, string Field), MethodKey> Map);

    private sealed class SharedFactDbIndexes
    {
        public TypeStemIndex? TypeStems;
        public FieldsByTypeIndex? FieldsByType;
        public TypeDefinitionsSnapshot? TypeDefinitions;
        public TypesMatchingSnapshot? TypesMatching;
        public MethodsByAddressBundle? MethodsByAddress;
        public MethodsByTokenAndImageSnapshot? MethodsByTokenAndImage;
        public MethodIdentitySnapshot? MethodIdentity;
        public InstanceFieldsByOffsetSnapshot? InstanceFields;
        public InlinedAccessorMapSnapshot? InlinedGetters;
        public InlinedAccessorMapSnapshot? InlinedSetters;
    }

    private static readonly ConditionalWeakTable<FactDb, SharedFactDbIndexes> s_sharedFactDbIndexes = new();

    private SharedFactDbIndexes SharedIndexes() => s_sharedFactDbIndexes.GetOrCreateValue(_facts);

    /// <summary>在并行导出启动前一次性预热跨工作线程共享的只读元数据索引，避免各工作线程在首个方法的单方法时间预算内并发重复建表。</summary>
    internal void WarmupSharedIndexes()
    {
        _ = CurrentTypeStemIndex();
        _ = CurrentFieldsByTypeIndex();
        _ = GetTypeDefinitionsSnapshot();
        _ = CurrentTypesMatchingSnapshot();
        _ = CurrentMethodsByAddressBundle();
        _ = MethodsByTokenAndImage();
        _ = MethodIdentityIndex();
        _ = CurrentInstanceFieldsByOffset();
        _ = CurrentInlinedGetters();
        _ = CurrentInlinedSetters();
    }

    private readonly Func<ulong, IReadOnlyList<(string Image, uint Token)>?>? _scriptTargets;

    /// <summary>入口地址 → 那份代码是哪个泛型实例（类 / 方法实参的 Il2CppType 下标）；不是泛型实例、或同址几个实例说法不一时为空。</summary>
    private readonly Func<ulong, (ImmutableArray<int> Class, ImmutableArray<int> Method)?>? _instanceArguments;
    private readonly TargetAbiDescriptor _abiDescriptor;
    private readonly TargetAbiDescriptor? _explicitAbiDescriptor;
    private readonly IAbiClassifier _abiClassifier;
    private readonly IInstructionDecoder? _instructionDecoder;
    private readonly IAbiValueTypeLayout _abiValueLayout;
    private string? _coreLibAssemblyName;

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
        Func<ulong, (ImmutableArray<int> Class, ImmutableArray<int> Method)?>? instanceArguments = null,
        TargetAbiDescriptor? abiDescriptor = null,
        IAbiClassifier? abiClassifier = null,
        IInstructionDecoder? instructionDecoder = null)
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
        _explicitAbiDescriptor = abiDescriptor;
        _abiDescriptor = abiDescriptor
            ?? TargetAbiDescriptor.For(runtimeLayout?.PointerSize == 4 ? TargetAbi.Aapcs32 : TargetAbi.Aapcs64);
        _abiClassifier = abiClassifier
            ?? CreateDefaultAbiClassifier(_abiDescriptor);
        _instructionDecoder = instructionDecoder;
        _abiValueLayout = ValueTypeAbiLayout.For(_abiDescriptor.Abi);
    }

    private static IAbiClassifier CreateDefaultAbiClassifier(TargetAbiDescriptor descriptor)
    {
        if (descriptor.Architecture == TargetArchitecture.Arm64)
        {
            return Aapcs64Abi.Instance;
        }

        using var backend = MachineAnalysisBackendRegistry.TryCreate(descriptor.Architecture, descriptor.Abi);
        return backend?.GetAbiClassifier(descriptor.Abi) ?? Aapcs64Abi.Instance;
    }

    private int TargetPointerSize =>
        checked((int)(_runtimeLayout?.PointerSize ?? _abiDescriptor.PointerSize));

    private int TargetPointerBits => TargetPointerSize * 8;

    public TargetAbiDescriptor AbiDescriptor => _abiDescriptor;

    int IAbiLayoutClassifier.PointerSize => TargetPointerSize;

    IAbiClassifier? IAbiLayoutClassifier.AbiClassifier => _abiClassifier;

    internal string CoreLibAssemblyName()
    {
        if (_coreLibAssemblyName is { } cached)
        {
            return cached;
        }

        string? found = null;
        foreach (var fact in _facts.Types.Values)
        {
            if (TypeKey.IsCoreLibAssembly(fact.Value.AssemblyName))
            {
                if (fact.Value.Namespace == "System" && fact.Value.Name == "Object")
                {
                    found = fact.Value.AssemblyName;
                    break;
                }

                found ??= fact.Value.AssemblyName;
            }
        }

        found ??= "System.Private.CoreLib";
        return Interlocked.CompareExchange(ref _coreLibAssemblyName, found, null) ?? found;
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
        if (LooksGeneric(field.DeclaringType))
        {
            return InstanceFieldOffset(field.DeclaringType, field);
        }

        return InstanceFieldOffsetCore(field);
    }

    private long? InstanceFieldOffsetCore(FieldKey field)
    {
        if (MatchUniqueType(field.DeclaringType) is not { } declaring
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
            if ((GenericClassLayout(owner, allowOpenTypeParameterAsReference: true)
                    ?? GenericValueLayout(owner, allowOpenTypeParameterAsReference: true)) is { } layout)
            {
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

            if (IsValueType(owner, contextDeclaringType) is true
                && CompleteUnboxedInstanceFields(owner, contextDeclaringType) is { } unboxed)
            {
                long? found = null;
                foreach (var (offset, binding) in unboxed)
                {
                    if (!(field.Token is { } token
                            ? binding.Key.Token == token
                            : string.Equals(binding.Key.Name, field.Name, StringComparison.Ordinal)))
                    {
                        continue;
                    }

                    if (found is not null)
                    {
                        return null;
                    }

                    found = offset;
                }

                return found;
            }

            return null;
        }

        return InstanceFieldOffsetCore(field);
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

    public bool? IsAbstractType(TypeKey type, TypeKey? contextDeclaringType = null) =>
        MatchUniqueType(type)?.IsAbstract;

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

    bool IRuntimeDelegateLookup.IsRuntimeDelegateMethod(MethodKey method)
    {
        if (method is not { Name: ".ctor" or "BeginInvoke" or "EndInvoke", Token: not null, GenericArity: 0 }
            || IsDelegate(method.DeclaringType) != true
            || FindMethod(method) is not { CanRewrite: true, Value: var definition }
            || definition is not { ImplementationFlags: { } flags, IsStatic: false, GenericArity: 0 }
            || definition.ParameterTypeIndices.IsDefault
            || definition.Token != method.Token || definition.Name != method.Name
            || ((System.Reflection.MethodImplAttributes)flags & System.Reflection.MethodImplAttributes.CodeTypeMask)
                != System.Reflection.MethodImplAttributes.Runtime)
        {
            return false;
        }

        if (method.Name == "BeginInvoke")
        {
            if (definition.ParameterTypeIndices is not [.., var callback, var state] parameters
                || definition.Parameters.Count != parameters.Length
                || definition.ReturnTypeIndex is not { } asyncResultIndex
                || !IsCoreReference(asyncResultIndex, "IAsyncResult")
                || !IsCoreReference(callback, "AsyncCallback") || !IsValue(state, 0x1c)
                || MetadataDelegateInvoke(method.DeclaringType) is not { } invoke
                || invoke.Parameters.Length + 2 != parameters.Length)
            {
                return false;
            }

            for (var index = 0; index < invoke.Parameters.Length; index++)
            {
                if (!_facts.TypeModels.TryGetValue(parameters[index], out var parameter) || !parameter.CanRewrite
                    || parameter.Value.ByRef || invoke.Parameters[index] is TypeConstraint.ManagedByRef
                    || !TypeConstraintShape.Same(TypeFromIndex(parameters[index]), invoke.Parameters[index]))
                {
                    return false;
                }
            }
            return true;
        }

        if (method.Name == "EndInvoke")
        {
            // 写回表不为空的协议另行处理。void 仍然要调用 EndInvoke 来等待和传播异常。
            if (definition.Parameters.Count != 1 || definition.ParameterTypeIndices is not [var asyncResult]
                || !IsCoreReference(asyncResult, "IAsyncResult")
                || definition.ReturnTypeIndex is not { } returnIndex
                || MetadataDelegateInvoke(method.DeclaringType) is not { } signature
                || signature.Parameters.Any(parameter => parameter is TypeConstraint.ManagedByRef))
            {
                return false;
            }
            if (IsValue(returnIndex, 0x01))
            {
                return signature.Return is null && _facts.Methods.Values.Any(f => f.CanRewrite
                    && f.Value.DeclaringTypeIndex == definition.DeclaringTypeIndex && f.Value.Name == "Invoke"
                    && f.Value.ReturnTypeIndex is { } invokeReturn && IsValue(invokeReturn, 0x01));
            }
            return TypeFromIndex(returnIndex) is TypeConstraint.ManagedValue { Type: var returned }
                && signature.Return is TypeConstraint.ManagedValue { Type: var invoked } && returned == invoked;
        }

        // .ctor(object, native int) 的第二实参是 MethodInfo*，不能仅按整数寄存器宽度判断。
        return definition.ReturnTypeIndex is { } result && IsValue(result, 0x01)
            && definition.Parameters.Count == 2
            && definition.ParameterTypeIndices is [var target, var handle]
            && IsValue(target, 0x1c) && IsValue(handle, 0x18);

        bool IsValue(int index, byte kind) =>
            _facts.TypeModels.TryGetValue(index, out var type)
            && type.CanRewrite && type.Value.Kind == kind && !type.Value.ByRef;

        bool IsCoreReference(int index, string name) =>
            _facts.TypeModels.TryGetValue(index, out var type) && type.CanRewrite && !type.Value.ByRef
            && TypeFromIndex(index) is TypeConstraint.ManagedReference { Type: { Namespace: "System" } key }
            && key.Name == name && TypeKey.IsCoreLibAssembly(key.Assembly);
    }

    string? IRuntimeDelegateLookup.MethodInfoMember(long offset, int bytes) =>
        _runtimeLayout?.Structures?.Find("MethodInfo")?.At(offset, bytes)?.Name;

    EvidenceRef? IRuntimeDelegateLookup.DelegateForwarder(ulong target, RuntimeOperation operation)
    {
        if (operation is not (RuntimeOperation.DelegateBeginInvoke or RuntimeOperation.DelegateEndInvoke)
            || _runtimeLayout?.AsyncDelegateProfile is not { Length: > 0 } profile
            || _abiDescriptor.Abi.Architecture != TargetArchitecture.Arm64
            || _scriptTargets is null || _readCode is null || (target & 3) != 0 || target == 0
            || _scriptTargets(target) is { Count: > 0 }
            || _readCode(target) is not { } branch || branch >> 26 != 0b000101)
        {
            return null;
        }

        var destination = unchecked(target + (ulong)((int)(branch << 6) >> 4));
        if (destination == target || _scriptTargets(destination) is { Count: > 0 } || _readCode(destination) is null)
        {
            return null;
        }

        return new EvidenceRef(EvidenceSourceKind.Derived, EvidenceConfidence.Fact, "delegate.runtime-forwarder",
            $"il2cpp_codegen_{operation.CanonicalName()} → 0x{destination:X}", target, target + 4, UnityProfile: profile);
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
        TypeKey? contextDeclaringType = null) =>
        UnboxedInstanceSizeCore(owner, contextDeclaringType, allowFgsReferenceInstantiation: false);

    /// <summary>
    /// 仅供 <c>RuntimeSpecializer.ShapeOf</c> 按引用实例化（<c>T = object</c>）量度泛型值类型（如 <c>KeyValuePair&lt;TKey, int&gt;</c>、
    /// <c>Dictionary&lt;TKey, int&gt;.Enumerator</c>）时使用：与 <c>ShapeOf</c> 把无约束 <c>T</c> 视为引用保持同一口径，
    /// 避免出现「T 已特化成 8 字节，但包含 T 的结构体却因 FGS 上下文返回 null」的半特化断崖。
    /// </summary>
    internal int? UnboxedInstanceSizeForSpecialization(TypeKey owner) =>
        UnboxedInstanceSizeCore(owner, contextDeclaringType: null, allowFgsReferenceInstantiation: true);

    private int? UnboxedInstanceSizeCore(
        TypeKey owner,
        TypeKey? contextDeclaringType,
        bool allowFgsReferenceInstantiation)
    {
        // 不带程序集的短名正是这份实例体的一个实参（打印形）：按那个类型量。
        if (string.IsNullOrEmpty(owner.Assembly) && !owner.IsConstructed && ResolvePrintedArgument(owner, bodyOnly: true) is { } printed)
        {
            owner = printed;
        }

        // 作用域内声明的裸泛型类型形参（如 TM / T / TKey）绝不能落进全局 TypesMatching 去撞无关具体类型。
        if (IsBareTypeParameter(owner) && IsScopedGenericParameter(owner))
        {
            return null;
        }

        if (LooksGeneric(owner))
        {
            var visit = allowFgsReferenceInstantiation ? new LayoutVisitState { AllowFgsReferenceInstantiation = true } : null;
            if (GenericValueLayout(owner, allowOpenTypeParameterAsReference: true, visit: visit) is { } genericLayout)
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

        // 作用域内声明的裸泛型类型形参（如 TM / T / TKey）绝不能退回全局 TypesMatching 撞上其他程序集里的同名具体枚举/结构体。
        if (IsBareTypeParameter(owner) && IsScopedGenericParameter(owner))
        {
            return null;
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

        var named = TypesNamedLike(owner);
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
        // ldp s,s 只配对紧挨着的 float/double。float 后面隔了 padding 再跟引用，
        // 不是这一对。
        if (current.Binding.Type is TypeConstraint.Float { Width: var floatBits })
        {
            var floatBytes = Math.Max(4, floatBits / 8);
            if (adjacent.Binding.Type is not TypeConstraint.Float { Width: var adjacentFloatBits }
                || adjacentFloatBits != floatBits
                || adjacent.Offset != current.Offset + delta * floatBytes)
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

    public long? PointerSize => _runtimeLayout?.PointerSize ?? _explicitAbiDescriptor?.PointerSize;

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

    public MetadataUsageBinding? FindRgctxSlot(MethodKey method, int slotIndex) =>
        MethodRgctxEntry(method, slotIndex)?.Binding;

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

    public MetadataUsageBinding? FindClassRgctxSlot(TypeKey owner, int slotIndex) =>
        ClassRgctxEntry(owner, slotIndex)?.Binding;

    public int ClassRgctxSlotCount(TypeKey owner)
    {
        if (ClassRgctxOwner(owner, out _) is not { Token: { } token } type) return 0;
        var module = string.IsNullOrWhiteSpace(type.AssemblyName) ? owner.Assembly : type.AssemblyName;
        return _facts.RgctxSlotCount(module, token);
    }

    /// <summary>
    /// RGCTX 槽里的方法是 MethodSpec 指定的那一个方法定义：显示名照 <see cref="MethodKey.ToString"/> 带上它的 token，
    /// 按名字解析 usage 时才能在同名、同泛型元数的重载里定到它（g2 Extensions 的 <c>ValueAtIndexExists&lt;T&gt;(T[], int)</c> /
    /// <c>(ICollection&lt;T&gt;, int)</c>）。名字解析（<see cref="FactDbVirtualDispatchResolver.TryParseUsageName"/>）照旧剥掉 <c>[…]</c>。
    /// </summary>
    private static MetadataUsageBinding WithMethodToken(MetadataUsageBinding binding) =>
        binding.Method is { Token: { } methodToken } && !binding.DisplayName.EndsWith("]", StringComparison.Ordinal)
            ? binding with { DisplayName = $"{binding.DisplayName}[0x{methodToken:X8}]" }
            : binding;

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
}
