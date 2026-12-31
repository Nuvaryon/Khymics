using System.Collections.Immutable;
using System.Collections.ObjectModel;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Metadata;

public sealed record FactConflict(
    string Domain,
    string Key,
    object ExistingValue,
    object IncomingValue,
    EvidenceSet Evidence);

public sealed class FactDb
{
    private readonly Dictionary<int, ProvenFact<TypeModel>> _typeModels = [];
    private readonly Dictionary<int, ProvenFact<TypeDefinition>> _types = [];
    private readonly Dictionary<int, ProvenFact<MethodDefinition>> _methods = [];
    private readonly Dictionary<(uint? Token, string Name), HashSet<int>>
        _methodIdentityIndex = [];
    private readonly Dictionary<int, ProvenFact<FieldDefinition>> _fields = [];
    private readonly Dictionary<ulong, ProvenFact<MetadataUsage>> _usages = [];
    private readonly Dictionary<int, ProvenFact<MethodSpec>> _methodSpecs = [];
    private readonly Dictionary<int, ProvenFact<GenericInst>> _genericInsts = [];
    private readonly Dictionary<(string Module, uint Token), ProvenFact<ImmutableArray<RgctxSlot>>>
        _rgctx = [];
    private readonly Dictionary<string, ProvenFact<CodeGenModule>> _modules =
        new(StringComparer.Ordinal);
    private readonly Dictionary<int, int> _genericParameterPositions = [];
    private readonly Dictionary<int, GenericParameterInfo> _genericParameters = [];
    private readonly HashSet<int> _genericTypeOwners = [];
    private readonly Dictionary<(bool IsMethod, int OwnerIndex, int Position), int> _genericParameterFlags = [];
    private readonly Dictionary<(bool Method, int Owner), Dictionary<string, ImmutableArray<int>>> _genericConstraints = [];
    private readonly List<FactConflict> _conflicts = [];
    private readonly ReadOnlyCollection<FactConflict> _readOnlyConflicts;
    private ProvenFact<CodeRegistration>? _codeRegistration;
    private ProvenFact<MetadataRegistration>? _metadataRegistration;

    public FactDb()
    {
        TypeModels = new ReadOnlyDictionary<int, ProvenFact<TypeModel>>(_typeModels);
        Types = new ReadOnlyDictionary<int, ProvenFact<TypeDefinition>>(_types);
        Methods = new ReadOnlyDictionary<int, ProvenFact<MethodDefinition>>(_methods);
        Fields = new ReadOnlyDictionary<int, ProvenFact<FieldDefinition>>(_fields);
        MetadataUsages = new ReadOnlyDictionary<ulong, ProvenFact<MetadataUsage>>(_usages);
        MethodSpecs = new ReadOnlyDictionary<int, ProvenFact<MethodSpec>>(_methodSpecs);
        GenericInsts = new ReadOnlyDictionary<int, ProvenFact<GenericInst>>(_genericInsts);
        Rgctx = new ReadOnlyDictionary<(string Module, uint Token), ProvenFact<ImmutableArray<RgctxSlot>>>(
            _rgctx);
        CodeGenModules = new ReadOnlyDictionary<string, ProvenFact<CodeGenModule>>(_modules);
        GenericParameterPositions = new ReadOnlyDictionary<int, int>(_genericParameterPositions);
        GenericParameters = new ReadOnlyDictionary<int, GenericParameterInfo>(_genericParameters);
        _readOnlyConflicts = _conflicts.AsReadOnly();
    }

    public readonly record struct GenericParameterInfo(bool IsMethod, int OwnerIndex, int Position, string Name);

    /// <summary>
    /// <c>genericParameters[i].num</c>：全局泛型形参下标 → 它在自己容器里的位置。
    /// <c>IL2CPP_TYPE_VAR</c> 的 <c>TypeModel.GenericParameterIndex</c> 是全局下标，
    /// 要落到实例化实参上得先知道它是第几个 <c>T</c>（il2cpp 源码 <c>Il2CppGenericParameter.num</c>）。
    /// </summary>
    public IReadOnlyDictionary<int, int> GenericParameterPositions { get; }

    /// <summary>全局泛型形参下标 → 所属容器类型/方法、容器内位置与真实元数据名。</summary>
    public IReadOnlyDictionary<int, GenericParameterInfo> GenericParameters { get; }

    public void SetGenericParameterPosition(int genericParameterIndex, int position) =>
        _genericParameterPositions[genericParameterIndex] = position;

    public void SetGenericParameterInfo(int genericParameterIndex, bool isMethod, int ownerIndex, int position, string name)
    {
        _genericParameterPositions[genericParameterIndex] = position;
        _genericParameters[genericParameterIndex] = new GenericParameterInfo(isMethod, ownerIndex, position, name);
        if (!isMethod)
        {
            _genericTypeOwners.Add(ownerIndex);
        }
    }

    public bool HasTypeGenericParameters(int typeDefinitionIndex) =>
        _genericTypeOwners.Contains(typeDefinitionIndex);

    /// <summary>
    /// 记录类型或方法泛型形参的 ECMA-335 <c>GenericParamAttributes</c> 标志位
    /// （bit 0 = Covariant / <c>out</c>，bit 1 = Contravariant / <c>in</c>，
    /// bit 2 = <c>class</c>，bit 3 = <c>struct</c>，bit 4 = <c>new()</c>）。
    /// </summary>
    public void SetGenericParameterFlags(bool isMethod, int ownerIndex, int position, int flags) =>
        _genericParameterFlags[(isMethod, ownerIndex, position)] = flags;

    public bool TryGetGenericParameterFlags(bool isMethod, int ownerIndex, int position, out int flags) =>
        _genericParameterFlags.TryGetValue((isMethod, ownerIndex, position), out flags);

    public void SetTypeGenericParameterFlags(int typeDefinitionIndex, int position, int flags) =>
        SetGenericParameterFlags(isMethod: false, typeDefinitionIndex, position, flags);

    public bool TryGetTypeGenericParameterFlags(int typeDefinitionIndex, int position, out int flags) =>
        TryGetGenericParameterFlags(isMethod: false, typeDefinitionIndex, position, out flags);

    /// <summary>
    /// 泛型容器的所有者（方法 / 类型定义下标）上各类型形参的约束（types 表下标）：
    /// <c>genericParameters[i].constraintsStart / constraintsCount</c> 指进 <c>genericParameterConstraints</c>。
    /// 没有约束的形参不记。
    /// </summary>
    public IReadOnlyDictionary<string, ImmutableArray<int>>? GenericConstraints(bool method, int owner) =>
        _genericConstraints.TryGetValue((method, owner), out var found) ? found : null;

    /// <summary>按容器内位置登记约束用的键（<see cref="AddGenericConstraints"/>）。</summary>
    public static string PositionalParameterKey(int position) => "#" + position.ToString(System.Globalization.CultureInfo.InvariantCulture);

    public void AddGenericConstraints(bool method, int owner, string parameter, ImmutableArray<int> constraintTypes)
    {
        if (!_genericConstraints.TryGetValue((method, owner), out var parameters))
        {
            parameters = new Dictionary<string, ImmutableArray<int>>(StringComparer.Ordinal);
            _genericConstraints[(method, owner)] = parameters;
        }

        parameters[parameter] = constraintTypes;
    }

    public IReadOnlyDictionary<int, ProvenFact<TypeModel>> TypeModels { get; }

    public IReadOnlyDictionary<int, ProvenFact<TypeDefinition>> Types { get; }

    public IReadOnlyDictionary<int, ProvenFact<MethodDefinition>> Methods { get; }

    public IReadOnlyDictionary<int, ProvenFact<FieldDefinition>> Fields { get; }

    public IReadOnlyDictionary<ulong, ProvenFact<MetadataUsage>> MetadataUsages { get; }

    public IReadOnlyDictionary<int, ProvenFact<MethodSpec>> MethodSpecs { get; }

    public IReadOnlyDictionary<int, ProvenFact<GenericInst>> GenericInsts { get; }

    public IReadOnlyDictionary<(string Module, uint Token), ProvenFact<ImmutableArray<RgctxSlot>>> Rgctx { get; }

    /// <summary>metadata <c>vtableMethods</c> 全局编码方法下标表（<c>EncodedMethodIndex</c>）。</summary>
    public ImmutableArray<uint> VTableMethodTokens { get; private set; } = ImmutableArray<uint>.Empty;

    /// <summary>来源 <c>global-metadata.dat</c> 的版本号（v24–v108），用于解码 <see cref="VTableMethodTokens"/>。</summary>
    public int MetadataVersion { get; private set; }

    public void SetVTableMethods(ImmutableArray<uint> tokens, int metadataVersion)
    {
        VTableMethodTokens = tokens.IsDefault ? ImmutableArray<uint>.Empty : tokens;
        MetadataVersion = metadataVersion;
    }

    /// <summary>metadata <c>interfaceOffsets</c> 表（<c>Il2CppInterfaceOffsetPair</c>）。</summary>
    public ImmutableArray<MetadataInterfaceOffset> InterfaceOffsetPairs { get; private set; } = ImmutableArray<MetadataInterfaceOffset>.Empty;

    public void SetInterfaceOffsets(ImmutableArray<MetadataInterfaceOffset> pairs)
    {
        InterfaceOffsetPairs = pairs.IsDefault ? ImmutableArray<MetadataInterfaceOffset>.Empty : pairs;
    }

    public IReadOnlyDictionary<string, ProvenFact<CodeGenModule>> CodeGenModules { get; }

    public ProvenFact<CodeRegistration>? CodeRegistration => _codeRegistration;

    public ProvenFact<MetadataRegistration>? MetadataRegistration => _metadataRegistration;

    public IReadOnlyList<FactConflict> Conflicts => _readOnlyConflicts;

    public DiagnosticBag Diagnostics { get; } = new();

    public bool AddTypeModel(ProvenFact<TypeModel> fact)
    {
        ArgumentNullException.ThrowIfNull(fact);
        return Merge(
            _typeModels,
            fact.Value.Index,
            fact,
            "TypeModel",
            static (left, right) =>
                left.Index == right.Index
                && left.Kind == right.Kind
                && left.TypeDefinitionIndex == right.TypeDefinitionIndex
                && left.GenericDefinitionIndex == right.GenericDefinitionIndex
                && left.ElementTypeIndex == right.ElementTypeIndex
                && left.Attributes == right.Attributes
                && left.ByRef == right.ByRef
                && left.GenericParameterIndex == right.GenericParameterIndex
                && left.ArrayRank == right.ArrayRank
                && left.GenericArgumentTypeIndices.SequenceEqual(
                    right.GenericArgumentTypeIndices));
    }

    public bool AddTypeDefinition(ProvenFact<TypeDefinition> fact)
    {
        ArgumentNullException.ThrowIfNull(fact);
        return Merge(_types, fact.Value.Index, fact, "TypeDefinition");
    }

    public bool AddMethodDefinition(ProvenFact<MethodDefinition> fact)
    {
        ArgumentNullException.ThrowIfNull(fact);
        var isNew = !_methods.ContainsKey(fact.Value.Index);
        var merged = Merge(_methods, fact.Value.Index, fact, "MethodDefinition");
        if (isNew && _methods.ContainsKey(fact.Value.Index))
        {
            var key = (fact.Value.Token, fact.Value.Name);
            if (!_methodIdentityIndex.TryGetValue(key, out var indexes))
            {
                indexes = [];
                _methodIdentityIndex.Add(key, indexes);
            }

            indexes.Add(fact.Value.Index);
        }

        return merged;
    }

    public IReadOnlyList<ProvenFact<MethodDefinition>> FindMethods(
        uint? token,
        string name)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(name);
        return _methodIdentityIndex.TryGetValue((token, name), out var indexes)
            ? indexes
                .Order()
                .Select(index => _methods[index])
                .ToArray()
            : [];
    }

    public bool BindMethodNativeAddress(
        MethodKey method,
        ulong address,
        EvidenceSet evidence,
        string? assemblyName = null)
    {
        var identityCandidates = _methodIdentityIndex.TryGetValue(
                (method.Token, method.Name),
                out var indexes)
            ? indexes
                .Select(index =>
                    new KeyValuePair<int, ProvenFact<MethodDefinition>>(
                        index,
                        _methods[index]))
                .ToArray()
            : [];
        var ownerCandidates = identityCandidates
            .Where(item =>
            {
                var ownerIndex = item.Value.Value.DeclaringTypeIndex;
                return _types.TryGetValue(ownerIndex, out var owner)
                    && OwnerMatches(method.DeclaringType, owner.Value);
            })
            .ToArray();
        if (ownerCandidates.Length > 1 && !string.IsNullOrWhiteSpace(assemblyName))
        {
            var sameAssembly = ownerCandidates
                .Where(item => _types.TryGetValue(item.Value.Value.DeclaringTypeIndex, out var owner)
                    && string.Equals(owner.Value.AssemblyName, assemblyName, StringComparison.Ordinal))
                .ToArray();
            if (sameAssembly.Length == 0)
            {
                sameAssembly = ownerCandidates
                    .Where(item => _types.TryGetValue(item.Value.Value.DeclaringTypeIndex, out var owner)
                        && !string.IsNullOrWhiteSpace(owner.Value.AssemblyName)
                        && SameModuleName(owner.Value.AssemblyName, assemblyName))
                    .ToArray();
            }

            if (sameAssembly.Length > 0)
            {
                ownerCandidates = sameAssembly;
            }
        }

        if (ownerCandidates.Length > 1)
        {
            var arity = method.IsConstructed ? method.Arguments.Length : method.GenericArity;
            var byArity = ownerCandidates
                .Where(item => item.Value.Value.GenericArity == arity)
                .ToArray();
            if (byArity.Length > 0)
            {
                ownerCandidates = byArity;
            }
        }

        var fallbackCandidates = identityCandidates.Length == 1
            && (string.IsNullOrWhiteSpace(assemblyName)
                || !_types.TryGetValue(identityCandidates[0].Value.Value.DeclaringTypeIndex, out var onlyOwner)
                || string.IsNullOrWhiteSpace(onlyOwner.Value.AssemblyName)
                || SameModuleName(onlyOwner.Value.AssemblyName, assemblyName))
            ? identityCandidates
            : [];
        var candidates = ownerCandidates.Length > 0
            ? ownerCandidates
            : fallbackCandidates;
        if (candidates.Length != 1)
        {
            if (candidates.Length > 1)
            {
                Diagnostics.Warn(
                    "METHOD_ADDRESS_AMBIGUOUS",
                    $"方法 {method}（{assemblyName ?? "<any>"}）命中 {candidates.Length} 条候选定义，跳过绑定 0x{address:X}。");
            }
            else if (identityCandidates.Length > 0)
            {
                if (method.Token is not null)
                {
                    Diagnostics.Warn(
                        "METHOD_ADDRESS_UNMATCHED",
                        $"方法 {method}（{assemblyName ?? "<any>"}）虽有 {identityCandidates.Length} 条同名/同 token 候选，但宿主类型不匹配，跳过绑定 0x{address:X}。");
                }
                else
                {
                    Diagnostics.Info(
                        "METHOD_ADDRESS_UNMATCHED",
                        $"方法 {method}（{assemblyName ?? "<any>"}）虽有 {identityCandidates.Length} 条同名候选，但宿主类型不匹配，跳过绑定 0x{address:X}。");
                }
            }

            return false;
        }

        var (index, existing) = candidates[0];
        return BindMethodNativeAddressByIndex(index, address, evidence, assemblyName);
    }

    public bool BindMethodNativeAddressByIndex(
        int methodIndex,
        ulong address,
        EvidenceSet evidence,
        string? assemblyName = null)
    {
        if (!_methods.TryGetValue(methodIndex, out var existing))
        {
            return false;
        }

        if (existing.Value.NativeAddress is { } current && current != address)
        {
            if (current == 0 && address != 0)
            {
                // 0 视作未绑定占位，允许真实非零地址覆写。
            }
            else if (address == 0)
            {
                _methods[methodIndex] = existing with
                {
                    Evidence = existing.Evidence.Union(evidence)
                };
                return false;
            }
            else if (IsGenericMethodOrOwner(existing.Value))
            {
                // 同一条泛型 MethodDefinition 在 script.json / CodeGenModule 里会对应
                // 多份实例化入口（object、FullySharedGeneric、值类型闭包）。
                // NativeAddress 不是定义的唯一属性；降成 Candidate 会让形参查找
                // 失败，把第一个用户实参标成隐藏的 MethodInfo*。
                Diagnostics.Info(
                    "METHOD_MULTI_INST_ADDRESS",
                    $"泛型方法[{methodIndex}] {existing.Value.Name} 存在多份实例化地址（保留 0x{current:X}，忽略 0x{address:X}）。");
                _methods[methodIndex] = existing with
                {
                    Evidence = existing.Evidence.Union(evidence)
                };
                return false;
            }
            else
            {
                RecordConflict(
                    "MethodNativeAddress",
                    methodIndex.ToString(System.Globalization.CultureInfo.InvariantCulture),
                    existing,
                    new ProvenFact<MethodDefinition>(
                        existing.Value with { NativeAddress = address },
                        existing.Confidence,
                        evidence));
                _methods[methodIndex] = existing with
                {
                    Evidence = existing.Evidence.Union(evidence)
                };
                return false;
            }
        }

        _methods[methodIndex] = existing with
        {
            Value = existing.Value with { NativeAddress = address },
            Confidence = existing.Confidence,
            Evidence = existing.Evidence.Union(evidence)
        };
        if (!string.IsNullOrWhiteSpace(assemblyName))
        {
            _ = BindTypeAssembly(
                existing.Value.DeclaringTypeIndex,
                assemblyName,
                evidence);
        }

        return _methods[methodIndex].CanRewrite;
    }

    private bool IsGenericMethodOrOwner(MethodDefinition method)
    {
        if (method.GenericArity > 0 || _genericTypeOwners.Contains(method.DeclaringTypeIndex))
        {
            return true;
        }

        var currentIndex = (int?)method.DeclaringTypeIndex;
        var visited = new HashSet<int>();
        for (var depth = 0; depth < 16 && currentIndex is { } idx && visited.Add(idx); depth++)
        {
            if (_genericTypeOwners.Contains(idx))
            {
                return true;
            }

            if (!_types.TryGetValue(idx, out var ownerFact))
            {
                break;
            }

            if (ownerFact.Value.Name.Contains('`', StringComparison.Ordinal))
            {
                return true;
            }

            currentIndex = ownerFact.Value.DeclaringTypeIndex;
        }

        return false;
    }

    private static bool OwnerMatches(
        TypeKey scriptType,
        TypeDefinition metadataType)
    {
        if (string.Equals(
                metadataType.Namespace,
                scriptType.Namespace,
                StringComparison.Ordinal)
            && string.Equals(
                metadataType.Name,
                scriptType.Name,
                StringComparison.Ordinal))
        {
            return true;
        }

        var scriptName = string.IsNullOrWhiteSpace(scriptType.Namespace)
            ? scriptType.Name
            : $"{scriptType.Namespace}.{scriptType.Name}";
        var metadataName = string.IsNullOrWhiteSpace(metadataType.Namespace)
            ? metadataType.Name
            : $"{metadataType.Namespace}.{metadataType.Name}";
        // 仅允许嵌套类型（metadataType.DeclaringTypeIndex != null，外层名常拼在 scriptType 左侧）作后缀匹配；
        // 绝不把顶层类型 `Foo.Bar` 错匹配到 `MyGame.Foo.Bar` 或把顶层 `Node` 错匹配到 `Tree.Node`。
        return metadataType.DeclaringTypeIndex is not null
            && string.IsNullOrEmpty(metadataType.Namespace)
            && scriptName.EndsWith($".{metadataName}", StringComparison.Ordinal);
    }

    public bool BindTypeAssembly(
        int typeIndex,
        string assemblyName,
        EvidenceSet evidence)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(assemblyName);
        if (!_types.TryGetValue(typeIndex, out var existing))
        {
            return false;
        }

        if (existing.Value.AssemblyName.Length > 0
            && !string.Equals(
                existing.Value.AssemblyName,
                assemblyName,
                StringComparison.Ordinal))
        {
            RecordConflict(
                "TypeAssembly",
                typeIndex.ToString(System.Globalization.CultureInfo.InvariantCulture),
                existing,
                new ProvenFact<TypeDefinition>(
                    existing.Value with { AssemblyName = assemblyName },
                    EvidenceConfidence.Fact,
                    evidence));
            _types[typeIndex] = existing with
            {
                Confidence = EvidenceConfidence.Candidate,
                Evidence = existing.Evidence.Union(evidence)
            };
            return false;
        }

        _types[typeIndex] = existing with
        {
            Value = existing.Value with { AssemblyName = assemblyName },
            Evidence = existing.Evidence.Union(evidence)
        };
        return _types[typeIndex].CanRewrite;
    }

    /// <summary>
    /// 按 metadata 的 image 范围给每个 typeDef 钉程序集名。
    ///
    /// 只有带方法的类型才会在绑 native 地址时拿到 image 名；没有自己方法的
    /// 值类型（字段-only struct）会一直空着。撞名时（两个 <c>CameraData</c>）
    /// 空程序集无法按宿主镜像收窄，offset 0 的字段查找会被废掉。
    /// </summary>
    public int BindTypeAssembliesFromImages(
        IEnumerable<MetadataImage> images,
        EvidenceSet evidence)
    {
        ArgumentNullException.ThrowIfNull(images);
        ArgumentNullException.ThrowIfNull(evidence);
        var bound = 0;
        foreach (var image in images)
        {
            if (string.IsNullOrWhiteSpace(image.Name) || image.TypeCount <= 0)
            {
                continue;
            }

            var end = checked(image.TypeStart + image.TypeCount);
            for (var index = image.TypeStart; index < end; index++)
            {
                if (BindTypeAssembly(index, image.Name, evidence))
                {
                    bound++;
                }
            }
        }

        return bound;
    }

    public bool AddFieldDefinition(ProvenFact<FieldDefinition> fact)
    {
        ArgumentNullException.ThrowIfNull(fact);
        return Merge(_fields, fact.Value.Index, fact, "FieldDefinition");
    }

    public bool BindFieldOffset(
        int fieldIndex,
        int offset,
        EvidenceSet evidence)
    {
        if (!_fields.TryGetValue(fieldIndex, out var existing))
        {
            return false;
        }

        if (existing.Value.Offset is { } current && current != offset)
        {
            // 泛型定义在 fieldOffsets 表里是占位 0；libil2cpp 会在实例化时按
            // FieldLayout 重算。0 对类实例字段本来就不合法（头占 0..15），让正数覆盖。
            if (current != 0 || offset <= 0)
            {
                RecordConflict(
                    "FieldOffset",
                    fieldIndex.ToString(System.Globalization.CultureInfo.InvariantCulture),
                    existing,
                    new ProvenFact<FieldDefinition>(
                        existing.Value with { Offset = offset },
                        EvidenceConfidence.Fact,
                        evidence));
                _fields[fieldIndex] = existing with
                {
                    Confidence = EvidenceConfidence.Candidate,
                    Evidence = existing.Evidence.Union(evidence)
                };
                return false;
            }
        }

        _fields[fieldIndex] = existing with
        {
            Value = existing.Value with { Offset = offset },
            Evidence = existing.Evidence.Union(evidence)
        };
        return _fields[fieldIndex].CanRewrite;
    }

    public bool BindInstanceSize(
        int typeIndex,
        int instanceSize,
        EvidenceSet evidence)
    {
        if (!_types.TryGetValue(typeIndex, out var existing))
        {
            return false;
        }

        if (instanceSize < 0)
        {
            return false;
        }

        if (existing.Value.InstanceSize is { } current && current != instanceSize)
        {
            if (current != 0 || instanceSize <= 0)
            {
                RecordConflict(
                    "TypeInstanceSize",
                    typeIndex.ToString(System.Globalization.CultureInfo.InvariantCulture),
                    existing,
                    new ProvenFact<TypeDefinition>(
                        existing.Value with { InstanceSize = instanceSize },
                        EvidenceConfidence.Fact,
                        evidence));
                _types[typeIndex] = existing with
                {
                    Confidence = EvidenceConfidence.Candidate,
                    Evidence = existing.Evidence.Union(evidence)
                };
                return false;
            }
        }

        _types[typeIndex] = existing with
        {
            Value = existing.Value with { InstanceSize = instanceSize },
            Evidence = existing.Evidence.Union(evidence)
        };
        return _types[typeIndex].CanRewrite;
    }

    public bool AddMetadataUsage(ulong slotAddress, ProvenFact<MetadataUsage> fact)
    {
        ArgumentNullException.ThrowIfNull(fact);
        return Merge(_usages, slotAddress, fact, "MetadataUsage");
    }

    public bool AddMethodSpec(ProvenFact<MethodSpec> fact)
    {
        ArgumentNullException.ThrowIfNull(fact);
        return Merge(_methodSpecs, fact.Value.Index, fact, "MethodSpec");
    }

    public bool AddGenericInst(ProvenFact<GenericInst> fact)
    {
        ArgumentNullException.ThrowIfNull(fact);
        return Merge(
            _genericInsts,
            fact.Value.Index,
            fact,
            "GenericInst",
            static (left, right) =>
                left.Index == right.Index
                && left.TypeIndices.SequenceEqual(right.TypeIndices));
    }

    public bool AddRgctx(
        string moduleName,
        uint token,
        ImmutableArray<RgctxSlot> slots,
        EvidenceSet evidence,
        EvidenceConfidence confidence = EvidenceConfidence.Fact)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(moduleName);
        if (slots.IsDefault)
        {
            throw new ArgumentException("RGCTX 槽表不能是 default。", nameof(slots));
        }

        return Merge(
            _rgctx,
            (moduleName, token),
            new ProvenFact<ImmutableArray<RgctxSlot>>(slots, confidence, evidence),
            "Rgctx",
            static (left, right) => left.SequenceEqual(right));
    }

    /// <summary>
    /// 按 CodeGenModule 名 + method token 取第 <paramref name="slot"/> 项。
    /// token 在每个 image 里独立编号，必须带模块名，不能跨程序集混用。
    /// </summary>
    public bool TryGetRgctx(
        string? moduleName,
        uint token,
        int slot,
        out ProvenFact<RgctxSlot> entry)
    {
        entry = default!;
        if (string.IsNullOrWhiteSpace(moduleName)
            || slot < 0
            || !_rgctx.TryGetValue((moduleName, token), out var table)
                && !TryFindRgctxModule(moduleName, token, out table))
        {
            return false;
        }

        if (slot >= table.Value.Length || table.Value[slot].IsEmpty)
        {
            return false;
        }

        entry = new ProvenFact<RgctxSlot>(
            table.Value[slot],
            table.Confidence,
            table.Evidence);
        return true;
    }

    public int RgctxSlotCount(string? moduleName, uint token)
    {
        if (string.IsNullOrWhiteSpace(moduleName)
            || !_rgctx.TryGetValue((moduleName, token), out var table)
                && !TryFindRgctxModule(moduleName, token, out table))
        {
            return 0;
        }

        return table.Value.Length;
    }

    private bool TryFindRgctxModule(
        string moduleName,
        uint token,
        out ProvenFact<ImmutableArray<RgctxSlot>> table)
    {
        table = default!;
        ProvenFact<ImmutableArray<RgctxSlot>>? found = null;
        foreach (var (key, value) in _rgctx)
        {
            if (key.Token != token || !SameModuleName(key.Module, moduleName))
            {
                continue;
            }

            if (found is not null)
            {
                return false;
            }

            found = value;
        }

        if (found is null)
        {
            return false;
        }

        table = found;
        return true;
    }

    private static bool SameModuleName(string left, string right) =>
        string.Equals(left, right, StringComparison.Ordinal)
        || string.Equals(TrimDll(left), TrimDll(right), StringComparison.OrdinalIgnoreCase);

    private static string TrimDll(string name) =>
        name.EndsWith(".dll", StringComparison.OrdinalIgnoreCase)
            ? name[..^4]
            : name;

    public bool AddCodeGenModule(ProvenFact<CodeGenModule> fact)
    {
        ArgumentNullException.ThrowIfNull(fact);
        return Merge(_modules, fact.Value.Name, fact, "CodeGenModule");
    }

    public bool SetCodeRegistration(ProvenFact<CodeRegistration> fact)
    {
        ArgumentNullException.ThrowIfNull(fact);
        return MergeSingleton(
            ref _codeRegistration,
            fact,
            "CodeRegistration",
            $"0x{fact.Value.Address:X}");
    }

    public bool SetMetadataRegistration(ProvenFact<MetadataRegistration> fact)
    {
        ArgumentNullException.ThrowIfNull(fact);
        return MergeSingleton(
            ref _metadataRegistration,
            fact,
            "MetadataRegistration",
            $"0x{fact.Value.Address:X}");
    }

    private bool Merge<TKey, TValue>(
        IDictionary<TKey, ProvenFact<TValue>> destination,
        TKey key,
        ProvenFact<TValue> incoming,
        string domain,
        Func<TValue, TValue, bool>? equals = null)
        where TKey : notnull
    {
        if (!destination.TryGetValue(key, out var existing))
        {
            destination.Add(key, incoming);
            return true;
        }

        var same = equals?.Invoke(existing.Value, incoming.Value)
            ?? EqualityComparer<TValue>.Default.Equals(existing.Value, incoming.Value);
        if (same)
        {
            destination[key] = MergeEvidence(existing, incoming);
            return true;
        }

        RecordConflict(domain, key.ToString() ?? string.Empty, existing, incoming);
        if (existing.Confidence == EvidenceConfidence.Fact
            && incoming.Confidence == EvidenceConfidence.Fact)
        {
            destination[key] = new ProvenFact<TValue>(
                existing.Value,
                EvidenceConfidence.Candidate,
                existing.Evidence.Union(incoming.Evidence));
        }
        else if (incoming.Confidence > existing.Confidence)
        {
            destination[key] = incoming;
        }

        return false;
    }

    private bool MergeSingleton<T>(
        ref ProvenFact<T>? destination,
        ProvenFact<T> incoming,
        string domain,
        string key)
    {
        if (destination is null)
        {
            destination = incoming;
            return true;
        }

        if (EqualityComparer<T>.Default.Equals(destination.Value, incoming.Value))
        {
            destination = MergeEvidence(destination, incoming);
            return true;
        }

        RecordConflict(domain, key, destination, incoming);
        if (destination.Confidence == EvidenceConfidence.Fact
            && incoming.Confidence == EvidenceConfidence.Fact)
        {
            destination = new ProvenFact<T>(
                destination.Value,
                EvidenceConfidence.Candidate,
                destination.Evidence.Union(incoming.Evidence));
        }
        else if (incoming.Confidence > destination.Confidence)
        {
            destination = incoming;
        }

        return false;
    }

    private static ProvenFact<T> MergeEvidence<T>(
        ProvenFact<T> existing,
        ProvenFact<T> incoming) =>
        new(
            existing.Value,
            existing.Confidence >= incoming.Confidence
                ? existing.Confidence
                : incoming.Confidence,
            existing.Evidence.Union(incoming.Evidence));

    private void RecordConflict<T>(
        string domain,
        string key,
        ProvenFact<T> existing,
        ProvenFact<T> incoming)
    {
        var evidence = existing.Evidence.Union(incoming.Evidence);
        _conflicts.Add(new FactConflict(
            domain,
            key,
            existing.Value!,
            incoming.Value!,
            evidence));

        var severity =
            existing.Confidence == EvidenceConfidence.Fact
            && incoming.Confidence == EvidenceConfidence.Fact
                ? DiagnosticSeverity.Error
                : DiagnosticSeverity.Warning;
        Diagnostics.Add(new DecompilerDiagnostic(
            "FACT_CONFLICT",
            severity,
            severity == DiagnosticSeverity.Error
                ? $"{domain}[{key}] 出现互斥 Fact；已降级为 Candidate，完整冲突已记录。"
                : $"{domain}[{key}] 出现互斥候选；仅保留置信度较高者，完整冲突已记录。",
            Evidence: evidence));
    }
}
