using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Metadata;

/// <summary>
/// 解码 <c>MetadataRegistration.types</c>——一张 <c>Il2CppType*</c> 指针表。
///
/// <c>TypeInfo</c> / <c>Type</c> 类的 usage 槽存的是这张表的下标，而它与
/// <c>typeDefinitions</c> 不是同一个索引空间（本机 59,329 vs 18,173），
/// 必须经这里转换才能落到类型名。
///
/// <c>Il2CppType</c>（il2cpp 源码 <c>il2cpp-runtime-metadata.h</c>）是 8 字节 union
/// 加一个 32 位位域字。位域排布依赖编译器，这里按 Clang/AArch64 小端自低位分配：
/// <c>attrs:16 | type:8 | num_mods:5 | byref:1 | pinned:1 | valuetype:1</c>。
/// 判据不是“源码这么写”，而是解出来的 <c>VALUETYPE/CLASS</c> 索引必须全部落在
/// 目标自己的 typeDefinitions 范围内——对不上就整表不绑。
/// </summary>
public static class TypeModelBinder
{
    private const int Ptr = 0x0F;
    private const int ByRefKind = 0x10;
    private const int ValueType = 0x11;
    private const int Class = 0x12;
    private const int Var = 0x13;
    private const int MultiDimensionalArray = 0x14;
    private const int GenericInstance = 0x15;
    private const int SzArray = 0x1D;
    private const int MVar = 0x1E;
    private const int CModReqd = 0x1F;
    private const int CModOpt = 0x20;
    private const int MaximumDepth = 64;
    private const int MaximumGenericArguments = 64;

    /// <summary>
    /// <c>Il2CppArrayType</c>（<c>il2cpp-runtime-metadata.h</c>）：
    /// <c>const Il2CppType* etype</c> 之后紧跟 <c>uint8_t rank</c>。两者的位移
    /// 在 2020–6000 的画像里都是 0 / 指针宽，是运行时的硬布局。
    /// </summary>
    private const int MaximumArrayRank = 32;

    public static int Bind(
        IBinaryImage image,
        ProvenFact<MetadataRegistration> registration,
        FactDb facts)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(registration);
        ArgumentNullException.ThrowIfNull(facts);
        if (registration.Value.Types is not { Count: > 0 } table
            || facts.Types.Count == 0
            || table.Count > int.MaxValue / (ulong)image.PointerSize)
        {
            return 0;
        }

        var count = checked((int)table.Count);
        var definitions = facts.Types.Count;
        // byref 在位域里的位置随 num_mods 的宽度变（2020.x 是 6 位）：按表里的数据判一次，下面的解码都按它读。
        Il2CppTypeBitfield.Detect(image, table.Address, count);
        var models = new TypeModel[count];
        // SZARRAY 的 data 是元素的 Il2CppType*，而下游只认表下标：先记下每个下标对应的
        // Il2CppType 地址，解出元素指针后反查回下标。
        var indexByType = new Dictionary<ulong, int>(count);
        var elementPointers = new ulong[count];
        var genericClasses = new ulong[count];
        var arrayRanks = new int[count];
        for (var index = 0; index < count; index++)
        {
            var slot = checked(table.Address + (ulong)(index * image.PointerSize));
            indexByType.TryAdd(image.ReadRelocatedPointer(slot), index);
            if (!TryReadType(image, slot, out var kind, out var attributes, out var byRef, out var data))
            {
                facts.Diagnostics.Warn(
                    "TYPE_MODEL_UNREADABLE",
                    $"types[{index}] 的 Il2CppType 读不出；整表不予绑定。");
                return 0;
            }

            int? definition = null;
            int? genericDefinition = null;
            int? genericParameter = null;
            if (kind is ValueType or Class)
            {
                var klass = unchecked((int)(uint)data);
                if (klass < 0 || klass >= definitions)
                {
                    facts.Diagnostics.Warn(
                        "TYPE_MODEL_RANGE",
                        $"types[{index}] 的 klassIndex={klass} 超出 typeDefinitions "
                        + $"范围 [0,{definitions})；整表不予绑定。");
                    return 0;
                }

                definition = klass;
            }
            else if (kind == GenericInstance)
            {
                // Il2CppGenericClass 的首字段是泛型定义本身的 Il2CppType*。
                genericDefinition = TryReadGenericDefinition(image, data, definitions);
                genericClasses[index] = data;
            }
            else if (kind is SzArray or Ptr or ByRefKind or CModReqd or CModOpt)
            {
                // SZARRAY / PTR / BYREF / CMOD_REQD / CMOD_OPT 的 data 都是另一个 Il2CppType*，要回到 types 表下标。
                elementPointers[index] = data;
            }
            else if (kind == MultiDimensionalArray)
            {
                // ARRAY 的 data 是 Il2CppArrayType*，元素类型要再解一层；rank 紧跟其后。
                // 解不出来就当普通引用，不能整表作废——多维数组本身很少见。
                if (TryReadArrayType(image, data, out var etype, out var rank))
                {
                    elementPointers[index] = etype;
                    arrayRanks[index] = rank;
                }
            }
            else if (kind is Var or MVar)
            {
                // union 里是 genericParameterIndex，不是 klass。
                genericParameter = unchecked((int)(uint)data);
            }

            models[index] = new TypeModel(
                index,
                checked((byte)kind),
                definition,
                genericDefinition,
                [],
                Attributes: attributes,
                ByRef: byRef,
                GenericParameterIndex: genericParameter,
                ArrayRank: arrayRanks[index]);
        }

        for (var index = 0; index < count; index++)
        {
            if (elementPointers[index] != 0
                && indexByType.TryGetValue(elementPointers[index], out var element))
            {
                models[index] = models[index] with { ElementTypeIndex = element };
            }
        }

        var aliasIndex = new AliasIndex(models);

        // 不动点多轮解析 generic args 与非指针恒等的嵌套元素类型：
        // 若 types[5] 为 List<Dictionary<int,string>> 且其 argv[0] 是别名指针，而 Dictionary<int,string> 排在 types[20]，
        // 单遍扫描时 models[20] 尚未填入 GenericArgumentTypeIndices 会导致别名匹配失败；多轮不动点彻底消除表序依赖。
        for (var round = 0; round < 8; round++)
        {
            var progressed = false;
            var remaining = false;
            for (var index = 0; index < count; index++)
            {
                if (elementPointers[index] != 0 && models[index].ElementTypeIndex is null)
                {
                    if (TryResolveTypeIndex(image, elementPointers[index], indexByType, models, definitions, out var resolvedElem, aliasIndex))
                    {
                        models[index] = models[index] with { ElementTypeIndex = resolvedElem };
                        aliasIndex.Register(models[index]);
                        progressed = true;
                    }
                    else
                    {
                        remaining = true;
                    }
                }

                if (genericClasses[index] != 0 && models[index].GenericArgumentTypeIndices.IsDefaultOrEmpty)
                {
                    if (TryReadGenericArguments(
                        image,
                        genericClasses[index],
                        indexByType,
                        models,
                        definitions,
                        out var arguments,
                        depth: 0,
                        aliasIndex: aliasIndex))
                    {
                        models[index] = models[index] with
                        {
                            GenericArgumentTypeIndices = arguments
                        };
                        aliasIndex.Register(models[index]);
                        progressed = true;
                    }
                    else
                    {
                        remaining = true;
                    }
                }
            }

            if (!remaining || !progressed)
            {
                break;
            }
        }

        var evidence = registration.Evidence.Add(new EvidenceRef(
            EvidenceSourceKind.Registration,
            registration.Confidence,
            "registration.types",
            $"{count} 项 Il2CppType 全部可读，其 VALUETYPE/CLASS 索引均落在 "
            + $"[0,{definitions}) 内",
            AddressStart: table.Address,
            AddressEnd: checked(
                table.Address + (ulong)(count * image.PointerSize))));

        // 若某些 types[] 项的 GenericInst.type_argv 或元素指针指向编译期在 types 表外合成的 Il2CppType*，
        // 在此处以 TryResolveOrSynthesizeTypeIndex 实时补录表外模型并回填实参下标，绝不把 GenericArgumentTypeIndices 留空。
        var modelList = new List<TypeModel>(models);
        for (var index = 0; index < count; index++)
        {
            if (elementPointers[index] != 0 && modelList[index].ElementTypeIndex is null)
            {
                if (TryResolveOrSynthesizeTypeIndex(
                    image,
                    elementPointers[index],
                    indexByType,
                    modelList,
                    definitions,
                    facts,
                    registration.Confidence,
                    evidence,
                    out var synthesizedElem,
                    aliasIndex: aliasIndex))
                {
                    modelList[index] = modelList[index] with { ElementTypeIndex = synthesizedElem };
                    aliasIndex.Register(modelList[index]);
                }
            }

            if (genericClasses[index] != 0 && modelList[index].GenericArgumentTypeIndices.IsDefaultOrEmpty)
            {
                int? Synthesize(ulong argPtr, int d) =>
                    TryResolveOrSynthesizeTypeIndex(
                        image,
                        argPtr,
                        indexByType,
                        modelList,
                        definitions,
                        facts,
                        registration.Confidence,
                        evidence,
                        out var idx,
                        d,
                        aliasIndex)
                        ? idx
                        : null;
                if (TryReadGenericArguments(
                    image,
                    genericClasses[index],
                    indexByType,
                    modelList,
                    definitions,
                    out var arguments,
                    depth: 0,
                    resolveOrSynthesize: Synthesize,
                    aliasIndex: aliasIndex))
                {
                    modelList[index] = modelList[index] with { GenericArgumentTypeIndices = arguments };
                    aliasIndex.Register(modelList[index]);
                }
            }
        }

        var bound = 0;
        for (var index = 0; index < count; index++)
        {
            if (facts.AddTypeModel(
                    new ProvenFact<TypeModel>(modelList[index], registration.Confidence, evidence)))
            {
                bound++;
            }
        }

        return bound;
    }

    private static bool TryReadType(
        IBinaryImage image,
        ulong slot,
        out int kind,
        out int attributes,
        out bool byRef,
        out ulong data)
    {
        kind = 0;
        attributes = 0;
        byRef = false;
        data = 0;
        var pointer = image.ReadRelocatedPointer(slot);
        if (pointer == 0
            || !image.TryReadUInt32(checked(pointer + (ulong)image.PointerSize), out var bits))
        {
            return false;
        }

        kind = (int)((bits >> 16) & 0xFF);
        attributes = (int)(bits & 0xFFFF);
        byRef = Il2CppTypeBitfield.IsByRef(bits, Il2CppTypeBitfield.ByRefBit(image));
        data = image.ReadRelocatedPointer(pointer);
        if (data == 0 && image.TryReadPointer(pointer, out var raw))
        {
            // 索引形态（VALUETYPE/CLASS）不会有重定位，直接取原始字。
            data = raw;
        }

        return true;
    }

    /// <summary>
    /// <c>Il2CppArrayType { const Il2CppType* etype; uint8_t rank; … }</c>。
    /// <c>etype</c> 在偏移 0，<c>rank</c> 紧跟指针之后——这份布局从 2020 到 6000
    /// 没变过（画像里的 <c>il2_cpp_array_type</c> 各版本都是 etype@0 / rank@指针宽）。
    /// </summary>
    private static bool TryReadArrayType(
        IBinaryImage image,
        ulong arrayType,
        out ulong elementType,
        out int rank)
    {
        elementType = 0;
        rank = 0;
        if (arrayType == 0)
        {
            return false;
        }

        elementType = image.ReadRelocatedPointer(arrayType);
        if (elementType == 0
            || !image.TryReadUInt32(checked(arrayType + (ulong)image.PointerSize), out var word))
        {
            return false;
        }

        rank = (int)(word & 0xFF);
        if (rank is < 1 or > MaximumArrayRank)
        {
            return false;
        }

        return true;
    }

    private static int? TryReadGenericDefinition(
        IBinaryImage image,
        ulong genericClass,
        int definitions)
    {
        if (genericClass == 0)
        {
            return null;
        }

        // 2020.1 的 Il2CppGenericClass 首字段是 4 字节 int32_t TypeDefinitionIndex（没有重定位），2020.2 起才是
        // 泛型定义的 Il2CppType*。用 TryReadUInt32 防止 +4 处 4 字节对齐填充非零时误判。
        if (!image.TryGetRelocationTarget(genericClass, out _)
            && image.TryReadUInt32(genericClass, out var index)
            && index < (uint)definitions)
        {
            return (int)index;
        }

        var definitionType = image.ReadRelocatedPointer(genericClass);
        if (definitionType == 0
            || !image.TryReadUInt32(checked(definitionType + (ulong)image.PointerSize), out var bits))
        {
            return null;
        }

        var kind = (int)((bits >> 16) & 0xFF);
        if (kind is not (ValueType or Class)
            || !image.TryReadUInt32(definitionType, out var klass))
        {
            return null;
        }

        return klass < (uint)definitions ? (int)klass : null;
    }

    /// <summary>
    /// <c>Il2CppGenericClass.context.class_inst</c> → <c>Il2CppGenericInst</c>
    /// （<c>type_argc</c> + <c>type_argv</c>）。实参是 <c>Il2CppType*</c>。
    /// 同一类型在 types 表里和 generic argv 里经常是两份 <c>Il2CppType</c>，
    /// 指针对不上表时按 kind + 类型定义对回已经进表的那一份。对不齐就整组放弃。
    /// </summary>
    private static bool TryReadGenericArguments(
        IBinaryImage image,
        ulong genericClass,
        IReadOnlyDictionary<ulong, int> indexByType,
        IReadOnlyList<TypeModel> models,
        int definitions,
        out ImmutableArray<int> arguments,
        int depth = 0,
        Func<ulong, int, int?>? resolveOrSynthesize = null,
        AliasIndex? aliasIndex = null)
    {
        arguments = [];
        if (depth > MaximumDepth)
        {
            return false;
        }

        var pointer = (ulong)image.PointerSize;
        var instance = image.ReadRelocatedPointer(checked(genericClass + pointer));
        if (instance == 0
            || !image.TryReadUInt32(instance, out var argc)
            || argc is 0 or > MaximumGenericArguments)
        {
            return false;
        }

        var argv = image.ReadRelocatedPointer(checked(instance + pointer));
        if (argv == 0)
        {
            return false;
        }

        var builder = ImmutableArray.CreateBuilder<int>((int)argc);
        for (var index = 0u; index < argc; index++)
        {
            var argument = image.ReadRelocatedPointer(checked(argv + (index * pointer)));
            if (argument == 0)
            {
                return false;
            }

            int typeIndex;
            if (resolveOrSynthesize is not null)
            {
                if (resolveOrSynthesize(argument, depth + 1) is not { } synthesized)
                {
                    return false;
                }

                typeIndex = synthesized;
            }
            else if (!TryArgumentTypeIndex(image, argument, indexByType, models, definitions, out typeIndex, depth + 1, aliasIndex))
            {
                return false;
            }

            builder.Add(typeIndex);
        }

        arguments = builder.ToImmutable();
        return true;
    }

    internal static bool TryResolveTypeIndex(
        IBinaryImage image,
        ulong argument,
        IReadOnlyDictionary<ulong, int> indexByType,
        IReadOnlyList<TypeModel> models,
        int definitions,
        out int typeIndex,
        AliasIndex? aliasIndex = null) =>
        TryArgumentTypeIndex(image, argument, indexByType, models, definitions, out typeIndex, depth: 0, aliasIndex);

    /// <summary>
    /// 解析 <c>Il2CppGenericInst.type_argv</c> 中的 <c>Il2CppType*</c>：
    /// 先查 types 表地址与结构等价别名；若该 <c>Il2CppType*</c> 是编译器在 types 表外单独合成的实例，
    /// 则实时解码并在 <paramref name="facts"/> 中补录合成 <see cref="TypeModel"/>，不再整条丢弃 <c>GenericInst</c>。
    /// </summary>
    internal static bool TryResolveOrSynthesizeTypeIndex(
        IBinaryImage image,
        ulong argument,
        Dictionary<ulong, int> indexByType,
        List<TypeModel> models,
        int definitions,
        FactDb facts,
        EvidenceConfidence confidence,
        EvidenceSet evidence,
        out int typeIndex,
        int depth = 0,
        AliasIndex? aliasIndex = null)
    {
        if (indexByType.TryGetValue(argument, out typeIndex))
        {
            return true;
        }

        if (depth > MaximumDepth || !TryReadTypeBody(image, argument, out var kind, out var attributes, out var byRef, out var data))
        {
            typeIndex = 0;
            return false;
        }

        // 先尝试复用已有 types 表项（支持结构别名）。
        if (AliasInTable(image, indexByType, models, kind, byRef, data, definitions, depth, aliasIndex) is { } aliased)
        {
            indexByType[argument] = aliased;
            typeIndex = aliased;
            return true;
        }

        int? Recurse(ulong next, int nextDepth) =>
            TryResolveOrSynthesizeTypeIndex(
                image, next, indexByType, models, definitions, facts, confidence, evidence, out var idx, nextDepth, aliasIndex)
                ? idx
                : null;

        // 解码并合成表外 Il2CppType。
        TypeModel? synthesized = null;
        var nextIndex = models.Count;
        switch (kind)
        {
            case Class or ValueType:
            {
                var def = unchecked((int)(uint)data);
                if ((uint)def < (uint)definitions)
                {
                    synthesized = new TypeModel(nextIndex, checked((byte)kind), def, null, [], Attributes: attributes, ByRef: byRef);
                }

                break;
            }
            case Var or MVar:
            {
                synthesized = new TypeModel(
                    nextIndex,
                    checked((byte)kind),
                    null,
                    null,
                    [],
                    Attributes: attributes,
                    ByRef: byRef,
                    GenericParameterIndex: unchecked((int)(uint)data));
                break;
            }
            case SzArray or Ptr or ByRefKind or CModReqd or CModOpt:
            {
                if (data != 0 && Recurse(data, depth + 1) is { } elemIdx)
                {
                    synthesized = new TypeModel(
                        nextIndex,
                        checked((byte)kind),
                        null,
                        null,
                        [],
                        Attributes: attributes,
                        ByRef: byRef,
                        ElementTypeIndex: elemIdx);
                }

                break;
            }
            case MultiDimensionalArray:
            {
                if (TryReadArrayType(image, data, out var etype, out var rank)
                    && Recurse(etype, depth + 1) is { } elemIdx)
                {
                    synthesized = new TypeModel(
                        nextIndex,
                        checked((byte)kind),
                        null,
                        null,
                        [],
                        Attributes: attributes,
                        ByRef: byRef,
                        ElementTypeIndex: elemIdx,
                        ArrayRank: rank);
                }

                break;
            }
            case GenericInstance:
            {
                var def = TryReadGenericDefinition(image, data, definitions);
                if (def is not null
                    && TryReadGenericArguments(image, data, indexByType, models, definitions, out var args, depth + 1, Recurse, aliasIndex))
                {
                    synthesized = new TypeModel(
                        nextIndex,
                        checked((byte)kind),
                        null,
                        def,
                        args,
                        Attributes: attributes,
                        ByRef: byRef);
                }

                break;
            }
            default:
            {
                if (kind is (>= 0x01 and <= 0x0E) or 0x16 or 0x18 or 0x19 or 0x1B or 0x1C)
                {
                    synthesized = new TypeModel(nextIndex, checked((byte)kind), null, null, [], Attributes: attributes, ByRef: byRef);
                }

                break;
            }
        }

        if (synthesized is null)
        {
            typeIndex = 0;
            return false;
        }

        // 可能在递归合成子实参时追加了新模型，重新按最新尾部下标落库。
        var actualIndex = models.Count;
        if (actualIndex != synthesized.Index)
        {
            synthesized = synthesized with { Index = actualIndex };
        }

        models.Add(synthesized);
        aliasIndex?.Register(synthesized);
        indexByType[argument] = actualIndex;
        facts.AddTypeModel(new ProvenFact<TypeModel>(synthesized, confidence, evidence));
        typeIndex = actualIndex;
        return true;
    }

    private static bool TryArgumentTypeIndex(
        IBinaryImage image,
        ulong argument,
        IReadOnlyDictionary<ulong, int> indexByType,
        IReadOnlyList<TypeModel> models,
        int definitions,
        out int typeIndex,
        int depth = 0,
        AliasIndex? aliasIndex = null)
    {
        if (indexByType.TryGetValue(argument, out typeIndex))
        {
            return true;
        }

        if (depth > MaximumDepth || !TryReadTypeBody(image, argument, out var kind, out _, out var byRef, out var data))
        {
            typeIndex = 0;
            return false;
        }

        var alias = AliasInTable(image, indexByType, models, kind, byRef, data, definitions, depth, aliasIndex);
        if (alias is not { } found)
        {
            typeIndex = 0;
            return false;
        }

        typeIndex = found;
        return true;
    }

    /// <summary>
    /// <c>TypeModel</c> 结构等价 O(1) 索引：替代在 100k+ <c>types[]</c> 表上逐实参 O(N) 线性扫描。
    /// </summary>
    internal sealed class AliasIndex
    {
        private readonly Dictionary<(int Kind, bool ByRef, int Primary), int> _byPrimary = new();
        private readonly Dictionary<(bool ByRef, int Element, int Rank), int> _byMdArray = new();
        private readonly Dictionary<(bool ByRef, int GenericDef, int Arity, int FirstArg), List<int>> _byGenericInst = new();
        private readonly Dictionary<(int Kind, bool ByRef), int> _bySingleton = new();

        public AliasIndex(IReadOnlyList<TypeModel> initialModels)
        {
            for (var i = 0; i < initialModels.Count; i++)
            {
                Register(initialModels[i]);
            }
        }

        public void Register(TypeModel model)
        {
            int kind = model.Kind;
            switch (kind)
            {
                case Class or ValueType:
                    if (model.TypeDefinitionIndex is { } td)
                    {
                        _byPrimary.TryAdd((kind, model.ByRef, td), model.Index);
                    }

                    break;
                case Var or MVar:
                    if (model.GenericParameterIndex is { } gp)
                    {
                        _byPrimary.TryAdd((kind, model.ByRef, gp), model.Index);
                    }

                    break;
                case SzArray or Ptr or ByRefKind or CModReqd or CModOpt:
                    if (model.ElementTypeIndex is { } elem)
                    {
                        _byPrimary.TryAdd((kind, model.ByRef, elem), model.Index);
                    }

                    break;
                case MultiDimensionalArray:
                    if (model.ElementTypeIndex is { } mdElem && model.ArrayRank > 0)
                    {
                        _byMdArray.TryAdd((model.ByRef, mdElem, model.ArrayRank), model.Index);
                    }

                    break;
                case GenericInstance:
                    if (model.GenericDefinitionIndex is { } gdef && !model.GenericArgumentTypeIndices.IsDefaultOrEmpty)
                    {
                        var key = (model.ByRef, gdef, model.GenericArgumentTypeIndices.Length, model.GenericArgumentTypeIndices[0]);
                        if (!_byGenericInst.TryGetValue(key, out var slots))
                        {
                            _byGenericInst[key] = slots = [];
                        }

                        if (!slots.Contains(model.Index))
                        {
                            slots.Add(model.Index);
                        }
                    }

                    break;
                default:
                    if (kind is (>= 0x01 and <= 0x0E) or 0x16 or 0x18 or 0x19 or 0x1B or 0x1C)
                    {
                        _bySingleton.TryAdd((kind, model.ByRef), model.Index);
                    }

                    break;
            }
        }

        public int? FindPrimary(int kind, bool byRef, int primary) =>
            _byPrimary.TryGetValue((kind, byRef, primary), out var slot) ? slot : null;

        public int? FindMdArray(bool byRef, int elementIndex, int rank) =>
            _byMdArray.TryGetValue((byRef, elementIndex, rank), out var slot) ? slot : null;

        public int? FindGenericInst(bool byRef, int genericDef, ImmutableArray<int> expectedArgs, IReadOnlyList<TypeModel> models)
        {
            if (expectedArgs.IsDefaultOrEmpty
                || !_byGenericInst.TryGetValue((byRef, genericDef, expectedArgs.Length, expectedArgs[0]), out var slots))
            {
                return null;
            }

            int? best = null;
            foreach (var slot in slots)
            {
                if ((uint)slot >= (uint)models.Count)
                {
                    continue;
                }

                var model = models[slot];
                if (!model.GenericArgumentTypeIndices.IsDefault
                    && model.GenericArgumentTypeIndices.SequenceEqual(expectedArgs)
                    && (best is null || slot < best.Value))
                {
                    best = slot;
                }
            }

            return best;
        }

        public int? FindSingleton(int kind, bool byRef) =>
            _bySingleton.TryGetValue((kind, byRef), out var slot) ? slot : null;
    }

    /// <summary>
    /// generic argv 里的 <c>Il2CppType</c> 不在 types 表中时，按完整结构等价匹配表里已解码的那一项：
    /// <c>Class/ValueType</c> 比对 <c>TypeDefinitionIndex</c>，<c>Var/MVar</c> 比对 <c>GenericParameterIndex</c>，
    /// <c>SzArray/Ptr/ByRef/CMod</c> 递归比对 <c>ElementTypeIndex</c>，<c>Array</c> 额外比对 <c>ArrayRank</c>，
    /// <c>GenericInstance</c> 比对泛型定义与全部实参列表；绝不再把复合类型错误别名到第一个同 Kind 槽位。
    /// </summary>
    private static int? AliasInTable(
        IBinaryImage image,
        IReadOnlyDictionary<ulong, int> indexByType,
        IReadOnlyList<TypeModel> models,
        int kind,
        bool byRef,
        ulong data,
        int definitions,
        int depth,
        AliasIndex? aliasIndex = null)
    {
        switch (kind)
        {
            case Class or ValueType:
            {
                var expected = unchecked((int)(uint)data);
                if ((uint)expected >= (uint)definitions)
                {
                    return null;
                }

                if (aliasIndex is not null)
                {
                    return aliasIndex.FindPrimary(kind, byRef, expected);
                }

                for (var slot = 0; slot < models.Count; slot++)
                {
                    var model = models[slot];
                    if (model.Kind == kind && model.ByRef == byRef && model.TypeDefinitionIndex == expected)
                    {
                        return slot;
                    }
                }

                return null;
            }
            case Var or MVar:
            {
                var paramIndex = unchecked((int)(uint)data);
                if (aliasIndex is not null)
                {
                    return aliasIndex.FindPrimary(kind, byRef, paramIndex);
                }

                for (var slot = 0; slot < models.Count; slot++)
                {
                    var model = models[slot];
                    if (model.Kind == kind && model.ByRef == byRef && model.GenericParameterIndex == paramIndex)
                    {
                        return slot;
                    }
                }

                return null;
            }
            case SzArray or Ptr or ByRefKind or CModReqd or CModOpt:
            {
                if (data == 0
                    || !TryArgumentTypeIndex(image, data, indexByType, models, definitions, out var elemIdx, depth + 1, aliasIndex))
                {
                    return null;
                }

                if (aliasIndex is not null)
                {
                    return aliasIndex.FindPrimary(kind, byRef, elemIdx);
                }

                for (var slot = 0; slot < models.Count; slot++)
                {
                    var model = models[slot];
                    if (model.Kind == kind && model.ByRef == byRef && model.ElementTypeIndex == elemIdx)
                    {
                        return slot;
                    }
                }

                return null;
            }
            case MultiDimensionalArray:
            {
                if (!TryReadArrayType(image, data, out var etype, out var rank)
                    || !TryArgumentTypeIndex(image, etype, indexByType, models, definitions, out var elemIdx, depth + 1, aliasIndex))
                {
                    return null;
                }

                if (aliasIndex is not null)
                {
                    return aliasIndex.FindMdArray(byRef, elemIdx, rank);
                }

                for (var slot = 0; slot < models.Count; slot++)
                {
                    var model = models[slot];
                    if (model.Kind == kind
                        && model.ByRef == byRef
                        && model.ElementTypeIndex == elemIdx
                        && model.ArrayRank == rank)
                    {
                        return slot;
                    }
                }

                return null;
            }
            case GenericInstance:
            {
                var expectedDef = TryReadGenericDefinition(image, data, definitions);
                if (expectedDef is null
                    || !TryReadGenericArguments(image, data, indexByType, models, definitions, out var expectedArgs, depth + 1, aliasIndex: aliasIndex))
                {
                    return null;
                }

                if (aliasIndex is not null)
                {
                    return aliasIndex.FindGenericInst(byRef, expectedDef.Value, expectedArgs, models);
                }

                for (var slot = 0; slot < models.Count; slot++)
                {
                    var model = models[slot];
                    if (model.Kind == kind
                        && model.ByRef == byRef
                        && model.GenericDefinitionIndex == expectedDef
                        && !model.GenericArgumentTypeIndices.IsDefault
                        && model.GenericArgumentTypeIndices.SequenceEqual(expectedArgs))
                    {
                        return slot;
                    }
                }

                return null;
            }
            default:
            {
                // 仅对无附加负载的基元/单态种类（Void..String, TypedByRef, IntPtr, UIntPtr, FnPtr, Object）按 (Kind, ByRef) 别名。
                if (kind is not ((>= 0x01 and <= 0x0E) or 0x16 or 0x18 or 0x19 or 0x1B or 0x1C))
                {
                    return null;
                }

                if (aliasIndex is not null)
                {
                    return aliasIndex.FindSingleton(kind, byRef);
                }

                for (var slot = 0; slot < models.Count; slot++)
                {
                    var model = models[slot];
                    if (model.Kind == kind && model.ByRef == byRef)
                    {
                        return slot;
                    }
                }

                return null;
            }
        }
    }

    private static bool TryReadTypeBody(
        IBinaryImage image,
        ulong typeAddress,
        out int kind,
        out int attributes,
        out bool byRef,
        out ulong data)
    {
        kind = 0;
        attributes = 0;
        byRef = false;
        data = 0;
        if (typeAddress == 0
            || !image.TryReadUInt32(checked(typeAddress + (ulong)image.PointerSize), out var bits))
        {
            return false;
        }

        kind = (int)((bits >> 16) & 0xFF);
        attributes = (int)(bits & 0xFFFF);
        byRef = Il2CppTypeBitfield.IsByRef(bits, Il2CppTypeBitfield.ByRefBit(image));
        data = image.ReadRelocatedPointer(typeAddress);
        if (data == 0 && image.TryReadPointer(typeAddress, out var raw))
        {
            data = raw;
        }

        return true;
    }
}
