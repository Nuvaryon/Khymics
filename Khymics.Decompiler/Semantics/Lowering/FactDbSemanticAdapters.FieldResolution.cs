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

public sealed partial class FactDbSemanticAdapters
{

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
            loadedInMethod = new ConcurrentDictionary<(SsaValueId Value, int Depth), TypeKey?>();
            _loadedFieldTypes[method] = loadedInMethod;
        }

        var key = (value, depth);
        if (loadedInMethod.TryGetValue(key, out var cached))
        {
            return cached;
        }

        var resolved = LoadedFieldTypeCore(method, value, depth);
        loadedInMethod.TryAdd(key, resolved);
        return resolved;
    }

    /// <summary>
    /// 读出来的是字段的字节，不是字段的地址。引用字段读出来就是对象指针，宿主是字段类型；值类型字段读进寄存器的是
    /// 值的一段（ldp 的第 k 个输出是 [k·lane, (k+1)·lane)），拿它当基址时指向的是那一段上的引用字段，不是这个值类型。
    /// </summary>
    private TypeKey? LoadedWordType(SsaOperation load, SsaValueId value, FieldOffsetBinding binding)
    {
        var lane = load.Outputs.IndexOf(value);
        var ptrSize = TargetPointerSize;
        if (binding.FieldType is not TypeConstraint.ManagedValue { Type: { } valueType })
        {
            // `ldp x8, x20, [x0, #0x20]`：第二格是下一个字段，不是这个字段（曾把 x20 当成 scr 的类型，`ldr s2, [x20, #0x10]` 认成 m_CachedPtr）。
            return lane <= 0
                ? ManagedTypeOf(binding.FieldType)
                : FindInstanceField(binding.Field.DeclaringType, binding.Offset + lane * (long)ptrSize) is { Type: var next } ? ManagedTypeOf(next) : null;
        }

        var size = TryAttributeInt(load, "size", out var accessSize) ? accessSize : 0;
        var laneWidth = load.Attributes?.ContainsKey("pair") == true ? size / 2 : size;
        return lane >= 0 && laneWidth == ptrSize && ReferenceWordOf(valueType, lane * (long)ptrSize) is { Type: { } pointee }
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
            var byType = _fieldsByDeclaringType.GetOrAdd(matched, static items => items.ToLookup(field => field.Value.DeclaringTypeIndex));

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

        var byUnresolved = _fieldsByUnresolvedType.GetOrAdd(matched, static _ => new ConcurrentDictionary<TypeKey, ProvenFact<FieldDefinition>[]>());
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
        byUnresolved.TryAdd(expected, resolvedUnresolved);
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
        _typeChainIndices.TryAdd(index, result);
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
            _instanceFieldsAt.TryAdd(offset, fields);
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

    private IReadOnlyDictionary<(int Type, string Field), MethodKey> CurrentInlinedGetters()
    {
        var shared = SharedIndexes();
        var tCount = _facts.Types.Count;
        var fCount = _facts.Fields.Count;
        var mCount = _facts.Methods.Count;
        var existing = Volatile.Read(ref shared.InlinedGetters);
        if (existing is not null
            && existing.TypesCount == tCount
            && existing.FieldsCount == fCount
            && existing.MethodsCount == mCount)
        {
            return existing.Map;
        }

        var built = new InlinedAccessorMapSnapshot(tCount, fCount, mCount, BuildInlinedGetters());
        Volatile.Write(ref shared.InlinedGetters, built);
        return built.Map;
    }

    private IReadOnlyDictionary<(int Type, string Field), MethodKey> CurrentInlinedSetters()
    {
        var shared = SharedIndexes();
        var tCount = _facts.Types.Count;
        var fCount = _facts.Fields.Count;
        var mCount = _facts.Methods.Count;
        var existing = Volatile.Read(ref shared.InlinedSetters);
        if (existing is not null
            && existing.TypesCount == tCount
            && existing.FieldsCount == fCount
            && existing.MethodsCount == mCount)
        {
            return existing.Map;
        }

        var built = new InlinedAccessorMapSnapshot(tCount, fCount, mCount, BuildInlinedSetters());
        Volatile.Write(ref shared.InlinedSetters, built);
        return built.Map;
    }

    private IReadOnlyDictionary<long, ProvenFact<FieldDefinition>[]> CurrentInstanceFieldsByOffset()
    {
        var shared = SharedIndexes();
        var version = _facts.Fields.Count;
        var pointerSize = TargetPointerSize;
        var existing = Volatile.Read(ref shared.InstanceFields);
        if (existing is not null && existing.Version == version && existing.PointerSize == pointerSize)
        {
            return existing.Map;
        }

        IReadOnlyDictionary<long, ProvenFact<FieldDefinition>[]> built = _facts.Fields
            .Where(entry => entry.Value.Value.Offset is not null && !IsStaticField(entry.Value.Value))
            // **按字段索引（元数据顺序）排序后再分组**：`_facts.Fields` 是惰性填充的表，
            // 直接枚举 `.Values` 得到的是"桶序 + 插入历史"序 ⇒ 同偏移的候选顺序会随哈希实现/填充历史变化，
            // 进而在"取首/取唯一候选"处改变结果（实测：仅换哈希实现，g3 就差 1 条）。
            // 排序键是元数据里的字段索引 ⇒ 稳定、可复现，与哈希实现和运行环境无关。
            .OrderBy(entry => entry.Key)
            .Select(entry => entry.Value)
            .GroupBy(field => EffectiveInstanceOffset(field.Value))
            .ToDictionary(group => group.Key, group => group.ToArray());
        var snapshot = new InstanceFieldsByOffsetSnapshot(version, pointerSize, built);
        Volatile.Write(ref shared.InstanceFields, snapshot);
        return snapshot.Map;
    }

    private ProvenFact<FieldDefinition>[] FieldsAtStoredOffset(long offset) =>
        CurrentInstanceFieldsByOffset().GetValueOrDefault(offset, []);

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
        long delta = 0;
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
                var totalPhi = (long)offset + mergedDelta + delta;
                return totalPhi is >= int.MinValue and <= int.MaxValue
                    ? (host, (int)totalPhi)
                    : null;
            }

            if (definition is { Opcode: MachineOpcode.Subtract, Inputs.Length: 2 } sub
                && ConstantLong(method, sub.Inputs[1]) is { } subRight)
            {
                delta = unchecked(delta - subRight);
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
                delta = unchecked(delta + right);
            }
            else if (ConstantLong(method, add.Inputs[0]) is { } left)
            {
                next = add.Inputs[1];
                delta = unchecked(delta + left);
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
        var total = (long)offset + delta;
        return total is >= int.MinValue and <= int.MaxValue
            ? (current, (int)total)
            : null;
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
    private readonly ConcurrentDictionary<FieldKey, (TypeConstraint? Agreed, int Count)> _containerElements = new(FieldKey.ByDeclaringAndName);

    /// <summary>登记一次容器写入（`Add(x)` / `set_Item(k, x)` / `Enqueue` / `Push`）。</summary>
    public void ObserveContainerElement(FieldKey container, TypeConstraint element)
    {
        if (element is not TypeConstraint.ManagedReference { Type: not null })
        {
            return;
        }

        _containerElements.AddOrUpdate(
            container,
            _ => (element, 1),
            (_, observed) =>
            {
                var agreed = observed.Agreed is { } previous
                    && TypeConstraintShape.Same(previous, element)
                        ? previous
                        : null;
                return (agreed, observed.Count + 1);
            });
    }

    /// <summary>容器字段的元素类型：所有写入一致（≥1）才认。</summary>
    public TypeConstraint? ContainerElementTypeOf(FieldKey container) =>
        _containerElements.TryGetValue(container, out var observed)
        && observed.Agreed is { } agreed
            ? agreed
            : null;

    /// <summary>字段在实例里的存储宽度（字节）：引用按指针宽度；值类型按未装箱体积。</summary>
    private int? FieldStoredWidth(FieldDefinition field)
    {
        if (field.TypeIndex is not { } index)
        {
            return null;
        }

        return ResolveType(index, null) switch
        {
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => TargetPointerSize,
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
            : TargetPointerSize * 2L;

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

    private MethodsByAddressBundle CurrentMethodsByAddressBundle()
    {
        var shared = SharedIndexes();
        var version = _facts.Methods.Count;
        var existing = Volatile.Read(ref shared.MethodsByAddress);
        if (existing is not null && existing.Version == version)
        {
            return existing;
        }

        var grouped = new Dictionary<ulong, List<ProvenFact<MethodDefinition>>>();
        foreach (var candidate in _facts.Methods.Values)
        {
            if (candidate.Value.NativeAddress is not > 0)
            {
                continue;
            }

            var native = candidate.Value.NativeAddress.Value;
            if (!grouped.TryGetValue(native, out var list))
            {
                list = [];
                grouped[native] = list;
            }

            list.Add(candidate);
        }

        var unique = new Dictionary<ulong, ProvenFact<MethodDefinition>>();
        var multi = new Dictionary<ulong, ProvenFact<MethodDefinition>[]>();
        var all = new Dictionary<ulong, ProvenFact<MethodDefinition>[]>(grouped.Count);
        foreach (var (native, list) in grouped)
        {
            var array = list.ToArray();
            all[native] = array;
            if (array.Length == 1)
            {
                unique[native] = array[0];
            }
            else
            {
                multi[native] = array;
            }
        }

        var built = new MethodsByAddressBundle(version, unique, multi, all);
        Volatile.Write(ref shared.MethodsByAddress, built);
        return built;
    }

    /// <summary>
    /// 入口地址唯一对应一个方法定义的那些；同址多个说明信息不足，不予收录。
    /// </summary>
    private IReadOnlyDictionary<ulong, ProvenFact<MethodDefinition>> MethodsByAddress() =>
        CurrentMethodsByAddressBundle().Unique;

    // 与流水线同一张目录表的 token 索引：script.json 记录（全镜像）→ MethodDefinition。
    private IReadOnlyDictionary<(string Image, uint Token), ProvenFact<MethodDefinition>> MethodsByTokenAndImage()
    {
        var shared = SharedIndexes();
        var version = _facts.Methods.Count;
        var existing = Volatile.Read(ref shared.MethodsByTokenAndImage);
        if (existing is not null && existing.Version == version)
        {
            return existing.Map;
        }

        IReadOnlyDictionary<(string Image, uint Token), ProvenFact<MethodDefinition>> built = _facts.Methods
            .Values
            .Where(fact => fact.Value.Token is { } token and not 0)
            .GroupBy(fact => (
                TypeKeyFor(fact.Value.DeclaringTypeIndex)?.Assembly ?? string.Empty,
                fact.Value.Token!.Value))
            .Where(group => group.Count() == 1)
            .ToDictionary(group => group.Key, group => group.First());
        var snapshot = new MethodsByTokenAndImageSnapshot(version, built);
        Volatile.Write(ref shared.MethodsByTokenAndImage, snapshot);
        return snapshot.Map;
    }

    // 同址多方法（泛型实例化共享代码最常见）：唯一表把整组剔了，调用目标查不到。
    // 保留多义组，让约束可以按"任一候选相容"放宽。
    private IReadOnlyDictionary<ulong, ProvenFact<MethodDefinition>[]> MethodsByAddressMulti() =>
        CurrentMethodsByAddressBundle().Multi;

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
            if (_abiDescriptor.IsStackPointerRegister(method.Values.GetValueOrDefault(current)?.Variable))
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
        _typeChains.TryAdd(type, result);
        return result;
    }

    private TypeDefinitionsSnapshot GetTypeDefinitionsSnapshot()
    {
        var shared = SharedIndexes();
        var version = _facts.Types.Count;
        var existing = Volatile.Read(ref shared.TypeDefinitions);
        if (existing is not null && existing.Version == version)
        {
            return existing;
        }

        var map = new Dictionary<string, int>(StringComparer.Ordinal);
        var ambiguous = new HashSet<string>(StringComparer.Ordinal);
        foreach (var definition in _facts.Types.Values)
        {
            var name = $"{definition.Value.Namespace}.{definition.Value.Name}";
            if (!map.TryAdd(name, definition.Value.Index))
            {
                // 嵌套类型的短名：List<T>.Enumerator / Dictionary<K,V>.Enumerator 在这张表里同名，
                // 先到的那个赢。需要唯一性的调用方（泛型布局）看这张表拒绝。
                ambiguous.Add(name);

                // 嵌套类型在 metadata 里命名空间也是空的，短名键会被它先占住（colordots 的顶层 Node 撞上
                // ConcurrentDictionary`2/Node，字段候选筛成了别人的 _value）。嵌套类型按下面带外层的键登记，
                // 带空命名空间来查的是顶层那个：让给同名的顶层类型。
                if (definition.Value.DeclaringTypeIndex is not { } own || own == definition.Value.Index)
                {
                    if (_facts.Types.TryGetValue(map[name], out var holder)
                        && holder.Value.DeclaringTypeIndex is { } holderOuter
                        && holderOuter != holder.Value.Index)
                    {
                        map[name] = definition.Value.Index;
                    }
                }
            }

            // 嵌套类型另按"外层全名.短名"登记一份（TypeKeyFor 给的就是这种键），这一形式不撞车。
            if (definition.Value.DeclaringTypeIndex is { } outer
                && outer != definition.Value.Index
                && TypeKeyFor(definition.Value.Index) is { } nestedKey)
            {
                map.TryAdd($"{nestedKey.Namespace}.{nestedKey.Name}", definition.Value.Index);
            }

            var generic = CompilerGeneratedNames.GenericDefinitionName(definition.Value.Name);
            if (!string.Equals(generic, definition.Value.Name, StringComparison.Ordinal))
            {
                map.TryAdd(
                    $"{definition.Value.Namespace}.{generic}",
                    definition.Value.Index);
            }
        }

        var built = new TypeDefinitionsSnapshot(version, map, ambiguous);
        Volatile.Write(ref shared.TypeDefinitions, built);
        return built;
    }

    /// <summary>同名类型定义不止一个时为真（嵌套类型的短名）。</summary>
    private bool IsAmbiguousTypeName(TypeKey type) =>
        GetTypeDefinitionsSnapshot().Ambiguous.Contains($"{type.Namespace}.{type.Name}");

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
        var definitions = GetTypeDefinitionsSnapshot().Map;
        var exact = $"{type.Namespace}.{type.Name}";
        if (definitions.TryGetValue(exact, out var index))
        {
            return index;
        }

        var canonical = CompilerGeneratedNames.GenericDefinitionName(type.Name);
        if (!string.Equals(canonical, type.Name, StringComparison.Ordinal)
            && definitions.TryGetValue($"{type.Namespace}.{canonical}", out index))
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

    private sealed record TypesMatchingSnapshot(
        int Version,
        ConcurrentDictionary<(TypeKey Owner, TypeKey? Context), TypeDefinition[]> Matching,
        ConcurrentDictionary<TypeKey, TypeDefinition[]> NamedLike);

    private TypesMatchingSnapshot CurrentTypesMatchingSnapshot()
    {
        var shared = SharedIndexes();
        var version = _facts.Types.Count;
        var current = Volatile.Read(ref shared.TypesMatching);
        if (current is not null && current.Version == version)
        {
            return current;
        }

        var next = new TypesMatchingSnapshot(
            version,
            new ConcurrentDictionary<(TypeKey Owner, TypeKey? Context), TypeDefinition[]>(),
            new ConcurrentDictionary<TypeKey, TypeDefinition[]>());
        Volatile.Write(ref shared.TypesMatching, next);
        return next;
    }

    private sealed record TypeStemIndex(
        int Version,
        Dictionary<string, int[]> ByStem);

    private sealed record FieldsByTypeIndex(
        int Version,
        Dictionary<int, ProvenFact<FieldDefinition>[]> ByType);

    private TypeStemIndex CurrentTypeStemIndex()
    {
        var shared = SharedIndexes();
        var version = _facts.Types.Count;
        var current = Volatile.Read(ref shared.TypeStems);
        if (current is not null && current.Version == version)
        {
            return current;
        }

        var buckets = new Dictionary<string, List<int>>(StringComparer.Ordinal);
        foreach (var (typeIndex, fact) in _facts.Types)
        {
            var stem = CompilerGeneratedNames.TypeStemKey(fact.Value.Name);
            if (!buckets.TryGetValue(stem, out var list))
            {
                list = [];
                buckets[stem] = list;
            }

            list.Add(typeIndex);
        }

        var built = new TypeStemIndex(
            version,
            buckets.ToDictionary(pair => pair.Key, pair => pair.Value.ToArray(), StringComparer.Ordinal));
        Volatile.Write(ref shared.TypeStems, built);
        return built;
    }

    private FieldsByTypeIndex CurrentFieldsByTypeIndex()
    {
        var shared = SharedIndexes();
        var version = _facts.Fields.Count;
        var current = Volatile.Read(ref shared.FieldsByType);
        if (current is not null && current.Version == version)
        {
            return current;
        }

        var buckets = new Dictionary<int, List<ProvenFact<FieldDefinition>>>();
        foreach (var fact in _facts.Fields.Values)
        {
            var owner = fact.Value.DeclaringTypeIndex;
            if (!buckets.TryGetValue(owner, out var list))
            {
                list = [];
                buckets[owner] = list;
            }

            list.Add(fact);
        }

        current = new FieldsByTypeIndex(
            version,
            buckets.ToDictionary(pair => pair.Key, pair => pair.Value.ToArray()));
        Volatile.Write(ref shared.FieldsByType, current);
        return current;
    }

    TypeKey? IInstanceFieldLookup.CommonSupertype(IReadOnlyList<TypeKey> types, TypeKey? contextDeclaringType) =>
        CommonSupertype(types, contextDeclaringType, null);

    private ProvenFact<FieldDefinition>[] FieldsOfType(int declaringTypeIndex) =>
        CurrentFieldsByTypeIndex().ByType.TryGetValue(declaringTypeIndex, out var fields) ? fields : [];

    /// <summary>
    /// 按括号深度感知的归一化词干索引精确收窄 <see cref="MatchesOwner"/> 的候选集合：
    /// 包括尖括号泛型实参内含 <c>.</c> / <c>+</c> 的闭合类型（如 <c>&lt;&gt;f__AnonymousType0&lt;System.String, ...&gt;</c>）
    /// 也直接命中 O(1) 词干桶，彻底消除 46,000+ 类型的全表线性扫描。
    /// </summary>
    private IEnumerable<ProvenFact<TypeDefinition>> CandidateTypesFor(TypeKey owner)
    {
        var name = owner.Name;
        var index = CurrentTypeStemIndex();
        var primary = CompilerGeneratedNames.TypeStemKey(name.Length > 0 ? name : owner.FullName);
        if (name.Length > 0 && name[^1] == '.')
        {
            var trimmed = CompilerGeneratedNames.TypeStemKey(name.TrimEnd('.'));
            if (!string.Equals(trimmed, primary, StringComparison.Ordinal))
            {
                return CombineTypeBuckets(index, primary, trimmed);
            }
        }

        return index.ByStem.TryGetValue(primary, out var ids)
            ? FetchTypes(ids)
            : [];
    }

    private IEnumerable<ProvenFact<TypeDefinition>> FetchTypes(int[] ids)
    {
        foreach (var id in ids)
        {
            if (_facts.Types.TryGetValue(id, out var fact))
            {
                yield return fact;
            }
        }
    }

    private IEnumerable<ProvenFact<TypeDefinition>> CombineTypeBuckets(TypeStemIndex index, string first, string second)
    {
        var seen = new HashSet<int>();
        if (index.ByStem.TryGetValue(first, out var firstIds))
        {
            foreach (var id in firstIds)
            {
                if (seen.Add(id) && _facts.Types.TryGetValue(id, out var fact))
                {
                    yield return fact;
                }
            }
        }

        if (index.ByStem.TryGetValue(second, out var secondIds))
        {
            foreach (var id in secondIds)
            {
                if (seen.Add(id) && _facts.Types.TryGetValue(id, out var fact))
                {
                    yield return fact;
                }
            }
        }
    }

    /// <summary>忽略程序集、只按名字 / 命名空间匹配的全部类型定义（记忆化，同上）。</summary>
    private TypeDefinition[] TypesNamedLike(TypeKey owner)
    {
        var snapshot = CurrentTypesMatchingSnapshot();
        var key = owner with { Assembly = string.Empty };
        if (snapshot.NamedLike.TryGetValue(key, out var cached))
        {
            return cached;
        }

        var computed = CandidateTypesFor(key)
            .Where(fact => fact.CanRewrite && MatchesOwner(fact.Value, key))
            .Select(fact => fact.Value)
            .ToArray();
        snapshot.NamedLike.TryAdd(key, computed);
        return computed;
    }

    /// <summary>
    /// 按名字在全部类型里筛一遍是 O(类型数) 的字符串比较；字段 / 体积查询在大方法里会
    /// 调它几十万次（每个未收的 load 都要按候选 owner 查一次）。同一个 (owner, context) 的
    /// 答案在类型表不变时不变，记住即可；类型表的条数一变就整体作废。
    /// </summary>
    private TypeDefinition[] TypesMatching(TypeKey owner, TypeKey? contextDeclaringType)
    {
        var snapshot = CurrentTypesMatchingSnapshot();
        var key = (owner, contextDeclaringType);
        if (snapshot.Matching.TryGetValue(key, out var cached))
        {
            return cached;
        }

        var computed = TypesMatchingUncached(owner, contextDeclaringType);
        snapshot.Matching.TryAdd(key, computed);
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
            if (CandidateTypesFor(definition).Any(fact => fact.CanRewrite && MatchesOwner(fact.Value, definition)))
            {
                owner = definition;
            }
        }

        var types = CandidateTypesFor(owner)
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
        var segments = CompilerGeneratedNames.SplitTopLevelTypeSegments(owner.Name, splitPlus: true);
        if (segments.Count < 2)
        {
            return false;
        }

        var allowStrippedArity = owner.IsConstructed || CompilerGeneratedNames.LooksLikeCompilerGeneratedType(owner.Name);
        var current = fact;
        for (var i = segments.Count - 1; i >= 0; i--)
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
            || TryAttributeInt(load, "size", out var size) && size != TargetPointerSize)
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
            var maxDirectAggregateBytes = _abiDescriptor.Abi.ToSpec().MaxDirectAggregateReturnBytes;
            var ptrSize = TargetPointerSize;
            if (parameter.Type is TypeConstraint.ManagedValue { Type: { } valueType }
                && TryClassifyValueTypeReturn(parameter.Type) is { } abi
                && (abi.IsHomogeneousAggregate || abi.Size <= maxDirectAggregateBytes))
            {
                for (var word = 0; word < parameter.ComponentValues.Length; word++)
                {
                    if (ReferenceWordOf(valueType, word * (long)ptrSize) is { } reference)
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

    private (int Version, IReadOnlyDictionary<ulong, ProvenFact<MethodDefinition>[]> Map) AllMethodsByAddressSnapshot()
    {
        var bundle = CurrentMethodsByAddressBundle();
        return (bundle.Version, bundle.All);
    }

    /// <summary>
    /// 按机器地址找方法定义。全表线性扫是 O(方法数)，每个调用点都要查一次（φ 合并给每路输入
    /// 定类别时还会再查），一个几百个调用的构造函数就是几分钟；按地址建一次索引，方法表条数变了再重建。
    /// </summary>
    private ProvenFact<MethodDefinition>[] MethodsAtAddress(ulong address) =>
        CurrentMethodsByAddressBundle().All.TryGetValue(address, out var matches) ? matches : [];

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
        return (_abiClassifier.TryMapCallArguments(
                    isStatic,
                    abiTypes,
                    returnsThroughSharedBuffer: false,
                    out _,
                    out _,
                    out var directRuntimeInput,
                    out _,
                    out _,
                    out _)
                && directRuntimeInput == input)
            || (_abiClassifier.TryMapCallArguments(
                    isStatic,
                    abiTypes,
                    returnsThroughSharedBuffer: true,
                    out _,
                    out _,
                    out var sharedRuntimeInput,
                    out _,
                    out _,
                    out _)
                && sharedRuntimeInput == input);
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
        var seen = new HashSet<(SsaValueId Value, bool IsSlot)>();
        foreach (var existing in visited)
        {
            seen.Add((existing, false));
        }

        var pending = new Stack<(SsaValueId Value, bool IsSlot)>();
        pending.Push((value, false));
        while (pending.TryPop(out var item))
        {
            if (!seen.Add(item))
            {
                continue;
            }

            if (Producer(method, item.Value) is not { } producer)
            {
                return false;
            }

            if (producer.Opcode == MachineOpcode.Phi)
            {
                if (producer.PhiInputs.IsDefaultOrEmpty)
                {
                    return false;
                }

                foreach (var phiInput in producer.PhiInputs)
                {
                    pending.Push((phiInput.Value, item.IsSlot));
                }

                continue;
            }

            // 几条路各取各的 GOT 项（usage 槽的地址），汇合之后读一次：读的是 φ 出来的槽地址，每一路都得是方法 usage 的槽。
            if (!item.IsSlot
                && producer.Opcode == MachineOpcode.Load
                && (!TryAttributeInt(producer, "displacement", out var displacement) || displacement == 0)
                && AddressInputOf(method, producer) is { } address
                && Producer(method, address) is { Opcode: MachineOpcode.Phi } slots)
            {
                if (slots.PhiInputs.IsDefaultOrEmpty)
                {
                    return false;
                }

                foreach (var slotInput in slots.PhiInputs)
                {
                    pending.Push((slotInput.Value, true));
                }

                continue;
            }

            // 读出来的才是 MethodInfo*；GOT 读出的槽地址（IsSlotAddress）按 item.IsSlot 精确匹配。
            if (ResolveUsage(method, producer) is not
                {
                    CanRewrite: true,
                    Value:
                    {
                        IsSlotAddress: var isSlot,
                        Kind: MetadataUsageKind.Method,
                        Method: { Token: { } token, Name: var name } generic
                    }
                }
                || isSlot != item.IsSlot
                || !generic.IsConstructed)
            {
                return false;
            }

            definitions.Add((token, SharedGenericUseFolding.MethodDefinitionName(name)));
            instances.Add(generic);
        }

        return true;
    }
}
