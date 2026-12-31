using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 值特化的方法体（泛型定义没有引用共享体、也没有完全共享体时取的那一份，<c>TweenerCore&lt;Color, Color, ColorOptions&gt;.DoStartup</c>）：
/// 体里的类型按定义视图写（形参、RGCTX 都解成按位置命名的类型形参 <c>T</c> / <c>T1</c>…），可机器码是按这份实例的布局编的。
/// 布局照定义视图按引用共享实例排，<c>T1 = Color</c> 时后面的字段整段错位：<c>getter@0x140</c> 被叫成 <c>tweenPlugin</c>（静默错码）。
/// 分析这份体期间，布局查询里写成本体类型形参的那几位按实例实参代换后算偏移和体积，字段类型仍报定义里的（不把 Color 混进泛型定义的体）。
/// </summary>
public sealed partial class FactDbSemanticAdapters
{
    private sealed class BodyInstanceState
    {
        public (ImmutableArray<TypeKey> Class, ImmutableArray<TypeKey> Method)? Instance;
        public IReadOnlyDictionary<string, ImmutableArray<TypeKey>>? PrintedArguments;
        public System.Collections.Concurrent.ConcurrentDictionary<TypeKey, TypeKey> Canonical = new();
    }

    /// <summary>正在分析的值特化实例（AsyncLocal 隔离，支持并发导出）：同时保留类级 VAR、方法级 MVAR 闭合实参与体打印形上下文。</summary>
    private readonly AsyncLocal<BodyInstanceState?> _bodyStateSlot = new();

    private (ImmutableArray<TypeKey> Class, ImmutableArray<TypeKey> Method)? _bodyInstance =>
        _bodyStateSlot.Value?.Instance;

    private IReadOnlyDictionary<string, ImmutableArray<TypeKey>>? _bodyPrintedArguments =>
        _bodyStateSlot.Value?.PrintedArguments;

    private System.Collections.Concurrent.ConcurrentDictionary<TypeKey, TypeKey>? _canonicalInBody =>
        _bodyStateSlot.Value?.Canonical;

    private readonly System.Collections.Concurrent.ConcurrentDictionary<(TypeKey Open, TypeKey Closed, bool Value), GenericValueLayoutInfo?> _instanceViewLayouts = new();

    /// <summary>
    /// 分析 <paramref name="classArguments"/> / <paramref name="methodArguments"/>（Il2CppType 下标）这份实例的方法体期间生效。
    /// 只认值特化体：实参里有值类型、没有完全共享占位（完全共享体的布局运行期才定，引用共享体的就是定义视图那份）。
    /// </summary>
    internal IDisposable AnalyzingInstance(ImmutableArray<int> classArguments, ImmutableArray<int> methodArguments)
    {
        var previous = _bodyStateSlot.Value;
        // 先算完再原子切换，避免 BodyPrintedArguments 抛错时残留脏实例状态，且重入时完整保留外层状态。
        var nextInstance = ValueSpecializedArguments(classArguments, methodArguments);
        var nextPrinted = BodyPrintedArguments(classArguments, methodArguments);
        _bodyStateSlot.Value = new BodyInstanceState
        {
            Instance = nextInstance,
            PrintedArguments = nextPrinted
        };
        return new NativeReturnScope(() => _bodyStateSlot.Value = previous);
    }

    private (ImmutableArray<TypeKey> Class, ImmutableArray<TypeKey> Method)? ValueSpecializedArguments(
        ImmutableArray<int> classArguments,
        ImmutableArray<int> methodArguments)
    {
        classArguments = classArguments.IsDefault ? [] : classArguments;
        methodArguments = methodArguments.IsDefault ? [] : methodArguments;
        if (classArguments.IsEmpty && methodArguments.IsEmpty)
        {
            return null;
        }

        // 双泛型 C<T>.M<U> 同时解析并保留类级与方法级实参（如 Repo<object>.Attach<Vector3> 中类是引用、方法是值类型，绝不可丢弃 methodArguments）。
        var anyValue = false;
        if (!TryResolveArgumentList(classArguments, out var classKeys, ref anyValue)
            || !TryResolveArgumentList(methodArguments, out var methodKeys, ref anyValue))
        {
            return null;
        }

        return anyValue ? (classKeys, methodKeys) : null;
    }

    private bool TryResolveArgumentList(
        ImmutableArray<int> indices,
        out ImmutableArray<TypeKey> keys,
        ref bool anyValue)
    {
        if (indices.IsEmpty)
        {
            keys = [];
            return true;
        }

        var builder = ImmutableArray.CreateBuilder<TypeKey>(indices.Length);
        foreach (var index in indices)
        {
            // 基元种类（OBJECT、I4、STRING…）的 Il2CppType 不带类型定义下标，TypeKeyForTypeIndex 认不出：按 ResolveType 落成 System.* 的键，
            // 泛型实例的实参也是这样拼的（InstantiatedTypeKey）。以前一个 object 实参就让整份放弃，
            // UniTask WeakDictionary<object, ValueTuple<object, int, DateTime, object>> 的 Entry 按定义视图排，Hash / Prev / Next 全对不上。
            var direct = TypeKeyForTypeIndex(index);
            var primitive = direct is null ? ResolveType(index) : null;
            if ((direct ?? (primitive is null ? null : ManagedArrayType.KeyOf(primitive))) is not { } key
                || FullySharedGenericAbi.IsFullySharedGenericType(key)
                || PositionalTypeParameter(key) is not null
                || PositionalMethodTypeParameter(key) is not null)
            {
                keys = [];
                return false;
            }

            anyValue |= primitive is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum or TypeConstraint.ManagedValue
                || TypeDefinitionFor(key) is { } definition && IsValueType(definition);
            builder.Add(key);
        }

        keys = builder.MoveToImmutable();
        return true;
    }

    /// <summary><paramref name="key"/> 里本体的类型形参按实例实参代换之后的键；不是值特化体、或键里没有本体的形参时为 null。</summary>
    private TypeKey? BodyInstanceOf(TypeKey key)
    {
        if (_bodyInstance is var (classArguments, methodArguments))
        {
            // A missing VAR vector in C<T>.M<U> is not evidence that T means U.
            var positional = classArguments.IsEmpty && SemanticMethodContext.Current?.DeclaringType.Arity is not > 0
                ? methodArguments : classArguments;
            var substituted = Substitute(key, positional, methodArguments, 0);
            if (substituted != key) return substituted;
            if (!classArguments.IsEmpty) return null;
        }

        // 转储可能只有共享实例的打印名，找不到对应的 MethodSpec。OwnClassView 把引用和
        // 枚举占位写成 T、T1…，其中枚举的存储宽度仍由本体的实参决定。只还原本体自己的
        // 完整定义视图，避免把别处的 T 或重新排列过的实参错误套入这一份实例。
        if (!key.IsConstructed
            || SemanticMethodContext.Current is not { DeclaringType: var declaring }
            || !TypeKey.SameAssemblyOrCoreLib(key.Assembly, declaring.Assembly)
            || !TypeKey.SameDefinition(key, declaring)
            || !TryClassContext(declaring, out var physical, out var declared)
            || !physical.Arguments.Any(argument => SharedGenericPlaceholders.EnumUnderlying(argument) is not null)
            || physical == declared || key.Arguments.Length != declared.Arguments.Length)
        {
            return null;
        }

        for (var i = 0; i < key.Arguments.Length; i++)
        {
            if (!JointSolver.SharedStorageFacts.Same(key.Arguments[i], declared.Arguments[i], null))
            {
                return null;
            }
        }

        return key with { GenericArguments = physical.Arguments };
    }

    private static TypeKey Substitute(
        TypeKey key,
        ImmutableArray<TypeKey> classArguments,
        ImmutableArray<TypeKey> methodArguments,
        int depth)
    {
        if (depth > 16)
        {
            return key;
        }

        if (PositionalMethodTypeParameter(key) is { } methodPos)
        {
            return methodPos < methodArguments.Length ? methodArguments[methodPos] : key;
        }

        if (PositionalTypeParameter(key) is { } position)
        {
            return position < classArguments.Length ? classArguments[position] : key;
        }

        if (ManagedArrayType.RankOf(key.Name) is var rank and >= 1)
        {
            var suffix = ManagedArrayType.RankSuffix(rank);
            var element = key with { Name = key.Name[..^suffix.Length] };
            var substitutedElement = Substitute(element, classArguments, methodArguments, depth + 1);
            return substitutedElement.Equals(element)
                ? key
                : substitutedElement with { Name = substitutedElement.Name + suffix };
        }

        if (key.Name.EndsWith("*", StringComparison.Ordinal))
        {
            var element = key with { Name = key.Name[..^1] };
            var substitutedElement = Substitute(element, classArguments, methodArguments, depth + 1);
            return substitutedElement.Equals(element)
                ? key
                : substitutedElement with { Name = substitutedElement.Name + "*" };
        }

        if (!key.IsConstructed)
        {
            return key;
        }

        var changed = false;
        var builder = ImmutableArray.CreateBuilder<TypeKey>(key.Arguments.Length);
        foreach (var argument in key.Arguments)
        {
            var next = Substitute(argument, classArguments, methodArguments, depth + 1);
            changed |= !next.Equals(argument);
            builder.Add(next);
        }

        return changed ? key with { GenericArguments = builder.MoveToImmutable() } : key;
    }

    /// <summary>按位置命名的类型形参键（<see cref="TypeParameterKey(TypeModel)"/> 写的 <c>T</c> / <c>T1</c> / <c>T2</c>…）的位置。</summary>
    internal static int? PositionalTypeParameter(TypeKey key) =>
        string.IsNullOrEmpty(key.Assembly)
        && string.IsNullOrEmpty(key.Namespace)
        && !key.IsConstructed
        && key.Name is ['T', .. var digits]
            ? digits.Length == 0
                ? 0
                : int.TryParse(digits, NumberStyles.None, CultureInfo.InvariantCulture, out var position) && position > 0
                    ? position
                    : null
            : null;

    /// <summary>
    /// 偏移、体积取闭合实例 <paramref name="closed"/> 的布局，字段类型取定义视图 <paramref name="open"/> 里声明的（字段声明类型按开放实参代换，
    /// 不必有布局：<c>T1</c> 量不出体积）。有一个字段的开放类型说不出就整份放弃——拿闭合的字段类型会把实参的具体类型混进定义的体。
    /// </summary>
    private GenericValueLayoutInfo? InstanceViewLayout(TypeKey open, TypeKey closed, bool value)
    {
        if (_instanceViewLayouts.TryGetValue((open, closed, value), out var cached))
        {
            return cached;
        }

        GenericValueLayoutInfo? merged = null;
        if ((value ? GenericValueLayoutCore(closed, 0) : GenericClassLayoutCore(closed, 0)) is { } closedLayout)
        {
            var fields = ImmutableArray.CreateBuilder<GenericLayoutField>(closedLayout.Fields.Length);
            foreach (var field in closedLayout.Fields)
            {
                if (OpenFieldType(field.Field, open) is not { } type)
                {
                    break;
                }

                fields.Add(field with { Type = type, StorageType = field.Type });
            }

            merged = fields.Count == closedLayout.Fields.Length
                ? closedLayout with { Fields = fields.MoveToImmutable() }
                : null;
        }

        _instanceViewLayouts[(open, closed, value)] = merged;
        return merged;
    }

    /// <summary>字段声明的类型，类型形参按 <paramref name="open"/> 的实参（本体的类型形参）代换。</summary>
    private TypeConstraint? OpenFieldType(FieldDefinition field, TypeKey open) =>
        field.TypeIndex is { } typeIndex && _facts.TypeModels.TryGetValue(typeIndex, out var model)
            ? SubstitutedType(typeIndex, model, new MethodKey(open, string.Empty), model.Evidence, parametersInScope: true)
            : null;

    /// <summary>
    /// 判断裸泛型类型形参 <paramref name="key"/> 在当前正在分析的原生方法体（<see cref="SemanticMethodContext.Current"/>）中，
    /// 是否物理上固定占据指针宽度的托管引用槽位（8 字节）：
    /// <ul>
    ///   <li>值特化体（<c>_bodyInstance != null</c>，如 <c>TweenerCore&lt;Color, ...&gt;</c>）由 <see cref="BodyInstanceOf"/> 闭合代换，不按开放引用处理；</li>
    ///   <li>带 <c>where T : class</c> 引用约束且无 <c>struct</c> 约束的形参，在包括 FGS 在内的任何编译体内恒为指针宽托管引用；</li>
    ///   <li>非 FGS 引用共享体（<c>&lt;object&gt;</c> 编译体）中，作用域内无 <c>struct</c> 约束的裸类型形参物理上均为 <c>object</c> 引用；</li>
    ///   <li>FGS 或部分泛型共享体（如 <c>KeyedPriorityQueue&lt;__Il2CppFullySharedGenericType, object, __Il2CppFullySharedGenericType&gt;</c>）中，
    ///       按形参槽位映射到当前物理实参：仅当该槽位的物理实参为确定的托管引用类型（非 FGS 标记、非枚举占位、非值类型）时才为指针宽引用，
    ///       其余槽位（<c>__Il2CppFullySharedGenericType</c>）保持运行时动态大小，绝不错误折叠为 8 字节。</li>
    /// </ul>
    /// </summary>
    internal bool IsPhysicalReferenceTypeParameter(TypeKey key)
    {
        if (_bodyInstance is not null
            || SemanticMethodContext.Current is not { } current
            || !IsBareTypeParameter(key)
            || FullySharedGenericAbi.IsFullySharedGenericType(key)
            || IsFullySharedAnyMarker(key)
            || SharedGenericPlaceholders.EnumUnderlying(key) is not null
            || HasValueTypeConstraint(key))
        {
            return false;
        }

        var scoped = ResolveScopedParameter(key, current);
        if (scoped is { HasReferenceTypeConstraint: true, HasValueTypeConstraint: false })
        {
            return true;
        }

        if (!FullySharedGenericAbi.IsFullySharedGenericMethod(current))
        {
            return (PrintedGenericTypeKeys.TypeParametersInScope(current) || IsGenericMethodContext(current))
                && (scoped is not null || TypesMatching(key, contextDeclaringType: null).Length == 0);
        }

        if (!JointSolver.GenericSlotFacts.TryBodyContext(
                current,
                [],
                [],
                ResolvePrintedContextArgument,
                out var physical,
                out _))
        {
            return false;
        }

        TypeKey? physicalArg = null;
        if (PositionalMethodTypeParameter(key) is { } mPos)
        {
            if (mPos >= 0 && mPos < physical.Arguments.Length)
            {
                physicalArg = physical.Arguments[mPos];
            }
        }
        else if (scoped is { OwnerKind: GenericParameterOwnerKind.EnclosingMethod or GenericParameterOwnerKind.CalleeMethod, Position: var smPos })
        {
            if (smPos >= 0 && smPos < physical.Arguments.Length)
            {
                physicalArg = physical.Arguments[smPos];
            }
        }
        else if (scoped is { OwnerKind: GenericParameterOwnerKind.EnclosingType, Position: var stPos })
        {
            if (stPos >= 0 && stPos < physical.DeclaringType.Arguments.Length)
            {
                physicalArg = physical.DeclaringType.Arguments[stPos];
            }
        }
        else if (PositionalTypeParameter(key) is { } tPos && physical.DeclaringType.IsConstructed)
        {
            if (tPos >= 0 && tPos < physical.DeclaringType.Arguments.Length)
            {
                physicalArg = physical.DeclaringType.Arguments[tPos];
            }
        }

        return physicalArg is { } arg && IsConcreteManagedReferenceArgument(arg);
    }

    private bool IsConcreteManagedReferenceArgument(TypeKey arg) =>
        !FullySharedGenericAbi.ContainsMarker(arg.Name)
        && !FullySharedGenericAbi.ContainsMarker(arg.Namespace)
        && !IsFullySharedAnyMarker(arg)
        && !JointSolver.GenericSlotFacts.IsSharedPlaceholder(arg)
        && !IsBareTypeParameter(arg)
        && IsValueType(arg) == false;

    private bool IsReferenceLayoutTypeParameter(TypeKey key, bool allowFgsReferenceInstantiation = false) =>
        _ = allowFgsReferenceInstantiation ? IsPhysicalReferenceTypeParameter(key) : IsPhysicalReferenceTypeParameter(key);

    private bool HasValueTypeConstraintOnDefinition(TypeDefinition definition)
    {
        var level = definition;
        for (var depth = 0; level is not null && depth < 8; depth++)
        {
            if (_facts.GenericConstraints(method: false, level.Index) is { } ownConstraints)
            {
                foreach (var constraints in ownConstraints.Values)
                {
                    foreach (var typeIndex in constraints)
                    {
                        if (ResolveType(typeIndex) is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "ValueType" or "Enum" } key }
                            && key.Arguments.IsDefaultOrEmpty)
                        {
                            return true;
                        }
                    }
                }
            }

            level = level.DeclaringTypeIndex is { } outer && _facts.Types.TryGetValue(outer, out var outerFact)
                ? outerFact.Value
                : null;
        }

        return false;
    }

    private static bool IsFullySharedAnyMarker(TypeKey key) =>
        !key.IsConstructed
        && (string.Equals(key.Name, FullySharedGenericAbi.AnyTypeName, StringComparison.Ordinal)
            || string.Equals(key.Name, FullySharedGenericAbi.AnyTypedefName, StringComparison.Ordinal));

    /// <summary>
    /// 当构造泛型值类型算不出闭合布局时，是否必须拒绝退回开放定义的占位表：
    /// <ul>
    ///   <li>对带具体值类型实参（<c>Nullable&lt;Rect&gt;</c>）、带 <c>struct</c> 约束（<c>Nullable&lt;T&gt;</c>）、
    ///       含未绑定 FGS 槽位（<c>__Il2CppFullySharedGenericType</c>）、位于值特化方法体或非泛型方法体内的实例，
    ///       开放定义表按 8 字节占位排布会导致严重错位，必须拒绝；</li>
    ///   <li>仅当处于非值特化的泛型方法上下文中、实例的全部实参在当前物理方法体内均确认为 8 字节托管引用，
    ///       且泛型值类型定义自身也无 <c>struct</c> 约束时，才允许回退到开放定义表。</li>
    /// </ul>
    /// </summary>
    private bool ShouldRejectOpenGenericValueFallback(TypeKey owner)
    {
        var genericValueDef = TryParsePrintedGenericDefinition(owner);
        var isGenericValueType = (owner.IsConstructed && IsValueType(owner.Definition) == true)
            || genericValueDef is not null && IsValueType(genericValueDef);
        return isGenericValueType && !CanUseReferenceSharedOpenValueLayout(owner, genericValueDef);
    }

    private bool CanUseReferenceSharedOpenValueLayout(TypeKey owner, TypeDefinition? genericValueDef)
    {
        if (_bodyInstance is not null || SemanticMethodContext.Current is not { } current)
        {
            return false;
        }

        if (!PrintedGenericTypeKeys.TypeParametersInScope(current) && !IsGenericMethodContext(current))
        {
            return false;
        }

        var normalized = PrintedGenericTypeKeys.Normalize(owner);
        if (normalized.Arguments.IsDefaultOrEmpty)
        {
            return false;
        }

        foreach (var arg in normalized.Arguments)
        {
            if (!IsPhysicalReferenceTypeParameter(arg) && !IsConcreteManagedReferenceArgument(arg))
            {
                return false;
            }
        }

        var def = genericValueDef
            ?? (normalized.IsConstructed ? MatchUniqueType(normalized.Definition) : null)
            ?? TryParsePrintedGenericDefinition(normalized);
        return def is not null && !HasValueTypeConstraintOnDefinition(def);
    }

    private bool IsGenericMethodContext(MethodKey current)
    {
        if (!current.DeclaringType.GenericArguments.IsDefaultOrEmpty
            || GenericArity(current.DeclaringType.Name) > 0
            || LooksGeneric(current.DeclaringType))
        {
            return true;
        }

        if ((MatchUniqueType(current.DeclaringType with { GenericArguments = [] }) ?? MatchUniqueType(current.DeclaringType)) is { } owner
            && GenericParameterCount(owner) > 0)
        {
            return true;
        }

        foreach (var def in MethodDefinitionsFor(current))
        {
            if (def.GenericArity > 0)
            {
                return true;
            }
        }

        return false;
    }
}
