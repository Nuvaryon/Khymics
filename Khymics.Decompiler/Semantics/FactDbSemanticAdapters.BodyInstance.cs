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
    /// <summary>正在分析的值特化实例（AsyncLocal 隔离，支持并发导出）：同时保留类级 VAR 与方法级 MVAR 闭合实参。</summary>
    private readonly AsyncLocal<(ImmutableArray<TypeKey> Class, ImmutableArray<TypeKey> Method)?> _bodyInstanceSlot = new();

    private (ImmutableArray<TypeKey> Class, ImmutableArray<TypeKey> Method)? _bodyInstance
    {
        get => _bodyInstanceSlot.Value;
        set => _bodyInstanceSlot.Value = value;
    }

    private readonly System.Collections.Concurrent.ConcurrentDictionary<(TypeKey Open, TypeKey Closed, bool Value), GenericValueLayoutInfo?> _instanceViewLayouts = new();

    /// <summary>
    /// 分析 <paramref name="classArguments"/> / <paramref name="methodArguments"/>（Il2CppType 下标）这份实例的方法体期间生效。
    /// 只认值特化体：实参里有值类型、没有完全共享占位（完全共享体的布局运行期才定，引用共享体的就是定义视图那份）。
    /// </summary>
    internal IDisposable AnalyzingInstance(ImmutableArray<int> classArguments, ImmutableArray<int> methodArguments)
    {
        var previous = _bodyInstance;
        var previousPrinted = _bodyPrintedArguments;
        var previousCanonical = _canonicalInBody;
        // 先算完再原子切换，避免 BodyPrintedArguments 抛错时残留脏实例状态，且重入时完整保留外层 _canonicalInBody。
        var nextInstance = ValueSpecializedArguments(classArguments, methodArguments);
        var nextPrinted = BodyPrintedArguments(classArguments, methodArguments);
        _bodyInstance = nextInstance;
        _bodyPrintedArguments = nextPrinted;
        _canonicalInBody = [];
        return new NativeReturnScope(() =>
        {
            _bodyInstance = previous;
            _bodyPrintedArguments = previousPrinted;
            _canonicalInBody = previousCanonical;
        });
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
        if (_bodyInstance is not var (classArguments, methodArguments))
        {
            return null;
        }

        var substituted = Substitute(key, classArguments, methodArguments, 0);
        return substituted.Equals(key) ? null : substituted;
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
            if (!classArguments.IsDefaultOrEmpty)
            {
                return position < classArguments.Length ? classArguments[position] : key;
            }

            return position < methodArguments.Length ? methodArguments[position] : key;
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
    private static int? PositionalTypeParameter(TypeKey key) =>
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

                fields.Add(field with { Type = type });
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
    /// 当前分析上下文中，计算泛型值类型 / 泛型类布局时是否可以把「无 struct 约束的裸类型形参」按引用共享 / 特化口径视为 8 字节指针：
    /// <ul>
    ///   <li>值特化体（<c>_bodyInstance != null</c>，如 <c>TweenerCore&lt;Color, ...&gt;</c>）里 T 实际是具体值类型，不可按 8 字节引用算；</li>
    ///   <li>非泛型方法体内（如 <c>ReadRectNullable</c>）不存在作用域内类型形参，裸名只可能是未消歧的具体短名，不可当成 T；</li>
    ///   <li>引用共享体（<c>UniTask&lt;object&gt;</c>、<c>SyncIDictionary&lt;object, object&gt;</c>）以及 <c>RuntimeSpecializer</c> 按参数性
    ///       在 <c>T = object</c> 处特化的共享体里，无 <c>struct</c> 约束的裸类型形参物理宽为指针宽度。</li>
    /// </ul>
    /// 注意：<see cref="IsLayoutBound"/>、<see cref="AreReferenceArguments"/> 与 <see cref="SubstitutedType"/> 绝不启用此口径。
    /// </summary>
    private bool CanTreatUnconstrainedTypeParameterAsReferenceInLayout() =>
        _bodyInstance is null
        && SemanticMethodContext.Current is { } current
        && !FullySharedGenericAbi.IsFullySharedGenericMethod(current)
        && (PrintedGenericTypeKeys.TypeParametersInScope(current) || IsGenericMethodContext(current));

    private bool IsReferenceLayoutTypeParameter(TypeKey key) =>
        CanTreatUnconstrainedTypeParameterAsReferenceInLayout()
        && IsBareTypeParameter(key)
        && !FullySharedGenericAbi.IsFullySharedGenericType(key)
        && !HasValueTypeConstraint(key)
        && TypesMatching(key, contextDeclaringType: null).Length == 0;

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
    ///   <li>对带具体实参（<c>Nullable&lt;Rect&gt;</c>）、带 <c>struct</c> 约束（<c>Nullable&lt;T&gt;</c>）、
    ///       位于值特化方法体或非泛型方法体内的实例，开放定义表按 8 字节占位排布会导致严重错位，必须拒绝；</li>
    ///   <li>仅当处于非值特化的泛型方法上下文中、实例的全部实参均为无 <c>struct</c> 约束的裸类型形参或
    ///       <c>__Il2CppFullySharedGenericType</c>（非 StructType），且泛型值类型定义自身也无 <c>struct</c> 约束时，
    ///       才允许回退到开放定义表。</li>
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
        if (!CanTreatUnconstrainedTypeParameterAsReferenceInLayout())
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
            if (IsFullySharedAnyMarker(arg))
            {
                continue;
            }

            if (!IsBareTypeParameter(arg)
                || FullySharedGenericAbi.IsFullySharedGenericType(arg)
                || HasValueTypeConstraint(arg)
                || TypesMatching(arg, contextDeclaringType: null).Length > 0)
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
