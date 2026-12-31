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
        int? ScalarLaneStride(TypeConstraint type) => type switch
        {
            TypeConstraint.Float { Width: 32 } => InstanceOffsetFields.Float32Stride,
            TypeConstraint.Float { Width: 64 } => 8,
            TypeConstraint.Integer { Width: var bits } => InstanceOffsetFields.IntegerByteStride(bits),
            TypeConstraint.Enum { Type: var enumKey } => UnboxedInstanceSize(enumKey, contextDeclaringType) ?? 4,
            TypeConstraint.ManagedValue { Type: var valKey } when IsEnumTypedField(type) => UnboxedInstanceSize(valKey, contextDeclaringType) ?? 4,
            _ => null
        };

        if (ScalarLaneStride(current.Binding.Type) is { } scalarStride)
        {
            return ScalarLaneStride(adjacent.Binding.Type) is { } adjacentStride
                && adjacentStride == scalarStride
                && adjacent.Offset == current.Offset + delta * scalarStride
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

        var map = CurrentInlinedGetters();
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

        var map = CurrentInlinedSetters();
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

        return SignatureDefinition(new MethodKey(owner, ".ctor"), out var context, argumentCount) is { } unique
            ? ParameterTypes(context, unique, parametersInScope: true) : null;
    }

    private TypeDefinition[] ConstructorOwners(TypeKey owner)
    {
        var types = TypesMatching(owner, contextDeclaringType: null);
        if (types.Length != 0 || string.IsNullOrEmpty(owner.Assembly)) return types;
        return TypesMatching(owner with { Assembly = string.Empty }, contextDeclaringType: null)
            .Where(type => TypeKey.SameAssemblyOrCoreLib(type.AssemblyName, owner.Assembly)).ToArray();
    }

    /// <inheritdoc cref="IConstructorSignatureLookup.HasInstanceConstructor"/>
    public bool? HasInstanceConstructor(TypeKey owner, int argumentCount)
    {
        if (!JointSolver.GenericSlotFacts.TryContext(new MethodKey(owner, ".ctor"), out var context,
                ResolvePrintedContextArgument)) return null;
        var types = ConstructorOwners(context.DeclaringType);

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

    private ProvenFact<MethodDefinition>? UniqueConstructor(
        TypeDefinition declaring,
        int argumentCount)
    {
        ProvenFact<MethodDefinition>? found = null;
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
            if (count != argumentCount) continue;
            if (found is not null || !method.CanRewrite) return null;
            found = method;
        }

        return found;
    }

    // Token identity is local to an image. Intersect all supplied identity
    // constraints before the signature contributes any ABI or type evidence.
    private ProvenFact<MethodDefinition>? SignatureDefinition(MethodKey target, out MethodKey context,
        int? constructorArguments = null)
    {
        if (!JointSolver.GenericSlotFacts.TryContext(target, out context, ResolvePrintedContextArgument))
            return null;
        var owner = context.DeclaringType;
        if (constructorArguments is { } arity && context.Token is null)
            return ConstructorOwners(owner) is [var declaring] && TypeKeyFor(declaring.Index) is { } type
                && type.Arity == owner.Arity ? UniqueConstructor(declaring, arity) : null;
        var index = MethodIdentityIndex();
        var candidates = context.Token is { } token
            ? index.ByToken.GetValueOrDefault(token)
            : index.ByName.GetValueOrDefault(context.Name);
        if (candidates.IsDefaultOrEmpty) return null;
        ProvenFact<MethodDefinition>? found = null;
        foreach (var id in candidates)
        {
            var fact = _facts.Methods[id];
            var method = fact.Value;
            if (method.Name != context.Name
                || context.GenericArity != 0 && context.GenericArity != method.GenericArity
                || context.IsConstructed && context.Arguments.Length != method.GenericArity
                || TypeKeyFor(method.DeclaringTypeIndex) is not { } actual
                || !string.IsNullOrEmpty(owner.Assembly) && !TypeKey.SameAssemblyOrCoreLib(owner.Assembly, actual.Assembly)
                || !TypeKey.SameDefinition(actual, owner)
                    && (actual.Arity != owner.Arity || !SameTypeLoosely(actual, owner)
                        || ConstructorOwners(owner) is not [var unique] || unique.Index != method.DeclaringTypeIndex))
                continue;
            if (constructorArguments is { } count && (method.IsStatic == true ||
                    (method.ParameterTypeIndices.IsDefaultOrEmpty ? method.Parameters.Count : method.ParameterTypeIndices.Length) != count))
                continue;
            if (found is not null || !fact.CanRewrite) return null;
            found = fact;
        }
        return found;
    }

    ScopedGenericParameter? IParameterSlotLookup.ParameterSlot(MethodKey target, int argumentCount, int index)
    {
        if ((uint)index >= (uint)argumentCount) return null;
        if (SignatureDefinition(target, out var context, target.Name == ".ctor" ? argumentCount : null)
                is not { Value: var method }
            || method.ParameterTypeIndices.IsDefault || method.ParameterTypeIndices.Length != argumentCount
            || method.Parameters.Count != argumentCount
            || !_facts.TypeModels.TryGetValue(method.ParameterTypeIndices[index], out var model)
            || !model.CanRewrite || model.Value is not { Kind: 0x13 or 0x1E, ByRef: false, GenericParameterIndex: { } global }
            || !_facts.GenericParameterPositions.TryGetValue(global, out var ordinal)) return null;
        var isMethod = model.Value.Kind == 0x1E;
        var kind = isMethod ? GenericParameterOwnerKind.EnclosingMethod : GenericParameterOwnerKind.EnclosingType;
        // A global index can point at a different container with the same ordinal.
        if ((uint)ordinal >= (uint)JointSolver.GenericSlotFacts.Arguments(context, kind).Length
            || _facts.GenericParameters.TryGetValue(global, out var parameter)
                && (parameter.IsMethod != isMethod || parameter.Position != ordinal
                    || parameter.OwnerIndex != (isMethod ? method.Index : method.DeclaringTypeIndex))) return null;
        return new(kind, ordinal, string.Empty, global);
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
                ? provenDefinition is not null
                    ? RefineParameterByRefDirection(provenDefinition.Value, index, parameterTypes[index], ResolveType(parameterTypes[index], provenDefinition.Evidence))
                    : ResolveType(parameterTypes[index], provenDefinition?.Evidence)
                : Unknown(provenDefinition?.Evidence))
            .ToArray();
        var returnType = isConstructor
            ? new TypeConstraint.ManagedValue(
                new TypeKey(CoreLibAssemblyName(), "System", "Void"),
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
        var isFullyShared = FullySharedGenericAbi.IsFullySharedGenericMethod(method.Method)
            || method.EntryAddress is { } entryAddress && IsFullySharedEntry(entryAddress);
        // NativeCalleeInlining 提升的无元数据原生函数（<native>::sub_...）没有 IL2CPP 方法签名，
        // 绝不能把入口 x1 伪造成隐藏的 const MethodInfo*（否则会被当成无用元数据指针清零或剥离，
        // 破坏多寄存器参数的高位字如 ReadOnlySpan._length）；留成 live-in x1#0 交由内联点按实参寄存器替换。
        var isSyntheticNative = provenDefinition is null
            && method.Method.DeclaringType is { Assembly: "", Name: "<native>" };
        var returnedValue = !isConstructor && provenDefinition?.Value.ReturnTypeIndex is { } closedReturnIndex
            ? InstanceValue(closedReturnIndex, returnType, classArguments, methodArguments) ?? returnType
            : returnType;
        var abiReturnType = sharedGenericReturn
            ? Aapcs64Type.Void
            : TryClassifyValueTypeReturn(returnedValue) ?? AbiType(returnedValue);
        var abiLayout = _abiClassifier.Classify(
            new Aapcs64MethodSignature(
                abiReturnType,
                resolvedParameterTypes.Select((type, index) =>
                    new Aapcs64Parameter(
                        index < names.Length ? names[index] : $"arg{index}",
                        index < parameterTypes.Length
                            ? InstanceValue(parameterTypes[index], type, classArguments, methodArguments) is { } closed
                                ? ClassifyParameter(closed)
                                : type is TypeConstraint.ManagedValue { Type: var paramKey } && IsLayoutBound(paramKey)
                                    ? ClassifyParameter(type)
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
        SsaValueId? structureReturnValue = null;
        if (!sharedGenericReturn
            && _abiValueLayout.IsIndirectStructureReturn(TryClassifyValueTypeReturn(returnedValue))
            && (_abiDescriptor.DedicatedIndirectReturnRegister ?? _abiClassifier.AbiSpec.IndirectReturnRegister) is { } indirectReg)
        {
            structureReturnValue = FindInput(method, indirectReg);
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
            StackOffset(sharedReturnParameter),
            isFullyShared);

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
    /// 后试也一样错，只是错在「基址 + 位移」认不出来的那些读上（运行时数据段保护加密的 TypeInfo 槽，
    /// `ldr x20, [P, #0x418]` 落空后拿页 P 去查，查到的是一个字符串槽）。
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
            resolvedInMethod = new ConcurrentDictionary<(SsaOperation Operation, int Depth), ProvenFact<FieldOffsetBinding>?>(SsaOperationDepthComparer.Instance);
            _resolvedFields[method] = resolvedInMethod;
        }

        var key = (operation, depth);
        if (resolvedInMethod.TryGetValue(key, out var cached))
        {
            return cached;
        }

        var resolved = ResolveFieldCore(method, operation, depth);
        resolvedInMethod.TryAdd(key, resolved);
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
            && registerValue.Width == TargetPointerBits
            && Analysis.Origins.CallResultRoles.Register(registerValue.Variable, _abiDescriptor) is (false, _)
            && originFacts.Classify(originTypes.Through(originFacts.FormOf(registerHeld))) is { Kind: Analysis.Origins.AddressKind.Rooted, Offset: 0, Base: var registerRoot }
            && originTypes.TypeOf(registerRoot) is { Runtime: null, Type: TypeConstraint.ManagedValue { Type: { } heldValue } }
            && UnboxedInstanceSize(heldValue, method.Method.DeclaringType) is > 0 and var heldSize
            && heldSize <= _abiDescriptor.Abi.ToSpec().MaxDirectAggregateReturnBytes)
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
            var candidates = FieldsOfType(klass.Value)
                .Where(field => field.Value.Offset == offset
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

        var candidates = FieldsOfType(declaring)
            .Where(field => field.Value.Offset == offset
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

        var binding = FindRgctxSlot(method.Method, checked((int)(slotOffset / pointer)));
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
            evidence = MethodInfoCallFolding.ConstrainedEvidence(evidence);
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
    private readonly AsyncLocal<int> _usageRgctxDepth = new();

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
        var depth = _usageRgctxDepth.Value;
        if (_runtimeLayout?.MethodInfoRgctxData is not { } rgctxOffset || depth >= 4)
        {
            return null;
        }

        _usageRgctxDepth.Value = depth + 1;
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
            _usageRgctxDepth.Value = depth;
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
}
