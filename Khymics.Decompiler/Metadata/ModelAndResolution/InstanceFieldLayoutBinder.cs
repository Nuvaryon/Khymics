using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Metadata;

/// <summary>
/// 按 libil2cpp <c>metadata/FieldLayout.cpp</c> 的顺序布局，补上 registration
/// 表里仍是占位 0 的实例/静态字段位移。
///
/// 泛型类型定义的 <c>fieldOffsets[typeDefIndex]</c> 在 2022.3 一类构建里整列写 0；
/// 运行时 <c>LayoutFieldsLocked</c> 对非 <c>IsGeneric</c> 的实例化类重算位移。
/// 恢复侧查的是定义名（<c>ObjectPool`1</c>），必须用同一套对齐规则把 16/24/…
/// 填回去，<c>load.unknown(this, 16)</c> 才能对上 <c>m_Stack</c>。
///
/// 静态字段同理：<c>LayoutStaticFields</c> 从 0 起排。类实例字段的表项 0 会被
/// registration 绑定跳过（头占 0..15），静态字段的 0 是合法第一槽。
/// 后面的 8/16 一旦已经从 registration 绑上，整表就不再重算，这时只把缺的
/// 开头 0 补回去。
///
/// 表里已经有正数位移的类型不动：那是非泛型定义的事实，不能用推算覆盖。
/// </summary>
public static class InstanceFieldLayoutBinder
{
    private const int FieldAttributeStatic = 0x10;
    private const int FieldAttributeLiteral = 0x40;
    private const int BooleanKind = 0x02;
    private const int CharKind = 0x03;
    private const int Int8Kind = 0x04;
    private const int UInt8Kind = 0x05;
    private const int Int16Kind = 0x06;
    private const int UInt16Kind = 0x07;
    private const int Int32Kind = 0x08;
    private const int UInt32Kind = 0x09;
    private const int Int64Kind = 0x0A;
    private const int UInt64Kind = 0x0B;
    private const int Float32Kind = 0x0C;
    private const int Float64Kind = 0x0D;
    private const int StringKind = 0x0E;
    private const int PointerKind = 0x0F;
    private const int ByRefKind = 0x10;
    private const int ValueTypeKind = 0x11;
    private const int ClassKind = 0x12;
    private const int VarKind = 0x13;
    private const int ArrayKind = 0x14;
    private const int GenericInstanceKind = 0x15;
    private const int TypedByRefKind = 0x16;
    private const int IntPtrKind = 0x18;
    private const int UIntPtrKind = 0x19;
    private const int FunctionPointerKind = 0x1B;
    private const int ObjectKind = 0x1C;
    private const int SzArrayKind = 0x1D;
    private const int MVarKind = 0x1E;
    private const int MaximumDepth = 32;

    public static int Bind(
        FactDb facts,
        int pointerSize,
        int objectHeaderSize,
        CustomAttributeCatalog? attributes = null)
    {
        ArgumentNullException.ThrowIfNull(facts);
        if (pointerSize is not (4 or 8) || objectHeaderSize < pointerSize)
        {
            return 0;
        }

        return BindCore(
            facts,
            TargetAbiSpec.ForPointerSize(pointerSize),
            objectHeaderSize,
            attributes);
    }

    public static int Bind(
        FactDb facts,
        TargetAbiSpec abiSpec,
        CustomAttributeCatalog? attributes = null)
    {
        ArgumentNullException.ThrowIfNull(facts);
        ArgumentNullException.ThrowIfNull(abiSpec);
        return BindCore(facts, abiSpec, abiSpec.ObjectHeaderBytes, attributes);
    }

    public static int Bind(
        FactDb facts,
        TargetAbi abi,
        CustomAttributeCatalog? attributes = null)
    {
        ArgumentNullException.ThrowIfNull(facts);
        ArgumentNullException.ThrowIfNull(abi);
        var abiSpec = abi.ToSpec();
        return BindCore(facts, abiSpec, abiSpec.ObjectHeaderBytes, attributes);
    }

    private static int BindCore(
        FactDb facts,
        TargetAbiSpec abiSpec,
        int objectHeaderSize,
        CustomAttributeCatalog? attributes)
    {
        if (abiSpec.PointerSize is not (4 or 8) || objectHeaderSize < abiSpec.PointerSize)
        {
            return 0;
        }

        var bound = 0;
        var visiting = new HashSet<int>();
        var actualSizes = new Dictionary<int, int>();
        var evidence = new EvidenceSet(
        [
            new EvidenceRef(
                EvidenceSourceKind.Derived,
                EvidenceConfidence.Fact,
                "field-layout.sequential",
                "libil2cpp FieldLayout::LayoutFields：顺序布局补泛型定义占位偏移")
        ]);
        foreach (var type in facts.Types.Values
                     .Where(fact => fact.CanRewrite)
                     .Select(fact => fact.Value)
                     .OrderBy(type => type.Index))
        {
            bound += LayoutType(
                facts,
                type.Index,
                abiSpec,
                objectHeaderSize,
                visiting,
                actualSizes,
                attributes,
                evidence);
        }

        return bound;
    }

    public static bool IsSystemValueTypeOrEnum(FactDb facts, TypeDefinition type)
    {
        ArgumentNullException.ThrowIfNull(facts);
        ArgumentNullException.ThrowIfNull(type);
        if (type.IsValueTypeFlag == true)
        {
            return true;
        }

        return type.ParentTypeIndex is { } parent
            && facts.Types.TryGetValue(parent, out var fact)
            && fact.Value.Namespace == "System"
            && fact.Value.Name is "ValueType" or "Enum";
    }

    private static int LayoutType(
        FactDb facts,
        int typeIndex,
        TargetAbiSpec abiSpec,
        int objectHeaderSize,
        HashSet<int> visiting,
        Dictionary<int, int> actualSizes,
        CustomAttributeCatalog? attributes,
        EvidenceSet evidence)
    {
        if (!facts.Types.TryGetValue(typeIndex, out var typeFact) || !typeFact.CanRewrite)
        {
            return 0;
        }

        var type = typeFact.Value;
        var needsInstance = NeedsComputedLayout(facts, type, attributes);
        var needsStatic = NeedsComputedStaticLayout(facts, type, attributes);
        if (!needsInstance && !needsStatic)
        {
            RecordExistingActualSize(facts, type, abiSpec, objectHeaderSize, actualSizes, attributes);
            return FillLeadingStaticZeroIfMissing(facts, type, attributes, evidence);
        }

        if (!visiting.Add(typeIndex))
        {
            return 0;
        }

        try
        {
            if (needsInstance && ResolveParentDefinitionIndex(facts, type) is { } parent)
            {
                _ = LayoutType(
                    facts,
                    parent,
                    abiSpec,
                    objectHeaderSize,
                    visiting,
                    actualSizes,
                    attributes,
                    evidence);
            }

            var bound = 0;
            if (needsInstance)
            {
                bound += LayoutInstanceFields(
                    facts,
                    type,
                    abiSpec,
                    objectHeaderSize,
                    visiting,
                    actualSizes,
                    attributes,
                    evidence);
            }
            else
            {
                RecordExistingActualSize(facts, type, abiSpec, objectHeaderSize, actualSizes, attributes);
            }

            if (needsStatic)
            {
                bound += LayoutStaticFields(
                    facts,
                    type,
                    abiSpec,
                    objectHeaderSize,
                    visiting,
                    actualSizes,
                    attributes,
                    evidence);
            }
            else
            {
                bound += FillLeadingStaticZeroIfMissing(facts, type, attributes, evidence);
            }

            return bound;
        }
        finally
        {
            visiting.Remove(typeIndex);
        }
    }

    private static int LayoutInstanceFields(
        FactDb facts,
        TypeDefinition type,
        TargetAbiSpec abiSpec,
        int objectHeaderSize,
        HashSet<int> visiting,
        Dictionary<int, int> actualSizes,
        CustomAttributeCatalog? attributes,
        EvidenceSet evidence)
    {
        var instance = InstanceFields(facts, type, attributes).ToArray();
        RecurseNestedValueTypes(
            facts,
            instance,
            abiSpec,
            objectHeaderSize,
            visiting,
            actualSizes,
            attributes,
            evidence);

        var isValueType = IsSystemValueTypeOrEnum(facts, type);
        if (instance.Length == 0)
        {
            if (isValueType)
            {
                var emptyBoxed = objectHeaderSize + 1;
                actualSizes[type.Index] = emptyBoxed;
                _ = facts.BindInstanceSize(type.Index, emptyBoxed, evidence);
            }

            return 0;
        }

        var structLayout = attributes?.GetStructLayout(type.Index);
        var isExplicit = structLayout is { LayoutKind: 2 } || type.IsExplicitLayout;
        var pack = structLayout is { Pack: > 0 } ? structLayout.Value.Pack : type.PackingSize;
        var declaredSize = structLayout is { Size: > 0 } ? structLayout.Value.Size : 0;

        var startCursor = StartingOffset(facts, type, abiSpec, objectHeaderSize, actualSizes, attributes);
        var cursor = startCursor;
        var alignment = isValueType ? 1 : abiSpec.PointerSize;
        var bound = 0;
        var maxEnd = startCursor;
        var allExplicitOffsets = isExplicit;
        var hasUnalignedExplicitOffset = false;
        var explicitRelativeOffsets = isExplicit && pack == 0 ? new List<int>(instance.Length) : null;
        foreach (var field in instance)
        {
            if (FieldSizeAndAlignment(facts, field, abiSpec, objectHeaderSize, attributes: attributes)
                is not { } layout)
            {
                return bound;
            }

            var fieldAlignment = pack > 0 ? Math.Min(layout.Alignment, pack) : layout.Alignment;
            int offset;
            if (isExplicit
                && field.Token is { } fieldToken
                && attributes?.GetFieldOffset(type.Index, fieldToken) is { } explicitFieldOffset
                && explicitFieldOffset >= 0)
            {
                offset = startCursor + explicitFieldOffset;
                explicitRelativeOffsets?.Add(explicitFieldOffset);
                if (fieldAlignment > 1 && explicitFieldOffset % fieldAlignment != 0)
                {
                    hasUnalignedExplicitOffset = true;
                }
            }
            else
            {
                offset = AlignUp(cursor, fieldAlignment);
                allExplicitOffsets = false;
            }

            if (facts.BindFieldOffset(field.Index, offset, evidence))
            {
                bound++;
            }

            var fieldEnd = offset + Math.Max(layout.Size, 1);
            if (!isExplicit)
            {
                cursor = fieldEnd;
            }

            maxEnd = Math.Max(maxEnd, fieldEnd);
            alignment = Math.Max(alignment, fieldAlignment);
        }

        if (allExplicitOffsets
            && hasUnalignedExplicitOffset
            && pack == 0
            && explicitRelativeOffsets is { Count: > 0 })
        {
            alignment = Math.Max(
                isValueType ? 1 : abiSpec.PointerSize,
                InferPackedAlignment(alignment, explicitRelativeOffsets));
        }

        var unalignedEnd = isExplicit ? maxEnd : cursor;
        if (isValueType
            && type.InlineArrayLength is { } inlineLen and > 1
            && instance.Length == 1)
        {
            var elemSpan = Math.Max(1, AlignUp(unalignedEnd - startCursor, alignment));
            var totalSpan = (long)elemSpan * inlineLen;
            if (totalSpan > int.MaxValue - startCursor)
            {
                return bound;
            }

            unalignedEnd = startCursor + (int)totalSpan;
        }

        if (declaredSize > 0)
        {
            unalignedEnd = Math.Max(unalignedEnd, startCursor + declaredSize);
        }

        // Clang ARM64 C++ ABI：派生类复用父类尾部对齐填充，因此记录不补尾对齐的 actualSize 供子类接着排。
        actualSizes[type.Index] = unalignedEnd;
        var instanceSize = isValueType
            ? objectHeaderSize + AlignUp(Math.Max(1, unalignedEnd - objectHeaderSize), alignment)
            : AlignUp(unalignedEnd, alignment);
        if (instanceSize > 0)
        {
            _ = facts.BindInstanceSize(type.Index, instanceSize, evidence);
        }

        return bound;
    }

    private static void RecordExistingActualSize(
        FactDb facts,
        TypeDefinition type,
        TargetAbiSpec abiSpec,
        int objectHeaderSize,
        Dictionary<int, int> actualSizes,
        CustomAttributeCatalog? attributes = null)
    {
        if (actualSizes.ContainsKey(type.Index) || IsSystemValueTypeOrEnum(facts, type))
        {
            return;
        }

        var actual = StartingOffset(facts, type, abiSpec, objectHeaderSize, actualSizes, attributes);
        var complete = true;
        foreach (var field in InstanceFields(facts, type, attributes))
        {
            if (field.Offset is not { } stored
                || stored < 0
                || FieldSizeAndAlignment(facts, field, abiSpec, objectHeaderSize, attributes: attributes) is not { } layout)
            {
                complete = false;
                break;
            }

            actual = Math.Max(actual, stored + Math.Max(layout.Size, 1));
        }

        if (complete)
        {
            actualSizes[type.Index] = actual;
        }
        else if (type.InstanceSize is > 0 and var fallback)
        {
            actualSizes[type.Index] = fallback;
        }
    }

    /// <summary>
    /// 对照 <c>FieldLayout::LayoutStaticFields</c>：从 0 起、packing 0、
    /// parentAlignment 1，只排 <c>IsNormalStatic</c>（static 且非 literal 且非 <c>[ThreadStatic]</c>）。
    /// </summary>
    private static int LayoutStaticFields(
        FactDb facts,
        TypeDefinition type,
        TargetAbiSpec abiSpec,
        int objectHeaderSize,
        HashSet<int> visiting,
        Dictionary<int, int> actualSizes,
        CustomAttributeCatalog? attributes,
        EvidenceSet evidence)
    {
        var stored = StaticFields(facts, type, attributes).ToArray();
        RecurseNestedValueTypes(
            facts,
            stored,
            abiSpec,
            objectHeaderSize,
            visiting,
            actualSizes,
            attributes,
            evidence);

        var cursor = 0;
        var bound = 0;
        foreach (var field in stored)
        {
            if (FieldSizeAndAlignment(facts, field, abiSpec, objectHeaderSize, attributes: attributes)
                is not { } layout)
            {
                return bound;
            }

            var offset = AlignUp(cursor, layout.Alignment);
            if (facts.BindFieldOffset(field.Index, offset, evidence))
            {
                bound++;
            }

            cursor = offset + Math.Max(layout.Size, 1);
        }

        return bound;
    }

    /// <summary>
    /// registration 读 <c>fieldOffsets</c> 时把所有 0 当成实例头跳过。静态存储的
    /// 第一槽就是 0（libil2cpp <c>LayoutStaticFields</c> 从 0 起排），后面 8/16
    /// 已经是表里的事实。只补缺的这一颗，不重算整张表，避免和已绑定的位移打架。
    /// </summary>
    private static int FillLeadingStaticZeroIfMissing(
        FactDb facts,
        TypeDefinition type,
        CustomAttributeCatalog? attributes,
        EvidenceSet evidence)
    {
        var stored = StaticFields(facts, type, attributes).ToArray();
        if (stored.Length == 0 || stored[0].Offset is not null)
        {
            return 0;
        }

        return facts.BindFieldOffset(stored[0].Index, 0, evidence) ? 1 : 0;
    }

    private static void RecurseNestedValueTypes(
        FactDb facts,
        IEnumerable<FieldDefinition> fields,
        TargetAbiSpec abiSpec,
        int objectHeaderSize,
        HashSet<int> visiting,
        Dictionary<int, int> actualSizes,
        CustomAttributeCatalog? attributes,
        EvidenceSet evidence)
    {
        foreach (var field in fields)
        {
            if (field.TypeIndex is { } fieldType
                && facts.TypeModels.TryGetValue(fieldType, out var model)
                && model.CanRewrite
                && NestedValueTypeDefinition(facts, model.Value) is { } nested)
            {
                _ = LayoutType(
                    facts,
                    nested,
                    abiSpec,
                    objectHeaderSize,
                    visiting,
                    actualSizes,
                    attributes,
                    evidence);
            }
        }
    }

    private static bool NeedsComputedLayout(
        FactDb facts,
        TypeDefinition type,
        CustomAttributeCatalog? attributes = null)
    {
        var instance = InstanceFields(facts, type, attributes).ToArray();
        var isValueType = IsSystemValueTypeOrEnum(facts, type);
        if (instance.Length == 0)
        {
            // 空泛型结构体在 registration 里 InstanceSize 为空，按 IL2CPP 规则补齐未装箱 1B（装箱 objectHeader+1）。
            return type.InstanceSize is not > 0 && isValueType;
        }

        if (type.InstanceSize is > 0)
        {
            if (!isValueType)
            {
                // 对引用类型来说，偏移 <= 0 位于 Il2CppObject 头内部，即使 InstanceSize > 0 仍属于未计算偏移。
                return instance.All(field => field.Offset is null or <= 0);
            }

            if (instance.Any(field => field.Offset is null))
            {
                return true;
            }

            var isExplicit = attributes?.GetStructLayout(type.Index) is { LayoutKind: 2 } || type.IsExplicitLayout;
            return !isExplicit && instance.All(field => field.Offset is null or 0);
        }

        return isValueType
            ? instance.All(field => field.Offset is null or 0)
            : instance.All(field => field.Offset is null or <= 0);
    }

    private static bool NeedsComputedStaticLayout(
        FactDb facts,
        TypeDefinition type,
        CustomAttributeCatalog? attributes)
    {
        var stored = StaticFields(facts, type, attributes).ToArray();
        return stored.Length > 0
            && stored.All(field => field.Offset is null or 0);
    }

    private static IEnumerable<FieldDefinition> InstanceFields(
        FactDb facts,
        TypeDefinition type,
        CustomAttributeCatalog? attributes = null)
    {
        for (var index = type.Fields.Start; index < type.Fields.End; index++)
        {
            if (!facts.Fields.TryGetValue(index, out var field)
                || !field.CanRewrite
                || IsStaticOrLiteral(facts, field.Value)
                || (field.Value.Offset is { } off && Il2CppFieldOffsets.IsThreadLocalStatic(off))
                || (attributes is not null
                    && field.Value.Token is { } token
                    && token != 0
                    && attributes.IsThreadStatic(type.Index, token)))
            {
                continue;
            }

            yield return field.Value;
        }
    }

    private static IEnumerable<FieldDefinition> StaticFields(
        FactDb facts,
        TypeDefinition type,
        CustomAttributeCatalog? attributes)
    {
        for (var index = type.Fields.Start; index < type.Fields.End; index++)
        {
            if (!facts.Fields.TryGetValue(index, out var field)
                || !field.CanRewrite
                || !OccupiesNormalStaticStorage(facts, type, field.Value, attributes))
            {
                continue;
            }

            yield return field.Value;
        }
    }

    private static bool IsStaticOrLiteral(FactDb facts, FieldDefinition field) =>
        field.TypeIndex is { } typeIndex
        && facts.TypeModels.TryGetValue(typeIndex, out var model)
        && (model.Value.Attributes & (FieldAttributeStatic | FieldAttributeLiteral)) != 0;

    private static bool OccupiesStaticStorage(FactDb facts, FieldDefinition field) =>
        field.TypeIndex is { } typeIndex
        && facts.TypeModels.TryGetValue(typeIndex, out var model)
        && (model.Value.Attributes & FieldAttributeStatic) != 0
        && (model.Value.Attributes & FieldAttributeLiteral) == 0;

    /// <summary>
    /// <c>FieldLayout::LayoutStaticFields</c> 只排 <c>IsNormalStatic</c>。
    /// ThreadStatic 另走 <c>LayoutThreadStaticFields</c>，不进 <c>klass-&gt;static_fields</c>；
    /// 泛型定义偏移未绑定时，通过 <c>[ThreadStaticAttribute]</c> 精准剔除，避免错位后续所有普通静态字段。
    /// </summary>
    private static bool OccupiesNormalStaticStorage(
        FactDb facts,
        TypeDefinition declaring,
        FieldDefinition field,
        CustomAttributeCatalog? attributes) =>
        OccupiesStaticStorage(facts, field)
        && (field.Offset is not { } offset
            || !Il2CppFieldOffsets.IsThreadLocalStatic(offset))
        && !(attributes is not null
            && field.Token is { } token
            && token != 0
            && attributes.IsThreadStatic(declaring.Index, token));

    private static int? ResolveParentDefinitionIndex(FactDb facts, TypeDefinition type)
    {
        if (type.ParentTypeIndex is { } direct)
        {
            return direct;
        }

        return type.ParentTypeSpecIndex is { } spec
            && facts.TypeModels.TryGetValue(spec, out var model)
            && (model.Value.GenericDefinitionIndex ?? model.Value.TypeDefinitionIndex) is { } genericParent
            && genericParent != type.Index
                ? genericParent
                : null;
    }

    private static int StartingOffset(
        FactDb facts,
        TypeDefinition type,
        TargetAbiSpec abiSpec,
        int objectHeaderSize,
        Dictionary<int, int> actualSizes,
        CustomAttributeCatalog? attributes = null,
        int depth = 0)
    {
        if (depth > MaximumDepth || IsSystemValueTypeOrEnum(facts, type))
        {
            return objectHeaderSize;
        }

        if (type.ParentTypeIndex is { } parent)
        {
            if (actualSizes.TryGetValue(parent, out var actualParent) && actualParent > 0)
            {
                return actualParent;
            }

            if (facts.Types.TryGetValue(parent, out var fact)
                && fact.Value.InstanceSize is > 0 and var size)
            {
                return size;
            }
        }

        // 泛型基类（class Derived : Base<T> / IntList : List<int>）：ParentTypeIndex 为 null，
        // 真实基类记在 ParentTypeSpecIndex（GENERICINST）里。按容器内局部形参序代换，并复用父类 Clang 尾部填充（ActualSize）。
        if (type.ParentTypeSpecIndex is { } spec
            && facts.TypeModels.TryGetValue(spec, out var parentModel)
            && (parentModel.Value.GenericDefinitionIndex ?? parentModel.Value.TypeDefinitionIndex) is { } parentDef
            && parentDef != type.Index
            && facts.Types.TryGetValue(parentDef, out var parentFact))
        {
            if (parentModel.Value.GenericArgumentTypeIndices.IsDefaultOrEmpty)
            {
                if (actualSizes.TryGetValue(parentDef, out var directActual) && directActual > 0)
                {
                    return directActual;
                }

                if (parentFact.Value.InstanceSize is > 0 and var directSize)
                {
                    return directSize;
                }
            }
            else if (ComputeInstantiatedClassActualSize(
                         facts,
                         parentFact.Value,
                         parentModel.Value.GenericArgumentTypeIndices,
                         abiSpec,
                         objectHeaderSize,
                         actualSizes,
                         depth + 1,
                         attributes) is { } instantiatedActual)
            {
                return instantiatedActual;
            }
            else if (actualSizes.TryGetValue(parentDef, out var fallbackActual) && fallbackActual > 0)
            {
                return fallbackActual;
            }
            else if (parentFact.Value.InstanceSize is > 0 and var fallbackSize)
            {
                return fallbackSize;
            }
        }

        return objectHeaderSize;
    }

    private static int? ComputeInstantiatedClassActualSize(
        FactDb facts,
        TypeDefinition definition,
        ImmutableArray<int> genericArguments,
        TargetAbiSpec abiSpec,
        int objectHeaderSize,
        Dictionary<int, int> actualSizes,
        int depth,
        CustomAttributeCatalog? attributes = null)
    {
        if (depth > MaximumDepth)
        {
            return null;
        }

        var cursor = StartingOffset(facts, definition, abiSpec, objectHeaderSize, actualSizes, attributes, depth + 1);
        foreach (var field in InstanceFields(facts, definition, attributes))
        {
            if (field.TypeIndex is not { } typeIndex
                || !facts.TypeModels.TryGetValue(typeIndex, out var model)
                || !model.CanRewrite)
            {
                return null;
            }

            var resolvedModel = model.Value;
            // ref 字段（ByRef）恒为指针宽，不能把 T 代换成值类型体积；
            // 非 ByRef 的 VAR / MVAR 必须按 GenericParameterPositions 查容器内局部序（不是全局 GenericParameterIndex）。
            if (!resolvedModel.ByRef
                && resolvedModel.Kind is VarKind or MVarKind
                && resolvedModel.GenericParameterIndex is { } gpGlobal)
            {
                var pos = facts.GenericParameterPositions.TryGetValue(gpGlobal, out var mapped)
                    ? mapped
                    : (facts.GenericParameterPositions.Count == 0 && gpGlobal is >= 0 and < 16 ? gpGlobal : -1);
                if (pos >= 0
                    && pos < genericArguments.Length
                    && facts.TypeModels.TryGetValue(genericArguments[pos], out var argModel)
                    && argModel.CanRewrite)
                {
                    resolvedModel = argModel.Value;
                }
            }

            if (TypeSizeAndAlignment(facts, resolvedModel, abiSpec, objectHeaderSize, depth + 1, attributes) is not { } layout)
            {
                return null;
            }

            var offset = AlignUp(cursor, layout.Alignment);
            cursor = offset + Math.Max(layout.Size, 1);
        }

        return cursor;
    }

    private static (int Size, int Alignment)? FieldSizeAndAlignment(
        FactDb facts,
        FieldDefinition field,
        TargetAbiSpec abiSpec,
        int objectHeaderSize,
        CustomAttributeCatalog? attributes = null,
        int depth = 0)
    {
        if (depth > MaximumDepth
            || field.TypeIndex is not { } typeIndex
            || !facts.TypeModels.TryGetValue(typeIndex, out var model)
            || !model.CanRewrite)
        {
            return null;
        }

        return TypeSizeAndAlignment(facts, model.Value, abiSpec, objectHeaderSize, depth, attributes);
    }

    private static (int Size, int Alignment)? TypeSizeAndAlignment(
        FactDb facts,
        TypeModel type,
        TargetAbiSpec abiSpec,
        int objectHeaderSize,
        int depth,
        CustomAttributeCatalog? attributes = null)
    {
        if (depth > MaximumDepth)
        {
            return null;
        }

        var pointerSize = abiSpec.PointerSize;
        if (type.ByRef)
        {
            return (pointerSize, pointerSize);
        }

        if (Primitive(type.Kind, abiSpec) is { } primitive)
        {
            return primitive;
        }

        var abiLayout = ValueTypeAbiLayout.For(abiSpec);
        if (type.Kind == GenericInstanceKind)
        {
            if (type.GenericDefinitionIndex is { } definition
                && facts.Types.TryGetValue(definition, out var generic)
                && IsSystemValueTypeOrEnum(facts, generic.Value))
            {
                if (!type.GenericArgumentTypeIndices.IsDefaultOrEmpty
                    && abiLayout.TryMeasureSequentialLayout(
                        facts,
                        definition,
                        depth + 1,
                        genericParametersAsReferences: false,
                        type.GenericArgumentTypeIndices,
                        attributes) is { } instantiated)
                {
                    return instantiated;
                }

                var realAlignment = abiLayout.TryMeasureSequentialLayout(facts, definition, depth + 1, attributes: attributes)?.Alignment;
                return ValueTypeUnboxedSize(facts, generic.Value, abiSpec, objectHeaderSize, attributes, depth + 1) is { } size
                    ? (size, realAlignment ?? AlignmentOf(size, abiSpec))
                    : null;
            }

            return (pointerSize, pointerSize);
        }

        if (type.Kind == ValueTypeKind && type.TypeDefinitionIndex is { } nested)
        {
            if (!facts.Types.TryGetValue(nested, out var nestedType))
            {
                return null;
            }

            if (nestedType.Value.ParentTypeIndex is { } parent
                && facts.Types.TryGetValue(parent, out var parentFact)
                && parentFact.Value.Namespace == "System"
                && parentFact.Value.Name == "Enum"
                && EnumUnderlyingLayout(facts, nestedType.Value, abiSpec) is { } enumLayout)
            {
                return enumLayout;
            }

            var structLayout = attributes?.GetStructLayout(nested);
            var pack = structLayout is { Pack: > 0 } ? structLayout.Value.Pack : nestedType.Value.PackingSize;
            var isExplicit = structLayout is { LayoutKind: 2 } || nestedType.Value.IsExplicitLayout;
            var measured = abiLayout.TryMeasureSequentialLayout(facts, nested, depth + 1, attributes: attributes);
            var unboxedSize = ValueTypeUnboxedSize(facts, nestedType.Value, abiSpec, objectHeaderSize, attributes, depth + 1) ?? measured?.Size;
            if (unboxedSize is not { } size)
            {
                return null;
            }

            if (isExplicit && pack == 0 && nestedType.Value.InstanceSize is > 0)
            {
                var explicitAlign = measured?.Alignment ?? AlignmentOf(size, abiSpec);
                while (explicitAlign > 1 && size % explicitAlign != 0)
                {
                    explicitAlign /= 2;
                }

                return (size, Math.Max(explicitAlign, 1));
            }

            return (size, measured?.Alignment ?? AlignmentOf(size, abiSpec));
        }

        return null;
    }

    private static int? NestedValueTypeDefinition(FactDb facts, TypeModel type)
    {
        if (type.Kind == ValueTypeKind)
        {
            return type.TypeDefinitionIndex;
        }

        if (type.Kind == GenericInstanceKind
            && type.GenericDefinitionIndex is { } definition
            && facts.Types.TryGetValue(definition, out var generic)
            && IsSystemValueTypeOrEnum(facts, generic.Value))
        {
            return definition;
        }

        return null;
    }

    private static int? ValueTypeUnboxedSize(
        FactDb facts,
        TypeDefinition type,
        TargetAbiSpec abiSpec,
        int objectHeaderSize,
        CustomAttributeCatalog? attributes = null,
        int depth = 0)
    {
        if (depth > MaximumDepth)
        {
            return null;
        }

        var structLayout = attributes?.GetStructLayout(type.Index);
        if (type.InstanceSize is > 0 and var boxed)
        {
            var fromBoxed = Math.Max(1, boxed - objectHeaderSize);
            return structLayout is { Size: > 0 } sl && sl.Size > fromBoxed ? sl.Size : fromBoxed;
        }

        var measured = 0;
        var maxAlign = 1;
        var isExplicit = structLayout is { LayoutKind: 2 } || type.IsExplicitLayout;
        var pack = structLayout is { Pack: > 0 } ? structLayout.Value.Pack : type.PackingSize;
        var hasUnalignedOffset = false;
        var relativeOffsets = isExplicit && pack == 0 ? new List<int>() : null;
        foreach (var field in InstanceFields(facts, type))
        {
            if (field.Offset is not { } offset || offset < 0)
            {
                return null;
            }

            var rel = offset >= objectHeaderSize ? offset - objectHeaderSize : offset;
            var fieldSize = 1;
            var fieldAlign = 1;
            if (FieldSizeAndAlignment(facts, field, abiSpec, objectHeaderSize, attributes: attributes, depth: depth + 1) is { } layout)
            {
                fieldSize = Math.Max(layout.Size, 1);
                fieldAlign = pack > 0 ? Math.Min(layout.Alignment, pack) : layout.Alignment;
            }

            if (isExplicit && pack == 0)
            {
                relativeOffsets?.Add(rel);
                if (fieldAlign > 1 && rel % fieldAlign != 0)
                {
                    hasUnalignedOffset = true;
                }
            }

            maxAlign = Math.Max(maxAlign, fieldAlign);
            measured = Math.Max(measured, rel + fieldSize);
        }

        if (measured <= 0)
        {
            return structLayout is { Size: > 0 } explicitOnly ? explicitOnly.Size : null;
        }

        if (isExplicit && pack == 0 && hasUnalignedOffset && relativeOffsets is { Count: > 0 })
        {
            maxAlign = Math.Max(1, InferPackedAlignment(maxAlign, relativeOffsets));
        }

        var aligned = AlignUp(measured, maxAlign);
        return structLayout is { Size: > 0 } explicitSize && explicitSize.Size > aligned
            ? explicitSize.Size
            : aligned;
    }

    private static int InferPackedAlignment(int naturalAlignment, IReadOnlyList<int> relativeOffsets)
    {
        var gcd = Math.Max(naturalAlignment, 1);
        foreach (var rel in relativeOffsets)
        {
            if (rel <= 0)
            {
                continue;
            }

            while (gcd > 1 && rel % gcd != 0)
            {
                gcd /= 2;
            }
        }

        return Math.Max(gcd, 1);
    }

    private static (int Size, int Alignment)? EnumUnderlyingLayout(FactDb facts, TypeDefinition type, TargetAbiSpec abiSpec)
    {
        foreach (var field in InstanceFields(facts, type))
        {
            if (field.TypeIndex is not { } typeIndex
                || !facts.TypeModels.TryGetValue(typeIndex, out var model)
                || Primitive(model.Value.Kind, abiSpec) is not { } primitive)
            {
                continue;
            }

            return primitive;
        }

        return (4, 4);
    }

    private static (int Size, int Alignment)? Primitive(int kind, TargetAbiSpec abiSpec) => kind switch
    {
        BooleanKind or Int8Kind or UInt8Kind => (1, 1),
        CharKind or Int16Kind or UInt16Kind => (2, 2),
        Int32Kind or UInt32Kind or Float32Kind => (4, 4),
        Int64Kind or UInt64Kind => (8, abiSpec.Int64AlignmentBytes),
        Float64Kind => (8, abiSpec.DoubleAlignmentBytes),
        TypedByRefKind => (abiSpec.PointerSize * 3, abiSpec.PointerSize),
        StringKind or PointerKind or ByRefKind or ClassKind or VarKind
            or ArrayKind or IntPtrKind or UIntPtrKind
            or FunctionPointerKind or ObjectKind or SzArrayKind or MVarKind =>
            (abiSpec.PointerSize, abiSpec.PointerSize),
        _ => null
    };

    private static int AlignmentOf(int size, TargetAbiSpec abiSpec) => size switch
    {
        <= 1 => 1,
        <= 2 => 2,
        <= 4 => 4,
        _ => Math.Max(abiSpec.PointerSize, Math.Max(abiSpec.Int64AlignmentBytes, abiSpec.DoubleAlignmentBytes))
    };

    private static int AlignUp(int value, int alignment) =>
        alignment <= 1 ? value : (value + alignment - 1) / alignment * alignment;
}
