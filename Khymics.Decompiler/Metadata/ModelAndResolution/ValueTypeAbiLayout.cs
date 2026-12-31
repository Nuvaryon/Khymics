using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Metadata;

public interface IAbiValueTypeLayout
{
    TargetAbiSpec AbiSpec { get; }

    Aapcs64Type? ClassifyHomogeneousFloatAggregate(
        FactDb facts,
        int typeDefinitionIndex,
        ImmutableArray<int> genericArguments = default,
        CustomAttributeCatalog? attributes = null);

    Aapcs64Type? TryClassifyGeneralRegisterReturn(
        FactDb facts,
        int typeDefinitionIndex,
        CustomAttributeCatalog? attributes = null);

    Aapcs64Type? TryClassifyManagedValueReturn(
        FactDb facts,
        int typeDefinitionIndex,
        CustomAttributeCatalog? attributes = null);

    Aapcs64Type? FromUnboxedSize(int size, int? alignment = null);

    Aapcs64Type? TryClassifyReferenceSharedValue(
        FactDb facts,
        int typeDefinitionIndex,
        ImmutableArray<int> genericArguments = default,
        CustomAttributeCatalog? attributes = null);

    bool IsTwoRegisterAggregate(Aapcs64Type? type);

    bool IsIndirectStructureReturn(Aapcs64Type? type);

    bool IsSingleRegisterInteger(Aapcs64Type? type);

    (int Size, int Alignment)? TryMeasureSequentialLayout(
        FactDb facts,
        int typeDefinitionIndex,
        int depth,
        bool genericParametersAsReferences = false,
        ImmutableArray<int> genericArguments = default,
        CustomAttributeCatalog? attributes = null);
}

/// <summary>
/// 从 <see cref="FactDb"/> 的类型/字段事实算出值类型在各目标 ABI 下的传递形状（默认 AAPCS64）。
///
/// 关键是「同构浮点聚合（HFA）」：在支持 HFA 的 ABI（AAPCS64/AAPCS32）下，一个只由同一种浮点
/// （全 <c>float</c> 或全 <c>double</c>）、递归展开后总数 ≤4 的值类型走浮点寄存器，而 Win64/SysV x64
/// 不使用 HFA。
///
/// 判定完全基于字段事实，不靠猜：字段的类型 kind（<c>Il2CppTypeEnum</c>）直接给出是不是浮点、
/// 是不是需要继续展开的值类型；<c>static</c>/<c>const</c> 字段没有实例存储，按 ABI 不计入布局。
/// 任一字段事实缺失（偏移、类型模型查不到）就返回 <c>null</c>——宁可保持既有行为，也不产出一个
/// 依据不全的分类。
/// </summary>
public static class ValueTypeAbiLayout
{
    private static readonly IAbiValueTypeLayout DefaultAapcs64 = new AbiValueTypeLayoutImpl(TargetAbiSpec.Aapcs64);

    public static IAbiValueTypeLayout For(TargetAbiSpec abiSpec)
    {
        ArgumentNullException.ThrowIfNull(abiSpec);
        return abiSpec == TargetAbiSpec.Aapcs64
            ? DefaultAapcs64
            : new AbiValueTypeLayoutImpl(abiSpec);
    }

    public static IAbiValueTypeLayout For(TargetAbi abi)
    {
        ArgumentNullException.ThrowIfNull(abi);
        return For(TargetAbiSpec.From(abi));
    }

    public static Aapcs64Type? ClassifyHomogeneousFloatAggregate(
        FactDb facts,
        int typeDefinitionIndex,
        ImmutableArray<int> genericArguments = default,
        CustomAttributeCatalog? attributes = null) =>
        DefaultAapcs64.ClassifyHomogeneousFloatAggregate(facts, typeDefinitionIndex, genericArguments, attributes);

    public static Aapcs64Type? TryClassifyGeneralRegisterReturn(
        FactDb facts,
        int typeDefinitionIndex,
        CustomAttributeCatalog? attributes = null) =>
        DefaultAapcs64.TryClassifyGeneralRegisterReturn(facts, typeDefinitionIndex, attributes);

    public static Aapcs64Type? TryClassifyManagedValueReturn(
        FactDb facts,
        int typeDefinitionIndex,
        CustomAttributeCatalog? attributes = null) =>
        DefaultAapcs64.TryClassifyManagedValueReturn(facts, typeDefinitionIndex, attributes);

    public static Aapcs64Type? FromUnboxedSize(int size, int? alignment = null) =>
        DefaultAapcs64.FromUnboxedSize(size, alignment);

    public static Aapcs64Type? TryClassifyReferenceSharedValue(
        FactDb facts,
        int typeDefinitionIndex,
        ImmutableArray<int> genericArguments = default,
        CustomAttributeCatalog? attributes = null) =>
        DefaultAapcs64.TryClassifyReferenceSharedValue(facts, typeDefinitionIndex, genericArguments, attributes);

    public static bool IsTwoRegisterAggregate(Aapcs64Type? type) =>
        DefaultAapcs64.IsTwoRegisterAggregate(type);

    public static bool IsIndirectStructureReturn(Aapcs64Type? type) =>
        DefaultAapcs64.IsIndirectStructureReturn(type);

    public static bool IsSingleRegisterInteger(Aapcs64Type? type) =>
        DefaultAapcs64.IsSingleRegisterInteger(type);

    internal static (int Size, int Alignment)? TryMeasureSequentialLayout(
        FactDb facts,
        int typeDefinitionIndex,
        int depth,
        bool genericParametersAsReferences = false,
        ImmutableArray<int> genericArguments = default,
        CustomAttributeCatalog? attributes = null) =>
        DefaultAapcs64.TryMeasureSequentialLayout(
            facts,
            typeDefinitionIndex,
            depth,
            genericParametersAsReferences,
            genericArguments,
            attributes);

    private sealed class AbiValueTypeLayoutImpl(TargetAbiSpec abiSpec) : IAbiValueTypeLayout
    {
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
        private const int ArrayKind = 0x14;
        private const int IntPtrKind = 0x18;
        private const int UIntPtrKind = 0x19;
        private const int ObjectKind = 0x1C;
        private const int SzArrayKind = 0x1D;
        private const int GenericParameterVarKind = 0x13;
        private const int GenericParameterMVarKind = 0x1E;
        private const int GenericInstanceKind = 0x15;

        private const int FieldAttributeStatic = 0x10;
        private const int FieldAttributeLiteral = 0x40;

        private const int MaximumDepth = 8;
        private const int MaximumHfaElements = 4;

        public TargetAbiSpec AbiSpec { get; } = abiSpec;

        private int ObjectHeader => AbiSpec.ObjectHeaderBytes;
        private int PointerSize => AbiSpec.PointerSize;

        public Aapcs64Type? ClassifyHomogeneousFloatAggregate(
            FactDb facts,
            int typeDefinitionIndex,
            ImmutableArray<int> genericArguments = default,
            CustomAttributeCatalog? attributes = null)
        {
            ArgumentNullException.ThrowIfNull(facts);
            if (!AbiSpec.SupportsHomogeneousFloatAggregate)
            {
                return null;
            }

            var components = new List<int>();
            var cursor = 0;
            if (!CollectFloatComponents(facts, typeDefinitionIndex, components, ref cursor, 0, genericArguments, attributes)
                || components.Count is < 1 or > MaximumHfaElements)
            {
                return null;
            }

            var elementKind = components[0];
            if (components.Any(kind => kind != elementKind))
            {
                return null;
            }

            var elementBytes = elementKind == Float64Kind ? 8 : 4;
            var expectedBytes = components.Count * elementBytes;
            if (cursor != expectedBytes)
            {
                return null;
            }

            if (genericArguments.IsDefaultOrEmpty
                && facts.Types.TryGetValue(typeDefinitionIndex, out var typeFact)
                && UnboxedSizeFromBoxedInstance(typeFact.Value) is { } unboxedSize
                && unboxedSize != expectedBytes)
            {
                return null;
            }

            if (genericArguments.IsDefaultOrEmpty
                && attributes?.GetStructLayout(typeDefinitionIndex) is { Size: > 0 } structLayout
                && structLayout.Size != expectedBytes)
            {
                return null;
            }

            return Aapcs64Type.Hfa(
                elementKind == Float64Kind ? Aapcs64TypeKind.Float64 : Aapcs64TypeKind.Float32,
                components.Count);
        }

        public Aapcs64Type? TryClassifyGeneralRegisterReturn(
            FactDb facts,
            int typeDefinitionIndex,
            CustomAttributeCatalog? attributes = null)
        {
            ArgumentNullException.ThrowIfNull(facts);
            if (TryMeasureSequentialSize(facts, typeDefinitionIndex, 0, attributes: attributes) is not { } size
                || size < 1
                || size > PointerSize)
            {
                return null;
            }

            if (AbiSpec.RequirePowerOfTwoAggregateReturn && !IsPowerOfTwo(size))
            {
                return null;
            }

            return size <= 4 ? Aapcs64Type.Int32 : Aapcs64Type.Int64;
        }

        public Aapcs64Type? TryClassifyManagedValueReturn(
            FactDb facts,
            int typeDefinitionIndex,
            CustomAttributeCatalog? attributes = null)
        {
            ArgumentNullException.ThrowIfNull(facts);
            if (ClassifyHomogeneousFloatAggregate(facts, typeDefinitionIndex, attributes: attributes) is { } hfa)
            {
                return hfa;
            }

            var measuredLayout = TryMeasureSequentialLayout(facts, typeDefinitionIndex, 0, attributes: attributes);
            int size;
            int alignment;
            if (facts.Types.TryGetValue(typeDefinitionIndex, out var type)
                && UnboxedSizeFromBoxedInstance(type.Value) is { } fromMetadata
                && fromMetadata >= 1)
            {
                size = fromMetadata;
                alignment = measuredLayout?.Alignment ?? AlignmentFor(size);
            }
            else if (measuredLayout is { } measured && measured.Size >= 1)
            {
                size = measured.Size;
                alignment = measured.Alignment;
            }
            else
            {
                return null;
            }

            return FromUnboxedSize(size, alignment);
        }

        public Aapcs64Type? FromUnboxedSize(int size, int? alignment = null)
        {
            if (size < 1)
            {
                return null;
            }

            if (AbiSpec.RequirePowerOfTwoAggregateReturn && !IsPowerOfTwo(size))
            {
                return Aapcs64Type.Aggregate(size, alignment is > 0 ? alignment.Value : AlignmentFor(size));
            }

            if (size <= 4)
            {
                return Aapcs64Type.Int32;
            }

            if (PointerSize >= 8 && size <= 8)
            {
                return Aapcs64Type.Int64;
            }

            return Aapcs64Type.Aggregate(size, alignment is > 0 ? alignment.Value : AlignmentFor(size));
        }

        public Aapcs64Type? TryClassifyReferenceSharedValue(
            FactDb facts,
            int typeDefinitionIndex,
            ImmutableArray<int> genericArguments = default,
            CustomAttributeCatalog? attributes = null)
        {
            ArgumentNullException.ThrowIfNull(facts);
            if (TryMeasureSequentialSize(
                    facts,
                    typeDefinitionIndex,
                    0,
                    genericParametersAsReferences: true,
                    genericArguments,
                    attributes) is not { } size
                || size < 1)
            {
                return null;
            }

            return FromUnboxedSize(size);
        }

        public bool IsTwoRegisterAggregate(Aapcs64Type? type) =>
            type is { Kind: Aapcs64TypeKind.Aggregate }
            && !type.IsHomogeneousAggregate
            && !IsIndirectStructureReturn(type)
            && type.Size > PointerSize
            && type.Size <= AbiSpec.MaxDirectAggregateReturnBytes;

        public bool IsIndirectStructureReturn(Aapcs64Type? type)
        {
            if (type is not { Kind: Aapcs64TypeKind.Aggregate } || type.IsHomogeneousAggregate)
            {
                return false;
            }

            if (AbiSpec.RequirePowerOfTwoAggregateReturn && !IsPowerOfTwo(type.Size))
            {
                return true;
            }

            return type.Size > AbiSpec.MaxDirectAggregateReturnBytes;
        }

        public bool IsSingleRegisterInteger(Aapcs64Type? type) =>
            type is { Kind: Aapcs64TypeKind.Integer }
            && type.Size >= 1
            && type.Size <= PointerSize;

        private bool CollectFloatComponents(
            FactDb facts,
            int typeDefinitionIndex,
            List<int> components,
            ref int expectedByteOffset,
            int depth,
            ImmutableArray<int> genericArguments = default,
            CustomAttributeCatalog? attributes = null)
        {
            if (depth > MaximumDepth
                || !facts.Types.TryGetValue(typeDefinitionIndex, out var type)
                || !type.CanRewrite)
            {
                return false;
            }

            var definition = type.Value;
            var structLayout = attributes?.GetStructLayout(typeDefinitionIndex);
            var isExplicit = structLayout is { LayoutKind: 2 } || definition.IsExplicitLayout;
            var startComponents = components.Count;
            var startOffset = expectedByteOffset;
            var instanceFields = 0;
            for (var index = definition.Fields.Start; index < definition.Fields.End; index++)
            {
                if (!facts.Fields.TryGetValue(index, out var field) || !field.CanRewrite)
                {
                    return false;
                }

                if (field.Value.TypeIndex is not { } fieldTypeIndex
                    || !facts.TypeModels.TryGetValue(fieldTypeIndex, out var model)
                    || !model.CanRewrite)
                {
                    return false;
                }

                var fieldType = model.Value;
                if ((fieldType.Attributes & (FieldAttributeStatic | FieldAttributeLiteral)) != 0
                    || (field.Value.Offset is { } tlsOff && Il2CppFieldOffsets.IsThreadLocalStatic(tlsOff))
                    || (field.Value.Token is { } tlsTok && tlsTok != 0 && attributes?.IsThreadStatic(typeDefinitionIndex, tlsTok) == true))
                {
                    continue;
                }

                if (fieldType.ByRef)
                {
                    return false;
                }

                if (fieldType.Kind == ValueTypeKind && fieldType.TypeDefinitionIndex == typeDefinitionIndex)
                {
                    continue;
                }

                int? relativeOffset = null;
                if (isExplicit
                    && field.Value.Token is { } fieldToken
                    && attributes?.GetFieldOffset(typeDefinitionIndex, fieldToken) is { } attrOffset
                    && attrOffset >= 0)
                {
                    relativeOffset = attrOffset;
                }
                else if ((genericArguments.IsDefaultOrEmpty || isExplicit)
                    && field.Value.Offset is { } rawOffset
                    && rawOffset >= ObjectHeader)
                {
                    relativeOffset = rawOffset - ObjectHeader;
                }

                if (relativeOffset is { } rel && rel != expectedByteOffset - startOffset)
                {
                    return false;
                }

                instanceFields++;
                if (!CollectFloatType(facts, fieldType, components, ref expectedByteOffset, depth, genericArguments, attributes))
                {
                    return false;
                }

                if (components.Count > MaximumHfaElements)
                {
                    return false;
                }
            }

            if (instanceFields == 0 || components.Count == startComponents)
            {
                return false;
            }

            if (definition.InlineArrayLength is { } inlineLen and > 1)
            {
                if (instanceFields != 1)
                {
                    return false;
                }

                var singleCount = components.Count - startComponents;
                var singleBytes = expectedByteOffset - startOffset;
                if ((long)singleCount * inlineLen > MaximumHfaElements)
                {
                    return false;
                }

                for (var copy = 1; copy < inlineLen; copy++)
                {
                    for (var c = 0; c < singleCount; c++)
                    {
                        components.Add(components[startComponents + c]);
                    }

                    expectedByteOffset += singleBytes;
                }
            }

            var localBytes = expectedByteOffset - startOffset;
            if (genericArguments.IsDefaultOrEmpty
                && UnboxedSizeFromBoxedInstance(definition) is { } unboxedSize
                && unboxedSize != localBytes)
            {
                return false;
            }

            if (structLayout is { Size: > 0 } && structLayout.Value.Size != localBytes)
            {
                return false;
            }

            return components.Count <= MaximumHfaElements;
        }

        private bool CollectFloatType(
            FactDb facts,
            TypeModel fieldType,
            List<int> components,
            ref int expectedByteOffset,
            int depth,
            ImmutableArray<int> genericArguments,
            CustomAttributeCatalog? attributes = null)
        {
            if (depth > MaximumDepth || fieldType.ByRef)
            {
                return false;
            }

            if (fieldType.Kind == GenericParameterVarKind
                && !genericArguments.IsDefaultOrEmpty
                && GenericParameterPosition(facts, fieldType) is { } pos
                && pos >= 0
                && pos < genericArguments.Length
                && facts.TypeModels.TryGetValue(genericArguments[pos], out var substituted)
                && substituted.CanRewrite
                && substituted.Value.Kind is not (GenericParameterVarKind or GenericParameterMVarKind))
            {
                return CollectFloatType(facts, substituted.Value, components, ref expectedByteOffset, depth + 1, default, attributes);
            }

            switch (fieldType.Kind)
            {
                case Float32Kind:
                    expectedByteOffset = AlignUp(expectedByteOffset, 4) + 4;
                    components.Add(Float32Kind);
                    return true;
                case Float64Kind:
                    expectedByteOffset = AlignUp(expectedByteOffset, AbiSpec.DoubleAlignmentBytes) + 8;
                    components.Add(Float64Kind);
                    return true;
                case ValueTypeKind:
                    if (fieldType.TypeDefinitionIndex is not { } nested)
                    {
                        return false;
                    }

                    return CollectFloatComponents(facts, nested, components, ref expectedByteOffset, depth + 1, attributes: attributes);
                case GenericInstanceKind:
                    if (fieldType.GenericDefinitionIndex is not { } genericDef
                        || !facts.Types.TryGetValue(genericDef, out var genericFact)
                        || !IsValueTypeDefinition(facts, genericFact.Value)
                        || fieldType.GenericArgumentTypeIndices.IsDefaultOrEmpty)
                    {
                        return false;
                    }

                    var nestedArgs = SubstituteGenericArgumentIndices(facts, fieldType.GenericArgumentTypeIndices, genericArguments);
                    return CollectFloatComponents(facts, genericDef, components, ref expectedByteOffset, depth + 1, nestedArgs, attributes);
                default:
                    return false;
            }
        }

        private int? TryMeasureSequentialSize(
            FactDb facts,
            int typeDefinitionIndex,
            int depth,
            bool genericParametersAsReferences = false,
            ImmutableArray<int> genericArguments = default,
            CustomAttributeCatalog? attributes = null) =>
            TryMeasureSequentialLayout(facts, typeDefinitionIndex, depth, genericParametersAsReferences, genericArguments, attributes)?.Size;

        public (int Size, int Alignment)? TryMeasureSequentialLayout(
            FactDb facts,
            int typeDefinitionIndex,
            int depth,
            bool genericParametersAsReferences = false,
            ImmutableArray<int> genericArguments = default,
            CustomAttributeCatalog? attributes = null)
        {
            if (depth > MaximumDepth
                || !facts.Types.TryGetValue(typeDefinitionIndex, out var type)
                || !type.CanRewrite)
            {
                return null;
            }

            var definition = type.Value;
            var structLayout = attributes?.GetStructLayout(typeDefinitionIndex);
            var isExplicit = structLayout is { LayoutKind: 2 } || definition.IsExplicitLayout;
            var pack = structLayout is { Pack: > 0 } ? structLayout.Value.Pack : definition.PackingSize;
            var declaredSize = structLayout is { Size: > 0 } ? structLayout.Value.Size : 0;

            var size = 0;
            var alignment = 1;
            var instanceFields = 0;
            var allExplicitOffsets = genericArguments.IsDefaultOrEmpty;
            var explicitEnd = 0;
            var hasUnalignedExplicitOffset = false;
            for (var index = definition.Fields.Start; index < definition.Fields.End; index++)
            {
                if (!facts.Fields.TryGetValue(index, out var field) || !field.CanRewrite)
                {
                    return null;
                }

                if (field.Value.TypeIndex is not { } fieldTypeIndex
                    || !facts.TypeModels.TryGetValue(fieldTypeIndex, out var model)
                    || !model.CanRewrite)
                {
                    return null;
                }

                var fieldType = model.Value;
                if ((fieldType.Attributes & (FieldAttributeStatic | FieldAttributeLiteral)) != 0
                    || (field.Value.Offset is { } tlsOff && Il2CppFieldOffsets.IsThreadLocalStatic(tlsOff))
                    || (field.Value.Token is { } tlsTok && tlsTok != 0 && attributes?.IsThreadStatic(typeDefinitionIndex, tlsTok) == true))
                {
                    continue;
                }

                if (!fieldType.ByRef
                    && fieldType.Kind == ValueTypeKind
                    && fieldType.TypeDefinitionIndex == typeDefinitionIndex)
                {
                    continue;
                }

                if (TryFieldLayout(facts, fieldType, depth, genericParametersAsReferences, genericArguments, attributes) is not { } layout)
                {
                    return null;
                }

                var effectiveFieldAlign = pack > 0 ? Math.Min(layout.Alignment, pack) : layout.Alignment;
                instanceFields++;
                size = AlignUp(size, effectiveFieldAlign) + layout.Size;
                alignment = Math.Max(alignment, effectiveFieldAlign);

                int? relOffset = null;
                if (field.Value.Offset is { } rawOffset && rawOffset >= ObjectHeader)
                {
                    relOffset = rawOffset - ObjectHeader;
                }
                else if (isExplicit
                    && field.Value.Token is { } fieldToken
                    && attributes?.GetFieldOffset(typeDefinitionIndex, fieldToken) is { } attrOffset
                    && attrOffset >= 0)
                {
                    relOffset = attrOffset;
                }

                if (allExplicitOffsets && relOffset is { } rel)
                {
                    if (effectiveFieldAlign > 1 && rel % effectiveFieldAlign != 0)
                    {
                        hasUnalignedExplicitOffset = true;
                    }

                    explicitEnd = Math.Max(explicitEnd, rel + layout.Size);
                }
                else
                {
                    allExplicitOffsets = false;
                }
            }

            if (instanceFields == 0)
            {
                return IsValueTypeDefinition(facts, definition) ? (Math.Max(1, declaredSize), 1) : null;
            }

            if (definition.InlineArrayLength is { } inlineLen and > 1 && instanceFields == 1)
            {
                var stride = AlignUp(size, alignment);
                var total = (long)stride * inlineLen;
                return total <= int.MaxValue ? ((int)total, alignment) : null;
            }

            if (allExplicitOffsets && explicitEnd > 0)
            {
                var explicitAlign = pack > 0
                    ? Math.Min(alignment, pack)
                    : hasUnalignedExplicitOffset
                        ? InferPackedAlignment(facts, definition, alignment, attributes)
                        : alignment;
                var baseExplicitSize = Math.Max(explicitEnd, declaredSize);
                var finalExplicitSize = AlignUp(baseExplicitSize, explicitAlign);
                return (finalExplicitSize, explicitAlign);
            }

            var sequentialSize = Math.Max(size, declaredSize);
            return (AlignUp(sequentialSize, alignment), alignment);
        }

        private int InferPackedAlignment(
            FactDb facts,
            TypeDefinition definition,
            int naturalAlignment,
            CustomAttributeCatalog? attributes = null)
        {
            var gcd = Math.Max(naturalAlignment, 1);
            var isExplicit = attributes?.GetStructLayout(definition.Index) is { LayoutKind: 2 } || definition.IsExplicitLayout;
            for (var i = definition.Fields.Start; i < definition.Fields.End; i++)
            {
                if (!facts.Fields.TryGetValue(i, out var field))
                {
                    continue;
                }

                int? rel = null;
                if (field.Value.Offset is { } rawOffset && rawOffset > ObjectHeader)
                {
                    rel = rawOffset - ObjectHeader;
                }
                else if (isExplicit
                    && field.Value.Token is { } fieldToken
                    && attributes?.GetFieldOffset(definition.Index, fieldToken) is { } attrOffset
                    && attrOffset > 0)
                {
                    rel = attrOffset;
                }

                if (rel is { } offsetValue)
                {
                    while (gcd > 1 && offsetValue % gcd != 0)
                    {
                        gcd /= 2;
                    }
                }
            }

            return Math.Max(gcd, 1);
        }

        private (int Size, int Alignment)? TryFieldLayout(
            FactDb facts,
            TypeModel fieldType,
            int depth,
            bool genericParametersAsReferences = false,
            ImmutableArray<int> genericArguments = default,
            CustomAttributeCatalog? attributes = null)
        {
            if (depth > MaximumDepth)
            {
                return null;
            }

            if (fieldType.ByRef)
            {
                return (PointerSize, PointerSize);
            }

            if (fieldType.Kind is 0x1F or 0x20
                && fieldType.ElementTypeIndex is { } modElem
                && facts.TypeModels.TryGetValue(modElem, out var underlying))
            {
                return TryFieldLayout(facts, underlying.Value, depth + 1, genericParametersAsReferences, genericArguments, attributes);
            }

            if (fieldType.Kind == GenericParameterVarKind
                && !genericArguments.IsDefaultOrEmpty
                && GenericParameterPosition(facts, fieldType) is { } pos
                && pos >= 0
                && pos < genericArguments.Length
                && facts.TypeModels.TryGetValue(genericArguments[pos], out var substituted)
                && substituted.CanRewrite
                && substituted.Value.Kind is not (GenericParameterVarKind or GenericParameterMVarKind))
            {
                return TryFieldLayout(facts, substituted.Value, depth + 1, genericParametersAsReferences, attributes: attributes);
            }

            if (genericParametersAsReferences && fieldType.Kind is GenericParameterVarKind or GenericParameterMVarKind)
            {
                return (PointerSize, PointerSize);
            }

            if (fieldType.Kind == 0x16)
            {
                if (fieldType.TypeDefinitionIndex is { } trDef
                    && TryMeasureSequentialLayout(facts, trDef, depth + 1, genericParametersAsReferences, attributes: attributes) is { } trLayout)
                {
                    return trLayout;
                }

                foreach (var pair in facts.Types)
                {
                    if (pair.Value.Value.Namespace == "System"
                        && pair.Value.Value.Name == "TypedReference"
                        && TryMeasureSequentialLayout(facts, pair.Key, depth + 1, genericParametersAsReferences, attributes: attributes) is { } measuredTr)
                    {
                        return measuredTr;
                    }
                }

                return (3 * PointerSize, PointerSize);
            }

            if (PrimitiveLayout(fieldType.Kind) is { } primitive)
            {
                return primitive;
            }

            if (fieldType.Kind == ValueTypeKind && fieldType.TypeDefinitionIndex is { } nested)
            {
                if (TryMeasureSequentialLayout(facts, nested, depth + 1, genericParametersAsReferences, attributes: attributes) is { } nestedLayout)
                {
                    if (facts.Types.TryGetValue(nested, out var nestedType)
                        && UnboxedSizeFromBoxedInstance(nestedType.Value) is { } boxedNested
                        && boxedNested > nestedLayout.Size)
                    {
                        return (boxedNested, nestedLayout.Alignment);
                    }

                    return nestedLayout;
                }

                return facts.Types.TryGetValue(nested, out var fallbackType)
                    && UnboxedSizeFromBoxedInstance(fallbackType.Value) is { } boxedFallback
                    ? (boxedFallback, AlignmentFor(boxedFallback))
                    : null;
            }

            if (fieldType.Kind == GenericInstanceKind
                && fieldType.GenericDefinitionIndex is { } genericDefinition
                && facts.Types.TryGetValue(genericDefinition, out var generic))
            {
                if (IsValueTypeDefinition(facts, generic.Value))
                {
                    var nestedArgs = SubstituteGenericArgumentIndices(facts, fieldType.GenericArgumentTypeIndices, genericArguments);
                    if (TryMeasureSequentialLayout(facts, genericDefinition, depth + 1, genericParametersAsReferences, nestedArgs, attributes) is { } instantiatedLayout)
                    {
                        if (nestedArgs.IsDefaultOrEmpty
                            && UnboxedSizeFromBoxedInstance(generic.Value) is { } fixedBoxed
                            && fixedBoxed > instantiatedLayout.Size)
                        {
                            return (fixedBoxed, instantiatedLayout.Alignment);
                        }

                        return instantiatedLayout;
                    }

                    return null;
                }

                return (PointerSize, PointerSize);
            }

            return null;
        }

        private static ImmutableArray<int> SubstituteGenericArgumentIndices(
            FactDb facts,
            ImmutableArray<int> nestedArgs,
            ImmutableArray<int> enclosingArgs)
        {
            if (nestedArgs.IsDefaultOrEmpty || enclosingArgs.IsDefaultOrEmpty)
            {
                return nestedArgs;
            }

            var changed = false;
            var builder = ImmutableArray.CreateBuilder<int>(nestedArgs.Length);
            foreach (var argIdx in nestedArgs)
            {
                if (facts.TypeModels.TryGetValue(argIdx, out var argModel)
                    && argModel.CanRewrite
                    && argModel.Value.Kind == GenericParameterVarKind
                    && GenericParameterPosition(facts, argModel.Value) is { } pos
                    && pos >= 0
                    && pos < enclosingArgs.Length)
                {
                    builder.Add(enclosingArgs[pos]);
                    changed = true;
                }
                else
                {
                    builder.Add(argIdx);
                }
            }

            return changed ? builder.MoveToImmutable() : nestedArgs;
        }

        private static int? GenericParameterPosition(FactDb facts, TypeModel model)
        {
            if (model.GenericParameterIndex is not { } global)
            {
                return 0;
            }

            if (facts.GenericParameterPositions.TryGetValue(global, out var position))
            {
                return position;
            }

            return global < 16 ? global : null;
        }

        private static bool IsValueTypeDefinition(FactDb facts, TypeDefinition type)
        {
            if (type.IsValueTypeFlag == true)
            {
                return true;
            }

            return type.ParentTypeIndex is { } parent
                && facts.Types.TryGetValue(parent, out var fact)
                && fact.Value.Namespace == "System"
                && fact.Value.Name is "ValueType" or "Enum";
        }

        private int? UnboxedSizeFromBoxedInstance(TypeDefinition type)
        {
            if (type.InstanceSize is not { } boxed || boxed <= 0)
            {
                return null;
            }

            return boxed > ObjectHeader
                ? boxed - ObjectHeader
                : boxed == ObjectHeader ? 1 : boxed;
        }

        private (int Size, int Alignment)? PrimitiveLayout(int kind) => kind switch
        {
            BooleanKind or Int8Kind or UInt8Kind => (1, 1),
            CharKind or Int16Kind or UInt16Kind => (2, 2),
            Int32Kind or UInt32Kind or Float32Kind => (4, 4),
            Int64Kind or UInt64Kind => (8, AbiSpec.Int64AlignmentBytes),
            Float64Kind => (8, AbiSpec.DoubleAlignmentBytes),
            0x16 => (3 * PointerSize, PointerSize),
            StringKind or PointerKind or ByRefKind or ClassKind
                or ArrayKind or IntPtrKind or UIntPtrKind or 0x1B or ObjectKind or SzArrayKind =>
                (PointerSize, PointerSize),
            _ => null
        };

        private int AlignmentFor(int size) => size switch
        {
            <= 1 => 1,
            <= 2 => 2,
            <= 4 => 4,
            _ => Math.Max(PointerSize, Math.Max(AbiSpec.Int64AlignmentBytes, AbiSpec.DoubleAlignmentBytes))
        };

        private static bool IsPowerOfTwo(int value) => value > 0 && (value & (value - 1)) == 0;

        private static int AlignUp(int value, int alignment) =>
            alignment <= 1 ? value : (value + alignment - 1) / alignment * alignment;
    }
}
