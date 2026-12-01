using Khymics.Decompiler.Disassembly;

namespace Khymics.Decompiler.Metadata;

/// <summary>
/// 从 <see cref="FactDb"/> 的类型/字段事实算出值类型在 AAPCS64 下的传递形状。
///
/// 关键是「同构浮点聚合（HFA）」：一个只由同一种浮点（全 <c>float</c> 或全 <c>double</c>）、
/// 递归展开后总数 ≤4 的值类型，按 ABI 走 <c>v0..v3</c> 而不是通用寄存器或指针——Unity 的
/// <c>Vector2/3/4</c>、<c>Color</c>、<c>Quaternion</c> 全是这一类。少了这一步，签名里的它们会被
/// 当成 <c>Pointer</c>，参数/返回的寄存器族整个错位。
///
/// 判定完全基于字段事实，不靠猜：字段的类型 kind（<c>Il2CppTypeEnum</c>）直接给出是不是浮点、
/// 是不是需要继续展开的值类型；<c>static</c>/<c>const</c> 字段没有实例存储，按 ABI 不计入布局。
/// 任一字段事实缺失（偏移、类型模型查不到）就返回 <c>null</c>——宁可保持既有行为，也不产出一个
/// 依据不全的分类。
/// </summary>
public static class ValueTypeAbiLayout
{
    // Il2CppTypeEnum：与 FactDbSemanticAdapters 的类型解析用的是同一套编码。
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

    /// <summary>
    /// ARM64 上 <c>Il2CppObject</c> 是 klass+monitor 两个指针。metadata 的
    /// <c>instance_size</c> 对值类型是装箱体积，未装箱要减掉头。2020–6000 同一套。
    /// </summary>
    private const int Arm64ObjectHeader = 16;

    // FieldAttributes：static 与 literal 的字段不占实例布局，运行时也是按字段类型的 attrs 判的。
    private const int FieldAttributeStatic = 0x10;
    private const int FieldAttributeLiteral = 0x40;

    private const int MaximumDepth = 8;
    private const int MaximumHfaElements = 4;

    /// <summary>
    /// 若该值类型是 HFA，返回对应的 <see cref="Aapcs64Type"/>（<c>float32×n</c> 或
    /// <c>float64×n</c>，1≤n≤4）；否则返回 <c>null</c>（含事实不全、混合类型、超过 4 个成员、
    /// 重叠 union / 显式空洞 / 尾部填充 / 空嵌套结构体）。
    /// </summary>
    public static Aapcs64Type? ClassifyHomogeneousFloatAggregate(
        FactDb facts,
        int typeDefinitionIndex,
        System.Collections.Immutable.ImmutableArray<int> genericArguments = default)
    {
        ArgumentNullException.ThrowIfNull(facts);
        var components = new List<int>();
        var cursor = 0;
        if (!CollectFloatComponents(facts, typeDefinitionIndex, components, ref cursor, 0, genericArguments)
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

        // 若非泛型值类型已知 metadata 装箱体积（含 [StructLayout(Size=...)] 尾部填充或 [StructLayout(Explicit)] union），
        // 必须与连续浮点元素总宽精确一致，否则按 AAPCS64 §4.3.5 不是 HFA。
        if (genericArguments.IsDefaultOrEmpty
            && facts.Types.TryGetValue(typeDefinitionIndex, out var typeFact)
            && UnboxedSizeFromBoxedInstance(typeFact.Value) is { } unboxedSize
            && unboxedSize != expectedBytes)
        {
            return null;
        }

        return Aapcs64Type.Hfa(
            elementKind == Float64Kind ? Aapcs64TypeKind.Float64 : Aapcs64TypeKind.Float32,
            components.Count);
    }

    /// <summary>
    /// 非 HFA 值类型若能由字段种类算出顺序布局且总宽 ≤8，按 AAPCS64 走 <c>x0</c>。
    /// 枚举（单个整数实例字段）、单引用包装结构、两个 int 的结构都落在这里。
    /// 算不出宽度（泛型实例、缺字段事实、超过 8 字节要 x0+x1）就返回 null，
    /// 调用方必须保持 Unknown，不得把 Pointer 兜底当成验收。
    /// </summary>
    public static Aapcs64Type? TryClassifyGeneralRegisterReturn(
        FactDb facts,
        int typeDefinitionIndex)
    {
        ArgumentNullException.ThrowIfNull(facts);
        if (TryMeasureSequentialSize(facts, typeDefinitionIndex, 0) is not { } size
            || size is < 1 or > 8)
        {
            return null;
        }

        return size <= 4 ? Aapcs64Type.Int32 : Aapcs64Type.Int64;
    }

    /// <summary>
    /// 值类型返回的完整已验收布局：HFA、≤8 字节走通用寄存器，9–16 字节按 AAPCS64
    /// 结果规则 C.14 走 <c>x0</c>+<c>x1</c>（两个 8 字节 lane），&gt;16 字节走 sret（x8）。
    /// 后两种都记成 Aggregate，靠 Size 区分；libil2cpp 2020–6000 生成的 C++ 值类型
    /// 一律按这套 ABI 传递。
    /// </summary>
    public static Aapcs64Type? TryClassifyManagedValueReturn(
        FactDb facts,
        int typeDefinitionIndex)
    {
        ArgumentNullException.ThrowIfNull(facts);
        if (ClassifyHomogeneousFloatAggregate(facts, typeDefinitionIndex) is { } hfa)
        {
            return hfa;
        }

        // metadata 的装箱 instance_size 含嵌套 GENERICINST 的真实体积；
        // 对齐必须优先取字段最大对齐而非按总字节数臆测（如 Vector3 为 12B/align 4，Color32 为 4B/align 1）。
        var measuredLayout = TryMeasureSequentialLayout(facts, typeDefinitionIndex, 0);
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

        if (size <= 4)
        {
            return Aapcs64Type.Int32;
        }

        if (size <= 8)
        {
            return Aapcs64Type.Int64;
        }

        return Aapcs64Type.Aggregate(size, alignment);
    }

    /// <summary>
    /// 已按实参重算的未装箱体积（<c>KeyValuePair&lt;TKey,TValue&gt;</c> 这类
    /// GENERICINST）直接套 AAPCS64 返回规则。定义表字段还是 VAR 时
    /// <see cref="TryClassifyManagedValueReturn"/> 量不出来。
    /// </summary>
    public static Aapcs64Type? FromUnboxedSize(int size, int? alignment = null)
    {
        if (size < 1)
        {
            return null;
        }

        if (size <= 4)
        {
            return Aapcs64Type.Int32;
        }

        if (size <= 8)
        {
            return Aapcs64Type.Int64;
        }

        return Aapcs64Type.Aggregate(size, alignment is > 0 ? alignment.Value : AlignmentFor(size));
    }

    /// <summary>
    /// 引用共享泛型代码（非完全共享 <c>__Il2CppFullySharedGenericType</c>）里的值类型形参布局：
    /// 所有开放类型形参 <c>VAR</c>/<c>MVAR</c> 在编译出来的机器码里均为 8 字节引用指针（<c>Il2CppObject*</c>），
    /// 具体泛型实参（如 <c>KeyValuePair&lt;string, TInstance&gt;</c> 的 <c>string</c>）按其实参类型计量。
    /// 按此算出未装箱体积后，9–16 字节（如 <c>KeyValuePair&lt;TKey, TValue&gt;</c> = 16B）按 AAPCS64 占两个通用寄存器，
    /// 避免被误当成 1 格指针导致后续形参与隐藏 <c>MethodInfo*</c> 整排错位。
    /// </summary>
    public static Aapcs64Type? TryClassifyReferenceSharedValue(
        FactDb facts,
        int typeDefinitionIndex,
        System.Collections.Immutable.ImmutableArray<int> genericArguments = default)
    {
        ArgumentNullException.ThrowIfNull(facts);
        if (TryMeasureSequentialSize(
                facts,
                typeDefinitionIndex,
                0,
                genericParametersAsReferences: true,
                genericArguments) is not { } size
            || size < 1)
        {
            return null;
        }

        return FromUnboxedSize(size);
    }

    /// <summary>非 HFA/HVA、9–16 字节：返回值摊在 <c>x0</c> 与 <c>x1</c> 两个 lane 上。</summary>
    public static bool IsTwoRegisterAggregate(Aapcs64Type? type) =>
        type is { Kind: Aapcs64TypeKind.Aggregate, Size: > 8 and <= 16 }
        && !type.IsHomogeneousAggregate;

    /// <summary>
    /// 非 HFA/HVA、大于 16 字节：AAPCS64 间接结果，调用方在入口 <c>x8</c> 传入结果槽。
    /// 4 个 <c>double</c> 的 HFA（32B）与 2–4 个 Vector128 的 HVA（32–64B）均走 <c>v0–v3</c>，不是 sret。
    /// 2020–6000 的 libil2cpp 值类型返回都按这套分。
    /// </summary>
    public static bool IsIndirectStructureReturn(Aapcs64Type? type) =>
        type is { Kind: Aapcs64TypeKind.Aggregate, Size: > 16 }
        && !type.IsHomogeneousAggregate;

    /// <summary>
    /// 非 HFA、1–8 字节：整颗值在 <c>w0</c>/<c>x0</c>。Color32、TimeSpan、小 struct
    /// 都是这个形状；clang 用 <c>bfi</c>/<c>bfxil</c> 按字节拼进那一个寄存器。
    /// </summary>
    public static bool IsSingleRegisterInteger(Aapcs64Type? type) =>
        type is { Kind: Aapcs64TypeKind.Integer, Size: >= 1 and <= 8 };

    /// <summary>
    /// 递归收集实例字段里的浮点成员种类并严格校验 AAPCS64 HFA 连续无重叠/无空洞约束：
    /// 遇到 <c>ByRef</c>（如 <c>ref float</c>）、空嵌套结构体、显式重叠或空洞、混合类型或超过 4 成员立即判否；
    /// 支持嵌套泛型值类型（如 <c>ValueTuple&lt;float, float&gt;</c>）与 C# 12 <c>[InlineArray(N)]</c>。
    /// </summary>
    private static bool CollectFloatComponents(
        FactDb facts,
        int typeDefinitionIndex,
        List<int> components,
        ref int expectedByteOffset,
        int depth,
        System.Collections.Immutable.ImmutableArray<int> genericArguments = default)
    {
        if (depth > MaximumDepth
            || !facts.Types.TryGetValue(typeDefinitionIndex, out var type)
            || !type.CanRewrite)
        {
            return false;
        }

        var definition = type.Value;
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
            if ((fieldType.Attributes & (FieldAttributeStatic | FieldAttributeLiteral)) != 0)
            {
                continue;
            }

            // ref 字段（Span<float> 的 ref float 等）本质为 8B 托管指针，绝非浮点值成员。
            if (fieldType.ByRef)
            {
                return false;
            }

            if (fieldType.Kind == ValueTypeKind && fieldType.TypeDefinitionIndex == typeDefinitionIndex)
            {
                continue;
            }

            // 若非泛型字段已由 registration 给出实际偏移，核验其相对起点正好等于当前连续游标（拦截 Explicit union / 空洞）。
            if (genericArguments.IsDefaultOrEmpty
                && field.Value.Offset is { } rawOffset
                && rawOffset >= Arm64ObjectHeader)
            {
                var relativeOffset = rawOffset - Arm64ObjectHeader;
                if (relativeOffset != expectedByteOffset - startOffset)
                {
                    return false;
                }
            }

            instanceFields++;
            if (!CollectFloatType(facts, fieldType, components, ref expectedByteOffset, depth, genericArguments))
            {
                return false;
            }

            if (components.Count > MaximumHfaElements)
            {
                return false;
            }
        }

        // 空结构体在 C++/IL2CPP 中占 1 字节占位，不是合法 HFA 成员（不能静默跳过）。
        if (instanceFields == 0 || components.Count == startComponents)
        {
            return false;
        }

        // C# 12 [InlineArray(N)]：将单元素结构体按 N 份连续复制展开（例如 [InlineArray(4)] float -> 4-float HFA；N=5 则超限非 HFA）。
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

        return components.Count <= MaximumHfaElements;
    }

    private static bool CollectFloatType(
        FactDb facts,
        TypeModel fieldType,
        List<int> components,
        ref int expectedByteOffset,
        int depth,
        System.Collections.Immutable.ImmutableArray<int> genericArguments)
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
            return CollectFloatType(facts, substituted.Value, components, ref expectedByteOffset, depth + 1, default);
        }

        switch (fieldType.Kind)
        {
            case Float32Kind:
                expectedByteOffset = AlignUp(expectedByteOffset, 4) + 4;
                components.Add(Float32Kind);
                return true;
            case Float64Kind:
                expectedByteOffset = AlignUp(expectedByteOffset, 8) + 8;
                components.Add(Float64Kind);
                return true;
            case ValueTypeKind:
                if (fieldType.TypeDefinitionIndex is not { } nested)
                {
                    return false;
                }

                return CollectFloatComponents(facts, nested, components, ref expectedByteOffset, depth + 1);
            case GenericInstanceKind:
                if (fieldType.GenericDefinitionIndex is not { } genericDef
                    || !facts.Types.TryGetValue(genericDef, out var genericFact)
                    || !IsValueTypeDefinition(facts, genericFact.Value)
                    || fieldType.GenericArgumentTypeIndices.IsDefaultOrEmpty)
                {
                    return false;
                }

                var nestedArgs = SubstituteGenericArgumentIndices(facts, fieldType.GenericArgumentTypeIndices, genericArguments);
                return CollectFloatComponents(facts, genericDef, components, ref expectedByteOffset, depth + 1, nestedArgs);
            default:
                return false;
        }
    }

    /// <summary>
    /// 按字段种类做 C# sequential / IL2CPP 默认装箱布局。对齐规则与 AAPCS64 自然对齐一致。
    /// 任一字段种类没有已验收宽度就整段放弃——缺事实时宁可不分类。
    /// </summary>
    private static int? TryMeasureSequentialSize(
        FactDb facts,
        int typeDefinitionIndex,
        int depth,
        bool genericParametersAsReferences = false,
        System.Collections.Immutable.ImmutableArray<int> genericArguments = default) =>
        TryMeasureSequentialLayout(facts, typeDefinitionIndex, depth, genericParametersAsReferences, genericArguments)?.Size;

    /// <summary>
    /// 按字段种类做 C# sequential / explicit / InlineArray 布局并返回精确 <c>(Size, Alignment)</c>：
    /// 对齐取所有实例字段的最大自然对齐（而非由总字节数反推），空值类型按 IL2CPP 规则返回 <c>(1, 1)</c>。
    /// </summary>
    internal static (int Size, int Alignment)? TryMeasureSequentialLayout(
        FactDb facts,
        int typeDefinitionIndex,
        int depth,
        bool genericParametersAsReferences = false,
        System.Collections.Immutable.ImmutableArray<int> genericArguments = default)
    {
        if (depth > MaximumDepth
            || !facts.Types.TryGetValue(typeDefinitionIndex, out var type)
            || !type.CanRewrite)
        {
            return null;
        }

        var definition = type.Value;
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
            if ((fieldType.Attributes & (FieldAttributeStatic | FieldAttributeLiteral)) != 0)
            {
                continue;
            }

            if (!fieldType.ByRef
                && fieldType.Kind == ValueTypeKind
                && fieldType.TypeDefinitionIndex == typeDefinitionIndex)
            {
                continue;
            }

            if (TryFieldLayout(facts, fieldType, depth, genericParametersAsReferences, genericArguments) is not { } layout)
            {
                return null;
            }

            var pack = definition.PackingSize;
            var effectiveFieldAlign = pack > 0 ? Math.Min(layout.Alignment, pack) : layout.Alignment;
            instanceFields++;
            size = AlignUp(size, effectiveFieldAlign) + layout.Size;
            alignment = Math.Max(alignment, effectiveFieldAlign);

            if (allExplicitOffsets && field.Value.Offset is { } rawOffset && rawOffset >= Arm64ObjectHeader)
            {
                var rel = rawOffset - Arm64ObjectHeader;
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
            return IsValueTypeDefinition(facts, definition) ? (1, 1) : null;
        }

        // C# 12 [InlineArray(N)]：单元素结构体总宽 = AlignUp(elemSize, elemAlign) * N。
        if (definition.InlineArrayLength is { } inlineLen and > 1 && instanceFields == 1)
        {
            var stride = AlignUp(size, alignment);
            var total = (long)stride * inlineLen;
            return total <= int.MaxValue ? ((int)total, alignment) : null;
        }

        // 若结构体全部字段已由 registration 给出实际偏移（覆盖 Explicit union 重叠、Explicit 空洞与 Pack=1/2/4 紧缩），
        // 按实际范围结合 PackingSize 计量（例如 Pack=2 时 `{ byte; long; byte }` 偏移 0/2/10、end=11 应为 (12, 2)，绝非 (11, 1)）。
        if (allExplicitOffsets && explicitEnd > 0)
        {
            var explicitAlign = definition.PackingSize > 0
                ? Math.Min(alignment, definition.PackingSize)
                : hasUnalignedExplicitOffset
                    ? InferPackedAlignment(facts, definition, alignment)
                    : alignment;
            var finalExplicitSize = AlignUp(explicitEnd, explicitAlign);
            return (finalExplicitSize, explicitAlign);
        }

        return (AlignUp(size, alignment), alignment);
    }

    private static int InferPackedAlignment(FactDb facts, TypeDefinition definition, int naturalAlignment)
    {
        var gcd = Math.Max(naturalAlignment, 1);
        for (var i = definition.Fields.Start; i < definition.Fields.End; i++)
        {
            if (facts.Fields.TryGetValue(i, out var field)
                && field.Value.Offset is { } rawOffset
                && rawOffset > Arm64ObjectHeader)
            {
                var rel = rawOffset - Arm64ObjectHeader;
                while (gcd > 1 && rel % gcd != 0)
                {
                    gcd /= 2;
                }
            }
        }

        return Math.Max(gcd, 1);
    }

    private static (int Size, int Alignment)? TryFieldLayout(
        FactDb facts,
        TypeModel fieldType,
        int depth,
        bool genericParametersAsReferences = false,
        System.Collections.Immutable.ImmutableArray<int> genericArguments = default)
    {
        if (depth > MaximumDepth)
        {
            return null;
        }

        // ref 字段（Span<T>._reference 等）：无论内部 T 是什么值类型，存储永远是 8 字节托管指针。
        if (fieldType.ByRef)
        {
            return (8, 8);
        }

        // CMOD_REQD (0x1F) / CMOD_OPT (0x20)，如 volatile 字段：透传底层元素类型布局。
        if (fieldType.Kind is 0x1F or 0x20
            && fieldType.ElementTypeIndex is { } modElem
            && facts.TypeModels.TryGetValue(modElem, out var underlying))
        {
            return TryFieldLayout(facts, underlying.Value, depth + 1, genericParametersAsReferences, genericArguments);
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
            return TryFieldLayout(facts, substituted.Value, depth + 1, genericParametersAsReferences);
        }

        if (genericParametersAsReferences && fieldType.Kind is GenericParameterVarKind or GenericParameterMVarKind)
        {
            return (8, 8);
        }

        // TypedReference (0x16)：Mono 下 3 指针 = 24B，Unity 6000.5+ CoreCLR 下 2 指针 = 16B；
        // 优先从元数据 TypedReference 类型定义实测布局，缺失时回退 24B。
        if (fieldType.Kind == 0x16)
        {
            if (fieldType.TypeDefinitionIndex is { } trDef
                && TryMeasureSequentialLayout(facts, trDef, depth + 1, genericParametersAsReferences) is { } trLayout)
            {
                return trLayout;
            }

            foreach (var pair in facts.Types)
            {
                if (pair.Value.Value.Namespace == "System"
                    && pair.Value.Value.Name == "TypedReference"
                    && TryMeasureSequentialLayout(facts, pair.Key, depth + 1, genericParametersAsReferences) is { } measuredTr)
                {
                    return measuredTr;
                }
            }

            return (24, 8);
        }

        if (PrimitiveLayout(fieldType.Kind) is { } primitive)
        {
            return primitive;
        }

        if (fieldType.Kind == ValueTypeKind && fieldType.TypeDefinitionIndex is { } nested)
        {
            if (TryMeasureSequentialLayout(facts, nested, depth + 1, genericParametersAsReferences) is { } nestedLayout)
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
                // 优先将内嵌泛型实例实参中的外层 VAR 替换为外层实参（如 Outer<T> 里的 Inner<T>），再递归测量布局。
                // 若定义本身不含开放 VAR/MVAR 字段（如 NativeArray<T>、Span<T> 等固定布局泛型值类型），即使实参表为空也能精确测量，
                // 此时若元数据记录了更大的装箱未装箱尺寸（显式 Size / 尾部填充），按实际未装箱尺寸取大值。
                var nestedArgs = SubstituteGenericArgumentIndices(facts, fieldType.GenericArgumentTypeIndices, genericArguments);
                if (TryMeasureSequentialLayout(facts, genericDefinition, depth + 1, genericParametersAsReferences, nestedArgs) is { } instantiatedLayout)
                {
                    if (nestedArgs.IsDefaultOrEmpty
                        && UnboxedSizeFromBoxedInstance(generic.Value) is { } fixedBoxed
                        && fixedBoxed > instantiatedLayout.Size)
                    {
                        return (fixedBoxed, instantiatedLayout.Alignment);
                    }

                    return instantiatedLayout;
                }

                // 切勿对无法实例化的嵌套泛型值类型回退到开放泛型定义的 InstanceSize（含开放 VAR 字段时对值类型实参必然给出错误尺寸）。
                return null;
            }

            // 泛型类 / 接口实例按引用走，一枚指针。
            return (8, 8);
        }

        return null;
    }

    private static System.Collections.Immutable.ImmutableArray<int> SubstituteGenericArgumentIndices(
        FactDb facts,
        System.Collections.Immutable.ImmutableArray<int> nestedArgs,
        System.Collections.Immutable.ImmutableArray<int> enclosingArgs)
    {
        if (nestedArgs.IsDefaultOrEmpty || enclosingArgs.IsDefaultOrEmpty)
        {
            return nestedArgs;
        }

        var changed = false;
        var builder = System.Collections.Immutable.ImmutableArray.CreateBuilder<int>(nestedArgs.Length);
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

    private static int? UnboxedSizeFromBoxedInstance(TypeDefinition type)
    {
        if (type.InstanceSize is not { } boxed || boxed <= 0)
        {
            return null;
        }

        return boxed > Arm64ObjectHeader
            ? boxed - Arm64ObjectHeader
            : boxed == Arm64ObjectHeader ? 1 : boxed;
    }

    private static (int Size, int Alignment)? PrimitiveLayout(int kind) => kind switch
    {
        BooleanKind or Int8Kind or UInt8Kind => (1, 1),
        CharKind or Int16Kind or UInt16Kind => (2, 2),
        Int32Kind or UInt32Kind or Float32Kind => (4, 4),
        0x16 => (24, 8), // TypedReference = { Il2CppType*, void*, Il2CppClass* } (3 × pointer)
        Int64Kind or UInt64Kind or Float64Kind
            or StringKind or PointerKind or ByRefKind or ClassKind
            or ArrayKind or IntPtrKind or UIntPtrKind or 0x1B or ObjectKind or SzArrayKind =>
            (8, 8),
        _ => null
    };

    private static int AlignmentFor(int size) => size switch
    {
        <= 1 => 1,
        <= 2 => 2,
        <= 4 => 4,
        _ => 8
    };

    private static int AlignUp(int value, int alignment) =>
        alignment <= 1 ? value : (value + alignment - 1) / alignment * alignment;
}
