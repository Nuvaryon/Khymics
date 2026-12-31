using System.Buffers.Binary;
using System.Collections.Immutable;
using System.Runtime.CompilerServices;
using System.Text;

namespace Khymics.Decompiler.Metadata;

/// <summary>自定义特性的命名实参（字段或属性）。</summary>
public sealed record DecodedCustomAttributeNamedArgument(
    string Name,
    object? Value,
    bool IsProperty);

/// <summary>一条完整解码的自定义特性记录（覆盖 v29+ 完整 blob 实参及 v24/v27 特性类型存在性）。</summary>
public sealed record DecodedCustomAttribute(
    int AttributeTypeIndex,
    string AttributeNamespace,
    string AttributeName,
    int? ConstructorMethodIndex,
    ImmutableArray<object?> ConstructorArguments,
    ImmutableArray<DecodedCustomAttributeNamedArgument> NamedArguments)
{
    public bool Is(string @namespace, string name) =>
        string.Equals(AttributeNamespace, @namespace, StringComparison.Ordinal)
        && string.Equals(AttributeName, name, StringComparison.Ordinal);

    public object? FindNamed(string name) =>
        NamedArguments.FirstOrDefault(arg => string.Equals(arg.Name, name, StringComparison.Ordinal))?.Value;
}

/// <summary>表示特性实参中的 <c>typeof(T)</c> 引用（对应 <c>IL2CPP_TYPE_IL2CPP_TYPE_INDEX</c>）。</summary>
public readonly record struct CustomAttributeTypeRef(int TypeIndex);

/// <summary>解出的 <c>[StructLayout]</c> 元数据事实。</summary>
public readonly record struct DecodedStructLayout(int LayoutKind, int Pack, int Size, int CharSet);

/// <summary>解出的 <c>[DllImport]</c> 元数据事实。</summary>
public sealed record DecodedDllImport(
    string DllName,
    string? EntryPoint,
    int? CallingConvention,
    int? CharSet,
    bool ExactSpelling,
    bool SetLastError);

/// <summary>解出的 <c>[FixedBuffer]</c> 元数据事实。</summary>
public readonly record struct DecodedFixedBuffer(int ElementTypeIndex, int Length);

/// <summary>
/// 通用 IL2CPP 自定义特性解码器（对齐 <c>libil2cpp/metadata/CustomAttributeDataReader.cpp</c> 与 <c>BlobReader.cpp</c>）：
/// <list type="bullet">
/// <item>v29+：按 <c>attributeDataRange</c> + <c>attributeData</c> 精确解码全部构造函数实参、命名字段与命名属性；</item>
/// <item>v24–v27：按 <c>attributesInfo</c> + <c>attributeTypes</c> 解码所有无参/标记特性（<c>[Flags]</c>、<c>[SerializeField]</c>、<c>[IsByRefLike]</c> 等）。</item>
/// </list>
/// 按 <see cref="GlobalMetadata"/> 弱缓存，同一镜像只构建一次索引。
/// </summary>
public sealed class CustomAttributeCatalog
{
    private const uint AssemblyToken = 0x20000001;
    private const byte TypeEnumBoolean = 0x02;
    private const byte TypeEnumChar = 0x03;
    private const byte TypeEnumI1 = 0x04;
    private const byte TypeEnumU1 = 0x05;
    private const byte TypeEnumI2 = 0x06;
    private const byte TypeEnumU2 = 0x07;
    private const byte TypeEnumI4 = 0x08;
    private const byte TypeEnumU4 = 0x09;
    private const byte TypeEnumI8 = 0x0A;
    private const byte TypeEnumU8 = 0x0B;
    private const byte TypeEnumR4 = 0x0C;
    private const byte TypeEnumR8 = 0x0D;
    private const byte TypeEnumString = 0x0E;
    private const byte TypeEnumClass = 0x12;
    private const byte TypeEnumGenericInst = 0x15;
    private const byte TypeEnumObject = 0x1C;
    private const byte TypeEnumSzArray = 0x1D;
    private const byte TypeEnumTypeIndex = 0x50;
    private const byte TypeEnumEnum = 0x55;

    private static readonly ConditionalWeakTable<GlobalMetadata, CustomAttributeCatalog> Cache = new();
    private static readonly ConditionalWeakTable<Il2CppTypeGraph, CustomAttributeCatalog> GraphCache = new();

    private readonly GlobalMetadata? _metadata;
    private readonly MetadataMemberModel _model;
    private readonly Il2CppTypeGraph? _graph;
    private readonly Dictionary<(int ImageIndex, uint Token), (int Start, int End)> _v29Ranges = [];
    private readonly Dictionary<(int ImageIndex, uint Token), (int Start, int Count)> _legacyRanges = [];
    private readonly Dictionary<(int ImageIndex, uint Token), ImmutableArray<DecodedCustomAttribute>> _decoded = [];
    private readonly Dictionary<int, int> _typeToImage = [];
    private readonly Dictionary<int, int> _byvalTypeToDef = [];
    private readonly Dictionary<int, uint> _genericParamImageRid = [];
    private readonly Func<int, int?>? _resolveMethodSpecToMethodDef;
    private readonly Lock _gate = new();
    private readonly ReadOnlyMemory<byte> _v29Data;
    private readonly ReadOnlyMemory<byte> _legacyTypes;

    private CustomAttributeCatalog(
        MetadataMemberModel model,
        IReadOnlyDictionary<(int ImageIndex, uint Token), ImmutableArray<DecodedCustomAttribute>> synthetic)
    {
        _metadata = null;
        _model = model;
        _graph = null;
        _resolveMethodSpecToMethodDef = null;
        IndexModelLookups(model);

        foreach (var (key, value) in synthetic)
        {
            _decoded[key] = value;
        }
    }

    public static CustomAttributeCatalog FromSynthetic(
        MetadataMemberModel model,
        IReadOnlyDictionary<(int ImageIndex, uint Token), ImmutableArray<DecodedCustomAttribute>> attributes)
    {
        ArgumentNullException.ThrowIfNull(model);
        ArgumentNullException.ThrowIfNull(attributes);
        return new CustomAttributeCatalog(model, attributes);
    }

    private CustomAttributeCatalog(
        GlobalMetadata metadata,
        MetadataMemberModel model,
        Il2CppTypeGraph? graph,
        Func<int, int?>? resolveMethodSpecToMethodDef = null)
    {
        _metadata = metadata;
        _model = model;
        _graph = graph;
        _resolveMethodSpecToMethodDef = resolveMethodSpecToMethodDef ?? BuildV108MethodSpecResolver(metadata, model);
        IndexModelLookups(model);

        if (metadata.Version >= 29
            && metadata.TryGetTableSlice("attributeDataRange", out var ranges)
            && metadata.TryGetTableSlice("attributeData", out var data))
        {
            _v29Data = data;
            var totalEntries = ranges.Length / 8;
            var span = ranges.Span;
            foreach (var image in model.Images)
            {
                if (image.CustomAttributeStart < 0 || image.CustomAttributeCount <= 0)
                {
                    continue;
                }

                var endIdx = Math.Min(image.CustomAttributeStart + image.CustomAttributeCount, totalEntries);
                for (var index = image.CustomAttributeStart; index < endIdx; index++)
                {
                    var token = BinaryPrimitives.ReadUInt32LittleEndian(span[(index * 8)..]);
                    var start = (int)BinaryPrimitives.ReadUInt32LittleEndian(span[((index * 8) + 4)..]);
                    var end = index + 1 < totalEntries
                        ? (int)BinaryPrimitives.ReadUInt32LittleEndian(span[(((index + 1) * 8) + 4)..])
                        : data.Length;
                    if (start >= 0 && end <= data.Length && start < end)
                    {
                        _v29Ranges.TryAdd((image.Index, token), (start, end));
                    }
                }
            }
        }
        else if (metadata.Version < 29
            && metadata.TryGetTableSlice("attributesInfo", out var infoSlice)
            && metadata.TryGetTableSlice("attributeTypes", out var typesSlice))
        {
            _legacyTypes = typesSlice;
            // v24/v27 Il2CppCustomAttributeTypeRange = { uint32 token; int32 start; int32 count; } (12 bytes)
            var totalEntries = infoSlice.Length / 12;
            var span = infoSlice.Span;
            foreach (var image in model.Images)
            {
                if (image.CustomAttributeStart < 0 || image.CustomAttributeCount <= 0)
                {
                    continue;
                }

                var endIdx = Math.Min((long)image.CustomAttributeStart + image.CustomAttributeCount, totalEntries);
                for (var index = image.CustomAttributeStart; index < endIdx; index++)
                {
                    var at = index * 12;
                    var token = BinaryPrimitives.ReadUInt32LittleEndian(span[at..]);
                    var start = BinaryPrimitives.ReadInt32LittleEndian(span[(at + 4)..]);
                    var count = BinaryPrimitives.ReadInt32LittleEndian(span[(at + 8)..]);
                    var maxLegacy = _legacyTypes.Length / 4;
                    if (start >= 0 && count > 0 && start < maxLegacy)
                    {
                        var clampedCount = Math.Min(count, Math.Min(maxLegacy - start, 4096));
                        _legacyRanges.TryAdd((image.Index, token), (start, clampedCount));
                    }
                }
            }
        }
    }

    public static CustomAttributeCatalog Read(
        GlobalMetadata metadata,
        MetadataMemberModel model,
        Il2CppTypeGraph? graph = null)
    {
        ArgumentNullException.ThrowIfNull(metadata);
        ArgumentNullException.ThrowIfNull(model);
        if (graph is null)
        {
            return Cache.GetValue(metadata, _ => new CustomAttributeCatalog(metadata, model, null));
        }

        // 若调用方传入了 Il2CppTypeGraph（用于解析 enum 底层类型与 typeof(T)），按 graph 弱缓存，避免重复扫描索引。
        return GraphCache.GetValue(graph, _ => new CustomAttributeCatalog(metadata, model, graph));
    }

    public int? ImageIndexOfType(int typeDefinitionIndex) =>
        _typeToImage.TryGetValue(typeDefinitionIndex, out var imageIndex) ? imageIndex : null;

    public ImmutableArray<DecodedCustomAttribute> GetAttributes(int imageIndex, uint token)
    {
        var key = (imageIndex, token);
        lock (_gate)
        {
            if (_decoded.TryGetValue(key, out var cached))
            {
                return cached;
            }
        }

        ImmutableArray<DecodedCustomAttribute> parsed;
        if (_v29Ranges.TryGetValue(key, out var v29))
        {
            parsed = DecodeV29Blob(_v29Data.Span[v29.Start..v29.End]);
        }
        else if (_legacyRanges.TryGetValue(key, out var legacy))
        {
            parsed = DecodeLegacyAttributes(legacy.Start, legacy.Count);
        }
        else
        {
            parsed = [];
        }

        lock (_gate)
        {
            _decoded[key] = parsed;
        }

        return parsed;
    }

    public ImmutableArray<DecodedCustomAttribute> GetTypeAttributes(int typeDefinitionIndex) =>
        _model.TypeAt(typeDefinitionIndex) is { } type && _typeToImage.TryGetValue(typeDefinitionIndex, out var image)
            ? GetAttributes(image, type.Token)
            : [];

    public ImmutableArray<DecodedCustomAttribute> GetFieldAttributes(int declaringTypeIndex, uint fieldToken) =>
        _typeToImage.TryGetValue(declaringTypeIndex, out var image)
            ? GetAttributes(image, fieldToken)
            : [];

    public ImmutableArray<DecodedCustomAttribute> GetMethodAttributes(int declaringTypeIndex, uint methodToken) =>
        _typeToImage.TryGetValue(declaringTypeIndex, out var image)
            ? GetAttributes(image, methodToken)
            : [];

    public ImmutableArray<DecodedCustomAttribute> GetParameterAttributes(int declaringTypeIndex, uint paramToken) =>
        _typeToImage.TryGetValue(declaringTypeIndex, out var image)
            ? GetAttributes(image, paramToken)
            : [];

    public bool HasTypeAttribute(int typeDefinitionIndex, string @namespace, string name) =>
        GetTypeAttributes(typeDefinitionIndex).Any(a => a.Is(@namespace, name));

    public bool IsByRefLike(int typeDefinitionIndex) =>
        (_model.TypeAt(typeDefinitionIndex) is { } t && _model.Version >= 29 && t.IsByRefLikeBit)
        || HasTypeAttribute(typeDefinitionIndex, "System.Runtime.CompilerServices", "IsByRefLikeAttribute");

    public bool IsReadOnlyStruct(int typeDefinitionIndex) =>
        HasTypeAttribute(typeDefinitionIndex, "System.Runtime.CompilerServices", "IsReadOnlyAttribute");

    public bool IsCompilerGenerated(int typeDefinitionIndex) =>
        HasTypeAttribute(typeDefinitionIndex, "System.Runtime.CompilerServices", "CompilerGeneratedAttribute");

    public bool IsCompilerGeneratedMethod(int declaringTypeIndex, uint methodToken) =>
        GetMethodAttributes(declaringTypeIndex, methodToken)
            .Any(a => a.Is("System.Runtime.CompilerServices", "CompilerGeneratedAttribute"));

    public bool IsReadOnlyMethod(int declaringTypeIndex, uint methodToken) =>
        GetMethodAttributes(declaringTypeIndex, methodToken)
            .Any(a => a.Is("System.Runtime.CompilerServices", "IsReadOnlyAttribute"));

    public bool IsScopedRef(int declaringTypeIndex, uint paramToken) =>
        GetParameterAttributes(declaringTypeIndex, paramToken)
            .Any(a => a.Is("System.Runtime.CompilerServices", "ScopedRefAttribute"));

    public bool IsRequiredMember(int declaringTypeIndex, uint memberToken) =>
        _typeToImage.TryGetValue(declaringTypeIndex, out var image)
        && GetAttributes(image, memberToken)
            .Any(a => a.Is("System.Runtime.CompilerServices", "RequiredMemberAttribute"));

    public bool IsSerializeField(int declaringTypeIndex, uint fieldToken) =>
        GetFieldAttributes(declaringTypeIndex, fieldToken)
            .Any(a => a.Is("UnityEngine", "SerializeField"));

    public bool IsSerializeReference(int declaringTypeIndex, uint fieldToken) =>
        GetFieldAttributes(declaringTypeIndex, fieldToken)
            .Any(a => a.Is("UnityEngine", "SerializeReference"));

    public bool IsNonSerialized(int declaringTypeIndex, uint fieldToken) =>
        GetFieldAttributes(declaringTypeIndex, fieldToken)
            .Any(a => a.Is("System", "NonSerializedAttribute"));

    public bool IsThreadStatic(int declaringTypeIndex, uint fieldToken) =>
        GetFieldAttributes(declaringTypeIndex, fieldToken)
            .Any(a => a.Is("System", "ThreadStaticAttribute"));

    public bool IsSetsRequiredMembers(int declaringTypeIndex, uint methodToken) =>
        GetMethodAttributes(declaringTypeIndex, methodToken)
            .Any(a => a.Is("System.Diagnostics.CodeAnalysis", "SetsRequiredMembersAttribute"));

    public bool IsPreserveBaseOverrides(int declaringTypeIndex, uint methodToken) =>
        GetMethodAttributes(declaringTypeIndex, methodToken)
            .Any(a => a.Is("System.Runtime.CompilerServices", "PreserveBaseOverridesAttribute"));

    /// <summary>
    /// 读取方法上的 <c>[AsyncStateMachine(typeof(T))]</c>、<c>[IteratorStateMachine(typeof(T))]</c> 或
    /// <c>[AsyncIteratorStateMachine(typeof(T))]</c> 自定义特性，返回状态机类型的 <c>Il2CppType</c> 下标。
    /// </summary>
    public bool TryGetStateMachineType(
        int declaringTypeIndex,
        uint methodToken,
        out string attributeName,
        out int stateMachineTypeIndex)
    {
        foreach (var attr in GetMethodAttributes(declaringTypeIndex, methodToken))
        {
            if (string.Equals(attr.AttributeNamespace, "System.Runtime.CompilerServices", StringComparison.Ordinal)
                && attr.AttributeName is "AsyncStateMachineAttribute"
                    or "IteratorStateMachineAttribute"
                    or "AsyncIteratorStateMachineAttribute"
                && !attr.ConstructorArguments.IsDefaultOrEmpty
                && attr.ConstructorArguments[0] is CustomAttributeTypeRef typeRef
                && typeRef.TypeIndex >= 0)
            {
                attributeName = attr.AttributeName;
                stateMachineTypeIndex = typeRef.TypeIndex;
                return true;
            }
        }

        attributeName = string.Empty;
        stateMachineTypeIndex = -1;
        return false;
    }

    public bool HasMethodAttribute(int declaringTypeIndex, uint methodToken, string @namespace, string name) =>
        GetMethodAttributes(declaringTypeIndex, methodToken)
            .Any(a => a.Is(@namespace, name));

    public bool HasFieldAttribute(int declaringTypeIndex, uint fieldToken, string @namespace, string name) =>
        GetFieldAttributes(declaringTypeIndex, fieldToken)
            .Any(a => a.Is(@namespace, name));

    public bool HasParameterAttribute(int declaringTypeIndex, uint paramToken, string @namespace, string name) =>
        GetParameterAttributes(declaringTypeIndex, paramToken)
            .Any(a => a.Is(@namespace, name));

    public bool HasMemberAttribute(int declaringTypeIndex, uint memberToken, string @namespace, string name) =>
        _typeToImage.TryGetValue(declaringTypeIndex, out var image)
        && GetAttributes(image, memberToken).Any(a => a.Is(@namespace, name));

    public ImmutableArray<DecodedCustomAttribute> GetMemberAttributes(int declaringTypeIndex, uint memberToken) =>
        _typeToImage.TryGetValue(declaringTypeIndex, out var image)
            ? GetAttributes(image, memberToken)
            : [];

    /// <summary>检查泛型形参（通过其宿主类型或成员上的自定义特性 / metadata token）是否标注了 <c>[IsUnmanagedAttribute]</c>。</summary>
    public bool IsUnmanagedGenericParameter(int declaringTypeIndex, int genericParameterIndex)
    {
        if (genericParameterIndex < 0
            || !_typeToImage.TryGetValue(declaringTypeIndex, out var image))
        {
            return false;
        }

        // ECMA-335 GenericParam 表 token 为 0x2A000000 | per-image RID（按各图像内部泛型参数顺序从 1 编号，避免跨图像偏移错位）。
        var rid = _genericParamImageRid.TryGetValue(genericParameterIndex, out var imageRid)
            ? imageRid
            : (uint)(genericParameterIndex + 1);
        var token = 0x2A000000u | rid;
        return GetAttributes(image, token)
            .Any(a => a.Is("System.Runtime.CompilerServices", "IsUnmanagedAttribute"));
    }

    public ImmutableArray<string> GetConditionalSymbols(int declaringTypeIndex, uint methodToken) =>
        [.. GetMethodAttributes(declaringTypeIndex, methodToken)
            .Where(a => a.Is("System.Diagnostics", "ConditionalAttribute")
                && a.ConstructorArguments is [string symbol, ..]
                && !string.IsNullOrEmpty(symbol))
            .Select(a => (string)a.ConstructorArguments[0]!)];

    public (string? Message, bool IsError)? GetObsolete(int declaringTypeIndex, uint memberToken)
    {
        var attr = GetMemberAttributes(declaringTypeIndex, memberToken)
            .FirstOrDefault(a => a.Is("System", "ObsoleteAttribute"));
        if (attr is null)
        {
            return null;
        }

        var message = attr.ConstructorArguments.Length > 0 ? attr.ConstructorArguments[0] as string : null;
        var isError = attr.ConstructorArguments.Length > 1 && attr.ConstructorArguments[1] is true;
        return (message, isError);
    }

    public string? GetIndexerName(int declaringTypeIndex, uint propertyToken)
    {
        var attr = GetMemberAttributes(declaringTypeIndex, propertyToken)
            .FirstOrDefault(a => a.Is("System.Runtime.CompilerServices", "IndexerNameAttribute"));
        return attr is { ConstructorArguments: [string name, ..] } && !string.IsNullOrWhiteSpace(name)
            ? name
            : null;
    }

    public int? GetUnmanagedFunctionPointerCallingConvention(int typeDefinitionIndex)
    {
        var attr = GetTypeAttributes(typeDefinitionIndex)
            .FirstOrDefault(a => a.Is("System.Runtime.InteropServices", "UnmanagedFunctionPointerAttribute"));
        return attr is { ConstructorArguments: [var first, ..] } && TryAsInt32(first, out var cc)
            ? cc
            : null;
    }

    public int? GetMarshalAsUnmanagedType(int declaringTypeIndex, uint memberToken)
    {
        var attr = GetMemberAttributes(declaringTypeIndex, memberToken)
            .FirstOrDefault(a => a.Is("System.Runtime.InteropServices", "MarshalAsAttribute"));
        return attr is { ConstructorArguments: [var first, ..] } && TryAsInt32(first, out var unmanagedType)
            ? unmanagedType
            : null;
    }

    public bool IsExtensionMethod(int declaringTypeIndex, uint methodToken) =>
        GetMethodAttributes(declaringTypeIndex, methodToken)
            .Any(a => a.Is("System.Runtime.CompilerServices", "ExtensionAttribute"));

    public bool IsParamArray(int declaringTypeIndex, uint paramToken) =>
        GetParameterAttributes(declaringTypeIndex, paramToken)
            .Any(a => a.Is("System", "ParamArrayAttribute"));

    /// <summary>C# 13 <c>params</c> 集合形参（如 <c>params ReadOnlySpan&lt;T&gt;</c>、<c>params List&lt;T&gt;</c>）。</summary>
    public bool IsParamCollection(int declaringTypeIndex, uint paramToken) =>
        GetParameterAttributes(declaringTypeIndex, paramToken)
            .Any(a => a.Is("System.Runtime.CompilerServices", "ParamCollectionAttribute"));

    public int? GetFieldOffset(int declaringTypeIndex, uint fieldToken)
    {
        var attr = GetFieldAttributes(declaringTypeIndex, fieldToken)
            .FirstOrDefault(a => a.Is("System.Runtime.InteropServices", "FieldOffsetAttribute"));
        return attr is { ConstructorArguments: [var first, ..] } && TryAsInt32(first, out var offset)
            ? offset
            : null;
    }

    /// <summary>
    /// 解码 <c>[System.Runtime.CompilerServices.DecimalConstantAttribute(byte scale, byte sign, uint/int hi, uint/int mid, uint/int low)]</c>：
    /// C# 的 <c>const decimal</c> 在 IL 元数据中不走 FieldLiteral，而是以 static readonly + DecimalConstantAttribute 表达。
    /// </summary>
    public decimal? GetDecimalConstant(int declaringTypeIndex, uint fieldToken) =>
        DecodeDecimalConstant(GetFieldAttributes(declaringTypeIndex, fieldToken));

    /// <summary>解码 <c>[System.Runtime.CompilerServices.DateTimeConstantAttribute(long ticks)]</c>。</summary>
    public long? GetDateTimeConstantTicks(int declaringTypeIndex, uint fieldToken) =>
        DecodeDateTimeConstantTicks(GetFieldAttributes(declaringTypeIndex, fieldToken));

    /// <summary>解码形参上的 <c>[DecimalConstantAttribute]</c> 默认值。</summary>
    public decimal? GetParameterDecimalConstant(int declaringTypeIndex, uint paramToken) =>
        DecodeDecimalConstant(GetParameterAttributes(declaringTypeIndex, paramToken));

    /// <summary>解码形参上的 <c>[DateTimeConstantAttribute(long ticks)]</c> 默认值。</summary>
    public long? GetParameterDateTimeConstantTicks(int declaringTypeIndex, uint paramToken) =>
        DecodeDateTimeConstantTicks(GetParameterAttributes(declaringTypeIndex, paramToken));

    /// <summary>
    /// 解码 C# 12 <c>[System.Runtime.CompilerServices.InlineArrayAttribute(int length)]</c>（v29–v105），
    /// 或直接返回 v106+ <c>typeInlineArrays</c> 表记录的元素长度。
    /// </summary>
    public int? GetInlineArrayLength(int typeDefinitionIndex)
    {
        if (_model.TypeAt(typeDefinitionIndex) is { } typeDef
            && _model.InlineArrayLengths.TryGetValue(typeDef.ByvalTypeIndex, out var tableLen)
            && tableLen > 0)
        {
            return tableLen;
        }

        var attr = GetTypeAttributes(typeDefinitionIndex)
            .FirstOrDefault(a => a.Is("System.Runtime.CompilerServices", "InlineArrayAttribute"));
        return attr is { ConstructorArguments: [var first, ..] }
            && TryAsInt32(first, out var length)
            && length > 0
                ? length
                : null;
    }

    private static decimal? DecodeDecimalConstant(ImmutableArray<DecodedCustomAttribute> attrs)
    {
        var attr = attrs.FirstOrDefault(a => a.Is("System.Runtime.CompilerServices", "DecimalConstantAttribute"));
        if (attr is not { ConstructorArguments: [var scaleObj, var signObj, var hiObj, var midObj, var lowObj] }
            || !TryAsByte(scaleObj, out var scale)
            || scale > 28
            || !TryAsByte(signObj, out var sign)
            || !TryAsInt32Bits(hiObj, out var hi)
            || !TryAsInt32Bits(midObj, out var mid)
            || !TryAsInt32Bits(lowObj, out var low))
        {
            return null;
        }

        return new decimal(low, mid, hi, sign != 0, scale);
    }

    private static long? DecodeDateTimeConstantTicks(ImmutableArray<DecodedCustomAttribute> attrs)
    {
        var attr = attrs.FirstOrDefault(a => a.Is("System.Runtime.CompilerServices", "DateTimeConstantAttribute"));
        return attr is { ConstructorArguments: [long ticks] } ? ticks : null;
    }

    private static bool TryAsByte(object? value, out byte result)
    {
        switch (value)
        {
            case byte b:
                result = b;
                return true;
            case sbyte sb when sb >= 0:
                result = (byte)sb;
                return true;
            case int i when i is >= 0 and <= 255:
                result = (byte)i;
                return true;
            default:
                result = 0;
                return false;
        }
    }

    private static bool TryAsInt32Bits(object? value, out int result)
    {
        switch (value)
        {
            case int i:
                result = i;
                return true;
            case uint u:
                result = unchecked((int)u);
                return true;
            default:
                result = 0;
                return false;
        }
    }

    public DecodedStructLayout? GetStructLayout(int typeDefinitionIndex)
    {
        var attr = GetTypeAttributes(typeDefinitionIndex)
            .FirstOrDefault(a => a.Is("System.Runtime.InteropServices", "StructLayoutAttribute"));
        if (attr is not null && !attr.ConstructorArguments.IsEmpty && TryAsInt32(attr.ConstructorArguments[0], out var layoutKind))
        {
            var pack = TryAsInt32(attr.FindNamed("Pack"), out var p) ? p : 0;
            var size = TryAsInt32(attr.FindNamed("Size"), out var s) ? s : 0;
            var charSet = TryAsInt32(attr.FindNamed("CharSet"), out var c) ? c : 0;
            return new DecodedStructLayout(layoutKind, pack, size, charSet);
        }

        // ECMA-335 伪特性：Roslyn 绝不把 [StructLayout] 写入 CustomAttribute 表，而是直接编码到
        // Il2CppTypeDefinition.flags（0x18 掩码：0x10 Explicit / 0x08 Sequential）和 bitfield bit 6..9（PackingSize）。
        if (_model.TypeAt(typeDefinitionIndex) is { } typeDef
            && (typeDef.IsExplicitLayout || typeDef.PackingSize > 0))
        {
            var pseudoKind = typeDef.IsExplicitLayout ? 2 : 0;
            return new DecodedStructLayout(pseudoKind, typeDef.PackingSize, 0, 0);
        }

        return null;
    }

    public DecodedFixedBuffer? GetFixedBuffer(int declaringTypeIndex, uint fieldToken)
    {
        var attr = GetFieldAttributes(declaringTypeIndex, fieldToken)
            .FirstOrDefault(a => a.Is("System.Runtime.CompilerServices", "FixedBufferAttribute"));
        if (attr is { ConstructorArguments: [CustomAttributeTypeRef typeRef, var lenObj, ..] }
            && TryAsInt32(lenObj, out var length)
            && length > 0)
        {
            return new DecodedFixedBuffer(typeRef.TypeIndex, length);
        }

        return null;
    }

    public DecodedDllImport? GetDllImport(int declaringTypeIndex, uint methodToken)
    {
        var attr = GetMethodAttributes(declaringTypeIndex, methodToken)
            .FirstOrDefault(a => a.Is("System.Runtime.InteropServices", "DllImportAttribute"));
        if (attr is not { ConstructorArguments: [string dllName, ..] })
        {
            return null;
        }

        var entryPoint = attr.FindNamed("EntryPoint") as string;
        int? callingConvention = TryAsInt32(attr.FindNamed("CallingConvention"), out var cc) ? cc : null;
        int? charSet = TryAsInt32(attr.FindNamed("CharSet"), out var cs) ? cs : null;
        var exactSpelling = attr.FindNamed("ExactSpelling") is true;
        var setLastError = attr.FindNamed("SetLastError") is true;
        return new DecodedDllImport(dllName, entryPoint, callingConvention, charSet, exactSpelling, setLastError);
    }

    public CustomAttributeTypeRef? GetAsyncMethodBuilder(int typeDefinitionIndex)
    {
        var attr = GetTypeAttributes(typeDefinitionIndex)
            .FirstOrDefault(a => a.Is("System.Runtime.CompilerServices", "AsyncMethodBuilderAttribute"));
        return attr is { ConstructorArguments: [CustomAttributeTypeRef typeRef, ..] }
            ? typeRef
            : null;
    }

    /// <summary>精确解码每个程序集的 <c>[assembly: InternalsVisibleTo("…")]</c>（不会把 <c>[AssemblyTitle]</c> 误当成友元）。</summary>
    public ImmutableDictionary<int, ImmutableHashSet<string>> GetInternalsVisibleTo()
    {
        var result = ImmutableDictionary.CreateBuilder<int, ImmutableHashSet<string>>();
        foreach (var image in _model.Images)
        {
            var attrs = GetAttributes(image.Index, AssemblyToken);
            if (attrs.IsEmpty)
            {
                continue;
            }

            var names = ImmutableHashSet.CreateBuilder<string>(StringComparer.Ordinal);
            foreach (var attr in attrs)
            {
                if (attr.Is("System.Runtime.CompilerServices", "InternalsVisibleToAttribute")
                    && attr.ConstructorArguments is [string assemblyName, ..]
                    && !string.IsNullOrWhiteSpace(assemblyName))
                {
                    names.Add(assemblyName);
                }
            }

            if (names.Count > 0)
            {
                result[image.Index] = names.ToImmutable();
            }
        }

        return result.ToImmutable();
    }

    /// <summary>返回所有标有 <c>[System.Flags]</c> 的枚举类型下标（支持 v24–v40+）。</summary>
    public ImmutableHashSet<int> GetFlagsEnums()
    {
        var result = ImmutableHashSet.CreateBuilder<int>();
        foreach (var type in _model.Types)
        {
            if (type.IsEnum && HasTypeAttribute(type.Index, "System", "FlagsAttribute"))
            {
                result.Add(type.Index);
            }
        }

        return result.ToImmutable();
    }

    private void IndexModelLookups(MetadataMemberModel model)
    {
        foreach (var image in model.Images)
        {
            uint nextGenericParamRid = 1;
            for (var t = image.TypeStart; t < image.TypeStart + image.TypeCount && t < model.Types.Length; t++)
            {
                _typeToImage[t] = image.Index;
                var type = model.Types[t];
                if (type.GenericContainerIndex >= 0
                    && type.GenericContainerIndex < model.GenericContainers.Length)
                {
                    var container = model.GenericContainers[type.GenericContainerIndex];
                    for (var g = 0; g < container.TypeArgumentCount; g++)
                    {
                        var globalIdx = container.GenericParameterStart + g;
                        if (globalIdx >= 0 && !_genericParamImageRid.ContainsKey(globalIdx))
                        {
                            _genericParamImageRid[globalIdx] = nextGenericParamRid++;
                        }
                    }
                }

                for (var m = type.Methods.Start; m < type.Methods.End && m < model.Methods.Length; m++)
                {
                    var method = model.Methods[m];
                    if (method.GenericContainerIndex >= 0
                        && method.GenericContainerIndex < model.GenericContainers.Length)
                    {
                        var container = model.GenericContainers[method.GenericContainerIndex];
                        for (var g = 0; g < container.TypeArgumentCount; g++)
                        {
                            var globalIdx = container.GenericParameterStart + g;
                            if (globalIdx >= 0 && !_genericParamImageRid.ContainsKey(globalIdx))
                            {
                                _genericParamImageRid[globalIdx] = nextGenericParamRid++;
                            }
                        }
                    }
                }
            }
        }

        foreach (var type in model.Types)
        {
            if (type.ByvalTypeIndex >= 0)
            {
                _byvalTypeToDef.TryAdd(type.ByvalTypeIndex, type.Index);
            }
        }
    }

    private static Func<int, int?>? BuildV108MethodSpecResolver(GlobalMetadata metadata, MetadataMemberModel model)
    {
        if (metadata.Version < 108 || model.Methods.Length == 0)
        {
            return null;
        }

        // Unity 6000.6 (v108) methodSpecs 已迁入 global-metadata.dat 的三张连续压缩表，可直接将 MethodSpec 索引映射回 MethodDefinitionIndex。
        var methodIndexSize = model.Methods.Length <= byte.MaxValue ? 1 : model.Methods.Length <= ushort.MaxValue ? 2 : 4;
        var entries = new List<int>();
        foreach (var tableName in new[] { "methodSpecsOnGenericType", "genericMethodSpecsOnType", "methodSpecs" })
        {
            if (!metadata.TryGetTable(tableName, out var table)
                || table is null
                || table.Size <= 0
                || table.ExtraFields.IsDefaultOrEmpty
                || table.ExtraFields[0] <= 0)
            {
                continue;
            }

            var count = table.ExtraFields[0];
            if (table.Size % count != 0 || !metadata.TryGetTableSlice(tableName, out var slice))
            {
                return null;
            }

            var stride = table.Size / count;
            if (stride < methodIndexSize || slice.Length < count * stride)
            {
                return null;
            }

            var span = slice.Span;
            for (var i = 0; i < count; i++)
            {
                var at = i * stride;
                var methodDef = methodIndexSize switch
                {
                    1 => span[at],
                    2 => BinaryPrimitives.ReadUInt16LittleEndian(span[at..]),
                    _ => BinaryPrimitives.ReadInt32LittleEndian(span[at..])
                };
                entries.Add(methodDef >= 0 && methodDef < model.Methods.Length ? methodDef : -1);
            }
        }

        if (entries.Count == 0)
        {
            return null;
        }

        var map = entries.ToArray();
        return specIndex => specIndex >= 0 && specIndex < map.Length && map[specIndex] >= 0 ? map[specIndex] : null;
    }

    private int? ResolveTypeIndexToDef(int typeIndex)
    {
        if (typeIndex < 0)
        {
            return null;
        }

        if (_graph?.Decode(typeIndex)?.TypeDefinitionIndex is { } fromGraph)
        {
            return fromGraph;
        }

        return _byvalTypeToDef.TryGetValue(typeIndex, out var fromByval) ? fromByval : null;
    }

    private ImmutableArray<DecodedCustomAttribute> DecodeLegacyAttributes(int start, int count)
    {
        var span = _legacyTypes.Span;
        var maxEntries = span.Length / 4;
        if (start < 0 || count <= 0 || start >= maxEntries)
        {
            return [];
        }

        var safeCount = Math.Min(count, Math.Min(maxEntries - start, 4096));
        var builder = ImmutableArray.CreateBuilder<DecodedCustomAttribute>(safeCount);
        for (var i = 0; i < safeCount; i++)
        {
            var offsetLong = ((long)start + i) * 4L;
            if (offsetLong < 0 || offsetLong + 4 > span.Length)
            {
                break;
            }

            var offset = (int)offsetLong;
            var typeIndex = BinaryPrimitives.ReadInt32LittleEndian(span[offset..]);
            var typeDefIdx = ResolveTypeIndexToDef(typeIndex);
            if (typeDefIdx is { } defIdx && _model.TypeAt(defIdx) is { } typeDef)
            {
                builder.Add(new DecodedCustomAttribute(
                    defIdx,
                    typeDef.Namespace,
                    typeDef.Name,
                    null,
                    [],
                    []));
            }
        }

        return builder.ToImmutable();
    }

    private ImmutableArray<DecodedCustomAttribute> DecodeV29Blob(ReadOnlySpan<byte> blob)
    {
        if (!MetadataBlobReader.TryReadCompressedUInt32(blob, out var count, out var pos)
            || count == 0
            || count > 4096
            || pos + ((long)count * 4) > blob.Length)
        {
            return [];
        }

        var ctors = new int[count];
        var attrTypes = new MetadataTypeMembers?[count];
        var v106EncodedCtors = (_metadata?.Version ?? _model.Version) >= 106;
        var ctorEncoding = (_metadata?.Version ?? _model.Version) >= 108
            ? MetadataUsageEncoding.V108
            : MetadataUsageEncoding.TopThreeBits;
        for (var i = 0; i < count; i++)
        {
            var rawCtor = BinaryPrimitives.ReadUInt32LittleEndian(blob[(pos + (i * 4))..]);
            var ctor = unchecked((int)rawCtor);
            if (v106EncodedCtors && (rawCtor & 0xE0000000u) != 0)
            {
                // Unity 6000.5+ (v106+) attributeData 头里的 ctor 改为 EncodedMethodIndex（兼容 C# 11 泛型特性）：
                // 非泛型特性是 MetadataUsageKind.Method，泛型特性是 MetadataUsageKind.GenericMethod（MethodSpec 索引）。
                if (ctorEncoding.TryDecode(rawCtor, out var usage))
                {
                    ctor = usage.Kind switch
                    {
                        MetadataUsageKind.Method => checked((int)usage.Index),
                        MetadataUsageKind.GenericMethod => _resolveMethodSpecToMethodDef?.Invoke(checked((int)usage.Index)) ?? -1,
                        _ => -1
                    };
                }
                else
                {
                    ctor = -1;
                }
            }

            ctors[i] = ctor;
            if (ctor >= 0 && ctor < _model.Methods.Length)
            {
                attrTypes[i] = _model.TypeAt(_model.Methods[ctor].DeclaringTypeIndex);
            }
        }

        pos += (int)count * 4;
        var result = ImmutableArray.CreateBuilder<DecodedCustomAttribute>((int)count);
        var blobAligned = true;

        for (var i = 0; i < count; i++)
        {
            var attrType = attrTypes[i];
            var ctorArgs = ImmutableArray<object?>.Empty;
            var namedArgs = ImmutableArray<DecodedCustomAttributeNamedArgument>.Empty;

            if (blobAligned && pos < blob.Length)
            {
                if (TryDecodeAttributeArguments(blob, ref pos, attrType, out var parsedCtorArgs, out var parsedNamedArgs))
                {
                    ctorArgs = parsedCtorArgs;
                    namedArgs = parsedNamedArgs;
                }
                else
                {
                    // 某条实参解码失败后流位置不可信，后续特性仍保留其构造函数与类型存在性。
                    blobAligned = false;
                }
            }

            if (attrType is not null)
            {
                result.Add(new DecodedCustomAttribute(
                    attrType.Index,
                    attrType.Namespace,
                    attrType.Name,
                    ctors[i],
                    ctorArgs,
                    namedArgs));
            }
        }

        return result.ToImmutable();
    }

    private bool TryDecodeAttributeArguments(
        ReadOnlySpan<byte> blob,
        ref int pos,
        MetadataTypeMembers? attrType,
        out ImmutableArray<object?> ctorArgs,
        out ImmutableArray<DecodedCustomAttributeNamedArgument> namedArgs)
    {
        ctorArgs = [];
        namedArgs = [];

        if (!TryReadCompressedUInt32(blob, ref pos, out var ctorArgCount)
            || !TryReadCompressedUInt32(blob, ref pos, out var fieldArgCount)
            || !TryReadCompressedUInt32(blob, ref pos, out var propArgCount)
            || ctorArgCount > 256 || fieldArgCount > 256 || propArgCount > 256)
        {
            return false;
        }

        var ctorBuilder = ImmutableArray.CreateBuilder<object?>((int)ctorArgCount);
        for (var a = 0; a < ctorArgCount; a++)
        {
            if (!TryReadAttributeValue(blob, ref pos, out var value, depth: 0))
            {
                return false;
            }

            ctorBuilder.Add(value);
        }

        var namedBuilder = ImmutableArray.CreateBuilder<DecodedCustomAttributeNamedArgument>((int)(fieldArgCount + propArgCount));
        for (var f = 0; f < fieldArgCount; f++)
        {
            if (!TryReadAttributeValue(blob, ref pos, out var value, depth: 0)
                || !TryReadCompressedInt32(blob, ref pos, out var rawFieldIndex))
            {
                return false;
            }

            var owner = attrType;
            var localIndex = rawFieldIndex;
            if (rawFieldIndex < 0)
            {
                if (!TryReadCompressedUInt32(blob, ref pos, out var declaringTypeIdx))
                {
                    return false;
                }

                owner = ResolveNamedMemberDeclaringType((int)declaringTypeIdx);
                localIndex = -(rawFieldIndex + 1);
            }

            var fieldName = ResolveFieldName(owner, localIndex);
            namedBuilder.Add(new DecodedCustomAttributeNamedArgument(fieldName, value, IsProperty: false));
        }

        for (var p = 0; p < propArgCount; p++)
        {
            if (!TryReadAttributeValue(blob, ref pos, out var value, depth: 0)
                || !TryReadCompressedInt32(blob, ref pos, out var rawPropIndex))
            {
                return false;
            }

            var owner = attrType;
            var localIndex = rawPropIndex;
            if (rawPropIndex < 0)
            {
                if (!TryReadCompressedUInt32(blob, ref pos, out var declaringTypeIdx))
                {
                    return false;
                }

                owner = ResolveNamedMemberDeclaringType((int)declaringTypeIdx);
                localIndex = -(rawPropIndex + 1);
            }

            var propName = ResolvePropertyName(owner, localIndex);
            namedBuilder.Add(new DecodedCustomAttributeNamedArgument(propName, value, IsProperty: true));
        }

        ctorArgs = ctorBuilder.MoveToImmutable();
        namedArgs = namedBuilder.MoveToImmutable();
        return true;
    }

    private bool TryReadAttributeValue(ReadOnlySpan<byte> blob, ref int pos, out object? value, int depth)
    {
        value = null;
        if (depth > 8 || !TryReadEncodedTypeEnum(blob, ref pos, out var elementType))
        {
            return false;
        }

        return TryReadConstantByTypeEnum(blob, ref pos, elementType, out value, depth);
    }

    private bool TryReadEncodedTypeEnum(ReadOnlySpan<byte> blob, ref int pos, out byte elementType)
    {
        elementType = 0;
        if (pos >= blob.Length)
        {
            return false;
        }

        var raw = blob[pos++];
        if (raw == TypeEnumEnum)
        {
            return TryReadCompressedInt32(blob, ref pos, out var enumTypeIndex)
                && TryResolveEnumUnderlyingTypeEnum(enumTypeIndex, out elementType);
        }

        elementType = raw;
        return true;
    }

    private bool TryReadConstantByTypeEnum(ReadOnlySpan<byte> blob, ref int pos, byte typeEnum, out object? value, int depth)
    {
        value = null;
        if (depth > 8)
        {
            return false;
        }

        switch (typeEnum)
        {
            case TypeEnumBoolean:
                if (pos >= blob.Length) return false;
                value = blob[pos++] != 0;
                return true;
            case TypeEnumI1:
                if (pos >= blob.Length) return false;
                value = unchecked((sbyte)blob[pos++]);
                return true;
            case TypeEnumU1:
                if (pos >= blob.Length) return false;
                value = blob[pos++];
                return true;
            case TypeEnumChar:
                if (pos + 2 > blob.Length) return false;
                value = (char)BinaryPrimitives.ReadUInt16LittleEndian(blob[pos..]);
                pos += 2;
                return true;
            case TypeEnumI2:
                if (pos + 2 > blob.Length) return false;
                value = BinaryPrimitives.ReadInt16LittleEndian(blob[pos..]);
                pos += 2;
                return true;
            case TypeEnumU2:
                if (pos + 2 > blob.Length) return false;
                value = BinaryPrimitives.ReadUInt16LittleEndian(blob[pos..]);
                pos += 2;
                return true;
            case TypeEnumI4:
                if (!TryReadCompressedInt32(blob, ref pos, out var i4)) return false;
                value = i4;
                return true;
            case TypeEnumU4:
                if (!TryReadCompressedUInt32(blob, ref pos, out var u4)) return false;
                value = u4;
                return true;
            case TypeEnumI8:
                if (pos + 8 > blob.Length) return false;
                value = BinaryPrimitives.ReadInt64LittleEndian(blob[pos..]);
                pos += 8;
                return true;
            case TypeEnumU8:
                if (pos + 8 > blob.Length) return false;
                value = BinaryPrimitives.ReadUInt64LittleEndian(blob[pos..]);
                pos += 8;
                return true;
            case TypeEnumR4:
                if (pos + 4 > blob.Length) return false;
                value = BitConverter.UInt32BitsToSingle(BinaryPrimitives.ReadUInt32LittleEndian(blob[pos..]));
                pos += 4;
                return true;
            case TypeEnumR8:
                if (pos + 8 > blob.Length) return false;
                value = BitConverter.UInt64BitsToDouble(BinaryPrimitives.ReadUInt64LittleEndian(blob[pos..]));
                pos += 8;
                return true;
            case TypeEnumString:
                if (!TryReadCompressedInt32(blob, ref pos, out var len)) return false;
                if (len == -1)
                {
                    value = null;
                    return true;
                }

                if (len < 0 || len > blob.Length - pos) return false;
                value = Encoding.UTF8.GetString(blob.Slice(pos, len));
                pos += len;
                return true;
            case TypeEnumTypeIndex:
                if (!TryReadCompressedInt32(blob, ref pos, out var typeIdx)) return false;
                value = typeIdx < 0 ? null : new CustomAttributeTypeRef(typeIdx);
                return true;
            case TypeEnumSzArray:
            {
                if (!TryReadCompressedInt32(blob, ref pos, out var arrayLen)) return false;
                if (arrayLen == -1)
                {
                    value = null;
                    return true;
                }

                if (arrayLen < 0 || arrayLen > 65536
                    || !TryReadEncodedTypeEnum(blob, ref pos, out var elemType)
                    || pos >= blob.Length)
                {
                    return false;
                }

                var elementsDifferent = blob[pos++];
                var items = new object?[arrayLen];
                for (var i = 0; i < arrayLen; i++)
                {
                    var itemType = elemType;
                    if (elementsDifferent == 1 && !TryReadEncodedTypeEnum(blob, ref pos, out itemType))
                    {
                        return false;
                    }

                    if (!TryReadConstantByTypeEnum(blob, ref pos, itemType, out items[i], depth + 1))
                    {
                        return false;
                    }
                }

                value = items;
                return true;
            }
            case TypeEnumClass:
            case TypeEnumGenericInst:
            case TypeEnumObject:
                value = null;
                return true;
            default:
                return false;
        }
    }

    private MetadataTypeMembers? ResolveNamedMemberDeclaringType(int rawIndex)
    {
        // Unity 6000.5+ (v106+) 改为 TypeIndex，v29–v39 为 TypeDefinitionIndex。
        if ((_metadata?.Version ?? _model.Version) >= 106
            && ResolveTypeIndexToDef(rawIndex) is { } defIdx)
        {
            return _model.TypeAt(defIdx);
        }

        return _model.TypeAt(rawIndex);
    }

    private bool TryResolveEnumUnderlyingTypeEnum(int enumTypeIndex, out byte elementType)
    {
        elementType = 0;
        if (ResolveTypeIndexToDef(enumTypeIndex) is { } defIdx
            && _model.TypeAt(defIdx) is { } typeDef)
        {
            for (var f = typeDef.Fields.Start; f < typeDef.Fields.End && f < _model.Fields.Length; f++)
            {
                if (_model.Fields[f].Name != "value__")
                {
                    continue;
                }

                var fieldTypeIdx = _model.Fields[f].TypeIndex;
                var decoded = _graph?.Decode(fieldTypeIdx);
                while (decoded is { Kind: 0x1F or 0x20, Element: { } inner })
                {
                    decoded = inner;
                }

                if (decoded is { Kind: >= TypeEnumBoolean and <= TypeEnumU8 })
                {
                    elementType = (byte)decoded.Kind;
                    return true;
                }

                // 无 Il2CppTypeGraph 时，按 value__ 的 ByvalTypeIndex 反查 System 基元类型名，避免 enum : byte/long 错按 int32 读坏后续流。
                if (_byvalTypeToDef.TryGetValue(fieldTypeIdx, out var primDefIdx)
                    && _model.TypeAt(primDefIdx) is { Namespace: "System" } prim)
                {
                    byte resolved = prim.Name switch
                    {
                        "Boolean" => TypeEnumBoolean,
                        "Char" => TypeEnumChar,
                        "SByte" => TypeEnumI1,
                        "Byte" => TypeEnumU1,
                        "Int16" => TypeEnumI2,
                        "UInt16" => TypeEnumU2,
                        "Int32" => TypeEnumI4,
                        "UInt32" => TypeEnumU4,
                        "Int64" => TypeEnumI8,
                        "UInt64" => TypeEnumU8,
                        _ => 0
                    };
                    if (resolved != 0)
                    {
                        elementType = resolved;
                        return true;
                    }
                }
            }
        }

        // 无法解析底层宽度时不得盲猜 I4（变长压缩 1–5B 会导致后续 blob 偏移彻底失步）。
        return false;
    }

    private string ResolveFieldName(MetadataTypeMembers? owner, int localIndex)
    {
        if (owner is not null && localIndex >= 0 && localIndex < owner.Fields.Count)
        {
            var globalIndex = owner.Fields.Start + localIndex;
            if (globalIndex >= 0 && globalIndex < _model.Fields.Length)
            {
                return _model.Fields[globalIndex].Name;
            }
        }

        return $"field_{localIndex}";
    }

    private string ResolvePropertyName(MetadataTypeMembers? owner, int localIndex)
    {
        if (owner is not null && localIndex >= 0 && localIndex < owner.Properties.Count)
        {
            var globalIndex = owner.Properties.Start + localIndex;
            if (globalIndex >= 0 && globalIndex < _model.Properties.Length)
            {
                return _model.Properties[globalIndex].Name;
            }
        }

        return $"property_{localIndex}";
    }

    private static bool TryReadCompressedUInt32(ReadOnlySpan<byte> blob, ref int pos, out uint value)
    {
        if (!MetadataBlobReader.TryReadCompressedUInt32(blob[pos..], out value, out var consumed))
        {
            return false;
        }

        pos += consumed;
        return true;
    }

    private static bool TryReadCompressedInt32(ReadOnlySpan<byte> blob, ref int pos, out int value)
    {
        if (!MetadataBlobReader.TryReadCompressedInt32(blob[pos..], out value, out var consumed))
        {
            return false;
        }

        pos += consumed;
        return true;
    }

    private static bool TryAsInt32(object? value, out int result)
    {
        switch (value)
        {
            case int i:
                result = i;
                return true;
            case uint u when u <= int.MaxValue:
                result = (int)u;
                return true;
            case short s:
                result = s;
                return true;
            case ushort us:
                result = us;
                return true;
            case sbyte sb:
                result = sb;
                return true;
            case byte b:
                result = b;
                return true;
            case long l when l is >= int.MinValue and <= int.MaxValue:
                result = (int)l;
                return true;
            default:
                result = 0;
                return false;
        }
    }
}
