using System.Collections.Concurrent;
using System.Collections.Immutable;
using Khymics.Decompiler.Binary;

namespace Khymics.Decompiler.Metadata;

/// <summary>
/// <c>Il2CppType</c> 的一棵解码结果。签名里的类型不是一个下标就能表示的：<c>List&lt;int&gt;[]</c>
/// 是"数组 → 泛型实例 → 类型定义 + 实参"三层，每层都是一个独立的 <c>Il2CppType</c>，只有最
/// 外层在 <c>MetadataRegistration.types</c> 表里有下标。
/// </summary>
public sealed record Il2CppTypeNode(
    int Kind,
    bool ByRef,
    int Attributes,
    int? TypeDefinitionIndex = null,
    Il2CppTypeNode? Element = null,
    int ArrayRank = 0,
    int? GenericParameterIndex = null,
    ImmutableArray<Il2CppTypeNode> GenericArguments = default,
    int? ModifierTypeDefinitionIndex = null)
{
    public ImmutableArray<Il2CppTypeNode> Arguments =>
        GenericArguments.IsDefault ? [] : GenericArguments;
}

/// <summary>
/// 按需解码 <c>Il2CppType</c>（il2cpp 源码 <c>il2cpp-runtime-metadata.h</c>）：8 字节 union
/// 加一个 32 位位域字，位域自低位是 <c>attrs:16 | type:8 | num_mods:5 | byref:1 | pinned:1 |
/// valuetype:1</c>。
///
/// metadata 里的 <c>TypeIndex</c>（方法返回类型、形参类型、字段类型、基类、接口都用它）指的是
/// <c>Il2CppMetadataRegistration.types</c> 这张指针表的下标（il2cpp 源码
/// <c>MetadataCache::GetIl2CppTypeFromIndex</c>），所以类型名必须经二进制里的这张表才能还原。
/// </summary>
public sealed class Il2CppTypeGraph
{
    public const int Void = 0x01;
    public const int Ptr = 0x0F;
    public const int ByRefKind = 0x10;
    public const int ValueType = 0x11;
    public const int Class = 0x12;
    public const int Var = 0x13;
    public const int Array = 0x14;
    public const int GenericInstance = 0x15;
    public const int TypedByRef = 0x16;
    public const int FunctionPointer = 0x1B;
    public const int SzArray = 0x1D;
    public const int MVar = 0x1E;
    public const int CModReqd = 0x1F;
    public const int CModOpt = 0x20;

    private const int BitsOffset = 8;
    private const int MaximumDepth = 64;
    private const int MaximumGenericArguments = 32;

    private readonly ElfImage? _image;
    private readonly ulong _table;
    private readonly int _count;
    private readonly int _typeDefinitions;
    private readonly int _byRefBit;
    private readonly ConcurrentDictionary<int, Il2CppTypeNode?> _cache = new();

    private Il2CppTypeGraph(IReadOnlyDictionary<int, Il2CppTypeNode> synthetic)
    {
        _image = null;
        _table = 0;
        _count = synthetic.Count == 0 ? 0 : synthetic.Keys.Max() + 1;
        _typeDefinitions = 0;
        _byRefBit = 0;
        foreach (var (index, node) in synthetic)
        {
            _cache[index] = node;
        }
    }

    public static Il2CppTypeGraph FromSynthetic(IReadOnlyDictionary<int, Il2CppTypeNode> nodes)
    {
        ArgumentNullException.ThrowIfNull(nodes);
        return new Il2CppTypeGraph(nodes);
    }

    public Il2CppTypeGraph(ElfImage image, RegistrationTable types, int typeDefinitions)
    {
        ArgumentNullException.ThrowIfNull(image);
        _image = image;
        _table = types.Address;
        _count = types.Count > int.MaxValue ? 0 : checked((int)types.Count);
        _typeDefinitions = typeDefinitions;
        _byRefBit = Il2CppTypeBitfield.Detect(image, _table, _count);
    }

    public int Count => _count;

    /// <summary>按 metadata 的 <c>TypeIndex</c> 解码。</summary>
    public Il2CppTypeNode? Decode(int typeIndex)
    {
        if (typeIndex < 0 || typeIndex >= _count)
        {
            return null;
        }

        if (_cache.TryGetValue(typeIndex, out var cached))
        {
            return cached;
        }

        if (_image is null || typeIndex < 0)
        {
            return null;
        }

        if (!SafeNumerics.TryMulUInt64((ulong)typeIndex, (ulong)_image.PointerSize, out var slotDisp)
            || !SafeNumerics.TryAddUInt64(_table, slotDisp, out var slot))
        {
            return null;
        }

        var node = _image.TryReadUInt64(slot, out _) ? DecodeAt(Pointer(slot), 0) : null;
        _cache[typeIndex] = node;
        return node;
    }

    /// <summary>按 <c>Il2CppType*</c> 地址解码。递归深度有上限，坏数据不该把导出拖死。</summary>
    public Il2CppTypeNode? DecodeAt(ulong address, int depth)
    {
        if (_image is null
            || address == 0
            || depth >= MaximumDepth
            || !SafeNumerics.TryAddUInt64(address, BitsOffset, out var bitsAddress)
            || !_image.TryReadUInt32(bitsAddress, out var bits))
        {
            return null;
        }

        var kind = (int)((bits >> 16) & 0xFF);
        var attributes = (int)(bits & 0xFFFF);
        var byRef = Il2CppTypeBitfield.IsByRef(bits, _byRefBit);
        var data = Data(address);
        return kind switch
        {
            Class or ValueType => Definition(kind, byRef, attributes, data),
            Ptr or ByRefKind or SzArray or CModReqd or CModOpt => new Il2CppTypeNode(
                kind,
                byRef,
                attributes,
                Element: DecodeAt(data, depth + 1)),
            Array => MultiDimensional(byRef, attributes, data, depth),
            Var or MVar => new Il2CppTypeNode(
                kind,
                byRef,
                attributes,
                GenericParameterIndex: unchecked((int)(uint)data)),
            GenericInstance => Instance(byRef, attributes, data, depth),
            FunctionPointer => new Il2CppTypeNode(FunctionPointer, byRef, attributes),
            _ => new Il2CppTypeNode(kind, byRef, attributes)
        };
    }

    /// <summary>
    /// union 的取法：类型定义那一类存的是下标（不参与重定位），别的存的是指针。指针要按重定位
    /// 读，否则拿到的是未加基址的编译期值——那个值读不出任何东西，签名会整片退成 object。
    /// </summary>
    private ulong Data(ulong address) => Pointer(address);

    private ulong Pointer(ulong address)
    {
        if (_image is null)
        {
            return 0;
        }

        if (_image.TryReadRelocatedPointer(address, out var relocated) && relocated != 0)
        {
            return relocated;
        }

        return _image.TryReadUInt64(address, out var raw) ? raw : 0;
    }

    private Il2CppTypeNode? Definition(int kind, bool byRef, int attributes, ulong data)
    {
        var index = unchecked((int)(uint)data);
        return index >= 0 && index < _typeDefinitions
            ? new Il2CppTypeNode(kind, byRef, attributes, TypeDefinitionIndex: index)
            : null;
    }

    /// <summary><c>Il2CppArrayType</c>：<c>etype</c> 指针 + <c>rank</c> 字节。</summary>
    private Il2CppTypeNode? MultiDimensional(bool byRef, int attributes, ulong data, int depth)
    {
        if (_image is null
            || data == 0
            || !SafeNumerics.TryAddUInt64(data, (ulong)_image.PointerSize, out var rankAddr)
            || !_image.TryReadUInt32(rankAddr, out var word))
        {
            return null;
        }

        var rank = (int)(word & 0xFF);
        return new Il2CppTypeNode(
            Array,
            byRef,
            attributes,
            Element: DecodeAt(Pointer(data), depth + 1),
            ArrayRank: rank < 1 ? 1 : rank);
    }

    /// <summary>
    /// <c>Il2CppGenericClass</c>（v27+）：<c>const Il2CppType* type</c>、<c>Il2CppGenericContext
    /// context { class_inst, method_inst }</c>、<c>Il2CppClass* cached_class</c>。
    /// <c>Il2CppGenericInst</c> 是 <c>{ uint32 type_argc; const Il2CppType** type_argv; }</c>。
    /// </summary>
    private Il2CppTypeNode? Instance(bool byRef, int attributes, ulong data, int depth)
    {
        if (_image is null || data == 0)
        {
            return null;
        }

        var pointer = (ulong)_image.PointerSize;
        // 2020.1 的 Il2CppGenericClass 首字段是 4 字节 TypeDefinitionIndex（没有重定位的整数），2020.2 起是 Il2CppType*。
        var definitionIndex = !_image.TryGetRelocationTarget(data, out _)
            && _image.TryReadUInt32(data, out var rawIndex)
            && rawIndex < (uint)_typeDefinitions
                ? (int)rawIndex
                : DecodeAt(Pointer(data), depth + 1)?.TypeDefinitionIndex;
        if (definitionIndex is null)
        {
            return null;
        }

        var arguments = ImmutableArray<Il2CppTypeNode>.Empty;
        if (SafeNumerics.TryAddUInt64(data, pointer, out var instanceSlot))
        {
            var instance = Pointer(instanceSlot);
            if (instance != 0
                && _image.TryReadUInt32(instance, out var argc)
                && argc is > 0 and <= MaximumGenericArguments
                && SafeNumerics.TryAddUInt64(instance, pointer, out var argvSlot))
            {
                var argv = Pointer(argvSlot);
                var builder = ImmutableArray.CreateBuilder<Il2CppTypeNode>((int)argc);
                for (var index = 0u; argv != 0 && index < argc; index++)
                {
                    if (!SafeNumerics.TryMulUInt64(index, pointer, out var elemDisp)
                        || !SafeNumerics.TryAddUInt64(argv, elemDisp, out var slot))
                    {
                        break;
                    }

                    if (DecodeAt(Pointer(slot), depth + 1) is { } argument)
                    {
                        builder.Add(argument);
                    }
                }

                arguments = builder.Count == argc ? builder.ToImmutable() : [];
            }
        }

        return new Il2CppTypeNode(
            GenericInstance,
            byRef,
            attributes,
            TypeDefinitionIndex: definitionIndex,
            GenericArguments: arguments);
    }
}
