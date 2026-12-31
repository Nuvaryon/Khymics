using System.Buffers.Binary;
using System.Linq;

namespace Khymics.Decompiler.Metadata;

/// <summary>
/// <c>fieldRefs</c> 与字段 RVA 初值。
///
/// 2020–6000 的 <c>Il2CppFieldRef</c> 都是 <c>{ TypeIndex, FieldIndex }</c>，
/// <c>FieldIndex</c> 是类型字段表里的局部下标（<c>GetFieldInfoFromIndex</c>）。
/// v38 起 <c>TypeIndex</c> 按条数收窄；<c>FieldIndex</c> 在 v106 之前仍是 4 字节。
/// <c>InitializeArray</c> 的 <c>FieldInfo</c> 走这张表，数据在
/// <c>fieldDefaultValues</c> 指向的 <c>fieldAndParameterDefaultValueData</c>。
/// </summary>
public sealed class FieldRvaTable
{
    private readonly (int TypeIndex, int FieldIndex)[] _refs;
    private readonly Dictionary<int, int> _dataIndexByField;
    private readonly int[] _dataIndices;
    private readonly ReadOnlyMemory<byte> _blob;

    private FieldRvaTable(
        (int TypeIndex, int FieldIndex)[] refs,
        Dictionary<int, int> dataIndexByField,
        int[] dataIndices,
        ReadOnlyMemory<byte> blob)
    {
        _refs = refs;
        _dataIndexByField = dataIndexByField;
        _dataIndices = dataIndices;
        _blob = blob;
    }

    public static FieldRvaTable? TryLoad(GlobalMetadata metadata)
    {
        ArgumentNullException.ThrowIfNull(metadata);
        if (!TryRefs(metadata, out var refs))
        {
            return null;
        }

        var defaults = ReadDefaults(metadata, "fieldDefaultValues");
        var blob = metadata.TryGetTableSlice("fieldAndParameterDefaultValueData", out var data)
            ? data
            : ReadOnlyMemory<byte>.Empty;
        // 同一块 fieldAndParameterDefaultValueData 里还夹着形参默认值：它们的起点也是边界。不收的话，夹在两块字段数据之间的
        // 形参默认值会让前一块看着变长，正好多出那几个字节的初值就对不上（colordots 的 7273 字节数组后面跟着 7 字节的形参默认值）。
        var indices = defaults.Values
            .Concat(ReadDefaults(metadata, "parameterDefaultValues").Values)
            .Where(index => index >= 0)
            .Distinct()
            .Order()
            .ToArray();
        return new FieldRvaTable(refs, defaults, indices, blob);
    }

    public bool TryRef(int index, out int typeIndex, out int fieldIndex)
    {
        typeIndex = 0;
        fieldIndex = 0;
        if ((uint)index >= (uint)_refs.Length)
        {
            return false;
        }

        (typeIndex, fieldIndex) = _refs[index];
        return typeIndex >= 0 && fieldIndex >= 0;
    }

    /// <summary>
    /// 这块字段的初值正好是 <paramref name="byteCount"/> 字节才返回。
    /// 下一块默认值的起点就是这段的结尾；对不上不截断。
    /// </summary>
    public bool TrySlice(int globalFieldIndex, int byteCount, out ReadOnlyMemory<byte> bytes)
    {
        bytes = default;
        if (byteCount <= 0
            || !_dataIndexByField.TryGetValue(globalFieldIndex, out var dataIndex)
            || dataIndex < 0
            || dataIndex > _blob.Length)
        {
            return false;
        }

        var end = _blob.Length;
        var position = Array.BinarySearch(_dataIndices, dataIndex);
        if (position >= 0 && position + 1 < _dataIndices.Length)
        {
            end = _dataIndices[position + 1];
        }

        // 下一块默认值的起点就是这段的结尾。中间可能空出不到 8 字节：
        // il2cpp 把字段 RVA 按 8 字节对齐（MappedFieldDataAlignment，2020–6000）。
        var span = end - dataIndex;
        if (end < dataIndex
            || end > _blob.Length
            || span < byteCount
            || span - byteCount > 8)
        {
            return false;
        }

        bytes = _blob.Slice(dataIndex, byteCount);
        return true;
    }

    private static bool TryRefs(GlobalMetadata metadata, out (int TypeIndex, int FieldIndex)[] refs)
    {
        refs = [];
        if (!metadata.TryGetTable("fieldRefs", out var table) || table is null || table.Size <= 0)
        {
            return false;
        }

        var count = table.ExtraFields.Length > 0 ? table.ExtraFields[0] : 0;
        int entry;
        if (count > 0 && table.Size % count == 0)
        {
            entry = table.Size / count;
        }
        else if (table.Size % 8 == 0)
        {
            entry = 8;
            count = table.Size / 8;
        }
        else
        {
            return false;
        }

        var typeSize = TypeIndexSize(metadata) ?? (entry >= 4 ? 4 : 0);
        var fieldSize = entry - typeSize;
        if (metadata.Version < 106)
        {
            fieldSize = 4;
            typeSize = entry - fieldSize;
        }

        if (typeSize is not (1 or 2 or 4) || fieldSize is not (1 or 2 or 4) || typeSize + fieldSize != entry)
        {
            return false;
        }

        var raw = metadata.GetTableSlice("fieldRefs").Span;
        refs = new (int, int)[count];
        for (var index = 0; index < count; index++)
        {
            var cursor = index * entry;
            refs[index] = (ReadIndex(raw, cursor, typeSize), ReadIndex(raw, cursor + typeSize, fieldSize));
        }

        return true;
    }

    private static int? TypeIndexSize(GlobalMetadata metadata)
    {
        if (!metadata.TryGetTable("interfaceOffsets", out var table) || table is null || table.Size <= 0)
        {
            return null;
        }

        var count = table.ExtraFields.Length > 0 ? table.ExtraFields[0] : 0;
        var entry = count > 0 && table.Size % count == 0
            ? table.Size / count
            : table.Size % 8 == 0 ? 8 : 0;
        return entry switch
        {
            8 => 4,
            6 => 2,
            5 => 1,
            _ => null
        };
    }

    /// <summary>
    /// <c>fieldDefaultValues</c> / <c>parameterDefaultValues</c>：每项 <c>{ 成员下标; TypeIndex; int32 数据下标 }</c>。
    /// v38 起 <c>TypeIndex</c> 按条数收窄，v39 起 <c>parameterDefaultValues</c> 的 <c>ParameterIndex</c> 同样可收窄成 1 / 2 字节。
    /// 按 <c>TypeIndexSize</c> 结合条长精确反推成员下标宽度，避免 v39+ 把 <c>parameterDefaultValues</c> 边界全部丢弃。
    /// </summary>
    private static Dictionary<int, int> ReadDefaults(GlobalMetadata metadata, string tableName)
    {
        var result = new Dictionary<int, int>();
        if (!metadata.TryGetTable(tableName, out var table)
            || table is null
            || table.Size <= 0)
        {
            return result;
        }

        var count = table.ExtraFields.Length > 0 ? table.ExtraFields[0] : 0;
        int entry;
        if (count > 0 && table.Size % count == 0)
        {
            entry = table.Size / count;
        }
        else if (table.Size % 12 == 0)
        {
            entry = 12;
            count = table.Size / 12;
        }
        else
        {
            return result;
        }

        var dataIndexSize = DefaultValueDataIndexSize(metadata);
        int memberSize;
        int typeSize;
        if (string.Equals(tableName, "fieldDefaultValues", StringComparison.Ordinal) && metadata.Version < 106)
        {
            memberSize = 4;
            typeSize = entry - 4 - dataIndexSize;
        }
        else if (TypeIndexSize(metadata) is { } knownTypeSize && entry - knownTypeSize - dataIndexSize is 1 or 2 or 4)
        {
            typeSize = knownTypeSize;
            memberSize = entry - knownTypeSize - dataIndexSize;
        }
        else if (dataIndexSize != 4 && TypeIndexSize(metadata) is { } fallbackType && entry - fallbackType - 4 is 1 or 2 or 4)
        {
            // 防御性回退：若实际条长使用了 4B dataIndex（例如合成单测夹具），不丢失读取。
            dataIndexSize = 4;
            typeSize = fallbackType;
            memberSize = entry - fallbackType - 4;
        }
        else
        {
            memberSize = 4;
            typeSize = entry - 4 - dataIndexSize;
        }

        if (memberSize is not (1 or 2 or 4)
            || typeSize is not (1 or 2 or 4)
            || dataIndexSize is not (1 or 2 or 4)
            || memberSize + typeSize + dataIndexSize != entry)
        {
            return result;
        }

        var raw = metadata.GetTableSlice(tableName).Span;
        for (var index = 0; index < count; index++)
        {
            var cursor = index * entry;
            var member = ReadIndex(raw, cursor, memberSize);
            var data = ReadIndex(raw, cursor + memberSize + typeSize, dataIndexSize);
            if (member >= 0)
            {
                result.TryAdd(member, data);
            }
        }

        return result;
    }

    private static int DefaultValueDataIndexSize(GlobalMetadata metadata)
    {
        if (metadata.Version < 106
            || !metadata.TryGetTable("fieldAndParameterDefaultValueData", out var data)
            || data is null)
        {
            return 4;
        }

        var count = data.ExtraFields.Length > 0 && data.ExtraFields[0] > 0
            ? data.ExtraFields[0]
            : data.Size;
        return count <= byte.MaxValue ? 1 : count <= ushort.MaxValue ? 2 : 4;
    }

    /// <summary>
    /// 收窄后的无符号哨兵（1B 的 0xFF、2B 的 0xFFFF、4B 的 0xFFFFFFFF）在 libil2cpp <c>ReadIndex&lt;T&gt;</c>
    /// 中均还原为 -1（<c>kInvalidIndex</c> / <c>kDefaultValueIndexNull</c>），绝不能当成 255 / 65535 使用。
    /// </summary>
    private static int ReadIndex(ReadOnlySpan<byte> bytes, int offset, int size) => size switch
    {
        1 => bytes[offset] == byte.MaxValue ? -1 : bytes[offset],
        2 => BinaryPrimitives.ReadUInt16LittleEndian(bytes[offset..]) is var u16 && u16 == ushort.MaxValue ? -1 : u16,
        _ => BinaryPrimitives.ReadInt32LittleEndian(bytes[offset..])
    };
}
