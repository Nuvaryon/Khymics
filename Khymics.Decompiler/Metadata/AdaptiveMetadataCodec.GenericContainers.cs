namespace Khymics.Decompiler.Metadata;

public sealed partial class AdaptiveMetadataCodec
{
    /// <summary><c>Il2CppGenericContainer</c> 是四个 int32。</summary>
    private const int GenericContainerSize = 16;

    /// <summary>类型参数个数的上限。真实签名到不了这个数，越界就说明列读错了。</summary>
    private const int MaximumTypeArgumentCount = 64;

    /// <summary>
    /// 泛型方法的类型参数个数，按方法下标索引。
    ///
    /// v24–v105 的 <c>Il2CppGenericContainer</c> 为 16 字节 <c>{ int32 ownerIndex, int32 type_argc, int32 is_method, int32 genericParameterStart }</c>；
    /// v106+（Unity 6000.5+）紧凑序列化为 <c>{ int32 ownerIndex, uint16 type_argc, uint8 is_method, GenericParameterIndex(1/2/4B) genericParameterStart }</c>（8 / 9 / 11 字节）。
    /// </summary>
    private Dictionary<int, int> ReadMethodGenericArity(int methodCount)
    {
        var result = new Dictionary<int, int>();
        if (!_metadata.TryGetTable("genericContainers", out var table)
            || table is null
            || table.Size <= 0)
        {
            return result;
        }

        var declaredCount = !table.ExtraFields.IsDefaultOrEmpty && table.ExtraFields[0] > 0
            ? table.ExtraFields[0]
            : 0;
        int entrySize;
        bool compactV106;
        if (declaredCount > 0 && table.Size % declaredCount == 0)
        {
            entrySize = table.Size / declaredCount;
            compactV106 = _metadata.Version >= 106 || entrySize is 8 or 9 or 11;
            if (compactV106 ? entrySize is not (8 or 9 or 11) : entrySize != GenericContainerSize)
            {
                return result;
            }
        }
        else if (_metadata.Version >= 106)
        {
            var gpCount = _metadata.TryGetTable("genericParameters", out var gpTable)
                && gpTable is { ExtraFields.IsEmpty: false }
                ? gpTable.ExtraFields[0]
                : 0;
            var gpSize = gpCount <= 0 ? 4 : gpCount <= byte.MaxValue ? 1 : gpCount <= ushort.MaxValue ? 2 : 4;
            entrySize = 7 + gpSize;
            compactV106 = true;
            if (table.Size % entrySize != 0)
            {
                return result;
            }
        }
        else
        {
            entrySize = GenericContainerSize;
            compactV106 = false;
            if (table.Size % entrySize != 0)
            {
                return result;
            }
        }

        var count = table.Size / entrySize;
        var span = _metadata.Data.Span;
        for (var index = 0; index < count; index++)
        {
            var at = checked(table.Offset + index * entrySize);
            var owner = ReadInt32At(at);
            var argumentCount = compactV106
                ? System.Buffers.Binary.BinaryPrimitives.ReadUInt16LittleEndian(span.Slice(at + 4, 2))
                : ReadInt32At(at + 4);
            var isMethod = compactV106
                ? span[at + 6]
                : ReadInt32At(at + 8);

            // 列顺序对不上时这三个值几乎不可能同时落在合理范围里：is_method 是个标志位，
            // type_argc 是个小正数，owner 是张表里的下标。有一条不合就整张表不认——宁可
            // 没有 arity，也不能按错的列给出一个假的。
            if (isMethod is not (0 or 1)
                || argumentCount is < 1 or > MaximumTypeArgumentCount
                || owner < 0
                || isMethod == 1 && owner >= methodCount)
            {
                return [];
            }

            if (isMethod == 1)
            {
                result[owner] = argumentCount;
            }
        }

        return result;
    }

    private int ReadInt32At(int offset) =>
        System.Buffers.Binary.BinaryPrimitives.ReadInt32LittleEndian(
            _metadata.Data.Span.Slice(offset, 4));
}
