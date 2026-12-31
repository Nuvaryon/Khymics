using System.Buffers.Binary;
using System.Collections.Immutable;

namespace Khymics.Decompiler.Metadata;

/// <summary>
/// <c>Il2CppParameterDefinition</c> 的列位置。名字与 token 是 int32；类型索引在标准布局里
/// 也是 int32，但实测有把它压到 16 位的 metadata（条目 10 字节），所以宽度要照实记。
/// </summary>
internal sealed record ParameterTableLayout(
    int EntrySize,
    int TokenOffset,
    int TypeOffset,
    int TypeWidth,
    int Count);

/// <summary>
/// 方法表里指向形参表的两列。数量是 uint16，起点是 int32。
/// </summary>
internal sealed record MethodParameterColumns(int StartOffset, int CountOffset);

public sealed partial class AdaptiveMetadataCodec
{
    private const byte ParameterTokenTable = 0x08;
    private const int MaximumParameterCount = 512;

    /// <summary>
    /// 形参表的条目宽度与列位置。名字列在 0（与其它表一致），token 列按 mdtParamDef 的高
    /// 字节认，条目里剩下的那一段只能是类型索引——三列去掉两列就唯一了，剩几个字节就按
    /// 几个字节读。
    /// </summary>
    private ParameterTableLayout? DetectParameterTable()
    {
        if (_parameters is null || _parameters.Size == 0 || _metadata.Version >= 104)
        {
            return null;
        }

        foreach (var width in EntryWidths(_parameters, 8, 16))
        {
            var count = _parameters.Size / width;
            var probes = Math.Min(count, 512);
            var names = Enumerable.Range(0, probes)
                .Select(index => ReadStringIndex(_parameters, width, index, 0))
                .ToArray();

            // 形参名允许是空的：il2cpp 对编译器生成的参数不一定存名字。一个都不容错的话，
            // 几个空名就会把整张表判废，全库方法就都没有形参类型可用了——实参定型、
            // bool/枚举转换全都跟着失效。
            //
            // 但真读到名字列时，多数条目该是 `value`、`id` 这样的标识符。非空却不合法说明
            // 列位置错了；全空或大半是空同样说明这一列不是名字（比如撞在了某个索引列上）。
            if (names.Any(name => !string.IsNullOrEmpty(name) && !IsMetadataName(name))
                || names.Count(name => !string.IsNullOrEmpty(name)) * 2 <= probes)
            {
                continue;
            }

            if (DetectTokenOffset(_parameters, width, ParameterTokenTable) is not { } token
                || token < 4)
            {
                continue;
            }

            // 名字占 [0,4)，token 占 [token,token+4)；类型索引就是剩下那一段（1/2/4 字节）。
            var typeOffset = token == 4 ? 8 : 4;
            var typeWidth = token == 4 ? width - 8 : token - 4;
            if (typeWidth is 1 or 2 or 4)
            {
                return new ParameterTableLayout(width, token, typeOffset, typeWidth, count);
            }
        }

        return null;
    }

    /// <summary>
    /// 形参表就是各方法形参按方法序首尾相接，所以"每个有形参的方法的起点正好等于游标、
    /// 走完一趟游标正好等于表长"这一条就把两列钉死了：猜错列几乎不可能凑巧铺满整张表。
    /// </summary>
    private MethodParameterColumns? DetectMethodParameterColumns(
        int methodWidth,
        int methodCount,
        int parameterCount)
    {
        if (parameterCount == 0 || methodCount == 0)
        {
            return null;
        }

        var matches = new List<MethodParameterColumns>();
        for (var start = 0; start + 4 <= methodWidth; start += 2)
        {
            for (var counts = 0; counts + 2 <= methodWidth; counts += 2)
            {
                if (counts >= start && counts < start + 4)
                {
                    continue;
                }

                if (TilesTheParameterTable(methodWidth, methodCount, parameterCount, start, counts))
                {
                    matches.Add(new MethodParameterColumns(start, counts));
                }
            }
        }

        return matches.Count == 1 ? matches[0] : null;
    }

    private bool TilesTheParameterTable(
        int methodWidth,
        int methodCount,
        int parameterCount,
        int startOffset,
        int countOffset)
    {
        var cursor = 0;
        for (var index = 0; index < methodCount; index++)
        {
            var count = ReadRawUInt16(_methods, methodWidth, index, countOffset);
            if (count == 0)
            {
                continue;
            }

            if (count > MaximumParameterCount
                || ReadRawInt32(_methods, methodWidth, index, startOffset) != cursor)
            {
                return false;
            }

            cursor += count;
        }

        return cursor == parameterCount;
    }

    private (DefinitionRange Range, ImmutableArray<int> TypeIndices, ImmutableArray<string> Names)
        ReadParameters(int methodWidth, int index)
    {
        if (_parameterLayout is null || _parameterColumns is null || _parameters is null)
        {
            return (new DefinitionRange(0, 0), default, default);
        }

        var count = ReadRawUInt16(_methods, methodWidth, index, _parameterColumns.CountOffset);
        var start = ReadRawInt32(_methods, methodWidth, index, _parameterColumns.StartOffset);
        if (count == 0 || start < 0 || start + count > _parameterLayout.Count)
        {
            return (new DefinitionRange(Math.Max(start, 0), 0), default, default);
        }

        var types = ImmutableArray.CreateBuilder<int>(count);
        var names = ImmutableArray.CreateBuilder<string>(count);
        for (var offset = 0; offset < count; offset++)
        {
            types.Add(ReadParameterType(start + offset));
            names.Add(ReadStringIndex(
                _parameters,
                _parameterLayout.EntrySize,
                start + offset,
                0) ?? $"arg{offset}");
        }

        return (
            new DefinitionRange(start, count),
            types.MoveToImmutable(),
            names.MoveToImmutable());
    }

    private int ReadParameterType(int index)
    {
        var layout = _parameterLayout!;
        if (index < 0 || index >= layout.Count)
        {
            return -1;
        }

        if (layout.TypeWidth == 1)
        {
            var at = checked(_parameters!.Offset + index * layout.EntrySize + layout.TypeOffset);
            var u8 = _metadata.Data.Span[at];
            return u8 == byte.MaxValue ? -1 : u8;
        }

        if (layout.TypeWidth == 2)
        {
            var u16 = ReadRawUInt16(_parameters!, layout.EntrySize, index, layout.TypeOffset);
            return u16 == ushort.MaxValue ? -1 : u16;
        }

        return ReadRawInt32(_parameters!, layout.EntrySize, index, layout.TypeOffset);
    }

    /// <summary>
    /// 条目宽度的候选：目录第三字段给了条目数就照它算，否则按 2 字节步进枚举能整除的宽度。
    /// </summary>
    private static IEnumerable<int> EntryWidths(
        GlobalMetadataTable table,
        int minimum,
        int maximum)
    {
        if (table.ExtraFields.Length > 0
            && table.ExtraFields[0] > 0
            && table.Size % table.ExtraFields[0] == 0)
        {
            var measured = table.Size / table.ExtraFields[0];
            if (measured >= minimum && measured <= maximum)
            {
                yield return measured;
                yield break;
            }
        }

        for (var width = minimum; width <= maximum; width += 2)
        {
            if (table.Size % width == 0)
            {
                yield return width;
            }
        }
    }

    private ushort ReadRawUInt16(
        GlobalMetadataTable table,
        int width,
        int index,
        int offset)
    {
        var at = checked(table.Offset + index * width + offset);
        return BinaryPrimitives.ReadUInt16LittleEndian(_metadata.Data.Span.Slice(at, 2));
    }
}
