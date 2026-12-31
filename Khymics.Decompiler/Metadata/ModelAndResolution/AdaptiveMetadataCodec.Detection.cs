using System.Buffers.Binary;

namespace Khymics.Decompiler.Metadata;

public sealed partial class AdaptiveMetadataCodec
{
    private int DetectWidth(
        GlobalMetadataTable table,
        int minimum,
        int maximum,
        int step)
    {
        if (table.Size == 0)
        {
            return minimum;
        }

        if (table.ExtraFields.Length > 0
            && table.ExtraFields[0] > 0
            && table.Size % table.ExtraFields[0] == 0)
        {
            var measured = table.Size / table.ExtraFields[0];
            if (measured >= minimum && measured <= maximum)
            {
                return measured;
            }
        }

        var candidates = CollectWidthCandidates(table, minimum, maximum, step);
        if (candidates.Count == 0 && step > 1)
        {
            candidates = CollectWidthCandidates(table, minimum, maximum, 1);
        }

        foreach (var candidate in candidates)
        {
            if (DetectAnyTokenOffset(table, candidate) is not null)
            {
                return candidate;
            }
        }

        return candidates.FirstOrDefault() is { } fallback && fallback != 0
            ? fallback
            : throw new InvalidDataException(
                $"无法确定 metadata 表 {table.Name} 的条目宽度。");
    }

    private List<int> CollectWidthCandidates(
        GlobalMetadataTable table,
        int minimum,
        int maximum,
        int step)
    {
        var candidates = new List<int>();
        for (var width = minimum; width <= maximum; width += step)
        {
            if (table.Size == 0 || table.Size % width != 0)
            {
                continue;
            }

            var count = table.Size / width;
            var probes = Math.Min(count, 200);
            if (probes < Math.Min(8, count))
            {
                continue;
            }

            var valid = 0;
            for (var index = 0; index < probes; index++)
            {
                var nameIndex = ReadRawInt32(table, width, index, 0);
                if (IsMetadataName(_metadata.StringAt(nameIndex)))
                {
                    valid++;
                }
            }

            if (valid == probes)
            {
                candidates.Add(width);
            }
        }

        return candidates;
    }

    private int? DetectTokenOffset(
        GlobalMetadataTable table,
        int width,
        byte tableId)
    {
        var count = Count(table, width);
        var probes = Math.Min(count, 512);
        if (probes == 0)
        {
            return null;
        }

        var step = width % 2 == 0 ? 2 : 1;
        var candidates = CollectTokenOffsetCandidates(table, width, tableId, probes, step);
        if (candidates.Count == 0 && step == 2)
        {
            candidates = CollectTokenOffsetCandidates(table, width, tableId, probes, 1);
        }

        var ranked = candidates
            .OrderByDescending(candidate => candidate.Matches)
            .ThenBy(candidate => candidate.Offset)
            .ToArray();
        return ranked.Length == 1
            || ranked.Length > 1 && ranked[0].Matches > ranked[1].Matches
                ? ranked[0].Offset
                : null;
    }

    private List<(int Offset, int Matches)> CollectTokenOffsetCandidates(
        GlobalMetadataTable table,
        int width,
        byte tableId,
        int probes,
        int offsetStep)
    {
        var candidates = new List<(int Offset, int Matches)>();
        for (var offset = 0; offset + 4 <= width; offset += offsetStep)
        {
            var matches = 0;
            for (var index = 0; index < probes; index++)
            {
                var token = unchecked((uint)ReadRawInt32(table, width, index, offset));
                if ((token >> 24) == tableId
                    && (token & 0x00FF_FFFF) != 0)
                {
                    matches++;
                }
            }

            if (matches * 100 >= probes * 98)
            {
                candidates.Add((offset, matches));
            }
        }

        return candidates;
    }

    private int? DetectAnyTokenOffset(GlobalMetadataTable table, int width)
    {
        foreach (var tableId in new byte[] { 0x02, 0x04, 0x06 })
        {
            var found = DetectTokenOffset(table, width, tableId);
            if (found is not null)
            {
                return found;
            }
        }

        return null;
    }

    private int? DetectSpanStart(
        GlobalMetadataTable table,
        int width,
        int count,
        int targetCount,
        IEnumerable<int?> excluded)
    {
        if (targetCount == 0)
        {
            return null;
        }

        var skip = excluded.Where(value => value is not null)
            .Select(value => value!.Value)
            .ToHashSet();
        var candidates = new List<(int Offset, int Score)>();
        for (var offset = 0; offset + 4 <= width; offset += 2)
        {
            if (skip.Contains(offset))
            {
                continue;
            }

            var values = Enumerable.Range(0, count)
                .Select(index => ReadRawInt32(table, width, index, offset))
                .ToArray();
            var present = values.Where(value => value >= 0).ToArray();
            if (present.Length < Math.Max(1, count / 4)
                || values.Any(value => value < -1)
                || present.Any(value => value >= targetCount)
                || !present.Contains(0))
            {
                continue;
            }

            var distinct = present.Distinct().Count();
            var reach = present.Max();
            if (reach < targetCount * 9L / 10)
            {
                continue;
            }
            var score = distinct * 4 + (int)(100L * reach / targetCount);
            candidates.Add((offset, score));
        }

        var ranked = candidates
            .OrderByDescending(candidate => candidate.Score)
            .ThenBy(candidate => candidate.Offset)
            .ToArray();
        return ranked.Length == 1
            || ranked.Length > 1 && ranked[0].Score > ranked[1].Score
                ? ranked[0].Offset
                : null;
    }

    /// <summary>
    /// 基类那一列在各 metadata 版本里的偏移并不固定（v31 在 16，v39 在 12），但形状固定：
    /// 每个类型都独占一条 <c>Il2CppType</c>（表里唯一的"值互不相同"的列就是它），基类列的
    /// 取值必须落在这些自有类型上且不成环。嵌套外层类那一列形状完全相同，只能靠"几乎每个
    /// 类型都有基类、绝大多数类型都不是嵌套类"区分，故要求缺失比例足够低。
    /// </summary>
    private int?[] DetectParents(int width, int count, IEnumerable<int?> excluded)
    {
        var parents = new int?[count];
        if (count == 0 || _metadata.Version >= 104)
        {
            return parents;
        }

        var skip = excluded.Where(value => value is not null)
            .Select(value => value!.Value)
            .ToHashSet();
        var columns = new Dictionary<int, int[]>();
        for (var offset = 0; offset + 4 <= width; offset += 2)
        {
            if (skip.Contains(offset))
            {
                continue;
            }

            columns[offset] = Enumerable.Range(0, count)
                .Select(index => ReadRawInt32(table: _types, width, index, offset))
                .ToArray();
        }

        var best = 0;
        foreach (var (selfOffset, selfValues) in columns)
        {
            if (selfValues.Distinct().Count() != count)
            {
                continue;
            }

            var owners = new Dictionary<int, int>(count);
            for (var index = 0; index < count; index++)
            {
                owners[selfValues[index]] = index;
            }

            foreach (var (offset, values) in columns)
            {
                if (offset == selfOffset)
                {
                    continue;
                }

                var links = new int?[count];
                var linked = 0;
                var absent = 0;
                for (var index = 0; index < count; index++)
                {
                    if (owners.TryGetValue(values[index], out var owner) && owner != index)
                    {
                        links[index] = owner;
                        linked++;
                    }
                    else if (values[index] == -1)
                    {
                        // 基类缺失只有 System.Object 与接口两种情况，数量必然很少。
                        absent++;
                    }
                }

                if (linked <= best
                    || linked < count / 2
                    || absent > count / 4
                    || HasCycle(links))
                {
                    continue;
                }

                best = linked;
                parents = links;
            }
        }

        return parents;
    }

    private static bool HasCycle(IReadOnlyList<int?> links)
    {
        // 0 未访问、1 在当前链上、2 已确认无环
        var state = new byte[links.Count];
        var path = new List<int>();
        for (var start = 0; start < links.Count; start++)
        {
            if (state[start] != 0)
            {
                continue;
            }

            path.Clear();
            var current = (int?)start;
            while (current is { } node && state[node] == 0)
            {
                state[node] = 1;
                path.Add(node);
                current = links[node];
            }

            if (current is { } repeated && state[repeated] == 1)
            {
                return true;
            }

            foreach (var node in path)
            {
                state[node] = 2;
            }
        }

        return false;
    }

    private DefinitionRange[] BuildRanges(
        GlobalMetadataTable table,
        int width,
        int count,
        int? startOffset,
        int targetCount)
    {
        var result = Enumerable.Repeat(new DefinitionRange(0, 0), count).ToArray();
        if (startOffset is null)
        {
            return result;
        }

        var data = _metadata.Data.Span.Slice(table.Offset, table.Size);
        var starts = new int[count];
        for (var index = 0; index < count; index++)
        {
            starts[index] = BinaryPrimitives.ReadInt32LittleEndian(
                data.Slice(index * width + startOffset.Value, 4));
        }

        var ordered = starts
            .Where(value => value >= 0 && value < targetCount)
            .Distinct()
            .Order()
            .ToArray();
        for (var index = 0; index < count; index++)
        {
            var start = starts[index];
            if (start < 0 || start >= targetCount)
            {
                continue;
            }

            var next = ordered.FirstOrDefault(value => value > start, targetCount);
            result[index] = new DefinitionRange(start, Math.Max(0, next - start));
        }

        return result;
    }

    private static int[] Owners(IReadOnlyList<DefinitionRange> ranges, int total)
    {
        var owners = Enumerable.Repeat(-1, total).ToArray();
        for (var owner = 0; owner < ranges.Count; owner++)
        {
            var range = ranges[owner];
            for (var index = range.Start; index < range.End && index < total; index++)
            {
                owners[index] = owner;
            }
        }

        return owners;
    }

    private int? DetectLikelyTypeIndex(
        GlobalMetadataTable table,
        int width,
        int typeCount)
    {
        if (typeCount == 0 || width < 8 || _metadata.Version >= 104)
        {
            return null;
        }

        var count = Count(table, width);
        for (var offset = 4; offset + 4 <= width; offset += 2)
        {
            var valid = true;
            for (var index = 0; index < Math.Min(count, 256); index++)
            {
                var value = ReadRawInt32(table, width, index, offset);
                if (value < -1 || value >= typeCount)
                {
                    valid = false;
                    break;
                }
            }

            if (valid)
            {
                return offset;
            }
        }

        return null;
    }

    private int ReadRawInt32(
        GlobalMetadataTable table,
        int width,
        int index,
        int offset)
    {
        var at = checked(table.Offset + index * width + offset);
        return BinaryPrimitives.ReadInt32LittleEndian(
            _metadata.Data.Span.Slice(at, 4));
    }

    private static int Count(GlobalMetadataTable table, int width) =>
        width <= 0 || table.Size % width != 0
            ? throw new InvalidDataException(
                $"metadata 表 {table.Name} 长度不能被条目宽度 {width} 整除。")
            : table.Size / width;

    private static bool IsMetadataName(string? value) =>
        !string.IsNullOrEmpty(value)
        && value.Length <= 1024
        && value.All(character => !char.IsControl(character));
}
