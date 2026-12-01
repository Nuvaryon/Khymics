using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 新局部的编号与原局部同段：lambda 块图的局部各占一段编号（<see cref="SemanticLocalRenumbering.Bucket"/>），作用域归一化只声明
/// 自己段里的局部；新编号落到段外就没人给它安排声明。段满了不分配（那个局部不拆）。
/// </summary>
internal sealed class StructuredLocalNumbering(StructuredStatement.Block body)
{
    private readonly Dictionary<int, int> _top = StructuredExpressionWalk.All(body)
        .OfType<SemanticExpression.Local>()
        .GroupBy(local => SemanticLocalRenumbering.Bucket(local.Id))
        .ToDictionary(group => group.Key, group => group.Max(local => local.Id));

    public int? Allocate(int original)
    {
        var bucket = SemanticLocalRenumbering.Bucket(original);
        var limit = bucket == 0 ? SemanticLocalRenumbering.NestedBase : (bucket + 1) * SemanticLocalRenumbering.RangeSize;
        var value = (_top.TryGetValue(bucket, out var top) ? top : bucket * SemanticLocalRenumbering.RangeSize) + 1;
        if (value >= limit)
        {
            return null;
        }

        _top[bucket] = value;
        return value;
    }

    /// <summary>
    /// 在外层方法所在的 0 号编号段内分配下一个不冲突的局部编号，避免被嵌套 lambda 的高段编号（<c>&gt;= NestedBase</c>）带偏导致冲突或漏声明。
    /// </summary>
    public static int NextOuterId(IEnumerable<int> existingIds)
    {
        var max = 0;
        foreach (var id in existingIds)
        {
            if (SemanticLocalRenumbering.Bucket(id) == 0 && id > max)
            {
                max = id;
            }
        }

        return max + 1;
    }
}
