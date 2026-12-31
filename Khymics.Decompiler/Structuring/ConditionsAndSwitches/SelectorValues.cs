using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>整数值集合：按值排好的不相交闭区间。选择子上的判定树（块图上的、语法树上的）按它一路劈值域。</summary>
internal sealed class SelectorValues
{
    private readonly ImmutableArray<(long Low, long High)> _ranges;

    private SelectorValues(ImmutableArray<(long Low, long High)> ranges) => _ranges = ranges;

    public static SelectorValues None { get; } = new([]);

    public static SelectorValues All { get; } = new([(long.MinValue, long.MaxValue)]);

    public static SelectorValues NonNegative { get; } = new([(0, long.MaxValue)]);

    public bool IsEmpty => _ranges.IsEmpty;

    public static SelectorValues Single(long value) => new([(value, value)]);

    public static SelectorValues Relation(string relation, long constant) =>
        relation switch
        {
            "==" => Single(constant),
            "!=" => All.Except(Single(constant)),
            "<" => constant == long.MinValue ? None : new([(long.MinValue, constant - 1)]),
            "<=" => new([(long.MinValue, constant)]),
            ">" => constant == long.MaxValue ? None : new([(constant + 1, long.MaxValue)]),
            ">=" => new([(constant, long.MaxValue)]),
            _ => None
        };

    public SelectorValues Union(SelectorValues other) => Normalize(_ranges.Concat(other._ranges));

    public SelectorValues Intersect(SelectorValues other)
    {
        var result = new List<(long, long)>();
        foreach (var (low, high) in _ranges)
        {
            foreach (var (otherLow, otherHigh) in other._ranges)
            {
                var from = Math.Max(low, otherLow);
                var to = Math.Min(high, otherHigh);
                if (from <= to)
                {
                    result.Add((from, to));
                }
            }
        }

        return Normalize(result);
    }

    public SelectorValues Except(SelectorValues other)
    {
        var result = _ranges.ToList();
        foreach (var (cutLow, cutHigh) in other._ranges)
        {
            var next = new List<(long, long)>();
            foreach (var (low, high) in result)
            {
                if (cutHigh < low || cutLow > high)
                {
                    next.Add((low, high));
                    continue;
                }

                if (cutLow > low)
                {
                    next.Add((low, cutLow - 1));
                }

                if (cutHigh < high)
                {
                    next.Add((cutHigh + 1, high));
                }
            }

            result = next;
        }

        return Normalize(result);
    }

    /// <summary>有限且不超过 <paramref name="limit"/> 个值时列出来，否则 null。</summary>
    public List<long>? Enumerate(int limit)
    {
        if (limit <= 0)
        {
            return null;
        }

        var values = new List<long>();
        foreach (var (low, high) in _ranges)
        {
            if (low == long.MinValue || high == long.MaxValue || high < low)
            {
                return null;
            }

            if (unchecked((ulong)high - (ulong)low) >= (ulong)limit)
            {
                return null;
            }

            for (var value = low; value <= high; value++)
            {
                values.Add(value);
                if (values.Count > limit)
                {
                    return null;
                }
            }
        }

        return values.Count == 0 ? null : values;
    }

    private static SelectorValues Normalize(IEnumerable<(long Low, long High)> ranges)
    {
        var sorted = ranges.OrderBy(range => range.Low).ToList();
        var merged = new List<(long Low, long High)>();
        foreach (var range in sorted)
        {
            if (merged.Count > 0 && merged[^1].High != long.MaxValue && range.Low <= merged[^1].High + 1)
            {
                merged[^1] = (merged[^1].Low, Math.Max(merged[^1].High, range.High));
            }
            else if (merged.Count > 0 && merged[^1].High == long.MaxValue)
            {
                continue;
            }
            else
            {
                merged.Add(range);
            }
        }

        return new SelectorValues([.. merged]);
    }
}

/// <summary>选择子与整数常量的比较：哪一侧是选择子、条件成立时选择子取哪些值。块图上的比较树和语法树上的判定树共用。</summary>
internal static class SelectorTests
{
    /// <summary>
    /// 一次比较（常量一侧已经拆出来，<paramref name="flipped"/> 为真时常量在左）成立的值集合。关系比较第一次见到时定下有无符号，
    /// 有符号与无符号不混用、无符号不和负常量比；相等比较给出 case 标签的样板（<paramref name="label"/>：比较里那颗常量）。
    /// 不是这几种比较、或有无符号对不上时为 null，三个状态都不动。
    /// </summary>
    public static SelectorValues? Comparison(
        string op,
        long constant,
        bool flipped,
        SemanticExpression label,
        ref bool? unsignedMode,
        ref bool sawRelation,
        ref SemanticExpression? labelTemplate)
    {
        var unsigned = op.EndsWith('u');
        var relation = unsigned ? op[..^1] : op;
        if (relation is "<" or "<=" or ">" or ">=")
        {
            if (unsignedMode is { } mode && mode != unsigned || unsigned && constant < 0)
            {
                return null;
            }

            unsignedMode = unsigned;
            sawRelation = true;
        }
        else if (unsigned || relation is not ("==" or "!="))
        {
            return null;
        }
        else
        {
            labelTemplate ??= label;
        }

        var holds = SelectorValues.Relation(flipped ? Flip(relation) : relation, constant);
        return unsignedMode == true ? holds.Intersect(SelectorValues.NonNegative) : holds;
    }

    public static string Flip(string relation) =>
        relation switch
        {
            "<" => ">",
            "<=" => ">=",
            ">" => "<",
            ">=" => "<=",
            _ => relation
        };

    /// <summary>能当选择子的表达式：局部、形参或字段（宽度转换剥掉），类型是整数 / 枚举 / 值类型。</summary>
    public static bool IsSelector(SemanticExpression expression) =>
        Peel(expression) is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field
        && (expression.Type is TypeConstraint.Enum or TypeConstraint.Integer or TypeConstraint.ManagedValue);

    public static SemanticExpression Peel(SemanticExpression expression)
    {
        var current = IntegerWidthMasks.PeelWidening(expression);
        return IntegerWidthMasks.TryPeel(current) ?? current;
    }

    public static bool SameSelector(SemanticExpression left, SemanticExpression right) =>
        (Peel(left), Peel(right)) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) => first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) => first.Index == second.Index,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                Model.FieldKey.TokenCompatibleEquals(first.Key, second.Key)
                && first.IsStatic == second.IsStatic
                && (first.Receiver, second.Receiver) switch
                {
                    (null, null) => true,
                    ({ } a, { } b) => SameSelector(a, b),
                    _ => false
                },
            _ => false
        };

    public static bool TryConstant(SemanticExpression expression, out long value) =>
        SemanticConstants.TryInt64(IntegerWidthMasks.PeelWidening(expression), out value);
}
