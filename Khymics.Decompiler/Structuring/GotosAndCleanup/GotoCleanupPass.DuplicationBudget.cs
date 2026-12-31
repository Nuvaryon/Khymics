namespace Khymics.Decompiler.Structuring;

public sealed partial class GotoCleanupPass
{
    /// <summary>
    /// 尾巴内联按本方法的累计额度（<see cref="StructuredDuplicationBudget"/>）挑选。
    ///
    /// 每条尾巴估一个净增长：入口数 × 尾长，减去被替换掉的 goto，再减去原处删掉的那一份。
    /// 便宜的先收，收到额度用完为止。展开之后按实测增长记账；实测超出剩余额度时只保留
    /// 估算不增长的那些（单入口），仍超就整趟不做，goto 如实留下。
    /// </summary>
    private static StructuredStatement.Block WithinCumulativeBudget<TTail>(
        StructuredStatement.Block block,
        Dictionary<string, TTail> tails,
        IReadOnlyDictionary<string, int> incoming,
        Func<TTail, int> size,
        Func<TTail, bool> removesOriginal,
        StructuredDuplicationBudget? budget,
        Func<Dictionary<string, TTail>, StructuredStatement.Block> expand)
    {
        if (budget is null)
        {
            return expand(tails);
        }

        var estimates = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (var (name, tail) in tails)
        {
            var copies = incoming.GetValueOrDefault(name);
            var length = size(tail);
            estimates[name] = copies * length - copies - (removesOriginal(tail) ? length + 1 : 0);
        }

        var remaining = budget.Remaining;
        var selected = new Dictionary<string, TTail>(StringComparer.Ordinal);
        foreach (var (name, growth) in estimates
                     .OrderBy(item => item.Value)
                     .ThenBy(item => item.Key, StringComparer.Ordinal))
        {
            if (growth > 0 && growth > remaining)
            {
                budget.Deny(growth);
                continue;
            }

            selected[name] = tails[name];
            remaining -= Math.Max(growth, 0);
        }

        if (selected.Count == 0)
        {
            return block;
        }

        var before = StructuredDuplicationBudget.Count(block);
        var result = expand(selected);
        var actual = StructuredDuplicationBudget.Count(result) - before;
        if (actual > budget.Remaining)
        {
            var free = new Dictionary<string, TTail>(StringComparer.Ordinal);
            foreach (var (name, tail) in selected)
            {
                if (estimates[name] <= 0)
                {
                    free[name] = tail;
                }
            }

            budget.Deny(actual);
            if (free.Count == 0 || free.Count == selected.Count)
            {
                return block;
            }

            result = expand(free);
            actual = StructuredDuplicationBudget.Count(result) - before;
            if (actual > budget.Remaining)
            {
                return block;
            }
        }

        budget.Charge(actual);
        return result;
    }
}
