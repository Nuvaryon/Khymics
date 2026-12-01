using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record RegisterHalvesMergingResult(SemanticMethod Method, int Merged);

/// <summary>
/// 一颗 8 字节值在寄存器里被拆成两半、汇合之后又拼回去：g3 AdDisplayConditions 里 <c>float?</c>（hasValue @0、value @4）的三元式，
/// 有值那条路 <c>x8 = ldr [sp, #0x10]; x9 = x8 &amp; 0xffffffff00000000</c>，没值那条路 <c>x8 = x9 = 0</c>，汇合后
/// <c>and x8, x8, #0xffffffff; orr x8, x8, x9</c>。发射出来是一串 <c>float_ &amp; -4294967296L</c>、<c>(long)ToPointer(…)</c>。
///
/// 掩码互补（HIGH = ~LOW）、每个给 y 赋值的块里 y 的终值恰是 <c>x &amp; HIGH</c>（或 x、y 在那块的终值都是 0）、x 只在这些块里赋值、
/// 汇合语句前本块不再改 x 和 y 时，沿任何一条路到汇合点都有 y = x &amp; HIGH，<c>(x &amp; LOW) | y</c> 就是 x。
/// </summary>
public static class RegisterHalvesMerging
{
    private sealed record Halves(SemanticExpression.Local Whole, SemanticExpression.Local High, ulong HighMask);

    private sealed record Site(int Block, int Index, SemanticExpression Value);

    public static RegisterHalvesMergingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var sites = new Dictionary<int, List<Site>>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    if (!sites.TryGetValue(target.Id, out var list))
                    {
                        sites[target.Id] = list = [];
                    }

                    list.Add(new Site(block.Id, index, value));
                }
            }
        }

        var merged = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            SemanticStatement[]? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not SemanticStatement.Assign { Value: SemanticExpression.Binary { Operator: "|" } or } assign
                    || Split(or, definitions) is not { } halves
                    || !Holds(halves, block, index, sites))
                {
                    continue;
                }

                statements ??= [.. block.Statements];
                statements[index] = assign with { Value = halves.Whole };
                merged++;
            }

            if (statements is not null)
            {
                rewritten[block.Id] = block with { Statements = [.. statements] };
            }
        }

        return merged == 0
            ? new RegisterHalvesMergingResult(method, 0)
            : new RegisterHalvesMergingResult(SemanticReachability.KeepReachable(method, rewritten), merged);
    }

    /// <summary><c>(x &amp; LOW) | y</c>（两边可交换，<c>x &amp; LOW</c> 也可以是只赋值一次的局部）。</summary>
    private static Halves? Split(SemanticExpression.Binary or, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        foreach (var (masked, other) in new[] { (or.Left, or.Right), (or.Right, or.Left) })
        {
            if (other is SemanticExpression.Local high
                && Masked(SemanticDefinitions.Deref(masked, definitions)) is { } low
                && low.Value.Id != high.Id
                && low.Mask is not (0 or ulong.MaxValue))
            {
                return new Halves(low.Value, high, ~low.Mask);
            }
        }

        return null;
    }

    private static (SemanticExpression.Local Value, ulong Mask)? Masked(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: "&" } and)
        {
            return null;
        }

        if (and.Left is SemanticExpression.Local left && Bits(and.Right) is { } right)
        {
            return (left, right);
        }

        return and.Right is SemanticExpression.Local local && Bits(and.Left) is { } mask
            ? (local, mask)
            : null;
    }

    private static ulong? Bits(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value) ? unchecked((ulong)value) : null;

    private static bool Holds(Halves halves, SemanticBlock merge, int mergeIndex, IReadOnlyDictionary<int, List<Site>> sites)
    {
        if (!sites.TryGetValue(halves.High.Id, out var highSites)
            || !sites.TryGetValue(halves.Whole.Id, out var wholeSites))
        {
            return false;
        }

        var highBlocks = highSites.Select(site => site.Block).ToHashSet();
        if (highBlocks.Contains(merge.Id)
            || wholeSites.Any(site => !highBlocks.Contains(site.Block)))
        {
            return false;
        }

        foreach (var blockId in highBlocks)
        {
            var lastHigh = highSites.Where(site => site.Block == blockId).MaxBy(site => site.Index)!;
            var lastWhole = wholeSites.Where(site => site.Block == blockId).MaxBy(site => site.Index);
            var fine = Masked(lastHigh.Value) is { } masked
                ? masked.Value.Id == halves.Whole.Id
                  && masked.Mask == halves.HighMask
                  && (lastWhole is null || lastWhole.Index < lastHigh.Index)
                : Bits(lastHigh.Value) is 0UL && lastWhole is not null && Bits(lastWhole.Value) is 0UL;
            if (!fine)
            {
                return false;
            }
        }

        // 汇合语句之前，汇合块里不再改 x、y。
        return merge.Statements
            .Take(mergeIndex)
            .All(statement => statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target }
                || target.Id != halves.Whole.Id && target.Id != halves.High.Id);
    }
}
