using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record UpperHalfIndexFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 下标放在高 32 位：clang 把「符号扩展 + 乘元素宽」并成一次算术右移，下标先存成 <c>i &lt;&lt; 32</c>（<c>lsl x, x, #32</c>，或干脆从 0 起、
/// 每圈加 <c>t &lt;&lt; 32</c>），取元素时 <c>(v + k·2³²) &gt;&gt; 30</c> 就是 <c>(i + k) * 4</c>（g3 ProFlareBatch.SetupMeshes 的六个三角形下标、
/// sanandreas CommandManager 的 <c>arguments + (num &gt;&gt; 29)</c>）。地址里看不到下标，留成 <c>store.unknown(…, triangles + (num15 &gt;&gt; 30), 32)</c>。
///
/// 找出一族「恒为 2³² 的整数倍」的局部：每次赋值都是 2³² 的倍数常量、<c>x &lt;&lt; 32</c>、族里另一个局部（或它本身）加 2³² 的倍数常量、族里的拷贝；
/// 每次使用都是算术右移 s（0 &lt; s ≤ 32）、或族里别的局部的那几种定义。整族搬到「除以 2³²」的空间：v = j &lt;&lt; 32，赋值照搬除过的常量，
/// <c>v &gt;&gt; s</c> 写成 <c>(long)j &lt;&lt; (32 − s)</c>，后面的数组寻址认得出是下标。有一处用法不合就把它和依赖它的都剔出去（不动点）。
/// </summary>
public static class UpperHalfIndexFolding
{
    private const long Half = 1L << 32;

    public static UpperHalfIndexFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var assignments = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!assignments.TryGetValue(target.Id, out var list))
                {
                    assignments[target.Id] = list = [];
                }

                list.Add(value);
            }
        }

        // 加数常先装进寄存器（`mov x27, #0x100000000` 提到循环外，还经循环的 φ 来回拷贝）：每次赋值都是同一个常量、
        // 或这样的局部之间的拷贝时，按那个常量算。
        var definitions = ConstantLocals(assignments);
        Form? Shape(SemanticExpression value) => ShapeOf(value, definitions);

        // 候选：每次赋值都是允许的形状（族内引用先不核对）。
        var family = assignments
            .Where(pair => pair.Value.All(value => Shape(value) is not null))
            .Select(pair => pair.Key)
            .ToHashSet();
        if (family.Count == 0)
        {
            return new UpperHalfIndexFoldingResult(method, 0);
        }

        // 不动点：引用到族外局部的赋值、族成员的不合用法，都把成员剔出去。
        var changed = true;
        while (changed && family.Count > 0)
        {
            changed = false;
            foreach (var id in family.ToList())
            {
                if (assignments[id].Any(value => Shape(value) is { Source: { } source } && !family.Contains(source)))
                {
                    family.Remove(id);
                    changed = true;
                }
            }

            var misused = new HashSet<int>();
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                CollectMisuses(statement, family, misused, definitions);
            }

            if (misused.Count > 0)
            {
                family.ExceptWith(misused);
                changed = true;
            }
        }

        // 至少一处右移用法，才说明它确实是按下标用的。
        var shifted = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(node => node is SemanticExpression.Binary { Operator: ">>", Left: SemanticExpression.Local { Id: var id } } && family.Contains(id)
                || PackedHigh(node, family) is not null);
        if (family.Count == 0 || !shifted)
        {
            return new UpperHalfIndexFoldingResult(method, 0);
        }

        var next = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var evidence = new EvidenceSet([]);
        var index = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        var scaled = family.ToDictionary(id => id, _ => new SemanticExpression.Local(next++, null, index, evidence));
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var position = 0; position < block.Statements.Length; position++)
            {
                var statement = block.Statements[position];
                SemanticStatement next2;
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign && scaled.TryGetValue(target.Id, out var counter))
                {
                    next2 = new SemanticStatement.Assign(counter, Divided(assign.Value, scaled, index, definitions), assign.Evidence);
                }
                else
                {
                    next2 = SemanticExpressionRewrite.Statement(statement, expression => Unshift(expression, scaled));
                }

                if (ReferenceEquals(next2, statement))
                {
                    continue;
                }

                statements ??= block.Statements.ToBuilder();
                statements[position] = next2;
                folded++;
            }

            if (statements is not null)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return folded == 0
            ? new UpperHalfIndexFoldingResult(method, 0)
            : new UpperHalfIndexFoldingResult(SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    /// <summary>一次赋值的形状：2³² 倍数常量（Source 为空、Addend 是商）、<c>x &lt;&lt; 32</c>（Shifted 是 x）、族内局部加 2³² 倍数常量 / 拷贝。</summary>
    private sealed record Form(int? Source, long Addend, SemanticExpression? Shifted);

    private static Form? ShapeOf(SemanticExpression value, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        value switch
        {
            SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out var bits) && bits % Half == 0 =>
                new Form(null, bits / Half, null),
            SemanticExpression.Binary { Operator: "<<", Right: var amount } shift
                when SemanticConstants.TryInt64(amount, out var bits) && bits == 32 =>
                new Form(null, 0, shift.Left),
            SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Local local, Right: var addend }
                when Multiple(addend, definitions) is { } times && local.Id != (addend as SemanticExpression.Local)?.Id =>
                new Form(local.Id, times, null),
            SemanticExpression.Binary { Operator: "+", Left: var addend, Right: SemanticExpression.Local local }
                when Multiple(addend, definitions) is { } times && local.Id != (addend as SemanticExpression.Local)?.Id =>
                new Form(local.Id, times, null),
            SemanticExpression.Local local when Multiple(local, definitions) is null => new Form(local.Id, 0, null),
            _ => null
        };

    /// <summary>每次赋值都是同一个常量、或互相拷贝的这种局部：局部号 → 那个常量（不动点，有一处对不上就剔除）。</summary>
    private static Dictionary<int, SemanticExpression> ConstantLocals(Dictionary<int, List<SemanticExpression>> assignments)
    {
        var values = new Dictionary<int, SemanticExpression>();
        foreach (var (id, list) in assignments)
        {
            if (list.All(value => value is SemanticExpression.Constant or SemanticExpression.Local)
                && list.OfType<SemanticExpression.Constant>().FirstOrDefault() is { } first)
            {
                values[id] = first;
            }
        }

        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var id in values.Keys.ToList())
            {
                var known = values[id];
                if (!assignments[id].All(value => value switch
                    {
                        SemanticExpression.Constant constant => SameBits(constant, known),
                        SemanticExpression.Local { Id: var other } => values.TryGetValue(other, out var copied) && SameBits(copied, known),
                        _ => false
                    }))
                {
                    values.Remove(id);
                    changed = true;
                }
            }
        }

        return values;
    }

    private static bool SameBits(SemanticExpression left, SemanticExpression right) =>
        SemanticConstants.TryInt64(left, out var a) && SemanticConstants.TryInt64(right, out var b) && a == b;

    /// <summary>2³² 的倍数常量（或 <see cref="ConstantLocals"/> 里定成这样的常量的局部）除以 2³² 的商。</summary>
    private static long? Multiple(SemanticExpression value, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        (value is SemanticExpression.Local { Id: var id } && definitions.TryGetValue(id, out var defined) ? defined : value) is SemanticExpression.Constant constant
        && SemanticConstants.TryInt64(constant, out var bits)
        && bits % Half == 0
            ? bits / Half
            : null;

    /// <summary>族成员出现在允许形状之外（不是被右移、不是族内另一个成员的定义式里那一个）：记下来。</summary>
    private static void CollectMisuses(SemanticStatement statement, HashSet<int> family, HashSet<int> misused, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } && family.Contains(target.Id))
        {
            // 定义式里的族成员是允许的（形状已经保证）；x << 32 里的 x 不是族成员。
            if (ShapeOf(value, definitions) is { Shifted: { } shiftedOperand })
            {
                Scan(shiftedOperand, family, misused);
            }

            return;
        }

        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            Scan(root, family, misused);
        }

        if (statement is SemanticStatement.Assign { Target: not SemanticExpression.Local } other)
        {
            Scan(other.Target, family, misused);
        }
    }

    private static void Scan(SemanticExpression expression, HashSet<int> family, HashSet<int> misused)
    {
        switch (expression)
        {
            case SemanticExpression.Binary { Operator: ">>", Left: SemanticExpression.Local { Id: var id }, Right: var amount }
                when family.Contains(id) && SemanticConstants.TryInt64(amount, out var bits) && bits is > 0 and <= 32:
                return;
            case SemanticExpression.Binary { Operator: "|" } when PackedHigh(expression, family) is var (_, low):
                Scan(low, family, misused);
                return;
            case SemanticExpression.Local { Id: var id } when family.Contains(id):
                misused.Add(id);
                return;
            case SemanticExpression.Lambda:
                return;
        }

        foreach (var child in SemanticExpressionWalk.Children(expression))
        {
            Scan(child, family, misused);
        }
    }

    /// <summary><c>x | v</c>（v 在族里）：两个 int 的值类型按两半拼进一个 x 寄存器（<c>new Vector2Int(i, j)</c>，j 从 0 起、每圈加 2³²）。</summary>
    private static (int High, SemanticExpression Low)? PackedHigh(SemanticExpression expression, IReadOnlySet<int> family) =>
        expression switch
        {
            SemanticExpression.Binary { Operator: "|", Right: SemanticExpression.Local { Id: var high }, Left: var low } when family.Contains(high) => (high, low),
            SemanticExpression.Binary { Operator: "|", Left: SemanticExpression.Local { Id: var high }, Right: var low } when family.Contains(high) => (high, low),
            _ => null
        };

    /// <summary>族成员的定义式除以 2³²。</summary>
    private static SemanticExpression Divided(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression.Local> scaled,
        TypeConstraint index,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var form = ShapeOf(value, definitions)!;
        if (form.Shifted is { } shifted)
        {
            return shifted.Type is TypeConstraint.Integer { Width: 32 } ? shifted : new SemanticExpression.Unary("truncate", shifted, index, shifted.Evidence);
        }

        var constant = new SemanticExpression.Constant(form.Addend, index, value.Evidence);
        return form.Source is { } source
            ? form.Addend == 0
                ? scaled[source]
                : new SemanticExpression.Binary("+", scaled[source], constant, index, value.Evidence)
            : constant;
    }

    /// <summary><c>v &gt;&gt; s</c>（v = j &lt;&lt; 32）写成 <c>(long)j &lt;&lt; (32 − s)</c>。</summary>
    private static SemanticExpression Unshift(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression.Local> scaled)
    {
        if (expression is SemanticExpression.Binary { Operator: "|" } packed
            && PackedHigh(expression, scaled.Keys.ToHashSet()) is var (high, low))
        {
            var moved = new SemanticExpression.Binary(
                "<<",
                new SemanticExpression.Unary("zero_extend", scaled[high], packed.Type, packed.Evidence),
                new SemanticExpression.Constant(32, new TypeConstraint.Integer(32, Signedness.Signed, packed.Evidence), packed.Evidence),
                packed.Type,
                packed.Evidence);
            return packed with { Left = low, Right = moved };
        }

        if (expression is not SemanticExpression.Binary { Operator: ">>", Left: SemanticExpression.Local { Id: var id }, Right: var amount } shift
            || !scaled.TryGetValue(id, out var counter)
            || !SemanticConstants.TryInt64(amount, out var bits))
        {
            return expression;
        }

        var wide = new SemanticExpression.Unary("sign_extend", counter, shift.Type, shift.Evidence);
        return bits == 32
            ? wide
            : new SemanticExpression.Binary(
                "<<",
                wide,
                new SemanticExpression.Constant(32 - bits, new TypeConstraint.Integer(32, Signedness.Signed, shift.Evidence), shift.Evidence),
                shift.Type,
                shift.Evidence);
    }
}
