using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 强度削减的整数乘法写回乘法：同一个值在一条加减 / 移位 / 乘常数的式子里出现多次时，按线性组合合并它的系数——
/// <c>num3 + (num3 &lt;&lt; 1) &lt;&lt; 1</c> 是 <c>num3 * 6</c>（TrackTerrain 的 <c>new int[n * 6]</c>），
/// <c>v - h + (h &lt;&lt; 5)</c> 是 <c>h * 31 + v</c>（散列的 <c>hash * 31 + value</c>），<c>(n &lt;&lt; 3) - n</c> 是 <c>n * 7</c>。
/// clang 在 ARM64 上把乘小常数编成移位加减（<c>add x, x, x, lsl #k</c>、<c>sub x, x, x, lsl #k</c>）；语义层只认得
/// 同一句里的 <c>x + (x &lt;&lt; k)</c>，各段分在几个临时量里、结构化内联之后才拼成一条式子的认不出。
/// <para>
/// 整条式子按 2^w 取模（C# 默认 unchecked，w 是式子的整数宽度），移位 / 乘常数 / 加减都是这个环上的线性运算，
/// 合并前后逐位相同。只合并纯读的原子（局部、形参、它们的数值转换）：合并后它只求值一次，原来求值几次都是同一个值。
/// 所有运算节点的宽度都与整条式子相同（混宽的扩展 / 截断不是这个环上的运算），否则不动。改写自底向上做，
/// 内层先合成的 <c>x * 3</c> 到外层还会接着合（<c>(x * 3) &lt;&lt; 1</c> → <c>x * 6</c>）；重写后运算比原来少才改
/// （<c>a + (b &lt;&lt; 2)</c> 写成 <c>a + b * 4</c> 不省什么，源码写成哪样都可能，不动）。合并出来的那项放在最前
/// （源码的 <c>hash * 31 + value</c>）只在各项都没有副作用时做，否则保持原来的求值次序。
/// </para>
/// </summary>
public sealed class StructuredLinearCombinationPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return StructuredExpressionMap.Map(body, node => Combine(node) ?? node);
    }

    private sealed class Term(SemanticExpression atom, long coefficient, int order)
    {
        public SemanticExpression Atom { get; } = atom;

        public long Coefficient { get; set; } = coefficient;

        public int Occurrences { get; set; } = 1;

        public int Order { get; } = order;
    }

    internal static SemanticExpression? Combine(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: "+" or "-" or "<<" or "*", Type: TypeConstraint.Integer { Width: 32 or 64 } type } root)
        {
            return null;
        }

        var terms = new List<Term>();
        long constant = 0;
        var operators = 0;
        if (!Collect(root, 1, type.Width, terms, ref constant, ref operators)
            || terms.Any(term => term.Occurrences > 1 && !IsPureAtom(term.Atom)))
        {
            return null;
        }

        var reorder = !terms.Any(term => HasEffects(term.Atom));
        var kept = terms
            .Select(term => (Term: term, Value: Wrap(term.Coefficient, type.Width)))
            .Where(item => item.Value != 0)
            .OrderByDescending(item => reorder && item.Term.Occurrences > 1)
            .ThenBy(item => item.Term.Order)
            .ToList();
        constant = Wrap(constant, type.Width);
        if (kept.Count == 0)
        {
            return terms.Any(term => HasEffects(term.Atom)) ? null : Literal(constant, type, root);
        }

        // 第一项取正系数的那个，免得写出一元负号开头（有副作用时不挪）。
        var first = kept.FindIndex(item => item.Value > 0);
        if (first > 0 && reorder)
        {
            var lead = kept[first];
            kept.RemoveAt(first);
            kept.Insert(0, lead);
        }

        var rebuilt = kept.Count(item => item.Value is not (1 or -1))
            + (kept.Count - 1)
            + (kept[0].Value < 0 ? 1 : 0)
            + (constant != 0 ? 1 : 0);
        if (rebuilt >= operators)
        {
            return null;
        }

        SemanticExpression? sum = null;
        foreach (var (term, value) in kept)
        {
            var magnitude = value < 0 ? -value : value;
            var scaled = magnitude == 1
                ? term.Atom
                : new SemanticExpression.Binary("*", term.Atom, Literal(magnitude, type, root), type, root.Evidence);
            sum = sum is null
                ? value < 0 ? new SemanticExpression.Unary("-", scaled, type, root.Evidence) : scaled
                : new SemanticExpression.Binary(value < 0 ? "-" : "+", sum, scaled, type, root.Evidence);
        }

        return constant == 0
            ? sum
            : new SemanticExpression.Binary(constant < 0 ? "-" : "+", sum!, Literal(constant < 0 ? -constant : constant, type, root), type, root.Evidence);
    }

    /// <summary>
    /// 把 <paramref name="expression"/> × <paramref name="scale"/> 摊成「原子 × 系数」与常数，顺便数线性运算的个数；
    /// 遇到别的宽度的运算返回 false。
    /// </summary>
    private static bool Collect(SemanticExpression expression, long scale, int width, List<Term> terms, ref long constant, ref int operators)
    {
        unchecked
        {
            switch (expression)
            {
                case SemanticExpression.Binary { Operator: "+" or "-" or "<<" or "*" } binary when binary.Type is not TypeConstraint.Integer { Width: var own } || own != width:
                    return binary.Type is TypeConstraint.Integer && Atom(expression, scale, terms);
                case SemanticExpression.Binary { Operator: "+" } add:
                    operators++;
                    return Collect(add.Left, scale, width, terms, ref constant, ref operators) && Collect(add.Right, scale, width, terms, ref constant, ref operators);
                case SemanticExpression.Binary { Operator: "-" } subtract:
                    operators++;
                    return Collect(subtract.Left, scale, width, terms, ref constant, ref operators) && Collect(subtract.Right, -scale, width, terms, ref constant, ref operators);
                case SemanticExpression.Binary { Operator: "<<", Right: var amount } shift
                    when SemanticConstants.TryInt64(amount, out var bits) && bits >= 0 && bits < width:
                    operators++;
                    return Collect(shift.Left, scale << (int)bits, width, terms, ref constant, ref operators);
                case SemanticExpression.Binary { Operator: "*", Right: var factor } multiply when SemanticConstants.TryInt64(factor, out var times):
                    operators++;
                    return Collect(multiply.Left, scale * times, width, terms, ref constant, ref operators);
                case SemanticExpression.Binary { Operator: "*", Left: var factor } multiply when SemanticConstants.TryInt64(factor, out var times):
                    operators++;
                    return Collect(multiply.Right, scale * times, width, terms, ref constant, ref operators);
                case SemanticExpression.Unary { Operator: "-", Type: TypeConstraint.Integer { Width: var own } } negate when own == width:
                    operators++;
                    return Collect(negate.Operand, -scale, width, terms, ref constant, ref operators);
                case SemanticExpression.Constant literal when literal.Value is not (bool or float or double or string) && SemanticConstants.TryInt64(literal, out var number):
                    constant += scale * number;
                    return true;
                default:
                    return Atom(expression, scale, terms);
            }
        }
    }

    private static bool Atom(SemanticExpression atom, long scale, List<Term> terms)
    {
        unchecked
        {
            if (terms.FirstOrDefault(term => StructuralEquality.Equal(term.Atom, atom)) is { } existing)
            {
                existing.Coefficient += scale;
                existing.Occurrences++;
            }
            else
            {
                terms.Add(new Term(atom, scale, terms.Count));
            }

            return true;
        }
    }

    /// <summary>
    /// 合并后只求值一次也不改结果的原子：局部、形参，以及它们的转换（转换是确定的：会抛的话头一次求值就抛，与原来一样）。
    /// </summary>
    private static bool IsPureAtom(SemanticExpression atom) =>
        atom switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Unary { Operator: "cast" or "int_convert" or "uint_convert" or "truncate" or "zero_extend" or "sign_extend" } unary =>
                IsPureAtom(unary.Operand),
            _ => false
        };

    /// <summary>求值有副作用：调用（按契约无副作用的库函数、转换、内联 getter 除外）、分配、未建模的内建、await。</summary>
    private static bool HasEffects(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(node => node switch
        {
            SemanticExpression.Call call => !KnownPureCalls.IsPure(call)
                && call.InlinedAccessor != InlinedAccessorKind.Getter
                && call.Method?.Name is not ("op_Implicit" or "op_Explicit"),
            SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Await => true,
            SemanticExpression.RuntimeIntrinsic intrinsic => !SemanticSubstitution.IsSelect(intrinsic.Name),
            _ => false
        });

    /// <summary>按 <paramref name="width"/> 位有符号截断。</summary>
    private static long Wrap(long value, int width) =>
        width >= 64 ? value : SemanticConstants.LowBits(value, width, true);

    private static SemanticExpression Literal(long value, TypeConstraint.Integer type, SemanticExpression origin) =>
        new SemanticExpression.Constant(type.Width == 64 ? value : (int)value, type, origin.Evidence);
}
