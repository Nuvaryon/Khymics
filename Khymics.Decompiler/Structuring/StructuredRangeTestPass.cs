using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// InstCombine 把范围判断并成一次无符号比较：<c>x &gt;= 1 &amp;&amp; x &lt;= 3</c> 成 <c>(uint)(x - 1) &lt; 3</c>，<c>x &lt; 2 || x &gt; 27</c> 成 <c>(uint)(x - 28) &lt; …</c> 的补。
/// 按 x 的取值区间写回去：连续的是 <c>x &gt;= lo &amp;&amp; x &lt;= hi</c>，绕过去的是 <c>x &lt; lo || x &gt; hi</c>，只有一个值是 <c>==</c> / <c>!=</c>；枚举的三个值以内写成等值链（源码多半就是这样）。
/// x 要读几遍都一样；调用不代（只求值一次是这种写法的好处，留着）。
/// </summary>
public sealed class StructuredRangeTestPass : IStructuredResugaringPass
{
    private const int MaximumEnumChain = 3;

    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var lookup = context.FieldLookup;
        return StructuredExpressionWalk.All(body).Any(node => Range(node, lookup) is not null)
            ? StructuredExpressionMap.Map(body, node => Range(node, lookup) ?? node)
            : body;
    }

    private static SemanticExpression? Range(SemanticExpression node, IInstanceFieldLookup? lookup)
    {
        if (node is not SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u", Left: var rawLeft, Right: var limit } compare)
        {
            return null;
        }

        var castUnsigned = false;
        var leftExpr = rawLeft;
        int? castWidth = null;
        if (leftExpr is SemanticExpression.Unary
            {
                Operator: "cast",
                Type: TypeConstraint.Integer { Width: (32 or 64) and var cw, Signedness: Signedness.Unsigned },
                Operand: var unwrappedLeft
            })
        {
            castUnsigned = true;
            castWidth = cw;
            leftExpr = unwrappedLeft;
        }

        if (leftExpr is not SemanticExpression.Binary { Operator: "-" or "+", Left: var rawValue, Right: var shift } moved
            || !SemanticConstants.TryInt64(shift, out var amount)
            || !SemanticConstants.TryInt64(limit, out var bound))
        {
            return null;
        }

        var width = castWidth ?? (moved.Type is TypeConstraint.Integer { Width: var mw } ? mw : 0);
        if (width is not (32 or 64)
            || (!castUnsigned && !IsUnsignedCompare(compare, moved)))
        {
            return null;
        }

        var value = rawValue;
        if (value is SemanticExpression.Unary { Operator: "cast", Operand: var innerEnum }
            && IsEnum(innerEnum, lookup))
        {
            value = innerEnum;
        }

        if (Domain(value, width, lookup) is not { } domain
            || !StructuredRemainderPass.ReadsOnly(value))
        {
            return null;
        }

        var mask = width == 64 ? ulong.MaxValue : uint.MaxValue;
        var unsignedBound = unchecked((ulong)bound) & mask;
        var strict = compare.Operator is "<" or "<u" or ">" or ">u";
        var below = compare.Operator[0] == '<';
        // u = x - a（模 2^w）的取值区间 [low, high]，空的和全集不动。
        ulong low, high;
        if (below)
        {
            if (strict && unsignedBound == 0 || !strict && unsignedBound == mask)
            {
                return null;
            }

            (low, high) = (0, strict ? unsignedBound - 1 : unsignedBound);
        }
        else
        {
            if (strict && unsignedBound == mask || !strict && unsignedBound == 0)
            {
                return null;
            }

            (low, high) = (strict ? unsignedBound + 1 : unsignedBound, mask);
        }

        var offset = unchecked((ulong)(moved.Operator == "-" ? amount : -amount));
        var first = domain.Read(unchecked(offset + low) & mask);
        var last = domain.Read(unchecked(offset + high) & mask);
        var isEnum = IsEnum(value, lookup);
        if (first <= last)
        {
            return Within(value, first, last, compare, isEnum, domain);
        }

        return domain.Contains(first) || domain.Contains(last) || domain.Contains(last + 1)
            ? Outside(value, last + 1, first - 1, compare, isEnum, domain)
            : null;
    }

    /// <summary>x 自己的取值范围：有符号宽度的值按有符号读差（绕过 0），窄的无符号值（char、byte）的范围小于差的宽度。</summary>
    private sealed record ValueDomain(Int128 Minimum, Int128 Maximum, int Width, bool Signed)
    {
        public Int128 Read(ulong bits) =>
            Signed
                ? Width == 64 ? unchecked((long)bits) : unchecked((int)(uint)bits)
                : bits;

        public bool Contains(Int128 value) => value >= Minimum && value <= Maximum;
    }

    private static ValueDomain? Domain(SemanticExpression value, int width, IInstanceFieldLookup? lookup)
    {
        if (IsEnum(value, lookup))
        {
            var underlying = value.Type switch
            {
                TypeConstraint.Enum { Underlying: var u } => u,
                TypeConstraint.ManagedValue { Type: var t } when lookup?.FindInstanceFieldByName(t, "value__") is { Type: TypeConstraint.Integer u } => u,
                _ => null
            };
            return underlying switch
            {
                { Width: 8, Signedness: Signedness.Unsigned } when width == 32 => new ValueDomain(0, byte.MaxValue, 32, false),
                { Width: 8, Signedness: Signedness.Signed } when width == 32 => new ValueDomain(sbyte.MinValue, sbyte.MaxValue, 32, true),
                { Width: 16, Signedness: Signedness.Unsigned } when width == 32 => new ValueDomain(0, ushort.MaxValue, 32, false),
                { Width: 16, Signedness: Signedness.Signed } when width == 32 => new ValueDomain(short.MinValue, short.MaxValue, 32, true),
                { Width: 32, Signedness: Signedness.Unsigned } when width == 32 => new ValueDomain(0, uint.MaxValue, 32, false),
                { Width: 32 } when width == 32 => new ValueDomain(int.MinValue, int.MaxValue, 32, true),
                { Width: 64, Signedness: Signedness.Unsigned } when width == 64 => new ValueDomain(0, ulong.MaxValue, 64, false),
                { Width: 64 } when width == 64 => new ValueDomain(long.MinValue, long.MaxValue, 64, true),
                null when width == 32 => new ValueDomain(int.MinValue, int.MaxValue, 32, true),
                _ => null
            };
        }

        return value.Type switch
        {
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int32" } } when width == 32 => new ValueDomain(int.MinValue, int.MaxValue, 32, true),
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Char" } } when width == 32 => new ValueDomain(0, char.MaxValue, 32, false),
            TypeConstraint.Integer { IsCharacter: true } when width == 32 => new ValueDomain(0, char.MaxValue, 32, false),
            TypeConstraint.Integer { Width: 32, Signedness: not Signedness.Unsigned } when width == 32 => new ValueDomain(int.MinValue, int.MaxValue, 32, true),
            TypeConstraint.Integer { Width: 64, Signedness: not Signedness.Unsigned } when width == 64 => new ValueDomain(long.MinValue, long.MaxValue, 64, true),
            TypeConstraint.Integer { Width: var narrow, Signedness: Signedness.Unsigned } when width == 32 && narrow is 8 or 16 => new ValueDomain(0, (1 << narrow) - 1, 32, false),
            _ => null
        };
    }

    /// <summary>无符号读法要有证据：运算符、差的类型，或右边的常数按无符号定型且差本身非明确有符号（避免把 ARM64 立即数类型误判为无符号比较）。</summary>
    private static bool IsUnsignedCompare(SemanticExpression.Binary compare, SemanticExpression.Binary moved) =>
        compare.Operator.EndsWith('u')
        || moved.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
        || compare.Right.Type is TypeConstraint.Integer { Width: 32 or 64, Signedness: Signedness.Unsigned }
            && moved.Type is not TypeConstraint.Integer { Signedness: Signedness.Signed };

    private static bool IsEnum(SemanticExpression value, IInstanceFieldLookup? lookup) =>
        value.Type is TypeConstraint.Enum
        || value.Type is TypeConstraint.ManagedValue { Type: var type } && lookup?.FindInstanceFieldByName(type, "value__") is not null;

    private static SemanticExpression Within(SemanticExpression value, Int128 first, Int128 last, SemanticExpression.Binary compare, bool isEnum, ValueDomain domain)
    {
        // x 的取值到不了区间外的那一边：那一侧不用写。
        var hasLower = first > domain.Minimum;
        var hasUpper = last < domain.Maximum;
        if (!hasLower && !hasUpper)
        {
            return new SemanticExpression.Constant(true, compare.Type, compare.Evidence);
        }

        if (first == last)
        {
            return Compare("==", value, first, compare);
        }

        if (isEnum && last - first < MaximumEnumChain)
        {
            return Chain("||", "==", value, first, last, compare);
        }

        if (!hasUpper)
        {
            return Compare(">=", value, first, compare);
        }

        if (!hasLower)
        {
            return Compare("<=", value, last, compare);
        }

        // 紧贴类型边界的一侧写开区间（x > long.MinValue）。
        return Join(
            "&&",
            first == domain.Minimum + 1 ? Compare(">", value, domain.Minimum, compare) : Compare(">=", value, first, compare),
            last == domain.Maximum - 1 ? Compare("<", value, domain.Maximum, compare) : Compare("<=", value, last, compare),
            compare);
    }

    private static SemanticExpression Outside(SemanticExpression value, Int128 first, Int128 last, SemanticExpression.Binary compare, bool isEnum, ValueDomain domain)
    {
        if (first == last)
        {
            return Compare("!=", value, first, compare);
        }

        if (isEnum && last - first < MaximumEnumChain)
        {
            return Chain("&&", "!=", value, first, last, compare);
        }

        if (first <= domain.Minimum)
        {
            return Compare(">", value, last, compare);
        }

        if (last >= domain.Maximum)
        {
            return Compare("<", value, first, compare);
        }

        return Join("||", Compare("<", value, first, compare), Compare(">", value, last, compare), compare);
    }

    private static SemanticExpression Chain(string join, string test, SemanticExpression value, Int128 first, Int128 last, SemanticExpression.Binary compare)
    {
        SemanticExpression chain = Compare(test, value, first, compare);
        for (var item = first + 1; item <= last; item++)
        {
            chain = Join(join, chain, Compare(test, value, item, compare), compare);
        }

        return chain;
    }

    private static SemanticExpression.Binary Join(string join, SemanticExpression left, SemanticExpression right, SemanticExpression.Binary compare) =>
        new(join, left, right, compare.Type, compare.Evidence);

    private static SemanticExpression.Binary Compare(string test, SemanticExpression value, Int128 constant, SemanticExpression.Binary compare) =>
        new(test, value, new SemanticExpression.Constant(constant >= int.MinValue && constant <= int.MaxValue ? (int)constant : (long)constant, value.Type, compare.Evidence), compare.Type, compare.Evidence);
}
