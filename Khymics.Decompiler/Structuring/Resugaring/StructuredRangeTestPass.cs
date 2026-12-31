using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// InstCombine 把范围判断并成一次无符号比较：<c>x &gt;= 1 &amp;&amp; x &lt;= 3</c> 成 <c>(uint)(x - 1) &lt; 3</c>，<c>x &lt; 2 || x &gt; 27</c> 成 <c>(uint)(x - 28) &lt; …</c> 的补。
/// 按 x 的取值区间写回去：连续的是 <c>x &gt;= lo &amp;&amp; x &lt;= hi</c>，绕过去的是 <c>x &lt; lo || x &gt; hi</c>，只有一个值是 <c>==</c> / <c>!=</c>；枚举的三个值以内写成等值链（源码多半就是这样）。
/// 有副作用的操作数必须保留一次求值。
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
        if (node is not SemanticExpression.Binary compare
            || IntegerIntervals.UnsignedComparison(compare) is not { Width: 32 or 64 } range)
            return null;

        var width = range.Width;
        var value = range.Subject;
        if (value is SemanticExpression.Unary { Operator: "cast" or "uint_convert", Operand: var operand,
                Type: TypeConstraint.Integer { Signedness: Signedness.Unsigned } })
            value = operand;

        // Translate one unsigned interval by the inverse offset modulo the word
        // size. A conversion without arithmetic has an offset of zero.
        ulong offset = 0;
        if (value is SemanticExpression.Binary { Operator: "-" or "+", Type: TypeConstraint.Integer arithmetic } moved
            && arithmetic.Width == width && SemanticConstants.TryInt64(moved.Right, out var amount))
        {
            offset = unchecked((ulong)(moved.Operator == "-" ? amount : -amount));
            value = moved.Left;
        }
        if (value is SemanticExpression.Unary { Operator: "cast", Operand: var innerEnum, Type: var castTarget }
            && IsEnum(innerEnum, lookup)
            && EnumPreservesWidth(innerEnum, castTarget, lookup))
        {
            value = innerEnum;
        }

        if (Domain(value, width, lookup) is not { } domain)
            return null;
        var first = domain.Read(unchecked(offset + range.Low) & range.Mask);
        var last = domain.Read(unchecked(offset + range.High) & range.Mask);
        var isEnum = IsEnum(value, lookup);
        var typedValue = isEnum && value.Type is TypeConstraint.ManagedValue { Type: var enumType }
            ? EnumTypedValue(value, enumType, lookup)
            : value;
        var result = Project(typedValue, first, last, compare, isEnum, domain);
        return result is SemanticExpression.Binary single && ReferenceEquals(single.Left, typedValue)
            || IsPureNonThrowingRead(value) ? result : null;
    }

    private static SemanticExpression EnumTypedValue(SemanticExpression value, Model.TypeKey enumType, IInstanceFieldLookup? lookup)
    {
        var underlying = lookup?.FindInstanceFieldByName(enumType, "value__") is { Type: TypeConstraint.Integer u }
            ? u
            : new TypeConstraint.Integer(32, Signedness.Signed, value.Evidence);
        var enumConstraint = new TypeConstraint.Enum(enumType, underlying, value.Evidence);
        return value switch
        {
            SemanticExpression.Local l => l with { Type = enumConstraint },
            SemanticExpression.Parameter p => p with { Type = enumConstraint },
            SemanticExpression.Field f => f with { Type = enumConstraint },
            _ => new SemanticExpression.Unary("cast", value, enumConstraint, value.Evidence)
        };
    }

    /// <summary>x 自己的取值范围：有符号宽度的值按有符号读差（绕过 0），窄的无符号值（char、byte）的范围小于差的宽度。</summary>
    private sealed record ValueDomain(Int128 Minimum, Int128 Maximum, int Width, bool Signed)
    {
        public Int128 Read(ulong bits) =>
            Signed
                ? Width == 64 ? unchecked((long)bits) : unchecked((int)(uint)bits)
                : bits;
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
                { Width: 32, Signedness: Signedness.Signed } when width == 32 => new ValueDomain(int.MinValue, int.MaxValue, 32, true),
                { Width: 64, Signedness: Signedness.Unsigned } when width == 64 => new ValueDomain(0, ulong.MaxValue, 64, false),
                { Width: 64, Signedness: Signedness.Signed } when width == 64 => new ValueDomain(long.MinValue, long.MaxValue, 64, true),
                _ => null
            };
        }

        return value.Type switch
        {
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int32" } } when width == 32 => new ValueDomain(int.MinValue, int.MaxValue, 32, true),
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Char" } } when width == 32 => new ValueDomain(0, char.MaxValue, 32, false),
            TypeConstraint.Integer { IsCharacter: true } when width == 32 => new ValueDomain(0, char.MaxValue, 32, false),
            TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed, IsCharacter: false } when width == 32 => new ValueDomain(int.MinValue, int.MaxValue, 32, true),
            TypeConstraint.Integer { Width: 64, Signedness: Signedness.Signed, IsCharacter: false } when width == 64 => new ValueDomain(long.MinValue, long.MaxValue, 64, true),
            TypeConstraint.Integer { Width: var narrow, Signedness: Signedness.Unsigned, IsCharacter: false } when width == 32 && narrow is 8 or 16 => new ValueDomain(0, (1 << narrow) - 1, 32, false),
            _ => null
        };
    }

    private static bool EnumPreservesWidth(SemanticExpression innerEnum, TypeConstraint castTarget, IInstanceFieldLookup? lookup)
    {
        if (castTarget is not TypeConstraint.Integer { Width: var targetWidth })
        {
            return false;
        }

        var underlyingWidth = innerEnum.Type switch
        {
            TypeConstraint.Enum { Underlying.Width: var w } => w,
            TypeConstraint.ManagedValue { Type: var t } when lookup?.FindInstanceFieldByName(t, "value__") is { Type: TypeConstraint.Integer { Width: var w } } => w,
            _ => 32
        };
        return targetWidth >= underlyingWidth;
    }

    private static bool IsPureNonThrowingRead(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: -1 } } => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } recv } => IsPureNonThrowingRead(recv),
            SemanticExpression.Binary { Operator: not ("/" or "%" or "/u" or "%u" or "sdiv" or "srem" or "div.un" or "rem.un") } binary =>
                IsPureNonThrowingRead(binary.Left) && IsPureNonThrowingRead(binary.Right),
            SemanticExpression.Unary { Operator: not ("*" or "deref" or "cast" or "unbox" or "unbox_any" or "checked_cast" or "box") } unary
                when !SemanticAliasing.IsMutatingUnary(unary) && !SemanticAliasing.IsAddressTakenUnary(unary) =>
                IsPureNonThrowingRead(unary.Operand),
            SemanticExpression.RuntimeIntrinsic select when SemanticSubstitution.IsSelect(select.Name) =>
                select.Arguments.All(IsPureNonThrowingRead),
            _ => false
        };

    private static bool IsEnum(SemanticExpression value, IInstanceFieldLookup? lookup) =>
        value.Type is TypeConstraint.Enum
        || value.Type is TypeConstraint.ManagedValue { Type: var type } && lookup?.FindInstanceFieldByName(type, "value__") is not null;

    private static SemanticExpression Project(SemanticExpression value, Int128 first, Int128 last, SemanticExpression.Binary compare, bool isEnum, ValueDomain domain)
    {
        // A wrapping interval is the complement of one ordinary interval.
        // Intersect that interval with the actual value domain before emitting
        // any narrow or enum constants.
        var outside = first > last;
        if (outside)
            (first, last) = (last + 1, first - 1);
        first = Int128.Max(first, domain.Minimum);
        last = Int128.Min(last, domain.Maximum);
        if (first > last || first == domain.Minimum && last == domain.Maximum)
            return new SemanticExpression.Constant((first <= last) != outside, compare.Type, compare.Evidence);
        if (first == last)
            return Compare(outside ? "!=" : "==", value, first, compare);
        if (isEnum && last - first < MaximumEnumChain)
            return Chain(outside ? "&&" : "||", outside ? "!=" : "==", value, first, last, compare);
        if (last == domain.Maximum)
            return Compare(outside ? "<" : ">=", value, first, compare);
        if (first == domain.Minimum)
            return Compare(outside ? ">=" : "<", value, last + 1, compare);
        return Join(outside ? "||" : "&&",
            Compare(outside ? "<" : ">=", value, first, compare),
            Compare(outside ? ">" : "<=", value, last, compare), compare);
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

    private static SemanticExpression.Binary Compare(string test, SemanticExpression value, Int128 constant, SemanticExpression.Binary compare)
    {
        object number = constant > long.MaxValue ? (ulong)constant : (long)constant;
        return new(test, value, new SemanticExpression.Constant(number, value.Type, compare.Evidence), compare.Type, compare.Evidence);
    }
}
