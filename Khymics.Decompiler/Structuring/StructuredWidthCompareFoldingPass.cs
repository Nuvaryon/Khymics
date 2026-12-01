using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 按寄存器位宽做的比较，换回源码按值类型写的比较。都是精确的等价变换，不看名字：
/// <list type="bullet">
/// <item>测符号位：<c>(x &amp; 2^(w-1)) == 0</c>（<c>tbz w0, #31</c>），x 是有符号的 w 位整数，就是 <c>x &gt;= 0</c>；<c>!= 0</c> 是 <c>x &lt; 0</c>
/// （g3 ChainOffer：<c>(ulong)((ulong)(int)offerID &amp; 2147483648UL) == 0</c>）。</item>
/// <item>两边都是 32 位值的零扩展（<c>v &amp; 0xFFFFFFFF</c>、<c>(ulong)(uint)v</c>）：零扩展是单射，<c>zext(a) == zext(b)</c> 就是 <c>a == b</c>
/// （g3 RFShatterAdvanced：<c>(ulong)k != (ulong)((ulong)list[0] &amp; 4294967295UL)</c>）。</item>
/// <item>数组下标里的零扩展（<c>uxtw</c> 寻址）：越界检查已经证明下标落在 [0, Length)，<c>a[i &amp; 0xFFFFFFFF]</c> 就是 <c>a[i]</c>。</item>
/// <item>打包移位比较：有符号 32 位的 x 左移 32 位是 <c>x · 2^32</c>（不溢出），<c>((long)x &lt;&lt; 32) &gt;= K</c> 就是 <c>x &gt;= ⌈K / 2^32⌉</c>
/// （g3 SurfaceGenerator：<c>4294967297L &lt;= (long)points2D.Length &lt;&lt; 32</c> 是 <c>points2D.Length &gt;= 2</c>）。移位的结果先进了一个只写一次的局部、
/// 移位的操作数在方法里又不会变时，比较穿过那个局部。</item>
/// </list>
/// </summary>
public sealed class StructuredWidthCompareFoldingPass : IStructuredResugaringPass
{
    private const long Word = 1L << 32;

    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var shifted = ShiftedLocals(body);
        return StructuredExpressionMap.Map(body, node => node switch
        {
            SemanticExpression.Binary compare => Compare(compare, shifted) ?? compare,
            // 两个下标都是按 32 位用的（T[,] 的访问器收的是 int）。
            SemanticExpression.ArrayElement element
                when (ZeroExtended(element.Index), element.Second is { } trailing ? ZeroExtended(trailing) : null) is var (index, second)
                    && (index ?? second) is not null =>
                element with { Index = index ?? element.Index, Second = second ?? element.Second },
            _ => node
        });
    }

    private static SemanticExpression? Compare(SemanticExpression.Binary compare, IReadOnlyDictionary<int, SemanticExpression> shifted)
    {
        if (compare.Operator is not ("==" or "!=" or "<" or "<=" or ">" or ">="))
        {
            return null;
        }

        // 测符号位。
        if (compare.Operator is "==" or "!="
            && (IsZero(compare.Right) ? compare.Left : IsZero(compare.Left) ? compare.Right : null) is SemanticExpression.Binary { Operator: "&" } masked
            && SignTested(masked) is { } tested)
        {
            return new SemanticExpression.Binary(
                compare.Operator == "==" ? ">=" : "<",
                tested,
                new SemanticExpression.Constant(0, tested.Type, compare.Evidence),
                compare.Type,
                compare.Evidence);
        }

        // 两边都是 32 位值的零扩展（要求同符号性：C# 中 `int == uint` 会符号扩展 `int` 到 `long`，-1 与 uint.MaxValue 会变 false）。
        if (compare.Operator is "==" or "!="
            && ZeroExtended(compare.Left) is { } left
            && ZeroExtended(compare.Right) is { } right
            && SameSignedness(left.Type, right.Type))
        {
            return compare with { Left = left, Right = right };
        }

        // 打包移位比较：仅限有符号 64 位比较，常量在哪边都行，换到右边再算。
        if (compare.Operator is "<" or "<=" or ">" or ">="
            && (compare.Left.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                || compare.Right.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }))
        {
            return null;
        }

        var (value, constant, op) = SemanticConstants.TryInt64(compare.Right, out var k) && !SemanticConstants.TryInt64(compare.Left, out _)
            ? (compare.Left, k, compare.Operator)
            : SemanticConstants.TryInt64(compare.Left, out k) && !SemanticConstants.TryInt64(compare.Right, out _)
                ? (compare.Right, k, Mirrored(compare.Operator))
                : (null, 0L, compare.Operator);
        if (value is null || Shifted(value, shifted) is not { } x)
        {
            return null;
        }

        var (bound, replaced) = op switch
        {
            ">=" => (Ceiling(constant), ">="),
            "<" => (Ceiling(constant), "<"),
            ">" => (Floor(constant), ">"),
            "<=" => (Floor(constant), "<="),
            _ => constant % Word == 0 ? (constant / Word, op) : (long.MinValue, op)
        };
        if (bound == long.MinValue || bound < int.MinValue || bound > int.MaxValue)
        {
            return null;
        }

        return new SemanticExpression.Binary(
            replaced,
            x,
            new SemanticExpression.Constant((int)bound, new TypeConstraint.Integer(32, Signedness.Signed, compare.Evidence), compare.Evidence),
            compare.Type,
            compare.Evidence);
    }

    private static bool SameSignedness(TypeConstraint left, TypeConstraint right) =>
        (left is TypeConstraint.Integer { Signedness: Signedness.Unsigned } or TypeConstraint.Enum { Underlying.Signedness: Signedness.Unsigned })
        == (right is TypeConstraint.Integer { Signedness: Signedness.Unsigned } or TypeConstraint.Enum { Underlying.Signedness: Signedness.Unsigned });

    private static long Floor(long constant)
    {
        Int128 value = constant;
        return (long)(value >= 0 ? value / Word : -((-value + Word - 1) / Word));
    }

    private static long Ceiling(long constant)
    {
        Int128 value = constant;
        return (long)(value <= 0 ? value / Word : (value + Word - 1) / Word);
    }

    private static string Mirrored(string op) => op switch
    {
        "<" => ">",
        "<=" => ">=",
        ">" => "<",
        ">=" => "<=",
        _ => op
    };

    /// <summary><c>x &amp; 2^(w-1)</c>，x 去掉加宽转换之后是有符号的 w 位整数：返回 x。</summary>
    private static SemanticExpression? SignTested(SemanticExpression.Binary masked)
    {
        var (operand, mask) = SemanticConstants.TryInt64(masked.Right, out var right) ? (masked.Left, right)
            : SemanticConstants.TryInt64(masked.Left, out var left) ? (masked.Right, left)
            : (null, 0L);
        if (operand is null || Unwidened(operand) is not { } inner || SignedWidth(inner.Type) is not { } width)
        {
            return null;
        }

        return width < 64 && unchecked((ulong)mask) == 1UL << (width - 1) || width == 64 && mask == long.MinValue ? inner : null;
    }

    /// <summary>一个 32 位值的零扩展（<c>v &amp; 0xFFFFFFFF</c>、<c>zero_extend(v)</c>、<c>(ulong)(uint)v</c>）：返回 v。</summary>
    private static SemanticExpression? ZeroExtended(SemanticExpression expression)
    {
        switch (expression)
        {
            case SemanticExpression.Binary { Operator: "&" } masked
                when (SemanticConstants.TryInt64(masked.Right, out var mask) ? masked.Left : SemanticConstants.TryInt64(masked.Left, out mask) ? masked.Right : null) is { } operand
                    && mask == 0xFFFFFFFFL
                    && Unwidened(operand) is { } inner
                    && Width(inner.Type) == 32:
                return inner;
            case SemanticExpression.Unary { Operator: "zero_extend" or "uint_convert" or "cast", Type: TypeConstraint.Integer { Width: 64 } } widened
                when Unwidened(widened.Operand) is { } inner
                    && inner.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned }:
                return inner;
            case SemanticExpression.Unary { Operator: "cast", Type: TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned } } outer
                when ZeroExtended(outer.Operand) is { } inner:
                return inner;
            default:
                return null;
        }
    }

    /// <summary>值是有符号 32 位 x 左移 32 位（直接的移位，或只写一次、装着它的局部）：返回 x。</summary>
    private static SemanticExpression? Shifted(SemanticExpression value, IReadOnlyDictionary<int, SemanticExpression> shifted) =>
        value switch
        {
            SemanticExpression.Local { Id: var id } when shifted.TryGetValue(id, out var x) => x,
            _ => ShiftOperand(value)
        };

    private static SemanticExpression? ShiftOperand(SemanticExpression value) =>
        value is SemanticExpression.Binary { Operator: "<<", Left: var operand, Right: var amount, Type: TypeConstraint.Integer { Width: 64 } }
        && SemanticConstants.TryInt64(amount, out var bits)
        && bits == 32
        && Unwidened(operand) is { } inner
        && SignedWidth(inner.Type) == 32
            ? inner
            : null;

    /// <summary>
    /// 只写一次、值是 <c>(long)x &lt;&lt; 32</c> 的局部；x 里提到的局部在方法里也只写一次、形参没被写过（比较时读 x 还是那个值）。
    /// </summary>
    private static Dictionary<int, SemanticExpression> ShiftedLocals(StructuredStatement.Block body)
    {
        var result = new Dictionary<int, SemanticExpression>();
        foreach (var statement in StructuredExpressionWalk.Semantics(body))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                && ShiftOperand(value) is { } x
                && ScalarizedValueMerge.Writes(body, local.Id) == 1
                && SemanticExpressionWalk.All(x).All(node => node switch
                {
                    SemanticExpression.Local inner => ScalarizedValueMerge.Writes(body, inner.Id) == 1,
                    SemanticExpression.Parameter parameter => !StructuredLocalWrites.Writes(body, candidate => candidate is SemanticExpression.Parameter { Index: var index } && index == parameter.Index),
                    SemanticExpression.Call or SemanticExpression.ArrayElement or SemanticExpression.RuntimeIntrinsic => false,
                    SemanticExpression.Field field => field.Key.Name is "Length" or "length",
                    _ => true
                }))
            {
                result[local.Id] = x;
            }
        }

        return result;
    }

    /// <summary>去掉加宽的转换（结果不比操作数窄）。</summary>
    private static SemanticExpression? Unwidened(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary { Operator: "cast" or "int_convert" or "uint_convert" or "zero_extend" or "sign_extend", Operand: var operand } widening
            && Width(widening.Type) is { } outer
            && Width(operand.Type) is { } inner
            && outer >= inner)
        {
            expression = operand;
        }

        return Width(expression.Type) is not null ? expression : null;
    }

    private static int? Width(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: > 1 and var width } => width,
        TypeConstraint.Enum { Underlying.Width: var width } => width,
        _ => null
    };

    private static int? SignedWidth(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: > 1 and var width, Signedness: Signedness.Signed } => width,
        TypeConstraint.Enum { Underlying: { Width: var width, Signedness: Signedness.Signed } } => width,
        _ => null
    };

    private static bool IsZero(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value) && value == 0;
}
