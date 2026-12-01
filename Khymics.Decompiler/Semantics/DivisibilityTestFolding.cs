using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record DivisibilityTestFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 编译器把「能否被常数 d 整除」降成乘逆元再循环右移的一次无符号比较（Granlund–Montgomery；Hacker's Delight 10-17）：
/// <c>ror(n·inv + c, k) ≤ L</c>。d = 2^k·d₀，inv 是奇数 d₀ 在模 2^W 下的逆元。
/// 例：<c>ror(n·0xCCCCCCCD + 429496728, 1) ≤ 429496728</c> 就是 <c>n % 10 == 0</c>（il2cpp 的 C++ 经 clang -O2）。
///
/// 只靠模算术判，不认常数表：令 a = c·d₀（模 2^W），则 n·inv + c ≡ (n + a)·inv，被这次比较接受的 n 恰好是
/// {(q·d − a) mod 2^W : 0 ≤ q ≤ L}。
/// <list type="bullet">
/// <item>有符号 n：a 是 d 的倍数，−a 是 ≥ −2^(W−1) 的最小倍数，L·d − a 是 ≤ 2^(W−1)−1 的最大倍数
/// ——这个集合正好是全部 d 的倍数，写成 <c>n % d == 0</c>；</item>
/// <item>无符号 n：a = 0，L = ⌊(2^W−1)/d⌋，写成 <c>(uint)n % d == 0</c>。</item>
/// <item>a 偏离上面的规范值 k：接受的是 n + k 的那组倍数，写成 <c>(n + k) % d == 0</c>（ChainOffersManager 的 <c>(id + 1) % 5 != 0</c>）。</item>
/// </list>
/// 奇数 d 不需要循环右移（k = 0），乘加直接和 L 比，比较的无符号由比较对象 / 常数界的类型或一层同宽转换带着。
/// 任一条对不上就不动。比较必须是无符号的（条件码 lo/ls/hi/hs 已把两侧标成无符号整数）。
/// </summary>
public static class DivisibilityTestFolding
{
    public static DivisibilityTestFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var folded = 0;
        var result = SemanticExpressionMap.Map(method, expression =>
        {
            if (TryFold(expression) is { } replaced)
            {
                folded++;
                return replaced;
            }

            return expression;
        });
        return new DivisibilityTestFoldingResult(folded == 0 ? method : result, folded);
    }

    private static SemanticExpression? TryFold(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" } compare)
        {
            return null;
        }

        // 统一成 ror(…) 在左、常数在右。
        var (rotated, bound, op) = SemanticConstants.TryInt64(compare.Right, out var right)
            ? (compare.Left, right, compare.Operator)
            : SemanticConstants.TryInt64(compare.Left, out var left)
                ? (compare.Right, left, Mirror(compare.Operator))
                : (null, 0L, compare.Operator);
        SemanticExpression product;
        long rotation;
        TypeConstraint.Integer unsigned;
        if (rotated is not null
            && SameWidth(rotated) is SemanticExpression.RuntimeIntrinsic { Name: "arm64.ror", Arguments: [var rotatedProduct, var amount] })
        {
            // 比较的无符号由比较带着：循环右移的结果自己只按寄存器定了宽（w / x），符号要看另一侧的常数界（条件码 lo / ls / hi / hs）。
            // 以前只认 ror 自己标成无符号，ror 按寄存器宽定型之后（计划 298）`n % 10 == 0` 一族全认不出来了（game_4 ViewMain.CheckTaskDot）。
            if (UnsignedOperand(rotated, compare) is not { } rotatedUnsigned
                || !SemanticConstants.TryInt64(amount, out rotation)
                || rotation <= 0)
            {
                return null;
            }

            (product, unsigned) = (rotatedProduct, rotatedUnsigned.Type);
        }
        else if (rotated is not null && UnsignedOperand(rotated, compare) is { } plain)
        {
            // 奇数 d 不用循环右移（k = 0）：n·inv + c 直接和 L 比。
            (product, unsigned, rotation) = (plain.Value, plain.Type, 0);
        }
        else
        {
            return null;
        }

        var width = unsigned.Width;
        var modulus = (UInt128)1 << width;
        var mask = modulus - 1;
        var limit = (UInt128)(ulong)bound & mask;
        // ≤ L 是「能整除」；< L 等于 ≤ L−1；> L / ≥ L 是它的否定。
        bool divisible;
        switch (op)
        {
            case "<=":
                divisible = true;
                break;
            case "<":
                if (limit == 0)
                {
                    return null;
                }

                limit--;
                divisible = true;
                break;
            case ">":
                divisible = false;
                break;
            default:
                if (limit == 0)
                {
                    return null;
                }

                limit--;
                divisible = false;
                break;
        }

        if (rotation >= width
            || !TryProduct(product, out var operand, out var inverse, out var addend))
        {
            return null;
        }

        var inv = (UInt128)(ulong)inverse & mask;
        var c = (UInt128)(ulong)addend & mask;
        if ((inv & 1) == 0 || Inverse(inv, width) is not { } odd || odd == 1)
        {
            return null;
        }

        var d = odd << (int)rotation;
        if (d >= modulus || limit * d >= modulus)
        {
            return null;
        }

        var a = c * odd & mask;
        var half = modulus >> 1;
        // 有符号：接受的恰是 [−2^(W−1), 2^(W−1)−1] 里 d 的全部倍数，a 是 ≤ 2^(W−1) 的最大倍数、L·d − a 是 ≤ 2^(W−1)−1 的最大倍数；
        // a 偏离这个规范值 k（模 2^W）时比较的是 n + k：源码写的就是 (id + 1) % 5 != 0（n + k 照 2^W 回绕，与机器上的乘加是同一个集合）。
        // 无符号：a = 0、L = ⌊(2^W−1)/d⌋。无符号的界配上任意加数都对应某个 (n + a) % d == 0，偏移不能从界上得到佐证，只认 a = 0。
        // 两种界碰巧相同（d = 7）时先认无符号的零偏移。
        var canonical = half / d * d;
        var unsignedBound = limit == (modulus - 1) / d;
        var signedBound = limit * d == canonical + (half - 1) / d * d;
        bool signed;
        UInt128 shift;
        if (unsignedBound && a == 0)
        {
            (signed, shift) = (false, 0);
        }
        else if (signedBound)
        {
            (signed, shift) = (true, (a + modulus - canonical) & mask);
        }
        else
        {
            return null;
        }

        var evidence = compare.Evidence;
        var type = new TypeConstraint.Integer(width, signed ? Signedness.Signed : Signedness.Unsigned, evidence);
        // 无符号取模绝不能只改写操作数出现点 .Type（发射层查声明类型会擦除它，把 `int % uint` 静默提升为有符号 `long % long`！）。
        SemanticExpression typed = operand.Type is TypeConstraint.Integer existing
            && existing.Width == width
            && existing.Signedness == type.Signedness
                ? operand
                : operand is SemanticExpression.Constant
                    ? operand with { Type = type }
                    : new SemanticExpression.Unary("cast", operand, type, evidence);
        if (shift != 0)
        {
            var negative = shift >= half;
            var magnitude = negative ? modulus - shift : shift;
            object shiftLiteral = (signed, width) switch
            {
                (true, 32) => unchecked((int)(uint)magnitude),
                (true, _) => unchecked((long)(ulong)magnitude),
                (false, 32) => (uint)magnitude,
                _ => (ulong)magnitude
            };
            typed = new SemanticExpression.Binary(
                negative ? "-" : "+",
                typed,
                new SemanticExpression.Constant(shiftLiteral, type, evidence),
                type,
                evidence);
        }

        object divisorLiteral = (signed, width) switch
        {
            (true, 32) => unchecked((int)(uint)d),
            (true, _) => unchecked((long)(ulong)d),
            (false, 32) => (uint)d,
            _ => (ulong)d
        };
        object zeroLiteral = (signed, width) switch
        {
            (true, 32) => 0,
            (true, _) => 0L,
            (false, 32) => 0U,
            _ => 0UL
        };
        var remainder = new SemanticExpression.Binary(
            "%",
            typed,
            new SemanticExpression.Constant(divisorLiteral, type, evidence),
            type,
            evidence);
        return new SemanticExpression.Binary(
            divisible ? "==" : "!=",
            remainder,
            new SemanticExpression.Constant(zeroLiteral, type, evidence),
            compare.Type,
            evidence);
    }

    /// <summary>
    /// 不带循环右移时比较对象本身：无符号比较（条件码 lo/ls/hi/hs 把比较对象或常数界标成无符号整数，或者外面包着一层同宽的无符号转换）
    /// 才是这个降法，有符号比较不收。
    /// </summary>
    private static (SemanticExpression Value, TypeConstraint.Integer Type)? UnsignedOperand(SemanticExpression value, SemanticExpression.Binary compare)
    {
        var bound = ReferenceEquals(value, compare.Left) ? compare.Right : compare.Left;
        var peeled = SameWidth(value);
        return value.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned, Width: 32 or 64 } own
            ? (peeled, own)
            : bound.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned, Width: 32 or 64 } other
                && peeled.Type is TypeConstraint.Integer { Width: var width } && width == other.Width
                    ? (peeled, other)
                    : null;
    }

    /// <summary>剥掉不改宽度的转换（<c>(uint)(n * inv)</c>）：模 2^W 的乘加不受它影响。</summary>
    private static SemanticExpression SameWidth(SemanticExpression value)
    {
        while (value is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "int_convert" or "uint_convert", Operand: var inner }
            && inner.Type is TypeConstraint.Integer { Width: var from }
            && value.Type is TypeConstraint.Integer { Width: var to }
            && from == to)
        {
            value = inner;
        }

        return value;
    }

    /// <summary><c>n·inv + c</c>（加 0 时没有加法；乘、加两侧顺序不限；同宽转换透明）。</summary>
    private static bool TryProduct(SemanticExpression value, out SemanticExpression operand, out long inverse, out long addend)
    {
        operand = value;
        inverse = 0;
        addend = 0;
        value = SameWidth(value);
        var product = value;
        if (value is SemanticExpression.Binary { Operator: "+" } sum)
        {
            if (SemanticConstants.TryInt64(sum.Right, out addend))
            {
                product = sum.Left;
            }
            else if (SemanticConstants.TryInt64(sum.Left, out addend))
            {
                product = sum.Right;
            }
            else
            {
                return false;
            }
        }

        if (SameWidth(product) is not SemanticExpression.Binary { Operator: "*" } multiply)
        {
            return false;
        }

        if (SemanticConstants.TryInt64(multiply.Right, out inverse))
        {
            operand = multiply.Left;
            return true;
        }

        if (SemanticConstants.TryInt64(multiply.Left, out inverse))
        {
            operand = multiply.Right;
            return true;
        }

        return false;
    }

    /// <summary>奇数在模 2^width 下的逆元（牛顿迭代，每步正确位数翻倍）。</summary>
    private static UInt128? Inverse(UInt128 value, int width)
    {
        var mask = ((UInt128)1 << width) - 1;
        var x = value;
        for (var step = 0; step < 7; step++)
        {
            x = x * (2 - value * x) & mask;
        }

        return (value * x & mask) == 1 ? x : null;
    }

    private static string Mirror(string op) => op switch
    {
        "<" => ">",
        "<=" => ">=",
        ">" => "<",
        _ => "<="
    };
}
