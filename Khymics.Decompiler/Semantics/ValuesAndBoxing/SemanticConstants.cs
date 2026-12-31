using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 语义层立即数。ARM 负位移常被装箱成 <c>ulong</c>（<c>sp-16</c> 变成
/// <c>18446744073709551600</c>），<c>Convert.ToInt64</c> 会溢出；按补码读回才是位移。
/// </summary>
internal static class SemanticConstants
{
    public static bool TryInt64(SemanticExpression expression, out long value)
    {
        value = 0;
        return expression is SemanticExpression.Constant { Value: { } raw }
            && TryInt64(raw, out value);
    }

    /// <summary>
    /// 纯编译期常量整数表达式求值（常量、整数转换、常量间的加减乘与位移/位运算，如 invoker 实参数组的首槽位移 <c>0 &lt;&lt; 3</c>）。
    /// 不改写 IR，只给访存位移解析与重定位使用。
    /// </summary>
    public static bool TryConstantInt64(SemanticExpression expression, out long value, int depth = 0)
    {
        value = 0;
        if (depth > 6)
        {
            return false;
        }

        if (TryInt64(expression, out value))
        {
            return true;
        }

        switch (expression)
        {
            case SemanticExpression.Constant { Value: null }:
                value = 0;
                return true;
            case SemanticExpression.Constant { Value: bool flag }:
                value = flag ? 1 : 0;
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "Default",
                Arguments.Length: 0,
                Type: TypeConstraint.Integer
                    or TypeConstraint.Enum
                    or TypeConstraint.ManagedReference
                    or TypeConstraint.NativePointer
                    or TypeConstraint.Unknown
            }:
                value = 0;
                return true;
            case SemanticExpression.Unary
            {
                Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "int_convert" or "uint_convert",
                Operand: var operand
            } unary
                when unary.Type is not TypeConstraint.Float
                     && operand.Type is not TypeConstraint.Float
                     && TryConstantInt64(operand, out var inner, depth + 1):
                value = unary.Type is TypeConstraint.Integer { Width: > 0 and < 64 } target
                    ? LowBits(inner, target.Width, unary.Operator is "sign_extend" or "int_convert" || (unary.Operator == "cast" && target.Signedness == Signedness.Signed))
                    : inner;
                return true;
            case SemanticExpression.Binary { Operator: var op, Left: var left, Right: var right }
                when TryConstantInt64(left, out var l, depth + 1)
                     && TryConstantInt64(right, out var r, depth + 1):
                switch (op)
                {
                    case "+" or "add":
                        value = unchecked(l + r);
                        return true;
                    case "-" or "sub":
                        value = unchecked(l - r);
                        return true;
                    case "*" or "mul":
                        value = unchecked(l * r);
                        return true;
                    case "<<" or "shl" when r is >= 0 and < 64:
                        value = unchecked(l << (int)r);
                        return true;
                    case ">>" or "asr" when r is >= 0 and < 64:
                        value = l >> (int)r;
                        return true;
                    case ">>u" or "lsr" when r is >= 0 and < 64:
                        value = unchecked((long)((ulong)l >> (int)r));
                        return true;
                    case "&" or "and":
                        value = l & r;
                        return true;
                    case "|" or "or":
                        value = l | r;
                        return true;
                    case "^" or "xor":
                        value = l ^ r;
                        return true;
                }

                return false;
            default:
                return false;
        }
    }

    public static bool TryInt64(object raw, out long value)
    {
        switch (raw)
        {
            case long signed:
                value = signed;
                return true;
            case ulong unsigned:
                value = unchecked((long)unsigned);
                return true;
            case int signed:
                value = signed;
                return true;
            case uint unsigned:
                value = unsigned;
                return true;
            case short signed:
                value = signed;
                return true;
            case ushort unsigned:
                value = unsigned;
                return true;
            case sbyte signed:
                value = signed;
                return true;
            case byte unsigned:
                value = unsigned;
                return true;
            case char character:
                value = character;
                return true;
            // 指针被误定成 float 时，位移会落成 32f。整数值才当立即数。
            case float real
                when float.IsFinite(real)
                    && real == MathF.Truncate(real)
                    && real is >= long.MinValue and <= long.MaxValue:
                value = (long)real;
                return true;
            case double real
                when double.IsFinite(real)
                    && real == Math.Truncate(real)
                    && real is >= long.MinValue and <= long.MaxValue:
                value = (long)real;
                return true;
            default:
                value = 0;
                return false;
        }
    }

    /// <summary>
    /// 取低 <paramref name="width"/> 位。<c>truncate</c> / <c>sign_extend</c> 再按目标符号位
    /// 做符号扩展；<c>zero_extend</c> 高位补 0。宽度 64 就是原值。2020–6000 的 W/X
    /// 寄存器都是这套截断。
    /// </summary>
    public static long LowBits(long raw, int width, bool signExtend)
    {
        if (width >= 64)
        {
            return raw;
        }

        if (width <= 0)
        {
            return 0;
        }

        var mask = (1UL << width) - 1;
        var bits = unchecked((ulong)raw) & mask;
        if (signExtend && (bits & (1UL << (width - 1))) != 0)
        {
            return unchecked((long)(bits | ~mask));
        }

        return (long)bits;
    }
}
