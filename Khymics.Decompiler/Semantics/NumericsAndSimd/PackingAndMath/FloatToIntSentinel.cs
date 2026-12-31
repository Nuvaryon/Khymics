using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// ARM 把 double/float 转 int32 时，特殊值写成
/// <c>bits == Inf/NaN ? INT_MIN : (int)x</c>。C# 里就是 <c>(int)x</c>。
///
/// 比较常数是 IEEE 754 的位型，不是十进制字面量：实测常见
/// <c>+Inf = 0x7FF0000000000000</c>（9218868437227405312），也可能是 qNaN
/// 或 float32 的对应编码。INT_MIN 同样会以有符号 / 无符号、32 / 64 位装箱出现。
/// </summary>
public static class FloatToIntSentinel
{
    public const ulong PlusInfinityBits = 0x7FF0000000000000UL;
    public const ulong QuietNanBits = 0x7FF8000000000000UL;
    public const ulong UnsignedIntMin = 2147483648UL;

    public static bool TryUnwrap(
        SemanticExpression condition,
        SemanticExpression whenTrue,
        SemanticExpression whenFalse,
        out SemanticExpression value)
    {
        value = whenFalse;
        if (condition is not SemanticExpression.Binary { Operator: "==" or "eq" or "ceq" } binary)
        {
            return false;
        }

        SemanticExpression compared;
        if (IsIeee754Special(binary.Right))
        {
            compared = binary.Left;
        }
        else if (IsIeee754Special(binary.Left))
        {
            compared = binary.Right;
        }
        else
        {
            return false;
        }

        if (!IsIntMinSentinel(whenTrue))
        {
            return false;
        }

        var converted = PeelConversion(whenFalse, out var unsigned);
        if (unsigned)
        {
            return false;
        }

        value = compared;
        if (SameValue(compared, converted) || SameValue(compared, whenFalse))
        {
            return true;
        }

        // clang 把 `(int)Math.Floor(x)` 的 floor + 转换合成一条 fcvtms(x)，哨兵比较的却是 Math.Floor(x)：
        // 假臂 fcvtms(x) 与被比较的 Floor(x) / frintm(x) 是同一个值。结果仍按被比较的那个值写 `(int)Math.Floor(x)`。
        return converted is SemanticExpression.RuntimeIntrinsic { Arguments: [var rounded] } fused
            && RoundingOf(fused.Name) is { } kind
            && IsRounding(compared, kind, out var operand)
            && SameValue(operand, rounded);
    }

    private static string? RoundingOf(string intrinsic) => intrinsic switch
    {
        "arm64.fcvtms" => "Floor",
        "arm64.fcvtps" => "Ceiling",
        "arm64.fcvtns" or "arm64.fcvtas" => "Round",
        _ => null
    };

    /// <summary><c>Math.Floor(x)</c>（调用形）或 <c>arm64.frintm(x)</c>（指令形）。</summary>
    private static bool IsRounding(SemanticExpression expression, string kind, out SemanticExpression operand)
    {
        operand = expression;
        switch (expression)
        {
            case SemanticExpression.Call { Arguments: [var argument] } call
                when string.Equals(call.Method?.Name ?? call.DisplayName, kind, StringComparison.Ordinal)
                    && call.Receiver is null:
                operand = argument;
                return true;
            case SemanticExpression.RuntimeIntrinsic { Arguments: [var argument] } intrinsic
                when kind switch
                {
                    "Floor" => intrinsic.Name == "arm64.frintm",
                    "Ceiling" => intrinsic.Name == "arm64.frintp",
                    _ => intrinsic.Name is "arm64.frintn" or "arm64.frinta"
                }:
                operand = argument;
                return true;
            default:
                return false;
        }
    }

    /// <summary>
    /// fcvtzs 的假臂可能是 <c>float_convert</c> / <c>int_convert</c> / 隐式转换，
    /// 内核都是被比较的那个值。
    /// </summary>
    private static SemanticExpression PeelConversion(SemanticExpression expression, out bool unsigned)
    {
        unsigned = false;
        while (true)
        {
            if (expression is SemanticExpression.Unary
                {
                    Operator: "float_convert" or "int_convert" or "uint_convert"
                        or "truncate" or "sign_extend" or "zero_extend" or "cast"
                } unary)
            {
                if (unary.Operator == "uint_convert"
                    || unary.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned })
                {
                    unsigned = true;
                }

                expression = unary.Operand;
                continue;
            }

            if (expression is SemanticExpression.Call
                {
                    DisplayName: "op_Implicit" or "op_Explicit",
                    Arguments: [var inner]
                })
            {
                if (expression.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned })
                {
                    unsigned = true;
                }

                expression = inner;
                continue;
            }

            return expression;
        }
    }

    public static bool IsSelect(SemanticExpression expression, out SemanticExpression value)
    {
        value = expression;
        return expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var condition, var whenTrue, var whenFalse]
            }
            && TryUnwrap(condition, whenTrue, whenFalse, out value);
    }

    public static bool IsIeee754Special(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Constant { Value: { } raw })
        {
            return false;
        }

        // 物化后的 +Inf / NaN 经常已经是 float/double，不再是整数位型。
        if (raw is double real && (double.IsInfinity(real) || double.IsNaN(real))
            || raw is float single && (float.IsInfinity(single) || float.IsNaN(single)))
        {
            return true;
        }

        return TryUnsignedBits(raw, out var bits) && IsIeee754SpecialBits(bits);
    }

    public static bool IsIntegerBits(SemanticExpression expression, ulong bits) =>
        expression is SemanticExpression.Constant { Value: { } raw }
        && TryUnsignedBits(raw, out var value)
        && value == bits;

    public static bool IsIntMinSentinel(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Constant { Value: { } raw })
        {
            return false;
        }

        // fcsel 有时把 INT_MIN 物化成 float/double，不是整数补码。
        if (raw is double real && real == -2147483648.0
            || raw is float single && single == -2147483648.0f)
        {
            return true;
        }

        return TryUnsignedBits(raw, out var bits) && IsIntMinBits(bits);
    }

    /// <summary>
    /// IEEE 754 特殊值：指数位全 1（Inf / NaN）。64 位按 double 判；
    /// 高 32 位为 0 时再按 float32 判——fcvtzs 的哨兵两种宽度都会出现。
    /// </summary>
    public static bool IsIeee754SpecialBits(ulong bits) =>
        (bits & 0x7FF0000000000000UL) == 0x7FF0000000000000UL
        || (bits >> 32) == 0 && (bits & 0x7F800000UL) == 0x7F800000UL;

    public static bool IsIntMinBits(ulong bits) =>
        // int.MinValue 的符号扩展，以及 fcvtzs 到 64 位时的 long.MinValue。
        bits == 0x8000000000000000UL
        || ((uint)bits == 0x80000000u && (bits >> 32) is 0 or 0xFFFFFFFF);

    private static bool TryUnsignedBits(object raw, out ulong value)
    {
        switch (raw)
        {
            case ulong unsigned:
                value = unsigned;
                return true;
            case long signed:
                value = unchecked((ulong)signed);
                return true;
            case uint unsigned:
                value = unsigned;
                return true;
            case int signed:
                value = unchecked((uint)signed);
                return true;
            case ushort unsigned:
                value = unsigned;
                return true;
            case short signed:
                value = unchecked((ushort)signed);
                return true;
            case byte unsigned:
                value = unsigned;
                return true;
            case sbyte signed:
                value = unchecked((byte)signed);
                return true;
            default:
                value = 0;
                return false;
        }
    }

    public static bool SameValue(SemanticExpression left, SemanticExpression right)
    {
        if (left.Equals(right))
        {
            return true;
        }

        if (left is SemanticExpression.Local first
            && right is SemanticExpression.Local second)
        {
            return first.Id == second.Id;
        }

        if (left is SemanticExpression.Parameter leftParam
            && right is SemanticExpression.Parameter rightParam)
        {
            return leftParam.Index == rightParam.Index;
        }

        // 同一字段在 compare 和 convert 上各出现一次时 Evidence 不同，
        // 按声明和接收者认，不按整条记录。
        return left is SemanticExpression.Field leftField
            && right is SemanticExpression.Field rightField
            && Model.FieldKey.TokenCompatibleEquals(leftField.Key, rightField.Key)
            && leftField.IsStatic == rightField.IsStatic
            && SameReceiver(leftField.Receiver, rightField.Receiver);
    }

    private static bool SameReceiver(SemanticExpression? left, SemanticExpression? right) =>
        left is null && right is null
        || left is not null && right is not null && SameValue(left, right);
}
