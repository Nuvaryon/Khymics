using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 整数寄存器里按位拼出来的值，某一段字节来自哪颗值的哪几个字节。只按位运算的语义走，不认形状：
/// <list type="bullet">
/// <item>位域插入 <c>arm64.bfi(底, 插入值, lsb, 位数)</c>：[lsb, lsb + 位数) 这几位来自插入值的低位，其余来自底；</item>
/// <item><c>a | b</c>：一侧在这几个字节上可证为零，就是另一侧的；</item>
/// <item><c>a &lt;&lt; k</c>、<c>a &gt;&gt;u k</c>（k 是 8 的倍数）：整字节平移，移进来的是零；</item>
/// <item><c>a &amp; 掩码</c>（掩码每个字节是 0x00 或 0xFF）：0xFF 的字节来自 a，0x00 的是零；</item>
/// <item><c>zero_extend(a)</c>：a 的宽度以内来自 a，以外是零。</item>
/// </list>
/// 只认按整字节对齐的；一段字节跨了两颗来源、或说不清的，给 null。
/// </summary>
internal static class BitPieces
{
    /// <summary>
    /// <paramref name="value"/> 从第 <paramref name="within"/> 字节起 <paramref name="width"/> 个字节的来源：
    /// <c>Source</c> 为 null 表示这几个字节全是零；不是按位拼装的值原样给回自己。
    /// </summary>
    public static (SemanticExpression? Source, long Within)? Locate(SemanticExpression value, long within, int width) =>
        width <= 0 || within < 0 ? null : Walk(value, within, width, 0);

    private static (SemanticExpression? Source, long Within)? Walk(SemanticExpression value, long within, int width, int depth)
    {
        if (depth > 16)
        {
            return null;
        }

        switch (value)
        {
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi", Arguments: [var host, var inserted, var lsbArgument, var bitsArgument] }
                when AccessPathFacts.TryInteger(lsbArgument, out var lsb)
                    && AccessPathFacts.TryInteger(bitsArgument, out var bits)
                    && lsb % 8 == 0 && bits % 8 == 0 && bits > 0:
            {
                var begin = lsb / 8;
                var end = begin + bits / 8;
                if (within >= begin && within + width <= end)
                {
                    return Walk(inserted, within - begin, width, depth + 1);
                }

                return within + width <= begin || within >= end
                    ? Walk(host, within, width, depth + 1)
                    : null;
            }

            case SemanticExpression.Binary { Operator: "|" or "^", Left: var left, Right: var right }:
                if (IsZero(right, within, width, depth + 1))
                {
                    return Walk(left, within, width, depth + 1);
                }

                return IsZero(left, within, width, depth + 1) ? Walk(right, within, width, depth + 1) : null;

            case SemanticExpression.Binary { Operator: "<<", Left: var shifted, Right: var amount }
                when AccessPathFacts.TryInteger(amount, out var shift) && shift % 8 == 0 && shift is >= 0 and < 64:
            {
                var bytes = shift / 8;
                if (within >= bytes)
                {
                    return Walk(shifted, within - bytes, width, depth + 1);
                }

                return within + width <= bytes ? (null, 0) : null;
            }

            case SemanticExpression.Binary { Operator: ">>u", Left: var shifted, Right: var amount }
                when AccessPathFacts.TryInteger(amount, out var shift) && shift % 8 == 0 && shift is >= 0 and < 64
                    && ByteWidth(shifted.Type) is { } operandBytes:
            {
                var bytes = shift / 8;
                if (within + bytes + width <= operandBytes)
                {
                    return Walk(shifted, within + bytes, width, depth + 1);
                }

                return within >= operandBytes - bytes ? (null, 0) : null;
            }

            case SemanticExpression.Binary { Operator: "&", Left: var masked, Right: var maskArgument }
                when MaskBytes(maskArgument, within, width) is { } kept:
                return kept ? Walk(masked, within, width, depth + 1) : (null, 0);

            case SemanticExpression.Binary { Operator: "&", Left: var maskArgument, Right: var masked }
                when MaskBytes(maskArgument, within, width) is { } kept:
                return kept ? Walk(masked, within, width, depth + 1) : (null, 0);

            case SemanticExpression.Unary { Operator: "zero_extend" or "uint_convert", Operand: var narrow }
                when ByteWidth(narrow.Type) is { } narrowBytes:
                if (within + width <= narrowBytes)
                {
                    return Walk(narrow, within, width, depth + 1);
                }

                return within >= narrowBytes ? (null, 0) : null;

            case SemanticExpression.Unary { Operator: "cast", Operand: var inner } cast
                when ByteWidth(inner.Type) is { } innerBytes
                    && cast.Type is TypeConstraint.Integer { Width: var outerBits }
                    && outerBits >= innerBytes * 8
                    && (inner.Type is not TypeConstraint.Integer { Signedness: Signedness.Signed } || outerBits == innerBytes * 8):
                if (within + width <= innerBytes)
                {
                    return Walk(inner, within, width, depth + 1);
                }

                return within >= innerBytes ? (null, 0) : null;

            default:
                return (value, within);
        }
    }

    /// <summary>这几个字节可证为零。</summary>
    private static bool IsZero(SemanticExpression value, long within, int width, int depth)
    {
        if (depth > 16)
        {
            return false;
        }

        if (AccessPathFacts.TryInteger(value, out var constant))
        {
            for (var index = within; index < within + width; index++)
            {
                if (index < 8 && ((constant >> (int)(index * 8)) & 0xFF) != 0)
                {
                    return false;
                }
            }

            return true;
        }

        // ARM64 通用寄存器写 32 位及更窄的标量（w 寄存器）硬件零扩展至 64 位；
        // 只要表达式本身不是显式符号扩展（sign_extend / int_convert），其超出自身类型宽度的更高字节必为零。
        if (value is not SemanticExpression.Unary { Operator: "sign_extend" or "int_convert" }
            && ByteWidth(value.Type) is > 0 and <= 4 and var scalarBytes
            && within >= scalarBytes)
        {
            return true;
        }

        return Walk(value, within, width, depth) is { Source: null };
    }

    /// <summary>掩码在这几个字节上全是 0xFF（true）或全是 0x00（false）；混着的、不是常数的给 null。</summary>
    private static bool? MaskBytes(SemanticExpression mask, long within, int width)
    {
        if (!AccessPathFacts.TryInteger(mask, out var bits))
        {
            return null;
        }

        bool? kept = null;
        for (var index = within; index < within + width; index++)
        {
            var piece = index < 8 ? (bits >> (int)(index * 8)) & 0xFF : 0;
            bool here;
            if (piece == 0xFF)
            {
                here = true;
            }
            else if (piece == 0)
            {
                here = false;
            }
            else
            {
                return null;
            }

            if (kept is { } before && before != here)
            {
                return null;
            }

            kept = here;
        }

        return kept;
    }

    private static long? ByteWidth(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Integer { Width: 1 } => 1,
            TypeConstraint.Integer { Width: > 0 and var bits } when bits % 8 == 0 => bits / 8,
            TypeConstraint.Float { Width: 32 or 64 } floating => floating.Width / 8,
            TypeConstraint.Enum { Underlying.Width: > 0 and var bits } when bits % 8 == 0 => bits / 8,
            _ => null
        };
}
