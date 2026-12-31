using System.Globalization;

namespace Khymics.Decompiler;

/// <summary>
/// 统一的无溢出数值转换、绝对值与 ASCII 整数解析原语：
/// 彻底消除全链路 <c>Math.Abs(long.MinValue)</c>、<c>Convert.ToInt64(ulong &gt; long.MaxValue)</c>、
/// <c>Convert.ToUInt64(negative)</c> 及接受非 ASCII Unicode 数字的 <c>int.Parse</c> 导致的整函数异常。
/// </summary>
public static class SafeNumerics
{
    /// <summary>对任意 <see cref="long"/>（含 <see cref="long.MinValue"/>）安全取无符号绝对值，永不抛出 <see cref="OverflowException"/>。</summary>
    public static ulong UnsignedAbs(long value) =>
        value < 0 ? unchecked((ulong)(-value)) : (ulong)value;

    /// <summary>将带符号 64 位整数格式化为 <c>0x…</c> 或 <c>-0x…</c>，安全支持 <see cref="long.MinValue"/>。</summary>
    public static string FormatSignedHex(long value) =>
        (value < 0 ? "-0x" : "0x") + UnsignedAbs(value).ToString("X", CultureInfo.InvariantCulture);

    /// <summary>
    /// 按位保留语义把任意 CLR 整型/字符/布尔转为 <see cref="long"/>；
    /// 对大于 <see cref="long.MaxValue"/> 的 <see cref="ulong"/> 做无异常二进制位重解释而非抛 <see cref="OverflowException"/>。
    /// </summary>
    public static bool TryAsBitsInt64(object? raw, out long value)
    {
        switch (raw)
        {
            case sbyte sb: value = sb; return true;
            case byte b: value = b; return true;
            case short s: value = s; return true;
            case ushort us: value = us; return true;
            case int i: value = i; return true;
            case uint ui: value = ui; return true;
            case long l: value = l; return true;
            case ulong ul: value = unchecked((long)ul); return true;
            case char c: value = c; return true;
            case bool flag: value = flag ? 1L : 0L; return true;
            case nint ni: value = ni; return true;
            case nuint nui: value = unchecked((long)nui); return true;
            default:
                value = 0;
                return false;
        }
    }

    /// <summary>
    /// 精确把任意 CLR 整型转为有符号 <see cref="long"/>；若为大于 <see cref="long.MaxValue"/> 的 <see cref="ulong"/> 返回 <c>false</c>。
    /// </summary>
    public static bool TryAsExactInt64(object? raw, out long value)
    {
        switch (raw)
        {
            case sbyte sb: value = sb; return true;
            case byte b: value = b; return true;
            case short s: value = s; return true;
            case ushort us: value = us; return true;
            case int i: value = i; return true;
            case uint ui: value = ui; return true;
            case long l: value = l; return true;
            case ulong ul when ul <= long.MaxValue: value = (long)ul; return true;
            case char c: value = c; return true;
            case bool flag: value = flag ? 1L : 0L; return true;
            case nint ni: value = ni; return true;
            case nuint nui when nui <= long.MaxValue: value = (long)nui; return true;
            default:
                value = 0;
                return false;
        }
    }

    /// <summary>
    /// 按位保留语义把任意 CLR 整型/字符/布尔转为 <see cref="ulong"/>；
    /// 对负数做补码位宽扩展（或按低位重解释）而不抛 <see cref="OverflowException"/>。
    /// </summary>
    public static bool TryAsBitsUInt64(object? raw, out ulong value)
    {
        switch (raw)
        {
            case byte b: value = b; return true;
            case sbyte sb: value = unchecked((ulong)sb); return true;
            case ushort us: value = us; return true;
            case short s: value = unchecked((ulong)s); return true;
            case uint ui: value = ui; return true;
            case int i: value = unchecked((ulong)i); return true;
            case ulong ul: value = ul; return true;
            case long l: value = unchecked((ulong)l); return true;
            case char c: value = c; return true;
            case bool flag: value = flag ? 1UL : 0UL; return true;
            case nuint nui: value = nui; return true;
            case nint ni: value = unchecked((ulong)ni); return true;
            default:
                value = 0;
                return false;
        }
    }

    /// <summary>严格解析纯 ASCII 非负 32 位十进制整数（拒绝 Unicode 数字字符与溢出，永不抛异常）。</summary>
    public static bool TryParseAsciiInt32(ReadOnlySpan<char> span, out int value)
    {
        if (span.IsEmpty)
        {
            value = 0;
            return false;
        }

        foreach (var ch in span)
        {
            if ((uint)(ch - '0') > 9u)
            {
                value = 0;
                return false;
            }
        }

        return int.TryParse(span, NumberStyles.None, CultureInfo.InvariantCulture, out value);
    }

    /// <summary>无异常检查的 64 位有符号加法。</summary>
    public static bool TryAddInt64(long left, long right, out long result)
    {
        try
        {
            result = checked(left + right);
            return true;
        }
        catch (OverflowException)
        {
            result = 0;
            return false;
        }
    }

    /// <summary>无异常检查的 64 位无符号加法。</summary>
    public static bool TryAddUInt64(ulong left, ulong right, out ulong result)
    {
        if (left > ulong.MaxValue - right)
        {
            result = 0;
            return false;
        }

        result = left + right;
        return true;
    }

    /// <summary>无异常检查的 64 位无符号乘法。</summary>
    public static bool TryMulUInt64(ulong left, ulong right, out ulong result)
    {
        if (left != 0 && right > ulong.MaxValue / left)
        {
            result = 0;
            return false;
        }

        result = left * right;
        return true;
    }

    /// <summary>无异常检查的 32 位有符号加法。</summary>
    public static bool TryAddInt32(int left, int right, out int result)
    {
        var sum = (long)left + right;
        if (sum is < int.MinValue or > int.MaxValue)
        {
            result = 0;
            return false;
        }

        result = (int)sum;
        return true;
    }

    /// <summary>无异常检查的 32 位有符号减法。</summary>
    public static bool TrySubInt32(int left, int right, out int result)
    {
        var diff = (long)left - right;
        if (diff is < int.MinValue or > int.MaxValue)
        {
            result = 0;
            return false;
        }

        result = (int)diff;
        return true;
    }
}
