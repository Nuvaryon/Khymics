using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 把字面量改写成使用点要的那个类型。
///
/// 寄存器里的立即数一律按 64 位取出来，于是 <c>i + 1</c> 会写成 <c>(int)(i + 1L)</c>：右边是
/// <c>long</c>，加出来的也是 <c>long</c>，赋回 <c>int</c> 局部又得补一次转换。源码里那三样
/// 东西都不存在。同一个 <c>1</c> 若照左边的类型写成 <c>int</c>，整条式子就回到
/// <c>i + 1</c>——既少了噪声，也不再需要那次转换。
///
/// 只在值能原样表示时改写：<c>0x80000000</c> 写不成 <c>int</c>，那种保持原样，宁可留着
/// 转换也不改变值。
/// </summary>
internal static class CSharpLiteralTyping
{
    /// <summary>
    /// 按目标类型重写这个字面量；表示不了、或本来就是这个类型时返回 <c>null</c>。
    /// </summary>
    public static SemanticExpression.Constant? Retype(
        SemanticExpression.Constant constant,
        TypeConstraint target,
        IEnumMemberNamer? enums = null)
    {
        var to = CSharpTypeRenderer.RenderName(target);
        if (to == CSharpTypeRenderer.RenderName(constant.Type)
            && !(to == "float" && constant.Value is not float and not double)
            && target is not TypeConstraint.Enum
            && !IsNamedEnum(target, enums))
        {
            return null;
        }

        if (to == "float"
            && constant.Value is not float
            && ConstantPoolFolding.TryRecoverFloat32(constant.Value) is { } recovered)
        {
            return constant with
            {
                Value = recovered,
                Type = target,
                Evidence = constant.Evidence.Union(target.Evidence)
            };
        }

        // 整数接到枚举形参/字段上：改写定型，发射器才能写成成员名而不是裸 80。
        if (IsEnumTarget(target, enums)
            && EnumMemberNamer.Bits(constant.Value) is { } bits)
        {
            return constant with
            {
                Value = bits,
                Type = AsEnum(target, enums),
                Evidence = constant.Evidence.Union(target.Evidence)
            };
        }

        // 目标是 bool 时，整数字面量就是那个真值。il2cpp 的 bool 是 0/1 字节，一般的整数
        // 到 bool 要写成 `x != 0`，但字面量不必绕这一步——源码里写的是 `false`，
        // 而不是 `0 != 0`。
        if (to == "bool")
        {
            return Truth(constant.Value) is { } truth
                ? constant with
                {
                    Value = truth,
                    Type = target,
                    Evidence = constant.Evidence.Union(target.Evidence)
                }
                : null;
        }

        if (!CSharpCoercion.IsNumericName(to))
        {
            return null;
        }

        // il2cpp 的 bool 是 0 / 1 字节：bool 字面量写进数值目标就是 1 / 0（捕获进 lambda 的标志被定成 int 时，
        // 体里的 `flag = true` 以前写成 `flag = true ? 1 : 0`）。
        // 32 位枚举常量（如 ICF 合并的 `ValueTuple<PseudoStates, bool>..ctor` 遗留的 0xFFFFFFFFUL）落进 int 目标时，
        // 按 32 位补码还原符号值（-1），避免发射成不可访问的 `(int)(PseudoStates)(-1)`。
        var normalized = constant.Value is bool bit
            ? (bit ? 1L : 0L)
            : to == "int"
                && (constant.Type is TypeConstraint.Enum { Underlying.Width: <= 32 }
                    || IsNamedEnum(constant.Type, enums)
                        && (Key(constant.Type) is not { } enumKey || enums?.Underlying(enumKey) is not { Width: > 32 }))
                && EnumMemberNamer.Bits(constant.Value) is { } enumBits
                && enumBits <= uint.MaxValue
                ? (long)unchecked((int)(uint)enumBits)
                : constant.Value;
        if (Converted(normalized, to) is not { } value)
        {
            return null;
        }

        return constant with
        {
            Value = value,
            Type = target,
            Evidence = constant.Evidence.Union(target.Evidence)
        };
    }

    /// <summary>整数字面量的真值；不是整数（也就是说不知道真值）时返回 <c>null</c>。</summary>
    private static bool? Truth(object? value) => value switch
    {
        bool truth => truth,
        ulong number => number != 0,
        byte or sbyte or short or ushort or int or uint or long =>
            Convert.ToInt64(value, System.Globalization.CultureInfo.InvariantCulture) != 0,
        _ => null
    };

    /// <summary>
    /// 这个字面量在目标类型里的值。整数之间要求落在目标范围内，整数到浮点要求尾数放得下
    /// ——转换必须是恒等的，否则改写就是在悄悄改值。
    /// </summary>
    private static object? Converted(object? value, string target)
    {
        if (value is null || value is bool or string or char)
        {
            return null;
        }

        if (value is float or double)
        {
            if (target == "float"
                && ConstantPoolFolding.TryRecoverFloat32(value) is { } recovered)
            {
                return recovered;
            }

            var real = Convert.ToDouble(value, System.Globalization.CultureInfo.InvariantCulture);
            if (double.IsFinite(real) && real == Math.Truncate(real))
            {
                return target switch
                {
                    "double" => real,
                    "float" when (float)real == real => (float)real,
                    "sbyte" when real is >= sbyte.MinValue and <= sbyte.MaxValue => (sbyte)real,
                    "byte" when real is >= byte.MinValue and <= byte.MaxValue => (byte)real,
                    "short" when real is >= short.MinValue and <= short.MaxValue => (short)real,
                    "ushort" when real is >= ushort.MinValue and <= ushort.MaxValue => (ushort)real,
                    "char" when real is >= char.MinValue and <= char.MaxValue => (char)real,
                    "int" when real is >= int.MinValue and <= int.MaxValue => (int)real,
                    "uint" when real is >= uint.MinValue and <= uint.MaxValue => (uint)real,
                    "long" when real is >= -9223372036854775808.0 and < 9223372036854775808.0 => (long)real,
                    "ulong" when real is >= 0.0 and < 18446744073709551616.0 => (ulong)real,
                    _ => null
                };
            }

            return target switch
            {
                "double" => real,
                "float" when (float)real == real => (float)real,
                _ => null
            };
        }

        if (value is decimal dec)
        {
            return target switch
            {
                "decimal" => dec,
                "double" when (decimal)(double)dec == dec => (double)dec,
                "float" when (decimal)(float)dec == dec => (float)dec,
                _ when dec == decimal.Truncate(dec) && dec is >= long.MinValue and <= long.MaxValue => Signed((long)dec, target),
                _ when dec == decimal.Truncate(dec) && dec is >= 0 and <= ulong.MaxValue && target is "ulong" or "nuint" => (ulong)dec,
                _ => null
            };
        }

        // 无符号 64 位要单独走：它的高半在 long 里是负数，按 long 判范围会把 2^63 以上的
        // 值判成"放不下 ulong"。
        if (value is ulong or nuint)
        {
            var unsigned = value is nuint nativeUnsigned ? (ulong)nativeUnsigned : (ulong)value;
            return target switch
            {
                "ulong" or "nuint" => unsigned,
                "long" or "nint" when unsigned <= long.MaxValue => (long)unsigned,
                "decimal" => (decimal)unsigned,
                _ when unsigned <= long.MaxValue => Signed((long)unsigned, target),
                _ => null
            };
        }

        if (value is nint nativeSigned)
        {
            return Signed(nativeSigned, target);
        }

        if (SafeNumerics.TryAsExactInt64(value, out var exactSigned))
        {
            return Signed(exactSigned, target);
        }

        return null;
    }

    private static object? Signed(long value, string target) => target switch
    {
        "sbyte" when value is >= sbyte.MinValue and <= sbyte.MaxValue => (sbyte)value,
        "byte" when value is >= byte.MinValue and <= byte.MaxValue => (byte)value,
        "short" when value is >= short.MinValue and <= short.MaxValue => (short)value,
        "ushort" when value is >= ushort.MinValue and <= ushort.MaxValue => (ushort)value,
        "char" when value is >= char.MinValue and <= char.MaxValue => (char)value,
        "int" when value is >= int.MinValue and <= int.MaxValue => (int)value,
        "uint" when value is >= uint.MinValue and <= uint.MaxValue => (uint)value,
        "long" or "nint" => value,
        "ulong" or "nuint" when value >= 0 => (ulong)value,
        "decimal" => (decimal)value,
        // 2^24 / 2^53 以内的整数在浮点里是精确的；超出去写成字面量就已经不是原来的值了。
        "float" when value is >= -(1L << 24) and <= 1L << 24 => (float)value,
        // 更大的整数赋给 float 字段时，更常见的是「位型就是这个浮点」：il2cpp 把
        // 0.15f 的 IEEE 位当成立即数搬进寄存器，再按 float 存。但 2 的精确幂（如 1 << 30 = 0x40000000 恰为 2f、
        // int.MinValue = 0x80000000 恰为 -0f）是整数位掩码/尺寸，绝不可劫持成浮点字面量！
        "float" when value is >= int.MinValue and <= int.MaxValue
            && (unchecked((uint)value) & (unchecked((uint)value) - 1)) != 0
            && ConstantPoolFolding.TryNiceFloat(unchecked((uint)value)) is { } bits => bits,
        "double" when value is >= -(1L << 53) and <= 1L << 53 => (double)value,
        _ => null
    };

    /// <summary>
    /// 已经由另一侧（或存储）定成 <c>long</c> 的上下文里的整数字面量：值放得进 <c>int</c> 时按 <c>int</c> 字面量写。
    /// C# 的常量隐式转换（ECMA-334 §10.2.11）会把它转成 long，值、运算的结果类型都不变：<c>long num = 0;</c>、
    /// <c>num + 1</c>、<c>num != 1</c>、<c>num += 12</c>，源码就是这么写的；<c>0L</c> / <c>12L</c> 只是立即数从 64 位寄存器里取出来的痕迹。
    /// 只用在上下文的类型确定是 long 的地方（不用在实参位：那里字面量的类型参与重载决议）。
    /// </summary>
    public static SemanticExpression.Constant? InLongContext(SemanticExpression.Constant constant) =>
        constant.Type is TypeConstraint.Integer { Width: 64 or 32, IsCharacter: false } integer
        && (integer.Width == 64 || integer.Signedness == Signedness.Unsigned)
        && constant.Value is not (null or bool or char or float or double or string)
        && SemanticConstants.TryInt64(constant, out var value)
        && value is <= int.MaxValue
        && (value >= 0 || integer.Width == 64 && integer.Signedness != Signedness.Unsigned && value >= int.MinValue)
            ? constant with
            {
                Value = (int)value,
                Type = new TypeConstraint.Integer(32, Signedness.Signed, constant.Type.Evidence)
            }
            : null;

    internal static bool IsEnumTarget(TypeConstraint target, IEnumMemberNamer? enums) =>
        target is TypeConstraint.Enum || IsNamedEnum(target, enums);

    private static bool IsNamedEnum(TypeConstraint target, IEnumMemberNamer? enums) =>
        Key(target) is { } key && enums?.IsEnum(key) == true;

    private static TypeKey? Key(TypeConstraint target) => target switch
    {
        TypeConstraint.Enum enumeration => enumeration.Type,
        TypeConstraint.ManagedValue managed => managed.Type,
        TypeConstraint.ManagedReference reference => reference.Type,
        _ => null
    };

    private static TypeConstraint AsEnum(TypeConstraint target, IEnumMemberNamer? enums)
    {
        if (target is TypeConstraint.Enum existing)
        {
            return existing;
        }

        if (Key(target) is not { } key)
        {
            return target;
        }

        var (width, signed) = enums?.Underlying(key) ?? (32, true);
        return new TypeConstraint.Enum(
            key,
            new TypeConstraint.Integer(width, signed ? Signedness.Signed : Signedness.Unsigned, target.Evidence),
            target.Evidence);
    }
}
