using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Analysis;

/// <summary>
/// 数据处理指令寄存器操作数上的移位/扩展修饰（优先读取结构化 <see cref="OperandModifier"/>，
/// 对 ARM64 历史测试数据兜底解析 <c>operand-text</c>）。
/// </summary>
internal static class RegisterOperandModifier
{
    internal enum Kind
    {
        ShiftLeft,
        ShiftRightLogical,
        ShiftRightArithmetic,
        RotateRight,
        SignExtend,
        ZeroExtend
    }

    internal readonly record struct Modifier(Kind Kind, int Amount, int SourceBits);

    /// <summary>这条操作的第二源是不是带修饰的寄存器；<c>lsl #0</c> 不算修饰。优先读结构化 <see cref="SsaOperation.InputModifier"/>，ARM64 旧测试数据兜底读文本。</summary>
    internal static bool Has(SsaOperation operation, TargetAbi? abi = null)
    {
        if (!operation.InputModifier.IsNone)
        {
            return true;
        }

        if (abi is not null && abi.Architecture != TargetArchitecture.Arm64)
        {
            return false;
        }

        if (Text(operation) is not { } text)
        {
            return false;
        }

        return Find(text, out var parsed)
            ? parsed is not { Kind: Kind.ShiftLeft, Amount: 0 }
            : HasUnparsedModifier(text);
    }

    /// <summary>解析修饰；优先从结构化 <see cref="SsaOperation.InputModifier"/> 转换，无修饰时返回 false。</summary>
    internal static bool TryParse(SsaOperation operation, out Modifier modifier, TargetAbi? abi = null)
    {
        if (!operation.InputModifier.IsNone && TryFromStructured(operation.InputModifier, out modifier))
        {
            return true;
        }

        modifier = default;
        if (abi is not null && abi.Architecture != TargetArchitecture.Arm64)
        {
            return false;
        }

        return Text(operation) is { } text && Find(text, out modifier);
    }

    internal static bool Has(MachineOperation operation, TargetAbi? abi = null)
    {
        if (!operation.InputModifier.IsNone)
        {
            return true;
        }

        if (abi is not null && abi.Architecture != TargetArchitecture.Arm64)
        {
            return false;
        }

        if (operation.Attributes.GetValueOrDefault("operand-text") is not { } text)
        {
            return false;
        }

        return Find(text, out var parsed)
            ? parsed is not { Kind: Kind.ShiftLeft, Amount: 0 }
            : HasUnparsedModifier(text);
    }

    internal static bool TryParse(MachineOperation operation, out Modifier modifier, TargetAbi? abi = null)
    {
        if (!operation.InputModifier.IsNone && TryFromStructured(operation.InputModifier, out modifier))
        {
            return true;
        }

        modifier = default;
        if (abi is not null && abi.Architecture != TargetArchitecture.Arm64)
        {
            return false;
        }

        return operation.Attributes.GetValueOrDefault("operand-text") is { } text && Find(text, out modifier);
    }

    private static bool TryFromStructured(OperandModifier structured, out Modifier modifier)
    {
        (Kind Kind, int Bits)? mapped = structured.Kind switch
        {
            OperandShiftKind.Lsl => (Kind.ShiftLeft, 64),
            OperandShiftKind.Lsr => (Kind.ShiftRightLogical, 64),
            OperandShiftKind.Asr => (Kind.ShiftRightArithmetic, 64),
            OperandShiftKind.Ror => (Kind.RotateRight, 64),
            OperandShiftKind.Sxtb => (Kind.SignExtend, 8),
            OperandShiftKind.Sxth => (Kind.SignExtend, 16),
            OperandShiftKind.Sxtw => (Kind.SignExtend, 32),
            OperandShiftKind.Sxtx => (Kind.SignExtend, 64),
            OperandShiftKind.Uxtb => (Kind.ZeroExtend, 8),
            OperandShiftKind.Uxth => (Kind.ZeroExtend, 16),
            OperandShiftKind.Uxtw => (Kind.ZeroExtend, 32),
            OperandShiftKind.Uxtx => (Kind.ZeroExtend, 64),
            _ => null
        };
        if (mapped is not { } found || structured.Amount is < 0 or > 63)
        {
            modifier = default;
            return false;
        }

        modifier = new Modifier(found.Kind, structured.Amount, found.Bits);
        return true;
    }

    /// <summary>按修饰把寄存器值变成参与运算的那个值（宽度 <paramref name="width"/> 内）。</summary>
    internal static ulong Apply(ulong value, Modifier modifier, int width)
    {
        var bits = width is > 0 and < 64 ? width : 64;
        var mask = bits == 64 ? ulong.MaxValue : (1UL << bits) - 1;
        value &= mask;
        switch (modifier.Kind)
        {
            case Kind.ShiftLeft:
                return (value << modifier.Amount) & mask;
            case Kind.ShiftRightLogical:
                return value >> modifier.Amount;
            case Kind.ShiftRightArithmetic:
            {
                var signed = SignExtend(value, bits);
                return unchecked((ulong)(signed >> modifier.Amount)) & mask;
            }
            case Kind.RotateRight:
            {
                var amount = modifier.Amount % bits;
                return amount == 0 ? value : ((value >> amount) | (value << (bits - amount))) & mask;
            }
            case Kind.SignExtend:
            {
                var extended = unchecked((ulong)SignExtend(value, modifier.SourceBits));
                return (extended << modifier.Amount) & mask;
            }
            case Kind.ZeroExtend:
            {
                var source = modifier.SourceBits >= 64 ? value : value & ((1UL << modifier.SourceBits) - 1);
                return (source << modifier.Amount) & mask;
            }
            default:
                return value;
        }
    }

    private static long SignExtend(ulong value, int bits)
    {
        if (bits is <= 0 or >= 64)
        {
            return unchecked((long)value);
        }

        var sign = 1UL << (bits - 1);
        var masked = value & ((1UL << bits) - 1);
        return unchecked((long)((masked ^ sign) - sign));
    }

    private static string? Text(SsaOperation operation) =>
        operation.Attributes?.GetValueOrDefault("operand-text") is { Length: > 0 } text && !text.Contains('[')
            ? text
            : null;

    /// <summary>最后一个逗号分隔段是修饰、前一段是寄存器（不是立即数）时才是寄存器操作数修饰。</summary>
    private static bool Find(string text, out Modifier modifier)
    {
        modifier = default;
        var parts = text.Split(',');
        if (parts.Length < 3)
        {
            return false;
        }

        var last = parts[^1].Trim().ToLowerInvariant();
        if (!IsGeneralRegister(parts[^2].Trim()))
        {
            return false;
        }

        var space = last.IndexOf(' ');
        var name = space < 0 ? last : last[..space];
        var amount = 0;
        if (space >= 0)
        {
            var rest = last[(space + 1)..].Trim();
            if (!rest.StartsWith('#') || !TryNumber(rest[1..], out amount))
            {
                return false;
            }
        }

        (Kind Kind, int Bits)? parsed = name switch
        {
            "lsl" => (Kind.ShiftLeft, 64),
            "lsr" => (Kind.ShiftRightLogical, 64),
            "asr" => (Kind.ShiftRightArithmetic, 64),
            "ror" => (Kind.RotateRight, 64),
            "sxtb" => (Kind.SignExtend, 8),
            "sxth" => (Kind.SignExtend, 16),
            "sxtw" => (Kind.SignExtend, 32),
            "sxtx" => (Kind.SignExtend, 64),
            "uxtb" => (Kind.ZeroExtend, 8),
            "uxth" => (Kind.ZeroExtend, 16),
            "uxtw" => (Kind.ZeroExtend, 32),
            "uxtx" => (Kind.ZeroExtend, 64),
            _ => null
        };
        if (parsed is not { } found || amount is < 0 or > 63)
        {
            return false;
        }

        modifier = new Modifier(found.Kind, amount, found.Bits);
        return true;
    }

    /// <summary>最后一段看着像修饰（lsl/lsr/asr/ror/sxt*/uxt*），却解析不了：照样当作有修饰，调用方不按裸寄存器算。</summary>
    private static bool HasUnparsedModifier(string text)
    {
        var parts = text.Split(',');
        if (parts.Length < 3)
        {
            return false;
        }

        var last = parts[^1].Trim().ToLowerInvariant();
        return IsGeneralRegister(parts[^2].Trim())
            && (last.StartsWith("lsl", StringComparison.Ordinal) || last.StartsWith("lsr", StringComparison.Ordinal)
                || last.StartsWith("asr", StringComparison.Ordinal) || last.StartsWith("ror", StringComparison.Ordinal)
                || last.StartsWith("sxt", StringComparison.Ordinal) || last.StartsWith("uxt", StringComparison.Ordinal))
            && !Find(text, out _);
    }

    /// <summary><c>x0..x30</c> / <c>w0..w30</c> / <c>xzr</c> / <c>wzr</c>；立即数（<c>#…</c>）不是。</summary>
    private static bool IsGeneralRegister(string operand) =>
        operand.Length >= 2
        && operand[0] is 'x' or 'w' or 'X' or 'W'
        && (char.IsDigit(operand[1]) || operand[1..].Equals("zr", StringComparison.OrdinalIgnoreCase));

    private static bool TryNumber(string text, out int value)
    {
        text = text.Trim();
        return text.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            ? int.TryParse(text[2..], System.Globalization.NumberStyles.HexNumber, System.Globalization.CultureInfo.InvariantCulture, out value)
            : int.TryParse(text, System.Globalization.NumberStyles.Integer, System.Globalization.CultureInfo.InvariantCulture, out value);
    }
}
