using System.Collections.Immutable;
using System.Globalization;

namespace Khymics.Decompiler.Disassembly;

internal static class Arm64OperandParser
{
    public static ImmutableArray<Operand> Parse(string operandText)
    {
        if (string.IsNullOrWhiteSpace(operandText))
        {
            return [];
        }

        var result = ImmutableArray.CreateBuilder<Operand>();
        foreach (var token in SplitOperands(operandText))
        {
            result.Add(ParseOperand(token));
        }

        for (var index = 0; index + 1 < result.Count; index++)
        {
            var operand = result[index];
            var next = result[index + 1];
            var isPostIndexImmediate = next.Kind == OperandKind.Immediate;
            var isPostIndexRegister = operand.Memory is { Index: null, Displacement: 0 }
                && next is { Kind: OperandKind.Register, Register.Class: RegisterClass.GeneralPurpose };
            if (operand.Memory is not null
                && !operand.Memory.WriteBack
                && (isPostIndexImmediate || isPostIndexRegister))
            {
                result[index] = operand with
                {
                    Memory = operand.Memory with { PostIndexed = true }
                };
            }
        }

        return result.ToImmutable();
    }

    public static Register? ParseRegister(string text)
    {
        var name = text.Trim().ToLowerInvariant();
        int? elementIndex = null;
        var elementWidth = 0;
        var elementCount = 0;
        var laneSeparator = name.IndexOf('.');
        if (laneSeparator >= 0)
        {
            ParseVectorArrangement(
                name[(laneSeparator + 1)..],
                out elementWidth,
                out elementIndex,
                out elementCount);
            name = name[..laneSeparator];
        }

        if (name is "sp" or "wsp")
        {
            return new Register(name, name == "sp" ? 64 : 32, RegisterClass.StackPointer, 31);
        }

        if (name is "xzr" or "wzr")
        {
            return new Register(name, name == "xzr" ? 64 : 32, RegisterClass.Zero, 31);
        }

        if (name is "fp" or "lr" or "ip0" or "ip1")
        {
            var index = name switch
            {
                "fp" => 29,
                "lr" => 30,
                "ip0" => 16,
                _ => 17
            };
            return new Register(name, 64, RegisterClass.GeneralPurpose, index);
        }

        if (TryIndexed(name, 'x', out var xIndex))
        {
            return new Register(name, 64, RegisterClass.GeneralPurpose, xIndex);
        }

        if (TryIndexed(name, 'w', out var wIndex))
        {
            return new Register(name, 32, RegisterClass.GeneralPurpose, wIndex);
        }

        var vectorWidth = name.Length == 0 ? 0 : name[0] switch
        {
            'q' => 128,
            // AArch64 NEON 排列位宽：.8b / .4h / .2s / .1d 是 64 位向量（指令清零高 64 位 [127:64]），
            // .16b / .8h / .4s / .2d 及带 lane 下标或无排列的 vN 保留 128 位整寄存器宽。
            'v' => elementWidth > 0 && elementCount > 0 ? elementWidth * elementCount : 128,
            'd' => 64,
            's' => 32,
            'h' => 16,
            'b' => 8,
            _ => 0
        };
        if (vectorWidth != 0 && TryIndexed(name, name[0], out var vectorIndex))
        {
            return new Register(
                name,
                vectorWidth,
                RegisterClass.Vector,
                vectorIndex,
                elementIndex,
                elementWidth,
                elementCount);
        }

        if (name == "nzcv")
        {
            return new Register(name, 4, RegisterClass.Flags);
        }

        return null;
    }

    public static ConditionCode ParseCondition(string mnemonic)
    {
        var separator = mnemonic.LastIndexOf('.');
        if (separator < 0 || separator == mnemonic.Length - 1)
        {
            return ConditionCode.None;
        }

        return ParseConditionToken(mnemonic[(separator + 1)..]);
    }

    public static ulong? FindBranchTarget(
        string mnemonic,
        ImmutableArray<Operand> operands)
    {
        var normalized = mnemonic.ToLowerInvariant();
        var hasImmediateTarget = normalized is "b" or "bl" or "cbz" or "cbnz" or "tbz" or "tbnz"
            || normalized.StartsWith("b.", StringComparison.Ordinal)
            || normalized.StartsWith("bc.", StringComparison.Ordinal);
        if (!hasImmediateTarget)
        {
            return null;
        }

        // The bit number of TBZ/TBNZ is also an immediate, but never a target.
        var count = normalized switch { "tbz" or "tbnz" => 3, "cbz" or "cbnz" => 2, _ => 1 };
        if (operands.Length != count)
        {
            return null;
        }
        var target = operands[^1];
        if (target.Immediate is { } immediate)
        {
            return unchecked((ulong)immediate);
        }
        return target.Text is { } text && TryParseImmediate(text, out var value)
            ? unchecked((ulong)value) : null;
    }

    private static Operand ParseOperand(string token)
    {
        var text = token.Trim();
        if (text.StartsWith("[", StringComparison.Ordinal))
        {
            return ParseMemory(text);
        }

        if (text.StartsWith("{", StringComparison.Ordinal)
            && TryParseRegisterList(text, out var registerList))
        {
            return Operand.RegisterListValue(registerList, text);
        }

        var register = ParseRegister(text);
        if (register is not null)
        {
            return new Operand(OperandKind.Register, Register: register, Text: text);
        }

        if (TryParseImmediate(text, out var immediate))
        {
            return Operand.ImmediateValue(immediate, text);
        }

        var condition = ParseConditionToken(text);
        if (condition != ConditionCode.None)
        {
            return Operand.ConditionValue(condition);
        }

        if (TryParseShiftOrExtendModifier(text, out var modifier))
        {
            return new Operand(OperandKind.Other, Text: text) { Modifier = modifier };
        }

        return Operand.Other(text);
    }

    private static bool TryParseRegisterList(string text, out ImmutableArray<Register> registers)
    {
        registers = [];
        var close = text.IndexOf('}');
        if (close <= 1)
        {
            return false;
        }

        int? lane = null;
        var trailing = text[(close + 1)..].Trim();
        if (trailing.Length > 0)
        {
            if (!trailing.StartsWith('[') || !trailing.EndsWith(']')
                || !int.TryParse(trailing[1..^1].Trim(), NumberStyles.None, CultureInfo.InvariantCulture, out var parsedLane)
                || parsedLane < 0)
            {
                return false;
            }

            lane = parsedLane;
        }

        var parsed = Arm64LiftSemantics.ParseVectorRegisterListFromText(text[..(close + 1)]);
        if (parsed.IsDefaultOrEmpty)
        {
            return false;
        }

        registers = lane is { } laneIndex
            ? [.. parsed.Select(reg => reg with { ElementIndex = laneIndex })]
            : parsed;
        return true;
    }

    internal static bool TryParseShiftOrExtendModifier(string text, out Ir.OperandModifier modifier)
    {
        modifier = Ir.OperandModifier.None;
        var trimmed = text.Trim().ToLowerInvariant();
        var space = trimmed.IndexOf(' ');
        var name = space < 0 ? trimmed : trimmed[..space];
        var kind = name switch
        {
            "lsl" => Ir.OperandShiftKind.Lsl,
            "lsr" => Ir.OperandShiftKind.Lsr,
            "asr" => Ir.OperandShiftKind.Asr,
            "ror" => Ir.OperandShiftKind.Ror,
            "msl" => Ir.OperandShiftKind.Msl,
            "sxtb" => Ir.OperandShiftKind.Sxtb,
            "sxth" => Ir.OperandShiftKind.Sxth,
            "sxtw" => Ir.OperandShiftKind.Sxtw,
            "sxtx" => Ir.OperandShiftKind.Sxtx,
            "uxtb" => Ir.OperandShiftKind.Uxtb,
            "uxth" => Ir.OperandShiftKind.Uxth,
            "uxtw" => Ir.OperandShiftKind.Uxtw,
            "uxtx" => Ir.OperandShiftKind.Uxtx,
            _ => Ir.OperandShiftKind.None
        };
        if (kind == Ir.OperandShiftKind.None)
        {
            return false;
        }

        var amount = 0;
        if (space >= 0)
        {
            var rest = trimmed[(space + 1)..].Trim();
            if (!rest.StartsWith('#') || !TryParseImmediate(rest, out var parsed) || parsed is < 0 or > 63)
            {
                return false;
            }

            amount = (int)parsed;
        }
        else if (kind is Ir.OperandShiftKind.Lsl or Ir.OperandShiftKind.Lsr or Ir.OperandShiftKind.Asr or Ir.OperandShiftKind.Ror or Ir.OperandShiftKind.Msl)
        {
            return false;
        }

        modifier = new Ir.OperandModifier(kind, amount);
        return true;
    }

    private static Operand ParseMemory(string text)
    {
        var close = text.LastIndexOf(']');
        if (close < 0)
        {
            return Operand.Other(text);
        }

        var writeBack = text[(close + 1)..].Trim().StartsWith('!');
        var parts = SplitOperands(text[1..close]);
        Register? baseRegister = null;
        Register? indexRegister = null;
        long displacement = 0;
        var shift = 0;
        var extendKind = Ir.OperandShiftKind.None;

        if (parts.Count > 0)
        {
            baseRegister = ParseRegister(parts[0]);
        }

        if (parts.Count > 1)
        {
            indexRegister = ParseRegister(parts[1]);
            if (indexRegister is null)
            {
                TryParseImmediate(parts[1], out displacement);
            }
        }

        if (parts.Count > 2)
        {
            (extendKind, shift) = ParseMemoryModifier(parts[2]);
        }

        return Operand.MemoryValue(
            new MemoryOperand(baseRegister, indexRegister, displacement, shift, writeBack, ExtendKind: extendKind),
            text);
    }

    private static List<string> SplitOperands(string text)
    {
        var result = new List<string>();
        var start = 0;
        var squareDepth = 0;
        var braceDepth = 0;

        for (var index = 0; index < text.Length; index++)
        {
            squareDepth += text[index] switch { '[' => 1, ']' => -1, _ => 0 };
            braceDepth += text[index] switch { '{' => 1, '}' => -1, _ => 0 };
            if (text[index] != ',' || squareDepth != 0 || braceDepth != 0)
            {
                continue;
            }

            result.Add(text[start..index].Trim());
            start = index + 1;
        }

        result.Add(text[start..].Trim());
        return result;
    }

    private static bool TryParseImmediate(string text, out long value)
    {
        var normalized = text.Trim().TrimStart('#', '=');
        var negative = normalized.StartsWith("-", StringComparison.Ordinal);
        var magnitude = negative ? normalized.AsSpan(1) : normalized.AsSpan();

        if (magnitude.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            && ulong.TryParse(
                magnitude[2..],
                NumberStyles.AllowHexSpecifier,
                CultureInfo.InvariantCulture,
                out var unsigned))
        {
            value = negative
                ? unchecked(-(long)unsigned)
                : unchecked((long)unsigned);
            return true;
        }

        // long.MinValue 的绝对值超过 long.MaxValue，十进制符号交给 TryParse 一起处理。
        return long.TryParse(normalized, NumberStyles.Integer, CultureInfo.InvariantCulture, out value);
    }

    private static (Ir.OperandShiftKind Kind, int Shift) ParseMemoryModifier(string text)
    {
        var trimmed = text.Trim().ToLowerInvariant();
        var space = trimmed.IndexOf(' ');
        var name = space < 0 ? trimmed : trimmed[..space];
        var kind = name switch
        {
            "lsl" => Ir.OperandShiftKind.Lsl,
            "lsr" => Ir.OperandShiftKind.Lsr,
            "asr" => Ir.OperandShiftKind.Asr,
            "ror" => Ir.OperandShiftKind.Ror,
            "sxtb" => Ir.OperandShiftKind.Sxtb,
            "sxth" => Ir.OperandShiftKind.Sxth,
            "sxtw" => Ir.OperandShiftKind.Sxtw,
            "sxtx" => Ir.OperandShiftKind.Sxtx,
            "uxtb" => Ir.OperandShiftKind.Uxtb,
            "uxth" => Ir.OperandShiftKind.Uxth,
            "uxtw" => Ir.OperandShiftKind.Uxtw,
            "uxtx" => Ir.OperandShiftKind.Uxtx,
            _ => Ir.OperandShiftKind.None
        };
        var separator = trimmed.IndexOf('#');
        var shift = separator >= 0 && TryParseImmediate(trimmed[separator..], out var value)
            ? checked((int)value)
            : 0;
        return (kind, shift);
    }

    private static ConditionCode ParseConditionToken(string text) =>
        text.Trim().ToLowerInvariant() switch
        {
            "eq" => ConditionCode.Eq,
            "ne" => ConditionCode.Ne,
            "cs" or "hs" => ConditionCode.Cs,
            "cc" or "lo" => ConditionCode.Cc,
            "mi" => ConditionCode.Mi,
            "pl" => ConditionCode.Pl,
            "vs" => ConditionCode.Vs,
            "vc" => ConditionCode.Vc,
            "hi" => ConditionCode.Hi,
            "ls" => ConditionCode.Ls,
            "ge" => ConditionCode.Ge,
            "lt" => ConditionCode.Lt,
            "gt" => ConditionCode.Gt,
            "le" => ConditionCode.Le,
            "al" => ConditionCode.Al,
            "nv" => ConditionCode.Nv,
            _ => ConditionCode.None
        };

    private static bool TryIndexed(string name, char prefix, out int index)
    {
        index = -1;
        return name.Length > 1
            && name[0] == prefix
            && int.TryParse(
                name.AsSpan(1),
                NumberStyles.None,
                CultureInfo.InvariantCulture,
                out index)
            && index is >= 0 and <= 31;
    }

    /// <summary>
    /// ARM64 SIMD 排布：<c>2s</c> 是整段寄存器（两个 32 位 lane），<c>s[1]</c>
    /// 是第 1 个 32 位 lane。CanonicalName 仍是 <c>vN</c>，lane / 个数只挂在
    /// 额外字段上，不拆 16 寄存器模型。
    /// </summary>
    private static void ParseVectorArrangement(
        string suffix,
        out int elementWidth,
        out int? elementIndex,
        out int elementCount)
    {
        elementWidth = 0;
        elementIndex = null;
        elementCount = 0;
        if (string.IsNullOrEmpty(suffix))
        {
            return;
        }

        var sizePart = suffix;
        var open = suffix.IndexOf('[');
        if (open >= 0)
        {
            var close = suffix.IndexOf(']', open + 1);
            if (close > open + 1
                && int.TryParse(
                    suffix.AsSpan(open + 1, close - open - 1),
                    NumberStyles.None,
                    CultureInfo.InvariantCulture,
                    out var lane))
            {
                elementIndex = lane;
            }

            sizePart = suffix[..open];
        }

        if (sizePart.Length == 0)
        {
            return;
        }

        elementWidth = sizePart[^1] switch
        {
            'b' => 8,
            'h' => 16,
            's' => 32,
            'd' => 64,
            _ => 0
        };
        if (elementWidth == 0 || sizePart.Length == 1)
        {
            return;
        }

        if (int.TryParse(
                sizePart.AsSpan(0, sizePart.Length - 1),
                NumberStyles.None,
                CultureInfo.InvariantCulture,
                out var count)
            && count > 0)
        {
            elementCount = count;
        }
    }
}
