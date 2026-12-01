using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Dynamic;

internal readonly record struct EvaluatedValue(
    ulong Bits,
    int Width,
    string Expression)
{
    public static bool IsSupportedWidth(int width) => width is > 0 and <= 64;

    public static EvaluatedValue Create(ulong bits, int width, string expression) =>
        new(bits & Mask(width), width, expression);

    public static ulong Mask(int width) =>
        width switch
        {
            <= 0 or > 64 => throw new ArgumentOutOfRangeException(nameof(width)),
            64 => ulong.MaxValue,
            _ => (1UL << width) - 1
        };

    public long SignedValue
    {
        get
        {
            if (Width == 64)
            {
                return unchecked((long)Bits);
            }

            var sign = 1UL << (Width - 1);
            return unchecked((long)((Bits ^ sign) - sign));
        }
    }
}

internal static class MachineValueEvaluator
{
    public static bool TryConditionCode(string condition, ulong nzcv, out bool taken)
    {
        var negative = (nzcv & 8) != 0;
        var zero = (nzcv & 4) != 0;
        var carry = (nzcv & 2) != 0;
        var overflow = (nzcv & 1) != 0;
        var normalized = condition.ToLowerInvariant();
        taken = normalized switch
        {
            "eq" => zero,
            "ne" => !zero,
            "cs" or "hs" => carry,
            "cc" or "lo" => !carry,
            "mi" => negative,
            "pl" => !negative,
            "vs" => overflow,
            "vc" => !overflow,
            "hi" => carry && !zero,
            "ls" => !carry || zero,
            "ge" => negative == overflow,
            "lt" => negative != overflow,
            "gt" => !zero && negative == overflow,
            "le" => zero || negative != overflow,
            "al" => true,
            "nv" => false,
            _ => false
        };
        return normalized is "eq" or "ne" or "cs" or "hs"
            or "cc" or "lo" or "mi" or "pl" or "vs" or "vc" or "hi" or "ls"
            or "ge" or "lt" or "gt" or "le" or "al" or "nv";
    }

    public static bool TryEvaluate(
        MachineOperation operation,
        IReadOnlyList<EvaluatedValue> inputs,
        int outputWidth,
        out EvaluatedValue result)
    {
        result = default;
        if (!EvaluatedValue.IsSupportedWidth(outputWidth)
            || inputs.Any(input => !EvaluatedValue.IsSupportedWidth(input.Width)))
        {
            return false;
        }

        if (!TryApplyInputModifiers(operation, inputs, out var effectiveInputs))
        {
            return false;
        }

        inputs = effectiveInputs;
        var mnemonic = operation.Attributes.GetValueOrDefault("mnemonic", string.Empty);

        if (operation.Opcode == MachineOpcode.Copy && inputs.Count >= 1)
        {
            result = EvaluatedValue.Create(inputs[0].Bits, outputWidth, inputs[0].Expression);
            return true;
        }

        if (operation.Opcode is MachineOpcode.Add or MachineOpcode.Address)
        {
            return Binary(inputs, outputWidth, "+", (left, right) => left + right, out result);
        }

        if (operation.Opcode == MachineOpcode.Subtract)
        {
            if (mnemonic is "msub" or "smsubl" or "umsubl")
            {
                if (inputs.Count < 3)
                {
                    return false;
                }

                var product = mnemonic switch
                {
                    "smsubl" => unchecked((ulong)(inputs[0].SignedValue * inputs[1].SignedValue)),
                    "umsubl" => (inputs[0].Bits & 0xFFFF_FFFFUL) * (inputs[1].Bits & 0xFFFF_FFFFUL),
                    _ => inputs[0].Bits * inputs[1].Bits
                };
                result = EvaluatedValue.Create(
                    unchecked(inputs[2].Bits - product),
                    outputWidth,
                    $"({inputs[2].Expression}-({inputs[0].Expression}*{inputs[1].Expression}))");
                return true;
            }

            if (mnemonic is "mneg" or "smnegl" or "umnegl")
            {
                if (inputs.Count < 2)
                {
                    return false;
                }

                var product = mnemonic switch
                {
                    "smnegl" => unchecked((ulong)(inputs[0].SignedValue * inputs[1].SignedValue)),
                    "umnegl" => (inputs[0].Bits & 0xFFFF_FFFFUL) * (inputs[1].Bits & 0xFFFF_FFFFUL),
                    _ => inputs[0].Bits * inputs[1].Bits
                };
                result = EvaluatedValue.Create(
                    unchecked(0UL - product),
                    outputWidth,
                    $"(-({inputs[0].Expression}*{inputs[1].Expression}))");
                return true;
            }

            return Binary(inputs, outputWidth, "-", (left, right) => left - right, out result);
        }

        if (operation.Opcode == MachineOpcode.Multiply)
        {
            if (mnemonic is "madd" or "smaddl" or "umaddl")
            {
                if (inputs.Count < 3)
                {
                    return false;
                }

                var product = mnemonic switch
                {
                    "smaddl" => unchecked((ulong)(inputs[0].SignedValue * inputs[1].SignedValue)),
                    "umaddl" => (inputs[0].Bits & 0xFFFF_FFFFUL) * (inputs[1].Bits & 0xFFFF_FFFFUL),
                    _ => inputs[0].Bits * inputs[1].Bits
                };
                result = EvaluatedValue.Create(
                    unchecked(inputs[2].Bits + product),
                    outputWidth,
                    $"({inputs[2].Expression}+({inputs[0].Expression}*{inputs[1].Expression}))");
                return true;
            }

            if (mnemonic is "smull" or "umull")
            {
                if (inputs.Count < 2)
                {
                    return false;
                }

                var product = mnemonic == "smull"
                    ? unchecked((ulong)(inputs[0].SignedValue * inputs[1].SignedValue))
                    : (inputs[0].Bits & 0xFFFF_FFFFUL) * (inputs[1].Bits & 0xFFFF_FFFFUL);
                result = EvaluatedValue.Create(
                    product,
                    outputWidth,
                    $"({inputs[0].Expression}*{inputs[1].Expression})");
                return true;
            }

            return Binary(inputs, outputWidth, "*", (left, right) => left * right, out result);
        }

        if (operation.Opcode == MachineOpcode.FloatNegate)
        {
            if (inputs.Count < 1 || outputWidth is not (16 or 32 or 64))
            {
                return false;
            }

            var signBit = 1UL << (outputWidth - 1);
            result = EvaluatedValue.Create(
                inputs[0].Bits ^ signBit,
                outputWidth,
                $"fneg({inputs[0].Expression})");
            return true;
        }

        if (operation.Opcode == MachineOpcode.And)
        {
            return Logical(
                operation,
                inputs,
                outputWidth,
                "&",
                (left, right) => left & right,
                out result);
        }

        if (operation.Opcode == MachineOpcode.Or)
        {
            return Logical(
                operation,
                inputs,
                outputWidth,
                "|",
                (left, right) => left | right,
                out result);
        }

        if (operation.Opcode == MachineOpcode.Xor)
        {
            return Logical(
                operation,
                inputs,
                outputWidth,
                "^",
                (left, right) => left ^ right,
                out result);
        }

        if (operation.Opcode is MachineOpcode.SignedDivide or MachineOpcode.UnsignedDivide)
        {
            if (inputs.Count < 2)
            {
                return false;
            }

            var signedLeft = inputs[0].SignedValue;
            var signedRight = inputs[1].SignedValue;
            var value = operation.Opcode == MachineOpcode.SignedDivide
                ? signedRight == 0
                    ? 0UL
                    : signedLeft == long.MinValue && signedRight == -1
                        ? unchecked((ulong)long.MinValue)
                        : unchecked((ulong)(signedLeft / signedRight))
                : inputs[1].Bits == 0
                    ? 0UL
                    : inputs[0].Bits / inputs[1].Bits;
            result = EvaluatedValue.Create(
                value,
                outputWidth,
                $"({inputs[0].Expression}/{inputs[1].Expression})");
            return true;
        }

        if (operation.Opcode is MachineOpcode.ShiftLeft
            or MachineOpcode.LogicalShiftRight
            or MachineOpcode.ArithmeticShiftRight)
        {
            return Shift(operation.Opcode, inputs, outputWidth, out result);
        }

        if (operation.Opcode is MachineOpcode.SignExtend
            or MachineOpcode.ZeroExtend
            or MachineOpcode.Truncate
            or MachineOpcode.BitCast)
        {
            if (inputs.Count < 1)
            {
                return false;
            }

            var sourceWidth = mnemonic switch
            {
                "sxtb" or "uxtb" => 8,
                "sxth" or "uxth" => 16,
                "sxtw" or "uxtw" => 32,
                _ => inputs[0].Width
            };
            ulong bits;
            if (operation.Opcode == MachineOpcode.SignExtend)
            {
                var sourceMask = EvaluatedValue.Mask(sourceWidth);
                var raw = inputs[0].Bits & sourceMask;
                if (sourceWidth == 64)
                {
                    bits = raw;
                }
                else
                {
                    var sign = 1UL << (sourceWidth - 1);
                    bits = unchecked((ulong)((raw ^ sign) - sign));
                }
            }
            else if (operation.Opcode == MachineOpcode.ZeroExtend)
            {
                bits = inputs[0].Bits & EvaluatedValue.Mask(sourceWidth);
            }
            else
            {
                bits = inputs[0].Bits;
            }

            var name = operation.Opcode.ToString().ToLowerInvariant();
            result = EvaluatedValue.Create(
                bits,
                outputWidth,
                $"{name}{outputWidth}({inputs[0].Expression})");
            return true;
        }

        if (operation.Opcode == MachineOpcode.Piece && inputs.Count >= 2)
        {
            if (string.Equals(
                    operation.Attributes.GetValueOrDefault("vector-insert"),
                    "true",
                    StringComparison.OrdinalIgnoreCase))
            {
                return false;
            }

            if (string.Equals(
                    operation.Attributes.GetValueOrDefault("preserve-other-bits"),
                    "true",
                    StringComparison.OrdinalIgnoreCase)
                && int.TryParse(
                    operation.Attributes.GetValueOrDefault("insert-offset"),
                    out var offset)
                && offset >= 0)
            {
                var insertWidth = int.TryParse(
                    operation.Attributes.GetValueOrDefault("insert-width"),
                    out var parsedWidth)
                    ? parsedWidth
                    : 16;
                if (insertWidth <= 0 || insertWidth > 64 || offset + insertWidth > 64)
                {
                    return false;
                }

                var mask = insertWidth >= 64
                    ? ulong.MaxValue
                    : ((1UL << insertWidth) - 1) << offset;
                result = EvaluatedValue.Create(
                    (inputs[0].Bits & ~mask) | (inputs[1].Bits & mask),
                    outputWidth,
                    $"movk({inputs[0].Expression},{inputs[1].Expression})");
                return true;
            }

            if (inputs[1].Width >= 64 || inputs[0].Width + inputs[1].Width > 64)
            {
                return false;
            }

            result = EvaluatedValue.Create(
                (inputs[0].Bits << inputs[1].Width) | inputs[1].Bits,
                outputWidth,
                $"piece({inputs[0].Expression},{inputs[1].Expression})");
            return true;
        }

        if (operation.Opcode == MachineOpcode.Subpiece && inputs.Count >= 2)
        {
            if (inputs[1].Bits >= 8)
            {
                return false;
            }

            var shift = (int)inputs[1].Bits * 8;
            result = EvaluatedValue.Create(
                inputs[0].Bits >> shift,
                outputWidth,
                $"subpiece({inputs[0].Expression},{inputs[1].Bits})");
            return true;
        }

        if (operation.Opcode == MachineOpcode.Compare)
        {
            return Compare(operation, inputs, out result);
        }

        if (operation.Opcode == MachineOpcode.Select && inputs.Count >= 3)
        {
            bool holds;
            if (operation.Attributes.TryGetValue("condition", out var condition)
                && !string.IsNullOrWhiteSpace(condition))
            {
                if (!TryConditionCode(condition, inputs[0].Bits, out holds))
                {
                    return false;
                }
            }
            else
            {
                holds = inputs[0].Bits != 0;
            }

            var selected = holds ? inputs[1] : inputs[2];
            var bits = selected.Bits;
            var transformKey = holds ? "true-transform" : "false-transform";
            if (operation.Attributes.TryGetValue(transformKey, out var transform))
            {
                bits = transform switch
                {
                    "inc" or "increment" => unchecked(bits + 1UL),
                    "inv" or "invert" => ~bits,
                    "neg" or "negate" => unchecked(0UL - bits),
                    _ => bits
                };
            }

            result = EvaluatedValue.Create(
                bits,
                outputWidth,
                $"select({inputs[0].Expression},{inputs[1].Expression},{inputs[2].Expression})");
            return true;
        }

        return false;
    }

    public static bool TryEvaluateFlags(
        MachineOperation operation,
        IReadOnlyList<EvaluatedValue> inputs,
        out EvaluatedValue result)
    {
        result = default;
        if (inputs.Any(input => !EvaluatedValue.IsSupportedWidth(input.Width)))
        {
            return false;
        }

        if (!TryApplyInputModifiers(operation, inputs, out var effectiveInputs))
        {
            return false;
        }

        inputs = effectiveInputs;
        var comparison = operation.Opcode switch
        {
            MachineOpcode.Add => "add",
            MachineOpcode.Subtract => "subtract",
            MachineOpcode.And => "and",
            _ => operation.Attributes.GetValueOrDefault(
                "comparison-operation",
                "subtract")
        };
        if (operation.Attributes.GetValueOrDefault("invert-rhs", "false") == "true"
            && inputs.Count >= 2)
        {
            var adjusted = inputs.ToArray();
            adjusted[1] = EvaluatedValue.Create(
                ~inputs[1].Bits,
                inputs[1].Width,
                $"~{inputs[1].Expression}");
            return ComputeFlags(adjusted, comparison, out result);
        }

        return ComputeFlags(inputs, comparison, out result);
    }

    private static bool Binary(
        IReadOnlyList<EvaluatedValue> inputs,
        int width,
        string symbol,
        Func<ulong, ulong, ulong> operation,
        out EvaluatedValue result)
    {
        result = default;
        if (inputs.Count < 2)
        {
            return false;
        }

        result = EvaluatedValue.Create(
            operation(inputs[0].Bits, inputs[1].Bits),
            width,
            $"({inputs[0].Expression}{symbol}{inputs[1].Expression})");
        return true;
    }

    private static bool Logical(
        MachineOperation machine,
        IReadOnlyList<EvaluatedValue> inputs,
        int width,
        string symbol,
        Func<ulong, ulong, ulong> operation,
        out EvaluatedValue result)
    {
        result = default;
        if (inputs.Count < 2)
        {
            return false;
        }

        var right = machine.Attributes.GetValueOrDefault("invert-rhs", "false") == "true"
            ? (~inputs[1].Bits) & EvaluatedValue.Mask(inputs[1].Width)
            : inputs[1].Bits;
        var rightExpression = machine.Attributes.GetValueOrDefault("invert-rhs", "false") == "true"
            ? $"~{inputs[1].Expression}"
            : inputs[1].Expression;
        result = EvaluatedValue.Create(
            operation(inputs[0].Bits, right),
            width,
            $"({inputs[0].Expression}{symbol}{rightExpression})");
        return true;
    }

    private static bool Shift(
        MachineOpcode opcode,
        IReadOnlyList<EvaluatedValue> inputs,
        int width,
        out EvaluatedValue result)
    {
        result = default;
        if (inputs.Count < 2)
        {
            return false;
        }

        var amount = (int)(inputs[1].Bits % (ulong)inputs[0].Width);
        var value = opcode switch
        {
            MachineOpcode.ShiftLeft => inputs[0].Bits << amount,
            MachineOpcode.LogicalShiftRight => inputs[0].Bits >> amount,
            _ => unchecked((ulong)(inputs[0].SignedValue >> amount))
        };
        var symbol = opcode == MachineOpcode.ShiftLeft ? "<<" : ">>";
        result = EvaluatedValue.Create(
            value,
            width,
            $"({inputs[0].Expression}{symbol}{inputs[1].Expression})");
        return true;
    }

    private static bool Compare(
        MachineOperation operation,
        IReadOnlyList<EvaluatedValue> inputs,
        out EvaluatedValue result)
    {
        result = default;
        var comparison = operation.Attributes.GetValueOrDefault(
            "comparison-operation",
            "subtract");
        if (operation.Attributes.TryGetValue("nzcv-immediate", out var nzcvText)
            && ulong.TryParse(nzcvText, System.Globalization.NumberStyles.Integer, System.Globalization.CultureInfo.InvariantCulture, out var nzcvImmediate))
        {
            if (inputs.Count < 3
                || !operation.Attributes.TryGetValue("condition", out var condition)
                || !TryConditionCode(condition, inputs[0].Bits, out var holds))
            {
                return false;
            }

            if (!holds)
            {
                result = EvaluatedValue.Create(
                    nzcvImmediate & 0xFUL,
                    4,
                    $"ccmp_imm({condition},0x{nzcvImmediate & 0xFUL:x})");
                return true;
            }

            return ComputeFlags([inputs[1], inputs[2]], comparison, out result);
        }

        return ComputeFlags(inputs, comparison, out result);
    }

    private static bool ComputeFlags(
        IReadOnlyList<EvaluatedValue> inputs,
        string comparison,
        out EvaluatedValue result)
    {
        result = default;
        if (inputs.Count < 2)
        {
            return false;
        }

        var width = inputs[0].Width;
        var mask = EvaluatedValue.Mask(width);
        var left = inputs[0].Bits & mask;
        var right = inputs[1].Bits & mask;
        ulong arithmetic;
        bool carry;
        bool overflow;
        if (comparison == "add")
        {
            arithmetic = (left + right) & mask;
            carry = width == 64 ? arithmetic < left : left + right > mask;
            var sign = 1UL << (width - 1);
            overflow = ((~(left ^ right) & (left ^ arithmetic) & sign) != 0);
        }
        else if (comparison == "and")
        {
            arithmetic = left & right;
            carry = false;
            overflow = false;
        }
        else
        {
            arithmetic = (left - right) & mask;
            carry = left >= right;
            var sign = 1UL << (width - 1);
            overflow = (((left ^ right) & (left ^ arithmetic) & sign) != 0);
        }

        var negative = (arithmetic & (1UL << (width - 1))) != 0;
        var zero = arithmetic == 0;
        var nzcv = (negative ? 8UL : 0)
            | (zero ? 4UL : 0)
            | (carry ? 2UL : 0)
            | (overflow ? 1UL : 0);
        result = EvaluatedValue.Create(
            nzcv,
            4,
            $"nzcv({comparison},{inputs[0].Expression},{inputs[1].Expression})");
        return true;
    }

    private static bool TryApplyInputModifiers(
        MachineOperation operation,
        IReadOnlyList<EvaluatedValue> inputs,
        out IReadOnlyList<EvaluatedValue> effective)
    {
        effective = inputs;
        var modifier = operation.InputModifier;
        if (!modifier.IsNone)
        {
            if (inputs.Count < 2 || !TryApplyModifier(inputs[1], modifier, out var modifiedSecond))
            {
                return false;
            }

            var adjusted = inputs.ToArray();
            adjusted[1] = modifiedSecond;
            effective = adjusted;
            return true;
        }

        return !HasUnmodeledModifier(operation);
    }

    private static bool TryApplyModifier(
        EvaluatedValue input,
        OperandModifier modifier,
        out EvaluatedValue output)
    {
        output = input;
        var amount = modifier.Amount;
        if (amount < 0 || amount >= 64)
        {
            return false;
        }

        var width = input.Width;
        ulong bits;
        switch (modifier.Kind)
        {
            case OperandShiftKind.None:
                return true;
            case OperandShiftKind.Lsl:
                bits = input.Bits << amount;
                break;
            case OperandShiftKind.Lsr:
                bits = input.Bits >> amount;
                break;
            case OperandShiftKind.Asr:
                bits = unchecked((ulong)(input.SignedValue >> amount));
                break;
            case OperandShiftKind.Ror:
                var rot = amount % width;
                bits = rot == 0
                    ? input.Bits
                    : (input.Bits >> rot) | (input.Bits << (width - rot));
                break;
            case OperandShiftKind.Uxtb:
                bits = (input.Bits & 0xFFUL) << amount;
                break;
            case OperandShiftKind.Uxth:
                bits = (input.Bits & 0xFFFFUL) << amount;
                break;
            case OperandShiftKind.Uxtw:
                bits = (input.Bits & 0xFFFF_FFFFUL) << amount;
                break;
            case OperandShiftKind.Uxtx:
                bits = input.Bits << amount;
                break;
            case OperandShiftKind.Sxtb:
                bits = unchecked((ulong)(long)(sbyte)(byte)input.Bits) << amount;
                break;
            case OperandShiftKind.Sxth:
                bits = unchecked((ulong)(long)(short)(ushort)input.Bits) << amount;
                break;
            case OperandShiftKind.Sxtw:
                bits = unchecked((ulong)(long)(int)(uint)input.Bits) << amount;
                break;
            case OperandShiftKind.Sxtx:
                bits = unchecked((ulong)input.SignedValue) << amount;
                break;
            default:
                return false;
        }

        var targetWidth = modifier.Kind is OperandShiftKind.Uxtb or OperandShiftKind.Uxth
            or OperandShiftKind.Uxtw or OperandShiftKind.Uxtx
            or OperandShiftKind.Sxtb or OperandShiftKind.Sxth
            or OperandShiftKind.Sxtw or OperandShiftKind.Sxtx
            ? Math.Max(width, 64)
            : width;
        output = EvaluatedValue.Create(bits, targetWidth, $"{modifier.Kind.ToString().ToLowerInvariant()}({input.Expression},{amount})");
        return true;
    }

    private static bool HasUnmodeledModifier(MachineOperation operation)
    {
        if (!operation.Attributes.TryGetValue("operand-text", out var text)
            || operation.Opcode is MachineOpcode.Load or MachineOpcode.Store
            || operation.Attributes.GetValueOrDefault("family", string.Empty) == "move-wide")
        {
            return false;
        }

        return text.Contains(", lsl ", StringComparison.OrdinalIgnoreCase)
            || text.Contains(", lsr ", StringComparison.OrdinalIgnoreCase)
            || text.Contains(", asr ", StringComparison.OrdinalIgnoreCase)
            || text.Contains(", ror ", StringComparison.OrdinalIgnoreCase)
            || text.Contains(", uxt", StringComparison.OrdinalIgnoreCase)
            || text.Contains(", sxt", StringComparison.OrdinalIgnoreCase);
    }
}
