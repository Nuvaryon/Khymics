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
            "eq" or "e" or "z" => zero,
            "ne" or "nz" => !zero,
            "cs" or "hs" or "ae" => carry,
            "cc" or "lo" or "b" => !carry,
            "mi" or "s" => negative,
            "pl" or "ns" => !negative,
            "vs" or "o" => overflow,
            "vc" or "no" => !overflow,
            "hi" or "a" => carry && !zero,
            "ls" or "be" => !carry || zero,
            "ge" => negative == overflow,
            "lt" or "l" => negative != overflow,
            "gt" or "g" => !zero && negative == overflow,
            "le" => zero || negative != overflow,
            "al" => true,
            "nv" => false,
            _ => false
        };
        return normalized is "eq" or "e" or "z" or "ne" or "nz"
            or "cs" or "hs" or "ae" or "cc" or "lo" or "b"
            or "mi" or "s" or "pl" or "ns" or "vs" or "o" or "vc" or "no"
            or "hi" or "a" or "ls" or "be" or "ge" or "lt" or "l" or "gt" or "g" or "le"
            or "al" or "nv";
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
        var mnemonic = ResolveMnemonic(operation);

        if (operation.Opcode == MachineOpcode.Copy && inputs.Count >= 1)
        {
            result = EvaluatedValue.Create(inputs[0].Bits, outputWidth, inputs[0].Expression);
            return true;
        }

        if (operation.Opcode == MachineOpcode.Address)
        {
            if (inputs.Count == 1)
            {
                result = EvaluatedValue.Create(inputs[0].Bits, outputWidth, inputs[0].Expression);
                return true;
            }

            return Binary(inputs, outputWidth, "+", (left, right) => left + right, out result);
        }

        if (operation.Opcode == MachineOpcode.Add)
        {
            return Binary(inputs, outputWidth, "+", (left, right) => left + right, out result);
        }

        if (operation.Opcode is MachineOpcode.Subtract or MachineOpcode.MultiplySubtract)
        {
            if (mnemonic is "msub" or "smsubl" or "umsubl"
                || (operation.Opcode == MachineOpcode.MultiplySubtract && inputs.Count >= 3 && mnemonic is not ("mneg" or "smnegl" or "umnegl")))
            {
                if (inputs.Count < 3)
                {
                    return false;
                }

                var product = mnemonic switch
                {
                    "smsubl" => unchecked((ulong)((long)(int)(uint)inputs[0].Bits * (long)(int)(uint)inputs[1].Bits)),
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
                    "smnegl" => unchecked((ulong)((long)(int)(uint)inputs[0].Bits * (long)(int)(uint)inputs[1].Bits)),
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
                    "smaddl" => unchecked((ulong)((long)(int)(uint)inputs[0].Bits * (long)(int)(uint)inputs[1].Bits)),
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
                    ? unchecked((ulong)((long)(int)(uint)inputs[0].Bits * (long)(int)(uint)inputs[1].Bits))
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

        if (operation.Opcode == MachineOpcode.RotateRight)
        {
            if (inputs.Count < 2 || outputWidth <= 0)
            {
                return false;
            }

            var w = outputWidth <= 32 ? 32 : 64;
            var mask = w == 64 ? ulong.MaxValue : uint.MaxValue;
            var valueBits = inputs[0].Bits & mask;
            var amount = (int)(inputs[1].Bits % (ulong)w);
            var rotated = amount == 0
                ? valueBits
                : ((valueBits >> amount) | (valueBits << (w - amount))) & mask;
            result = EvaluatedValue.Create(
                rotated,
                outputWidth,
                $"ror({inputs[0].Expression},{inputs[1].Expression})");
            return true;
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

            var sourceWidth = operation.Attributes.TryGetValue("source-width", out var srcWidthText)
                && int.TryParse(
                    srcWidthText,
                    System.Globalization.NumberStyles.Integer,
                    System.Globalization.CultureInfo.InvariantCulture,
                    out var parsedSrcWidth)
                && EvaluatedValue.IsSupportedWidth(parsedSrcWidth)
                ? parsedSrcWidth
                : mnemonic switch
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

        if (operation.Opcode is MachineOpcode.FloatAdd
            or MachineOpcode.FloatSubtract
            or MachineOpcode.FloatMultiply
            or MachineOpcode.FloatDivide)
        {
            return TryEvaluateFloatBinary(operation, inputs, outputWidth, out result);
        }

        if (operation.Opcode == MachineOpcode.FloatCompare)
        {
            return TryEvaluateFloatCompare(operation, inputs, out result);
        }

        if (operation.Opcode == MachineOpcode.FloatConvert)
        {
            return TryEvaluateFloatConvert(operation, inputs, outputWidth, out result);
        }

        return false;
    }

    private static bool TryEvaluateFloatBinary(
        MachineOperation operation,
        IReadOnlyList<EvaluatedValue> inputs,
        int outputWidth,
        out EvaluatedValue result)
    {
        result = default;
        if (inputs.Count < 2)
        {
            return false;
        }

        var fpWidth = ResolveFloatWidth(operation, outputWidth);
        if (fpWidth is not (32 or 64))
        {
            return false;
        }

        var negateProduct = operation.Opcode == MachineOpcode.FloatMultiply
            && (string.Equals(operation.Attributes.GetValueOrDefault("family"), "float-nmul", StringComparison.OrdinalIgnoreCase)
                || string.Equals(ResolveMnemonic(operation), "fnmul", StringComparison.Ordinal));
        if (fpWidth == 32)
        {
            var left = BitConverter.UInt32BitsToSingle(unchecked((uint)inputs[0].Bits));
            var right = BitConverter.UInt32BitsToSingle(unchecked((uint)inputs[1].Bits));
            var computed = operation.Opcode switch
            {
                MachineOpcode.FloatAdd => left + right,
                MachineOpcode.FloatSubtract => left - right,
                MachineOpcode.FloatMultiply => negateProduct ? -(left * right) : left * right,
                _ => left / right
            };
            var symbol = operation.Opcode switch
            {
                MachineOpcode.FloatAdd => "+",
                MachineOpcode.FloatSubtract => "-",
                MachineOpcode.FloatMultiply => negateProduct ? "*-" : "*",
                _ => "/"
            };
            result = EvaluatedValue.Create(
                BitConverter.SingleToUInt32Bits(computed),
                outputWidth,
                $"f32({inputs[0].Expression}{symbol}{inputs[1].Expression})");
            return true;
        }

        var left64 = BitConverter.UInt64BitsToDouble(inputs[0].Bits);
        var right64 = BitConverter.UInt64BitsToDouble(inputs[1].Bits);
        var computed64 = operation.Opcode switch
        {
            MachineOpcode.FloatAdd => left64 + right64,
            MachineOpcode.FloatSubtract => left64 - right64,
            MachineOpcode.FloatMultiply => negateProduct ? -(left64 * right64) : left64 * right64,
            _ => left64 / right64
        };
        var symbol64 = operation.Opcode switch
        {
            MachineOpcode.FloatAdd => "+",
            MachineOpcode.FloatSubtract => "-",
            MachineOpcode.FloatMultiply => negateProduct ? "*-" : "*",
            _ => "/"
        };
        result = EvaluatedValue.Create(
            BitConverter.DoubleToUInt64Bits(computed64),
            outputWidth,
            $"f64({inputs[0].Expression}{symbol64}{inputs[1].Expression})");
        return true;
    }

    private static bool TryEvaluateFloatCompare(
        MachineOperation operation,
        IReadOnlyList<EvaluatedValue> inputs,
        out EvaluatedValue result)
    {
        result = default;
        if (inputs.Count < 2)
        {
            return false;
        }

        var fpWidth = ResolveFloatWidth(operation, inputs[0].Width);
        if (fpWidth is not (32 or 64))
        {
            return false;
        }

        var left = fpWidth == 32
            ? BitConverter.UInt32BitsToSingle(unchecked((uint)inputs[0].Bits))
            : BitConverter.UInt64BitsToDouble(inputs[0].Bits);
        var right = fpWidth == 32
            ? BitConverter.UInt32BitsToSingle(unchecked((uint)inputs[1].Bits))
            : BitConverter.UInt64BitsToDouble(inputs[1].Bits);
        ulong nzcv;
        if (double.IsNaN(left) || double.IsNaN(right))
        {
            nzcv = 0b0011UL;
        }
        else if (left == right)
        {
            nzcv = 0b0110UL;
        }
        else if (left < right)
        {
            nzcv = 0b1000UL;
        }
        else
        {
            nzcv = 0b0010UL;
        }

        result = EvaluatedValue.Create(
            nzcv,
            4,
            $"fcmp({inputs[0].Expression},{inputs[1].Expression})");
        return true;
    }

    private static bool TryEvaluateFloatConvert(
        MachineOperation operation,
        IReadOnlyList<EvaluatedValue> inputs,
        int outputWidth,
        out EvaluatedValue result)
    {
        result = default;
        if (inputs.Count < 1)
        {
            return false;
        }

        var mnemonic = ResolveMnemonic(operation);
        var direction = operation.Attributes.GetValueOrDefault("float-convert-direction", string.Empty);
        var signedness = operation.Attributes.GetValueOrDefault("float-convert-signedness", string.Empty);

        var isFloatToInt = direction == "float-to-int"
            || mnemonic.StartsWith("fcvtz", StringComparison.Ordinal)
            || mnemonic.StartsWith("fcvta", StringComparison.Ordinal)
            || mnemonic.StartsWith("fcvtm", StringComparison.Ordinal)
            || mnemonic.StartsWith("fcvtp", StringComparison.Ordinal)
            || mnemonic.StartsWith("fcvtn", StringComparison.Ordinal)
            || mnemonic.Contains("2si", StringComparison.Ordinal)
            || mnemonic.StartsWith("vcvt.s", StringComparison.Ordinal)
            || mnemonic.StartsWith("vcvt.u", StringComparison.Ordinal)
            || mnemonic.StartsWith("vcvtr.s", StringComparison.Ordinal)
            || mnemonic.StartsWith("vcvtr.u", StringComparison.Ordinal);
        var isIntToFloat = !isFloatToInt && (direction == "int-to-float"
            || mnemonic is "scvtf" or "ucvtf"
            || mnemonic.Contains("si2", StringComparison.Ordinal)
            || mnemonic.StartsWith("vcvt.f32.s", StringComparison.Ordinal)
            || mnemonic.StartsWith("vcvt.f32.u", StringComparison.Ordinal)
            || mnemonic.StartsWith("vcvt.f64.s", StringComparison.Ordinal)
            || mnemonic.StartsWith("vcvt.f64.u", StringComparison.Ordinal));
        var isUnsigned = signedness == "unsigned"
            || mnemonic is "ucvtf" or "fcvtzu" or "fcvtau" or "fcvtmu" or "fcvtpu" or "fcvtnu"
            || mnemonic.Contains(".u32", StringComparison.Ordinal)
            || mnemonic.Contains(".u64", StringComparison.Ordinal);

        if (isFloatToInt)
        {
            var srcFpWidth = ResolveFloatWidth(operation, inputs[0].Width);
            if (srcFpWidth is not (32 or 64) || outputWidth is not (32 or 64))
            {
                return false;
            }

            var val = srcFpWidth == 32
                ? BitConverter.UInt32BitsToSingle(unchecked((uint)inputs[0].Bits))
                : BitConverter.UInt64BitsToDouble(inputs[0].Bits);
            if (double.IsNaN(val) || double.IsInfinity(val))
            {
                return false;
            }

            var rounded = mnemonic switch
            {
                "fcvtas" or "fcvtau" => Math.Round(val, MidpointRounding.AwayFromZero),
                "fcvtms" or "fcvtmu" => Math.Floor(val),
                "fcvtps" or "fcvtpu" => Math.Ceiling(val),
                "fcvtns" or "fcvtnu" => Math.Round(val, MidpointRounding.ToEven),
                _ => Math.Truncate(val)
            };

            ulong intBits;
            if (isUnsigned)
            {
                if (rounded < 0 || (outputWidth == 32 ? rounded > uint.MaxValue : rounded >= 18446744073709551616.0))
                {
                    return false;
                }

                intBits = outputWidth == 32 ? (uint)rounded : (ulong)rounded;
            }
            else
            {
                if (outputWidth == 32
                    ? (rounded < int.MinValue || rounded > int.MaxValue)
                    : (rounded < long.MinValue || rounded >= 9223372036854775808.0))
                {
                    return false;
                }

                intBits = outputWidth == 32
                    ? unchecked((ulong)(uint)(int)rounded)
                    : unchecked((ulong)(long)rounded);
            }

            result = EvaluatedValue.Create(intBits, outputWidth, $"f2i({inputs[0].Expression})");
            return true;
        }

        if (isIntToFloat)
        {
            var dstFpWidth = outputWidth is 32 or 64 ? outputWidth : ResolveFloatWidth(operation, outputWidth);
            if (dstFpWidth is not (32 or 64))
            {
                return false;
            }

            double asDouble = isUnsigned
                ? inputs[0].Bits
                : inputs[0].SignedValue;
            var floatBits = dstFpWidth == 32
                ? BitConverter.SingleToUInt32Bits((float)asDouble)
                : BitConverter.DoubleToUInt64Bits(asDouble);
            result = EvaluatedValue.Create(floatBits, outputWidth, $"i2f({inputs[0].Expression})");
            return true;
        }

        var fromWidth = ResolveFloatWidth(operation, inputs[0].Width);
        if (fromWidth is not (32 or 64) || outputWidth is not (32 or 64))
        {
            return false;
        }

        if (fromWidth == outputWidth)
        {
            result = EvaluatedValue.Create(inputs[0].Bits, outputWidth, $"fcvt({inputs[0].Expression})");
            return true;
        }

        var convertedBits = fromWidth == 32
            ? BitConverter.DoubleToUInt64Bits(BitConverter.UInt32BitsToSingle(unchecked((uint)inputs[0].Bits)))
            : BitConverter.SingleToUInt32Bits((float)BitConverter.UInt64BitsToDouble(inputs[0].Bits));
        result = EvaluatedValue.Create(convertedBits, outputWidth, $"fcvt({inputs[0].Expression})");
        return true;
    }

    internal static string ResolveMnemonic(MachineOperation operation) =>
        operation.Attributes.TryGetValue("mnemonic", out var attr) && !string.IsNullOrWhiteSpace(attr)
            ? attr.ToLowerInvariant()
            : (operation.Mnemonic ?? string.Empty).ToLowerInvariant();

    private static int ResolveFloatWidth(MachineOperation operation, int fallbackWidth)
    {
        if (operation.Attributes.TryGetValue("fp-source-width", out var widthText)
            && int.TryParse(widthText, System.Globalization.NumberStyles.Integer, System.Globalization.CultureInfo.InvariantCulture, out var parsed)
            && parsed is 32 or 64)
        {
            return parsed;
        }

        return fallbackWidth;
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

        var normalizedLeft = EvaluatedValue.Create(inputs[0].Bits, width, inputs[0].Expression);
        var shiftDomain = width <= 32 ? 32 : 64;
        var amount = (int)(inputs[1].Bits % (ulong)shiftDomain);
        var value = opcode switch
        {
            MachineOpcode.ShiftLeft => normalizedLeft.Bits << amount,
            MachineOpcode.LogicalShiftRight => normalizedLeft.Bits >> amount,
            _ => unchecked((ulong)(normalizedLeft.SignedValue >> amount))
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
        else if (comparison == "xor")
        {
            arithmetic = left ^ right;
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
        if (!modifier.TryEvaluate(input.Bits, input.Width, out var bits, out var targetWidth))
        {
            return false;
        }
        if (modifier.Kind != OperandShiftKind.None)
        {
            output = EvaluatedValue.Create(bits, targetWidth, $"{modifier.Kind.ToString().ToLowerInvariant()}({input.Expression},{modifier.Amount})");
        }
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
