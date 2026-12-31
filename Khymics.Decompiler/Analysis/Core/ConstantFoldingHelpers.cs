using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public sealed partial class ConstantFoldingPass
{
    internal static bool IsFoldable(MachineOpcode opcode) =>
        opcode is MachineOpcode.Copy or MachineOpcode.Add or MachineOpcode.Subtract
            or MachineOpcode.Multiply or MachineOpcode.MultiplySubtract or MachineOpcode.SignedDivide
            or MachineOpcode.UnsignedDivide or MachineOpcode.And or MachineOpcode.Or
            or MachineOpcode.Xor or MachineOpcode.ShiftLeft
            or MachineOpcode.LogicalShiftRight or MachineOpcode.ArithmeticShiftRight
            or MachineOpcode.RotateRight
            or MachineOpcode.SignExtend or MachineOpcode.ZeroExtend
            or MachineOpcode.Truncate or MachineOpcode.BitCast or MachineOpcode.Piece
            or MachineOpcode.Subpiece or MachineOpcode.Compare or MachineOpcode.Select
            or MachineOpcode.Address;

    private static bool HasRequiredArity(MachineOpcode opcode, int count) =>
        opcode switch
        {
            MachineOpcode.Copy or MachineOpcode.BitCast or MachineOpcode.SignExtend
                or MachineOpcode.ZeroExtend or MachineOpcode.Truncate
                or MachineOpcode.Subpiece or MachineOpcode.Address => count >= 1,
            MachineOpcode.Select => count >= 3,
            MachineOpcode.Piece => count >= 1,
            _ => count >= 2
        };

    /// <summary>
    /// 乘法族（ARM ARM C6.2）：<c>mul</c> = n·m；<c>madd</c> = a + n·m；<c>smaddl</c> / <c>umaddl</c> = a + ext32(n)·ext32(m)；
    /// <c>smull</c> / <c>umull</c> = ext32(n)·ext32(m)。长乘法的源是 32 位视图，寄存器高位不参与。认不出的三输入形态不折。
    /// </summary>
    private static bool TryMultiply(SsaOperation operation, ulong[] inputs, out ulong value)
    {
        value = 0;
        var mnemonic = operation.Attributes?.GetValueOrDefault("mnemonic");
        static ulong Signed32(ulong bits) => unchecked((ulong)(long)(int)(uint)bits);
        static ulong Unsigned32(ulong bits) => bits & 0xFFFF_FFFFUL;
        switch (mnemonic, inputs.Length)
        {
            case ("smull", 2):
                value = unchecked(Signed32(inputs[0]) * Signed32(inputs[1]));
                return true;
            case ("umull", 2):
                value = unchecked(Unsigned32(inputs[0]) * Unsigned32(inputs[1]));
                return true;
            case ("smaddl", 3):
                value = unchecked(inputs[2] + (Signed32(inputs[0]) * Signed32(inputs[1])));
                return true;
            case ("umaddl", 3):
                value = unchecked(inputs[2] + (Unsigned32(inputs[0]) * Unsigned32(inputs[1])));
                return true;
            case ("madd", 3):
                value = unchecked(inputs[2] + (inputs[0] * inputs[1]));
                return true;
            case (_, 2) when mnemonic is null or "mul":
                value = unchecked(inputs[0] * inputs[1]);
                return true;
            default:
                return false;
        }
    }

    private static bool TryMultiplySubtract(SsaOperation operation, ulong[] inputs, out ulong value)
    {
        value = 0;
        var mnemonic = operation.Attributes?.GetValueOrDefault("mnemonic");
        static ulong Signed32(ulong bits) => unchecked((ulong)(long)(int)(uint)bits);
        static ulong Unsigned32(ulong bits) => bits & 0xFFFF_FFFFUL;
        switch (mnemonic, inputs.Length)
        {
            case ("mneg", 2):
                value = unchecked(0UL - (inputs[0] * inputs[1]));
                return true;
            case ("smnegl", 2):
                value = unchecked(0UL - (Signed32(inputs[0]) * Signed32(inputs[1])));
                return true;
            case ("umnegl", 2):
                value = unchecked(0UL - (Unsigned32(inputs[0]) * Unsigned32(inputs[1])));
                return true;
            case ("msub", 3):
                value = unchecked(inputs[2] - (inputs[0] * inputs[1]));
                return true;
            case ("smsubl", 3):
                value = unchecked(inputs[2] - (Signed32(inputs[0]) * Signed32(inputs[1])));
                return true;
            case ("umsubl", 3):
                value = unchecked(inputs[2] - (Unsigned32(inputs[0]) * Unsigned32(inputs[1])));
                return true;
            case (null, 2) when operation.Opcode == MachineOpcode.MultiplySubtract:
                value = unchecked(0UL - (inputs[0] * inputs[1]));
                return true;
            case (null, 3) when operation.Opcode == MachineOpcode.MultiplySubtract:
                value = unchecked(inputs[2] - (inputs[0] * inputs[1]));
                return true;
            default:
                return false;
        }
    }

    private static long Sign(ulong value, int width)
    {
        if (width <= 0 || width >= 64)
        {
            return unchecked((long)value);
        }

        var masked = Mask(value, width);
        var sign = 1UL << (width - 1);
        return unchecked((long)((masked ^ sign) - sign));
    }

    private static ulong Mask(ulong value, int width) =>
        width is > 0 and < 64 ? value & ((1UL << width) - 1) : value;

    private static int ShiftAmount(ulong value, int width)
    {
        var effectiveWidth = width is > 0 and <= 64 ? width : 64;
        return (int)(value & (ulong)(effectiveWidth - 1));
    }

    private static int AttributeInt(MachineOperation? operation, params string[] keys) =>
        int.TryParse(Attribute(operation, keys), out var result) ? result : -1;

    private static string? Attribute(MachineOperation? operation, params string[] keys) =>
        operation?.Attributes.FirstOrDefault(pair =>
            keys.Any(key => string.Equals(key, pair.Key, StringComparison.OrdinalIgnoreCase))).Value;
}
