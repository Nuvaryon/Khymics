using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

internal static partial class Arm64LiftSemantics
{
    private static MachineOperation CreateMoveWide(
        Arm64LiftContext context,
        DecodedInstruction instruction)
    {
        var evidence = Arm64LiftContext.EvidenceFor(instruction, "move-wide");
        var destination = DestinationRegisters(instruction, 1);
        var width = destination.FirstOrDefault()?.Width ?? 64;
        var immediate = instruction.Operands
            .FirstOrDefault(operand => operand.Kind == OperandKind.Immediate)
            ?.Immediate ?? 0;
        var shift = instruction.Operands
            .Where(operand => operand.Kind == OperandKind.Other)
            .Select(operand => operand.Modifier.Kind == OperandShiftKind.Lsl
                ? operand.Modifier.Amount
                : ParseShift(operand.Text))
            .FirstOrDefault(value => value is not null) ?? 0;
        if (shift < 0 || shift >= width || shift % 16 != 0)
        {
            return CreateOpaque(context, instruction, "move-wide shift 非法");
        }

        var operation = context.NextOperation();
        var shifted = (unchecked((ulong)immediate) & 0xFFFFUL) << shift;
        var mnemonic = instruction.NormalizedMnemonic;
        if (mnemonic == "movn")
        {
            shifted = ~shifted & WidthMask(width);
        }

        var inputs = new List<ValueId>();
        if (mnemonic == "movk" && destination.Length > 0)
        {
            inputs.Add(context.ReadRegister(destination[0], evidence));
        }

        inputs.Add(context.Constant(shifted & WidthMask(width), width, evidence));
        var attributes = Attributes(instruction, "move-wide");
        attributes["insert-offset"] = shift.ToString();
        attributes["insert-width"] = "16";
        attributes["preserve-other-bits"] = (mnemonic == "movk").ToString().ToLowerInvariant();
        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            mnemonic == "movk" ? MachineOpcode.Piece : MachineOpcode.Copy,
            inputs,
            context.WriteRegisters(destination, operation, evidence),
            attributes: attributes,
            evidence: evidence);
    }

    private static int? ParseShift(string? text)
    {
        if (string.IsNullOrWhiteSpace(text))
        {
            return null;
        }

        var marker = text.IndexOf('#');
        if (marker < 0)
        {
            return null;
        }

        var number = text[(marker + 1)..].Trim();
        var parsed = number.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            ? int.TryParse(
                number[2..],
                System.Globalization.NumberStyles.HexNumber,
                System.Globalization.CultureInfo.InvariantCulture,
                out var shift)
            : int.TryParse(
                number,
                System.Globalization.NumberStyles.Integer,
                System.Globalization.CultureInfo.InvariantCulture,
                out shift);
        return parsed ? shift : null;
    }

    private static ulong WidthMask(int width) =>
        width >= 64 ? ulong.MaxValue : (1UL << width) - 1;
}
