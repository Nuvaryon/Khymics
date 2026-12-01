namespace Khymics.Decompiler.Disassembly;

internal enum Arm64FlowInstructionKind
{
    Normal,
    Conditional,
    DirectBranch,
    IndirectBranch,
    DirectCall,
    IndirectCall,
    Return
}

internal static class Arm64InstructionClassifier
{
    public static Arm64FlowInstructionKind Classify(DecodedInstruction instruction)
    {
        var mnemonic = instruction.NormalizedMnemonic;
        if (mnemonic is "cbz" or "cbnz" or "tbz" or "tbnz"
            || mnemonic.StartsWith("b.", StringComparison.Ordinal)
            || mnemonic.StartsWith("bc.", StringComparison.Ordinal))
        {
            return Arm64FlowInstructionKind.Conditional;
        }

        return mnemonic switch
        {
            "b" => Arm64FlowInstructionKind.DirectBranch,
            "br" or "braa" or "brab" or "braaz" or "brabz" => Arm64FlowInstructionKind.IndirectBranch,
            "bl" => Arm64FlowInstructionKind.DirectCall,
            "blr" or "blraa" or "blrab" or "blraaz" or "blrabz" => Arm64FlowInstructionKind.IndirectCall,
            "ret" or "retaa" or "retab" => Arm64FlowInstructionKind.Return,
            _ => Arm64FlowInstructionKind.Normal
        };
    }

    public static ulong? GetTarget(DecodedInstruction instruction)
    {
        if (instruction.BranchTarget is not null)
        {
            return instruction.BranchTarget;
        }

        var immediate = instruction.Operands
            .LastOrDefault(operand => operand.Kind == OperandKind.Immediate)
            ?.Immediate;
        return immediate is null ? null : unchecked((ulong)immediate.Value);
    }
}
