using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Disassembly;

public sealed class X64InstructionFlowClassifier : IInstructionFlowClassifier
{
    public static X64InstructionFlowClassifier Instance { get; } = new();

    public TargetArchitecture Architecture => TargetArchitecture.X64;

    public MachineFlowKind Classify(DecodedInstruction instruction)
    {
        ArgumentNullException.ThrowIfNull(instruction);
        var mnem = instruction.NormalizedMnemonic;
        if (mnem is "ud2" or "int3" or "hlt" or "int")
        {
            return MachineFlowKind.Trap;
        }

        if (mnem is "ret" or "retf" or "iret" or "iretq")
        {
            return MachineFlowKind.Return;
        }

        if (mnem == "call")
        {
            return instruction.BranchTarget is not null
                ? MachineFlowKind.DirectCall
                : MachineFlowKind.IndirectCall;
        }

        if (mnem == "jmp")
        {
            return instruction.BranchTarget is not null
                ? MachineFlowKind.DirectBranch
                : MachineFlowKind.IndirectBranch;
        }

        if (mnem.StartsWith('j') || mnem.StartsWith("loop", StringComparison.Ordinal))
        {
            return MachineFlowKind.Conditional;
        }

        return MachineFlowKind.Normal;
    }

    public ulong? GetTarget(DecodedInstruction instruction)
    {
        ArgumentNullException.ThrowIfNull(instruction);
        if (instruction.BranchTarget is { } target)
        {
            return target;
        }

        var kind = Classify(instruction);
        if (kind is MachineFlowKind.DirectBranch or MachineFlowKind.DirectCall or MachineFlowKind.Conditional)
        {
            var first = instruction.Operands.FirstOrDefault();
            if (first is { Kind: OperandKind.Immediate, Immediate: { } imm })
            {
                return unchecked((ulong)imm);
            }
        }

        return null;
    }

    public bool IsIndirectTailCall(IReadOnlyList<DecodedInstruction> blockInstructions)
    {
        if (blockInstructions.Count == 0)
        {
            return false;
        }

        var last = blockInstructions[^1];
        if (last.NormalizedMnemonic != "jmp" || last.BranchTarget is not null)
        {
            return false;
        }

        var mem = last.Operands.FirstOrDefault(o => o.Kind == OperandKind.Memory)?.Memory;
        // IAT/PLT thunk: jmp qword ptr [rip + disp32]
        if (mem is { Base.CanonicalName: "rip", Index: null })
        {
            return true;
        }

        // Indexed indirect jump (jmp [rbase + idx*8]) is a jump table, never a tail call
        if (mem is { Index: not null })
        {
            return false;
        }

        var hasEpilogue = false;
        var hasNonIndexedLoad = false;
        var targetReg = last.Operands.FirstOrDefault(o => o.Kind == OperandKind.Register)?.Register?.CanonicalName;

        for (var i = blockInstructions.Count - 2; i >= 0; i--)
        {
            var ins = blockInstructions[i];
            var mnem = ins.NormalizedMnemonic;
            // PIC jump table base or indexed table load in the block -> jump table
            if (mnem == "lea" && ins.Operands.Any(o => o.Memory is { Base.CanonicalName: "rip" }))
            {
                return false;
            }

            if (ins.Operands.Any(o => o.Memory is { Index: not null }))
            {
                return false;
            }

            if (mnem is "pop" or "leave"
                || (mnem is "add" or "lea" && ins.Operands.FirstOrDefault()?.Register?.CanonicalName == "rsp"))
            {
                hasEpilogue = true;
            }

            if (mnem == "mov"
                && targetReg is not null
                && string.Equals(ins.Operands.FirstOrDefault()?.Register?.CanonicalName, targetReg, StringComparison.OrdinalIgnoreCase)
                && ins.Operands.Skip(1).FirstOrDefault()?.Memory is { Index: null })
            {
                hasNonIndexedLoad = true;
            }
        }

        return hasEpilogue || hasNonIndexedLoad || mem is { Index: null };
    }
}
