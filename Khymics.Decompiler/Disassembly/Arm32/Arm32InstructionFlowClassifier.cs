using System.Collections.Immutable;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Disassembly;

public sealed class Arm32InstructionFlowClassifier : IInstructionFlowClassifier
{
    public static Arm32InstructionFlowClassifier Instance { get; } = new();

    public TargetArchitecture Architecture => TargetArchitecture.Arm32;

    public MachineFlowKind Classify(DecodedInstruction instruction)
    {
        ArgumentNullException.ThrowIfNull(instruction);
        var mnemonic = instruction.NormalizedMnemonic;
        var (baseOp, condFromMnemonic) = SplitMnemonic(mnemonic);
        var cond = instruction.Condition != ConditionCode.None ? instruction.Condition : condFromMnemonic;
        var isConditional = cond is not (ConditionCode.None or ConditionCode.Al);

        if (baseOp is "bkpt" or "udf")
        {
            return MachineFlowKind.Trap;
        }

        if (baseOp is "cbz" or "cbnz")
        {
            return MachineFlowKind.Conditional;
        }

        if (baseOp is "tbb" or "tbh")
        {
            return MachineFlowKind.IndirectBranch;
        }

        if (baseOp == "bl")
        {
            return isConditional ? MachineFlowKind.Conditional : MachineFlowKind.DirectCall;
        }

        if (baseOp == "blx")
        {
            if (isConditional)
            {
                return MachineFlowKind.Conditional;
            }

            return instruction.BranchTarget is not null
                || instruction.Operands.Any(op => op.Kind == OperandKind.Immediate)
                ? MachineFlowKind.DirectCall
                : MachineFlowKind.IndirectCall;
        }

        if (baseOp == "b")
        {
            return isConditional ? MachineFlowKind.Conditional : MachineFlowKind.DirectBranch;
        }

        if (baseOp == "bx")
        {
            if (isConditional)
            {
                return MachineFlowKind.Conditional;
            }

            return IsLinkRegisterOperand(instruction.Operands.FirstOrDefault())
                ? MachineFlowKind.Return
                : MachineFlowKind.IndirectBranch;
        }

        if (baseOp is "pop" or "ldm" or "ldmia" or "ldmib" or "ldmda" or "ldmdb")
        {
            var writesPc = instruction.Operands.Any(op =>
                op.Kind == OperandKind.RegisterList && op.RegisterList.Any(r => r.Index == 15));
            if (writesPc)
            {
                return isConditional ? MachineFlowKind.Conditional : MachineFlowKind.Return;
            }
        }

        // `mov pc, lr` / `ldr pc, [sp], #4` / `ldr pc, [pc, rN, lsl #2]` / `add pc, pc, rN, lsl #2`
        if (WritesPc(instruction))
        {
            if (baseOp == "mov" && instruction.Operands.Length >= 2 && IsLinkRegisterOperand(instruction.Operands[1]))
            {
                return isConditional ? MachineFlowKind.Conditional : MachineFlowKind.Return;
            }

            if (baseOp == "ldr"
                && instruction.Operands.Length >= 2
                && instruction.Operands[1].Memory is { Base.Class: RegisterClass.StackPointer, PostIndexed: true })
            {
                return isConditional ? MachineFlowKind.Conditional : MachineFlowKind.Return;
            }

            return isConditional ? MachineFlowKind.Conditional : MachineFlowKind.IndirectBranch;
        }

        return MachineFlowKind.Normal;
    }

    public ulong? GetTarget(DecodedInstruction instruction)
    {
        ArgumentNullException.ThrowIfNull(instruction);
        if (instruction.BranchTarget is { } target)
        {
            return target & ~1UL;
        }

        var kind = Classify(instruction);
        if (kind is MachineFlowKind.DirectBranch or MachineFlowKind.DirectCall or MachineFlowKind.Conditional)
        {
            // Exclude conditional return / call-less forms (`bxeq lr`, `popeq {..., pc}`)
            var (baseOp, _) = SplitMnemonic(instruction.NormalizedMnemonic);
            if (baseOp is "bx" or "pop" or "ldm" or "ldmia" or "ldmib" or "ldmda" or "ldmdb" or "mov" or "ldr")
            {
                return null;
            }

            for (var i = instruction.Operands.Length - 1; i >= 0; i--)
            {
                if (instruction.Operands[i].Kind == OperandKind.Immediate && instruction.Operands[i].Immediate is { } imm)
                {
                    return unchecked((ulong)imm) & ~1UL;
                }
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
        var (lastOp, _) = SplitMnemonic(last.NormalizedMnemonic);
        if (lastOp is "tbb" or "tbh" or "add" or "ldr")
        {
            return false;
        }

        if (lastOp is not ("bx" or "mov"))
        {
            return false;
        }

        var targetReg = lastOp == "bx"
            ? last.Operands.FirstOrDefault()?.Register
            : (last.Operands.Length >= 2 ? last.Operands[1].Register : null);
        if (targetReg is null || targetReg.Index == 14)
        {
            return false;
        }

        var restoredLr = false;
        var loadedTargetFromPointer = false;
        for (var i = blockInstructions.Count - 2; i >= 0; i--)
        {
            var ins = blockInstructions[i];
            var (op, _) = SplitMnemonic(ins.NormalizedMnemonic);

            // Any PC-relative computation or indexed table lookup in the block indicates a jump table, not a tail call.
            if (op is "adr"
                || (op == "add" && ins.Operands.Any(o => o.Register?.Index == 15))
                || (op == "ldr" && ins.Operands.Any(o => o.Memory is { Base.Index: 15 })))
            {
                return false;
            }

            if (ins.Operands.Any(o => o.Memory is { Index: not null }))
            {
                return false;
            }

            if (op is "pop" or "ldm" or "ldmia" or "ldmdb" or "ldmib" or "ldmda")
            {
                if (ins.Operands.Any(o => o.Kind == OperandKind.RegisterList && o.RegisterList.Any(r => r.Index == 14)))
                {
                    restoredLr = true;
                }
            }
            else if (op == "ldr" && ins.Operands.Length >= 2)
            {
                var dst = ins.Operands[0].Register;
                if (dst?.Index == 14)
                {
                    restoredLr = true;
                }

                if (dst?.CanonicalName == targetReg.CanonicalName
                    && ins.Operands[1].Memory is { Index: null })
                {
                    loadedTargetFromPointer = true;
                }
            }
            else if (DefinesGpr(ins, targetReg.CanonicalName))
            {
                break;
            }
        }

        return restoredLr || loadedTargetFromPointer;
    }

    internal static (string BaseOp, ConditionCode Cond) SplitMnemonic(string normalizedMnemonic)
    {
        var m = normalizedMnemonic;
        if (m.EndsWith(".w", StringComparison.Ordinal))
        {
            m = m[..^2];
        }

        var lastDot = m.LastIndexOf('.');
        if (lastDot > 0)
        {
            var parsed = ParseCondSuffix(m[(lastDot + 1)..]);
            if (parsed != ConditionCode.None)
            {
                var basePart = m[..lastDot];
                if (basePart.EndsWith(".w", StringComparison.Ordinal))
                {
                    basePart = basePart[..^2];
                }

                return (basePart, parsed);
            }
        }

        // Support undotted conditional branch/return mnemonics (e.g. "beq", "bne", "bgt", "bxeq")
        if (m.Length >= 3 && m[0] == 'b' && !m.StartsWith("bic", StringComparison.Ordinal) && !m.StartsWith("bfi", StringComparison.Ordinal) && !m.StartsWith("bfc", StringComparison.Ordinal) && !m.StartsWith("bkpt", StringComparison.Ordinal))
        {
            if (m.StartsWith("blx", StringComparison.Ordinal) && m.Length == 5)
            {
                var c = ParseCondSuffix(m[3..]);
                if (c != ConditionCode.None) return ("blx", c);
            }

            if (m.StartsWith("bx", StringComparison.Ordinal) && m.Length == 4)
            {
                var c = ParseCondSuffix(m[2..]);
                if (c != ConditionCode.None) return ("bx", c);
            }

            if (m.StartsWith("bl", StringComparison.Ordinal) && m.Length == 4)
            {
                var c = ParseCondSuffix(m[2..]);
                if (c != ConditionCode.None) return ("bl", c);
            }

            if (m.Length == 3)
            {
                var c = ParseCondSuffix(m[1..]);
                if (c != ConditionCode.None) return ("b", c);
            }
        }

        return (m, ConditionCode.None);
    }

    internal static ConditionCode ParseCondSuffix(string suffix) =>
        suffix switch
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
            _ => ConditionCode.None
        };

    private static bool IsLinkRegisterOperand(Operand? op) =>
        op is { Kind: OperandKind.Register, Register: { Index: 14 } };

    private static bool WritesPc(DecodedInstruction ins)
    {
        var (baseOp, _) = SplitMnemonic(ins.NormalizedMnemonic);
        if (baseOp is "str" or "strb" or "strh" or "strd" or "stm" or "stmia" or "stmdb" or "stmib" or "stmda"
            or "push" or "cmp" or "cmn" or "tst" or "teq" or "b" or "bl" or "blx" or "bx" or "cbz" or "cbnz" or "tbb" or "tbh" or "it" or "vstr"
            || baseOp.StartsWith("vcmp", StringComparison.Ordinal))
        {
            return false;
        }

        return ins.Operands.Length > 0
            && ins.Operands[0].Kind == OperandKind.Register
            && ins.Operands[0].Register?.Index == 15;
    }

    private static bool DefinesGpr(DecodedInstruction ins, string canonName)
    {
        var (baseOp, _) = SplitMnemonic(ins.NormalizedMnemonic);
        if (baseOp.StartsWith("st", StringComparison.Ordinal)
            || baseOp is "cmp" or "cmn" or "tst" or "teq" or "push")
        {
            return false;
        }

        return ins.Operands.Length > 0
            && ins.Operands[0].Kind == OperandKind.Register
            && string.Equals(ins.Operands[0].Register?.CanonicalName, canonName, StringComparison.OrdinalIgnoreCase);
    }
}
