using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

internal static partial class Arm32LiftSemantics
{
    private static MachineOperation LiftControlFlow(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        string baseOp,
        ImmutableArray<Arm64ControlFlowEdge> outgoing)
    {
        var flow = Arm32InstructionFlowClassifier.Instance.Classify(instruction);
        return flow switch
        {
            MachineFlowKind.Trap => CreateSimple(context, instruction, MachineOpcode.Opaque, "trap"),
            MachineFlowKind.Conditional => CreateConditionalBranch(context, instruction, baseOp, outgoing),
            MachineFlowKind.DirectBranch => CreateBranch(context, instruction, outgoing, indirect: false),
            MachineFlowKind.IndirectBranch => CreateBranch(context, instruction, outgoing, indirect: true),
            MachineFlowKind.DirectCall => CreateCall(context, instruction, outgoing, indirect: false),
            MachineFlowKind.IndirectCall => CreateCall(context, instruction, outgoing, indirect: true),
            MachineFlowKind.Return => CreateReturn(context, instruction),
            _ => CreateOpaque(context, instruction, "无法分类的 ARM32 控制流指令")
        };
    }

    private static MachineOperation CreateConditionalBranch(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        string baseOp,
        ImmutableArray<Arm64ControlFlowEdge> outgoing)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, "conditional-branch");
        var attrs = Attributes(instruction, "conditional-branch");
        SetFlowAttributes(attrs, outgoing);
        attrs["true-edge"] = "branch-target";
        attrs["false-edge"] = "fallthrough";

        ImmutableArray<ValueId> inputs;
        if (baseOp is "cbz" or "cbnz")
        {
            var reg = instruction.Operands.FirstOrDefault()?.Register;
            inputs = reg is not null ? [context.ReadRegister(reg, ev)] : [];
            attrs["compare-zero"] = baseOp == "cbz" ? "eq" : "ne";
            attrs["compare-width"] = "32";
        }
        else
        {
            inputs = [context.ReadFlags(ev)];
            if (!attrs.ContainsKey("condition"))
            {
                var (_, parsedCond) = Arm32InstructionFlowClassifier.SplitMnemonic(instruction.NormalizedMnemonic);
                if (parsedCond is not (ConditionCode.None or ConditionCode.Al))
                {
                    attrs["condition"] = parsedCond.ToString().ToLowerInvariant();
                }
            }
        }

        return MachineOperation.Create(
            context.NextOperation(),
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.ConditionalBranch,
            inputs,
            attributes: attrs,
            evidence: ev);
    }

    private static MachineOperation CreateBranch(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        ImmutableArray<Arm64ControlFlowEdge> outgoing,
        bool indirect)
    {
        var tailCall = outgoing.Any(edge => edge.Kind == Arm64ControlFlowEdgeKind.TailCall);
        var family = tailCall ? "tail-call" : indirect ? "indirect-branch" : "branch";
        var ev = Arm32LiftContext.EvidenceFor(instruction, family);
        var attrs = Attributes(instruction, family);
        attrs["indirect"] = indirect ? "true" : "false";
        SetFlowAttributes(attrs, outgoing);

        var inputs = ImmutableArray.CreateBuilder<ValueId>();
        uint speculativeMask = 0;
        if (tailCall)
        {
            attrs["abi"] = context.Method.Abi.CallingConvention;
            attrs["argument-registers"] = "r0-r3,s0-s15";
            inputs.AddRange(context.ReadCallArguments(ev, out speculativeMask));
        }

        if (indirect)
        {
            attrs["target-input-index"] = inputs.Count.ToString();
            inputs.AddRange(context.ReadOperands(instruction.Operands, ev));
        }

        return MachineOperation.Create(
            context.NextOperation(),
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            tailCall
                ? MachineOpcode.TailCall
                : indirect ? MachineOpcode.IndirectBranch : MachineOpcode.Branch,
            inputs.ToImmutable(),
            memoryInput: tailCall ? context.Memory : null,
            memoryRegion: tailCall ? MemoryRegion.UnknownHeap : null,
            attributes: attrs,
            evidence: ev,
            speculativeInputMask: speculativeMask);
    }

    private static MachineOperation CreateCall(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        ImmutableArray<Arm64ControlFlowEdge> outgoing,
        bool indirect)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, "call");
        var opId = context.NextOperation();
        var attrs = Attributes(instruction, "call");
        attrs["indirect"] = indirect ? "true" : "false";
        attrs["abi"] = context.Method.Abi.CallingConvention;
        SetFlowAttributes(attrs, outgoing);

        if (!indirect && IsEmptyRetCallee(context, instruction))
        {
            attrs["clobbers"] = "lr";
            attrs["result-registers"] = "none";
            attrs["empty-ret"] = "true";
            attrs["memory.effects"] = "none";
            return MachineOperation.Create(
                opId, instruction.Address, instruction.Size, instruction.Mnemonic,
                MachineOpcode.Call,
                outputs: context.WriteRegisters([Arm32RegisterModel.Lr], opId, ev),
                attributes: attrs, evidence: ev);
        }

        var memIn = context.Memory;
        var memOut = context.AdvanceMemory();
        attrs["clobbers"] = "r0-r3,r12,lr,s0-s15,d0-d7,d16-d31,cpsr,memory";
        attrs["argument-registers"] = "r0-r3,s0-s15";
        attrs["result-registers"] = "r0,r1,s0,d0";
        var inputs = context.ReadCallArguments(ev, out var speculativeMask).ToBuilder();
        if (indirect)
        {
            attrs["target-input-index"] = inputs.Count.ToString();
            inputs.AddRange(context.ReadOperands(instruction.Operands, ev));
        }

        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Call,
            inputs.ToImmutable(),
            context.ClobberCallerSaved(opId, ev),
            memIn, memOut, MemoryRegion.UnknownHeap,
            attrs, ev, speculativeInputMask: speculativeMask);
    }

    private static bool IsEmptyRetCallee(Arm32LiftContext context, DecodedInstruction instruction)
    {
        if (context.ReadInstruction is not { } read || instruction.BranchTarget is not { } target)
        {
            return false;
        }

        try
        {
            var word = read(target & ~1UL);
            // A32 `bx lr` = 0xE12FFF1E; Thumb-16 `bx lr` = 0x4770 (low 16 bits)
            return word == 0xE12FFF1Eu || (word & 0xFFFFu) == 0x4770u;
        }
        catch (InvalidDataException)
        {
            return false;
        }
    }

    private static MachineOperation CreateReturn(
        Arm32LiftContext context,
        DecodedInstruction instruction)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, "return");
        var attrs = Attributes(instruction, "return");
        attrs["return-address-register"] = "lr";
        if (context.ReturnsVoid)
        {
            return MachineOperation.Create(
                context.NextOperation(),
                instruction.Address,
                instruction.Size,
                instruction.Mnemonic,
                MachineOpcode.Return,
                [],
                attributes: attrs,
                evidence: ev);
        }

        attrs["return-register-candidates"] = "r0,s0,d0,r1,s1,s2,s3,d1,d2,d3";

        Register[] candidates =
        [
            Arm32RegisterModel.Gpr(0),
            Arm32RegisterModel.S(0),
            Arm32RegisterModel.D(0),
            Arm32RegisterModel.Gpr(1),
            Arm32RegisterModel.S(1),
            Arm32RegisterModel.S(2),
            Arm32RegisterModel.S(3),
            Arm32RegisterModel.D(1),
            Arm32RegisterModel.D(2),
            Arm32RegisterModel.D(3)
        ];
        var inputs = ImmutableArray.CreateBuilder<ValueId>(candidates.Length);
        uint specMask = 0;
        for (var i = 0; i < candidates.Length; i++)
        {
            inputs.Add(context.ReadSpeculativeRegister(candidates[i], ev, out var isSpec));
            if (isSpec)
            {
                specMask |= 1u << i;
            }
        }

        return MachineOperation.Create(
            context.NextOperation(),
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Return,
            inputs.ToImmutable(),
            attributes: attrs,
            evidence: ev,
            speculativeInputMask: specMask);
    }

    private static MachineOperation CreateOpaque(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        string reason)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, "opaque");
        var opId = context.NextOperation();
        var attrs = Attributes(instruction, "opaque");
        attrs["reason"] = reason;
        var touchesMem = instruction.Operands.Any(o => o.Kind == OperandKind.Memory);
        var dst = instruction.Operands.FirstOrDefault()?.Register;
        var inputs = context.ReadOperands(instruction.Operands.Skip(dst is not null ? 1 : 0), ev);
        var outputs = dst is not null ? context.WriteRegisters([dst], opId, ev) : ImmutableArray<ValueId>.Empty;
        attrs["clobbers"] = dst?.CanonicalName ?? "none";
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Opaque,
            inputs, outputs,
            memoryInput: touchesMem ? context.Memory : null,
            memoryOutput: touchesMem ? context.AdvanceMemory() : null,
            memoryRegion: touchesMem ? Arm32LiftContext.GetMemoryRegion(instruction) : null,
            attributes: attrs, evidence: ev);
    }

    private static void SetFlowAttributes(
        IDictionary<string, string> attributes,
        IEnumerable<Arm64ControlFlowEdge> outgoing)
    {
        var edges = outgoing.ToArray();
        attributes["edges"] = string.Join(",", edges.Select(edge => edge.Kind.ToString()));
        if (edges.Any(edge => edge.IsNoReturn))
        {
            attributes["noreturn"] = "true";
        }
    }
}
