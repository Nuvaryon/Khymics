using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

internal static partial class X64LiftSemantics
{
    private static MachineOperation LiftControlFlow(
        X64LiftContext context,
        DecodedInstruction instruction,
        string mnem,
        ImmutableArray<Arm64ControlFlowEdge> outgoing)
    {
        var flow = X64InstructionFlowClassifier.Instance.Classify(instruction);
        return flow switch
        {
            MachineFlowKind.Trap => CreateSimple(context, instruction, MachineOpcode.Opaque, "trap"),
            MachineFlowKind.Conditional => CreateConditionalBranch(context, instruction, outgoing),
            MachineFlowKind.DirectBranch => CreateBranch(context, instruction, outgoing, indirect: false),
            MachineFlowKind.IndirectBranch => CreateBranch(context, instruction, outgoing, indirect: true),
            MachineFlowKind.DirectCall => CreateCall(context, instruction, outgoing, indirect: false),
            MachineFlowKind.IndirectCall => CreateCall(context, instruction, outgoing, indirect: true),
            MachineFlowKind.Return => CreateReturn(context, instruction),
            _ => CreateOpaque(context, instruction, $"无法分类的 x64 控制流指令 {mnem}")
        };
    }

    private static MachineOperation CreateConditionalBranch(
        X64LiftContext context,
        DecodedInstruction instruction,
        ImmutableArray<Arm64ControlFlowEdge> outgoing)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "conditional-branch");
        var attrs = Attributes(instruction, "conditional-branch");
        SetFlowAttributes(attrs, outgoing);
        attrs["true-edge"] = "branch-target";
        attrs["false-edge"] = "fallthrough";
        return MachineOperation.Create(
            context.NextOperation(),
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.ConditionalBranch,
            [context.ReadFlags(ev)],
            attributes: attrs,
            evidence: ev);
    }

    private static MachineOperation CreateBranch(
        X64LiftContext context,
        DecodedInstruction instruction,
        ImmutableArray<Arm64ControlFlowEdge> outgoing,
        bool indirect)
    {
        var tailCall = outgoing.Any(edge => edge.Kind == Arm64ControlFlowEdgeKind.TailCall);
        var family = tailCall ? "tail-call" : indirect ? "indirect-branch" : "branch";
        var ev = X64LiftContext.EvidenceFor(instruction, family);
        var attrs = Attributes(instruction, family);
        attrs["indirect"] = indirect ? "true" : "false";
        SetFlowAttributes(attrs, outgoing);

        var inputs = ImmutableArray.CreateBuilder<ValueId>();
        uint specMask = 0;
        if (tailCall)
        {
            attrs["abi"] = context.Method.Abi.CallingConvention;
            attrs["argument-registers"] = context.IsWin64
                ? "rcx,rdx,r8,r9,xmm0-xmm3"
                : "rdi,rsi,rdx,rcx,r8,r9,xmm0-xmm7";
            inputs.AddRange(context.ReadCallArguments(ev, out specMask));
        }

        if (indirect && instruction.Operands.Length > 0)
        {
            attrs["target-input-index"] = inputs.Count.ToString(CultureInfo.InvariantCulture);
            inputs.Add(ReadSourceOperand(context, instruction, instruction.Operands[0], 64, ev));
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
            speculativeInputMask: specMask);
    }

    private static MachineOperation CreateCall(
        X64LiftContext context,
        DecodedInstruction instruction,
        ImmutableArray<Arm64ControlFlowEdge> outgoing,
        bool indirect)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "call");
        var opId = context.NextOperation();
        var attrs = Attributes(instruction, "call");
        attrs["indirect"] = indirect ? "true" : "false";
        attrs["abi"] = context.Method.Abi.CallingConvention;
        SetFlowAttributes(attrs, outgoing);

        if (context.IsWin64)
        {
            attrs["clobbers"] = "rax,rcx,rdx,r8-r11,xmm0-xmm5,rflags,memory";
            attrs["argument-registers"] = "rcx,rdx,r8,r9,xmm0-xmm3";
            attrs["result-registers"] = "rax,xmm0";
        }
        else
        {
            attrs["clobbers"] = "rax,rcx,rdx,rsi,rdi,r8-r11,xmm0-xmm15,rflags,memory";
            attrs["argument-registers"] = "rdi,rsi,rdx,rcx,r8,r9,xmm0-xmm7";
            attrs["result-registers"] = "rax,rdx,xmm0";
        }

        var memIn = context.Memory;
        var memOut = context.AdvanceMemory();
        var inputs = context.ReadCallArguments(ev, out var specMask).ToBuilder();
        if (indirect && instruction.Operands.Length > 0)
        {
            attrs["target-input-index"] = inputs.Count.ToString(CultureInfo.InvariantCulture);
            inputs.Add(ReadSourceOperand(context, instruction, instruction.Operands[0], 64, ev));
        }

        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Call,
            inputs.ToImmutable(),
            context.ClobberCallerSaved(opId, ev),
            memIn, memOut, MemoryRegion.UnknownHeap,
            attrs, ev, speculativeInputMask: specMask);
    }

    private static MachineOperation CreateReturn(X64LiftContext context, DecodedInstruction instruction)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "return");
        var attrs = Attributes(instruction, "return");
        ImmutableArray<ValueId> returnInputs;
        uint specMask = 0;
        if (context.ReturnsVoid)
        {
            returnInputs = [];
        }
        else
        {
            var abi = X64AbiClassifier.For(context.Method.Abi);
            var candidates = abi.ReturnCandidateRegisters;
            attrs["return-register-candidates"] = context.IsWin64 ? "rax,xmm0" : "rax,rdx,xmm0,xmm1";

            var inputs = ImmutableArray.CreateBuilder<ValueId>(candidates.Count);
            for (var i = 0; i < candidates.Count; i++)
            {
                inputs.Add(context.ReadSpeculativeRegister(candidates[i], ev, out var isSpec));
                if (isSpec && i < 32)
                {
                    specMask |= 1u << i;
                }
            }

            returnInputs = inputs.ToImmutable();
        }

        // `ret imm16` also pops `imm16` extra bytes from stack in addition to return address
        var stackAdjust = 8L + (instruction.Operands.FirstOrDefault()?.Immediate ?? 0L);
        var rspIn = context.ReadRegister(X64RegisterModel.Gpr64(4), ev);
        var rspOpId = context.NextOperation();
        context.EmitPreOperation(MachineOperation.Create(
            rspOpId, instruction.Address, 0, "ret.sp", MachineOpcode.Add,
            [rspIn, context.Constant((ulong)stackAdjust, 64, ev)],
            context.WriteRegisters([X64RegisterModel.Gpr64(4)], rspOpId, ev),
            attributes: new Dictionary<string, string>(StringComparer.Ordinal) { ["synthetic-micro-op"] = "true" },
            evidence: ev));

        return MachineOperation.Create(
            context.NextOperation(),
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Return,
            returnInputs,
            attributes: attrs,
            evidence: ev,
            speculativeInputMask: specMask);
    }

    private static MachineOperation CreateOpaque(
        X64LiftContext context,
        DecodedInstruction instruction,
        string reason)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "opaque");
        var opId = context.NextOperation();
        var attrs = Attributes(instruction, "opaque");
        attrs["reason"] = reason;
        var touchesMem = instruction.Operands.Any(o => o.Kind == OperandKind.Memory);
        var dst = instruction.Operands.FirstOrDefault()?.Register;
        var inputs = ImmutableArray.CreateBuilder<ValueId>();
        foreach (var op in instruction.Operands.Skip(dst is not null ? 1 : 0))
        {
            inputs.Add(ReadSourceOperand(context, instruction, op, 64, ev));
        }

        var outputs = dst is not null ? context.WriteRegisters([dst], opId, ev) : ImmutableArray<ValueId>.Empty;
        attrs["clobbers"] = dst?.CanonicalName ?? "none";
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Opaque, inputs.ToImmutable(), outputs,
            memoryInput: touchesMem ? context.Memory : null,
            memoryOutput: touchesMem ? context.AdvanceMemory() : null,
            memoryRegion: touchesMem ? X64LiftContext.GetMemoryRegion(instruction.Operands.FirstOrDefault(o => o.Kind == OperandKind.Memory)?.Memory) : null,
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
