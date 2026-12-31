using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

internal static partial class Arm64LiftSemantics
{
    private static MachineOperation LiftControlFlow(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        ImmutableArray<Arm64ControlFlowEdge> outgoing)
    {
        var flow = Arm64InstructionClassifier.Classify(instruction);
        return flow switch
        {
            Arm64FlowInstructionKind.Conditional =>
                CreateConditionalBranch(context, instruction, outgoing),
            Arm64FlowInstructionKind.DirectBranch =>
                CreateBranch(context, instruction, outgoing, false),
            Arm64FlowInstructionKind.IndirectBranch =>
                CreateBranch(context, instruction, outgoing, true),
            Arm64FlowInstructionKind.DirectCall =>
                CreateCall(context, instruction, outgoing, false),
            Arm64FlowInstructionKind.IndirectCall =>
                CreateCall(context, instruction, outgoing, true),
            Arm64FlowInstructionKind.Return =>
                CreateReturn(context, instruction),
            _ => CreateOpaque(context, instruction, "无法分类的控制流指令")
        };
    }

    private static MachineOperation CreateConditionalBranch(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        ImmutableArray<Arm64ControlFlowEdge> outgoing)
    {
        var evidence = Arm64LiftContext.EvidenceFor(instruction, "conditional-branch");
        var mnemonic = instruction.NormalizedMnemonic;
        var isFlagBranch = mnemonic.StartsWith("b.", StringComparison.Ordinal)
            || mnemonic.StartsWith("bc.", StringComparison.Ordinal);
        var conditionOperands = isFlagBranch
            ? Enumerable.Empty<Operand>()
            : mnemonic is "tbz" or "tbnz"
                ? instruction.Operands.Take(2)
                : instruction.Operands.Take(1);
        var inputs = context.ReadOperands(conditionOperands, evidence).ToBuilder();
        if (isFlagBranch)
        {
            inputs.Insert(0, context.ReadFlags(evidence));
        }

        var attributes = Attributes(instruction, "conditional-branch");
        SetFlowAttributes(attributes, outgoing);
        attributes["true-edge"] = "branch-target";
        attributes["false-edge"] = "fallthrough";
        return MachineOperation.Create(
            context.NextOperation(),
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.ConditionalBranch,
            inputs,
            attributes: attributes,
            evidence: evidence);
    }

    private static MachineOperation CreateBranch(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        ImmutableArray<Arm64ControlFlowEdge> outgoing,
        bool indirect)
    {
        var tailCall = outgoing.Any(edge => edge.Kind == Arm64ControlFlowEdgeKind.TailCall);
        var family = tailCall ? "tail-call" : indirect ? "indirect-branch" : "branch";
        var evidence = Arm64LiftContext.EvidenceFor(instruction, family);
        var attributes = Attributes(instruction, family);
        attributes["indirect"] = indirect ? "true" : "false";
        SetFlowAttributes(attributes, outgoing);
        var inputs = ImmutableArray.CreateBuilder<ValueId>();
        uint speculativeMask = 0;
        if (tailCall)
        {
            attributes["abi"] = context.Method.Abi.CallingConvention;
            attributes["argument-registers"] = "x0-x7,v0-v7,x8";
            inputs.AddRange(context.ReadCallArguments(evidence, out speculativeMask));
        }

        if (indirect)
        {
            attributes["target-input-index"] = inputs.Count.ToString();
            inputs.AddRange(context.ReadOperands(instruction.Operands, evidence));
        }
        return MachineOperation.Create(
            context.NextOperation(),
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            tailCall
                ? MachineOpcode.TailCall
                : indirect ? MachineOpcode.IndirectBranch : MachineOpcode.Branch,
            inputs,
            memoryInput: tailCall ? context.Memory : null,
            memoryRegion: tailCall ? MemoryRegion.UnknownHeap : null,
            attributes: attributes,
            evidence: evidence,
            speculativeInputMask: speculativeMask);
    }

    private static MachineOperation CreateCall(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        ImmutableArray<Arm64ControlFlowEdge> outgoing,
        bool indirect)
    {
        var evidence = Arm64LiftContext.EvidenceFor(instruction, "call");
        var operation = context.NextOperation();
        var attributes = Attributes(instruction, "call");
        attributes["indirect"] = indirect ? "true" : "false";
        attributes["abi"] = context.Method.Abi.CallingConvention;
        SetFlowAttributes(attributes, outgoing);
        // 空方法在 il2cpp 里常被收成镜像里共用的一条 ret。bl 过去只改 x30，
        // 寄存器和内存都还在。按 AAPCS64 毁掉 v0–v7 会把调用前算好的向量
        // 变成 live-in，后面的栈槽再读出来就只剩 load.compound。
        if (!indirect && IsEmptyRetCallee(context, instruction))
        {
            var emptyKind = instruction.BranchTarget is { } target && context.ClassifyEmptyRet is not null
                ? context.ClassifyEmptyRet(target)
                : EmptyRetCallKind.Void;
            if (emptyKind == EmptyRetCallKind.IdentityGp)
            {
                var x0 = new Register("x0", 64, RegisterClass.GeneralPurpose, 0);
                attributes["clobbers"] = "x30";
                attributes["argument-registers"] = "x0";
                attributes["result-registers"] = "x0";
                attributes["memory.effects"] = "none";
                return MachineOperation.Create(
                    operation,
                    instruction.Address,
                    instruction.Size,
                    instruction.Mnemonic,
                    MachineOpcode.Call,
                    inputs: [context.ReadRegister(x0, evidence)],
                    outputs: context.WriteRegisters(
                        [x0, new Register("x30", 64, RegisterClass.GeneralPurpose, 30)],
                        operation,
                        evidence),
                    attributes: attributes,
                    evidence: evidence);
            }

            if (emptyKind == EmptyRetCallKind.IdentityFp)
            {
                var v0 = new Register("v0", 128, RegisterClass.Vector, 0);
                attributes["clobbers"] = "x30";
                attributes["argument-registers"] = "x0-x7,v0-v7,x8";
                attributes["result-registers"] = "v0";
                attributes["memory.effects"] = "none";
                return MachineOperation.Create(
                    operation,
                    instruction.Address,
                    instruction.Size,
                    instruction.Mnemonic,
                    MachineOpcode.Call,
                    inputs: context.ReadCallArguments(evidence, out var identitySpeculativeMask),
                    outputs: context.WriteRegisters(
                        [v0, new Register("x30", 64, RegisterClass.GeneralPurpose, 30)],
                        operation,
                        evidence),
                    attributes: attributes,
                    evidence: evidence,
                    speculativeInputMask: identitySpeculativeMask);
            }

            attributes["clobbers"] = "x30";
            attributes["result-registers"] = "none";
            attributes["empty-ret"] = "true";
            attributes["memory.effects"] = "none";
            return MachineOperation.Create(
                operation,
                instruction.Address,
                instruction.Size,
                instruction.Mnemonic,
                MachineOpcode.Call,
                outputs: context.WriteRegisters(
                    [new Register("x30", 64, RegisterClass.GeneralPurpose, 30)],
                    operation,
                    evidence),
                attributes: attributes,
                evidence: evidence);
        }

        var memoryInput = context.Memory;
        var memoryOutput = context.AdvanceMemory();
        attributes["clobbers"] = "x0-x18,x30,v0-v7,v16-v31,nzcv,memory";
        attributes["clobbers-high64"] = "v8-v15";
        attributes["argument-registers"] = "x0-x7,v0-v7,x8";
        // 调用的输出里只有 ABI 返回寄存器承载值，其余都是 caller-saved 被破坏后的垃圾。
        // 两者必须分开：把 clobber 当成"本方法算出来的值"会让调用后的残值继续传播。
        attributes["result-registers"] = "x0,v0";
        var inputs = context.ReadCallArguments(evidence, out var speculativeMask).ToBuilder();
        if (indirect)
        {
            attributes["target-input-index"] = inputs.Count.ToString();
            inputs.AddRange(context.ReadOperands(instruction.Operands, evidence));
        }
        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Call,
            inputs,
            context.ClobberCallerSaved(operation, evidence),
            memoryInput,
            memoryOutput,
            MemoryRegion.UnknownHeap,
            attributes,
            evidence,
            speculativeInputMask: speculativeMask);
    }

    /// <summary><c>RET X30</c>。空方法、被链接器合并的桩都是这一条。</summary>
    private const uint RetX30 = 0xD65F03C0;

    /// <summary><c>NOP</c> 及 ARMv8.5 <c>BTI [c|j|jc]</c> 序言，不碰任何寄存器或内存。</summary>
    private static bool IsHarmlessPrologueHint(uint word) =>
        word is 0xD503201Fu or 0xD503241Fu or 0xD503245Fu or 0xD503249Fu or 0xD50324DFu;

    private static bool IsEmptyRetCallee(
        Arm64LiftContext context,
        DecodedInstruction instruction)
    {
        if (context.ReadInstruction is not { } read
            || instruction.BranchTarget is not { } target)
        {
            return false;
        }

        try
        {
            var first = read(target);
            if (first == RetX30)
            {
                return true;
            }

            // ARMv8.5 BTI 构建下空桩为 `bti c; ret`（或 `nop; ret`），两指令同样只写 x30、不破坏 caller-saved。
            return first is { } w0
                && IsHarmlessPrologueHint(w0)
                && read(unchecked(target + 4)) == RetX30;
        }
        catch (InvalidDataException)
        {
            return false;
        }
    }

    private static MachineOperation CreateReturn(
        Arm64LiftContext context,
        DecodedInstruction instruction)
    {
        var evidence = Arm64LiftContext.EvidenceFor(instruction, "return");
        var attributes = Attributes(instruction, "return");
        attributes["return-address-register"] = instruction.Operands
            .FirstOrDefault(operand => operand.Kind == OperandKind.Register)
            ?.Register?.CanonicalName ?? "x30";
        if (context.ReturnsVoid)
        {
            return MachineOperation.Create(
                context.NextOperation(),
                instruction.Address,
                instruction.Size,
                instruction.Mnemonic,
                MachineOpcode.Return,
                [],
                attributes: attributes,
                evidence: evidence);
        }

        // x0 / v0 / x8 的下标保持 0 / 1 / 2，已有 sret 与标量返回不能动。
        // HFA 后几个 lane 接在后面：v1=3、v2=4、v3=5。不是改调用的 16 寄存器模型。
        // 9–16 字节的非 HFA 值类型按 AAPCS64 用 x0+x1 返回，x1 是下标 6。
        attributes["return-register-candidates"] = "x0,v0,x8,v1,v2,v3,x1";
        ImmutableArray<ValueId> inputs =
        [
            context.ReadSpeculativeRegister(
                new Register("x0", 64, RegisterClass.GeneralPurpose, 0),
                evidence,
                out var spec0),
            context.ReadSpeculativeRegister(
                new Register("v0", 128, RegisterClass.Vector, 0),
                evidence,
                out var spec1),
            context.ReadSpeculativeRegister(
                new Register("x8", 64, RegisterClass.GeneralPurpose, 8),
                evidence,
                out var spec2),
            context.ReadSpeculativeRegister(
                new Register("v1", 128, RegisterClass.Vector, 1),
                evidence,
                out var spec3),
            context.ReadSpeculativeRegister(
                new Register("v2", 128, RegisterClass.Vector, 2),
                evidence,
                out var spec4),
            context.ReadSpeculativeRegister(
                new Register("v3", 128, RegisterClass.Vector, 3),
                evidence,
                out var spec5),
            context.ReadSpeculativeRegister(
                new Register("x1", 64, RegisterClass.GeneralPurpose, 1),
                evidence,
                out var spec6)
        ];
        uint speculativeMask =
            (spec0 ? 1u << 0 : 0u)
            | (spec1 ? 1u << 1 : 0u)
            | (spec2 ? 1u << 2 : 0u)
            | (spec3 ? 1u << 3 : 0u)
            | (spec4 ? 1u << 4 : 0u)
            | (spec5 ? 1u << 5 : 0u)
            | (spec6 ? 1u << 6 : 0u);
        return MachineOperation.Create(
            context.NextOperation(),
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Return,
            inputs,
            attributes: attributes,
            evidence: evidence,
            speculativeInputMask: speculativeMask);
    }

    private static MachineOperation CreateOpaque(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        string reason)
    {
        var evidence = Arm64LiftContext.EvidenceFor(instruction, "opaque");
        var operation = context.NextOperation();
        var mnemonic = instruction.NormalizedMnemonic;
        var touchesMemory = instruction.Operands.Any(op => op.Kind == OperandKind.Memory);
        var isStoreLike = mnemonic.StartsWith("st", StringComparison.Ordinal);
        // 存储类未建模指令（如 st2/st3/st4）绝不能把 Operands[0] 当作被覆盖的目的寄存器！
        var primaryDestinations = isStoreLike ? ImmutableArray<Register>.Empty : DestinationRegisters(instruction, 1);
        var destinationBuilder = ImmutableArray.CreateBuilder<Register>();
        destinationBuilder.AddRange(primaryDestinations);
        AddWriteBackRegister(instruction, destinationBuilder);
        var destination = destinationBuilder.ToImmutable();
        var attributes = Attributes(instruction, "opaque");
        attributes["reason"] = reason;
        if (HasWriteBack(instruction))
        {
            attributes["writeback"] = "true";
        }

        attributes["clobbers"] = destination.Length == 0
            ? "none"
            : string.Join(",", destination.Select(register => register.CanonicalName));
        MemoryId? memoryInput = touchesMemory ? context.Memory : null;
        MemoryId? memoryOutput = touchesMemory && isStoreLike ? context.AdvanceMemory() : null;
        MemoryRegion? region = touchesMemory ? Arm64LiftContext.GetMemoryRegion(instruction) : null;
        // 仅有一个寄存器操作数的未建模指令（如单源原地修改）必须保留对该寄存器的读，避免生成 0 输入覆盖写。
        var readAllOperands = primaryDestinations.Length == 0
            || (primaryDestinations.Length == 1 && instruction.Operands.Length == 1);
        var inputs = context.ReadOperands(
            readAllOperands ? instruction.Operands : instruction.Operands.Skip(primaryDestinations.Length),
            evidence);
        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Opaque,
            inputs,
            context.WriteRegisters(destination, operation, evidence),
            memoryInput: memoryInput,
            memoryOutput: memoryOutput,
            memoryRegion: region,
            attributes: attributes,
            evidence: evidence);
    }

    private static void SetFlowAttributes(
        IDictionary<string, string> attributes,
        IEnumerable<Arm64ControlFlowEdge> outgoing)
    {
        var edges = outgoing.ToArray();
        attributes["edges"] = string.Join(
            ",",
            edges.Select(edge => edge.Kind.ToString()));
        if (edges.Any(edge => edge.IsNoReturn))
        {
            attributes["noreturn"] = "true";
        }
    }
}
