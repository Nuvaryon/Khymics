using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Disassembly;

public enum MachineFlowKind
{
    Normal,
    Conditional,
    DirectBranch,
    IndirectBranch,
    DirectCall,
    IndirectCall,
    Return,
    Trap
}

/// <summary>
/// 架构无关的机器指令控制流分类器接口：供 <see cref="ControlFlowGraphBuilder"/> 与 <see cref="NoReturnAnalysis"/>
/// 对 ARM64 / ARM32 / x64 等指令集做统一分块与边构建。
/// </summary>
public interface IInstructionFlowClassifier
{
    TargetArchitecture Architecture { get; }

    MachineFlowKind Classify(DecodedInstruction instruction);

    ulong? GetTarget(DecodedInstruction instruction);

    bool IsIndirectTailCall(IReadOnlyList<DecodedInstruction> blockInstructions) => false;
}

public sealed class Arm64InstructionFlowClassifier : IInstructionFlowClassifier
{
    public static Arm64InstructionFlowClassifier Instance { get; } = new();

    public TargetArchitecture Architecture => TargetArchitecture.Arm64;

    public MachineFlowKind Classify(DecodedInstruction instruction)
    {
        ArgumentNullException.ThrowIfNull(instruction);
        var mnemonic = instruction.NormalizedMnemonic;
        if (mnemonic is "brk" or "udf")
        {
            return MachineFlowKind.Trap;
        }

        return Arm64InstructionClassifier.Classify(instruction) switch
        {
            Arm64FlowInstructionKind.Conditional => MachineFlowKind.Conditional,
            Arm64FlowInstructionKind.DirectBranch => MachineFlowKind.DirectBranch,
            Arm64FlowInstructionKind.IndirectBranch => MachineFlowKind.IndirectBranch,
            Arm64FlowInstructionKind.DirectCall => MachineFlowKind.DirectCall,
            Arm64FlowInstructionKind.IndirectCall => MachineFlowKind.IndirectCall,
            Arm64FlowInstructionKind.Return => MachineFlowKind.Return,
            _ => MachineFlowKind.Normal
        };
    }

    public ulong? GetTarget(DecodedInstruction instruction) =>
        Arm64InstructionClassifier.GetTarget(instruction);

    public bool IsIndirectTailCall(IReadOnlyList<DecodedInstruction> blockInstructions) =>
        ControlFlowGraphBuilder.BranchesThroughFunctionPointer(blockInstructions);
}
