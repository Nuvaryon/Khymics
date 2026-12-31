using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public enum SsaDefinitionKind
{
    Input,
    Constant,
    Undef,
    Operation,
    Phi
}

public sealed record SsaDefinition(
    SsaValueId Value,
    SsaDefinitionKind Kind,
    BlockId Block,
    OperationId? Operation,
    string Variable);

public sealed record SsaUse(
    SsaValueId Value,
    BlockId Block,
    OperationId Operation,
    int InputIndex,
    bool IsPhi,
    BlockId? PhiPredecessor = null);

public sealed class SsaBuildResult
{
    internal SsaBuildResult(
        SsaMethod method,
        ControlFlowGraph controlFlow,
        DominanceInfo dominance,
        Mem2RegResult mem2Reg,
        ImmutableDictionary<SsaValueId, SsaDefinition> definitions,
        ImmutableDictionary<SsaValueId, ImmutableArray<SsaUse>> uses,
        ImmutableDictionary<SsaValueId, ulong> constants,
        ImmutableDictionary<OperationId, MachineOperation> sourceOperations,
        ImmutableDictionary<ValueId, SsaValueId> machineValues)
    {
        Method = method;
        ControlFlow = controlFlow;
        Dominance = dominance;
        Mem2Reg = mem2Reg;
        Definitions = definitions;
        Uses = uses;
        Constants = constants;
        SourceOperations = sourceOperations;
        MachineValues = machineValues;
    }

    public SsaMethod Method { get; }

    public ControlFlowGraph ControlFlow { get; }

    public DominanceInfo Dominance { get; }

    public Mem2RegResult Mem2Reg { get; }

    public ImmutableDictionary<SsaValueId, SsaDefinition> Definitions { get; }

    public ImmutableDictionary<SsaValueId, ImmutableArray<SsaUse>> Uses { get; }

    public ImmutableDictionary<SsaValueId, ulong> Constants { get; }

    public ImmutableDictionary<OperationId, MachineOperation> SourceOperations { get; }

    public ImmutableDictionary<ValueId, SsaValueId> MachineValues { get; }
}

internal sealed record PlannedUse(string Variable, ValueId? DirectValue);

/// <summary>
/// <paramref name="IsKill"/>：这条“定义”只是把寄存器打成未定义（调用破坏 caller-saved），
/// 不承载结果，因此进 <see cref="SsaOperation.Kills"/> 而不是 Outputs。
/// </summary>
internal sealed record PlannedDefinition(
    string Variable,
    ValueId? MachineValue,
    bool IsKill = false);

internal sealed record PlannedOperation(
    BlockId Block,
    MachineOperation Source,
    MachineOpcode Opcode,
    ImmutableArray<PlannedUse> Uses,
    ImmutableArray<PlannedDefinition> Definitions);

internal sealed class MutableSsaOperation(
    OperationId sourceOperation,
    MachineOpcode opcode,
    EvidenceSet evidence,
    ImmutableDictionary<string, string>? attributes = null)
{
    public OperationId SourceOperation { get; } = sourceOperation;

    public MachineOpcode Opcode { get; } = opcode;

    public List<SsaValueId> Inputs { get; } = [];

    public List<SsaValueId> Outputs { get; } = [];

    public List<SsaValueId> Kills { get; } = [];

    public Dictionary<BlockId, SsaValueId> PhiInputs { get; } = [];

    public MemoryId? MemoryInput { get; init; }

    public MemoryId? MemoryOutput { get; init; }

    public ulong Address { get; init; }

    public MemoryRegion? MemoryRegion { get; init; }

    public OperandModifier InputModifier { get; init; }

    public uint SpeculativeInputMask { get; init; }

    public EvidenceSet Evidence { get; } = evidence;

    public ImmutableDictionary<string, string> Attributes { get; } =
        attributes ?? ImmutableDictionary<string, string>.Empty;
}
