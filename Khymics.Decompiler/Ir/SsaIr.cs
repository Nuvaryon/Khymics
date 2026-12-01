using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Ir;

public readonly record struct SsaValueId(int Id)
{
    public override string ToString() => $"s{Id}";
}

public sealed record PhiInput(BlockId Predecessor, SsaValueId Value);

public sealed record SsaValue(
    SsaValueId Id,
    int Width,
    TypeConstraint Type,
    string Variable,
    int Version,
    EvidenceSet Evidence,
    ulong? Constant = null,
    BlockId? LandingPadBlock = null);

public sealed record SsaOperation(
    OperationId SourceOperation,
    MachineOpcode Opcode,
    ImmutableArray<SsaValueId> Inputs,
    ImmutableArray<SsaValueId> Outputs,
    ImmutableArray<PhiInput> PhiInputs,
    MemoryId? MemoryInput,
    MemoryId? MemoryOutput,
    EvidenceSet Evidence,
    ImmutableDictionary<string, string>? Attributes = null,
    /// <summary>
    /// 被这条操作破坏但不承载结果的寄存器。调用会毁掉全部 caller-saved，可只有 ABI
    /// 返回寄存器带回值；把两者都塞进 <see cref="Outputs"/> 会让调用后的残值以“本方法
    /// 算出来的值”的身份继续传播。kill 参与 SSA 版本栈（后续读到的是“调用后未定义”，
    /// 而不是过时的入口活入值），但不产生赋值语句。
    /// </summary>
    ImmutableArray<SsaValueId> Kills = default)
{
    public ImmutableArray<SsaValueId> Kills { get; init; } =
        Kills.IsDefault ? [] : Kills;

    /// <summary>来源机器指令的虚拟地址（Phi 或合成操作为 0）。</summary>
    public ulong Address { get; init; }

    /// <summary>来源访存操作的内存区域分类（保留自 <see cref="MachineOperation.MemoryRegion"/>）。</summary>
    public MemoryRegion? MemoryRegion { get; init; }

    /// <summary>第二源寄存器上的结构化移位/扩展修饰（保留自 <see cref="MachineOperation.InputModifier"/>）。</summary>
    public OperandModifier InputModifier { get; init; }
}

public sealed record SsaBlock(
    BlockId Id,
    ImmutableArray<SsaOperation> Operations,
    ImmutableArray<BlockId> Predecessors,
    ImmutableArray<BlockId> Successors,
    ImmutableArray<ControlFlowEdge> Edges = default)
{
    public ImmutableArray<ControlFlowEdge> Edges { get; init; } =
        Edges.IsDefault ? [] : Edges;
}

public sealed class SsaMethod(
    MethodKey method,
    BlockId entryBlock,
    ulong? entryAddress = null)
{
    private readonly Dictionary<BlockId, SsaBlock> _blocks = [];
    private readonly Dictionary<SsaValueId, SsaValue> _values = [];

    public MethodKey Method { get; } = method;

    public BlockId EntryBlock { get; } = entryBlock;

    public ulong? EntryAddress { get; } = entryAddress;

    public IReadOnlyDictionary<BlockId, SsaBlock> Blocks => _blocks;

    public IReadOnlyDictionary<SsaValueId, SsaValue> Values => _values;

    public DiagnosticBag Diagnostics { get; } = new();

    /// <summary>挂在 SSA 方法上的实时 7 分区字节精确 MemorySSA（由 <see cref="Pipeline.DefaultSsaAnalysisStage"/> 构造）。</summary>
    public Analysis.BytePartitionedMemorySsa? PartitionedMemory { get; set; }

    public void AddBlock(SsaBlock block) => _blocks.Add(block.Id, block);

    public void AddValue(SsaValue value) => _values.Add(value.Id, value);
}
