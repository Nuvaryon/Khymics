using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Ir;

public readonly record struct ValueId(int Id)
{
    public override string ToString() => $"v{Id}";
}

public readonly record struct OperationId(int Id)
{
    public override string ToString() => $"op{Id}";
}

public readonly record struct BlockId(int Id)
{
    public override string ToString() => $"b{Id}";
}

public readonly record struct MemoryId(int Id)
{
    public override string ToString() => $"m{Id}";
}

public enum MachineValueKind
{
    Constant,
    RegisterInput,
    OperationResult,
    Undef
}

public sealed record MachineValue(
    ValueId Id,
    int Width,
    MachineValueKind Kind,
    ulong? Constant = null,
    string? Register = null,
    OperationId? Definition = null,
    string? Reason = null,
    EvidenceSet? Evidence = null);

public enum MachineOpcode
{
    Nop,
    Copy,
    Add,
    Subtract,
    Multiply,
    SignedDivide,
    UnsignedDivide,
    And,
    Or,
    Xor,
    ShiftLeft,
    LogicalShiftRight,
    ArithmeticShiftRight,
    SignExtend,
    ZeroExtend,
    Truncate,
    BitCast,
    Piece,
    Subpiece,
    FloatAdd,
    FloatSubtract,
    FloatNegate,
    FloatMultiply,
    FloatDivide,
    FloatCompare,
    FloatConvert,
    Compare,
    Select,
    Address,
    Load,
    Store,
    Call,
    TailCall,
    Return,
    Branch,
    ConditionalBranch,
    IndirectBranch,
    Phi,
    Opaque
}

public enum OperandShiftKind
{
    None = 0,
    Lsl,
    Lsr,
    Asr,
    Ror,
    Sxtb,
    Sxth,
    Sxtw,
    Sxtx,
    Uxtb,
    Uxth,
    Uxtw,
    Uxtx
}

/// <summary>
/// 结构化的源寄存器移位/符号扩展修饰（如 ARM64 的 <c>lsl #3</c>、<c>sxtw #2</c>）。
/// 直接挂载在 <see cref="MachineOperation"/> 与 <see cref="SsaOperation"/> 上，
/// 消除下游 pass 解析原始汇编文本 <c>operand-text</c> 的脆弱耦合。
/// </summary>
public readonly record struct OperandModifier(OperandShiftKind Kind, int Amount = 0)
{
    public static OperandModifier None => default;

    public bool IsNone => Kind == OperandShiftKind.None || (Kind == OperandShiftKind.Lsl && Amount == 0);
}

public enum MemoryRegion
{
    Stack,
    ObjectField,
    StaticField,
    Global,
    UnknownHeap
}

public sealed record MachineOperation(
    OperationId Id,
    ulong Address,
    int InstructionSize,
    string Mnemonic,
    MachineOpcode Opcode,
    ImmutableArray<ValueId> Inputs,
    ImmutableArray<ValueId> Outputs,
    MemoryId? MemoryInput,
    MemoryId? MemoryOutput,
    MemoryRegion? MemoryRegion,
    ImmutableDictionary<string, string> Attributes,
    EvidenceSet Evidence)
{
    /// <summary>第二源寄存器上的结构化移位/扩展修饰（无修饰时为 <see cref="OperandModifier.None"/>）。</summary>
    public OperandModifier InputModifier { get; init; }

    public static MachineOperation Create(
        OperationId id,
        ulong address,
        int instructionSize,
        string mnemonic,
        MachineOpcode opcode,
        IEnumerable<ValueId>? inputs = null,
        IEnumerable<ValueId>? outputs = null,
        MemoryId? memoryInput = null,
        MemoryId? memoryOutput = null,
        MemoryRegion? memoryRegion = null,
        IEnumerable<KeyValuePair<string, string>>? attributes = null,
        EvidenceSet? evidence = null,
        OperandModifier inputModifier = default) =>
        new(
            id,
            address,
            instructionSize,
            mnemonic,
            opcode,
            inputs?.ToImmutableArray() ?? [],
            outputs?.ToImmutableArray() ?? [],
            memoryInput,
            memoryOutput,
            memoryRegion,
            attributes?.ToImmutableDictionary(StringComparer.Ordinal)
                ?? ImmutableDictionary<string, string>.Empty,
            evidence ?? EvidenceSet.Empty)
        {
            InputModifier = inputModifier
        };
}

public enum ControlFlowEdgeKind
{
    FallThrough,
    True,
    False,
    Direct,
    Indirect,
    Exception
}

public sealed record ControlFlowEdge(
    BlockId Source,
    BlockId? Target,
    ControlFlowEdgeKind Kind,
    ulong? NativeTarget = null,
    bool? IsCleanupOnly = null,
    ulong? ExceptionActionOffset = null);

public sealed class MachineBasicBlock(BlockId id, ulong startAddress)
{
    private readonly List<MachineOperation> _operations = [];
    private readonly List<ControlFlowEdge> _successors = [];

    public BlockId Id { get; } = id;

    public ulong StartAddress { get; } = startAddress;

    public IReadOnlyList<MachineOperation> Operations => _operations;

    public IReadOnlyList<ControlFlowEdge> Successors => _successors;

    public void Add(MachineOperation operation) => _operations.Add(operation);

    public void AddEdge(ControlFlowEdge edge)
    {
        if (edge.Source != Id)
        {
            throw new ArgumentException("控制流边的源块不匹配。", nameof(edge));
        }

        _successors.Add(edge);
    }
}

public sealed class MachineMethod(
    MethodKey method,
    ulong entryAddress,
    TargetAbi abi)
{
    private readonly Dictionary<BlockId, MachineBasicBlock> _blocks = [];
    private readonly Dictionary<ValueId, MachineValue> _values = [];

    public MethodKey Method { get; } = method;

    public ulong EntryAddress { get; } = entryAddress;

    public TargetAbi Abi { get; } = abi;

    public BlockId EntryBlock { get; set; }

    public IReadOnlyDictionary<BlockId, MachineBasicBlock> Blocks => _blocks;

    public IReadOnlyDictionary<ValueId, MachineValue> Values => _values;

    public DiagnosticBag Diagnostics { get; } = new();

    public int DecodedInstructionCount { get; set; }

    /// <summary>替换方案里换不成的帧格提升（指令的身份）：这几条访存只能留在内存里。</summary>
    public IReadOnlyList<ulong> UnpromotableSites { get; set; } = [];

    /// <summary>替换方案里没生效的全部帧格提升（换不成的和跟它们同组的）：这份机器码里它们还是访存，管线据此让方案与机器码一致。</summary>
    public IReadOnlyList<ulong> UnappliedPromotionSites { get; set; } = [];

    public int AccountedInstructionCount =>
        _blocks.Values.Sum(block => block.Operations.Count);

    public bool HasSilentInstructionLoss =>
        DecodedInstructionCount != AccountedInstructionCount;

    public void AddBlock(MachineBasicBlock block) => _blocks.Add(block.Id, block);

    public void AddValue(MachineValue value) => _values.Add(value.Id, value);

    /// <summary>
    /// 同一基本块内先以窄视图（如 <c>cbz w0</c> / <c>str s0</c>）再以宽视图（如 <c>ldr x1, [x0, #16]</c> / <c>str q0</c>）
    /// 读取同一个 live-in 寄存器时，将 <see cref="MachineValueKind.RegisterInput"/> 的位宽提升至块内最大读取宽度，
    /// 避免首读窄宽度污染后续宽读。
    /// </summary>
    public void WidenRegisterInput(ValueId id, int width)
    {
        if (_values.TryGetValue(id, out var existing)
            && existing.Kind == MachineValueKind.RegisterInput
            && width > existing.Width)
        {
            _values[id] = existing with { Width = width };
        }
    }
}
