using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Disassembly;

public enum Arm64ControlFlowEdgeKind
{
    FallThrough,
    True,
    False,
    DirectBranch,
    IndirectBranch,
    DirectCall,
    IndirectCall,
    TailCall,
    Return,

    /// <summary>受保护区间抛出后转向落地点，边由 LSDA 调用点表给出。</summary>
    Exception
}

public sealed record Arm64ControlFlowEdge(
    BlockId Source,
    BlockId? Target,
    Arm64ControlFlowEdgeKind Kind,
    ulong? NativeTarget = null,
    bool IsIndirect = false,
    bool IsNoReturn = false,
    LsdaCallSite? ExceptionSite = null);

public sealed record Arm64BasicBlock(
    BlockId Id,
    ulong StartAddress,
    ImmutableArray<DecodedInstruction> Instructions,
    ImmutableArray<Arm64ControlFlowEdge> Successors);

public sealed record Arm64ControlFlowGraph(
    BlockId EntryBlock,
    ImmutableArray<Arm64BasicBlock> Blocks,
    ImmutableArray<DecompilerDiagnostic> Diagnostics)
{
    public Arm64BasicBlock? FindBlock(ulong address) =>
        Blocks.FirstOrDefault(block => block.StartAddress == address);
}

public sealed record ControlFlowGraphOptions
{
    public bool TreatTargetsOutsideMethodAsTailCalls { get; init; } = true;

    public bool TreatRegisterBranchesAsTailCalls { get; init; }

    public ImmutableHashSet<ulong> NoReturnTargets { get; init; } =
        ImmutableHashSet<ulong>.Empty;

    /// <summary>LSDA 异常调用点来源；为 null 时不产生任何异常边。</summary>
    public IExceptionRegionProvider? ExceptionRegions { get; init; }

    /// <summary>外联指令岛解析器；为 null 时跳出方法的分支一律按尾调用处理。</summary>
    public IOutlinedThunkResolver? OutlinedThunks { get; init; }

    /// <summary>不在方法表里的直线副本：调用点按机器码并进来（<see cref="ICallCloneResolver"/>）。</summary>
    public ICallCloneResolver? CallClones { get; init; }

    /// <summary>紧凑跳转表解析器；为 null 时 <c>br</c> 保持"目标未解析"。</summary>
    public IJumpTableResolver? JumpTables { get; init; }

    /// <summary>解出的跳转表登记处，供结构化层还原成 switch。</summary>
    public JumpTableRegistry? JumpTableRegistry { get; init; }

    /// <summary>单张跳转表允许的最大 case 数上限（默认 65536；仍受目标镜像段/节字节边界约束）。</summary>
    public int MaxJumpTableEntries { get; init; } = Arm64JumpTableResolver.DefaultMaxJumpTableEntries;

    /// <summary>可选的多架构指令流分类器；为 null 时默认使用 <see cref="Arm64InstructionFlowClassifier.Instance"/>。</summary>
    public IInstructionFlowClassifier? FlowClassifier { get; init; }

    /// <summary>直接传字节跨度构建 CFG 时使用的默认解码器；为 null 时回退到 <see cref="RawArm64Decoder"/>。</summary>
    public IInstructionDecoder? FallbackDecoder { get; init; }

    /// <summary>支撑镜像（用于校验跳转/调用目标是否落在可执行段内，以及穿透多跳链接器 veneer）。</summary>
    public Binary.IBinaryImage? Image { get; init; }

    /// <summary>方法已由元数据/签名证明无返回值（<c>System.Void</c> 且不经共享泛型缓冲返回）时设为 true，<c>ret</c> 不再对返回寄存器产生虚读。</summary>
    public bool ReturnsVoid { get; init; }
}
