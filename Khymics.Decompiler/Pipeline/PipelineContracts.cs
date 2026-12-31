using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Pipeline;

public record MachineAnalysisContext(
    IMethodBoundaryProvider? Boundaries = null,
    ControlFlowGraphOptions? GraphOptions = null,
    Func<ulong, uint?>? ReadInstruction = null,
    Func<ulong, EmptyRetCallKind>? ClassifyEmptyRet = null)
{
    /// <summary>
    /// 建图之后依次施加的拆尾方案（<see cref="TailUnmerging"/>）：管线在建出 SSA 之后发现被合并的尾巴，带着方案重新提升。
    /// 建图是确定的，方案里的块号在每次重建时指的是同一批块。
    /// </summary>
    public ImmutableArray<TailUnmergePlan> Unmerge { get; init; } = [];

    /// <summary>
    /// 按运行期事实特化的指令替换（<see cref="InstructionSubstitution"/>，键是指令地址）：管线在建出 SSA 之后算出「这条读得到的是常数」
    /// 「这个条件恒成立」「这次 memcpy 是定长的」，带着方案重新提升。替换在解码之后、建图之前施加，先于拆尾。
    /// </summary>
    public ImmutableDictionary<ulong, InstructionSubstitution> Substitutions { get; init; } =
        ImmutableDictionary<ulong, InstructionSubstitution>.Empty;
}

/// <param name="Export">
/// 这次分析的结果会结构化并发射出来。为反内联模板、访问器、闭包等取被调方语义 IR 的分析为假：
/// 那些方法体不出现在导出里，残留不必交给本地模型。
/// </param>
public sealed record MethodAnalysisRequest(
    MethodKey Method,
    ulong EntryAddress,
    ReadOnlyMemory<byte> Bytes,
    TargetAbi Abi,
    object? FactContext = null,
    bool Export = true)
{
    /// <summary>
    /// 这一次分析的来源事实与定性（管线在分析开始时建，各阶段共用同一份）。没有（不经管线直接调某个阶段）时各阶段现算。
    /// </summary>
    public Analysis.Origins.MethodOriginState? Origins { get; init; }

    /// <summary>是否在语义阶段启用严格不变量校验（不回滚并立即抛出）。</summary>
    public bool StrictVerification { get; init; }

    /// <summary>仅供嵌入宿主的闭包体可把状态机协议改写成宿主语言结构。</summary>
    internal bool ForClosureInlining { get; init; }
}

public interface IMachineAnalysisStage
{
    MachineMethod Analyze(MethodAnalysisRequest request, CancellationToken cancellationToken);
}

public interface ISsaAnalysisStage
{
    SsaMethod Build(MachineMethod method, CancellationToken cancellationToken);
}

public interface ISpecializableSsaStage : ISsaAnalysisStage
{
    SsaMethod Build(MachineMethod method, CancellationToken cancellationToken, bool tombstoneForwarded);

    SsaMethod Build(
        MachineMethod method,
        CancellationToken cancellationToken,
        bool tombstoneForwarded,
        bool includePartitionedMemory) =>
        Build(method, cancellationToken, tombstoneForwarded);
}

public interface ISemanticAnalysisStage
{
    SemanticMethod Lower(
        SsaMethod method,
        MethodAnalysisRequest request,
        CancellationToken cancellationToken);
}

public interface ISemanticPlanningStage : ISemanticAnalysisStage
{
    Semantics.IDelegateTypeLookup? DelegateFacts { get; }

    TailUnmergePlan? PlanUnmerge(
        SsaMethod ssa,
        int instructionBudget,
        int blockBudget,
        Analysis.Origins.MethodOriginState? state = null);

    IReadOnlyDictionary<ulong, InstructionSubstitution> PlanSpecialization(
        SsaMethod ssa,
        Func<SsaOperation, ulong?> addressOf,
        bool specialized,
        Analysis.Origins.MethodOriginState? state = null,
        int cellRegister = 128,
        ICollection<ulong>? unsettled = null,
        IReadOnlySet<ulong>? keptInMemory = null);
}

public interface IStructuringStage
{
    StructuredMethod Structure(
        SemanticMethod method,
        CancellationToken cancellationToken);
}

public sealed record MethodAnalysisResult(
    MethodUnit Unit,
    CSharpEmission Emission);
