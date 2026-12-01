using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Pipeline;

public sealed record Arm64AnalysisContext(
    IMethodBoundaryProvider? Boundaries = null,
    ControlFlowGraphOptions? GraphOptions = null,
    Func<ulong, uint?>? ReadInstruction = null,
    Func<ulong, EmptyRetCallKind>? ClassifyEmptyRet = null)
{
    /// <summary>
    /// 建图之后依次施加的拆尾方案（<see cref="TailUnmerging"/>）：管线在建出 SSA 之后发现被合并的尾巴，带着方案重新提升。
    /// 建图是确定的，方案里的块号在每次重建时指的是同一批块。
    /// </summary>
    public System.Collections.Immutable.ImmutableArray<TailUnmergePlan> Unmerge { get; init; } = [];

    /// <summary>
    /// 按运行期事实特化的指令替换（<see cref="InstructionSubstitution"/>，键是指令地址）：管线在建出 SSA 之后算出「这条读得到的是常数」
    /// 「这个条件恒成立」「这次 memcpy 是定长的」，带着方案重新提升。替换在解码之后、建图之前施加，先于拆尾。
    /// </summary>
    public System.Collections.Immutable.ImmutableDictionary<ulong, InstructionSubstitution> Substitutions { get; init; } =
        System.Collections.Immutable.ImmutableDictionary<ulong, InstructionSubstitution>.Empty;
}

public sealed class Arm64MachineAnalysisStage(
    IInstructionDecoder decoder,
    Arm64Lifter? lifter = null) : IMachineAnalysisStage
{
    private readonly IInstructionDecoder _decoder =
        decoder ?? throw new ArgumentNullException(nameof(decoder));
    private readonly Arm64Lifter _lifter = lifter ?? new Arm64Lifter();

    public MachineMethod Analyze(
        MethodAnalysisRequest request,
        CancellationToken cancellationToken)
    {
        if (request.Abi.Architecture != TargetArchitecture.Arm64)
        {
            throw new NotSupportedException(
                $"Arm64MachineAnalysisStage 不支持 {request.Abi.Architecture}。");
        }

        cancellationToken.ThrowIfCancellationRequested();
        var decoded = _decoder.Decode(
            request.Bytes.Span,
            request.EntryAddress);
        cancellationToken.ThrowIfCancellationRequested();
        var context = request.FactContext as Arm64AnalysisContext;
        UnappliedPromotions? unapplied = null;
        if (context is { Substitutions.Count: > 0 })
        {
            decoded = decoded with { Instructions = InstructionSubstitutions.Apply(decoded.Instructions, context.Substitutions, out unapplied) };
        }

        var lifted = _lifter.Lift(
            request.Method,
            request.EntryAddress,
            decoded,
            context?.Boundaries,
            context?.GraphOptions,
            context?.ReadInstruction,
            context?.Unmerge ?? [],
            context?.ClassifyEmptyRet);
        if (unapplied is not null)
        {
            lifted.UnpromotableSites = unapplied.Failed;
            lifted.UnappliedPromotionSites = unapplied.Dropped;
        }

        return lifted;
    }
}
