using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Pipeline;

public sealed record Arm64AnalysisContext(
    IMethodBoundaryProvider? Boundaries = null,
    ControlFlowGraphOptions? GraphOptions = null,
    Func<ulong, uint?>? ReadInstruction = null,
    Func<ulong, EmptyRetCallKind>? ClassifyEmptyRet = null)
    : MachineAnalysisContext(Boundaries, GraphOptions, ReadInstruction, ClassifyEmptyRet);

public sealed class DefaultMachineAnalysisStage(IMachineAnalysisBackend? backend = null) : IMachineAnalysisStage
{
    private readonly IMachineAnalysisBackend? _backend = backend;

    public MachineMethod Analyze(
        MethodAnalysisRequest request,
        CancellationToken cancellationToken)
    {
        ArgumentNullException.ThrowIfNull(request);
        if (_backend is not null)
        {
            return AnalyzeWithBackend(_backend, request, cancellationToken);
        }

        using var resolved = MachineAnalysisBackendRegistry.TryCreate(request.Abi.Architecture, request.Abi)
            ?? throw new NotSupportedException(
                $"DefaultMachineAnalysisStage 未找到 {request.Abi.Architecture} 的机器级分析后端。");
        return AnalyzeWithBackend(resolved, request, cancellationToken);
    }

    internal static MachineMethod AnalyzeWithBackend(
        IMachineAnalysisBackend backend,
        MethodAnalysisRequest request,
        CancellationToken cancellationToken)
    {
        ArgumentNullException.ThrowIfNull(backend);
        ArgumentNullException.ThrowIfNull(request);
        cancellationToken.ThrowIfCancellationRequested();
        var decoded = backend.Decoder.Decode(
            request.Bytes.Span,
            request.EntryAddress);
        cancellationToken.ThrowIfCancellationRequested();
        var context = request.FactContext as MachineAnalysisContext;
        UnappliedPromotions? unapplied = null;
        if (context is { Substitutions.Count: > 0 })
        {
            decoded = decoded with
            {
                Instructions = InstructionSubstitutions.ApplyForArchitecture(
                    request.Abi.Architecture,
                    decoded.Instructions,
                    context.Substitutions,
                    out unapplied)
            };
        }

        var lifted = backend.Lifter.Lift(
            request.Method,
            request.EntryAddress,
            decoded,
            new MachineLiftOptions(
                context?.Boundaries,
                context?.GraphOptions,
                context?.ReadInstruction,
                context?.Unmerge ?? [],
                context?.ClassifyEmptyRet,
                request.Abi));
        if (unapplied is not null)
        {
            lifted.UnpromotableSites = unapplied.Failed;
            lifted.UnappliedPromotionSites = unapplied.Dropped;
        }

        return lifted;
    }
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
        ArgumentNullException.ThrowIfNull(request);
        if (request.Abi.Architecture != TargetArchitecture.Arm64)
        {
            using var backend = MachineAnalysisBackendRegistry.TryCreate(request.Abi.Architecture, request.Abi)
                ?? throw new NotSupportedException(
                    $"Arm64MachineAnalysisStage 不支持 {request.Abi.Architecture}。");
            return DefaultMachineAnalysisStage.AnalyzeWithBackend(backend, request, cancellationToken);
        }

        cancellationToken.ThrowIfCancellationRequested();
        var decoded = _decoder.Decode(
            request.Bytes.Span,
            request.EntryAddress);
        cancellationToken.ThrowIfCancellationRequested();
        var context = request.FactContext as MachineAnalysisContext;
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
            context?.ClassifyEmptyRet,
            request.Abi);
        if (unapplied is not null)
        {
            lifted.UnpromotableSites = unapplied.Failed;
            lifted.UnappliedPromotionSites = unapplied.Dropped;
        }

        return lifted;
    }
}
