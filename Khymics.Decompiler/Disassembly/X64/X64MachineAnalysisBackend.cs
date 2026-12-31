using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Disassembly;

public sealed class X64MachineAnalysisBackend : IMachineAnalysisBackend
{
    private readonly bool _ownsDecoder;

    public X64MachineAnalysisBackend(
        TargetAbi? defaultAbi = null,
        IInstructionDecoder? decoder = null)
    {
        var effectiveAbi = defaultAbi ?? TargetAbi.SysV_x64;
        if (effectiveAbi.Architecture != TargetArchitecture.X64)
        {
            throw new ArgumentException($"X64MachineAnalysisBackend 不支持架构 {effectiveAbi.Architecture}。", nameof(defaultAbi));
        }

        DefaultAbi = effectiveAbi;
        _ownsDecoder = decoder is null;
        Decoder = decoder ?? new X64InstructionDecoder();
        FlowClassifier = X64InstructionFlowClassifier.Instance;
        Lifter = new X64Lifter(CreateGraphBuilder(), DefaultAbi);
    }

    public TargetArchitecture Architecture => TargetArchitecture.X64;

    public TargetAbi DefaultAbi { get; }

    public IInstructionDecoder Decoder { get; }

    public IInstructionFlowClassifier FlowClassifier { get; }

    public IArchitectureLifter Lifter { get; }

    public IAbiClassifier GetAbiClassifier(TargetAbi abi) => X64AbiClassifier.For(abi);

    public IJumpTableResolver CreateJumpTableResolver(IBinaryImage image) =>
        new X64JumpTableResolver(image);

    public IExceptionRegionProvider CreateExceptionRegionProvider(IBinaryImage image) =>
        ExceptionRegionProvider.Create(image);

    public IOutlinedThunkResolver? CreateOutlinedThunkResolver(IBinaryImage image, IInstructionDecoder decoder) =>
        null;

    public ICallCloneResolver? CreateCallCloneResolver(
        IBinaryImage image,
        IInstructionDecoder decoder,
        IMethodBoundaryProvider methods,
        Func<ulong, bool> isBound,
        ImmutableHashSet<ulong> noReturn,
        IUnwindReader? unwindReader = null) =>
        null;

    public ControlFlowGraphBuilder CreateGraphBuilder() => new();

    public NoReturnAnalysisResult AnalyzeNoReturn(
        IBinaryImage image,
        IUnwindReader? unwindReader = null,
        IExceptionRegionProvider? exceptionRegions = null,
        int maximumFunctionBytes = NoReturnAnalysis.DefaultMaximumFunctionBytes,
        IReadOnlyDictionary<ulong, string>? importStubs = null) =>
        NoReturnAnalysis.FromImage(
            image,
            Decoder,
            exceptionRegions ?? ExceptionRegionProvider.Create(image),
            unwindReader,
            maximumFunctionBytes,
            importStubs);

    public void Dispose()
    {
        if (_ownsDecoder && Decoder is IDisposable disposable)
        {
            disposable.Dispose();
        }
    }
}
