using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Disassembly;

public sealed class Arm32MachineAnalysisBackend : IMachineAnalysisBackend
{
    private readonly bool _ownsDecoder;

    public Arm32MachineAnalysisBackend(
        TargetAbi? defaultAbi = null,
        IInstructionDecoder? decoder = null)
    {
        var effectiveAbi = defaultAbi ?? TargetAbi.Aapcs32;
        if (effectiveAbi.Architecture != TargetArchitecture.Arm32)
        {
            throw new ArgumentException($"Arm32MachineAnalysisBackend 不支持架构 {effectiveAbi.Architecture}。", nameof(defaultAbi));
        }

        DefaultAbi = effectiveAbi;
        _ownsDecoder = decoder is null;
        Decoder = decoder ?? new Arm32InstructionDecoder(Arm32DecodeMode.AutoFromAddressBit0, effectiveAbi.IsLittleEndian);
        FlowClassifier = Arm32InstructionFlowClassifier.Instance;
        Lifter = new Arm32Lifter(CreateGraphBuilder(), DefaultAbi);
    }

    public TargetArchitecture Architecture => TargetArchitecture.Arm32;

    public TargetAbi DefaultAbi { get; }

    public IInstructionDecoder Decoder { get; }

    public IInstructionFlowClassifier FlowClassifier { get; }

    public IArchitectureLifter Lifter { get; }

    public IAbiClassifier GetAbiClassifier(TargetAbi abi) => Arm32AbiClassifier.For(abi);

    public IJumpTableResolver CreateJumpTableResolver(IBinaryImage image) =>
        new Arm32JumpTableResolver(image);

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
