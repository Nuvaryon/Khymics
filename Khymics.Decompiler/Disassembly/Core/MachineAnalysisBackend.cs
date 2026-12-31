using System.Collections.Concurrent;
using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Disassembly;

/// <summary>
/// 按目标指令集汇总的机器级分析后端（解码器、控制流分类、提升器、ABI、EH、跳表与不返回分析）：
/// 为 M2b/M2c 的 ARM64 / ARM32 / x64 多架构管线提供统一装配入口。
/// </summary>
public interface IMachineAnalysisBackend : IDisposable
{
    TargetArchitecture Architecture { get; }

    TargetAbi DefaultAbi { get; }

    IInstructionDecoder Decoder { get; }

    IInstructionFlowClassifier FlowClassifier { get; }

    IArchitectureLifter Lifter { get; }

    IAbiClassifier GetAbiClassifier(TargetAbi abi);

    IJumpTableResolver CreateJumpTableResolver(IBinaryImage image);

    IExceptionRegionProvider CreateExceptionRegionProvider(IBinaryImage image);

    IOutlinedThunkResolver? CreateOutlinedThunkResolver(IBinaryImage image, IInstructionDecoder decoder);

    ICallCloneResolver? CreateCallCloneResolver(
        IBinaryImage image,
        IInstructionDecoder decoder,
        IMethodBoundaryProvider methods,
        Func<ulong, bool> isBound,
        ImmutableHashSet<ulong> noReturn,
        IUnwindReader? unwindReader = null);

    ControlFlowGraphBuilder CreateGraphBuilder();

    NoReturnAnalysisResult AnalyzeNoReturn(
        IBinaryImage image,
        IUnwindReader? unwindReader = null,
        IExceptionRegionProvider? exceptionRegions = null,
        int maximumFunctionBytes = NoReturnAnalysis.DefaultMaximumFunctionBytes,
        IReadOnlyDictionary<ulong, string>? importStubs = null);
}

public static class MachineAnalysisBackendRegistry
{
    public delegate IMachineAnalysisBackend BackendFactory(TargetAbi? abi);

    private static readonly ConcurrentDictionary<TargetArchitecture, BackendFactory> s_factories = new(
        [
            new KeyValuePair<TargetArchitecture, BackendFactory>(
                TargetArchitecture.Arm64,
                abi => new Arm64MachineAnalysisBackend(abi)),
            new KeyValuePair<TargetArchitecture, BackendFactory>(
                TargetArchitecture.Arm32,
                abi => new Arm32MachineAnalysisBackend(abi)),
            new KeyValuePair<TargetArchitecture, BackendFactory>(
                TargetArchitecture.X64,
                abi => new X64MachineAnalysisBackend(abi))
        ]);

    public static void Register(TargetArchitecture architecture, BackendFactory factory)
    {
        ArgumentNullException.ThrowIfNull(factory);
        s_factories[architecture] = factory;
    }

    public static IMachineAnalysisBackend? TryCreate(TargetArchitecture architecture, TargetAbi? abi = null) =>
        s_factories.TryGetValue(architecture, out var factory) ? factory(abi) : null;

    public static IMachineAnalysisBackend? TryCreate(BinaryArchitecture architecture, TargetAbi? abi = null) =>
        ToTargetArchitecture(architecture) is { } target ? TryCreate(target, abi) : null;

    public static IInstructionFlowClassifier? TryGetFlowClassifier(BinaryArchitecture architecture) =>
        architecture switch
        {
            BinaryArchitecture.AArch64 => Arm64InstructionFlowClassifier.Instance,
            BinaryArchitecture.Arm32 => Arm32InstructionFlowClassifier.Instance,
            BinaryArchitecture.X64 => X64InstructionFlowClassifier.Instance,
            _ => TryCreate(architecture)?.FlowClassifier
        };

    private static TargetArchitecture? ToTargetArchitecture(BinaryArchitecture architecture) =>
        architecture switch
        {
            BinaryArchitecture.AArch64 => TargetArchitecture.Arm64,
            BinaryArchitecture.Arm32 => TargetArchitecture.Arm32,
            BinaryArchitecture.X64 => TargetArchitecture.X64,
            BinaryArchitecture.X86 => TargetArchitecture.X86,
            BinaryArchitecture.RiscV32 => TargetArchitecture.RiscV32,
            BinaryArchitecture.RiscV64 => TargetArchitecture.RiscV64,
            _ => null
        };
}
