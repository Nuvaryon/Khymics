using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Disassembly;

public sealed record MachineLiftOptions(
    IMethodBoundaryProvider? Boundaries = null,
    ControlFlowGraphOptions? GraphOptions = null,
    Func<ulong, uint?>? ReadInstruction = null,
    ImmutableArray<TailUnmergePlan> Unmerge = default,
    Func<ulong, EmptyRetCallKind>? ClassifyEmptyRet = null,
    TargetAbi? Abi = null);

/// <summary>
/// 多架构机器码到 <see cref="MachineMethod"/> 的统一提升器接口。
/// </summary>
public interface IArchitectureLifter
{
    TargetArchitecture Architecture { get; }

    MachineMethod Lift(
        MethodKey method,
        ulong entryAddress,
        InstructionDecodeResult decoded,
        MachineLiftOptions? options = null);

    MachineMethod Lift(
        MethodKey method,
        ulong entryAddress,
        IReadOnlyList<DecodedInstruction> instructions,
        MachineLiftOptions? options = null);
}
