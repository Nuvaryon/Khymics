using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Disassembly;

/// <summary>
/// 多架构 ABI 调用约定分类与实参映射统一抽象（AAPCS64 / AAPCS32 / SysV x64 / Win64 等）：
/// 让静态分析、管道与基准目标工厂脱离对 AAPCS64 的直接硬编码。
/// </summary>
public interface IAbiClassifier
{
    TargetAbi Abi { get; }

    TargetAbiSpec AbiSpec { get; }

    Aapcs64CallLayout Classify(Aapcs64MethodSignature signature);

    Aapcs64Location ClassifyReturn(Aapcs64Type type);

    bool TryMapCallArguments(
        bool isStatic,
        IReadOnlyList<Aapcs64Type> parameterTypes,
        bool returnsThroughSharedBuffer,
        out int? receiverInputIndex,
        out ImmutableArray<Aapcs64MappedArgument> arguments,
        out int? runtimeMethodInputIndex,
        out long? runtimeMethodStackOffset,
        out int? sharedGenericReturnInputIndex,
        out long? sharedGenericReturnStackOffset);

    IReadOnlyList<Register> CallerSavedRegisters { get; }

    IReadOnlyList<Register> CallArgumentRegisters { get; }

    IReadOnlyList<Register> ReturnCandidateRegisters { get; }

    string StackPointerRegisterName { get; }

    string FramePointerRegisterName { get; }

    string? ReturnAddressRegisterName { get; }
}
