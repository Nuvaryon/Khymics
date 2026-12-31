using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Disassembly;

public sealed class Aapcs64Abi : IAbiClassifier
{
    public static Aapcs64Abi Instance { get; } = new(TargetAbi.Aapcs64);

    public static Aapcs64Abi AppleArm64 { get; } = new(TargetAbi.AppleArm64);

    public static Aapcs64Abi WinArm64 { get; } = new(TargetAbi.WinArm64);

    public Aapcs64Abi()
        : this(TargetAbi.Aapcs64)
    {
    }

    public Aapcs64Abi(TargetAbi abi)
    {
        ArgumentNullException.ThrowIfNull(abi);
        if (abi.Architecture != TargetArchitecture.Arm64)
        {
            throw new ArgumentException($"Aapcs64Abi 仅支持 Arm64 架构，收到 {abi.Architecture}。", nameof(abi));
        }

        Abi = abi;
        AbiSpec = TargetAbiSpec.From(abi);
    }

    public static Aapcs64Abi For(TargetAbi abi)
    {
        ArgumentNullException.ThrowIfNull(abi);
        if (ReferenceEquals(abi, TargetAbi.Aapcs64)) return Instance;
        if (ReferenceEquals(abi, TargetAbi.AppleArm64)) return AppleArm64;
        if (ReferenceEquals(abi, TargetAbi.WinArm64)) return WinArm64;
        return new Aapcs64Abi(abi);
    }

    public TargetAbi Abi { get; }

    public TargetAbiSpec AbiSpec { get; }

    public IReadOnlyList<Register> CallerSavedRegisters => Arm64LiftContext.CallerSavedRegisters;

    public IReadOnlyList<Register> CallArgumentRegisters { get; } =
    [
        .. Enumerable.Range(0, 8).Select(index => new Register($"x{index}", 64, RegisterClass.GeneralPurpose, index)),
        .. Enumerable.Range(0, 8).Select(index => new Register($"v{index}", 128, RegisterClass.Vector, index)),
        new Register("x8", 64, RegisterClass.GeneralPurpose, 8)
    ];

    public IReadOnlyList<Register> ReturnCandidateRegisters { get; } =
    [
        new Register("x0", 64, RegisterClass.GeneralPurpose, 0),
        new Register("v0", 128, RegisterClass.Vector, 0),
        new Register("x8", 64, RegisterClass.GeneralPurpose, 8),
        new Register("v1", 128, RegisterClass.Vector, 1),
        new Register("v2", 128, RegisterClass.Vector, 2),
        new Register("v3", 128, RegisterClass.Vector, 3),
        new Register("x1", 64, RegisterClass.GeneralPurpose, 1)
    ];

    public string StackPointerRegisterName => "sp";

    public string FramePointerRegisterName => "x29";

    public string? ReturnAddressRegisterName => "x30";

    public bool TryMapCallArguments(
        bool isStatic,
        IReadOnlyList<Aapcs64Type> parameterTypes,
        bool returnsThroughSharedBuffer,
        out int? receiverInputIndex,
        out ImmutableArray<Aapcs64MappedArgument> arguments,
        out int? runtimeMethodInputIndex,
        out long? runtimeMethodStackOffset,
        out int? sharedGenericReturnInputIndex,
        out long? sharedGenericReturnStackOffset)
    {
        ArgumentNullException.ThrowIfNull(parameterTypes);
        receiverInputIndex = isStatic ? null : 0;
        runtimeMethodInputIndex = Aapcs64CallArgumentMap.RuntimeMethodInputIndex(isStatic, parameterTypes, returnsThroughSharedBuffer);
        runtimeMethodStackOffset = Aapcs64CallArgumentMap.RuntimeMethodStackOffset(isStatic, parameterTypes, returnsThroughSharedBuffer);
        sharedGenericReturnInputIndex = returnsThroughSharedBuffer
            ? Aapcs64CallArgumentMap.SharedGenericReturnInputIndex(isStatic, parameterTypes)
            : null;
        sharedGenericReturnStackOffset = returnsThroughSharedBuffer
            ? Aapcs64CallArgumentMap.SharedGenericReturnStackOffset(isStatic, parameterTypes)
            : null;
        return Aapcs64CallArgumentMap.TryMapUserArgumentLocations(isStatic, parameterTypes, out arguments);
    }

    public Aapcs64CallLayout Classify(Aapcs64MethodSignature signature)
    {
        ArgumentNullException.ThrowIfNull(signature);
        ValidateType(signature.ReturnType);

        var parameters = ImmutableArray.CreateBuilder<Aapcs64Parameter>();
        if (signature.HasThis)
        {
            parameters.Add(new Aapcs64Parameter(
                "this",
                Aapcs64Type.Pointer,
                Aapcs64HiddenArgumentKind.This));
        }

        parameters.AddRange(signature.Parameters);
        // 完整共享泛型的返回缓冲是普通 GPR 实参，必须排在 MethodInfo* 前面，
        // 否则会把隐藏 method 绑到 ret 指针上（PopLast 一类：x1=ret、x2=method）。
        if (signature.HasSharedGenericReturn)
        {
            parameters.Add(new Aapcs64Parameter(
                "il2cppRetVal",
                Aapcs64Type.Pointer,
                Aapcs64HiddenArgumentKind.SharedGenericReturn));
        }

        if (signature.HasRuntimeMethod)
        {
            parameters.Add(new Aapcs64Parameter(
                "method",
                Aapcs64Type.Pointer,
                Aapcs64HiddenArgumentKind.RuntimeMethod));
        }

        var returnLocation = ClassifyReturn(
            signature.HasSharedGenericReturn ? Aapcs64Type.Void : signature.ReturnType);
        Aapcs64ParameterLayout? structureReturn = null;
        if (returnLocation.Kind == Aapcs64LocationKind.IndirectResult)
        {
            structureReturn = new Aapcs64ParameterLayout(
                new Aapcs64Parameter(
                    "result",
                    Aapcs64Type.Pointer,
                    Aapcs64HiddenArgumentKind.StructureReturn),
                returnLocation);
        }

        var generalIndex = 0;
        var vectorIndex = 0;
        var stackOffset = 0;
        var layouts = ImmutableArray.CreateBuilder<Aapcs64ParameterLayout>();
        foreach (var parameter in parameters)
        {
            ValidateType(parameter.Type);
            var location = ClassifyParameter(
                parameter.Type,
                ref generalIndex,
                ref vectorIndex,
                ref stackOffset);
            layouts.Add(new Aapcs64ParameterLayout(parameter, location));
        }

        return new Aapcs64CallLayout(
            returnLocation,
            layouts.ToImmutable(),
            structureReturn,
            AlignUp(stackOffset, 16));
    }

    public Aapcs64Location ClassifyReturn(Aapcs64Type type)
    {
        ValidateType(type);
        if (type.Kind == Aapcs64TypeKind.Void)
        {
            return Aapcs64Location.Void;
        }

        if (type.IsHomogeneousAggregate)
        {
            return Registers(
                Aapcs64LocationKind.VectorRegisters,
                "v",
                0,
                type.HomogeneousElementCount,
                type);
        }

        if (type.Kind is Aapcs64TypeKind.Float16
            or Aapcs64TypeKind.Float32
            or Aapcs64TypeKind.Float64
            or Aapcs64TypeKind.Vector64
            or Aapcs64TypeKind.Vector128)
        {
            return Registers(Aapcs64LocationKind.VectorRegisters, "v", 0, 1, type);
        }

        if (type.Kind == Aapcs64TypeKind.Aggregate && type.Size > 16)
        {
            return new Aapcs64Location(
                Aapcs64LocationKind.IndirectResult,
                ["x8"],
                null,
                type.Size,
                type.Alignment);
        }

        var registerCount = Math.Max(1, DivideRoundUp(type.Size, 8));
        return Registers(Aapcs64LocationKind.GeneralRegisters, "x", 0, registerCount, type);
    }

    private static Aapcs64Location ClassifyParameter(
        Aapcs64Type type,
        ref int generalIndex,
        ref int vectorIndex,
        ref int stackOffset)
    {
        if (type.IsHomogeneousAggregate)
        {
            var count = type.HomogeneousElementCount;
            if (vectorIndex + count <= 8)
            {
                var location = Registers(
                    Aapcs64LocationKind.VectorRegisters,
                    "v",
                    vectorIndex,
                    count,
                    type);
                vectorIndex += count;
                return location;
            }

            vectorIndex = 8;
            return AllocateStack(type, false, ref stackOffset);
        }

        if (type.Kind is Aapcs64TypeKind.Float16
            or Aapcs64TypeKind.Float32
            or Aapcs64TypeKind.Float64
            or Aapcs64TypeKind.Vector64
            or Aapcs64TypeKind.Vector128)
        {
            if (vectorIndex < 8)
            {
                return Registers(
                    Aapcs64LocationKind.VectorRegisters,
                    "v",
                    vectorIndex++,
                    1,
                    type);
            }

            return AllocateStack(type, false, ref stackOffset);
        }

        var indirect = type.Kind == Aapcs64TypeKind.Aggregate && type.Size > 16;
        var passedSize = indirect ? 8 : type.Size;
        var registerCount = Math.Max(1, DivideRoundUp(passedSize, 8));
        if (!indirect && type.Alignment >= 16)
        {
            generalIndex = AlignUp(generalIndex, 2);
        }

        if (generalIndex + registerCount <= 8)
        {
            var kind = indirect
                ? Aapcs64LocationKind.IndirectGeneralRegister
                : Aapcs64LocationKind.GeneralRegisters;
            var location = Registers(kind, "x", generalIndex, registerCount, type);
            generalIndex += registerCount;
            return location;
        }

        generalIndex = 8;
        return AllocateStack(type, indirect, ref stackOffset);
    }

    private static Aapcs64Location AllocateStack(
        Aapcs64Type type,
        bool indirect,
        ref int stackOffset)
    {
        // AAPCS64 §6.8.2 C.14：超过 16B 的结构体按指针（8B 对齐）间接传参，不能按结构体自身 16B 对齐而把栈参整体偏移 +8B。
        var alignment = indirect ? 8 : Math.Max(8, Math.Min(type.Alignment, 16));
        stackOffset = AlignUp(stackOffset, alignment);
        var offset = stackOffset;
        var storedSize = indirect ? 8 : Math.Max(type.Size, 8);
        stackOffset += AlignUp(storedSize, 8);
        return new Aapcs64Location(
            indirect ? Aapcs64LocationKind.IndirectStack : Aapcs64LocationKind.Stack,
            [],
            offset,
            type.Size,
            type.Alignment);
    }

    private static Aapcs64Location Registers(
        Aapcs64LocationKind kind,
        string prefix,
        int start,
        int count,
        Aapcs64Type type) =>
        new(
            kind,
            Enumerable.Range(start, count).Select(index => $"{prefix}{index}").ToImmutableArray(),
            null,
            type.Size,
            type.Alignment);

    private static void ValidateType(Aapcs64Type type)
    {
        ArgumentNullException.ThrowIfNull(type);
        if (type.Size < 0 || type.Alignment <= 0)
        {
            throw new ArgumentException("ABI 类型的大小或对齐无效。", nameof(type));
        }
    }

    private static int DivideRoundUp(int value, int divisor) =>
        (value + divisor - 1) / divisor;

    private static int AlignUp(int value, int alignment) =>
        checked((value + alignment - 1) / alignment * alignment);
}
