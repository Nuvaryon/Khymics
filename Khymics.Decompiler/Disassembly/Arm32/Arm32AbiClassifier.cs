using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Disassembly;

/// <summary>
/// AAPCS32（ARM 32-bit Procedure Call Standard + VFPv3/v4 硬浮点 ABI）调用约定分类器：
/// 严格实现 Stage A/B/C（<c>r0..r3</c>、64 位偶数对对齐、Stage C.12 寄存器/栈拆分、
/// VFP <c>s0..s15</c> 回填与 <c>d0..d7</c> 偶数对齐、以及 <c>r0</c> 隐式 sret 占用首个核心寄存器）。
/// </summary>
public sealed class Arm32AbiClassifier : IAbiClassifier
{
    public static Arm32AbiClassifier Instance { get; } = new(TargetAbi.Aapcs32);

    public Arm32AbiClassifier()
        : this(TargetAbi.Aapcs32)
    {
    }

    public Arm32AbiClassifier(TargetAbi abi)
    {
        ArgumentNullException.ThrowIfNull(abi);
        if (abi.Architecture != TargetArchitecture.Arm32)
        {
            throw new ArgumentException($"Arm32AbiClassifier 仅支持 Arm32 架构，收到 {abi.Architecture}。", nameof(abi));
        }

        Abi = abi;
        AbiSpec = TargetAbiSpec.From(abi);
    }

    public static Arm32AbiClassifier For(TargetAbi abi)
    {
        ArgumentNullException.ThrowIfNull(abi);
        return ReferenceEquals(abi, TargetAbi.Aapcs32) ? Instance : new Arm32AbiClassifier(abi);
    }

    public TargetAbi Abi { get; }

    public TargetAbiSpec AbiSpec { get; }

    public IReadOnlyList<Register> CallerSavedRegisters { get; } =
    [
        Arm32RegisterModel.Gpr(0),
        Arm32RegisterModel.Gpr(1),
        Arm32RegisterModel.Gpr(2),
        Arm32RegisterModel.Gpr(3),
        Arm32RegisterModel.Gpr(12),
        Arm32RegisterModel.Lr,
        .. Enumerable.Range(0, 16).Select(Arm32RegisterModel.S),
        .. Enumerable.Range(0, 8).Select(Arm32RegisterModel.D),
        .. Enumerable.Range(16, 16).Select(Arm32RegisterModel.D),
        Arm32RegisterModel.Cpsr
    ];

    public IReadOnlyList<Register> CallArgumentRegisters { get; } =
    [
        .. Enumerable.Range(0, 4).Select(Arm32RegisterModel.Gpr),
        .. Enumerable.Range(0, 16).Select(Arm32RegisterModel.S)
    ];

    public IReadOnlyList<Register> ReturnCandidateRegisters { get; } =
    [
        Arm32RegisterModel.Gpr(0),
        Arm32RegisterModel.S(0),
        Arm32RegisterModel.D(0),
        Arm32RegisterModel.Gpr(1),
        Arm32RegisterModel.S(1),
        Arm32RegisterModel.S(2),
        Arm32RegisterModel.S(3),
        Arm32RegisterModel.D(1),
        Arm32RegisterModel.D(2),
        Arm32RegisterModel.D(3)
    ];

    public string StackPointerRegisterName => "sp";

    public string FramePointerRegisterName => "r11";

    public string? ReturnAddressRegisterName => "lr";

    public Aapcs64CallLayout Classify(Aapcs64MethodSignature signature)
    {
        ArgumentNullException.ThrowIfNull(signature);
        ValidateType(signature.ReturnType);

        var returnLocation = ClassifyReturn(
            signature.HasSharedGenericReturn ? Aapcs64Type.Void : signature.ReturnType);

        var ncrn = 0;
        var vfpUsedMask = 0;
        var vfpStackOnly = false;
        var stackOffset = 0;

        Aapcs64ParameterLayout? structureReturn = null;
        if (returnLocation.Kind == Aapcs64LocationKind.IndirectResult)
        {
            // AAPCS32 §5.5：间接结果地址通过 r0 传递，先于 this 占用首个核心寄存器。
            var sretLocation = new Aapcs64Location(
                Aapcs64LocationKind.IndirectResult,
                ["r0"],
                null,
                4,
                4);
            structureReturn = new Aapcs64ParameterLayout(
                new Aapcs64Parameter("result", Aapcs64Type.Pointer32, Aapcs64HiddenArgumentKind.StructureReturn),
                sretLocation);
            ncrn = 1;
        }

        var parameters = ImmutableArray.CreateBuilder<Aapcs64Parameter>();
        if (signature.HasThis)
        {
            parameters.Add(new Aapcs64Parameter("this", Aapcs64Type.Pointer32, Aapcs64HiddenArgumentKind.This));
        }

        parameters.AddRange(signature.Parameters);
        if (signature.HasSharedGenericReturn)
        {
            parameters.Add(new Aapcs64Parameter("il2cppRetVal", Aapcs64Type.Pointer32, Aapcs64HiddenArgumentKind.SharedGenericReturn));
        }

        if (signature.HasRuntimeMethod)
        {
            parameters.Add(new Aapcs64Parameter("method", Aapcs64Type.Pointer32, Aapcs64HiddenArgumentKind.RuntimeMethod));
        }

        var layouts = ImmutableArray.CreateBuilder<Aapcs64ParameterLayout>(parameters.Count);
        foreach (var parameter in parameters)
        {
            ValidateType(parameter.Type);
            var location = ClassifyParameter(
                parameter.Type,
                ref ncrn,
                ref vfpUsedMask,
                ref vfpStackOnly,
                ref stackOffset);
            layouts.Add(new Aapcs64ParameterLayout(parameter, location));
        }

        return new Aapcs64CallLayout(
            returnLocation,
            layouts.ToImmutable(),
            structureReturn,
            AlignUp(stackOffset, 8));
    }

    public Aapcs64Location ClassifyReturn(Aapcs64Type type)
    {
        ValidateType(type);
        if (type.Kind == Aapcs64TypeKind.Void)
        {
            return Aapcs64Location.Void;
        }

        if (type.IsHomogeneousFloatingAggregate)
        {
            var prefix = type.HomogeneousElementKind == Aapcs64TypeKind.Float64 ? "d" : "s";
            return new Aapcs64Location(
                Aapcs64LocationKind.VectorRegisters,
                Enumerable.Range(0, type.HomogeneousElementCount).Select(i => $"{prefix}{i}").ToImmutableArray(),
                null,
                type.Size,
                type.Alignment);
        }

        if (type.Kind == Aapcs64TypeKind.Float32)
        {
            return new Aapcs64Location(Aapcs64LocationKind.VectorRegisters, ["s0"], null, 4, 4);
        }

        if (type.Kind is Aapcs64TypeKind.Float64 or Aapcs64TypeKind.Vector64)
        {
            return new Aapcs64Location(Aapcs64LocationKind.VectorRegisters, ["d0"], null, 8, 8);
        }

        if (type.Kind == Aapcs64TypeKind.Vector128)
        {
            return new Aapcs64Location(Aapcs64LocationKind.VectorRegisters, ["q0"], null, 16, 16);
        }

        if (type.Kind == Aapcs64TypeKind.Aggregate && type.Size > 4)
        {
            return new Aapcs64Location(
                Aapcs64LocationKind.IndirectResult,
                ["r0"],
                null,
                type.Size,
                type.Alignment);
        }

        if (type.Size > 4)
        {
            return new Aapcs64Location(
                Aapcs64LocationKind.GeneralRegisters,
                ["r0", "r1"],
                null,
                type.Size,
                type.Alignment);
        }

        return new Aapcs64Location(
            Aapcs64LocationKind.GeneralRegisters,
            ["r0"],
            null,
            type.Size,
            type.Alignment);
    }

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
        var layout = Classify(new Aapcs64MethodSignature(
            Aapcs64Type.Void,
            parameterTypes.Select((t, i) => new Aapcs64Parameter($"p{i}", t)),
            hasThis: !isStatic,
            hasRuntimeMethod: true,
            hasSharedGenericReturn: returnsThroughSharedBuffer));

        receiverInputIndex = null;
        runtimeMethodInputIndex = null;
        runtimeMethodStackOffset = null;
        sharedGenericReturnInputIndex = null;
        sharedGenericReturnStackOffset = null;

        var builder = ImmutableArray.CreateBuilder<Aapcs64MappedArgument>(parameterTypes.Count);
        foreach (var entry in layout.Parameters)
        {
            var loc = entry.Location;
            switch (entry.Parameter.HiddenKind)
            {
                case Aapcs64HiddenArgumentKind.This:
                    receiverInputIndex = loc.Registers.Length > 0 && TryInputIndex(loc.Registers[0], out var thisIdx)
                        ? thisIdx
                        : loc.StackOffset is { } thisOff
                            ? Aapcs64CallArgumentMap.StackInputIndex(thisOff)
                            : null;
                    break;
                case Aapcs64HiddenArgumentKind.SharedGenericReturn:
                    if (loc.Registers.Length > 0 && TryInputIndex(loc.Registers[0], out var sretIdx))
                    {
                        sharedGenericReturnInputIndex = sretIdx;
                    }
                    else
                    {
                        sharedGenericReturnStackOffset = loc.StackOffset;
                    }
                    break;
                case Aapcs64HiddenArgumentKind.RuntimeMethod:
                    if (loc.Registers.Length > 0 && TryInputIndex(loc.Registers[0], out var rmIdx))
                    {
                        runtimeMethodInputIndex = rmIdx;
                    }
                    else
                    {
                        runtimeMethodStackOffset = loc.StackOffset;
                    }
                    break;
                case Aapcs64HiddenArgumentKind.None:
                {
                    var regIndices = ImmutableArray.CreateBuilder<int>(loc.Registers.Length);
                    foreach (var regName in loc.Registers)
                    {
                        if (!TryInputIndex(regName, out var regIdx))
                        {
                            arguments = [];
                            return false;
                        }

                        regIndices.Add(regIdx);
                    }

                    builder.Add(new Aapcs64MappedArgument(
                        loc.Kind,
                        regIndices.ToImmutable(),
                        loc.StackOffset,
                        loc.Size,
                        loc.Alignment));
                    break;
                }
            }
        }

        arguments = builder.ToImmutable();
        return true;
    }

    private static bool TryInputIndex(string register, out int index)
    {
        index = -1;
        if (register.Length >= 2 && register[0] == 'r' && int.TryParse(register.AsSpan(1), out var r) && r is >= 0 and <= 3)
        {
            index = r;
            return true;
        }

        if (register.Length >= 2 && register[0] == 's' && int.TryParse(register.AsSpan(1), out var s) && s is >= 0 and <= 15)
        {
            index = 4 + s;
            return true;
        }

        if (register.Length >= 2 && register[0] == 'd' && int.TryParse(register.AsSpan(1), out var d) && d is >= 0 and <= 7)
        {
            index = 4 + (d * 2);
            return true;
        }

        return false;
    }

    private static Aapcs64Location ClassifyParameter(
        Aapcs64Type type,
        ref int ncrn,
        ref int vfpUsedMask,
        ref bool vfpStackOnly,
        ref int stackOffset)
    {
        // Stage B / C.1-C.4: VFP CPRCs (Float32, Float64, Vector64, Vector128, HFA)
        if (type.Kind is Aapcs64TypeKind.Float32 or Aapcs64TypeKind.Float64 or Aapcs64TypeKind.Vector64 or Aapcs64TypeKind.Vector128
            || type.IsHomogeneousFloatingAggregate)
        {
            var isDouble = type.Kind is Aapcs64TypeKind.Float64 or Aapcs64TypeKind.Vector64
                || (type.IsHomogeneousFloatingAggregate && type.HomogeneousElementKind == Aapcs64TypeKind.Float64);
            var isQuad = type.Kind == Aapcs64TypeKind.Vector128;
            var sCount = isQuad
                ? 4
                : type.IsHomogeneousFloatingAggregate
                    ? type.HomogeneousElementCount * (isDouble ? 2 : 1)
                    : (isDouble ? 2 : 1);
            var alignSlots = isQuad ? 4 : (isDouble ? 2 : 1);

            if (!vfpStackOnly && TryAllocateVfp(ref vfpUsedMask, sCount, alignSlots, out var firstS))
            {
                ImmutableArray<string> regs;
                if (isQuad)
                {
                    regs = [$"q{firstS / 4}"];
                }
                else if (isDouble)
                {
                    var dCount = sCount / 2;
                    var firstD = firstS / 2;
                    regs = Enumerable.Range(firstD, dCount).Select(i => $"d{i}").ToImmutableArray();
                }
                else
                {
                    regs = Enumerable.Range(firstS, sCount).Select(i => $"s{i}").ToImmutableArray();
                }

                return new Aapcs64Location(Aapcs64LocationKind.VectorRegisters, regs, null, type.Size, type.Alignment);
            }

            vfpStackOnly = true;
            return AllocateStack(type, ref stackOffset);
        }

        // Stage C.10: double-word aligned fundamental types or aggregates align NCRN to even
        var needsEvenNcrn = type.Alignment >= 8 || (type.Kind == Aapcs64TypeKind.Integer && type.Size > 4);
        if (needsEvenNcrn)
        {
            ncrn = (ncrn + 1) & ~1;
        }

        var wordCount = Math.Max(1, (type.Size + 3) / 4);
        if (ncrn + wordCount <= 4)
        {
            var regs = Enumerable.Range(ncrn, wordCount).Select(i => $"r{i}").ToImmutableArray();
            ncrn += wordCount;
            return new Aapcs64Location(Aapcs64LocationKind.GeneralRegisters, regs, null, type.Size, type.Alignment);
        }

        // Stage C.12: non-fundamental aggregate split across remaining core registers and stack when NSAA == SP (stackOffset == 0)
        if (type.Kind == Aapcs64TypeKind.Aggregate && ncrn < 4 && stackOffset == 0)
        {
            var regCount = 4 - ncrn;
            var regs = Enumerable.Range(ncrn, regCount).Select(i => $"r{i}").ToImmutableArray();
            var spillWords = wordCount - regCount;
            ncrn = 4;
            var offset = stackOffset;
            stackOffset += spillWords * 4;
            return new Aapcs64Location(Aapcs64LocationKind.GeneralRegisters, regs, offset, type.Size, type.Alignment);
        }

        // Stage C.11 / C.13
        ncrn = 4;
        return AllocateStack(type, ref stackOffset);
    }

    private static bool TryAllocateVfp(ref int usedMask, int sCount, int alignSlots, out int firstS)
    {
        var neededMask = (1 << sCount) - 1;
        for (var slot = 0; slot + sCount <= 16; slot += alignSlots)
        {
            var shifted = neededMask << slot;
            if ((usedMask & shifted) == 0)
            {
                usedMask |= shifted;
                firstS = slot;
                return true;
            }
        }

        firstS = -1;
        return false;
    }

    private static Aapcs64Location AllocateStack(Aapcs64Type type, ref int stackOffset)
    {
        var align = Math.Max(4, Math.Min(type.Alignment, 8));
        stackOffset = AlignUp(stackOffset, align);
        var offset = stackOffset;
        stackOffset += AlignUp(Math.Max(4, type.Size), 4);
        return new Aapcs64Location(Aapcs64LocationKind.Stack, [], offset, type.Size, type.Alignment);
    }

    private static void ValidateType(Aapcs64Type type)
    {
        ArgumentNullException.ThrowIfNull(type);
        if (type.Size < 0 || type.Alignment <= 0)
        {
            throw new ArgumentException("ABI 类型的大小或对齐无效。", nameof(type));
        }
    }

    private static int AlignUp(int value, int alignment) =>
        checked((value + alignment - 1) / alignment * alignment);
}
