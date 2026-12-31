using System.Collections.Immutable;
using System.Numerics;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Disassembly;

/// <summary>
/// x86-64 多 ABI 调用约定分类器：
/// 同时支持 <see cref="TargetAbi.SysV_x64"/>（LP64，独立整数/浮点寄存器窗口、16B 聚合双寄存器传递/返回、&gt;16B MEMORY 栈直传）
/// 与 <see cref="TargetAbi.Win64"/>（LLP64，统一位置槽位 0..3、32B 影子空间、&gt;8B 或非 2 的幂聚合隐式指针传参、<c>rcx/rdx</c> sret）。
/// </summary>
public sealed class X64AbiClassifier : IAbiClassifier
{
    public static X64AbiClassifier SysV { get; } = new(TargetAbi.SysV_x64);
    public static X64AbiClassifier Win64 { get; } = new(TargetAbi.Win64);

    private readonly bool _isWin64;

    public X64AbiClassifier(TargetAbi abi)
    {
        ArgumentNullException.ThrowIfNull(abi);
        if (abi.Architecture != TargetArchitecture.X64)
        {
            throw new ArgumentException($"X64AbiClassifier 仅支持 X64 架构，收到 {abi.Architecture}。", nameof(abi));
        }

        Abi = abi;
        AbiSpec = TargetAbiSpec.From(abi);
        _isWin64 = AbiSpec.ShadowSpaceBytes > 0;
    }

    public static X64AbiClassifier For(TargetAbi abi)
    {
        ArgumentNullException.ThrowIfNull(abi);
        if (ReferenceEquals(abi, TargetAbi.SysV_x64)) return SysV;
        if (ReferenceEquals(abi, TargetAbi.Win64)) return Win64;
        return new X64AbiClassifier(abi);
    }

    public TargetAbi Abi { get; }

    public TargetAbiSpec AbiSpec { get; }

    public IReadOnlyList<Register> CallerSavedRegisters =>
        _isWin64 ? Win64CallerSaved : SysVCallerSaved;

    public IReadOnlyList<Register> CallArgumentRegisters =>
        _isWin64 ? Win64CallArgRegs : SysVCallArgRegs;

    public IReadOnlyList<Register> ReturnCandidateRegisters =>
        _isWin64 ? Win64ReturnCandidates : SysVReturnCandidates;

    public string StackPointerRegisterName => "rsp";

    public string FramePointerRegisterName => "rbp";

    public string? ReturnAddressRegisterName => null;

    private static readonly IReadOnlyList<Register> Win64CallerSaved =
    [
        X64RegisterModel.Gpr64(0), // rax
        X64RegisterModel.Gpr64(1), // rcx
        X64RegisterModel.Gpr64(2), // rdx
        X64RegisterModel.Gpr64(8), // r8
        X64RegisterModel.Gpr64(9), // r9
        X64RegisterModel.Gpr64(10),
        X64RegisterModel.Gpr64(11),
        .. Enumerable.Range(0, 6).Select(i => X64RegisterModel.Xmm(i)),
        X64RegisterModel.Rflags
    ];

    private static readonly IReadOnlyList<Register> SysVCallerSaved =
    [
        X64RegisterModel.Gpr64(0),  // rax
        X64RegisterModel.Gpr64(1),  // rcx
        X64RegisterModel.Gpr64(2),  // rdx
        X64RegisterModel.Gpr64(6),  // rsi
        X64RegisterModel.Gpr64(7),  // rdi
        X64RegisterModel.Gpr64(8),
        X64RegisterModel.Gpr64(9),
        X64RegisterModel.Gpr64(10),
        X64RegisterModel.Gpr64(11),
        .. Enumerable.Range(0, 16).Select(i => X64RegisterModel.Xmm(i)),
        X64RegisterModel.Rflags
    ];

    private static readonly IReadOnlyList<Register> Win64CallArgRegs =
    [
        X64RegisterModel.Gpr64(1), // rcx
        X64RegisterModel.Gpr64(2), // rdx
        X64RegisterModel.Gpr64(8), // r8
        X64RegisterModel.Gpr64(9), // r9
        .. Enumerable.Range(0, 4).Select(i => X64RegisterModel.Xmm(i))
    ];

    private static readonly IReadOnlyList<Register> SysVCallArgRegs =
    [
        X64RegisterModel.Gpr64(7), // rdi
        X64RegisterModel.Gpr64(6), // rsi
        X64RegisterModel.Gpr64(2), // rdx
        X64RegisterModel.Gpr64(1), // rcx
        X64RegisterModel.Gpr64(8), // r8
        X64RegisterModel.Gpr64(9), // r9
        .. Enumerable.Range(0, 8).Select(i => X64RegisterModel.Xmm(i))
    ];

    private static readonly IReadOnlyList<Register> Win64ReturnCandidates =
    [
        X64RegisterModel.Gpr64(0), // rax
        X64RegisterModel.Xmm(0)
    ];

    private static readonly IReadOnlyList<Register> SysVReturnCandidates =
    [
        X64RegisterModel.Gpr64(0), // rax
        X64RegisterModel.Gpr64(2), // rdx
        X64RegisterModel.Xmm(0),
        X64RegisterModel.Xmm(1)
    ];

    public Aapcs64CallLayout Classify(Aapcs64MethodSignature signature)
    {
        ArgumentNullException.ThrowIfNull(signature);
        ValidateType(signature.ReturnType);

        var returnLocation = ClassifyReturn(
            signature.HasSharedGenericReturn ? Aapcs64Type.Void : signature.ReturnType);

        return _isWin64
            ? ClassifyWin64(signature, returnLocation)
            : ClassifySysV(signature, returnLocation);
    }

    public Aapcs64Location ClassifyReturn(Aapcs64Type type)
    {
        ValidateType(type);
        if (type.Kind == Aapcs64TypeKind.Void)
        {
            return Aapcs64Location.Void;
        }

        if (_isWin64)
        {
            if (type.Kind is Aapcs64TypeKind.Float16 or Aapcs64TypeKind.Float32 or Aapcs64TypeKind.Float64)
            {
                return new Aapcs64Location(Aapcs64LocationKind.VectorRegisters, ["xmm0"], null, type.Size, type.Alignment);
            }

            if (type.Kind is Aapcs64TypeKind.Vector64 or Aapcs64TypeKind.Vector128)
            {
                return new Aapcs64Location(Aapcs64LocationKind.VectorRegisters, ["xmm0"], null, type.Size, type.Alignment);
            }

            if (type.Kind == Aapcs64TypeKind.Aggregate
                && (type.Size > 8 || !BitOperations.IsPow2((uint)Math.Max(1, type.Size))))
            {
                return new Aapcs64Location(Aapcs64LocationKind.IndirectResult, ["rcx"], null, type.Size, type.Alignment);
            }

            return new Aapcs64Location(Aapcs64LocationKind.GeneralRegisters, ["rax"], null, type.Size, type.Alignment);
        }

        // SysV x64
        if (type.Kind is Aapcs64TypeKind.Float16 or Aapcs64TypeKind.Float32 or Aapcs64TypeKind.Float64 or Aapcs64TypeKind.Vector64 or Aapcs64TypeKind.Vector128)
        {
            return new Aapcs64Location(Aapcs64LocationKind.VectorRegisters, ["xmm0"], null, type.Size, type.Alignment);
        }

        if (type.IsHomogeneousFloatingAggregate)
        {
            if (type.Size <= 8)
            {
                return new Aapcs64Location(Aapcs64LocationKind.VectorRegisters, ["xmm0"], null, type.Size, type.Alignment);
            }

            if (type.Size <= 16)
            {
                return new Aapcs64Location(Aapcs64LocationKind.VectorRegisters, ["xmm0", "xmm1"], null, type.Size, type.Alignment);
            }

            return new Aapcs64Location(Aapcs64LocationKind.IndirectResult, ["rdi"], null, type.Size, type.Alignment);
        }

        if (type.Kind == Aapcs64TypeKind.Aggregate && type.Size > 16)
        {
            return new Aapcs64Location(Aapcs64LocationKind.IndirectResult, ["rdi"], null, type.Size, type.Alignment);
        }

        if (type.Size > 8)
        {
            return new Aapcs64Location(Aapcs64LocationKind.GeneralRegisters, ["rax", "rdx"], null, type.Size, type.Alignment);
        }

        return new Aapcs64Location(Aapcs64LocationKind.GeneralRegisters, ["rax"], null, type.Size, type.Alignment);
    }

    private static Aapcs64CallLayout ClassifyWin64(
        Aapcs64MethodSignature signature,
        Aapcs64Location returnLocation)
    {
        var slot = 0;
        var stackOffset = 32; // Win64 32-byte shadow/home space
        Aapcs64ParameterLayout? structureReturn = null;
        var layouts = ImmutableArray.CreateBuilder<Aapcs64ParameterLayout>();

        var hasSret = returnLocation.Kind == Aapcs64LocationKind.IndirectResult;
        // Win64 C++ member functions pass `this` in rcx and `sret` in rdx; static functions pass `sret` in rcx!
        if (hasSret && !signature.HasThis)
        {
            var sretLoc = new Aapcs64Location(Aapcs64LocationKind.IndirectResult, ["rcx"], null, 8, 8);
            structureReturn = new Aapcs64ParameterLayout(
                new Aapcs64Parameter("result", Aapcs64Type.Pointer, Aapcs64HiddenArgumentKind.StructureReturn),
                sretLoc);
            slot = 1;
        }

        if (signature.HasThis)
        {
            var thisReg = X64RegisterModel.Win64IntArgNames[slot++];
            layouts.Add(new Aapcs64ParameterLayout(
                new Aapcs64Parameter("this", Aapcs64Type.Pointer, Aapcs64HiddenArgumentKind.This),
                new Aapcs64Location(Aapcs64LocationKind.GeneralRegisters, [thisReg], null, 8, 8)));

            if (hasSret)
            {
                var sretReg = X64RegisterModel.Win64IntArgNames[slot++];
                var sretLoc = new Aapcs64Location(Aapcs64LocationKind.IndirectResult, [sretReg], null, 8, 8);
                structureReturn = new Aapcs64ParameterLayout(
                    new Aapcs64Parameter("result", Aapcs64Type.Pointer, Aapcs64HiddenArgumentKind.StructureReturn),
                    sretLoc);
            }
        }

        var trailing = ImmutableArray.CreateBuilder<Aapcs64Parameter>();
        trailing.AddRange(signature.Parameters);
        if (signature.HasSharedGenericReturn)
        {
            trailing.Add(new Aapcs64Parameter("il2cppRetVal", Aapcs64Type.Pointer, Aapcs64HiddenArgumentKind.SharedGenericReturn));
        }

        if (signature.HasRuntimeMethod)
        {
            trailing.Add(new Aapcs64Parameter("method", Aapcs64Type.Pointer, Aapcs64HiddenArgumentKind.RuntimeMethod));
        }

        foreach (var param in trailing)
        {
            ValidateType(param.Type);
            var isFloat = param.Type.Kind is Aapcs64TypeKind.Float16 or Aapcs64TypeKind.Float32 or Aapcs64TypeKind.Float64;
            var isIndirect = param.Type.Kind == Aapcs64TypeKind.Aggregate
                && (param.Type.Size > 8 || !BitOperations.IsPow2((uint)Math.Max(1, param.Type.Size)));

            Aapcs64Location loc;
            if (slot < 4)
            {
                if (isFloat)
                {
                    loc = new Aapcs64Location(Aapcs64LocationKind.VectorRegisters, [$"xmm{slot}"], null, param.Type.Size, param.Type.Alignment);
                }
                else
                {
                    loc = new Aapcs64Location(
                        isIndirect ? Aapcs64LocationKind.IndirectGeneralRegister : Aapcs64LocationKind.GeneralRegisters,
                        [X64RegisterModel.Win64IntArgNames[slot]],
                        null,
                        param.Type.Size,
                        param.Type.Alignment);
                }

                slot++;
            }
            else
            {
                var offset = stackOffset;
                stackOffset += 8;
                loc = new Aapcs64Location(
                    isIndirect ? Aapcs64LocationKind.IndirectStack : Aapcs64LocationKind.Stack,
                    [],
                    offset,
                    param.Type.Size,
                    param.Type.Alignment);
            }

            layouts.Add(new Aapcs64ParameterLayout(param, loc));
        }

        return new Aapcs64CallLayout(
            returnLocation,
            layouts.ToImmutable(),
            structureReturn,
            AlignUp(stackOffset, 16));
    }

    private static Aapcs64CallLayout ClassifySysV(
        Aapcs64MethodSignature signature,
        Aapcs64Location returnLocation)
    {
        var intIdx = 0;
        var floatIdx = 0;
        var stackOffset = 0;
        Aapcs64ParameterLayout? structureReturn = null;
        if (returnLocation.Kind == Aapcs64LocationKind.IndirectResult)
        {
            var sretLoc = new Aapcs64Location(Aapcs64LocationKind.IndirectResult, ["rdi"], null, 8, 8);
            structureReturn = new Aapcs64ParameterLayout(
                new Aapcs64Parameter("result", Aapcs64Type.Pointer, Aapcs64HiddenArgumentKind.StructureReturn),
                sretLoc);
            intIdx = 1;
        }

        var parameters = ImmutableArray.CreateBuilder<Aapcs64Parameter>();
        if (signature.HasThis)
        {
            parameters.Add(new Aapcs64Parameter("this", Aapcs64Type.Pointer, Aapcs64HiddenArgumentKind.This));
        }

        parameters.AddRange(signature.Parameters);
        if (signature.HasSharedGenericReturn)
        {
            parameters.Add(new Aapcs64Parameter("il2cppRetVal", Aapcs64Type.Pointer, Aapcs64HiddenArgumentKind.SharedGenericReturn));
        }

        if (signature.HasRuntimeMethod)
        {
            parameters.Add(new Aapcs64Parameter("method", Aapcs64Type.Pointer, Aapcs64HiddenArgumentKind.RuntimeMethod));
        }

        var layouts = ImmutableArray.CreateBuilder<Aapcs64ParameterLayout>(parameters.Count);
        foreach (var param in parameters)
        {
            ValidateType(param.Type);
            var t = param.Type;
            Aapcs64Location loc;

            if (t.Kind is Aapcs64TypeKind.Float16 or Aapcs64TypeKind.Float32 or Aapcs64TypeKind.Float64 or Aapcs64TypeKind.Vector64 or Aapcs64TypeKind.Vector128)
            {
                if (floatIdx < 8)
                {
                    loc = new Aapcs64Location(Aapcs64LocationKind.VectorRegisters, [$"xmm{floatIdx++}"], null, t.Size, t.Alignment);
                }
                else
                {
                    loc = AllocateSysVStack(t, ref stackOffset);
                }
            }
            else if (t.IsHomogeneousFloatingAggregate)
            {
                var regsNeeded = t.Size <= 8 ? 1 : (t.Size <= 16 ? 2 : 0);
                if (regsNeeded > 0 && floatIdx + regsNeeded <= 8)
                {
                    var regs = Enumerable.Range(floatIdx, regsNeeded).Select(i => $"xmm{i}").ToImmutableArray();
                    floatIdx += regsNeeded;
                    loc = new Aapcs64Location(Aapcs64LocationKind.VectorRegisters, regs, null, t.Size, t.Alignment);
                }
                else
                {
                    loc = AllocateSysVStack(t, ref stackOffset);
                }
            }
            else if (t.Kind == Aapcs64TypeKind.Aggregate && t.Size > 16)
            {
                // SysV x64 §3.2.3: MEMORY class passed directly on stack without consuming GPRs
                loc = AllocateSysVStack(t, ref stackOffset);
            }
            else
            {
                var eightbytes = Math.Max(1, (t.Size + 7) / 8);
                if (intIdx + eightbytes <= 6)
                {
                    var regs = Enumerable.Range(intIdx, eightbytes)
                        .Select(i => X64RegisterModel.SysVIntArgNames[i])
                        .ToImmutableArray();
                    intIdx += eightbytes;
                    loc = new Aapcs64Location(Aapcs64LocationKind.GeneralRegisters, regs, null, t.Size, t.Alignment);
                }
                else
                {
                    loc = AllocateSysVStack(t, ref stackOffset);
                }
            }

            layouts.Add(new Aapcs64ParameterLayout(param, loc));
        }

        return new Aapcs64CallLayout(
            returnLocation,
            layouts.ToImmutable(),
            structureReturn,
            AlignUp(stackOffset, 16));
    }

    private static Aapcs64Location AllocateSysVStack(Aapcs64Type t, ref int stackOffset)
    {
        var align = Math.Max(8, Math.Min(t.Alignment, 16));
        stackOffset = AlignUp(stackOffset, align);
        var offset = stackOffset;
        stackOffset += AlignUp(Math.Max(8, t.Size), 8);
        return new Aapcs64Location(Aapcs64LocationKind.Stack, [], offset, t.Size, t.Alignment);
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

        arguments = builder.ToImmutable();
        return true;
    }

    private bool TryInputIndex(string register, out int index)
    {
        index = -1;
        var intList = _isWin64 ? X64RegisterModel.Win64IntArgNames : X64RegisterModel.SysVIntArgNames;
        for (var i = 0; i < intList.Length; i++)
        {
            if (string.Equals(intList[i], register, StringComparison.OrdinalIgnoreCase))
            {
                index = AbiSpec.IntArgBaseIndex + i;
                return true;
            }
        }

        var floatCount = AbiSpec.FloatArgumentRegisters.Count;
        if (register.StartsWith("xmm", StringComparison.OrdinalIgnoreCase)
            && int.TryParse(register.AsSpan(3), out var xmm)
            && xmm >= 0
            && xmm < floatCount)
        {
            index = AbiSpec.FloatArgBaseIndex + xmm;
            return true;
        }

        return false;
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
