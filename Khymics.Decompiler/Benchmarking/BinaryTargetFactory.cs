using System.Buffers.Binary;
using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Profiles;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Benchmarking;

public interface IBranchThunkDecoder
{
    bool TryDecodeBranchTarget(IBinaryImage image, ulong address, out ulong target);
}

public interface ICallAbiMapper
{
    TargetAbiSpec AbiSpec { get; }

    bool TryMapArguments(
        bool isStatic,
        IReadOnlyList<Aapcs64Type> parameterTypes,
        bool returnsThroughSharedBuffer,
        out int? receiver,
        out ImmutableArray<int> arguments,
        out long? runtimeMethodStack,
        out int? sharedGenericReturnInput,
        out long? sharedGenericReturnStack);
}

public interface IMethodCloneRecognizer
{
    void Warmup();

    bool TryResolve(ulong address, out ScriptMethodRecord record);
}

public sealed class UnsupportedIsaMethodCloneRecognizer : IMethodCloneRecognizer
{
    public static UnsupportedIsaMethodCloneRecognizer Instance { get; } = new();

    public void Warmup()
    {
    }

    public bool TryResolve(ulong address, out ScriptMethodRecord record)
    {
        record = null!;
        return false;
    }
}

public sealed class PortableConstantMemoryReader(IBinaryImage image) : IConstantMemoryReader
{
    private readonly IBinaryImage _image = image ?? throw new ArgumentNullException(nameof(image));

    private readonly ulong _firstData = image.Sections
        .Where(section => section.VirtualAddress != 0 && section.IsReadable)
        .Select(section => section.VirtualAddress)
        .DefaultIfEmpty(0UL)
        .Min();

    public bool TryRead(ulong address, int size, out byte[] data)
    {
        data = [];
        if (size <= 0 || address < _firstData)
        {
            return false;
        }

        try
        {
            data = _image.ReadBytes(address, size).ToArray();
            return data.Length == size;
        }
        catch (Exception exception) when (
            exception is InvalidDataException or ArgumentOutOfRangeException or ArgumentException)
        {
            data = [];
            return false;
        }
    }

    public bool IsReadOnly(ulong address, int size) =>
        size > 0
        && address >= _firstData
        && _image.IsReadOnlyVirtualAddress(address)
        && _image.IsReadOnlyVirtualAddress(checked(address + (ulong)size - 1));

    public bool TryReadPointer(ulong address, out ulong target)
    {
        if (_image.TryGetRelocationTarget(address, out target))
        {
            return true;
        }

        if (address < _firstData)
        {
            target = 0;
            return false;
        }

        return _image.TryReadPointer(address, out target);
    }
}

public sealed record BinaryTargetComponents(
    IBinaryImage Image,
    TargetAbi Abi,
    TargetAbiSpec AbiSpec,
    IInstructionDecoder? Decoder,
    IUnwindReader UnwindReader,
    IBranchThunkDecoder BranchThunkDecoder,
    ICallAbiMapper CallAbiMapper,
    IArchitectureProfileObserver ProfileObserver,
    IAbiValueTypeLayout ValueTypeLayout,
    IConstantMemoryReader ConstantMemoryReader,
    string? UnsupportedIsaReason = null,
    IMachineAnalysisBackend? MachineAnalysisBackend = null,
    IArchitectureLifter? Lifter = null,
    IAbiClassifier? AbiClassifier = null,
    IExceptionRegionProvider? ExceptionRegionProvider = null,
    IJumpTableResolver? JumpTableResolver = null) : IDisposable
{
    public IMethodCloneRecognizer CreateMethodCloneRecognizer(
        IEnumerable<ScriptMethodRecord> records,
        Func<ulong, bool>? isRuntimeHelper = null,
        Func<ScriptMethodRecord, (string ReturnType, int ParamCount, bool HasPointerParam, bool IsStatic)?>? describeMethod = null,
        IReadOnlyDictionary<ulong, ulong>? precomputedBounds = null) =>
        Image.Architecture == BinaryArchitecture.AArch64
            ? new ScriptMethodClones(Image, records, isRuntimeHelper, describeMethod, precomputedBounds)
            : UnsupportedIsaMethodCloneRecognizer.Instance;

    public void Dispose()
    {
        MachineAnalysisBackend?.Dispose();
        (Decoder as IDisposable)?.Dispose();
    }
}

public static class BinaryTargetFactory
{
    public static BinaryTargetComponents Create(IBinaryImage image, TargetAbi? abiOverride = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        var defaultSpec = TargetAbiSpec.From(image.Format, image.Architecture, image.IsLittleEndian);
        var abi = abiOverride ?? defaultSpec.Abi;
        var abiSpec = abiOverride is null
            ? defaultSpec
            : TargetAbiSpec.From(abi, isWindowsX86: image.Format == BinaryFormat.Pe && image.Architecture == BinaryArchitecture.X86);

        IMachineAnalysisBackend? backend = abi.Architecture switch
        {
            TargetArchitecture.Arm64 => new Arm64MachineAnalysisBackend(abi, new CapstoneArm64Decoder()),
            _ => MachineAnalysisBackendRegistry.TryCreate(abi.Architecture, abi)
        };
        IInstructionDecoder? decoder = backend?.Decoder;
        var unsupportedReason = decoder is null
            ? $"目标架构 {image.Architecture}（{image.Format} / {abi.CallingConvention}）的原生指令反汇编与提升器尚未实现；元数据/画像/符号发现已就绪。"
            : null;

        return new BinaryTargetComponents(
            image,
            abi,
            abiSpec,
            decoder,
            new BinaryUnwindReader(),
            BranchThunkDecoder(image.Architecture),
            CallAbiMapper(abiSpec),
            ProfileFingerprint.ObserverFor(image.Architecture),
            ValueTypeAbiLayout.For(abiSpec),
            new PortableConstantMemoryReader(image),
            unsupportedReason,
            MachineAnalysisBackend: backend,
            Lifter: backend?.Lifter,
            AbiClassifier: backend?.GetAbiClassifier(abi),
            ExceptionRegionProvider: backend?.CreateExceptionRegionProvider(image) ?? Disassembly.ExceptionRegionProvider.Create(image),
            JumpTableResolver: backend?.CreateJumpTableResolver(image));
    }

    public static IBranchThunkDecoder BranchThunkDecoder(BinaryArchitecture architecture) => architecture switch
    {
        BinaryArchitecture.AArch64 => AArch64BranchThunkDecoder.Instance,
        BinaryArchitecture.Arm32 => Arm32BranchThunkDecoder.Instance,
        BinaryArchitecture.X64 => X64BranchThunkDecoder.Instance,
        BinaryArchitecture.X86 => X86BranchThunkDecoder.Instance,
        BinaryArchitecture.RiscV32 or BinaryArchitecture.RiscV64 => RiscVBranchThunkDecoder.Instance,
        _ => UnsupportedBranchThunkDecoder.Instance
    };

    public static ICallAbiMapper CallAbiMapper(TargetAbiSpec abiSpec)
    {
        ArgumentNullException.ThrowIfNull(abiSpec);
        return abiSpec.Abi.Architecture == TargetArchitecture.Arm64
            ? new Aapcs64CallAbiMapper(abiSpec)
            : new GenericAbiCallMapper(abiSpec);
    }

    private sealed class UnsupportedBranchThunkDecoder : IBranchThunkDecoder
    {
        public static UnsupportedBranchThunkDecoder Instance { get; } = new();

        public bool TryDecodeBranchTarget(IBinaryImage image, ulong address, out ulong target)
        {
            target = 0;
            return false;
        }
    }

    private sealed class AArch64BranchThunkDecoder : IBranchThunkDecoder
    {
        public static AArch64BranchThunkDecoder Instance { get; } = new();

        public bool TryDecodeBranchTarget(IBinaryImage image, ulong address, out ulong target) =>
            VeneerResolver.TryDecodeSingleHop(image, address, out target);
    }

    private sealed class Arm32BranchThunkDecoder : IBranchThunkDecoder
    {
        public static Arm32BranchThunkDecoder Instance { get; } = new();

        public bool TryDecodeBranchTarget(IBinaryImage image, ulong address, out ulong target)
        {
            target = 0;
            if ((address & 1UL) != 0)
            {
                var thumbAddr = address & ~1UL;
                if (!image.TryReadUInt16(thumbAddr, out var hw1)
                    || !image.TryReadUInt16(thumbAddr + 2, out var hw2))
                {
                    return false;
                }

                // Thumb-2 B.W: 11110 S imm10 | 10 J1 1 J2 imm11
                if ((hw1 & 0xF800) == 0xF000 && (hw2 & 0xD000) == 0x9000)
                {
                    var s = (uint)((hw1 >> 10) & 1);
                    var j1 = (uint)((hw2 >> 13) & 1);
                    var j2 = (uint)((hw2 >> 11) & 1);
                    var i1 = (~(j1 ^ s)) & 1u;
                    var i2 = (~(j2 ^ s)) & 1u;
                    var imm25 = (s << 24)
                        | (i1 << 23)
                        | (i2 << 22)
                        | ((uint)(hw1 & 0x3FF) << 12)
                        | ((uint)(hw2 & 0x7FF) << 1);
                    var signed = (int)imm25;
                    if ((signed & (1 << 24)) != 0)
                    {
                        signed |= unchecked((int)~0x1FFFFFF);
                    }

                    target = unchecked((ulong)((long)(thumbAddr + 4) + signed));
                    return target != thumbAddr && target != address;
                }

                return false;
            }

            if (!image.TryReadUInt32(address, out var word))
            {
                return false;
            }

            // ARM32 unconditional branch: 0xEAxxxxxx
            if ((word & 0xFF000000u) == 0xEA000000u)
            {
                var imm24 = (int)(word & 0x00FFFFFFu);
                if ((imm24 & (1 << 23)) != 0)
                {
                    imm24 |= unchecked((int)~0x00FFFFFF);
                }

                target = unchecked((ulong)((long)(address + 8) + ((long)imm24 << 2)));
                return target != address;
            }

            // ARM32 ldr pc, [pc, #±imm12]
            if ((word & 0xFF7FF000u) == 0xE51FF000u)
            {
                var add = (word & 0x00800000u) != 0;
                var imm12 = word & 0xFFFu;
                var pc = address + 8;
                var slot = add ? pc + imm12 : pc - imm12;
                if (image.TryReadRelocatedPointer(slot, out target) && target != 0)
                {
                    return target != address;
                }
            }

            return false;
        }
    }

    private sealed class X64BranchThunkDecoder : IBranchThunkDecoder
    {
        public static X64BranchThunkDecoder Instance { get; } = new();

        public bool TryDecodeBranchTarget(IBinaryImage image, ulong address, out ulong target)
        {
            target = 0;
            var cursor = address;
            // Optional endbr64 (F3 0F 1E FA)
            if (image.TryReadBytes(cursor, 4, out var prefix)
                && prefix.Length == 4
                && prefix.Span[0] == 0xF3 && prefix.Span[1] == 0x0F && prefix.Span[2] == 0x1E && prefix.Span[3] == 0xFA)
            {
                cursor += 4;
            }

            if (!image.TryReadBytes(cursor, 6, out var bytes) || bytes.Length < 5)
            {
                return false;
            }

            var span = bytes.Span;
            if (span[0] == 0xE9)
            {
                var rel32 = BinaryPrimitives.ReadInt32LittleEndian(span.Slice(1, 4));
                target = unchecked((ulong)((long)(cursor + 5) + rel32));
                return target != address;
            }

            if (span.Length >= 6 && span[0] == 0xFF && span[1] == 0x25)
            {
                var disp32 = BinaryPrimitives.ReadInt32LittleEndian(span.Slice(2, 4));
                var slot = unchecked((ulong)((long)(cursor + 6) + disp32));
                if (image.TryReadRelocatedPointer(slot, out target) && target != 0)
                {
                    return target != address;
                }
            }

            return false;
        }
    }

    private sealed class X86BranchThunkDecoder : IBranchThunkDecoder
    {
        public static X86BranchThunkDecoder Instance { get; } = new();

        public bool TryDecodeBranchTarget(IBinaryImage image, ulong address, out ulong target)
        {
            target = 0;
            var cursor = address;
            // Optional endbr32 (F3 0F 1E FB)
            if (image.TryReadBytes(cursor, 4, out var prefix)
                && prefix.Length == 4
                && prefix.Span[0] == 0xF3 && prefix.Span[1] == 0x0F && prefix.Span[2] == 0x1E && prefix.Span[3] == 0xFB)
            {
                cursor += 4;
            }

            if (!image.TryReadBytes(cursor, 6, out var bytes) || bytes.Length < 5)
            {
                return false;
            }

            var span = bytes.Span;
            if (span[0] == 0xE9)
            {
                var rel32 = BinaryPrimitives.ReadInt32LittleEndian(span.Slice(1, 4));
                target = unchecked((ulong)((long)(cursor + 5) + rel32));
                return target != address;
            }

            if (span.Length >= 6 && span[0] == 0xFF && span[1] == 0x25)
            {
                var slot = (ulong)BinaryPrimitives.ReadUInt32LittleEndian(span.Slice(2, 4));
                if (image.TryReadRelocatedPointer(slot, out target) && target != 0)
                {
                    return target != address;
                }
            }

            return false;
        }
    }

    private sealed class RiscVBranchThunkDecoder : IBranchThunkDecoder
    {
        public static RiscVBranchThunkDecoder Instance { get; } = new();

        public bool TryDecodeBranchTarget(IBinaryImage image, ulong address, out ulong target)
        {
            target = 0;
            if (!image.TryReadUInt32(address, out var word))
            {
                return false;
            }

            // jal x0, imm20 (rd == 0, opcode == 0x6F)
            if ((word & 0xFFFu) == 0x06Fu)
            {
                var imm20 = (int)(
                    (((word >> 31) & 1u) << 20)
                    | (((word >> 12) & 0xFFu) << 12)
                    | (((word >> 20) & 1u) << 11)
                    | (((word >> 21) & 0x3FFu) << 1));
                if ((imm20 & (1 << 20)) != 0)
                {
                    imm20 |= unchecked((int)~0x1FFFFF);
                }

                target = unchecked((ulong)((long)address + imm20));
                return target != address;
            }

            // auipc rd, hi20 (opcode == 0x17) + jalr x0, lo12(rd) (opcode == 0x67)
            if ((word & 0x7Fu) == 0x17u && image.TryReadUInt32(address + 4, out var second))
            {
                var rd = (word >> 7) & 0x1Fu;
                if (rd != 0 && (second & 0x707Fu) == 0x0067u && ((second >> 15) & 0x1Fu) == rd && ((second >> 7) & 0x1Fu) == 0)
                {
                    var hi20 = (int)(word & 0xFFFFF000u);
                    var lo12 = (int)(second >> 20);
                    if ((lo12 & 0x800) != 0)
                    {
                        lo12 |= unchecked((int)~0xFFF);
                    }

                    target = unchecked((ulong)((long)address + hi20 + lo12));
                    return target != address;
                }
            }

            return false;
        }
    }

    private sealed class Aapcs64CallAbiMapper(TargetAbiSpec abiSpec) : ICallAbiMapper
    {
        public TargetAbiSpec AbiSpec { get; } = abiSpec;

        public bool TryMapArguments(
            bool isStatic,
            IReadOnlyList<Aapcs64Type> parameterTypes,
            bool returnsThroughSharedBuffer,
            out int? receiver,
            out ImmutableArray<int> arguments,
            out long? runtimeMethodStack,
            out int? sharedGenericReturnInput,
            out long? sharedGenericReturnStack)
        {
            receiver = isStatic ? null : 0;
            runtimeMethodStack = null;
            sharedGenericReturnInput = null;
            sharedGenericReturnStack = null;
            if (Aapcs64CallArgumentMap.TryMapUserArguments(isStatic, parameterTypes, out arguments)
                || Aapcs64CallArgumentMap.TryMapUserArgumentsWithStack(isStatic, parameterTypes, out arguments))
            {
                runtimeMethodStack = Aapcs64CallArgumentMap.RuntimeMethodStackOffset(
                    isStatic,
                    parameterTypes,
                    returnsThroughSharedBuffer);
                if (returnsThroughSharedBuffer)
                {
                    sharedGenericReturnInput = Aapcs64CallArgumentMap.SharedGenericReturnInputIndex(isStatic, parameterTypes);
                    sharedGenericReturnStack = Aapcs64CallArgumentMap.SharedGenericReturnStackOffset(isStatic, parameterTypes);
                }

                return true;
            }

            return false;
        }
    }

    private sealed class GenericAbiCallMapper(TargetAbiSpec abiSpec) : ICallAbiMapper
    {
        public TargetAbiSpec AbiSpec { get; } = abiSpec;

        public bool TryMapArguments(
            bool isStatic,
            IReadOnlyList<Aapcs64Type> parameterTypes,
            bool returnsThroughSharedBuffer,
            out int? receiver,
            out ImmutableArray<int> arguments,
            out long? runtimeMethodStack,
            out int? sharedGenericReturnInput,
            out long? sharedGenericReturnStack)
        {
            runtimeMethodStack = null;
            sharedGenericReturnInput = null;
            sharedGenericReturnStack = null;

            var intCount = AbiSpec.IntArgumentRegisters.Count;
            var floatCount = AbiSpec.FloatArgumentRegisters.Count;
            var slotBytes = AbiSpec.PointerSize;
            var stackOffset = AbiSpec.ShadowSpaceBytes;
            var builder = ImmutableArray.CreateBuilder<int>(parameterTypes.Count);

            if (AbiSpec.ShadowSpaceBytes > 0)
            {
                // Win64: 统一槽位编号（rcx/xmm0 = 0, rdx/xmm1 = 1, r8/xmm2 = 2, r9/xmm3 = 3）
                var slot = 0;
                if (!isStatic)
                {
                    receiver = AbiSpec.IntArgBaseIndex;
                    slot = 1;
                }
                else
                {
                    receiver = null;
                }

                foreach (var param in parameterTypes)
                {
                    var isFloat = param.Kind is Aapcs64TypeKind.Float32 or Aapcs64TypeKind.Float64;
                    if (slot < intCount)
                    {
                        builder.Add((isFloat ? AbiSpec.FloatArgBaseIndex : AbiSpec.IntArgBaseIndex) + slot);
                        slot++;
                    }
                    else
                    {
                        builder.Add(Aapcs64CallArgumentMap.StackInputIndex(stackOffset));
                        stackOffset += slotBytes;
                    }
                }

                if (returnsThroughSharedBuffer)
                {
                    if (slot < intCount)
                    {
                        sharedGenericReturnInput = AbiSpec.IntArgBaseIndex + slot;
                        slot++;
                    }
                    else
                    {
                        sharedGenericReturnStack = stackOffset;
                        stackOffset += slotBytes;
                    }
                }

                if (slot >= intCount)
                {
                    runtimeMethodStack = stackOffset;
                }

                arguments = builder.ToImmutable();
                return true;
            }

            var general = 0;
            var floating = 0;
            if (!isStatic)
            {
                if (intCount > 0)
                {
                    receiver = AbiSpec.IntArgBaseIndex;
                    general = 1;
                }
                else
                {
                    receiver = Aapcs64CallArgumentMap.StackInputIndex(stackOffset);
                    stackOffset += slotBytes;
                }
            }
            else
            {
                receiver = null;
            }

            var isArm32 = AbiSpec.Abi.Architecture == TargetArchitecture.Arm32;
            var isSysVX64 = AbiSpec.Abi.Architecture == TargetArchitecture.X64 && AbiSpec.ShadowSpaceBytes == 0;
            var isRiscV = AbiSpec.Abi.Architecture is TargetArchitecture.RiscV32 or TargetArchitecture.RiscV64;
            var arm32VfpMask = 0;
            var arm32VfpStackOnly = false;

            foreach (var param in parameterTypes)
            {
                var isFloat = param.Kind is Aapcs64TypeKind.Float32 or Aapcs64TypeKind.Float64
                    || (AbiSpec.SupportsHomogeneousFloatAggregate && param.IsHomogeneousAggregate);
                if (isFloat && isArm32)
                {
                    if (!arm32VfpStackOnly)
                    {
                        var isArm32Double = param.Kind == Aapcs64TypeKind.Float64
                            || (param.IsHomogeneousAggregate && param.HomogeneousElementKind == Aapcs64TypeKind.Float64);
                        var needed = param.IsHomogeneousAggregate
                            ? Math.Max(1, param.HomogeneousElementCount) * (isArm32Double ? 2 : 1)
                            : (isArm32Double ? 2 : 1);
                        var step = isArm32Double ? 2 : 1;
                        var maskBits = needed >= 32 ? -1 : ((1 << needed) - 1);
                        var allocated = false;
                        for (var slot = 0; slot + needed <= floatCount; slot += step)
                        {
                            var shifted = maskBits << slot;
                            if ((arm32VfpMask & shifted) == 0)
                            {
                                arm32VfpMask |= shifted;
                                builder.Add(AbiSpec.FloatArgBaseIndex + slot);
                                allocated = true;
                                break;
                            }
                        }

                        if (allocated)
                        {
                            continue;
                        }

                        arm32VfpStackOnly = true;
                    }
                }
                else if (isFloat && floating < floatCount)
                {
                    if (floating + 1 <= floatCount)
                    {
                        builder.Add(AbiSpec.FloatArgBaseIndex + floating);
                        floating++;
                        continue;
                    }

                    floating = floatCount;
                }

                var isLargeAggregate = !isFloat
                    && param.Kind == Aapcs64TypeKind.Aggregate
                    && param.Size > AbiSpec.MaxDirectAggregateReturnBytes;
                // SysV x64 (§3.2.3): aggregates > 16B are MEMORY class — pass directly on stack without consuming a GPR.
                var isDirectStackAggregate = isSysVX64 && isLargeAggregate;
                // RISC-V psABI (RV32 > 8B, RV64 > 16B): large aggregates pass indirectly via a pointer (1 slot, slot-aligned).
                var isIndirectPointerAggregate = isRiscV && isLargeAggregate;

                if (!isFloat && !isDirectStackAggregate && general < intCount)
                {
                    var isMultiSlot32Scalar = slotBytes == 4
                        && param.Kind == Aapcs64TypeKind.Integer
                        && param.Size > slotBytes;
                    var isMultiSlotDirectAggregate = param.Kind == Aapcs64TypeKind.Aggregate
                        && !isIndirectPointerAggregate
                        && param.Size > slotBytes;
                    var needed = isMultiSlot32Scalar || isMultiSlotDirectAggregate
                        ? Math.Max(1, (param.Size + slotBytes - 1) / slotBytes)
                        : 1;
                    var alignedGeneral = slotBytes == 4 && !isIndirectPointerAggregate && param.Alignment > slotBytes
                        ? (general + 1) & ~1
                        : general;
                    if (alignedGeneral + needed <= intCount)
                    {
                        builder.Add(AbiSpec.IntArgBaseIndex + alignedGeneral);
                        general = alignedGeneral + needed;
                        continue;
                    }

                    // AAPCS32 §6.1.1 Stage C.12: non-HFA composite arguments starting in core registers when NSAA == SP
                    // split across remaining r[alignedGeneral..r3] and the stack.
                    if (isArm32 && param.Kind == Aapcs64TypeKind.Aggregate && alignedGeneral < intCount && stackOffset == 0)
                    {
                        builder.Add(AbiSpec.IntArgBaseIndex + alignedGeneral);
                        var spillWords = alignedGeneral + needed - intCount;
                        general = intCount;
                        stackOffset += spillWords * slotBytes;
                        continue;
                    }

                    if (!isSysVX64)
                    {
                        general = intCount;
                    }
                }

                var stackAlign = AbiSpec.Abi.Architecture == TargetArchitecture.X86 || isIndirectPointerAggregate
                    ? slotBytes
                    : Math.Max(slotBytes, Math.Min(param.Alignment, AbiSpec.StackAlignmentBytes));
                if (stackAlign > slotBytes)
                {
                    stackOffset = (stackOffset + stackAlign - 1) / stackAlign * stackAlign;
                }

                builder.Add(Aapcs64CallArgumentMap.StackInputIndex(stackOffset));
                var stackSize = isIndirectPointerAggregate
                    ? slotBytes
                    : Math.Max(slotBytes, ((param.Size + slotBytes - 1) / slotBytes) * slotBytes);
                stackOffset += stackSize;
            }

            if (returnsThroughSharedBuffer)
            {
                if (general < intCount)
                {
                    sharedGenericReturnInput = AbiSpec.IntArgBaseIndex + general;
                    general++;
                }
                else
                {
                    sharedGenericReturnStack = stackOffset;
                    stackOffset += slotBytes;
                }
            }

            if (general >= intCount)
            {
                runtimeMethodStack = stackOffset;
            }

            arguments = builder.ToImmutable();
            return true;
        }
    }
}
