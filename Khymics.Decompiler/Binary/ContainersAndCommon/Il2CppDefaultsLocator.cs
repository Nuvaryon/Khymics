using System.Buffers.Binary;
using Khymics.Decompiler.Disassembly;

namespace Khymics.Decompiler.Binary;

public interface IConstantReturnExtractor
{
    ulong? TryExtractReturnTargetAddress(
        IBinaryImage image,
        IInstructionDecoder decoder,
        ulong entryAddress);
}

public sealed class Arm64ConstantReturnExtractor : IConstantReturnExtractor
{
    public ulong? TryExtractReturnTargetAddress(
        IBinaryImage image,
        IInstructionDecoder decoder,
        ulong entryAddress)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(decoder);

        var address = entryAddress;
        var registers = new Dictionary<int, ulong>();
        for (var step = 0; step < 12; step++)
        {
            if (!image.TryReadBytes(address, 4, out var code))
            {
                return null;
            }

            var decoded = decoder.Decode(code.Span, address, 1);
            if (!decoded.Success || decoded.Instructions.IsDefaultOrEmpty)
            {
                return null;
            }

            var instruction = decoded.Instructions[0];
            var mnemonic = instruction.NormalizedMnemonic;
            var operands = instruction.Operands;
            switch (mnemonic)
            {
                case "bti" or "paciasp" or "pacibsp" or "hint" or "nop":
                    break;
                case "b" when instruction.BranchTarget is { } target:
                    address = target;
                    registers.Clear();
                    continue;
                case "adrp" when operands is [{ Register: { } page }, { Immediate: { } value }]:
                    registers[page.Index] = unchecked((ulong)value);
                    break;
                case "add" when operands is [{ Register: { } target }, { Register: { } source }, { Immediate: { } addend }]
                                && registers.TryGetValue(source.Index, out var sourceValue):
                    registers[target.Index] = unchecked(sourceValue + (ulong)addend);
                    break;
                case "ldr" when operands is [{ Register: { } target }, { Memory: { Base: { } basis, Index: null } memory }]
                                && registers.TryGetValue(basis.Index, out var baseValue):
                {
                    var slot = unchecked(baseValue + (ulong)memory.Displacement);
                    if (image.TryGetRelocationTarget(slot, out var gotTarget))
                    {
                        registers[target.Index] = gotTarget;
                        break;
                    }

                    if (target.Index == 0 && target.Class == RegisterClass.GeneralPurpose)
                    {
                        return slot;
                    }

                    return null;
                }
                case "ret" or "retaa" or "retab":
                    return null;
                default:
                    return null;
            }

            address = instruction.NextAddress;
        }

        return null;
    }
}

public sealed class X64ConstantReturnExtractor : IConstantReturnExtractor
{
    public ulong? TryExtractReturnTargetAddress(
        IBinaryImage image,
        IInstructionDecoder decoder,
        ulong entryAddress)
    {
        ArgumentNullException.ThrowIfNull(image);

        var address = entryAddress;
        ulong? rax = null;
        for (var step = 0; step < 16; step++)
        {
            if (!TryReadMaxBytes(image, address, 15, out var code))
            {
                return null;
            }

            var span = code.Span;
            if (span.Length >= 4 && span[0] == 0xF3 && span[1] == 0x0F && span[2] == 0x1E && span[3] == 0xFA) // endbr64
            {
                address += 4;
                continue;
            }

            if (span[0] == 0x90) // nop
            {
                address += 1;
                continue;
            }

            if (span.Length >= 2 && span[0] == 0x66 && span[1] == 0x90) // 2B nop
            {
                address += 2;
                continue;
            }

            if (span.Length >= 4 && span[0] == 0x48 && span[1] == 0x83 && span[2] is 0xEC or 0xC4) // sub/add rsp, imm8
            {
                address += 4;
                continue;
            }

            if (span.Length >= 5 && span[0] == 0xE9) // jmp rel32
            {
                var disp = BinaryPrimitives.ReadInt32LittleEndian(span.Slice(1, 4));
                address = unchecked((ulong)((long)(address + 5) + disp));
                rax = null;
                continue;
            }

            if (span.Length >= 6 && span[0] == 0xFF && span[1] == 0x25) // jmp [rip+disp32]
            {
                var disp = BinaryPrimitives.ReadInt32LittleEndian(span.Slice(2, 4));
                var slot = unchecked((ulong)((long)(address + 6) + disp));
                if (!image.TryGetRelocationTarget(slot, out var target)
                    && !image.TryReadRelocatedPointer(slot, out target))
                {
                    return null;
                }

                if (target == 0)
                {
                    return null;
                }

                address = target;
                rax = null;
                continue;
            }

            if (span.Length >= 7 && span[0] == 0x48 && span[1] == 0x8B && span[2] == 0x05) // mov rax, [rip+disp32]
            {
                var disp = BinaryPrimitives.ReadInt32LittleEndian(span.Slice(3, 4));
                var slot = unchecked((ulong)((long)(address + 7) + disp));
                if (image.TryGetRelocationTarget(slot, out var gotTarget))
                {
                    rax = gotTarget;
                    address += 7;
                    continue;
                }

                return slot;
            }

            if (span.Length >= 7 && span[0] == 0x48 && span[1] == 0x8D && span[2] == 0x05) // lea rax, [rip+disp32]
            {
                var disp = BinaryPrimitives.ReadInt32LittleEndian(span.Slice(3, 4));
                rax = unchecked((ulong)((long)(address + 7) + disp));
                address += 7;
                continue;
            }

            if (span.Length >= 3 && span[0] == 0x48 && span[1] == 0x8B && span[2] == 0x00) // mov rax, [rax]
            {
                return rax;
            }

            if (span.Length >= 4 && span[0] == 0x48 && span[1] == 0x8B && span[2] == 0x40) // mov rax, [rax+disp8]
            {
                return rax is { } baseAddr ? unchecked((ulong)((long)baseAddr + (sbyte)span[3])) : null;
            }

            if (span.Length >= 7 && span[0] == 0x48 && span[1] == 0x8B && span[2] == 0x80) // mov rax, [rax+disp32]
            {
                var disp = BinaryPrimitives.ReadInt32LittleEndian(span.Slice(3, 4));
                return rax is { } baseAddr ? unchecked((ulong)((long)baseAddr + disp)) : null;
            }

            if (span[0] == 0xC3) // ret
            {
                return rax;
            }

            return null;
        }

        return null;
    }

    private static bool TryReadMaxBytes(IBinaryImage image, ulong address, int maxBytes, out ReadOnlyMemory<byte> bytes)
    {
        for (var size = maxBytes; size >= 1; size--)
        {
            if (image.TryReadBytes(address, size, out bytes))
            {
                return true;
            }
        }

        bytes = ReadOnlyMemory<byte>.Empty;
        return false;
    }
}

public sealed class Arm32ConstantReturnExtractor : IConstantReturnExtractor
{
    public ulong? TryExtractReturnTargetAddress(
        IBinaryImage image,
        IInstructionDecoder decoder,
        ulong entryAddress)
    {
        ArgumentNullException.ThrowIfNull(image);

        var address = entryAddress & ~1UL;
        ulong? r0 = null;
        for (var step = 0; step < 12; step++)
        {
            if (!image.TryReadUInt32(address, out var word))
            {
                return null;
            }

            if (word is 0xE320F000u or 0xE1A00000u) // nop / mov r0, r0
            {
                address += 4;
                continue;
            }

            if ((word & 0xFF000000u) == 0xEA000000u) // b imm24
            {
                var imm = ((int)(word << 8)) >> 6;
                address = unchecked((ulong)((long)address + 8 + imm));
                r0 = null;
                continue;
            }

            if ((word & 0xFF7FF000u) == 0xE51F0000u) // ldr r0, [pc, #±imm12]
            {
                var imm12 = word & 0xFFFu;
                var delta = (word & 0x00800000u) != 0 ? (long)imm12 : -(long)imm12;
                var litVa = unchecked((ulong)((long)address + 8 + delta));
                if (!image.TryReadRelocatedPointer(litVa, out var litVal))
                {
                    return null;
                }

                r0 = litVal;
                address += 4;
                continue;
            }

            if ((word & 0xFFFFF000u) == 0xE5900000u) // ldr r0, [r0, #imm12]
            {
                return r0 is { } baseAddr ? baseAddr + (word & 0xFFFu) : null;
            }

            if (word is 0xE12FFF1Eu or 0xE1A0F00Eu) // bx lr / mov pc, lr
            {
                return r0;
            }

            return null;
        }

        return null;
    }
}

public sealed class X86ConstantReturnExtractor : IConstantReturnExtractor
{
    public ulong? TryExtractReturnTargetAddress(
        IBinaryImage image,
        IInstructionDecoder decoder,
        ulong entryAddress)
    {
        ArgumentNullException.ThrowIfNull(image);

        var address = entryAddress;
        ulong? eax = null;
        for (var step = 0; step < 12; step++)
        {
            if (!TryReadMaxBytes(image, address, 8, out var code))
            {
                return null;
            }

            var span = code.Span;
            if (span[0] is 0x90 or 0x55 or 0x5D) // nop / push ebp / pop ebp
            {
                address += 1;
                continue;
            }

            if (span.Length >= 2 && span[0] == 0x89 && span[1] == 0xE5) // mov ebp, esp
            {
                address += 2;
                continue;
            }

            if (span.Length >= 5 && span[0] == 0xE9) // jmp rel32
            {
                var disp = BinaryPrimitives.ReadInt32LittleEndian(span.Slice(1, 4));
                address = unchecked((ulong)((long)(address + 5) + disp));
                eax = null;
                continue;
            }

            if (span.Length >= 5 && span[0] == 0xA1) // mov eax, [abs32]
            {
                ulong slot = BinaryPrimitives.ReadUInt32LittleEndian(span.Slice(1, 4));
                if (image.TryGetRelocationTarget(slot, out var gotTarget))
                {
                    eax = gotTarget;
                    address += 5;
                    continue;
                }

                return slot;
            }

            if (span.Length >= 5 && span[0] == 0xB8) // mov eax, imm32
            {
                eax = BinaryPrimitives.ReadUInt32LittleEndian(span.Slice(1, 4));
                address += 5;
                continue;
            }

            if (span[0] == 0xC3) // ret
            {
                return eax;
            }

            return null;
        }

        return null;
    }

    private static bool TryReadMaxBytes(IBinaryImage image, ulong address, int maxBytes, out ReadOnlyMemory<byte> bytes)
    {
        for (var size = maxBytes; size >= 1; size--)
        {
            if (image.TryReadBytes(address, size, out bytes))
            {
                return true;
            }
        }

        bytes = ReadOnlyMemory<byte>.Empty;
        return false;
    }
}

/// <summary>
/// 找 <c>il2cpp_defaults</c> 这张全局表的地址。它不在导出表里，但导出的 API
/// <c>il2cpp_get_corlib()</c> 在 2020–6000 的 libil2cpp 里都是
/// <c>return Image::GetCorlib();</c>，而 <c>Image::GetCorlib()</c> 就是 <c>return il2cpp_defaults.corlib;</c>。
/// </summary>
public static class Il2CppDefaultsLocator
{
    public static ulong? Find(
        IBinaryImage image,
        IInstructionDecoder decoder,
        long corlibOffset,
        IConstantReturnExtractor? extractor = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        if (!image.TryFindSymbol("il2cpp_get_corlib", out var entry, allowLeadingUnderscore: true)
            || entry is null
            || entry.IsImported
            || entry.VirtualAddress == 0)
        {
            return null;
        }

        var resolvedExtractor = extractor ?? ForArchitecture(image.Architecture);
        if (resolvedExtractor is null)
        {
            return null;
        }

        var slot = resolvedExtractor.TryExtractReturnTargetAddress(image, decoder, entry.VirtualAddress);
        return slot is { } target ? unchecked(target - (ulong)corlibOffset) : null;
    }

    private static IConstantReturnExtractor? ForArchitecture(BinaryArchitecture architecture) =>
        architecture switch
        {
            BinaryArchitecture.AArch64 => new Arm64ConstantReturnExtractor(),
            BinaryArchitecture.X64 => new X64ConstantReturnExtractor(),
            BinaryArchitecture.Arm32 => new Arm32ConstantReturnExtractor(),
            BinaryArchitecture.X86 => new X86ConstantReturnExtractor(),
            _ => null
        };
}
