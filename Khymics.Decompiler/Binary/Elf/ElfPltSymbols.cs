using System.Buffers.Binary;
using System.Numerics;

namespace Khymics.Decompiler.Binary;

/// <summary>
/// 多架构 / 多格式导入桩符号解析器：
/// <list type="bullet">
/// <item>ELF：<c>.plt</c> / <c>.plt.sec</c> / <c>.plt.got</c> 桩解码（AArch64、ARM32、x64、x86、RISC-V 32/64），无桩匹配时退回按重定位顺序推导；</item>
/// <item>Mach-O：<c>__stubs</c>（<c>LC_DYSYMTAB</c> 间接符号 + AArch64/x64 桩指令解码）；</item>
/// <item>PE：IAT 导入槽与 <c>FF 25</c> jmp thunk 映射。</item>
/// </list>
/// </summary>
public static class ElfPltSymbols
{
    public const int StubSize = 16;

    private const uint BranchTargetIdentificationC = 0xD503245F;
    private const uint BranchTargetIdentificationJc = 0xD50324DF;
    private const uint AuthenticateIa1716 = 0xD503219F;
    private const uint BranchX17 = 0xD61F0220;
    private const uint BranchX16 = 0xD61F0200;
    private const uint BranchAuthIaZeroX16 = 0xD61F0A1F; // braaz x16
    private const uint BranchAuthIbZeroX16 = 0xD61F0E1F; // brabz x16
    private const uint BranchAuthIaX17X16 = 0xD71F0A30; // braa x17, x16
    private const uint BranchAuthIbX17X16 = 0xD71F0E30; // brab x17, x16

    public static IReadOnlyDictionary<ulong, string> FromImage(IBinaryImage image)
    {
        ArgumentNullException.ThrowIfNull(image);
        return image.Format switch
        {
            BinaryFormat.Elf => FromElfImage(image),
            BinaryFormat.MachO => FromMachOImage(image),
            BinaryFormat.Pe => FromPeImage(image),
            _ => new Dictionary<ulong, string>()
        };
    }

    private static Dictionary<ulong, string> FromElfImage(IBinaryImage image)
    {
        var pltSections = image.Sections
            .Where(s => s.Name is ".plt" or ".plt.sec" or ".plt.got")
            .ToArray();

        if (pltSections.Length > 0)
        {
            var decoded = new Dictionary<ulong, string>();
            foreach (var sec in pltSections)
            {
                foreach (var pair in FromElfRange(image, sec))
                {
                    decoded.TryAdd(pair.Key, pair.Value);
                }
            }

            if (decoded.Count > 0)
            {
                return StructuralPltVerifier.VerifyAndRecoverAArch64(image, decoded);
            }

            if (image is ElfImage elf && elf.PltRange is { } primary)
            {
                return StructuralPltVerifier.VerifyAndRecoverAArch64(image, FromOrder(elf, primary));
            }

            return StructuralPltVerifier.VerifyAndRecoverAArch64(image, decoded);
        }

        // 去节表 ELF 回退：扫描可执行段以匹配指向导入 GOT 槽的桩。
        var hasDynamicImports = image is ElfImage elfImg
            ? (!elfImg.PltRelocations.IsDefaultOrEmpty || elfImg.ImportsByGotSlot.Count > 0)
            : !image.Imports.IsEmpty;
        if (hasDynamicImports)
        {
            var recovered = new Dictionary<ulong, string>();
            foreach (var range in image.ExecutableMemoryRanges)
            {
                if (range.FileSize < 6)
                {
                    continue;
                }

                var sec = new BinarySectionRange(".plt", range.VirtualAddress, range.FileSize, range.IsReadable, range.IsWritable, range.IsExecutable);
                foreach (var pair in FromElfRange(image, sec))
                {
                    recovered.TryAdd(pair.Key, pair.Value);
                }
            }

            if (recovered.Count > 0)
            {
                return recovered;
            }
        }

        return new Dictionary<ulong, string>();
    }

    private static Dictionary<ulong, string> FromElfRange(IBinaryImage image, BinarySectionRange range) =>
        image.Architecture switch
        {
            BinaryArchitecture.AArch64 => FromAArch64Stubs(image, range),
            BinaryArchitecture.Arm32 => FromArm32Stubs(image, range),
            BinaryArchitecture.X64 => FromX64Stubs(image, range),
            BinaryArchitecture.X86 => FromX86Stubs(image, range),
            BinaryArchitecture.RiscV32 or BinaryArchitecture.RiscV64 => FromRiscVStubs(image, range),
            _ => new Dictionary<ulong, string>()
        };

    private static Dictionary<ulong, string> FromMachOImage(IBinaryImage image)
    {
        var mapped = new Dictionary<ulong, string>();
        var stubs = image.FindNamedSection("__stubs");
        if (stubs is null || stubs.Size == 0)
        {
            return mapped;
        }

        var stubEnd = checked(stubs.VirtualAddress + stubs.Size);
        foreach (var addr in image.RelocatedSlotAddresses)
        {
            if (addr >= stubs.VirtualAddress
                && addr < stubEnd
                && image.TryGetImportForGotSlot(addr, out var symbol)
                && StripVersion(symbol) is { Length: > 0 } name)
            {
                mapped.TryAdd(addr, name);
            }
        }

        if (image.Architecture == BinaryArchitecture.AArch64)
        {
            foreach (var pair in FromAArch64Stubs(image, stubs))
            {
                mapped.TryAdd(pair.Key, pair.Value);
            }
        }
        else if (image.Architecture == BinaryArchitecture.X64)
        {
            foreach (var pair in FromX64Stubs(image, stubs))
            {
                mapped.TryAdd(pair.Key, pair.Value);
            }
        }

        return mapped;
    }

    private static Dictionary<ulong, string> FromPeImage(IBinaryImage image)
    {
        var mapped = new Dictionary<ulong, string>();
        foreach (var sym in image.Imports)
        {
            if (sym.VirtualAddress != 0 && StripVersion(sym.Name) is { Length: > 0 } name)
            {
                mapped.TryAdd(sym.VirtualAddress, name);
            }
        }

        foreach (var sec in image.Sections)
        {
            if (!sec.IsExecutable || sec.IsNoBits || sec.Size < 6)
            {
                continue;
            }

            if (image.Architecture == BinaryArchitecture.X64)
            {
                foreach (var pair in FromX64Stubs(image, sec))
                {
                    mapped.TryAdd(pair.Key, pair.Value);
                }
            }
            else if (image.Architecture == BinaryArchitecture.X86)
            {
                foreach (var pair in FromX86Stubs(image, sec))
                {
                    mapped.TryAdd(pair.Key, pair.Value);
                }
            }
        }

        return mapped;
    }

    /// <summary>逐条指令扫 AArch64 <c>.plt</c> / <c>__stubs</c>：认得出桩的地方按它读的 GOT 槽取符号。</summary>
    private static Dictionary<ulong, string> FromAArch64Stubs(IBinaryImage image, BinarySectionRange plt)
    {
        var mapped = new Dictionary<ulong, string>();
        if (plt.Size < 12)
        {
            return mapped;
        }

        var end = checked(plt.VirtualAddress + plt.Size);
        for (var address = plt.VirtualAddress; address + 12 <= end; address += 4)
        {
            if (!TryStubSlot(image, plt, address, out var slot, out var entry)
                || !image.TryGetImportForGotSlot(slot, out var symbol)
                || StripVersion(symbol) is not { Length: > 0 } name)
            {
                continue;
            }

            mapped[entry] = name;
        }

        return mapped;
    }

    private static Dictionary<ulong, string> FromArm32Stubs(IBinaryImage image, BinarySectionRange plt)
    {
        var mapped = new Dictionary<ulong, string>();
        if (plt.Size < 12)
        {
            return mapped;
        }

        var end = checked(plt.VirtualAddress + plt.Size);
        for (var address = plt.VirtualAddress; address + 12 <= end; address += 4)
        {
            if (!image.TryReadUInt32(address, out var w0)
                || !image.TryReadUInt32(address + 4, out var w1)
                || !image.TryReadUInt32(address + 8, out var w2))
            {
                continue;
            }

            ulong slot = 0;
            var matched = false;
            // 标准 ARM32 12B PLT: add ip, pc, #imm0; add ip, ip, #imm1; ldr pc, [ip, #imm2](!)
            if ((w0 & 0xFFFFF000u) == 0xE28FC000u
                && (w1 & 0xFFFFF000u) == 0xE28CC000u
                && (w2 & 0xFF5FF000u) is 0xE51CF000u or 0xE53CF000u)
            {
                var imm0 = DecodeArmRotatedImm(w0);
                var imm1 = DecodeArmRotatedImm(w1);
                var imm2 = w2 & 0xFFFu;
                var signed2 = (w2 & 0x00800000u) != 0 ? (long)imm2 : -(long)imm2;
                slot = unchecked((ulong)((long)(address + 8) + imm0 + imm1 + signed2));
                matched = true;
            }
            // LLD 16B ARM32 PLT: ldr ip, [pc, #4]; add ip, pc, ip; ldr pc, [ip]; .word offset
            else if (w0 == 0xE59FC004u
                && w1 == 0xE08FC00Cu
                && w2 == 0xE59CF000u
                && address + 16 <= end
                && image.TryReadUInt32(address + 12, out var lit))
            {
                slot = unchecked((ulong)((long)(address + 12) + (int)lit));
                matched = true;
            }

            if (matched
                && image.TryGetImportForGotSlot(slot, out var symbol)
                && StripVersion(symbol) is { Length: > 0 } name)
            {
                mapped[address] = name;
            }
        }

        return mapped;
    }

    private static Dictionary<ulong, string> FromX64Stubs(IBinaryImage image, BinarySectionRange plt)
    {
        var mapped = new Dictionary<ulong, string>();
        if (plt.Size < 6 || !image.TryReadBytes(plt.VirtualAddress, checked((int)Math.Min(plt.Size, (ulong)int.MaxValue)), out var mem))
        {
            return mapped;
        }

        var span = mem.Span;
        for (var i = 0; i <= span.Length - 6; i++)
        {
            if (span[i] != 0xFF || span[i + 1] != 0x25)
            {
                continue;
            }

            var disp = BinaryPrimitives.ReadInt32LittleEndian(span.Slice(i + 2, 4));
            var jmpVa = plt.VirtualAddress + (ulong)i;
            var slot = unchecked((ulong)((long)(jmpVa + 6) + disp));
            if (!image.TryGetImportForGotSlot(slot, out var symbol)
                || StripVersion(symbol) is not { Length: > 0 } name)
            {
                continue;
            }

            var entry = jmpVa;
            if (i >= 1 && span[i - 1] == 0xF2) // bnd prefix
            {
                entry -= 1;
                if (i >= 5 && span[i - 5] == 0xF3 && span[i - 4] == 0x0F && span[i - 3] == 0x1E && span[i - 2] == 0xFA)
                {
                    entry -= 4;
                }
            }
            else if (i >= 4 && span[i - 4] == 0xF3 && span[i - 3] == 0x0F && span[i - 2] == 0x1E && span[i - 1] == 0xFA) // endbr64
            {
                entry -= 4;
            }

            mapped.TryAdd(entry, name);
        }

        return mapped;
    }

    private static Dictionary<ulong, string> FromX86Stubs(IBinaryImage image, BinarySectionRange plt)
    {
        var mapped = new Dictionary<ulong, string>();
        if (plt.Size < 6 || !image.TryReadBytes(plt.VirtualAddress, checked((int)Math.Min(plt.Size, (ulong)int.MaxValue)), out var mem))
        {
            return mapped;
        }

        var gotBase = (image.FindNamedSection(".got.plt") ?? image.FindNamedSection(".got"))?.VirtualAddress
            ?? (image as ElfImage)?.PltGotAddress
            ?? 0UL;

        var span = mem.Span;
        for (var i = 0; i <= span.Length - 6; i++)
        {
            if (span[i] != 0xFF)
            {
                continue;
            }

            ulong slot;
            if (span[i + 1] == 0x25) // jmp [abs32]
            {
                slot = BinaryPrimitives.ReadUInt32LittleEndian(span.Slice(i + 2, 4));
            }
            else if (span[i + 1] == 0xA3 && gotBase != 0) // jmp [ebx + disp32]
            {
                var disp = BinaryPrimitives.ReadInt32LittleEndian(span.Slice(i + 2, 4));
                slot = unchecked((ulong)((long)gotBase + disp));
            }
            else
            {
                continue;
            }

            if (!image.TryGetImportForGotSlot(slot, out var symbol)
                || StripVersion(symbol) is not { Length: > 0 } name)
            {
                continue;
            }

            var entry = plt.VirtualAddress + (ulong)i;
            if (i >= 4 && span[i - 4] == 0xF3 && span[i - 3] == 0x0F && span[i - 2] == 0x1E && span[i - 1] == 0xFB) // endbr32
            {
                entry -= 4;
            }

            mapped.TryAdd(entry, name);
        }

        return mapped;
    }

    private static Dictionary<ulong, string> FromRiscVStubs(IBinaryImage image, BinarySectionRange plt)
    {
        var mapped = new Dictionary<ulong, string>();
        if (plt.Size < 12)
        {
            return mapped;
        }

        var isRv64 = image.Architecture == BinaryArchitecture.RiscV64;
        var expectedLoadMask = isRv64 ? 0x000E3E03u : 0x000E2E03u; // ld t3, lo(t3) vs lw t3, lo(t3)
        var end = checked(plt.VirtualAddress + plt.Size);
        for (var address = plt.VirtualAddress; address + 12 <= end; address += 2)
        {
            if (!image.TryReadUInt32(address, out var w0)
                || (w0 & 0xFFFu) != 0xE17u // auipc t3, hi20
                || !image.TryReadUInt32(address + 4, out var w1)
                || (w1 & 0x000FFFFFu) != expectedLoadMask
                || !image.TryReadUInt32(address + 8, out var w2)
                || (w2 & 0xFFFFF07Fu) != 0x000E0067u) // jalr t1/x0, t3
            {
                continue;
            }

            var hi20 = (long)(int)(w0 & 0xFFFFF000u);
            var lo12 = (long)((int)w1 >> 20);
            var slot = unchecked((ulong)((long)address + hi20 + lo12));
            if (image.TryGetImportForGotSlot(slot, out var symbol)
                && StripVersion(symbol) is { Length: > 0 } name)
            {
                mapped.TryAdd(address, name);
            }
        }

        return mapped;
    }

    internal static bool TryStubSlot(ElfImage image, ElfAddressRange plt, ulong address, out ulong slot, out ulong entry) =>
        TryStubSlot(
            (IBinaryImage)image,
            new BinarySectionRange(".plt", plt.Start, plt.Size, true, false, true),
            address,
            out slot,
            out entry);

    /// <summary>
    /// <paramref name="address"/> 处是不是一个 AArch64 桩的 <c>adrp x16</c>：同时支持标准 16B lazy PLT 桩
    /// （含 BTI <c>c</c>/<c>jc</c>、PAC <c>autia1716</c>/<c>braa</c>/<c>brab</c>）以及现代 LLD <c>-z now</c> / Mach-O 12B 桩。
    /// </summary>
    internal static bool TryStubSlot(IBinaryImage image, BinarySectionRange plt, ulong address, out ulong slot, out ulong entry)
    {
        slot = 0;
        entry = address;
        if (!image.TryReadUInt32(address, out var adrp)
            || (adrp & 0x9F00001F) != 0x90000010
            || !image.TryReadUInt32(address + 4, out var load))
        {
            return false;
        }

        var isClassic = (load & 0xFFC003FF) == 0xF9400211; // ldr x17, [x16, #imm]
        var isPltGot = (load & 0xFFC003FF) == 0xF9400210;  // ldr x16, [x16, #imm]
        if (!isClassic && !isPltGot)
        {
            return false;
        }

        if (isPltGot)
        {
            if (!image.TryReadUInt32(address + 8, out var br16)
                || br16 is not (BranchX16 or BranchAuthIaZeroX16 or BranchAuthIbZeroX16))
            {
                return false;
            }
        }
        else
        {
            if (!image.TryReadUInt32(address + 8, out var add)
                || (add & 0xFFC003FF) != 0x91000210
                || !image.TryReadUInt32(address + 12, out var jump))
            {
                return false;
            }

            if (jump == AuthenticateIa1716)
            {
                if (!image.TryReadUInt32(address + 16, out jump) || jump != BranchX17)
                {
                    return false;
                }
            }
            else if (jump is not (BranchX17 or BranchAuthIaX17X16 or BranchAuthIbX17X16))
            {
                return false;
            }
        }

        var high = (long)((adrp >> 5) & 0x7FFFF);
        var low = (long)((adrp >> 29) & 3);
        var pages = (high << 2) | low;
        if ((pages & (1L << 20)) != 0)
        {
            pages -= 1L << 21;
        }

        var page = unchecked((ulong)((long)(address & ~0xFFFUL) + (pages << 12)));
        slot = page + ((load >> 10) & 0xFFF) * 8;
        if (address >= plt.VirtualAddress + 4
            && image.TryReadUInt32(address - 4, out var before)
            && before is BranchTargetIdentificationC or BranchTargetIdentificationJc)
        {
            entry = address - 4;
        }

        return true;
    }

    private static Dictionary<ulong, string> FromOrder(ElfImage image, ElfAddressRange plt)
    {
        if (image.PltRelocations.IsDefaultOrEmpty)
        {
            return new Dictionary<ulong, string>();
        }

        var stubSize = image.Machine == ElfMachine.Arm ? 12 : StubSize;
        var header = image.Machine == ElfMachine.Arm
            ? HeaderSizeArm32(plt.Size, image.PltRelocations.Length)
            : HeaderSize(plt.Size, image.PltRelocations.Length);
        if (header < 0)
        {
            return new Dictionary<ulong, string>();
        }

        var mapped = new Dictionary<ulong, string>(image.PltRelocations.Length);
        for (var index = 0; index < image.PltRelocations.Length; index++)
        {
            var name = StripVersion(image.PltRelocations[index].SymbolName);
            if (string.IsNullOrEmpty(name))
            {
                continue;
            }

            var address = plt.Start + (ulong)header + (ulong)index * (ulong)stubSize;
            if (!plt.Contains(address))
            {
                continue;
            }

            mapped[address] = name;
        }

        return mapped;
    }

    private static int HeaderSizeArm32(ulong pltSize, int relocationCount)
    {
        if (relocationCount <= 0)
        {
            return -1;
        }

        var stubs12 = (ulong)relocationCount * 12UL;
        if (pltSize == stubs12 + 20)
        {
            return 20;
        }

        if (pltSize == stubs12 + 16)
        {
            return 16;
        }

        if (pltSize == stubs12)
        {
            return 0;
        }

        return -1;
    }

    internal static int HeaderSize(ulong pltSize, int relocationCount)
    {
        if (relocationCount <= 0)
        {
            return -1;
        }

        var stubs = (ulong)relocationCount * StubSize;
        if (pltSize == stubs + 32)
        {
            return 32;
        }

        if (pltSize == stubs + 16)
        {
            return 16;
        }

        if (pltSize == stubs)
        {
            return 0;
        }

        return -1;
    }

    internal static string StripVersion(string? symbol)
    {
        if (string.IsNullOrEmpty(symbol))
        {
            return string.Empty;
        }

        var version = symbol.IndexOf('@');
        return version < 0 ? symbol : symbol[..version];
    }

    private static uint DecodeArmRotatedImm(uint instructionWord)
    {
        var rotate = (int)((instructionWord >> 8) & 0xFu) * 2;
        var imm8 = instructionWord & 0xFFu;
        return BitOperations.RotateRight(imm8, rotate);
    }
}
