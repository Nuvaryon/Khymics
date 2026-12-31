using System.Collections.Immutable;

namespace Khymics.Decompiler.Binary;

public sealed partial class ElfImage
{
    private ImmutableArray<ElfSymbol> _dynamicSymbols = [];
    private ImmutableArray<ElfSymbol> _staticSymbols = [];
    private ImmutableArray<ElfRelocation> _relocations = [];
    private ImmutableArray<ElfRelocation> _pltRelocations = [];
    private ImmutableArray<ElfAddressRange> _gotRanges = [];
    private Dictionary<ulong, ElfRelocation> _relocationsByOffset = [];
    private Dictionary<ulong, string> _importsByGotSlot = [];

    public ImmutableArray<ElfSymbol> DynamicSymbols => _dynamicSymbols;

    public ImmutableArray<ElfSymbol> StaticSymbols => _staticSymbols;

    public ImmutableArray<ElfRelocation> Relocations => _relocations;

    public ImmutableArray<ElfRelocation> PltRelocations => _pltRelocations;

    public ImmutableArray<ElfAddressRange> GotRanges => _gotRanges;

    public ElfAddressRange? PltRange { get; private set; }

    public ulong? PltGotAddress { get; private set; }

    public ImmutableArray<ElfAddressRange> PltRanges { get; private set; } = [];

    public IReadOnlyDictionary<ulong, ElfRelocation> RelocationsByOffset =>
        _relocationsByOffset;

    public IReadOnlyDictionary<ulong, string> ImportsByGotSlot => _importsByGotSlot;

    public bool TryGetRelocation(ulong address, out ElfRelocation? relocation) =>
        _relocationsByOffset.TryGetValue(address, out relocation);

    public bool TryGetImportForGotSlot(ulong address, out string? symbol) =>
        _importsByGotSlot.TryGetValue(address, out symbol);

    public bool TryReadRelocatedPointer(ulong virtualAddress, out ulong value)
    {
        if (TryGetRelocationTarget(virtualAddress, out value))
        {
            return true;
        }

        if (TryReadPointer(virtualAddress, out value))
        {
            return true;
        }

        // BSS（在 PT_LOAD 的 memsz 内、不在 filesz 内）加载时是 0；没有 RELATIVE 就是空指针。
        if (LoadSegments.Any(segment => segment.ContainsMemoryAddress(virtualAddress)))
        {
            value = 0;
            return true;
        }

        value = 0;
        return false;
    }

    public ulong ReadRelocatedPointer(ulong virtualAddress)
    {
        if (TryReadRelocatedPointer(virtualAddress, out var value))
        {
            return value;
        }

        throw new InvalidDataException($"无法读取指针 0x{virtualAddress:X}：不在 PT_LOAD。");
    }

    public bool TryGetRelocationTarget(ulong address, out ulong target)
    {
        if (!_relocationsByOffset.TryGetValue(address, out var relocation))
        {
            target = 0;
            return false;
        }

        // 必须核验重定位类型：R_AARCH64_NONE(0)、IRELATIVE(1032, 解析器地址非目标)、TLS(1028..1031)、COPY(1024) 均非静态指针目标。
        if (!TryClassifyPointerRelocation(relocation.Type, out var kind))
        {
            target = 0;
            return false;
        }

        long addend;
        if (relocation.Addend.HasValue)
        {
            addend = relocation.Addend.Value;
        }
        else
        {
            // SHT_REL / RELR：隐式 addend 原位存放在被重定位地址处，绝不能按 0 静默丢弃。
            // 32 位 SHT_REL 非 RELATIVE 重定位的隐式加数是有符号 32 位补码（如 0xFFFFFFFC = -4）；RELATIVE 为无符号地址保持正值。
            if (!TryReadPointer(address, out var implicitWord))
            {
                target = 0;
                return false;
            }

            addend = PointerSize == 4 && kind != PointerRelocationKind.Relative
                ? unchecked((int)(uint)implicitWord)
                : unchecked((long)implicitWord);
        }

        if (kind == PointerRelocationKind.Relative)
        {
            if (addend < 0)
            {
                target = 0;
                return false;
            }

            target = unchecked((ulong)addend);
            return true;
        }

        // 符号型重定位（ABS64 / GLOB_DAT / JUMP_SLOT）：目标 = symbol.Value + addend。
        // 若 SymbolIndex != 0 但 SymbolValue 为 0（外部未定义导入符号，如 __cxa_throw / puts），
        // 绝不能返回 target = 0 的假地址。
        if (relocation.SymbolIndex != 0)
        {
            if (relocation.SymbolValue != 0)
            {
                var symValue = relocation.SymbolValue;
                if (addend >= 0)
                {
                    var delta = (ulong)addend;
                    if (symValue > ulong.MaxValue - delta)
                    {
                        target = 0;
                        return false;
                    }

                    target = symValue + delta;
                }
                else
                {
                    var delta = SafeNumerics.UnsignedAbs(addend);
                    if (symValue < delta)
                    {
                        target = 0;
                        return false;
                    }

                    target = symValue - delta;
                }

                return true;
            }

            target = 0;
            return false;
        }

        if (kind == PointerRelocationKind.Absolute && addend >= 0)
        {
            target = unchecked((ulong)addend);
            return true;
        }

        target = 0;
        return false;
    }

    private enum PointerRelocationKind
    {
        Relative,
        Absolute,
        SymbolSlot
    }

    private bool TryClassifyPointerRelocation(uint type, out PointerRelocationKind kind)
    {
        if (type == 0)
        {
            kind = default;
            return false;
        }

        switch (Machine)
        {
            case ElfMachine.AArch64:
                switch (type)
                {
                    case 1027: // R_AARCH64_RELATIVE
                        kind = PointerRelocationKind.Relative;
                        return true;
                    case 257: // R_AARCH64_ABS64
                        kind = PointerRelocationKind.Absolute;
                        return true;
                    case 1025: // R_AARCH64_GLOB_DAT
                    case 1026: // R_AARCH64_JUMP_SLOT
                        kind = PointerRelocationKind.SymbolSlot;
                        return true;
                    default:
                        // 排除 R_AARCH64_COPY(1024)、TLS(1028..1031)、R_AARCH64_IRELATIVE(1032) 等非静态指针重定位。
                        kind = default;
                        return false;
                }
            case ElfMachine.X64:
                switch (type)
                {
                    case 8: // R_X86_64_RELATIVE
                        kind = PointerRelocationKind.Relative;
                        return true;
                    case 1: // R_X86_64_64
                        kind = PointerRelocationKind.Absolute;
                        return true;
                    case 6: // R_X86_64_GLOB_DAT
                    case 7: // R_X86_64_JUMP_SLOT
                        kind = PointerRelocationKind.SymbolSlot;
                        return true;
                    default:
                        kind = default;
                        return false;
                }
            case ElfMachine.Arm:
                switch (type)
                {
                    case 23: // R_ARM_RELATIVE
                        kind = PointerRelocationKind.Relative;
                        return true;
                    case 2: // R_ARM_ABS32
                        kind = PointerRelocationKind.Absolute;
                        return true;
                    case 21: // R_ARM_GLOB_DAT
                    case 22: // R_ARM_JUMP_SLOT
                        kind = PointerRelocationKind.SymbolSlot;
                        return true;
                    default:
                        kind = default;
                        return false;
                }
            case ElfMachine.X86:
                switch (type)
                {
                    case 8: // R_386_RELATIVE
                        kind = PointerRelocationKind.Relative;
                        return true;
                    case 1: // R_386_32
                        kind = PointerRelocationKind.Absolute;
                        return true;
                    case 6: // R_386_GLOB_DAT
                    case 7: // R_386_JMP_SLOT
                        kind = PointerRelocationKind.SymbolSlot;
                        return true;
                    default:
                        kind = default;
                        return false;
                }
            case ElfMachine.RiscV:
                switch (type)
                {
                    case 3: // R_RISCV_RELATIVE
                        kind = PointerRelocationKind.Relative;
                        return true;
                    case 1: // R_RISCV_32
                    case 2: // R_RISCV_64
                        kind = PointerRelocationKind.Absolute;
                        return true;
                    case 5: // R_RISCV_JUMP_SLOT
                        kind = PointerRelocationKind.SymbolSlot;
                        return true;
                    default:
                        kind = default;
                        return false;
                }
            default:
                kind = default;
                return false;
        }
    }
}
