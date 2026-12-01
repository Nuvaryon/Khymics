namespace Khymics.Decompiler.Binary;

/// <summary>
/// AArch64 ELF 的 <c>.plt</c> 槽位。调用方 <c>bl</c> 的是桩地址，不是 GOT 槽。
///
/// 每个桩自己说得出它跳哪一格 GOT：<c>adrp x16, page; ldr x17, [x16, #off]; add x16, x16, #off; br x17</c>
/// （开了 BTI / PAC 时前面多一条 <c>bti c</c>、<c>br</c> 前多一条 <c>autia1716</c>）。那一格上的重定位带着导入符号——
/// 按桩解码、按 GOT 槽找符号，不依赖「桩与 <c>.rela.plt</c> 一一对应、按顺序排」。
/// 保护壳会把一部分导入从 <c>.rela.plt</c> 里摘掉自己在运行时绑（Google Play PairIP：586 个桩只留 387 条重定位，
/// memcpy / pthread_* 等 200 个摘掉了），桩数与重定位数对不上；按顺序数的老办法这时一个名字都给不出，
/// <c>__cxa_begin_catch</c> / <c>__cxa_end_catch</c> 也跟着认不出，所有 finally / catch 的落地点都留成未知调用。
/// 摘掉了重定位的桩没有名字（镜像里没有这条事实），照旧是未知的外部调用。
/// 桩一个都解不出（别的 PLT 形式）时才退回按 <c>.rela.plt</c> 顺序数：GNU 是 32 字节的解析器再加 16 字节一个的桩。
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

    public static IReadOnlyDictionary<ulong, string> FromImage(ElfImage image)
    {
        ArgumentNullException.ThrowIfNull(image);
        if (!image.PltRanges.IsDefaultOrEmpty)
        {
            var decoded = new Dictionary<ulong, string>();
            foreach (var range in image.PltRanges)
            {
                foreach (var pair in FromStubs(image, range))
                {
                    decoded.TryAdd(pair.Key, pair.Value);
                }
            }

            if (decoded.Count > 0)
            {
                return decoded;
            }

            return image.PltRange is { } primary ? FromOrder(image, primary) : decoded;
        }

        if (image.PltRange is { } plt)
        {
            var decoded = FromStubs(image, plt);
            return decoded.Count > 0 ? decoded : FromOrder(image, plt);
        }

        // 去节表（section-stripped）二进制没有 `.plt` 节头，但 PT_DYNAMIC 已恢复 DT_JMPREL 或 -z now 的 GLOB_DAT 导入表：
        // 在可执行 PT_LOAD 段中按标准 AArch64 PLT / .plt.got 桩模式匹配目标命中导入 GOT 槽的桩地址。
        if (!image.PltRelocations.IsDefaultOrEmpty || image.ImportsByGotSlot.Count > 0)
        {
            var recovered = new Dictionary<ulong, string>();
            foreach (var segment in image.LoadSegments)
            {
                if (!segment.Permissions.HasFlag(ElfSegmentPermissions.Execute) || segment.FileSize < 12)
                {
                    continue;
                }

                var range = new ElfAddressRange(segment.VirtualAddress, segment.FileSize);
                foreach (var pair in FromStubs(image, range))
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

    /// <summary>逐条指令扫 <c>.plt</c>：认得出桩的地方按它读的 GOT 槽取符号。</summary>
    private static Dictionary<ulong, string> FromStubs(ElfImage image, ElfAddressRange plt)
    {
        var mapped = new Dictionary<ulong, string>();
        for (var address = plt.Start; plt.Contains(address) && plt.Contains(address + 11); address += 4)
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

    /// <summary>
    /// <paramref name="address"/> 处是不是一个桩的 <c>adrp x16</c>：同时支持标准 16B lazy PLT 桩
    /// （含 BTI <c>c</c>/<c>jc</c>、PAC <c>autia1716</c>/<c>braa</c>/<c>brab</c>）以及现代 LLD <c>-z now</c> 12B <c>.plt.got</c> 桩。
    /// </summary>
    internal static bool TryStubSlot(ElfImage image, ElfAddressRange plt, ulong address, out ulong slot, out ulong entry)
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
        if (address >= plt.Start + 4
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

        var header = HeaderSize(plt.Size, image.PltRelocations.Length);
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

            var address = plt.Start + (ulong)header + (ulong)index * StubSize;
            if (!plt.Contains(address))
            {
                continue;
            }

            mapped[address] = name;
        }

        return mapped;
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
}
