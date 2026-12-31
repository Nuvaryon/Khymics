using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Pipeline;

/// <summary>
/// 用多格式导入桩（ELF <c>.plt</c>、Mach-O <c>__stubs</c>、PE IAT / <c>FF 25</c> thunk）与 GOT/IAT 槽映射回答调用名查询，
/// 并统一规整 Mach-O 符号前导单下划线（如 <c>_abort</c> → <c>abort</c>、<c>___cxa_begin_catch</c> → <c>__cxa_begin_catch</c>）。
/// </summary>
internal sealed class PltImportedSymbolResolver : IImportedSymbolResolver
{
    private readonly IReadOnlyDictionary<ulong, string> _symbols;
    private readonly IBinaryImage? _image;

    public PltImportedSymbolResolver(IReadOnlyDictionary<ulong, string> symbols)
    {
        _symbols = symbols ?? throw new ArgumentNullException(nameof(symbols));
    }

    public PltImportedSymbolResolver(IBinaryImage image, IReadOnlyDictionary<ulong, string>? symbols = null)
    {
        _image = image ?? throw new ArgumentNullException(nameof(image));
        _symbols = MergeExportedAbiSymbols(image, symbols ?? ElfPltSymbols.FromImage(image));
    }

    public static PltImportedSymbolResolver ForImage(IBinaryImage image) => new(image);

    public bool TryGetName(ulong address, out string name)
    {
        if (TryLookupDirectOrGot(address, out var raw))
        {
            name = NormalizeSymbol(raw);
            return true;
        }

        if (_image is not null)
        {
            var peeled = VeneerResolver.ResolveTarget(_image, address);
            if (peeled != address && TryLookupDirectOrGot(peeled, out raw))
            {
                name = NormalizeSymbol(raw);
                return true;
            }

            if (VeneerResolver.TryReadArm64GotStubSlot(_image, peeled, out var gotSlot)
                && _image.TryGetImportForGotSlot(gotSlot, out raw)
                && !string.IsNullOrEmpty(raw))
            {
                name = NormalizeSymbol(raw);
                return true;
            }
        }

        name = string.Empty;
        return false;
    }

    private bool TryLookupDirectOrGot(ulong address, out string raw)
    {
        if (_symbols.TryGetValue(address, out var found) && !string.IsNullOrEmpty(found))
        {
            raw = found;
            return true;
        }

        if (_image is not null
            && _image.TryGetImportForGotSlot(address, out var gotImport)
            && !string.IsNullOrEmpty(gotImport))
        {
            raw = gotImport;
            return true;
        }

        raw = string.Empty;
        return false;
    }

    private string NormalizeSymbol(string raw) =>
        _image?.Format == BinaryFormat.MachO && raw.Length > 1 && raw[0] == '_'
            ? raw[1..]
            : raw;

    internal static IReadOnlyDictionary<ulong, string> MergeExportedAbiSymbols(
        IBinaryImage image,
        IReadOnlyDictionary<ulong, string> pltSymbols)
    {
        var current = pltSymbols;
        if (!image.Exports.IsEmpty)
        {
            Dictionary<ulong, string>? merged = null;
            foreach (var export in image.Exports)
            {
                if (export.VirtualAddress == 0
                    || string.IsNullOrEmpty(export.Name)
                    || pltSymbols.ContainsKey(export.VirtualAddress)
                    || !StructuralPltVerifier.IsStandardAbiOrLibcSymbol(export.Name))
                {
                    continue;
                }

                merged ??= new Dictionary<ulong, string>(pltSymbols);
                merged.TryAdd(export.VirtualAddress, StructuralPltVerifier.StripSymbolVersion(export.Name));
            }

            if (merged is not null)
            {
                current = merged;
            }
        }

        return ExpandVeneerAliases(image, current);
    }

    /// <summary>
    /// 扫描可执行节中的链接器长跳扩程岛（LLD / GNU <c>adrp x16/x17 + add x16/x17 + br x16/x17</c> 与单指令 <c>b #imm26</c>），
    /// 将最终落入已知 PLT / ABI 符号桩的 veneer 入口地址并入符号表，使超过 ±128 MB <c>bl</c> 量程的大型二进制（如 250 MB 级 <c>.text</c>）
    /// 在 <c>NoReturnAnalysis</c> 与 <c>HelperWrapperBinder</c> 中均拥有一致的调用目标身份。
    /// </summary>
    internal static IReadOnlyDictionary<ulong, string> ExpandVeneerAliases(
        IBinaryImage image,
        IReadOnlyDictionary<ulong, string> pltSymbols)
    {
        if (pltSymbols.Count == 0 || image.Architecture != BinaryArchitecture.AArch64)
        {
            return pltSymbols;
        }

        ulong minTarget = ulong.MaxValue;
        ulong maxTarget = 0;
        foreach (var addr in pltSymbols.Keys)
        {
            if (addr < minTarget) minTarget = addr;
            if (addr > maxTarget) maxTarget = addr;
        }

        Dictionary<ulong, string>? expanded = null;
        if (!image.Sections.IsEmpty)
        {
            foreach (var section in image.Sections)
            {
                if (section.IsExecutable && section.VirtualAddress != 0 && section.Size >= 4)
                {
                    ScanExecutableRange(image, section.VirtualAddress, section.Size, pltSymbols, minTarget, maxTarget, ref expanded);
                }
            }
        }
        else
        {
            foreach (var range in image.MemoryRanges)
            {
                if (range.IsExecutable && range.VirtualAddress != 0 && range.FileSize >= 4)
                {
                    ScanExecutableRange(image, range.VirtualAddress, range.FileSize, pltSymbols, minTarget, maxTarget, ref expanded);
                }
            }
        }

        return expanded ?? pltSymbols;

        static void ScanExecutableRange(
            IBinaryImage img,
            ulong baseVa,
            ulong byteLength,
            IReadOnlyDictionary<ulong, string> symbols,
            ulong minPlt,
            ulong maxPlt,
            ref Dictionary<ulong, string>? acc)
        {
            if (byteLength > int.MaxValue)
            {
                return;
            }

            ReadOnlySpan<byte> bytes;
            try
            {
                bytes = img.ReadBytes(baseVa, (int)byteLength).Span;
            }
            catch
            {
                return;
            }

            var words = System.Runtime.InteropServices.MemoryMarshal.Cast<byte, uint>(bytes);
            for (var i = 0; i < words.Length; i++)
            {
                var word = words[i];
                if ((word & 0xFC000000u) == 0x14000000u)
                {
                    var va = baseVa + (ulong)(i * 4);
                    var imm26 = ((long)(int)(word << 6)) >> 4;
                    var target = unchecked(va + (ulong)imm26);
                    if (target >= minPlt && target <= maxPlt
                        && symbols.TryGetValue(target, out var directSym)
                        && !symbols.ContainsKey(va))
                    {
                        acc ??= new Dictionary<ulong, string>(symbols);
                        acc.TryAdd(va, directSym);
                        if (i > 0 && IsLandingPadWord(words[i - 1]))
                        {
                            acc.TryAdd(va - 4, directSym);
                        }
                    }

                    continue;
                }

                if (word is 0xD61F0200u or 0xD61F0220u or 0xD61F0A1Fu or 0xD61F0A3Fu or 0xD61F0E1Fu or 0xD61F0E3Fu
                    && i >= 2)
                {
                    var startIdx = i - 2;
                    var entryVa = baseVa + (ulong)(startIdx * 4);
                    if (!symbols.ContainsKey(entryVa))
                    {
                        var resolved = VeneerResolver.ResolveTarget(img, entryVa);
                        if (resolved != entryVa
                            && resolved >= minPlt && resolved <= maxPlt
                            && symbols.TryGetValue(resolved, out var veneerSym))
                        {
                            acc ??= new Dictionary<ulong, string>(symbols);
                            acc.TryAdd(entryVa, veneerSym);
                            if (startIdx > 0 && IsLandingPadWord(words[startIdx - 1]))
                            {
                                acc.TryAdd(entryVa - 4, veneerSym);
                            }
                        }
                    }
                }
            }
        }

        static bool IsLandingPadWord(uint w) =>
            w is 0xD503201Fu or 0xD503233Fu or 0xD503237Fu
            || (w & 0xFFFFFF3Fu) == 0xD503241Fu;
    }
}
