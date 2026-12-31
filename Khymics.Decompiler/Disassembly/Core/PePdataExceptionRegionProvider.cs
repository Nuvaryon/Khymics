using System.Buffers.Binary;
using System.Collections.Immutable;
using Khymics.Decompiler.Binary;

namespace Khymics.Decompiler.Disassembly;

/// <summary>
/// PE32+ (<c>x64</c> / <c>ARM64</c>) <c>.pdata</c>/<c>.xdata</c> 异常区间提供器：
/// 解析 <c>UNWIND_INFO</c>（含 <c>UNW_FLAG_CHAININFO</c>）、识别 personality/handler 分派
/// （Itanium/Clang <c>__gxx_personality*</c> DWARF LSDA、MSVC <c>__C_specific_handler</c> <c>C_SCOPE_TABLE</c>），
/// 并对外部 funclet（<c>__CxxFrameHandler*</c> / <c>__finally</c>）或未解析的 EH 记入 <see cref="FunctionsWithUnparsedEh"/>
/// 以确保 <see cref="NoReturnAnalysis"/> 保守不误判。
/// </summary>
public sealed class PePdataExceptionRegionProvider : IExceptionRegionProvider
{
    private readonly ImmutableDictionary<ulong, ImmutableArray<LsdaCallSite>> _rawByStart;
    private readonly ImmutableHashSet<ulong> _functionsWithUnparsedEh;
    private readonly Dictionary<ulong, ImmutableArray<LsdaCallSite>> _coalescedCache = [];
    private readonly Lock _gate = new();

    private PePdataExceptionRegionProvider(
        ImmutableDictionary<ulong, ImmutableArray<LsdaCallSite>> rawByStart,
        ImmutableHashSet<ulong> functionsWithUnparsedEh)
    {
        _rawByStart = rawByStart;
        _functionsWithUnparsedEh = functionsWithUnparsedEh;
    }

    public int FunctionsWithExceptionData => _rawByStart.Count;

    public IReadOnlySet<ulong> FunctionsWithUnparsedEh => _functionsWithUnparsedEh;

    public bool HasExceptionData(ulong entryAddress) =>
        _rawByStart.ContainsKey(entryAddress) || _functionsWithUnparsedEh.Contains(entryAddress);

    public static PePdataExceptionRegionProvider Create(IBinaryImage image, ulong? explicitImageBase = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        var imageBase = ResolveImageBase(image, explicitImageBase);
        var symbolsByVa = BuildSymbolLookup(image);
        var rawBuilder = ImmutableDictionary.CreateBuilder<ulong, ImmutableArray<LsdaCallSite>>();
        var unparsedBuilder = ImmutableHashSet.CreateBuilder<ulong>();

        foreach (var bounds in image.EnumerateFunctionBounds())
        {
            if (bounds.UnwindInfoAddress is not { } xdataVa || bounds.EndAddress <= bounds.StartAddress)
            {
                continue;
            }

            if (!TryLocateExceptionTrailer(image, imageBase, xdataVa, out var hasEh, out var handlerVa, out var exceptionDataVa))
            {
                if (hasEh)
                {
                    unparsedBuilder.Add(bounds.StartAddress);
                }

                continue;
            }

            if (!hasEh)
            {
                continue;
            }

            var handlerName = ResolveHandlerName(image, symbolsByVa, handlerVa);
            if (IsDwarfPersonality(handlerName))
            {
                var table = EhFrameReader.TryReadLsda(image, exceptionDataVa, bounds.StartAddress, bounds.EndAddress);
                if (table is not null && !table.CallSites.IsEmpty)
                {
                    rawBuilder[bounds.StartAddress] = table.CallSites;
                }
                else
                {
                    unparsedBuilder.Add(bounds.StartAddress);
                }

                continue;
            }

            if (IsCSpecificHandler(handlerName))
            {
                if (TryReadCScopeTable(image, imageBase, exceptionDataVa, bounds.StartAddress, bounds.EndAddress, strictSectionBounds: false, out var scopeSites, out var hasExternalFunclet)
                    && !scopeSites.IsEmpty)
                {
                    rawBuilder[bounds.StartAddress] = scopeSites;
                    if (hasExternalFunclet)
                    {
                        unparsedBuilder.Add(bounds.StartAddress);
                    }
                }
                else
                {
                    unparsedBuilder.Add(bounds.StartAddress);
                }

                continue;
            }

            if (IsMsvcCxxHandler(handlerName))
            {
                // __CxxFrameHandler* 的 catch/cleanup 均为独立 funclet，落地点位于函数范围之外，保守标为未解析以防误判 noreturn。
                unparsedBuilder.Add(bounds.StartAddress);
                continue;
            }

            // 剥离导入名时按严格自证顺序探测：DWARF LSDA（自带全区间自证）-> 严格 C_SCOPE_TABLE。
            var fallbackLsda = EhFrameReader.TryReadLsda(image, exceptionDataVa, bounds.StartAddress, bounds.EndAddress);
            if (fallbackLsda is not null && !fallbackLsda.CallSites.IsEmpty)
            {
                rawBuilder[bounds.StartAddress] = fallbackLsda.CallSites;
                continue;
            }

            if (TryReadCScopeTable(image, imageBase, exceptionDataVa, bounds.StartAddress, bounds.EndAddress, strictSectionBounds: true, out var fallbackScope, out var fallbackExternal)
                && fallbackScope.Any(site => site.LandingPad != 0))
            {
                rawBuilder[bounds.StartAddress] = fallbackScope;
                if (fallbackExternal)
                {
                    unparsedBuilder.Add(bounds.StartAddress);
                }

                continue;
            }

            unparsedBuilder.Add(bounds.StartAddress);
        }

        return new PePdataExceptionRegionProvider(rawBuilder.ToImmutable(), unparsedBuilder.ToImmutable());
    }

    public bool TryGetRegions(ulong entryAddress, out ImmutableArray<LsdaCallSite> regions)
    {
        lock (_gate)
        {
            if (_coalescedCache.TryGetValue(entryAddress, out var cached))
            {
                regions = cached;
                return !cached.IsEmpty;
            }

            var resolved = _rawByStart.TryGetValue(entryAddress, out var raw) && !raw.IsEmpty
                ? EhFrameExceptionRegionProvider.Coalesce(raw)
                : [];
            _coalescedCache[entryAddress] = resolved;
            regions = resolved;
            return !resolved.IsEmpty;
        }
    }

    public bool TryGetRawRegions(ulong entryAddress, out ImmutableArray<LsdaCallSite> regions)
    {
        if (_rawByStart.TryGetValue(entryAddress, out var raw))
        {
            regions = raw;
            return !raw.IsEmpty;
        }

        regions = [];
        return false;
    }

    private static ulong ResolveImageBase(IBinaryImage image, ulong? explicitImageBase)
    {
        if (explicitImageBase is { } explicitBase)
        {
            return explicitBase;
        }

        if (image is PeImage pe)
        {
            return pe.ImageBase;
        }

        try
        {
            var dos = image.ReadFileBytes(0, 64);
            if (dos.Length >= 64 && BinaryPrimitives.ReadUInt16LittleEndian(dos.Span) == 0x5A4D)
            {
                var peOff = BinaryPrimitives.ReadUInt32LittleEndian(dos.Span.Slice(60, 4));
                var hdr = image.ReadFileBytes(peOff, 64);
                if (hdr.Length >= 56 && BinaryPrimitives.ReadUInt32LittleEndian(hdr.Span) == 0x00004550u)
                {
                    var optSpan = hdr.Span[24..];
                    var magic = BinaryPrimitives.ReadUInt16LittleEndian(optSpan);
                    if (magic == 0x020B && optSpan.Length >= 32)
                    {
                        return BinaryPrimitives.ReadUInt64LittleEndian(optSpan.Slice(24, 8));
                    }

                    if (magic == 0x010B && optSpan.Length >= 32)
                    {
                        return BinaryPrimitives.ReadUInt32LittleEndian(optSpan.Slice(28, 4));
                    }
                }
            }
        }
        catch (Exception ex) when (ex is NotSupportedException or InvalidDataException)
        {
        }

        return 0;
    }

    private static Dictionary<ulong, string> BuildSymbolLookup(IBinaryImage image)
    {
        var map = new Dictionary<ulong, string>();
        foreach (var symbol in image.Symbols)
        {
            if (symbol.VirtualAddress != 0 && !string.IsNullOrWhiteSpace(symbol.Name))
            {
                map.TryAdd(symbol.VirtualAddress, symbol.Name);
            }
        }

        return map;
    }

    private static bool TryLocateExceptionTrailer(
        IBinaryImage image,
        ulong imageBase,
        ulong xdataVa,
        out bool hasExceptionHandler,
        out ulong handlerVa,
        out ulong exceptionDataVa)
    {
        hasExceptionHandler = false;
        handlerVa = 0;
        exceptionDataVa = 0;

        if (image.Architecture == BinaryArchitecture.X64)
        {
            var visited = new HashSet<ulong>();
            var currentVa = xdataVa;
            var sawChainInfo = false;
            for (var depth = 0; depth < 8; depth++)
            {
                if (!visited.Add(currentVa) || !image.TryReadBytes(currentVa, 4, out var hdrMem))
                {
                    hasExceptionHandler = true;
                    return false;
                }

                var hdr = hdrMem.Span;
                var version = hdr[0] & 0x07;
                var flags = hdr[0] >> 3;
                var countOfCodes = hdr[2];
                if (version is not (1 or 2))
                {
                    hasExceptionHandler = sawChainInfo || (flags & 0x07) != 0;
                    return false;
                }

                var alignedCodesBytes = (ulong)((countOfCodes + 1) & ~1) * 2UL;
                var trailerVa = currentVa + 4UL + alignedCodesBytes;
                if ((flags & 0x04) != 0)
                {
                    // UNW_FLAG_CHAININFO: 尾随一个 12 字节 RUNTIME_FUNCTION
                    if (!image.TryReadUInt32(trailerVa + 8UL, out var chainedUnwindRva) || chainedUnwindRva == 0)
                    {
                        hasExceptionHandler = true;
                        return false;
                    }

                    sawChainInfo = true;
                    currentVa = imageBase + chainedUnwindRva;
                    continue;
                }

                if ((flags & 0x03) == 0)
                {
                    return true;
                }

                hasExceptionHandler = true;
                if (!image.TryReadUInt32(trailerVa, out var handlerRva) || handlerRva == 0)
                {
                    return false;
                }

                handlerVa = imageBase + handlerRva;
                exceptionDataVa = trailerVa + 4UL;
                return true;
            }

            hasExceptionHandler = true;
            return false;
        }

        if (image.Architecture == BinaryArchitecture.AArch64)
        {
            if (!image.TryReadUInt32(xdataVa, out var xdata0))
            {
                return false;
            }

            hasExceptionHandler = ((xdata0 >> 20) & 1u) != 0;
            var vers = (xdata0 >> 18) & 0x3u;
            if (vers != 0)
            {
                return false;
            }

            if (!hasExceptionHandler)
            {
                return true;
            }

            var singleEpilog = ((xdata0 >> 21) & 1u) != 0;
            var epilogCount = (xdata0 >> 22) & 0x1Fu;
            var codeWords = (xdata0 >> 27) & 0x1Fu;
            var headerBytes = 4UL;
            if (epilogCount == 0 && codeWords == 0)
            {
                if (!image.TryReadUInt32(xdataVa + 4UL, out var xdata1))
                {
                    return false;
                }

                epilogCount = xdata1 & 0xFFFFu;
                codeWords = (xdata1 >> 16) & 0xFFu;
                headerBytes = 8UL;
            }

            var epilogBytes = singleEpilog ? 0UL : (ulong)epilogCount * 4UL;
            var handlerRvaOff = xdataVa + headerBytes + epilogBytes + (ulong)codeWords * 4UL;
            if (!image.TryReadUInt32(handlerRvaOff, out var handlerRva) || handlerRva == 0)
            {
                return false;
            }

            handlerVa = imageBase + handlerRva;
            exceptionDataVa = handlerRvaOff + 4UL;
            return true;
        }

        return false;
    }

    private static string? ResolveHandlerName(
        IBinaryImage image,
        Dictionary<ulong, string> symbolsByVa,
        ulong handlerVa)
    {
        if (handlerVa == 0)
        {
            return null;
        }

        if (image.TryGetImportForGotSlot(handlerVa, out var directImport) && !string.IsNullOrEmpty(directImport))
        {
            return directImport;
        }

        if (symbolsByVa.TryGetValue(handlerVa, out var sym))
        {
            return sym;
        }

        // x64 import thunk: jmp qword ptr [rip + disp32] (FF 25 <disp32>)
        if (image.Architecture == BinaryArchitecture.X64
            && image.TryReadBytes(handlerVa, 6, out var thunkBytes)
            && thunkBytes.Length == 6
            && thunkBytes.Span[0] == 0xFF
            && thunkBytes.Span[1] == 0x25)
        {
            var disp32 = BinaryPrimitives.ReadInt32LittleEndian(thunkBytes.Span.Slice(2, 4));
            var slot = unchecked((ulong)((long)handlerVa + 6 + disp32));
            if (image.TryGetImportForGotSlot(slot, out var slotImport) && !string.IsNullOrEmpty(slotImport))
            {
                return slotImport;
            }

            if (image.TryGetRelocationTarget(slot, out var target) && symbolsByVa.TryGetValue(target, out var targetSym))
            {
                return targetSym;
            }
        }

        // ARM64 import thunk: adrp xN, #page; ldr xM, [xN, #off]; br xM (12 bytes)
        if (image.Architecture == BinaryArchitecture.AArch64
            && image.TryReadBytes(handlerVa, 12, out var arm64Thunk)
            && arm64Thunk.Length == 12)
        {
            var w0 = BinaryPrimitives.ReadUInt32LittleEndian(arm64Thunk.Span[..4]);
            var w1 = BinaryPrimitives.ReadUInt32LittleEndian(arm64Thunk.Span.Slice(4, 4));
            var w2 = BinaryPrimitives.ReadUInt32LittleEndian(arm64Thunk.Span.Slice(8, 4));
            if ((w0 & 0x9F000000u) == 0x90000000u
                && (w1 & 0xFFC00000u) == 0xF9400000u
                && (w2 & 0xFFFFFC1Fu) == 0xD61F0000u)
            {
                var adrpRd = w0 & 0x1Fu;
                var ldrRn = (w1 >> 5) & 0x1Fu;
                var ldrRt = w1 & 0x1Fu;
                var brRn = (w2 >> 5) & 0x1Fu;
                if (adrpRd < 31 && ldrRn == adrpRd && ldrRt < 31 && brRn == ldrRt)
                {
                    var immlo = (w0 >> 29) & 0x3u;
                    var immhi = (w0 >> 5) & 0x7FFFFu;
                    var imm21 = (immhi << 2) | immlo;
                    var simm21 = ((long)imm21 << 43) >> 43;
                    var page = unchecked((long)(handlerVa & ~0xFFFUL) + (simm21 << 12));
                    var pimm = (long)(((w1 >> 10) & 0xFFFu) * 8u);
                    var slot = unchecked((ulong)(page + pimm));
                    if (image.TryGetImportForGotSlot(slot, out var slotImport) && !string.IsNullOrEmpty(slotImport))
                    {
                        return slotImport;
                    }

                    if (image.TryGetRelocationTarget(slot, out var target) && symbolsByVa.TryGetValue(target, out var targetSym))
                    {
                        return targetSym;
                    }
                }
            }
        }

        return null;
    }

    private static bool IsDwarfPersonality(string? name) =>
        !string.IsNullOrEmpty(name)
        && (name.Contains("__gxx_personality", StringComparison.OrdinalIgnoreCase)
            || name.Contains("__gcc_personality", StringComparison.OrdinalIgnoreCase));

    private static bool IsCSpecificHandler(string? name) =>
        !string.IsNullOrEmpty(name)
        && name.Contains("__C_specific_handler", StringComparison.OrdinalIgnoreCase);

    private static bool IsMsvcCxxHandler(string? name) =>
        !string.IsNullOrEmpty(name)
        && (name.Contains("__CxxFrameHandler", StringComparison.OrdinalIgnoreCase)
            || name.Contains("__GSHandlerCheck_EH", StringComparison.OrdinalIgnoreCase));

    private static bool TryReadCScopeTable(
        IBinaryImage image,
        ulong imageBase,
        ulong scopeTableVa,
        ulong functionStart,
        ulong functionEnd,
        bool strictSectionBounds,
        out ImmutableArray<LsdaCallSite> sites,
        out bool hasExternalFunclet)
    {
        sites = [];
        hasExternalFunclet = false;

        if (!image.TryReadUInt32(scopeTableVa, out var count) || count == 0 || count > 4096)
        {
            return false;
        }

        var byteSize = checked((int)(count * 16));
        if (strictSectionBounds)
        {
            var range = image.ReadableMemoryRanges.FirstOrDefault(r => r.ContainsFileAddress(scopeTableVa + 4UL));
            if (range is null || scopeTableVa + 4UL + (ulong)byteSize > range.VirtualAddress + range.FileSize)
            {
                return false;
            }
        }

        if (!image.TryReadBytes(scopeTableVa + 4UL, byteSize, out var entriesMem))
        {
            return false;
        }

        var span = entriesMem.Span;
        var builder = ImmutableArray.CreateBuilder<LsdaCallSite>((int)count);
        for (var i = 0; i < (int)count; i++)
        {
            var entry = span.Slice(i * 16, 16);
            var beginRva = BinaryPrimitives.ReadUInt32LittleEndian(entry[..4]);
            var endRva = BinaryPrimitives.ReadUInt32LittleEndian(entry.Slice(4, 4));
            var handlerRva = BinaryPrimitives.ReadUInt32LittleEndian(entry.Slice(8, 4));
            var jumpTargetRva = BinaryPrimitives.ReadUInt32LittleEndian(entry.Slice(12, 4));

            var beginVa = imageBase + beginRva;
            var endVa = imageBase + endRva;
            if (beginVa < functionStart || endVa > functionEnd || endVa <= beginVa)
            {
                return false;
            }

            ulong landingPad = 0;
            if (jumpTargetRva != 0)
            {
                landingPad = imageBase + jumpTargetRva;
                if (landingPad < functionStart || landingPad >= functionEnd)
                {
                    return false;
                }
            }
            else if (handlerRva > 1)
            {
                // __finally 外部 funclet
                hasExternalFunclet = true;
            }

            var actionOffset = handlerRva == 1 ? 1UL : (jumpTargetRva == 0 ? 0UL : 1UL);
            builder.Add(new LsdaCallSite(
                beginVa,
                endVa - beginVa,
                landingPad,
                actionOffset,
                ImmutableArray<LsdaAction>.Empty));
        }

        sites = builder.ToImmutable();
        return true;
    }
}
