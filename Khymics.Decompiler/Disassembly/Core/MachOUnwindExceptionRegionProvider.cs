using System.Buffers.Binary;
using System.Collections.Immutable;
using Khymics.Decompiler.Binary;

namespace Khymics.Decompiler.Disassembly;

/// <summary>
/// Mach-O (<c>__TEXT,__unwind_info</c> + <c>__eh_frame</c> 回退) 异常区间提供器：
/// 解析 Apple compact unwind 头部、一级索引、常规/压缩二级页面与 <c>lsdaIndexArray</c>，
/// 并将 <c>__eh_frame</c> 中尚未被 compact unwind 覆盖的 FDE LSDA 条目合并进来，
/// 统一复用 <see cref="EhFrameReader.TryReadLsda"/> 与 <see cref="EhFrameExceptionRegionProvider.Coalesce"/>。
/// </summary>
public sealed class MachOUnwindExceptionRegionProvider : IExceptionRegionProvider
{
    private readonly record struct LsdaEntry(ulong StartAddress, ulong EndAddress, ulong LsdaAddress);

    private readonly IBinaryImage _image;
    private readonly ImmutableDictionary<ulong, LsdaEntry> _entriesByStart;
    private readonly Dictionary<ulong, ImmutableArray<LsdaCallSite>> _cache = [];
    private readonly Dictionary<ulong, ImmutableArray<LsdaCallSite>> _rawCache = [];
    private readonly Lock _gate = new();

    private MachOUnwindExceptionRegionProvider(
        IBinaryImage image,
        ImmutableDictionary<ulong, LsdaEntry> entriesByStart)
    {
        _image = image;
        _entriesByStart = entriesByStart;
    }

    public int FunctionsWithExceptionData => _entriesByStart.Count;

    public bool HasExceptionData(ulong entryAddress) => _entriesByStart.ContainsKey(entryAddress);

    public static MachOUnwindExceptionRegionProvider Create(IBinaryImage image)
    {
        ArgumentNullException.ThrowIfNull(image);
        var entries = ImmutableDictionary.CreateBuilder<ulong, LsdaEntry>();

        if (image.FindNamedSection("__unwind_info") is { Size: >= 28 } unwindSection)
        {
            ParseCompactUnwind(image, unwindSection, entries);
        }

        if (image.FindNamedSection("__eh_frame") is not null)
        {
            foreach (var fde in EhFrameReader.Parse(image).Fdes)
            {
                if (fde.LsdaAddress is { } lsda and not 0 && !entries.ContainsKey(fde.StartAddress))
                {
                    entries[fde.StartAddress] = new LsdaEntry(fde.StartAddress, fde.EndAddress, lsda);
                }
            }
        }

        return new MachOUnwindExceptionRegionProvider(image, entries.ToImmutable());
    }

    public bool TryGetRegions(ulong entryAddress, out ImmutableArray<LsdaCallSite> regions)
    {
        lock (_gate)
        {
            if (_cache.TryGetValue(entryAddress, out var cached))
            {
                regions = cached;
                return !cached.IsEmpty;
            }

            var resolved = Resolve(entryAddress);
            _cache[entryAddress] = resolved;
            regions = resolved;
            return !resolved.IsEmpty;
        }
    }

    public bool TryGetRawRegions(ulong entryAddress, out ImmutableArray<LsdaCallSite> regions)
    {
        lock (_gate)
        {
            if (_rawCache.TryGetValue(entryAddress, out var cached))
            {
                regions = cached;
                return !cached.IsEmpty;
            }

            var resolved = ResolveRaw(entryAddress);
            _rawCache[entryAddress] = resolved;
            regions = resolved;
            return !resolved.IsEmpty;
        }
    }

    private ImmutableArray<LsdaCallSite> ResolveRaw(ulong entryAddress)
    {
        if (!_entriesByStart.TryGetValue(entryAddress, out var entry))
        {
            return [];
        }

        var table = EhFrameReader.TryReadLsda(
            _image,
            entry.LsdaAddress,
            entry.StartAddress,
            entry.EndAddress);
        return table is null ? [] : table.CallSites;
    }

    private ImmutableArray<LsdaCallSite> Resolve(ulong entryAddress)
    {
        var raw = _rawCache.TryGetValue(entryAddress, out var cached) ? cached : ResolveRaw(entryAddress);
        _rawCache[entryAddress] = raw;
        return raw.IsEmpty ? [] : EhFrameExceptionRegionProvider.Coalesce(raw);
    }

    private static void ParseCompactUnwind(
        IBinaryImage image,
        BinarySectionRange unwindSection,
        ImmutableDictionary<ulong, LsdaEntry>.Builder entries)
    {
        if (unwindSection.Size > int.MaxValue
            || !image.TryReadBytes(unwindSection.VirtualAddress, (int)unwindSection.Size, out var sectionBytes))
        {
            return;
        }

        var data = sectionBytes.Span;
        if (data.Length < 28)
        {
            return;
        }

        var littleEndian = image.IsLittleEndian;
        var version = ReadU32(data, 0, littleEndian);
        if (version != 1)
        {
            return;
        }

        var indexOffset = ReadU32(data, 20, littleEndian);
        var indexCount = ReadU32(data, 24, littleEndian);
        if (indexCount < 2 || (ulong)indexOffset + (ulong)indexCount * 12UL > (ulong)data.Length)
        {
            return;
        }

        var textVmAddr = ResolveTextVmAddress(image, unwindSection);
        var indexEntries = new (uint FuncOffset, uint SecondLevelOffset, uint LsdaIndexOffset)[indexCount];
        for (uint i = 0; i < indexCount; i++)
        {
            var off = checked((int)(indexOffset + i * 12));
            indexEntries[i] = (
                ReadU32(data, off, littleEndian),
                ReadU32(data, off + 4, littleEndian),
                ReadU32(data, off + 8, littleEndian));
        }

        var functionOffsets = new SortedSet<uint>();
        for (var i = 0; i < (int)indexCount - 1; i++)
        {
            var pageOffset = indexEntries[i].SecondLevelOffset;
            if (pageOffset == 0 || (ulong)pageOffset + 8UL > (ulong)data.Length)
            {
                continue;
            }

            var kind = ReadU32(data, (int)pageOffset, littleEndian);
            if (kind == 2)
            {
                // UNWIND_SECOND_LEVEL_REGULAR
                var entryPageOffset = ReadU16(data, (int)pageOffset + 4, littleEndian);
                var entryCount = ReadU16(data, (int)pageOffset + 6, littleEndian);
                var start = (ulong)pageOffset + entryPageOffset;
                if (start + (ulong)entryCount * 8UL <= (ulong)data.Length)
                {
                    for (var j = 0; j < entryCount; j++)
                    {
                        var funcOff = ReadU32(data, (int)(start + (ulong)j * 8UL), littleEndian);
                        functionOffsets.Add(funcOff);
                    }
                }
            }
            else if (kind == 3 && (ulong)pageOffset + 12UL <= (ulong)data.Length)
            {
                // UNWIND_SECOND_LEVEL_COMPRESSED
                var entryPageOffset = ReadU16(data, (int)pageOffset + 4, littleEndian);
                var entryCount = ReadU16(data, (int)pageOffset + 6, littleEndian);
                var start = (ulong)pageOffset + entryPageOffset;
                var pageFuncOffset = indexEntries[i].FuncOffset;
                if (start + (ulong)entryCount * 4UL <= (ulong)data.Length)
                {
                    for (var j = 0; j < entryCount; j++)
                    {
                        var entry = ReadU32(data, (int)(start + (ulong)j * 4UL), littleEndian);
                        var funcOff = pageFuncOffset + (entry & 0x00FFFFFFu);
                        functionOffsets.Add(funcOff);
                    }
                }
            }
        }

        var sentinelFuncOffset = indexEntries[^1].FuncOffset;
        functionOffsets.Add(sentinelFuncOffset);
        var sortedOffsets = functionOffsets.ToArray();

        var lsdaStart = indexEntries[0].LsdaIndexOffset;
        var lsdaEnd = indexEntries[^1].LsdaIndexOffset;
        if (lsdaEnd <= lsdaStart || lsdaEnd > (uint)data.Length)
        {
            return;
        }

        for (var off = lsdaStart; off + 8 <= lsdaEnd; off += 8)
        {
            var funcOffset = ReadU32(data, (int)off, littleEndian);
            var lsdaOffset = ReadU32(data, (int)off + 4, littleEndian);
            var funcStart = checked(textVmAddr + funcOffset);
            var lsdaVa = checked(textVmAddr + lsdaOffset);

            ulong funcEnd = 0;
            if (image.TryGetFunctionUnwindBounds(funcStart, out var bounds) && bounds.EndAddress > funcStart)
            {
                funcEnd = bounds.EndAddress;
            }
            else if (FindNextOffset(sortedOffsets, funcOffset) is { } nextOffset && nextOffset > funcOffset)
            {
                funcEnd = checked(textVmAddr + nextOffset);
            }

            if (funcEnd > funcStart)
            {
                entries[funcStart] = new LsdaEntry(funcStart, funcEnd, lsdaVa);
            }
        }
    }

    private static ulong ResolveTextVmAddress(IBinaryImage image, BinarySectionRange unwindSection)
    {
        var containing = image.ExecutableMemoryRanges
            .FirstOrDefault(r => r.ContainsMemoryAddress(unwindSection.VirtualAddress));
        if (containing is not null)
        {
            return containing.VirtualAddress;
        }

        if (!image.ExecutableMemoryRanges.IsDefaultOrEmpty)
        {
            return image.ExecutableMemoryRanges.Min(r => r.VirtualAddress);
        }

        return image.FindNamedSection("__text")?.VirtualAddress ?? 0;
    }

    private static uint? FindNextOffset(uint[] sortedOffsets, uint funcOffset)
    {
        var idx = Array.BinarySearch(sortedOffsets, funcOffset);
        var nextIdx = idx >= 0 ? idx + 1 : ~idx;
        return nextIdx < sortedOffsets.Length ? sortedOffsets[nextIdx] : null;
    }

    private static uint ReadU32(ReadOnlySpan<byte> data, int offset, bool littleEndian) =>
        littleEndian
            ? BinaryPrimitives.ReadUInt32LittleEndian(data.Slice(offset, 4))
            : BinaryPrimitives.ReadUInt32BigEndian(data.Slice(offset, 4));

    private static ushort ReadU16(ReadOnlySpan<byte> data, int offset, bool littleEndian) =>
        littleEndian
            ? BinaryPrimitives.ReadUInt16LittleEndian(data.Slice(offset, 2))
            : BinaryPrimitives.ReadUInt16BigEndian(data.Slice(offset, 2));
}
