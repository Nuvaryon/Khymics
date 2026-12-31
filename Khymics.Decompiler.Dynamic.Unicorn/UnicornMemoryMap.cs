using Khymics.Decompiler.Dynamic;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Dynamic.Unicorn;

internal sealed class UnicornMemoryMap
{
    public const ulong PageSize = 4096;
    private const ulong MinAllocationAddress = 0x10000;
    private readonly SortedDictionary<ulong, ProbeMemoryPermissions> _pages = [];
    private readonly List<InitialWrite> _writes = [];
    private readonly List<(ulong Start, ulong End)> _readOnlyRanges = [];
    private readonly List<(ulong Start, ulong End)> _mappedRanges = [];
    private readonly Dictionary<ulong, bool> _sentinelPageWritable = [];

    public void Add(
        ulong address,
        ulong size,
        ProbeMemoryPermissions permissions,
        byte[]? initialData = null,
        bool isSentinel = false)
    {
        if (size == 0
            || initialData is not null && checked((ulong)initialData.Length) > size
            || !SafeNumerics.TryAddUInt64(address, size, out var end))
        {
            throw new ArgumentException("Unicorn 映射区域大小无效。");
        }

        var writable = permissions.HasFlag(ProbeMemoryPermissions.Write);
        var first = AlignDown(address);
        var pageEnd = AlignUp(end);
        for (var page = first; page < pageEnd; page = checked(page + PageSize))
        {
            if (isSentinel
                && _sentinelPageWritable.TryGetValue(page, out var existingWritable)
                && existingWritable != writable)
            {
                throw new ArgumentException("只读哨兵与可写哨兵不得共享同一 4KB 内存页。");
            }

            if (isSentinel)
            {
                _sentinelPageWritable[page] = writable;
            }

            _pages[page] = _pages.GetValueOrDefault(page) | permissions;
        }

        _mappedRanges.Add((address, end));
        if (!writable)
        {
            _readOnlyRanges.Add((address, end));
        }

        if (initialData is { Length: > 0 })
        {
            _writes.Add(new(address, initialData));
        }
    }

    public void AddSyntheticZeroPage(ulong pageStart, ulong pageEnd) =>
        _mappedRanges.Add((pageStart, pageEnd));

    public bool HitsReadOnlyRange(ulong address, ulong size)
    {
        if (size == 0 || !SafeNumerics.TryAddUInt64(address, size, out var end))
        {
            return true;
        }

        foreach (var range in _readOnlyRanges)
        {
            if (address < range.End && range.Start < end)
            {
                return true;
            }
        }

        return false;
    }

    public bool IsFullyMapped(ulong address, ulong size)
    {
        if (size == 0 || !SafeNumerics.TryAddUInt64(address, size, out var end))
        {
            return false;
        }

        var cursor = address;
        while (cursor < end)
        {
            var matchedEnd = 0UL;
            var found = false;
            foreach (var range in _mappedRanges)
            {
                if (cursor >= range.Start && cursor < range.End)
                {
                    if (!found || range.End > matchedEnd)
                    {
                        matchedEnd = range.End;
                        found = true;
                    }
                }
            }

            if (!found)
            {
                return false;
            }

            cursor = Math.Min(end, matchedEnd);
        }

        return true;
    }

    public bool Apply(SafeUnicornHandle engine, ProbeBudgetGuard budget)
    {
        var bytes = checked((long)_pages.Count * (long)PageSize);
        if (!budget.ReserveMemory(bytes))
        {
            return false;
        }

        var pages = _pages.ToArray();
        for (var index = 0; index < pages.Length;)
        {
            var start = pages[index].Key;
            var permissions = pages[index].Value;
            var count = 1;
            while (index + count < pages.Length
                && pages[index + count].Key == start + checked((ulong)count) * PageSize
                && pages[index + count].Value == permissions)
            {
                count++;
            }

            UnicornNative.ThrowIfError(
                UnicornNative.MemoryMap(
                    engine,
                    start,
                    checked((nuint)((ulong)count * PageSize)),
                    (uint)permissions),
                "uc_mem_map");
            index += count;
        }

        foreach (var write in _writes)
        {
            UnicornNative.ThrowIfError(
                UnicornNative.MemoryWrite(
                    engine,
                    write.Address,
                    write.Data,
                    checked((nuint)write.Data.Length)),
                "uc_mem_write");
        }

        return true;
    }

    public static UnicornRuntimeLayout CreateLayout(
        ProbeRequest request,
        ProbeConfig config)
    {
        var preferred = request.Abi.PointerSize == 8
            ? 0x0000_0070_0000_0000UL
            : 0x7000_0000UL;
        var ceiling = request.Abi.PointerSize == 4 ? (1UL << 32) : ulong.MaxValue;
        var stackSize = AlignUp(checked((ulong)config.StackSizeBytes));
        var stackBase = FindFree(request, preferred, stackSize, ceiling);
        var markerPreferred = checked(stackBase + stackSize + PageSize);
        var marker = FindFree(request, markerPreferred, PageSize, ceiling);
        var stackTop = checked(stackBase + stackSize - 16);
        ulong? x64ReturnSlot = request.Abi.Architecture == TargetArchitecture.X64
            ? checked(stackTop - 8)
            : null;
        return new(
            stackBase,
            stackTop,
            stackSize,
            marker,
            x64ReturnSlot);
    }

    public static ulong AlignDown(ulong value) => value & ~(PageSize - 1);

    private static ulong AlignUp(ulong value) =>
        checked((value + PageSize - 1) & ~(PageSize - 1));

    private static ulong FindFree(
        ProbeRequest request,
        ulong preferred,
        ulong size,
        ulong ceiling)
    {
        if (size == 0 || size > ceiling - MinAllocationAddress)
        {
            throw new ArgumentException("无法为 Unicorn 分配隔离运行区。");
        }

        var candidate = AlignDown(preferred);
        if (candidate < MinAllocationAddress || candidate > ceiling - size)
        {
            candidate = MinAllocationAddress;
        }

        var wrapped = false;
        for (var attempt = 0; attempt < 4096; attempt++)
        {
            if (SafeNumerics.TryAddUInt64(candidate, size, out var end) && end <= ceiling)
            {
                var collision = request.Segments.Any(segment =>
                        Overlaps(candidate, end, segment.Address, segment.EffectiveSize))
                    || request.Sentinels.Any(slot =>
                        Overlaps(candidate, end, slot.Address, checked((ulong)slot.Size)));
                if (!collision)
                {
                    return candidate;
                }

                if (SafeNumerics.TryAddUInt64(end, PageSize, out var next) && next <= ceiling - size)
                {
                    candidate = next;
                    continue;
                }
            }

            if (wrapped)
            {
                break;
            }

            wrapped = true;
            candidate = MinAllocationAddress;
        }

        throw new ArgumentException("无法为 Unicorn 分配隔离运行区。");
    }

    private static bool Overlaps(
        ulong start,
        ulong end,
        ulong otherStart,
        ulong otherSize)
    {
        var otherEnd = SafeNumerics.TryAddUInt64(otherStart, otherSize, out var sum)
            ? sum
            : ulong.MaxValue;
        return start < otherEnd && otherStart < end;
    }

    private sealed record InitialWrite(ulong Address, byte[] Data);
}

internal sealed record UnicornRuntimeLayout(
    ulong StackBase,
    ulong StackTop,
    ulong StackSize,
    ulong ReturnMarker,
    ulong? X64ReturnSlot = null);
