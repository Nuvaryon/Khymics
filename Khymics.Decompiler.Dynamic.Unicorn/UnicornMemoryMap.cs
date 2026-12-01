using Khymics.Decompiler.Dynamic;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Dynamic.Unicorn;

internal sealed class UnicornMemoryMap
{
    public const ulong PageSize = 4096;
    private readonly SortedDictionary<ulong, ProbeMemoryPermissions> _pages = [];
    private readonly List<InitialWrite> _writes = [];

    public void Add(
        ulong address,
        ulong size,
        ProbeMemoryPermissions permissions,
        byte[]? initialData = null)
    {
        if (size == 0
            || initialData is not null && checked((ulong)initialData.Length) > size)
        {
            throw new ArgumentException("Unicorn 映射区域大小无效。");
        }

        var first = AlignDown(address);
        var end = checked(address + size);
        var pageEnd = AlignUp(end);
        for (var page = first; page < pageEnd; page = checked(page + PageSize))
        {
            _pages[page] = _pages.GetValueOrDefault(page) | permissions;
        }

        if (initialData is { Length: > 0 })
        {
            _writes.Add(new(address, initialData));
        }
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
        var preferred = request.Abi.Architecture == TargetArchitecture.Arm64
            ? 0x0000_0070_0000_0000UL
            : 0x7000_0000UL;
        var stackSize = AlignUp(checked((ulong)config.StackSizeBytes));
        var stackBase = FindFree(request, preferred, stackSize);
        var markerPreferred = checked(stackBase + stackSize + PageSize);
        var marker = FindFree(request, markerPreferred, PageSize);
        return new(
            stackBase,
            checked(stackBase + stackSize - 16),
            stackSize,
            marker);
    }

    public static ulong AlignDown(ulong value) => value & ~(PageSize - 1);

    private static ulong AlignUp(ulong value) =>
        checked((value + PageSize - 1) & ~(PageSize - 1));

    private static ulong FindFree(
        ProbeRequest request,
        ulong preferred,
        ulong size)
    {
        var candidate = AlignDown(preferred);
        for (var attempt = 0; attempt < 4096; attempt++)
        {
            var end = checked(candidate + size);
            var collision = request.Segments.Any(segment =>
                    Overlaps(candidate, end, segment.Address, segment.EffectiveSize))
                || request.Sentinels.Any(slot =>
                    Overlaps(candidate, end, slot.Address, checked((ulong)slot.Size)));
            if (!collision)
            {
                return candidate;
            }

            candidate = checked(candidate + size + PageSize);
        }

        throw new ArgumentException("无法为 Unicorn 分配隔离运行区。");
    }

    private static bool Overlaps(
        ulong start,
        ulong end,
        ulong otherStart,
        ulong otherSize)
    {
        var otherEnd = checked(otherStart + otherSize);
        return start < otherEnd && otherStart < end;
    }

    private sealed record InitialWrite(ulong Address, byte[] Data);
}

internal sealed record UnicornRuntimeLayout(
    ulong StackBase,
    ulong StackTop,
    ulong StackSize,
    ulong ReturnMarker);
