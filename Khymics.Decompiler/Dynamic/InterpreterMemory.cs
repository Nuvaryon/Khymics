using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Dynamic;

internal sealed class InterpreterMemory
{
    private const ulong PageSize = 4096;
    private const ulong MinAllocationAddress = 0x10000;
    private readonly ProbeBudgetGuard _budget;
    private readonly ProbeConfig _config;
    private readonly TargetEndianness _endianness;
    private readonly Dictionary<ulong, byte> _bytes = [];
    private readonly List<MemoryRange> _ranges = [];

    public InterpreterMemory(
        ProbeRequest request,
        ProbeConfig config,
        ProbeBudgetGuard budget)
    {
        _config = config;
        _budget = budget;
        _endianness = request.Abi.Endianness;
        foreach (var segment in request.Segments)
        {
            AddRange(
                segment.Address,
                segment.EffectiveSize,
                segment.Permissions.HasFlag(ProbeMemoryPermissions.Write),
                segment.Data);
        }

        foreach (var slot in request.Sentinels)
        {
            AddRange(
                slot.Address,
                checked((ulong)slot.Size),
                slot.Writable,
                slot.InitialData);
        }

        var stackSize = AlignUp(checked((ulong)config.StackSizeBytes));
        var preferred = request.Abi.PointerSize == 8
            ? 0x0000_0070_0000_0000UL
            : 0x7000_0000UL;
        var addressLimit = request.Abi.PointerSize == 4 ? (1UL << 32) : ulong.MaxValue;
        var stackBase = FindFree(preferred, stackSize, addressLimit);
        StackTop = checked(stackBase + stackSize - 16);
        AddRange(stackBase, stackSize, writable: true, []);
    }

    public bool UsedSyntheticZeroPage { get; private set; }

    public ulong StackTop { get; }

    public bool TryRead(ulong address, int size, out ulong value)
    {
        value = 0;
        if (size is <= 0 or > 8)
        {
            return _budget.Fail(StopReason.InterpreterUnsupported);
        }

        if (!EnsureMapped(address, size, write: false))
        {
            return false;
        }

        for (var index = 0; index < size; index++)
        {
            var shift = _endianness == TargetEndianness.Little
                ? index * 8
                : (size - index - 1) * 8;
            value |= (ulong)_bytes.GetValueOrDefault(address + (ulong)index) << shift;
        }

        return true;
    }

    public bool TryReadBytes(ulong address, Span<byte> destination)
    {
        if (destination.Length is <= 0 or > 16)
        {
            return _budget.Fail(StopReason.InterpreterUnsupported);
        }

        if (!EnsureMapped(address, destination.Length, write: false))
        {
            return false;
        }

        for (var index = 0; index < destination.Length; index++)
        {
            destination[index] = _bytes.GetValueOrDefault(address + (ulong)index);
        }

        return true;
    }

    public bool TryWrite(ulong address, int size, ulong value)
    {
        if (size is <= 0 or > 8)
        {
            return _budget.Fail(StopReason.InterpreterUnsupported);
        }

        if (!EnsureMapped(address, size, write: true))
        {
            return false;
        }

        for (var index = 0; index < size; index++)
        {
            var shift = _endianness == TargetEndianness.Little
                ? index * 8
                : (size - index - 1) * 8;
            _bytes[address + (ulong)index] = (byte)(value >> shift);
        }

        return true;
    }

    public bool TryWriteBytes(ulong address, ReadOnlySpan<byte> source)
    {
        if (source.Length is <= 0 or > 16)
        {
            return _budget.Fail(StopReason.InterpreterUnsupported);
        }

        if (!EnsureMapped(address, source.Length, write: true))
        {
            return false;
        }

        for (var index = 0; index < source.Length; index++)
        {
            _bytes[address + (ulong)index] = source[index];
        }

        return true;
    }

    private void AddRange(ulong address, ulong size, bool writable, byte[] data)
    {
        if (size == 0 || size > long.MaxValue || data.LongLength > (long)size || !SafeNumerics.TryAddUInt64(address, size, out var end))
        {
            throw new ArgumentException("内存区域大小无效。");
        }

        if (!_budget.ReserveMemory((long)size))
        {
            return;
        }

        _ranges.Add(new(address, end, writable));
        for (var index = 0; index < data.Length; index++)
        {
            _bytes[address + (ulong)index] = data[index];
        }
    }

    private bool EnsureMapped(ulong address, int size, bool write)
    {
        if (size is <= 0 or > 16)
        {
            return _budget.Fail(StopReason.InterpreterUnsupported);
        }

        if (address > ulong.MaxValue - (ulong)size)
        {
            return _budget.Fail(StopReason.UnmappedMemory);
        }

        var end = address + (ulong)size;
        var cursor = address;
        while (cursor < end)
        {
            MemoryRange? matched = null;
            var protectedHit = false;
            foreach (var item in _ranges)
            {
                if (cursor >= item.Start && cursor < item.End)
                {
                    if (write && !item.Writable)
                    {
                        protectedHit = true;
                        break;
                    }

                    if (matched is null || item.End < matched.End)
                    {
                        matched = item;
                    }
                }
            }

            if (protectedHit)
            {
                return _budget.Fail(StopReason.ProtectedMemory);
            }

            if (matched is not null)
            {
                cursor = Math.Min(end, matched.End);
                continue;
            }

            if (!_config.AllowSyntheticZeroPages)
            {
                return _budget.Fail(StopReason.UnmappedMemory);
            }

            var page = cursor & ~(PageSize - 1);
            if (!SafeNumerics.TryAddUInt64(page, PageSize, out var pageEnd))
            {
                return _budget.Fail(StopReason.UnmappedMemory);
            }
            if (!_budget.ConsumeUnmappedPage()
                || !_budget.ReserveMemory(checked((long)PageSize)))
            {
                return false;
            }

            UsedSyntheticZeroPage = true;
            _ranges.Add(new(page, pageEnd, true));
            cursor = Math.Min(end, pageEnd);
        }

        return true;
    }

    private ulong FindFree(ulong preferred, ulong size, ulong addressLimit)
    {
        if (size == 0 || size > addressLimit - MinAllocationAddress)
        {
            throw new ArgumentException("无法为解释器分配隔离栈。");
        }

        var candidate = preferred & ~(PageSize - 1);
        if (candidate < MinAllocationAddress || candidate > addressLimit - size)
        {
            candidate = MinAllocationAddress;
        }

        var wrapped = false;
        for (var attempt = 0; attempt < 4096; attempt++)
        {
            if (SafeNumerics.TryAddUInt64(candidate, size, out var end) && end <= addressLimit)
            {
                if (_ranges.All(range => candidate >= range.End || range.Start >= end))
                {
                    return candidate;
                }

                if (SafeNumerics.TryAddUInt64(end, PageSize, out var next) && next <= addressLimit - size)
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

        throw new ArgumentException("无法为解释器分配隔离栈。");
    }

    private static ulong AlignUp(ulong value) =>
        checked((value + PageSize - 1) & ~(PageSize - 1));

    private sealed record MemoryRange(ulong Start, ulong End, bool Writable);
}
