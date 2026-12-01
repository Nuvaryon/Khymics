using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Dynamic;

internal sealed class InterpreterMemory
{
    private const ulong PageSize = 4096;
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
        var stackBase = FindFree(preferred, stackSize);
        StackTop = checked(stackBase + stackSize - 16);
        AddRange(stackBase, stackSize, writable: true, []);
    }

    public bool UsedSyntheticZeroPage { get; private set; }

    public ulong StackTop { get; }

    public bool TryRead(ulong address, int size, out ulong value)
    {
        value = 0;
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

    public bool TryWrite(ulong address, int size, ulong value)
    {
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
        if (size is <= 0 or > 8)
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
            var range = _ranges.LastOrDefault(item => cursor >= item.Start && cursor < item.End);
            if (range is not null)
            {
                if (write && !range.Writable)
                {
                    return _budget.Fail(StopReason.ProtectedMemory);
                }

                cursor = Math.Min(end, range.End);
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

    private ulong FindFree(ulong preferred, ulong size)
    {
        var candidate = preferred & ~(PageSize - 1);
        for (var attempt = 0; attempt < 4096; attempt++)
        {
            var end = checked(candidate + size);
            if (_ranges.All(range => candidate >= range.End || range.Start >= end))
            {
                return candidate;
            }

            candidate = checked(candidate + size + PageSize);
        }

        throw new ArgumentException("无法为解释器分配隔离栈。");
    }

    private static ulong AlignUp(ulong value) =>
        checked((value + PageSize - 1) & ~(PageSize - 1));

    private sealed record MemoryRange(ulong Start, ulong End, bool Writable);
}
