using System.Collections.Immutable;

namespace Khymics.Decompiler.Disassembly;

public sealed record MethodBoundary(
    ulong StartAddress,
    ulong EndAddress,
    string? Name = null,
    bool IsNoReturn = false)
{
    public ulong Size => EndAddress >= StartAddress
        ? EndAddress - StartAddress
        : 0;

    public bool Contains(ulong address) =>
        address >= StartAddress && address < EndAddress;
}

public interface IMethodBoundaryProvider
{
    bool TryGetMethod(ulong address, out MethodBoundary boundary);
}

public sealed class MethodBoundaryMap : IMethodBoundaryProvider
{
    private readonly ImmutableArray<MethodBoundary> _boundaries;

    public MethodBoundaryMap(IEnumerable<MethodBoundary> boundaries)
    {
        _boundaries = boundaries
            .OrderBy(item => item.StartAddress)
            .ThenBy(item => item.EndAddress)
            .ToImmutableArray();

        for (var index = 0; index < _boundaries.Length; index++)
        {
            var current = _boundaries[index];
            if (current.EndAddress <= current.StartAddress)
            {
                throw new ArgumentException(
                    $"方法边界 0x{current.StartAddress:X}-0x{current.EndAddress:X} 无效。",
                    nameof(boundaries));
            }

            if (index > 0 && _boundaries[index - 1].EndAddress > current.StartAddress)
            {
                throw new ArgumentException("方法边界不得重叠。", nameof(boundaries));
            }
        }
    }

    public IReadOnlyList<MethodBoundary> Boundaries => _boundaries;

    public bool TryGetMethod(ulong address, out MethodBoundary boundary)
    {
        var low = 0;
        var high = _boundaries.Length - 1;
        while (low <= high)
        {
            var middle = low + ((high - low) / 2);
            var candidate = _boundaries[middle];
            if (address < candidate.StartAddress)
            {
                high = middle - 1;
            }
            else if (address >= candidate.EndAddress)
            {
                low = middle + 1;
            }
            else
            {
                boundary = candidate;
                return true;
            }
        }

        boundary = null!;
        return false;
    }
}
