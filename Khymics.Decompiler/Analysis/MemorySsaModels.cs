using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public enum MemorySsaDefinitionKind
{
    Initial,
    Phi,
    Write,
    Clobber
}

public sealed record MemorySsaValue(
    MemoryId Id,
    MemoryRegion Region,
    int Version,
    MemorySsaDefinitionKind DefinitionKind,
    BlockId DefinitionBlock,
    OperationId? DefinitionOperation);

public sealed record MemoryPhiInput(BlockId Predecessor, MemoryId Value);

public sealed record MemoryPhi(
    BlockId Block,
    MemoryRegion Region,
    MemoryId Output,
    ImmutableArray<MemoryPhiInput> Inputs);

public enum MemoryAccessKind
{
    Read,
    Write,
    ReadWrite,
    Clobber
}

public sealed record MemoryAccess(
    BlockId Block,
    OperationId Operation,
    MemoryRegion Region,
    MemoryAccessKind Kind,
    MemoryId Input,
    MemoryId? Output);

public sealed record CallMemoryEffect(
    ImmutableHashSet<MemoryRegion> Reads,
    ImmutableHashSet<MemoryRegion> Writes,
    bool IsKnown)
{
    public static CallMemoryEffect Pure { get; } = new(
        ImmutableHashSet<MemoryRegion>.Empty,
        ImmutableHashSet<MemoryRegion>.Empty,
        true);

    public static CallMemoryEffect Unknown { get; } =
        new(
            Enum.GetValues<MemoryRegion>().ToImmutableHashSet(),
            Enum.GetValues<MemoryRegion>().ToImmutableHashSet(),
            false);
}

public sealed class MemorySsaResult
{
    internal MemorySsaResult(
        ImmutableDictionary<MemoryId, MemorySsaValue> values,
        ImmutableDictionary<BlockId, ImmutableArray<MemoryPhi>> phis,
        ImmutableDictionary<BlockId, ImmutableArray<MemoryAccess>> accesses)
    {
        Values = values;
        Phis = phis;
        Accesses = accesses;
    }

    public ImmutableDictionary<MemoryId, MemorySsaValue> Values { get; }

    public ImmutableDictionary<BlockId, ImmutableArray<MemoryPhi>> Phis { get; }

    public ImmutableDictionary<BlockId, ImmutableArray<MemoryAccess>> Accesses { get; }
}

internal sealed class MutableMemoryPhi(MemoryRegion region)
{
    public MemoryRegion Region { get; } = region;

    public MemoryId Output { get; set; }

    public Dictionary<BlockId, MemoryId> Inputs { get; } = [];
}

public sealed record OperationMemoryEffect(
    ImmutableHashSet<MemoryRegion> Reads,
    ImmutableHashSet<MemoryRegion> Writes,
    bool IsClobber);

internal sealed record ClassifiedMemoryOperation(
    MachineOperation Operation,
    OperationMemoryEffect Effect);
