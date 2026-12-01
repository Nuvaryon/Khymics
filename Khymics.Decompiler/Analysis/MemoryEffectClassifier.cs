using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public static class MemoryEffectClassifier
{
    private static readonly ImmutableArray<MemoryRegion> AllAliasableRegions =
        [MemoryRegion.UnknownHeap, MemoryRegion.ObjectField, MemoryRegion.StaticField, MemoryRegion.Global, MemoryRegion.Stack];

    public static OperationMemoryEffect Classify(
        MachineOperation operation,
        Func<MachineOperation, CallMemoryEffect?>? callEffects = null)
    {
        if (operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall)
        {
            var supplied = callEffects?.Invoke(operation);
            if (supplied is not null)
            {
                return new OperationMemoryEffect(
                    supplied.Reads,
                    supplied.Writes,
                    !supplied.IsKnown);
            }

            var attributed = FromAttributes(operation);
            if (attributed is not null)
            {
                return attributed;
            }

            // 未知调用可经参数、全局或 runtime 单例触及任意区域，必须保守破坏全部分区。
            var allRegions = Enum.GetValues<MemoryRegion>().ToImmutableHashSet();
            return new OperationMemoryEffect(
                allRegions,
                allRegions,
                true);
        }

        var reads = ImmutableHashSet.CreateBuilder<MemoryRegion>();
        var writes = ImmutableHashSet.CreateBuilder<MemoryRegion>();
        var region = operation.MemoryRegion ?? MemoryRegion.UnknownHeap;
        if (operation.Opcode == MachineOpcode.Load || operation.MemoryInput is not null)
        {
            if (region == MemoryRegion.UnknownHeap)
            {
                reads.UnionWith(AllAliasableRegions);
            }
            else
            {
                reads.Add(region);
            }
        }

        if (operation.Opcode == MachineOpcode.Store || operation.MemoryOutput is not null)
        {
            // UnknownHeap 写（如 `*p = v` / `store.unknown(v, x8)`）可能指向对象字段、静态字段、全局区或逃逸栈槽，
            // 必须与所有可变分区形成别名边，防止 MemorySsaBuilder 给跨写入的读分配相同 MemoryId！
            if (region == MemoryRegion.UnknownHeap)
            {
                reads.UnionWith(AllAliasableRegions);
                writes.UnionWith(AllAliasableRegions);
            }
            else
            {
                reads.Add(region);
                writes.Add(region);
            }
        }

        var clobber = false;
        if (operation.Opcode == MachineOpcode.Opaque
            && reads.Count == 0
            && writes.Count == 0)
        {
            var attributed = FromAttributes(operation);
            if (attributed is not null)
            {
                return attributed;
            }

            // 内存屏障（dmb/dsb/isb）与 LSE/LL-SC 原子指令可触及任意堆/栈分区，保守覆盖全部 MemoryRegion。
            var allRegions = Enum.GetValues<MemoryRegion>().ToImmutableHashSet();
            return new OperationMemoryEffect(allRegions, allRegions, true);
        }

        return new OperationMemoryEffect(reads.ToImmutable(), writes.ToImmutable(), clobber);
    }

    private static OperationMemoryEffect? FromAttributes(MachineOperation operation)
    {
        if (TryAttribute(operation, out var summary, "memory.effects", "memoryEffects", "effects"))
        {
            if (summary.Equals("none", StringComparison.OrdinalIgnoreCase)
                || summary.Equals("pure", StringComparison.OrdinalIgnoreCase))
            {
                return new OperationMemoryEffect(
                    ImmutableHashSet<MemoryRegion>.Empty,
                    ImmutableHashSet<MemoryRegion>.Empty,
                    false);
            }

            if (summary.Equals("readonly", StringComparison.OrdinalIgnoreCase)
                || summary.Equals("read", StringComparison.OrdinalIgnoreCase))
            {
                var regions = ParseRegions(operation, "memory.reads", "memory_reads", "reads");
                return new OperationMemoryEffect(
                    regions.Count == 0
                        ? ImmutableHashSet.Create(MemoryRegion.UnknownHeap)
                        : regions,
                    ImmutableHashSet<MemoryRegion>.Empty,
                    false);
            }
        }

        var hasReads = HasAttribute(operation, "memory.reads", "memory_reads", "reads");
        var hasWrites = HasAttribute(operation, "memory.writes", "memory_writes", "writes");
        if (!hasReads && !hasWrites)
        {
            return null;
        }

        var reads = ParseRegions(operation, "memory.reads", "memory_reads", "reads");
        var writes = ParseRegions(operation, "memory.writes", "memory_writes", "writes");
        if (operation.MemoryRegion is { } region)
        {
            if (hasReads)
            {
                reads = reads.Add(region);
            }

            if (hasWrites)
            {
                writes = writes.Add(region);
            }
        }

        return new OperationMemoryEffect(reads, writes, false);
    }

    private static ImmutableHashSet<MemoryRegion> ParseRegions(
        MachineOperation operation,
        params string[] keys)
    {
        if (!TryAttribute(operation, out var text, keys))
        {
            return ImmutableHashSet<MemoryRegion>.Empty;
        }

        var result = ImmutableHashSet.CreateBuilder<MemoryRegion>();
        foreach (var part in text.Split(
                     [',', ';', '|', ' ', '\t'],
                     StringSplitOptions.RemoveEmptyEntries))
        {
            if (part.Equals("all", StringComparison.OrdinalIgnoreCase))
            {
                result.UnionWith(Enum.GetValues<MemoryRegion>());
            }
            else if (Enum.TryParse<MemoryRegion>(part, true, out var region))
            {
                result.Add(region);
            }
        }

        return result.ToImmutable();
    }

    private static bool HasAttribute(MachineOperation operation, params string[] keys) =>
        operation.Attributes.Keys.Any(existing =>
            keys.Any(key => string.Equals(existing, key, StringComparison.OrdinalIgnoreCase)));

    private static bool TryAttribute(
        MachineOperation operation,
        out string value,
        params string[] keys)
    {
        foreach (var pair in operation.Attributes)
        {
            if (keys.Any(key => string.Equals(pair.Key, key, StringComparison.OrdinalIgnoreCase)))
            {
                value = pair.Value;
                return true;
            }
        }

        value = string.Empty;
        return false;
    }
}
