using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

/// <summary>架构无关的控制流视图；未知目标边保留在 Machine IR 中，但不伪造成块。</summary>
public sealed class ControlFlowGraph
{
    private ControlFlowGraph(
        BlockId entry,
        ImmutableArray<BlockId> blocks,
        ImmutableDictionary<BlockId, ImmutableArray<BlockId>> predecessors,
        ImmutableDictionary<BlockId, ImmutableArray<BlockId>> successors)
    {
        Entry = entry;
        Blocks = blocks;
        Predecessors = predecessors;
        Successors = successors;
        ReversePostOrder = ComputeReversePostOrder(entry, successors);
        Reachable = ReversePostOrder.ToImmutableHashSet();
    }

    public BlockId Entry { get; }

    public ImmutableArray<BlockId> Blocks { get; }

    public ImmutableDictionary<BlockId, ImmutableArray<BlockId>> Predecessors { get; }

    public ImmutableDictionary<BlockId, ImmutableArray<BlockId>> Successors { get; }

    public ImmutableArray<BlockId> ReversePostOrder { get; }

    public ImmutableHashSet<BlockId> Reachable { get; }

    public static ControlFlowGraph FromMachine(MachineMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var blocks = method.Blocks.Keys.OrderBy(id => id.Id).ToImmutableArray();
        var known = blocks.ToImmutableHashSet();
        var successors = blocks.ToDictionary(
            id => id,
            id => method.Blocks[id].Successors
                .Where(edge => edge.Source == id && edge.Target is { } target && known.Contains(target))
                .Select(edge => edge.Target!.Value)
                .Distinct()
                .OrderBy(target => target.Id)
                .ToImmutableArray());
        return Create(method.EntryBlock, blocks, successors);
    }

    public static ControlFlowGraph FromSsa(SsaMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var blocks = method.Blocks.Keys.OrderBy(id => id.Id).ToImmutableArray();
        var known = blocks.ToImmutableHashSet();
        var successors = blocks.ToDictionary(
            id => id,
            id => method.Blocks[id].Successors
                .Where(known.Contains)
                .Distinct()
                .OrderBy(target => target.Id)
                .ToImmutableArray());
        return Create(method.EntryBlock, blocks, successors);
    }

    public ImmutableArray<BlockId> PredecessorsOf(BlockId block) =>
        Predecessors.TryGetValue(block, out var result) ? result : [];

    public ImmutableArray<BlockId> SuccessorsOf(BlockId block) =>
        Successors.TryGetValue(block, out var result) ? result : [];

    private static ControlFlowGraph Create(
        BlockId entry,
        ImmutableArray<BlockId> blocks,
        IReadOnlyDictionary<BlockId, ImmutableArray<BlockId>> successors)
    {
        var predecessorLists = blocks.ToDictionary(id => id, _ => new List<BlockId>());
        foreach (var (source, targets) in successors)
        {
            foreach (var target in targets)
            {
                predecessorLists[target].Add(source);
            }
        }

        var predecessors = predecessorLists.ToImmutableDictionary(
            pair => pair.Key,
            pair => pair.Value.Distinct().OrderBy(id => id.Id).ToImmutableArray());
        return new ControlFlowGraph(
            entry,
            blocks,
            predecessors,
            successors.ToImmutableDictionary());
    }

    private static ImmutableArray<BlockId> ComputeReversePostOrder(
        BlockId entry,
        IReadOnlyDictionary<BlockId, ImmutableArray<BlockId>> successors)
    {
        if (!successors.ContainsKey(entry))
        {
            return [];
        }

        var seen = new HashSet<BlockId>();
        var postorder = new List<BlockId>();
        var stack = new Stack<(BlockId Block, bool Expanded)>();
        stack.Push((entry, false));
        while (stack.Count != 0)
        {
            var (block, expanded) = stack.Pop();
            if (expanded)
            {
                postorder.Add(block);
                continue;
            }

            if (!seen.Add(block))
            {
                continue;
            }

            stack.Push((block, true));
            var targets = successors[block];
            for (var index = targets.Length - 1; index >= 0; --index)
            {
                if (!seen.Contains(targets[index]))
                {
                    stack.Push((targets[index], false));
                }
            }
        }

        postorder.Reverse();
        return postorder.ToImmutableArray();
    }
}
