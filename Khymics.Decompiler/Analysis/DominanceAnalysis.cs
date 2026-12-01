using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public sealed class DominanceInfo
{
    internal DominanceInfo(
        ControlFlowGraph graph,
        ImmutableDictionary<BlockId, BlockId> immediateDominators,
        ImmutableDictionary<BlockId, ImmutableArray<BlockId>> dominatorTree,
        ImmutableDictionary<BlockId, ImmutableHashSet<BlockId>> frontiers,
        ImmutableDictionary<BlockId, BlockId?> immediatePostDominators,
        ImmutableDictionary<BlockId, ImmutableArray<BlockId>> postDominatorTree)
    {
        Graph = graph;
        ImmediateDominators = immediateDominators;
        DominatorTree = dominatorTree;
        DominanceFrontiers = frontiers;
        ImmediatePostDominators = immediatePostDominators;
        PostDominatorTree = postDominatorTree;
    }

    public ControlFlowGraph Graph { get; }

    /// <summary>入口块的直接支配者约定为自身；不可达块不在映射中。</summary>
    public ImmutableDictionary<BlockId, BlockId> ImmediateDominators { get; }

    public ImmutableDictionary<BlockId, ImmutableArray<BlockId>> DominatorTree { get; }

    public ImmutableDictionary<BlockId, ImmutableHashSet<BlockId>> DominanceFrontiers { get; }

    /// <summary>出口和无法到达任何出口的块均为 null，后二者可由 CanReachExit 区分。</summary>
    public ImmutableDictionary<BlockId, BlockId?> ImmediatePostDominators { get; }

    public ImmutableDictionary<BlockId, ImmutableArray<BlockId>> PostDominatorTree { get; }

    public bool CanReachExit(BlockId block) => ImmediatePostDominators.ContainsKey(block);

    public bool Dominates(BlockId dominator, BlockId block) =>
        WalksTo(ImmediateDominators, dominator, block);

    public bool PostDominates(BlockId postDominator, BlockId block)
    {
        if (postDominator == block)
        {
            return CanReachExit(block);
        }

        var cursor = block;
        var seen = new HashSet<BlockId>();
        while (seen.Add(cursor)
               && ImmediatePostDominators.TryGetValue(cursor, out var parent)
               && parent is { } next)
        {
            if (next == postDominator)
            {
                return true;
            }

            cursor = next;
        }

        return false;
    }

    private static bool WalksTo(
        IReadOnlyDictionary<BlockId, BlockId> parents,
        BlockId expected,
        BlockId start)
    {
        if (!parents.ContainsKey(start))
        {
            return false;
        }

        var cursor = start;
        var seen = new HashSet<BlockId>();
        while (seen.Add(cursor))
        {
            if (cursor == expected)
            {
                return true;
            }

            if (!parents.TryGetValue(cursor, out var parent) || parent == cursor)
            {
                return false;
            }

            cursor = parent;
        }

        return false;
    }
}

public static class DominanceAnalysis
{
    public static DominanceInfo Compute(ControlFlowGraph graph)
    {
        ArgumentNullException.ThrowIfNull(graph);
        var idom = ComputeImmediateDominators(
            graph.ReversePostOrder,
            graph.Entry,
            block => graph.PredecessorsOf(block));
        var tree = BuildTree(graph.ReversePostOrder, idom, graph.Entry);
        var frontiers = ComputeFrontiers(graph, idom);
        var (postIdom, postTree) = PostDominanceAnalysis.Compute(graph);
        return new DominanceInfo(graph, idom, tree, frontiers, postIdom, postTree);
    }

    private static ImmutableDictionary<BlockId, BlockId> ComputeImmediateDominators(
        ImmutableArray<BlockId> order,
        BlockId root,
        Func<BlockId, IEnumerable<BlockId>> predecessors)
    {
        if (order.Length == 0)
        {
            return ImmutableDictionary<BlockId, BlockId>.Empty;
        }

        var position = order.Select((block, index) => (block, index))
            .ToDictionary(pair => pair.block, pair => pair.index);
        var idom = new Dictionary<BlockId, BlockId> { [root] = root };
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var block in order)
            {
                if (block == root)
                {
                    continue;
                }

                BlockId? candidate = null;
                foreach (var predecessor in predecessors(block))
                {
                    if (!idom.ContainsKey(predecessor))
                    {
                        continue;
                    }

                    candidate = candidate is null
                        ? predecessor
                        : Intersect(candidate.Value, predecessor, idom, position);
                }

                if (candidate is { } value
                    && (!idom.TryGetValue(block, out var previous) || previous != value))
                {
                    idom[block] = value;
                    changed = true;
                }
            }
        }

        return idom.ToImmutableDictionary();
    }

    private static BlockId Intersect(
        BlockId left,
        BlockId right,
        IReadOnlyDictionary<BlockId, BlockId> idom,
        IReadOnlyDictionary<BlockId, int> position)
    {
        while (left != right)
        {
            while (position[left] > position[right])
            {
                left = idom[left];
            }

            while (position[right] > position[left])
            {
                right = idom[right];
            }
        }

        return left;
    }

    private static ImmutableDictionary<BlockId, ImmutableHashSet<BlockId>> ComputeFrontiers(
        ControlFlowGraph graph,
        IReadOnlyDictionary<BlockId, BlockId> idom)
    {
        var result = graph.Blocks.ToDictionary(id => id, _ => new HashSet<BlockId>());
        foreach (var block in graph.ReversePostOrder)
        {
            var predecessors = graph.PredecessorsOf(block).Where(idom.ContainsKey).ToArray();
            if (predecessors.Length < 2)
            {
                continue;
            }

            foreach (var predecessor in predecessors)
            {
                var runner = predecessor;
                while (runner != idom[block])
                {
                    result[runner].Add(block);
                    var parent = idom[runner];
                    if (parent == runner)
                    {
                        break;
                    }

                    runner = parent;
                }
            }
        }

        return result.ToImmutableDictionary(
            pair => pair.Key,
            pair => pair.Value.ToImmutableHashSet());
    }

    private static ImmutableDictionary<BlockId, ImmutableArray<BlockId>> BuildTree(
        IEnumerable<BlockId> blocks,
        IReadOnlyDictionary<BlockId, BlockId> parents,
        BlockId root)
    {
        var children = blocks.ToDictionary(id => id, _ => new List<BlockId>());
        foreach (var (block, parent) in parents)
        {
            if (block != root)
            {
                children[parent].Add(block);
            }
        }

        return children.ToImmutableDictionary(
            pair => pair.Key,
            pair => pair.Value.OrderBy(id => id.Id).ToImmutableArray());
    }

}
