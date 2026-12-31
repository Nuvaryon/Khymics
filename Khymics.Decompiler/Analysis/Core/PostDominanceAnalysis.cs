using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

internal static class PostDominanceAnalysis
{
    public static (
        ImmutableDictionary<BlockId, BlockId?> Parents,
        ImmutableDictionary<BlockId, ImmutableArray<BlockId>> Tree)
        Compute(ControlFlowGraph graph)
    {
        var exits = graph.Blocks
            .Where(block => graph.SuccessorsOf(block).Length == 0)
            .OrderBy(block => block.Id)
            .ToImmutableArray();
        if (exits.Length == 0)
        {
            return (
                ImmutableDictionary<BlockId, BlockId?>.Empty,
                ImmutableDictionary<BlockId, ImmutableArray<BlockId>>.Empty);
        }

        var virtualExit = new PostNode(null);
        var exitSet = exits.ToImmutableHashSet();
        IEnumerable<PostNode> ReverseSuccessors(PostNode node) =>
            node.Block is null
                ? exits.Select(block => new PostNode(block))
                : graph.PredecessorsOf(node.Block.Value).Select(block => new PostNode(block));
        IEnumerable<PostNode> ReversePredecessors(PostNode node)
        {
            if (node.Block is null)
            {
                return [];
            }

            var result = graph.SuccessorsOf(node.Block.Value)
                .Select(block => new PostNode(block));
            return exitSet.Contains(node.Block.Value) ? result.Append(virtualExit) : result;
        }

        var order = ReversePostOrder(virtualExit, ReverseSuccessors);
        var genericParents = ComputeIdom(order, virtualExit, ReversePredecessors);
        var parents = new Dictionary<BlockId, BlockId?>();
        foreach (var node in order.Where(node => node.Block is not null))
        {
            parents[node.Block!.Value] = genericParents[node].Block;
        }

        var children = parents.Keys.ToDictionary(id => id, _ => new List<BlockId>());
        foreach (var (block, parent) in parents)
        {
            if (parent is { } value)
            {
                children[value].Add(block);
            }
        }

        return (
            parents.ToImmutableDictionary(),
            children.ToImmutableDictionary(
                pair => pair.Key,
                pair => pair.Value.OrderBy(id => id.Id).ToImmutableArray()));
    }

    private static ImmutableArray<T> ReversePostOrder<T>(
        T root,
        Func<T, IEnumerable<T>> successors)
        where T : notnull
    {
        // 使用显式栈迭代计算逆后序，彻底消除深链 CFG（数千~数万块）导致的 StackOverflowException。
        var seen = new HashSet<T>();
        var postorder = new List<T>();
        var stack = new Stack<(T Node, IEnumerator<T> Enumerator)>();
        if (seen.Add(root))
        {
            stack.Push((root, successors(root).GetEnumerator()));
        }

        while (stack.Count > 0)
        {
            var (node, enumerator) = stack.Peek();
            if (enumerator.MoveNext())
            {
                var next = enumerator.Current;
                if (seen.Add(next))
                {
                    stack.Push((next, successors(next).GetEnumerator()));
                }
            }
            else
            {
                stack.Pop();
                enumerator.Dispose();
                postorder.Add(node);
            }
        }

        postorder.Reverse();
        return postorder.ToImmutableArray();
    }

    private static Dictionary<T, T> ComputeIdom<T>(
        ImmutableArray<T> order,
        T root,
        Func<T, IEnumerable<T>> predecessors)
        where T : notnull
    {
        var position = order.Select((node, index) => (node, index))
            .ToDictionary(pair => pair.node, pair => pair.index);
        var parents = new Dictionary<T, T> { [root] = root };
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var node in order.Skip(1))
            {
                var candidates = predecessors(node).Where(parents.ContainsKey).ToArray();
                if (candidates.Length == 0)
                {
                    continue;
                }

                var candidate = candidates[0];
                foreach (var other in candidates.Skip(1))
                {
                    candidate = Intersect(candidate, other, parents, position);
                }

                if (!parents.TryGetValue(node, out var old)
                    || !EqualityComparer<T>.Default.Equals(old, candidate))
                {
                    parents[node] = candidate;
                    changed = true;
                }
            }
        }

        return parents;
    }

    private static T Intersect<T>(
        T left,
        T right,
        IReadOnlyDictionary<T, T> parents,
        IReadOnlyDictionary<T, int> position)
        where T : notnull
    {
        while (!EqualityComparer<T>.Default.Equals(left, right))
        {
            while (position[left] > position[right])
            {
                left = parents[left];
            }

            while (position[right] > position[left])
            {
                right = parents[right];
            }
        }

        return left;
    }

    private readonly record struct PostNode(BlockId? Block);
}
