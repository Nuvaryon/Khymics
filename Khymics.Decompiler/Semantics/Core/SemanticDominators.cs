using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 语义 IR 块级支配关系。按逆后序求直接支配者，再用支配树的子树区间判断支配关系。
/// 不可达块不支配任何块，也不被任何块支配。
/// </summary>
public sealed class SemanticDominators
{
    private readonly Dictionary<int, (int? Parent, int Start, int End)> _tree;

    private SemanticDominators(Dictionary<int, (int? Parent, int Start, int End)> tree)
    {
        _tree = tree;
    }

    /// <summary>语义阶段里用当前方法登记的跳转表（见 <see cref="SemanticReachability.UseJumpTables"/>）：case 块经跳转表进来，也有支配关系。</summary>
    public static SemanticDominators Compute(SemanticMethod method) => Compute(method, SemanticReachability.CurrentRegistry);

    /// <summary>
    /// <paramref name="jumpTables"/> 给了就把认得出的 switch 跳转表 case 边算进去：case 块不在语句后继里，
    /// 不算的话它们和它们后面的块全成了「不可达」，谁也不支配它们（越界检查与查表都在 case 体里时读不到表）。
    /// 认不出的间接分支照旧不加边——那些块仍没有支配信息，只会少认、不会多认。
    /// </summary>
    public static SemanticDominators Compute(SemanticMethod method, JumpTableRegistry? jumpTables)
    {
        ArgumentNullException.ThrowIfNull(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var ids = blocks.Keys.ToHashSet();
        IEnumerable<int> Successors(SemanticBlock block) =>
            jumpTables is not null && SemanticJumpTables.Targets(block, jumpTables, ids) is { Count: > 0 } jumps
                ? SemanticReachability.Successors(block).Concat(jumps).Distinct()
                : SemanticReachability.Successors(block);
        var predecessors = blocks.Keys.ToDictionary(id => id, _ => new List<int>());
        foreach (var block in method.Blocks)
        {
            foreach (var successor in Successors(block))
            {
                if (predecessors.TryGetValue(successor, out var list))
                {
                    list.Add(block.Id);
                }
            }
        }

        var order = ReversePostOrder(method, blocks, Successors);
        if (order.Count == 0)
        {
            return new SemanticDominators([]);
        }

        var indices = new Dictionary<int, int>(order.Count);
        for (var i = 0; i < order.Count; i++)
        {
            indices.Add(order[i], i);
        }

        // Cooper–Harvey–Kennedy。每个可达非入口块都有一个逆后序号更小的前驱。
        var parent = new int[order.Count];
        Array.Fill(parent, -1);
        parent[0] = 0;
        for (var changed = true; changed;)
        {
            changed = false;
            for (var i = 1; i < order.Count; i++)
            {
                var candidate = -1;
                foreach (var predecessor in predecessors[order[i]])
                {
                    if (!indices.TryGetValue(predecessor, out var next) || parent[next] < 0)
                    {
                        continue;
                    }

                    if (candidate < 0)
                    {
                        candidate = next;
                        continue;
                    }

                    while (candidate != next)
                    {
                        if (candidate > next) candidate = parent[candidate];
                        else next = parent[next];
                    }
                }

                if (parent[i] != candidate)
                {
                    parent[i] = candidate;
                    changed = true;
                }
            }
        }

        // 子树大小按逆后序号倒序累加，前序遍历分配互不相交的兄弟区间，深图无需递归。
        var sizes = new int[order.Count];
        Array.Fill(sizes, 1);
        for (var i = order.Count - 1; i > 0; i--)
        {
            sizes[parent[i]] += sizes[i];
        }

        var tree = new Dictionary<int, (int? Parent, int Start, int End)>(order.Count)
        {
            [order[0]] = (null, 0, sizes[0])
        };
        var cursor = new int[order.Count];
        cursor[0] = 1;
        for (var i = 1; i < order.Count; i++)
        {
            var start = cursor[parent[i]];
            cursor[parent[i]] += sizes[i];
            cursor[i] = start + 1;
            tree.Add(order[i], (order[parent[i]], start, start + sizes[i]));
        }

        return new SemanticDominators(tree);
    }

    /// <summary><paramref name="dominator"/> 是否支配 <paramref name="block"/>（自己支配自己）。</summary>
    public bool Dominates(int dominator, int block) =>
        _tree.TryGetValue(dominator, out var root) && _tree.TryGetValue(block, out var node)
        && root.Start <= node.Start && node.Start < root.End;

    /// <summary>入口或不可达时没有直接支配者。</summary>
    public int? ImmediateDominator(int block) => _tree.TryGetValue(block, out var node) ? node.Parent : null;

    private static List<int> ReversePostOrder(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        Func<SemanticBlock, IEnumerable<int>> successorsOf)
    {
        var seen = new HashSet<int>();
        var post = new List<int>();
        var pending = new Stack<(int Id, int Next)>();
        if (blocks.ContainsKey(method.EntryBlockId))
        {
            pending.Push((method.EntryBlockId, 0));
            seen.Add(method.EntryBlockId);
        }

        // 显式栈，深图不吃调用栈。
        var successors = new Dictionary<int, int[]>();
        while (pending.Count > 0)
        {
            var (id, next) = pending.Pop();
            if (!successors.TryGetValue(id, out var targets))
            {
                targets = successorsOf(blocks[id]).Where(blocks.ContainsKey).ToArray();
                successors[id] = targets;
            }

            if (next < targets.Length)
            {
                pending.Push((id, next + 1));
                var target = targets[next];
                if (seen.Add(target))
                {
                    pending.Push((target, 0));
                }

                continue;
            }

            post.Add(id);
        }

        post.Reverse();
        return post;
    }

    /// <summary>
    /// 块级支配集（块 → 支配它的块），普通边与异常边都走：落地点里的读也要被那次写支配。到不了的块没有记录。
    /// </summary>
    public static Dictionary<int, HashSet<int>> WithExceptionEdges(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        IEnumerable<int> Successors(SemanticBlock block) =>
            SemanticReachability.StatementSuccessors(block)
                .Concat(block.ExceptionSuccessors.IsDefaultOrEmpty ? [] : block.ExceptionSuccessors)
                .Distinct();
        var order = new List<int>();
        var seen = new HashSet<int>();
        var stack = new Stack<(int Id, IEnumerator<int> Next)>();
        if (blocks.TryGetValue(method.EntryBlockId, out var entry))
        {
            seen.Add(entry.Id);
            stack.Push((entry.Id, Successors(entry).GetEnumerator()));
        }

        while (stack.TryPeek(out var top))
        {
            if (top.Next.MoveNext())
            {
                var next = top.Next.Current;
                if (blocks.TryGetValue(next, out var successor) && seen.Add(next))
                {
                    stack.Push((next, Successors(successor).GetEnumerator()));
                }

                continue;
            }

            stack.Pop();
            order.Add(top.Id);
        }

        order.Reverse();
        var predecessors = order.ToDictionary(id => id, _ => new List<int>());
        foreach (var id in order)
        {
            foreach (var successor in Successors(blocks[id]))
            {
                if (predecessors.TryGetValue(successor, out var list))
                {
                    list.Add(id);
                }
            }
        }

        var all = order.ToHashSet();
        var dominators = order.ToDictionary(id => id, id => id == method.EntryBlockId ? new HashSet<int> { id } : new HashSet<int>(all));
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var id in order)
            {
                if (id == method.EntryBlockId)
                {
                    continue;
                }

                HashSet<int>? merged = null;
                foreach (var predecessor in predecessors[id])
                {
                    if (merged is null)
                    {
                        merged = [.. dominators[predecessor]];
                    }
                    else
                    {
                        merged.IntersectWith(dominators[predecessor]);
                    }
                }

                merged ??= [];
                merged.Add(id);
                if (!merged.SetEquals(dominators[id]))
                {
                    dominators[id] = merged;
                    changed = true;
                }
            }
        }

        return dominators;
    }
}
