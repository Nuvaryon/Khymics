using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 语义 IR 块级支配关系（只走正常边，不走异常边）。迭代交集算法，块数不多时够用；
/// 不可达块支配集为空、也不支配任何块。
/// </summary>
public sealed class SemanticDominators
{
    private readonly Dictionary<int, HashSet<int>> _dominators;

    private SemanticDominators(Dictionary<int, HashSet<int>> dominators)
    {
        _dominators = dominators;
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
        var all = order.ToHashSet();
        var dominators = order.ToDictionary(id => id, _ => new HashSet<int>(all));
        if (dominators.ContainsKey(method.EntryBlockId))
        {
            dominators[method.EntryBlockId] = [method.EntryBlockId];
        }

        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var id in order)
            {
                if (id == method.EntryBlockId || predecessors[id].Count == 0)
                {
                    continue;
                }

                HashSet<int>? merged = null;
                foreach (var predecessor in predecessors[id])
                {
                    if (!dominators.TryGetValue(predecessor, out var owned))
                    {
                        continue;
                    }

                    if (merged is null)
                    {
                        merged = [.. owned];
                    }
                    else
                    {
                        merged.IntersectWith(owned);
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

        return new SemanticDominators(dominators);
    }

    /// <summary><paramref name="dominator"/> 是否支配 <paramref name="block"/>（自己支配自己）。</summary>
    public bool Dominates(int dominator, int block) =>
        _dominators.TryGetValue(block, out var owned) && owned.Contains(dominator);

    /// <summary>直接支配者：支配 <paramref name="block"/> 的块里（不算它自己）离它最近的那个，即自己的支配集最大的那个；入口或不可达时为 null。</summary>
    public int? ImmediateDominator(int block)
    {
        if (!_dominators.TryGetValue(block, out var owned))
        {
            return null;
        }

        int? nearest = null;
        var largest = -1;
        foreach (var candidate in owned)
        {
            if (candidate != block
                && _dominators.TryGetValue(candidate, out var above)
                && above.Count > largest)
            {
                (nearest, largest) = (candidate, above.Count);
            }
        }

        return nearest;
    }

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
