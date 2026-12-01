using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis.Origins;

/// <summary>
/// 机器 SSA 的块上的支配关系（Cooper–Harvey–Kennedy 的迭代算法，按逆后序）。
/// 从入口到不了的块不被任何块支配，也不支配别的块。
/// </summary>
public sealed class SsaDominance
{
    /// <summary>块的逆后序号（入口是 0）。</summary>
    private readonly Dictionary<BlockId, int> _order = [];

    /// <summary>按逆后序号记的直接支配者；入口的是它自己。</summary>
    private readonly int[] _immediate;

    private readonly List<BlockId> _blocks;

    public SsaDominance(SsaMethod method)
    {
        var postorder = new List<BlockId>();
        var seen = new HashSet<BlockId> { method.EntryBlock };
        var walk = new Stack<(BlockId Block, int Next)>();
        walk.Push((method.EntryBlock, 0));
        while (walk.Count > 0)
        {
            var (block, next) = walk.Pop();
            var successors = method.Blocks.TryGetValue(block, out var body) ? body.Successors : [];
            if (next < successors.Length)
            {
                walk.Push((block, next + 1));
                if (seen.Add(successors[next]))
                {
                    walk.Push((successors[next], 0));
                }
            }
            else
            {
                postorder.Add(block);
            }
        }

        postorder.Reverse();
        _blocks = postorder;
        for (var index = 0; index < postorder.Count; index++)
        {
            _order[postorder[index]] = index;
        }

        _immediate = new int[postorder.Count];
        Array.Fill(_immediate, -1);
        if (postorder.Count > 0)
        {
            _immediate[0] = 0;
        }

        for (var changed = true; changed;)
        {
            changed = false;
            for (var index = 1; index < postorder.Count; index++)
            {
                if (!method.Blocks.TryGetValue(postorder[index], out var body))
                {
                    continue;
                }

                var chosen = -1;
                foreach (var predecessor in body.Predecessors)
                {
                    if (_order.TryGetValue(predecessor, out var arriving) && _immediate[arriving] >= 0)
                    {
                        chosen = chosen < 0 ? arriving : Meet(chosen, arriving);
                    }
                }

                if (chosen >= 0 && _immediate[index] != chosen)
                {
                    _immediate[index] = chosen;
                    changed = true;
                }
            }
        }
    }

    private int Meet(int left, int right)
    {
        while (left != right)
        {
            while (left > right)
            {
                left = _immediate[left];
            }

            while (right > left)
            {
                right = _immediate[right];
            }
        }

        return left;
    }

    /// <summary>直接支配者；入口、到不了的块没有。</summary>
    public BlockId? ImmediateDominator(BlockId block) =>
        _order.TryGetValue(block, out var index) && index > 0 && _immediate[index] >= 0 ? _blocks[_immediate[index]] : null;

    /// <summary>到 <paramref name="block"/> 的每条路都先经过 <paramref name="dominator"/>（块支配它自己）。</summary>
    public bool Dominates(BlockId dominator, BlockId block)
    {
        if (!_order.TryGetValue(dominator, out var top) || !_order.TryGetValue(block, out var current))
        {
            return false;
        }

        while (current > top && _immediate[current] >= 0)
        {
            current = _immediate[current];
        }

        return current == top;
    }
}
