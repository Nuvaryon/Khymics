using System.Globalization;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

/// <summary>
/// 特化把条件分支判定了之后（<see cref="InstructionSubstitution.KnownCondition"/>），另一条出路这一版里不走，只经它才到得了的块不执行。
/// 那些块留在图里是假的：块里的调用、访存照样被帧分析和类型推导算进去（一次不会发生的调用就能让一格帧「可能被读」），
/// 它们连回活块的边还给汇合点多造一路 φ。这里算出这些块，提升前连指令一起拿掉。
///
/// 只拿「因为判定才到不了」的：把断掉的出路接回去从入口到得了、现在到不了。本来就到不了的块（没解出目标的间接跳转之后的代码）
/// 不是判定造成的，照旧留着；它们走得到的块也留着。
/// </summary>
internal static class DecidedBranches
{
    /// <summary>判定了的分支带的事实：被断掉的那条出路去的地址（十进制）。</summary>
    public const string Attribute = "decided-away";

    /// <summary>不再执行的块里全部指令的地址；没有判定过的分支、或没有块因此到不了时为空。</summary>
    public static HashSet<ulong>? Dead(Arm64ControlFlowGraph graph)
    {
        Dictionary<BlockId, List<ulong>>? severed = null;
        foreach (var block in graph.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                if (instruction.Facts is { } facts
                    && facts.TryGetValue(Attribute, out var text)
                    && ulong.TryParse(text, NumberStyles.None, CultureInfo.InvariantCulture, out var address))
                {
                    severed ??= [];
                    if (!severed.TryGetValue(block.Id, out var list))
                    {
                        severed[block.Id] = list = [];
                    }

                    list.Add(address);
                }
            }
        }

        if (severed is null)
        {
            return null;
        }

        var blocks = graph.Blocks.ToDictionary(block => block.Id);
        var containing = new Dictionary<ulong, BlockId>();
        foreach (var block in graph.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                containing.TryAdd(instruction.Address, block.Id);
            }
        }

        HashSet<BlockId> Reach(IEnumerable<BlockId> roots, bool restored)
        {
            var seen = new HashSet<BlockId>();
            var pending = new Stack<BlockId>();
            foreach (var root in roots)
            {
                if (blocks.ContainsKey(root) && seen.Add(root))
                {
                    pending.Push(root);
                }
            }

            while (pending.TryPop(out var id))
            {
                foreach (var edge in blocks[id].Successors)
                {
                    if (edge.Kind is Arm64ControlFlowEdgeKind.Return
                        or Arm64ControlFlowEdgeKind.DirectCall
                        or Arm64ControlFlowEdgeKind.IndirectCall
                        or Arm64ControlFlowEdgeKind.TailCall)
                    {
                        continue;
                    }

                    if (edge.Target is { } target && blocks.ContainsKey(target) && seen.Add(target))
                    {
                        pending.Push(target);
                    }
                }

                if (restored && severed.TryGetValue(id, out var cut))
                {
                    foreach (var address in cut)
                    {
                        if (containing.TryGetValue(address, out var target) && seen.Add(target))
                        {
                            pending.Push(target);
                        }
                    }
                }
            }

            return seen;
        }

        var live = Reach([graph.EntryBlock], restored: false);
        var before = Reach([graph.EntryBlock], restored: true);
        if (before.Count == live.Count)
        {
            return null;
        }

        var kept = Reach(graph.Blocks.Select(block => block.Id).Where(id => !before.Contains(id)), restored: false);
        HashSet<ulong>? dead = null;
        foreach (var block in graph.Blocks)
        {
            if (!before.Contains(block.Id) || live.Contains(block.Id) || kept.Contains(block.Id))
            {
                continue;
            }

            dead ??= [];
            foreach (var instruction in block.Instructions)
            {
                dead.Add(instruction.Address);
            }
        }

        return dead;
    }
}
