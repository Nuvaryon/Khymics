using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

/// <summary>
/// 每块入口 / 出口活跃的值。集合直接用迭代时的散列集合（只读视图），不再转成 ImmutableHashSet：
/// 那是每个元素一个平衡树节点，几千块 × 上万个活跃值的巨型方法上光这一步就是十几 GB。
/// </summary>
public sealed record SsaLivenessResult(
    IReadOnlyDictionary<BlockId, IReadOnlySet<SsaValueId>> LiveIn,
    IReadOnlyDictionary<BlockId, IReadOnlySet<SsaValueId>> LiveOut);

public static class SsaLivenessAnalysis
{
    public static SsaLivenessResult Compute(SsaMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var graph = ControlFlowGraph.FromSsa(method);

        // 立即数种子（`value:N#0 = 7`）没有定义操作，从入口到用点一路"活"着；几千条指令的方法有上万个，
        // 把它们装进每个块的活跃集合，集合大小和迭代代价都翻几十倍。活跃性的两个用途——φ 合并查
        // φ 目标是否跨块活、流水线结果记录——都不问这类值，直接不记。
        // 注意：着陆点入口由 unwinder 提供的版本（LandingPadBlock != null）以及调用 Kills 也是真实定义，
        // 必须登记到 defined 与对应块的 blockDefinitions，否则 x0_lp/x1_lp 会向上泄漏到入口块制造虚假干涉！
        var defined = new HashSet<SsaValueId>();
        var landingPadDefs = new Dictionary<BlockId, List<SsaValueId>>();
        foreach (var value in method.Values.Values)
        {
            if (value.LandingPadBlock is { } lpBlock)
            {
                defined.Add(value.Id);
                if (!landingPadDefs.TryGetValue(lpBlock, out var lpList))
                {
                    landingPadDefs[lpBlock] = lpList = [];
                }

                lpList.Add(value.Id);
            }
        }

        foreach (var operation in method.Blocks.Values.SelectMany(block => block.Operations))
        {
            defined.UnionWith(operation.Outputs);
            if (!operation.Kills.IsDefaultOrEmpty)
            {
                defined.UnionWith(operation.Kills);
            }
        }

        bool Tracked(SsaValueId value) =>
            defined.Contains(value)
            || !(method.Values.TryGetValue(value, out var known) && known.Constant is not null);

        var uses = new Dictionary<BlockId, HashSet<SsaValueId>>();
        var definitions = new Dictionary<BlockId, HashSet<SsaValueId>>();
        var phiDefinitions = new Dictionary<BlockId, HashSet<SsaValueId>>();
        var phiEdgeUses = new Dictionary<(BlockId Source, BlockId Target), HashSet<SsaValueId>>();
        foreach (var block in method.Blocks.Values)
        {
            var blockUses = new HashSet<SsaValueId>();
            var blockDefinitions = new HashSet<SsaValueId>();
            var blockPhiDefinitions = new HashSet<SsaValueId>();
            if (landingPadDefs.TryGetValue(block.Id, out var lpValues))
            {
                blockDefinitions.UnionWith(lpValues);
            }

            foreach (var operation in block.Operations)
            {
                if (operation.Opcode == MachineOpcode.Phi)
                {
                    blockDefinitions.UnionWith(operation.Outputs);
                    blockPhiDefinitions.UnionWith(operation.Outputs);
                    foreach (var input in operation.PhiInputs)
                    {
                        if (!Tracked(input.Value))
                        {
                            continue;
                        }

                        var key = (input.Predecessor, block.Id);
                        if (!phiEdgeUses.TryGetValue(key, out var edgeUses))
                        {
                            edgeUses = [];
                            phiEdgeUses[key] = edgeUses;
                        }

                        edgeUses.Add(input.Value);
                    }

                    continue;
                }

                foreach (var input in operation.Inputs)
                {
                    if (!blockDefinitions.Contains(input) && Tracked(input))
                    {
                        blockUses.Add(input);
                    }
                }

                blockDefinitions.UnionWith(operation.Outputs);
                if (!operation.Kills.IsDefaultOrEmpty)
                {
                    blockDefinitions.UnionWith(operation.Kills);
                }
            }

            uses[block.Id] = blockUses;
            definitions[block.Id] = blockDefinitions;
            phiDefinitions[block.Id] = blockPhiDefinitions;
        }

        // 只有被读到的值才可能活：按它们编号成位，每块的活跃集合是一行位图。以前每轮迭代给每块整份重建散列集合，
        // 巨型方法（几千块 × 上万个活跃值，g3 NicknameGenerator.InitializeNameParts）上是三十 GB 的临时分配、几 GB 的常驻。
        var index = new Dictionary<SsaValueId, int>();
        var values = new List<SsaValueId>();
        void Number(IEnumerable<SsaValueId> used)
        {
            foreach (var value in used)
            {
                if (index.TryAdd(value, values.Count))
                {
                    values.Add(value);
                }
            }
        }

        foreach (var used in uses.Values)
        {
            Number(used);
        }

        foreach (var used in phiEdgeUses.Values)
        {
            Number(used);
        }

        var words = (values.Count + 63) / 64;
        ulong[] Bits(IEnumerable<SsaValueId> members)
        {
            var bits = new ulong[words];
            foreach (var member in members)
            {
                if (index.TryGetValue(member, out var bit))
                {
                    bits[bit >> 6] |= 1UL << bit;
                }
            }

            return bits;
        }

        var useBits = uses.ToDictionary(pair => pair.Key, pair => Bits(pair.Value));
        var definitionBits = definitions.ToDictionary(pair => pair.Key, pair => Bits(pair.Value));
        var phiDefinitionBits = phiDefinitions.ToDictionary(pair => pair.Key, pair => Bits(pair.Value));
        var phiEdgeBits = phiEdgeUses.ToDictionary(pair => pair.Key, pair => Bits(pair.Value));

        // 反向数据流按后序（逆 RPO 的反转）迭代收敛最快；不可达块排在后面照旧算。
        var order = graph.ReversePostOrder.Reverse()
            .Concat(graph.Blocks.Where(block => !graph.Reachable.Contains(block)).Reverse())
            .ToArray();
        var liveIn = graph.Blocks.ToDictionary(block => block, _ => new ulong[words]);
        var liveOut = graph.Blocks.ToDictionary(block => block, _ => new ulong[words]);
        var nextOut = new ulong[words];
        var nextIn = new ulong[words];
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var block in order)
            {
                Array.Clear(nextOut);
                foreach (var successor in graph.SuccessorsOf(block))
                {
                    var successorLive = liveIn[successor];
                    var successorPhis = phiDefinitionBits[successor];
                    for (var word = 0; word < words; word++)
                    {
                        nextOut[word] |= successorLive[word] & ~successorPhis[word];
                    }

                    if (phiEdgeBits.TryGetValue((block, successor), out var edgeUses))
                    {
                        for (var word = 0; word < words; word++)
                        {
                            nextOut[word] |= edgeUses[word];
                        }
                    }
                }

                var killed = definitionBits[block];
                var generated = useBits[block];
                for (var word = 0; word < words; word++)
                {
                    nextIn[word] = (nextOut[word] & ~killed[word]) | generated[word];
                }

                if (!nextOut.AsSpan().SequenceEqual(liveOut[block]) || !nextIn.AsSpan().SequenceEqual(liveIn[block]))
                {
                    nextOut.CopyTo(liveOut[block], 0);
                    nextIn.CopyTo(liveIn[block], 0);
                    changed = true;
                }
            }
        }

        return new SsaLivenessResult(
            liveIn.ToDictionary(pair => pair.Key, pair => (IReadOnlySet<SsaValueId>)new LiveSet(pair.Value, index, values)),
            liveOut.ToDictionary(pair => pair.Key, pair => (IReadOnlySet<SsaValueId>)new LiveSet(pair.Value, index, values)));
    }

    /// <summary>一块的活跃集合：位图加上全方法共用的「值 → 位」编号。</summary>
    private sealed class LiveSet(ulong[] bits, Dictionary<SsaValueId, int> index, List<SsaValueId> values)
        : IReadOnlySet<SsaValueId>
    {
        public int Count => bits.Sum(word => System.Numerics.BitOperations.PopCount(word));

        public bool Contains(SsaValueId item) =>
            index.TryGetValue(item, out var bit) && (bits[bit >> 6] & (1UL << bit)) != 0;

        public IEnumerator<SsaValueId> GetEnumerator()
        {
            for (var word = 0; word < bits.Length; word++)
            {
                var remaining = bits[word];
                while (remaining != 0)
                {
                    var bit = System.Numerics.BitOperations.TrailingZeroCount(remaining);
                    remaining &= remaining - 1;
                    yield return values[(word << 6) + bit];
                }
            }
        }

        System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();

        public bool IsProperSubsetOf(IEnumerable<SsaValueId> other) => Other(other) is var set && IsSubsetOf(set) && set.Count > Count;

        public bool IsProperSupersetOf(IEnumerable<SsaValueId> other) => Other(other) is var set && IsSupersetOf(set) && Count > set.Count;

        public bool IsSubsetOf(IEnumerable<SsaValueId> other) => Other(other) is var set && this.All(set.Contains);

        public bool IsSupersetOf(IEnumerable<SsaValueId> other) => other.All(Contains);

        public bool Overlaps(IEnumerable<SsaValueId> other) => other.Any(Contains);

        public bool SetEquals(IEnumerable<SsaValueId> other) => Other(other) is var set && set.Count == Count && set.All(Contains);

        private static HashSet<SsaValueId> Other(IEnumerable<SsaValueId> other) => other as HashSet<SsaValueId> ?? [.. other];
    }
}
