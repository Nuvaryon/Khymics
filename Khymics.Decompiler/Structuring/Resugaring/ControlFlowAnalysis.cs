using System.Collections.Immutable;

namespace Khymics.Decompiler.Structuring;

public sealed record NaturalLoop(
    int Header,
    ImmutableHashSet<int> Nodes,
    ImmutableHashSet<int> Latches,
    ImmutableArray<StructuredControlFlowEdge> Exits);

public sealed class ControlFlowAnalysis
{
    private ControlFlowAnalysis(
        ImmutableDictionary<int, ImmutableHashSet<int>> dominators,
        ImmutableDictionary<int, ImmutableHashSet<int>> postDominators,
        ImmutableDictionary<int, NaturalLoop> loops,
        bool isIrreducible)
    {
        Dominators = dominators;
        PostDominators = postDominators;
        Loops = loops;
        IsIrreducible = isIrreducible;
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_LOOPS") == "1")
        {
            // 诊断：自然循环表（头 → 节点）与控制流块清单。查"循环为什么没被归约"时，
            // 先看头在不在表里——不在就说明检测阶段没认出来（出口/回边形状问题）。
            Console.Error.WriteLine(
                "[loops] " + string.Join(
                    "; ",
                    loops.OrderBy(item => item.Key).Select(item =>
                        $"B{item.Key}=>[{string.Join(",", item.Value.Nodes.Order())}]"
                        + $"(latch:[{string.Join(",", item.Value.Latches.Order())}])")));
        }
    }

    public ImmutableDictionary<int, ImmutableHashSet<int>> Dominators { get; }

    public ImmutableDictionary<int, ImmutableHashSet<int>> PostDominators { get; }

    public ImmutableDictionary<int, NaturalLoop> Loops { get; }

    public bool IsIrreducible { get; }

    public static ControlFlowAnalysis Analyze(ControlFlowGraph graph)
    {
        ArgumentNullException.ThrowIfNull(graph);
        var dominators = ComputeDominators(graph);
        var postDominators = ComputePostDominators(graph, dominators);
        var normalDominators = ComputeNormalDominators(graph);
        var loops = FindNaturalLoops(graph, normalDominators);
        return new ControlFlowAnalysis(
            dominators,
            postDominators,
            loops,
            // 可归约性只看普通边：支配集含着异常边算（catch 体也要有支配信息），
            // 但入口唯一性与自然循环检测只能基于普通边——见 ComputeNormalDominators 的说明。
            FindIrreducibleComponent(graph, normalDominators));
    }

    public int? NearestCommonPostDominator(int left, int right)
    {
        if (!PostDominators.TryGetValue(left, out var leftSet)
            || !PostDominators.TryGetValue(right, out var rightSet))
        {
            return null;
        }

        return leftSet.Intersect(rightSet)
            .OrderByDescending(item => PostDominators[item].Count)
            .ThenBy(item => item)
            .Select(item => (int?)item)
            .FirstOrDefault();
    }

    /// <summary>
    /// 支配关系算在「含异常边可达」的集合上。
    ///
    /// 落地点和 <c>catch</c> 体只能由 unwinder 进入，正常可达集里没有它们。只用正常可达
    /// 集算的话，catch 里的每一个块都没有支配信息，于是凡是靠支配关系的归约——SESE 边界、
    /// 受保护段的公共入口、分支的汇合点——对 catch 体一律失效，整段只能退回 goto。
    /// 异常边本来就是控制流边，把它算进来，catch 体才和普通代码一样能结构化。
    /// </summary>
    private static ImmutableDictionary<int, ImmutableHashSet<int>> ComputeDominators(
        ControlFlowGraph graph) =>
        DominatorSets(
            graph.ReachableWithExceptions,
            [graph.EntryBlock],
            id => graph.Nodes[id].Predecessors.Select(edge => edge.Source));

    /// <summary>
    /// 三种支配集共用的方程：起点（<paramref name="roots"/>，以及全集里一个输入都没有的块）的集合固定为 {r}，其余
    /// Dom(n) = {n} ∪ ⋂ Dom(输入)，从全集出发迭代到最大不动点。交运算可分配，最大不动点就是「从任一起点到 n 的每条路径都经过 d」：
    /// 补一个连向全部起点的虚根，它就是这张图上普通的支配关系（起点自己的其他入边不影响起点），虚根到不了的块（只在没有起点的环上）
    /// 保持全集。所以按 Cooper–Harvey–Kennedy 迭代求直接支配者，再沿支配树结构共享地拼出各块的集合，与逐块求交的迭代逐位相同。
    /// 以前每轮是 O(块数²) 次不可变集合运算，切边搜索每试一条边要算三遍：1438 块的 TextCore <c>TextGenerator.GenerateTextMesh</c>
    /// 整个方法耗尽单方法时间预算，一句也没导出来。
    /// </summary>
    /// <param name="inputs">方程里求交的那些块（正向支配是前驱，后支配是普通后继）；不在全集里的不算。</param>
    internal static ImmutableDictionary<int, ImmutableHashSet<int>> DominatorSets(
        ImmutableHashSet<int> universe,
        IEnumerable<int> roots,
        Func<int, IEnumerable<int>> inputs)
    {
        var from = new Dictionary<int, int[]>(universe.Count);
        var to = universe.ToDictionary(id => id, _ => new List<int>());
        foreach (var id in universe.Order())
        {
            var sources = inputs(id).Where(universe.Contains).Distinct().ToArray();
            from.Add(id, sources);
            foreach (var source in sources)
            {
                to[source].Add(id);
            }
        }

        var starts = roots.Where(universe.Contains)
            .Concat(universe.Where(id => from[id].Length == 0))
            .ToHashSet();

        // 从虚根深度优先编后序号，虚根取最大号；非递归，几千块的方法不压深栈。
        var number = new Dictionary<int, int>(universe.Count);
        var order = new List<int>(universe.Count);
        var visited = new HashSet<int>();
        var pending = new Stack<(int Node, int Next)>();
        foreach (var start in starts.Order())
        {
            if (!visited.Add(start))
            {
                continue;
            }

            pending.Push((start, 0));
            while (pending.TryPop(out var top))
            {
                var targets = to[top.Node];
                if (top.Next < targets.Count)
                {
                    pending.Push((top.Node, top.Next + 1));
                    if (visited.Add(targets[top.Next]))
                    {
                        pending.Push((targets[top.Next], 0));
                    }

                    continue;
                }

                number.Add(top.Node, order.Count);
                order.Add(top.Node);
            }
        }

        var virtualRoot = order.Count;
        var immediate = new int[order.Count + 1];
        Array.Fill(immediate, -1);
        immediate[virtualRoot] = virtualRoot;
        foreach (var start in starts)
        {
            immediate[number[start]] = virtualRoot;
        }

        int Intersect(int left, int right)
        {
            while (left != right)
            {
                while (left < right)
                {
                    left = immediate[left];
                }

                while (right < left)
                {
                    right = immediate[right];
                }
            }

            return left;
        }

        bool changed;
        do
        {
            changed = false;
            for (var index = order.Count - 1; index >= 0; index--)
            {
                if (starts.Contains(order[index]))
                {
                    continue;
                }

                var found = -1;
                foreach (var source in from[order[index]])
                {
                    if (number.TryGetValue(source, out var input) && immediate[input] >= 0)
                    {
                        found = found < 0 ? input : Intersect(input, found);
                    }
                }

                if (found != immediate[index])
                {
                    immediate[index] = found;
                    changed = true;
                }
            }
        }
        while (changed);

        // 逆后序里直接支配者总在前面；子集合在父集合上加一个元素，共享结构。
        var sets = new Dictionary<int, ImmutableHashSet<int>>(universe.Count);
        for (var index = order.Count - 1; index >= 0; index--)
        {
            sets.Add(
                order[index],
                immediate[index] == virtualRoot
                    ? ImmutableHashSet.Create(order[index])
                    : sets[order[immediate[index]]].Add(order[index]));
        }

        foreach (var id in universe)
        {
            sets.TryAdd(id, universe);
        }

        return sets.ToImmutableDictionary();
    }

    /// <summary>
    /// 后支配需要汇聚点作为不动点起点：没有普通后继的块（return / throw）。走不到任何出口的块——无限循环，以及只通往它的路——
    /// 从这些起点倒推不到，后支配集停在全集上，<see cref="NearestCommonPostDominator"/> 给出的是毫无意义的答案（循环头、入口块）。
    /// 以前只在「整份方法都没有出口」时补起点；协程常见的 <c>if (IsFinished()) yield break; … while (true) { switch (…) {…} yield return …; }</c>
    /// 有一个真出口，循环却走不到它，循环体里每颗 if / switch 的汇合都被算成循环头，各臂抢着发同一块循环末尾，整段退回 goto
    /// （game_9 Tutorial.TutorialBase 的几十层 <c>do { flag = false; … } while (flag)</c>）。
    ///
    /// 教科书做法是补一个虚拟 EXIT 并把无限循环接上去（LLVM 的后支配树给每个走不到出口的区域补一条虚边）。这里等价地把起点补到
    /// 走不到出口的子图里每个「汇点强连通分量」最外层循环的回边源（latch）上：无限循环的最后一步就是它，与有出口的循环一样，
    /// 循环体的后支配点落在 latch；内层循环的 latch 不当起点（它能走到外层的 latch）。补完重算，直到每块都走得到起点。
    /// </summary>
    private static ImmutableDictionary<int, ImmutableHashSet<int>> ComputePostDominators(
        ControlFlowGraph graph,
        ImmutableDictionary<int, ImmutableHashSet<int>> dominators)
    {
        var universe = graph.ReachableWithExceptions;
        IEnumerable<int> Successors(int id) =>
            graph.Nodes[id].NormalSuccessors.Select(edge => edge.Target).Where(universe.Contains).Distinct();
        var exits = universe.Where(id => !Successors(id).Any()).ToHashSet();
        var predecessors = universe.ToDictionary(id => id, _ => new List<int>());
        foreach (var id in universe)
        {
            foreach (var target in Successors(id))
            {
                predecessors[target].Add(id);
            }
        }

        for (var round = 0; round <= universe.Count; round++)
        {
            var reaching = new HashSet<int>(exits);
            var pending = new Stack<int>(exits);
            while (pending.TryPop(out var current))
            {
                foreach (var source in predecessors[current])
                {
                    if (reaching.Add(source))
                    {
                        pending.Push(source);
                    }
                }
            }

            var stuck = universe.Where(id => !reaching.Contains(id)).ToHashSet();
            if (stuck.Count == 0)
            {
                break;
            }

            // 走不到出口的块的后继也都走不到出口，这张子图自成一体；它的汇点分量（没有边通往别的分量）是最里面的无限区域。
            var components = StronglyConnectedComponents(stuck.Order(), id => Successors(id).Where(stuck.Contains)).ToArray();
            var owner = new Dictionary<int, int>();
            for (var index = 0; index < components.Length; index++)
            {
                foreach (var member in components[index])
                {
                    owner[member] = index;
                }
            }

            var added = false;
            for (var index = 0; index < components.Length; index++)
            {
                var component = components[index];
                if (component.Any(member => Successors(member).Any(target => stuck.Contains(target) && owner[target] != index)))
                {
                    continue;
                }

                // 分量的头支配分量里每一块（可约环）；指回头的边的源就是最外层循环的 latch。不可约时退回分量里全部回边源，
                // 再不行就整个分量都当起点（只为了让不动点有起点，归约本来就要另走节点分裂 / 显式控制流）。
                var header = component.Order().Cast<int?>().FirstOrDefault(candidate =>
                    component.All(member => dominators.TryGetValue(member, out var dominating) && dominating.Contains(candidate!.Value)));
                var latches = header is { } head
                    ? component.Where(member => Successors(member).Contains(head)).ToArray()
                    : component.Where(member => Successors(member).Any(target =>
                        component.Contains(target)
                        && dominators.TryGetValue(member, out var dominating)
                        && dominating.Contains(target))).ToArray();
                foreach (var latch in latches.Length > 0 ? latches : [.. component])
                {
                    added |= exits.Add(latch);
                }
            }

            if (!added)
            {
                exits.UnionWith(stuck);
                break;
            }
        }

        // 起点以外的块在全集里都有普通后继（没有的就是出口），「没有输入的块是起点」这条在这里不会多认起点。
        return DominatorSets(
            universe,
            exits,
            id => graph.Nodes[id].NormalSuccessors.Select(edge => edge.Target));
    }

    private static ImmutableDictionary<int, NaturalLoop> FindNaturalLoops(
        ControlFlowGraph graph,
        IReadOnlyDictionary<int, ImmutableHashSet<int>> dominators)
    {
        var byHeader = new Dictionary<int, (HashSet<int> Nodes, HashSet<int> Latches)>();
        foreach (var edge in graph.Reachable
                     .SelectMany(id => graph.Nodes[id].NormalSuccessors)
                     .Where(edge => graph.Reachable.Contains(edge.Target)
                         && dominators.TryGetValue(edge.Source, out var doms)
                         && doms.Contains(edge.Target)))
        {
            if (!byHeader.TryGetValue(edge.Target, out var loop))
            {
                loop = ([], []);
                byHeader.Add(edge.Target, loop);
            }

            loop.Nodes.Add(edge.Target);
            loop.Latches.Add(edge.Source);
            var pending = new Stack<int>();
            pending.Push(edge.Source);
            while (pending.TryPop(out var current))
            {
                if (!loop.Nodes.Add(current))
                {
                    continue;
                }

                foreach (var predecessor in graph.Nodes[current].Predecessors)
                {
                    if (predecessor.Kind != StructuredEdgeKind.Exception
                        && graph.Reachable.Contains(predecessor.Source)
                        && predecessor.Source != edge.Target)
                    {
                        pending.Push(predecessor.Source);
                    }
                }
            }
        }

        return byHeader.ToImmutableDictionary(
            item => item.Key,
            item =>
            {
                var nodes = item.Value.Nodes.ToImmutableHashSet();
                var exits = nodes
                    .SelectMany(id => graph.Nodes[id].NormalSuccessors)
                    .Where(edge => !nodes.Contains(edge.Target))
                    .ToImmutableArray();
                return new NaturalLoop(
                    item.Key,
                    nodes,
                    item.Value.Latches.ToImmutableHashSet(),
                    exits);
            });
    }

    /// <summary>
    /// Hecht-Ullman / Dragon Book 精确可约性定理：一个流图是可约的，当且仅当去掉全部支配回边
    /// （<c>v ∈ dom(u)</c> 的边 <c>u → v</c>）后，剩余普通前向边构成有向无环图（DAG）。
    /// 该判据时间复杂度 O(V+E)，自动覆盖任意深度的嵌套不可约循环（旧版只查最外层极大 SCC 会漏掉
    /// 外层可约循环内部嵌套的多入口不可约环），且严格只遍历可达普通边（排除异常边，保持原约定）。
    /// </summary>
    private static bool FindIrreducibleComponent(
        ControlFlowGraph graph,
        IReadOnlyDictionary<int, ImmutableHashSet<int>> dominators)
    {
        // 0 = 未访问，1 = 在当前 DFS 栈中（灰），2 = 已完成（黑）
        var color = new Dictionary<int, byte>(graph.Reachable.Count);
        var stack = new Stack<(int Node, int[] ForwardSuccessors, int Index)>();

        int[] ForwardEdges(int u)
        {
            var dom = dominators[u];
            return graph.Nodes[u].NormalSuccessors
                .Select(edge => edge.Target)
                .Where(v => graph.Reachable.Contains(v) && !dom.Contains(v))
                .Distinct()
                .ToArray();
        }

        foreach (var start in graph.Reachable)
        {
            if (color.GetValueOrDefault(start) != 0)
            {
                continue;
            }

            color[start] = 1;
            stack.Push((start, ForwardEdges(start), 0));
            while (stack.Count > 0)
            {
                var (u, succs, idx) = stack.Pop();
                if (idx < succs.Length)
                {
                    stack.Push((u, succs, idx + 1));
                    var v = succs[idx];
                    var state = color.GetValueOrDefault(v);
                    if (state == 1)
                    {
                        return true;
                    }

                    if (state == 0)
                    {
                        color[v] = 1;
                        stack.Push((v, ForwardEdges(v), 0));
                    }
                }
                else
                {
                    color[u] = 2;
                }
            }
        }

        return false;
    }

    /// <summary>
    /// 只走普通边的支配集，供可归约性判定使用。
    ///
    /// <see cref="ComputeDominators"/> 故意把异常边算进来（catch 体 / 落地点也要有
    /// 支配信息，否则靠支配关系的那几条归约规则对它们一律失效）。但那套支配关系
    /// 不能拿来判"多入口强连通分量"：落地点从环外指进来，会让环内块在含异常路径的
    /// 意义上不被环头支配，于是可归约的循环被判成不可约。两处判据的边集必须一致，
    /// 这里补一份只按普通边的。
    /// </summary>
    internal static ImmutableDictionary<int, ImmutableHashSet<int>> ComputeNormalDominators(
        ControlFlowGraph graph) =>
        DominatorSets(
            graph.Reachable,
            [graph.EntryBlock],
            id => graph.Nodes[id].Predecessors
                .Where(edge => edge.Kind != StructuredEdgeKind.Exception)
                .Select(edge => edge.Source));

    private static IEnumerable<HashSet<int>> StronglyConnectedComponents(
        ControlFlowGraph graph) =>
        StronglyConnectedComponents(
            graph.Reachable.Order(),
            node => graph.Nodes[node].NormalSuccessors
                .Select(edge => edge.Target)
                .Where(graph.Reachable.Contains));

    /// <summary>Tarjan：从 <paramref name="roots"/> 依次出发，沿 <paramref name="successors"/> 走（调用方负责把后继限在要的子图里）。</summary>
    internal static IEnumerable<HashSet<int>> StronglyConnectedComponents(
        IEnumerable<int> roots,
        Func<int, IEnumerable<int>> successors)
    {
        var index = 0;
        var indexes = new Dictionary<int, int>();
        var lowLinks = new Dictionary<int, int>();
        var stack = new Stack<int>();
        var onStack = new HashSet<int>();
        var result = new List<HashSet<int>>();

        // Tarjan 的非递归写法（访问次序与递归版相同）：几千块的方法递归深度就是几千层。
        var work = new Stack<(int Node, int[] Targets, int Next)>();

        void Enter(int node)
        {
            indexes[node] = lowLinks[node] = index++;
            stack.Push(node);
            onStack.Add(node);
            work.Push((node, [.. successors(node)], 0));
        }

        foreach (var root in roots)
        {
            if (indexes.ContainsKey(root))
            {
                continue;
            }

            Enter(root);
            while (work.TryPop(out var top))
            {
                var node = top.Node;
                if (top.Next < top.Targets.Length)
                {
                    work.Push(top with { Next = top.Next + 1 });
                    var target = top.Targets[top.Next];
                    if (!indexes.ContainsKey(target))
                    {
                        Enter(target);
                    }
                    else if (onStack.Contains(target))
                    {
                        lowLinks[node] = Math.Min(lowLinks[node], indexes[target]);
                    }

                    continue;
                }

                if (work.TryPeek(out var parent))
                {
                    lowLinks[parent.Node] = Math.Min(lowLinks[parent.Node], lowLinks[node]);
                }

                if (lowLinks[node] != indexes[node])
                {
                    continue;
                }

                var component = new HashSet<int>();
                int item;
                do
                {
                    item = stack.Pop();
                    onStack.Remove(item);
                    component.Add(item);
                }
                while (item != node);
                result.Add(component);
            }
        }

        return result;
    }
}
