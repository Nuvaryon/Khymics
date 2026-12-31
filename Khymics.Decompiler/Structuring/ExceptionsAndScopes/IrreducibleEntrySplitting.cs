using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 多入口的环（不可约 CFG）按受控节点分裂改成单入口。C# 不写 goto 就产生不了不可约控制流，机器码里的多入口环来自 LLVM 的变换：
/// 跳转穿线（jump threading）在某条路上已知循环条件成立时直接跳进循环体，跳过头部的判断（Newtonsoft StringUtils.Trim：
/// 第一个 for 的出口经 B48 直接进第二个 for 的体，另一条路才经过它的头）。
///
/// 做法：环（按普通边的强连通分量）里按逆后序最先到达的入口当头 H；其余每个入口 E，把环里从 E 出发、不经过 H 能走到的那一段
/// 为环外前驱复制一份，前驱改跳到副本。副本里段内的边指向段内的副本，指向 H 和环外的边照旧——副本走完就回到 H，环只剩一个入口。
/// 复制是精确的：每条路径上执行的语句和先后都不变（IR 不是 SSA，副本照原样给同一批局部赋值）。
/// 段里有跳转表（登记按指令地址，副本没有自己的表）、落地点（异常边进来的块）或超过语句上限时不动这个入口，交给后面的显式控制流。
/// </summary>
public static class IrreducibleEntrySplitting
{
    public static SemanticMethod? Apply(SemanticMethod method, JumpTableRegistry? jumpTables)
    {
        ArgumentNullException.ThrowIfNull(method);
        var initialStatements = Math.Max(1, method.Blocks.Sum(block => block.Statements.Length));
        var maxTotalAddedStatements = Math.Max(256, initialStatements * 2);
        var maxPerSplitStatements = Math.Clamp(initialStatements / 2, 128, 1024);
        var maxSplits = Math.Clamp(Math.Max(24, method.Blocks.Count / 2), 24, 128);
        var current = method;
        var splits = 0;
        var remainingBudget = maxTotalAddedStatements;
        while (splits < maxSplits && remainingBudget > 0 && SplitOne(current, jumpTables, maxPerSplitStatements, remainingBudget) is { } next)
        {
            current = next.Method;
            remainingBudget -= next.AddedStatements;
            splits++;
        }

        return splits == 0 ? null : current;
    }

    private static (SemanticMethod Method, int AddedStatements)? SplitOne(
        SemanticMethod method,
        JumpTableRegistry? jumpTables,
        int maxPerSplitStatements,
        int remainingStatementBudget)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var ids = blocks.Keys.ToHashSet();
        var successors = new Dictionary<int, IReadOnlyList<int>>();
        foreach (var block in method.Blocks)
        {
            var cases = SemanticJumpTables.Targets(block, jumpTables, ids) ?? [];
            successors[block.Id] = [.. SemanticReachability.Successors(block).Concat(cases).Distinct()];
        }

        var landingPads = method.Blocks
            .Where(block => !block.ExceptionSuccessors.IsDefaultOrEmpty)
            .SelectMany(block => block.ExceptionSuccessors)
            .ToHashSet();
        var order = ReversePostorder(method.EntryBlockId, successors);
        var rank = order.Select((id, index) => (id, index)).ToDictionary(item => item.id, item => item.index);
        var predecessors = new Dictionary<int, List<int>>();
        foreach (var (source, targets) in successors)
        {
            if (!rank.ContainsKey(source))
            {
                continue;
            }

            foreach (var target in targets)
            {
                if (!predecessors.TryGetValue(target, out var list))
                {
                    predecessors[target] = list = [];
                }

                list.Add(source);
            }
        }

        // 经典 Havlak 嵌套环扫描：对单个外层单入口强连通分量，剥去其唯一入口头 H 后在子图 C \ {H} 上递归
        // 寻找内部多入口不可约环，彻底解决「外层可约循环嵌套内层不可约循环」无法分裂的缺陷。
        return TrySplitInSubgraph(
            method,
            blocks,
            order,
            rank,
            successors,
            predecessors,
            landingPads,
            allowed: null,
            depth: 0,
            maxPerSplitStatements,
            remainingStatementBudget);
    }

    private static (SemanticMethod Method, int AddedStatements)? TrySplitInSubgraph(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyList<int> order,
        IReadOnlyDictionary<int, int> rank,
        IReadOnlyDictionary<int, IReadOnlyList<int>> successors,
        IReadOnlyDictionary<int, List<int>> predecessors,
        HashSet<int> landingPads,
        HashSet<int>? allowed,
        int depth,
        int maxPerSplitStatements,
        int remainingStatementBudget)
    {
        if (depth > 32)
        {
            return null;
        }

        IReadOnlyList<int> subOrder = allowed is null
            ? order
            : order.Where(allowed.Contains).ToList();
        if (subOrder.Count < 2)
        {
            return null;
        }

        IReadOnlyDictionary<int, IReadOnlyList<int>> subSucc = allowed is null
            ? successors
            : subOrder.ToDictionary(
                id => id,
                id => (IReadOnlyList<int>)successors[id].Where(allowed.Contains).ToList());

        var perSplitCap = Math.Min(maxPerSplitStatements, remainingStatementBudget);
        foreach (var component in StronglyConnectedComponents(subOrder, subSucc))
        {
            if (component.Count < 2)
            {
                continue;
            }

            var entries = component
                .Where(id => id == method.EntryBlockId
                    || predecessors.GetValueOrDefault(id)?.Any(source => !component.Contains(source)) == true)
                .OrderBy(id => rank[id])
                .ToList();
            if (entries.Count == 1)
            {
                // 单入口外层循环：剥去头节点 entries[0]，递归检查内层是否存在嵌套不可约环！
                var innerAllowed = new HashSet<int>(component);
                innerAllowed.Remove(entries[0]);
                if (TrySplitInSubgraph(method, blocks, order, rank, successors, predecessors, landingPads, innerAllowed, depth + 1, maxPerSplitStatements, remainingStatementBudget) is { } nestedSplit)
                {
                    return nestedSplit;
                }

                continue;
            }

            if (entries.Count < 2)
            {
                continue;
            }

            var head = entries[0];
            (int Entry, List<int> Region, List<int> Outside, int Statements)? best = null;
            foreach (var entry in entries.Skip(1))
            {
                if (entry == method.EntryBlockId)
                {
                    continue;
                }

                var region = Region(entry, head, component, subSucc);
                var regionStmts = region.Sum(id => blocks[id].Statements.Length);
                if (region.Any(landingPads.Contains)
                    || region.Any(id => blocks[id].Statements.LastOrDefault() is SemanticStatement.IndirectBranch)
                    || regionStmts > perSplitCap)
                {
                    continue;
                }

                var outside = predecessors[entry].Where(source => !component.Contains(source)).Distinct().ToList();
                // 经跳转表进来的前驱改不了跳转（case 目标按登记取），这个入口不动。
                if (outside.Any(source => blocks[source].Statements.LastOrDefault() is not (SemanticStatement.Branch or SemanticStatement.ConditionalBranch)))
                {
                    continue;
                }

                if (best is null || regionStmts < best.Value.Statements || (regionStmts == best.Value.Statements && rank[entry] < rank[best.Value.Entry]))
                {
                    best = (entry, region, outside, regionStmts);
                }
            }

            if (best is { } chosen)
            {
                return (Duplicate(method, blocks, chosen.Region, chosen.Entry, chosen.Outside), chosen.Statements);
            }
        }

        return null;
    }

    /// <summary>环里从 <paramref name="entry"/> 出发、不经过 <paramref name="head"/> 能走到的块（含 entry）。</summary>
    private static List<int> Region(int entry, int head, IReadOnlySet<int> component, IReadOnlyDictionary<int, IReadOnlyList<int>> successors)
    {
        var region = new List<int>();
        var seen = new HashSet<int> { entry };
        var pending = new Queue<int>();
        pending.Enqueue(entry);
        while (pending.TryDequeue(out var id))
        {
            region.Add(id);
            foreach (var next in successors[id])
            {
                if (next != head && component.Contains(next) && seen.Add(next))
                {
                    pending.Enqueue(next);
                }
            }
        }

        return region;
    }

    private static SemanticMethod Duplicate(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyList<int> region,
        int entry,
        IReadOnlyList<int> outside)
    {
        var nextId = blocks.Keys.Max() + 1;
        var copies = region.ToDictionary(id => id, _ => nextId++);
        var added = region.Select(id => new SemanticBlock(
            copies[id],
            [.. blocks[id].Statements.Select(statement => Retarget(statement, copies))],
            blocks[id].ExceptionSuccessors)).ToList();
        var redirect = new Dictionary<int, int> { [entry] = copies[entry] };
        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        result.CopyMetadataFrom(method);
        foreach (var block in method.Blocks)
        {
            result.AddBlock(outside.Contains(block.Id)
                ? new SemanticBlock(block.Id, block.Statements.SetItem(block.Statements.Length - 1, Retarget(block.Statements[^1], redirect)), block.ExceptionSuccessors)
                : block);
        }

        foreach (var block in added)
        {
            result.AddBlock(block);
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return result;
    }

    private static SemanticStatement Retarget(SemanticStatement statement, IReadOnlyDictionary<int, int> map) =>
        statement switch
        {
            SemanticStatement.Branch branch when map.TryGetValue(branch.TargetBlock, out var target) => branch with { TargetBlock = target },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                TrueBlock = map.GetValueOrDefault(branch.TrueBlock, branch.TrueBlock),
                FalseBlock = map.GetValueOrDefault(branch.FalseBlock, branch.FalseBlock)
            },
            _ => statement
        };

    private static List<int> ReversePostorder(int entry, IReadOnlyDictionary<int, IReadOnlyList<int>> successors)
    {
        var visited = new HashSet<int>();
        var postorder = new List<int>();
        var stack = new Stack<(int Id, int Next)>();
        stack.Push((entry, 0));
        visited.Add(entry);
        while (stack.Count > 0)
        {
            var (id, next) = stack.Pop();
            var targets = successors.GetValueOrDefault(id) ?? [];
            if (next < targets.Count)
            {
                stack.Push((id, next + 1));
                if (successors.ContainsKey(targets[next]) && visited.Add(targets[next]))
                {
                    stack.Push((targets[next], 0));
                }

                continue;
            }

            postorder.Add(id);
        }

        postorder.Reverse();
        return postorder;
    }

    /// <summary>可达块上按普通边（含跳转表 case 边）的强连通分量（Tarjan，迭代）。</summary>
    private static List<HashSet<int>> StronglyConnectedComponents(IReadOnlyList<int> nodes, IReadOnlyDictionary<int, IReadOnlyList<int>> successors)
    {
        var reachable = nodes.ToHashSet();
        var index = new Dictionary<int, int>();
        var low = new Dictionary<int, int>();
        var onStack = new HashSet<int>();
        var stack = new Stack<int>();
        var components = new List<HashSet<int>>();
        var counter = 0;
        foreach (var root in nodes)
        {
            if (index.ContainsKey(root))
            {
                continue;
            }

            var work = new Stack<(int Id, int Next)>();
            work.Push((root, 0));
            index[root] = low[root] = counter++;
            stack.Push(root);
            onStack.Add(root);
            while (work.Count > 0)
            {
                var (id, next) = work.Pop();
                var targets = successors[id].Where(reachable.Contains).ToList();
                if (next < targets.Count)
                {
                    work.Push((id, next + 1));
                    var target = targets[next];
                    if (!index.ContainsKey(target))
                    {
                        index[target] = low[target] = counter++;
                        stack.Push(target);
                        onStack.Add(target);
                        work.Push((target, 0));
                    }
                    else if (onStack.Contains(target))
                    {
                        low[id] = Math.Min(low[id], index[target]);
                    }

                    continue;
                }

                if (work.Count > 0)
                {
                    var parent = work.Peek().Id;
                    low[parent] = Math.Min(low[parent], low[id]);
                }

                if (low[id] == index[id])
                {
                    var component = new HashSet<int>();
                    int member;
                    do
                    {
                        member = stack.Pop();
                        onStack.Remove(member);
                        component.Add(member);
                    }
                    while (member != id);
                    components.Add(component);
                }
            }
        }

        return components;
    }
}
