using System.Collections.Immutable;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 单入口单出口区域（SESE）。
///
/// 结构化归约的每条规则本质上都在找 SESE：<c>if</c> 的两臂到汇合点、<c>switch</c> 的
/// 各 case 到汇合点、<c>try</c> 的受保护段到续流。判据是支配关系，与目标平台和
/// Unity 版本都无关——它只依赖 CFG 本身。
///
/// 一个区域 <c>(entry, exit)</c> 成立的条件：
/// 1. 成员是「被 <c>entry</c> 支配、且被 <c>exit</c> 后支配」的块，<c>exit</c> 自己不算；
/// 2. 除 <c>entry</c> 外，成员的入边只能来自区域内——否则外面的转移要跳进区域中间，
///    写成 C# 就是跳进语句块，编不过；
/// 3. 成员的出边只能落在区域内或 <c>exit</c> 上，否则区域有第二个出口。
///
/// 异常边单独处理：受保护块指向落地点的边可以离开区域（<c>try</c> 就是这么表达的），
/// 由调用方给出允许的落地点集合。
/// </summary>
internal static class SeseRegion
{
    /// <summary>
    /// 求 <c>(entry, exit)</c> 之间的 SESE 区域；不成立时返回 <c>null</c>。
    /// </summary>
    /// <param name="allowed">当前归约区域，成员必须落在里面。</param>
    /// <param name="exemptExceptionTargets">
    /// 允许被异常边指向的区域外块（<c>try</c> 的落地点与处理器）。传空集就表示
    /// 区域内不许有任何离开区域的异常边。
    /// </param>
    public static ImmutableHashSet<int>? TryFind(
        ControlFlowGraph graph,
        ControlFlowAnalysis analysis,
        int entry,
        int exit,
        ImmutableHashSet<int> allowed,
        IReadOnlySet<int>? exemptExceptionTargets = null)
    {
        ArgumentNullException.ThrowIfNull(graph);
        ArgumentNullException.ThrowIfNull(analysis);
        if (entry == exit
            || !allowed.Contains(entry)
            || !graph.Nodes.ContainsKey(entry)
            || !graph.Nodes.ContainsKey(exit))
        {
            return null;
        }

        var members = Members(graph, analysis, entry, exit, allowed);
        if (members is null || !members.Contains(entry))
        {
            return null;
        }

        var exempt = exemptExceptionTargets ?? (IReadOnlySet<int>)ImmutableHashSet<int>.Empty;
        foreach (var id in members)
        {
            var node = graph.Nodes[id];
            // 死块指进来的边不算跳进区域：它正常和异常两条路都到不了，一句都不会执行。
            var incoming = node.Predecessors
                .Where(edge => graph.ReachableWithExceptions.Contains(edge.Source))
                .ToList();
            if (id != entry
                && (incoming.Count == 0 || !incoming.All(edge => members.Contains(edge.Source))))
            {
                return null;
            }

            foreach (var edge in node.Successors)
            {
                if (members.Contains(edge.Target) || edge.Target == exit)
                {
                    continue;
                }

                // 离开区域的异常边只能指向登记过的落地点/处理器。
                if (edge.Kind == StructuredEdgeKind.Exception
                    && exempt.Contains(edge.Target))
                {
                    continue;
                }

                return null;
            }
        }

        return members;
    }

    /// <summary>
    /// 被 <c>entry</c> 支配、且被 <c>exit</c> 后支配的块。<c>exit</c> 自己排除在外：
    /// 它是区域之后的第一块，由外层继续发出。
    /// </summary>
    private static ImmutableHashSet<int>? Members(
        ControlFlowGraph graph,
        ControlFlowAnalysis analysis,
        int entry,
        int exit,
        ImmutableHashSet<int> allowed)
    {
        // exit 后支配 entry：区域里的正常路径最终都汇到 exit，它才是唯一出口。
        if (!analysis.PostDominators.TryGetValue(entry, out var entryPostDominators)
            || !entryPostDominators.Contains(exit))
        {
            return null;
        }

        // 成员取「从 entry 沿正常边走得到、且不穿过 exit」的块。
        //
        // 不要求 entry 支配 exit：`if (c) { try { … } catch { … } } return;` 里
        // return 块既是 try 段的续流，也是 if 不成立时直接落到的地方，谁都不支配它，
        // 但 try 段本身仍是规规矩矩的单入口单出口。是不是真的单入口单出口，
        // 由调用处的入边/出边检查判定，不靠支配关系代劳。
        var members = ImmutableHashSet.CreateBuilder<int>();
        var pending = new Queue<int>();
        pending.Enqueue(entry);
        while (pending.TryDequeue(out var current))
        {
            if (current == exit || !allowed.Contains(current) || !members.Add(current))
            {
                continue;
            }

            if (graph.Nodes.TryGetValue(current, out var node))
            {
                foreach (var edge in node.NormalSuccessors)
                {
                    pending.Enqueue(edge.Target);
                }
            }
        }

        return members.Count == 0 ? null : members.ToImmutable();
    }
}
