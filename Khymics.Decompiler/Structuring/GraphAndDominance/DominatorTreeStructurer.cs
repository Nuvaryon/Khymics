using System.Collections.Immutable;
using System.Runtime.CompilerServices;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 可约 CFG 的支配树结构化（Ramsey, "Beyond Relooper", ICFP 2022），区域归约失败后、
/// 摊平成「每块一个标签 + goto」之前的回退。
///
/// 区域归约要求每个分支有后支配汇合点、每个循环有可识别的条件 latch，任何一处不满足就整份失败。
/// 可约图其实总能按支配树嵌套写出来：
/// <list type="bullet">
/// <item>循环头发成 <c>while (true)</c>，回到最内层循环头是 <c>continue</c>，回到外层循环头是
/// <c>goto</c> 到 while 前面的标签（跳过去再进 <c>while (true)</c> 就是外层 continue）；</item>
/// <item>只有一处前向入口的块就地内联进那处转移；</item>
/// <item>前向入口 ≥2 的合流块挂在它的直接支配者后面，带标签、由 goto 进入；直接支配者在某个
/// 不含它的循环里时，挂到被它跳出的最外层循环之后（循环的「出口子」）。</item>
/// </list>
/// 合流块的每个前驱都被它的放置父支配，因而都在放置父的那段代码里：所有 goto 的标签都在
/// goto 所在语句表或外层，C# 作用域天然合法（不会 CS0159）。每块恰好发一次；每段代码都以
/// 显式转移收尾，不会落进下一个标签。
///
/// 几处让产物更接近源码的改进，语义不变：紧跟循环之后的那个出口子用 <c>break</c> 进入（只在最内层
/// 可 break 的结构就是这个循环时），空载荷条件头直接写成 <c>while (cond)</c>；只有一处入口、且整棵
/// 支配子树都终止于 return/throw 的出口子（循环里的提前返回）就地内联，不挪到循环后面；条件块的
/// 一臂必以显式转移收尾，把它放进 if、另一臂接在 if 后面，嵌套不随分支链加深。
///
/// 产物还要经过整串 resugaring，其中几趟会把标签后面那段代码抄进 goto 现场。抄过去的
/// <c>continue</c> / <c>break</c> 指的是现场最内层的循环 / switch，不一定还是原来那个：有 goto
/// 来自别的循环的标签（及其段里再 goto 到的标签），它后面的 continue 写成 goto 循环头；有 goto
/// 来自别的循环或 switch 的标签，它后面的 break 写成 goto 出口（见 <see cref="Sink"/>、
/// <see cref="GrowCross"/>）。
///
/// 只看普通边。可达块带 LSDA 异常边的方法 v1 不处理，交回旧回退。
/// </summary>
internal sealed class DominatorTreeStructurer
{
    private readonly SemanticMethod _method;
    private readonly ControlFlowGraph _graph;
    private readonly EdgeCoverageTracker _coverage;

    private readonly List<int> _rpo = [];
    private readonly Dictionary<int, int> _order = [];
    private readonly Dictionary<int, int> _idom = [];
    private readonly Dictionary<int, List<int>> _domChildren = [];
    private readonly Dictionary<int, int> _pre = [];
    private readonly Dictionary<int, int> _post = [];

    // 自然循环：头 → 节点集；节点 → 最内层循环头；头 → 外层循环头。
    private readonly Dictionary<int, HashSet<int>> _loops = [];
    private readonly Dictionary<int, int> _innermost = [];
    private readonly Dictionary<int, int> _parentLoop = [];

    private readonly HashSet<int> _labelled = [];
    private readonly Dictionary<int, int> _exitOf = [];
    private readonly Dictionary<int, List<int>> _children = [];
    private readonly Dictionary<int, int> _firstExit = [];

    // switch 块 → 紧跟 switch 语句的那个合流子（case 里跳过去就是 break）。
    private readonly Dictionary<int, int> _switchJoin = [];
    private readonly HashSet<int> _joinTargets = [];

    // 发射状态。每轮重置；_crossLoop / _crossBreak 跨轮只增不减。
    private readonly HashSet<int> _emitted = [];
    private readonly List<int> _openLoops = [];
    private readonly HashSet<int> _crossLoop = [];
    private readonly HashSet<int> _crossBreak = [];

    // 有入口不能写成 break 的 switch 合流子：它的所有入口都用 goto（跨轮只增不减）。
    private readonly HashSet<int> _joinNeedsGoto = [];
    private readonly Dictionary<long, int> _openSwitchJoins = [];
    private bool _joinGrew;
    private long _breakable;
    private int _nextSwitch;

    // 异常保护映射：受保护块 → (折叠后处理器块, 异常边) 列表（内层到外层）；纯转发落地点蹦床不单独发射，覆盖其边后计入已覆盖集合。
    private readonly Dictionary<int, List<(int Handler, StructuredControlFlowEdge Edge)>> _exceptionGuards = [];
    private readonly HashSet<int> _exceptionHandlers = [];
    private readonly HashSet<int> _foldedTrampolines = [];
    private readonly Dictionary<int, List<StructuredControlFlowEdge>> _trampolineEdges = [];
    private readonly HashSet<int> _localIds;
    private int _nextSyntheticLocal;
    private readonly int _bucketLimit;

    private DominatorTreeStructurer(
        SemanticMethod method,
        ControlFlowGraph graph,
        EdgeCoverageTracker coverage,
        int localBucket = 0)
    {
        _method = method;
        _graph = graph;
        _coverage = coverage;
        _localIds = SemanticLocalCollector.Collect(method);
        _localIds.UnionWith(method.Locals.Symbols.Keys);
        if (localBucket < SemanticLocalRenumbering.MinBucket)
        {
            _nextSyntheticLocal = StructuredLocalNumbering.NextOuterId(_localIds);
            _bucketLimit = SemanticLocalRenumbering.NestedBase;
        }
        else
        {
            var bucketStart = localBucket * SemanticLocalRenumbering.RangeSize;
            var max = bucketStart;
            foreach (var id in _localIds)
            {
                if (SemanticLocalRenumbering.Bucket(id) == localBucket && id > max)
                {
                    max = id;
                }
            }

            _nextSyntheticLocal = max + 1;
            _bucketLimit = (localBucket + 1) * SemanticLocalRenumbering.RangeSize;
        }
    }

    /// <summary>
    /// 不适用（无效图、不可约、未解析间接分支、带异常边）或自检不过时返回 null，
    /// <paramref name="reason"/> 说明原因；调用方照旧走 <see cref="FallbackStructurer"/>。
    /// </summary>
    public static StructuredStatement.Block? TryBuild(
        SemanticMethod method,
        ControlFlowGraph graph,
        ControlFlowAnalysis analysis,
        EdgeCoverageTracker coverage,
        out string reason,
        int localBucket = 0)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(graph);
        ArgumentNullException.ThrowIfNull(analysis);
        ArgumentNullException.ThrowIfNull(coverage);
        if (Inapplicable(graph, analysis) is { } skip)
        {
            reason = skip;
            return null;
        }

        var structurer = new DominatorTreeStructurer(method, graph, coverage, localBucket);
        if (structurer.Analyze() is { } invalid)
        {
            reason = invalid;
            return null;
        }

        return structurer.Emit(out reason);
    }

    /// <summary>适用前提。不满足的各项（无效图 / 不可约 / 未解析间接分支 / 带异常边）都列出来，便于统计。</summary>
    internal static string? Inapplicable(ControlFlowGraph graph, ControlFlowAnalysis analysis)
    {
        var reasons = new List<string>();
        if (!graph.IsValid)
        {
            reasons.Add("CFG 含错误诊断");
        }

        if (analysis.IsIrreducible)
        {
            reasons.Add("CFG 不可约");
        }

        if (graph.ReachableWithExceptions.Any(id =>
                graph.Nodes[id].Switch is null
                && StructuredStatementFactory.Terminator(graph.Nodes[id].Block)
                    is SemanticStatement.IndirectBranch))
        {
            reasons.Add("未挂 switch 的间接分支");
        }

        if (graph.ReachableWithExceptions.Any(id =>
                graph.Nodes[id].Successors.Any(edge => edge.Kind == StructuredEdgeKind.Exception && edge.Target == graph.EntryBlock)))
        {
            reasons.Add("异常边回指入口");
        }

        return reasons.Count == 0 ? null : string.Join("、", reasons);
    }

    private string? Analyze()
    {
        if (CollectExceptionGuards() is { } ehInvalid)
        {
            return ehInvalid;
        }

        ComputeReversePostOrder();
        FinalizeTrampolines();
        ComputeDominators();
        if (FindLoops() is { } loops)
        {
            return loops;
        }

        Place();
        return null;
    }

    private string? CollectExceptionGuards()
    {
        foreach (var id in _graph.ReachableWithExceptions)
        {
            var node = _graph.Nodes[id];
            List<(int Handler, StructuredControlFlowEdge Edge)>? guards = null;
            List<StructuredControlFlowEdge>? trampolineEdges = null;
            foreach (var edge in node.Successors)
            {
                if (edge.Kind != StructuredEdgeKind.Exception)
                {
                    continue;
                }

                var (handler, chainEdges) = FoldHandler(edge.Target);
                if (handler == id)
                {
                    return $"B{id} 的异常处理器指向自身";
                }

                guards ??= [];
                guards.Add((handler, edge));
                _exceptionHandlers.Add(handler);
                if (chainEdges.Count > 0)
                {
                    trampolineEdges ??= [];
                    trampolineEdges.AddRange(chainEdges);
                }
            }

            if (guards is null)
            {
                continue;
            }

            _exceptionGuards[id] = guards;
            if (trampolineEdges is not null)
            {
                _trampolineEdges[id] = trampolineEdges;
            }
        }

        return null;
    }

    private (int Handler, List<StructuredControlFlowEdge> ChainEdges) FoldHandler(int target)
    {
        var visited = new HashSet<int>();
        var edges = new List<StructuredControlFlowEdge>();
        var current = target;
        while (visited.Add(current))
        {
            if (!_graph.Nodes.TryGetValue(current, out var node)
                || StructuredStatementFactory.Payload(node).Any()
                || node.Successors.Any(edge => edge.Kind == StructuredEdgeKind.Exception)
                || StructuredStatementFactory.Terminator(node.Block) is not SemanticStatement.Branch branch
                || node.Successors.FirstOrDefault(edge => edge.Kind != StructuredEdgeKind.Exception && edge.Target == branch.TargetBlock) is not { } outEdge)
            {
                break;
            }

            edges.Add(outEdge);
            current = branch.TargetBlock;
        }

        return (current, edges);
    }

    private void FinalizeTrampolines()
    {
        if (_trampolineEdges.Count == 0)
        {
            return;
        }

        var inRpo = _rpo.ToHashSet();
        foreach (var chain in _trampolineEdges.Values)
        {
            foreach (var edge in chain)
            {
                if (!inRpo.Contains(edge.Source))
                {
                    _foldedTrampolines.Add(edge.Source);
                }
            }
        }
    }

    private IEnumerable<int> Successors(int block) =>
        _graph.Nodes[block].Successors
            .Where(edge => edge.Kind != StructuredEdgeKind.Exception)
            .Select(edge => edge.Target);

    private IEnumerable<int> AllSuccessors(int block)
    {
        foreach (var target in Successors(block))
        {
            yield return target;
        }

        if (_exceptionGuards.TryGetValue(block, out var guards))
        {
            foreach (var (handler, _) in guards)
            {
                yield return handler;
            }
        }
    }

    private void ComputeReversePostOrder()
    {
        var postOrder = new List<int>();
        var visited = new HashSet<int> { _graph.EntryBlock };
        var stack = new Stack<(int Block, int[] Successors, int Index)>();
        stack.Push((_graph.EntryBlock, AllSuccessors(_graph.EntryBlock).Distinct().ToArray(), 0));
        while (stack.Count > 0)
        {
            var (block, successors, index) = stack.Pop();
            if (index < successors.Length)
            {
                stack.Push((block, successors, index + 1));
                var next = successors[index];
                if (visited.Add(next))
                {
                    stack.Push((next, AllSuccessors(next).Distinct().ToArray(), 0));
                }

                continue;
            }

            postOrder.Add(block);
        }

        for (var index = postOrder.Count - 1; index >= 0; index--)
        {
            _order[postOrder[index]] = _rpo.Count;
            _rpo.Add(postOrder[index]);
        }
    }

    /// <summary>
    /// Cooper–Harvey–Kennedy 迭代支配算法，沿普通边与折叠后异常边共同求支配树：
    /// 异常处理器与异常后汇合点的放置父保证支配全部抛出块与处理器，goto 天然在作用域内。
    /// </summary>
    private void ComputeDominators()
    {
        var predecessors = _rpo.ToDictionary(id => id, _ => new List<int>());
        foreach (var source in _rpo)
        {
            foreach (var target in AllSuccessors(source).Distinct())
            {
                predecessors[target].Add(source);
            }
        }

        var entry = _graph.EntryBlock;
        _idom[entry] = entry;
        bool changed;
        do
        {
            changed = false;
            foreach (var block in _rpo.Skip(1))
            {
                int? next = null;
                foreach (var predecessor in predecessors[block])
                {
                    if (!_idom.ContainsKey(predecessor))
                    {
                        continue;
                    }

                    next = next is { } current ? Intersect(predecessor, current) : predecessor;
                }

                if (next is { } found
                    && (!_idom.TryGetValue(block, out var old) || old != found))
                {
                    _idom[block] = found;
                    changed = true;
                }
            }
        }
        while (changed);

        foreach (var block in _rpo)
        {
            _domChildren[block] = [];
        }

        foreach (var block in _rpo.Skip(1))
        {
            _domChildren[_idom[block]].Add(block);
        }

        // 支配树先序/后序区间：Dominates 查询 O(1)。
        var clock = 0;
        var stack = new Stack<(int Block, int Index)>();
        stack.Push((entry, 0));
        _pre[entry] = clock++;
        while (stack.Count > 0)
        {
            var (block, index) = stack.Pop();
            var children = _domChildren[block];
            if (index < children.Count)
            {
                stack.Push((block, index + 1));
                _pre[children[index]] = clock++;
                stack.Push((children[index], 0));
                continue;
            }

            _post[block] = clock++;
        }
    }

    private int Intersect(int left, int right)
    {
        while (left != right)
        {
            while (_order[left] > _order[right])
            {
                left = _idom[left];
            }

            while (_order[right] > _order[left])
            {
                right = _idom[right];
            }
        }

        return left;
    }

    private bool Dominates(int dominator, int block) =>
        _pre[dominator] <= _pre[block] && _post[block] <= _post[dominator];

    private bool IsBackEdge(int source, int target) => Dominates(target, source);

    /// <summary>
    /// 回边 = 目标支配源；循环体 = 自然循环。可约图上任何逆 RPO 的边都必须是回边，
    /// 自然循环之间要么嵌套要么不相交——不满足就说明前提判错了，交回旧回退。
    /// </summary>
    private string? FindLoops()
    {
        var normalPredecessors = _rpo.ToDictionary(id => id, _ => new List<int>());
        var latches = new Dictionary<int, List<int>>();
        foreach (var source in _rpo)
        {
            if (_exceptionGuards.TryGetValue(source, out var guards))
            {
                foreach (var (handler, _) in guards)
                {
                    if (IsBackEdge(source, handler))
                    {
                        return $"异常边 B{source}→B{handler} 形成不可约回边";
                    }
                }
            }

            foreach (var target in Successors(source).Distinct())
            {
                normalPredecessors[target].Add(source);
                if (!IsBackEdge(source, target))
                {
                    if (_order[target] <= _order[source])
                    {
                        return $"B{source}→B{target} 逆序却不是回边";
                    }

                    continue;
                }

                if (!latches.TryGetValue(target, out var sources))
                {
                    sources = [];
                    latches[target] = sources;
                }

                sources.Add(source);
            }
        }

        foreach (var (header, sources) in latches)
        {
            var nodes = new HashSet<int> { header };
            var pending = new Stack<int>(sources);
            while (pending.TryPop(out var current))
            {
                if (!nodes.Add(current))
                {
                    continue;
                }

                foreach (var predecessor in normalPredecessors[current])
                {
                    pending.Push(predecessor);
                }
            }

            _loops[header] = nodes;
        }

        // 从大到小登记最内层循环：一个循环的所有节点此刻必须同属它的外层循环。
        foreach (var header in _loops.Keys
                     .OrderByDescending(item => _loops[item].Count)
                     .ThenBy(item => _order[item]))
        {
            int? outer = _innermost.TryGetValue(header, out var enclosing) ? enclosing : null;
            foreach (var node in _loops[header])
            {
                int? current = _innermost.TryGetValue(node, out var found) ? found : null;
                if (current != outer)
                {
                    return $"B{header} 的自然循环与外层循环不嵌套";
                }

                _innermost[node] = header;
            }

            if (outer is { } parent)
            {
                _parentLoop[header] = parent;
            }
        }

        return null;
    }

    /// <summary>
    /// 每块的转移位点，顺序与发射时一致：同一目标的多个 case（含挂在 case 上的 default）只算一处，
    /// 条件分支的两臂各算一处（两臂同目标也是两处）。
    /// </summary>
    private static IEnumerable<int> Sites(ControlFlowNode node)
    {
        if (node.Switch is { } table)
        {
            var targets = StructuredStatementFactory.GroupCasesByTarget(table.Cases)
                .Select(group => group.Target)
                .ToList();
            foreach (var target in targets)
            {
                yield return target;
            }

            if (!targets.Contains(table.DefaultBlock))
            {
                yield return table.DefaultBlock;
            }

            yield break;
        }

        switch (StructuredStatementFactory.Terminator(node.Block))
        {
            case SemanticStatement.Branch branch:
                yield return branch.TargetBlock;
                break;
            case SemanticStatement.ConditionalBranch conditional:
                yield return conditional.TrueBlock;
                yield return conditional.FalseBlock;
                break;
        }
    }

    /// <summary>
    /// 合流点、出口子与放置父。放置父 P(t) = idom(t)；若有循环含 idom(t) 而不含 t，
    /// P(t) 取其中最外层那个的头，t 是它的出口子（发在 while 之后）。
    /// </summary>
    private void Place()
    {
        var forward = new Dictionary<int, int>();
        foreach (var source in _rpo)
        {
            foreach (var target in Sites(_graph.Nodes[source]))
            {
                if (!IsBackEdge(source, target))
                {
                    forward[target] = forward.GetValueOrDefault(target) + 1;
                }
            }
        }

        foreach (var handler in _exceptionHandlers)
        {
            forward[handler] = forward.GetValueOrDefault(handler) + 2;
        }

        foreach (var block in _rpo.Skip(1))
        {
            var dominator = _idom[block];
            int? exitOf = null;
            int? loop = _innermost.TryGetValue(dominator, out var innermost) ? innermost : null;
            while (loop is { } header && !_loops[header].Contains(block))
            {
                exitOf = header;
                loop = _parentLoop.TryGetValue(header, out var parent) ? parent : null;
            }

            var merge = forward.GetValueOrDefault(block) >= 2;
            if (!merge && (exitOf is null || IsEarlyExit(dominator, block)))
            {
                // 唯一入口：在那处转移里就地内联。循环体中段的提前 return/throw 也内联，
                // 不挪到循环后面。
                continue;
            }

            _labelled.Add(block);
            var parentBlock = exitOf ?? dominator;
            if (exitOf is { } loopHeader)
            {
                _exitOf[block] = loopHeader;
            }

            if (!_children.TryGetValue(parentBlock, out var children))
            {
                children = [];
                _children[parentBlock] = children;
            }

            children.Add(block);
        }

        foreach (var children in _children.Values)
        {
            children.Sort((left, right) => _order[left].CompareTo(_order[right]));
        }

        // 紧跟 while 之后的出口子用 break 进入：选能直接 break 过去的入口最多的那个，平手取 RPO 靠前。
        // 只在不被别的出口子前向到达的候选里挑——这样它排第一位，其余按 RPO，
        // 所有前向 goto 仍然只往后跳。
        foreach (var (header, children) in _children)
        {
            if (!_loops.ContainsKey(header))
            {
                continue;
            }

            var exits = children
                .Where(child => _exitOf.TryGetValue(child, out var loop) && loop == header)
                .ToList();
            if (exits.Count == 0)
            {
                continue;
            }

            var reached = new HashSet<int>();
            if (exits.Count > 1)
            {
                foreach (var exit in exits)
                {
                    reached.UnionWith(ForwardReach(exit));
                }
            }

            var candidates = exits.Where(exit => !reached.Contains(exit)).ToList();
            var pool = candidates.Count > 0 ? candidates : exits;
            _firstExit[header] = pool
                .OrderByDescending(exit => BreakableEntries(header, exit))
                .ThenBy(exit => _order[exit])
                .First();
        }

        // switch 之后紧跟的是它第一个留在本层的合流子（循环头的出口子发在 while 之后，不算）。
        foreach (var block in _rpo)
        {
            if (_graph.Nodes[block].Switch is not null
                && (_children.GetValueOrDefault(block) ?? [])
                    .FirstOrDefault(child => !_exitOf.TryGetValue(child, out var loop) || loop != block,
                        int.MinValue) is var join and not int.MinValue)
            {
                _switchJoin[block] = join;
                _joinTargets.Add(join);
            }
        }
    }

    /// <summary>从 <paramref name="start"/> 只走前向边能到的块（不含它自己）。</summary>
    private HashSet<int> ForwardReach(int start)
    {
        var seen = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(start);
        while (pending.TryPop(out var block))
        {
            foreach (var target in AllSuccessors(block))
            {
                if (!IsBackEdge(block, target) && seen.Add(target))
                {
                    pending.Push(target);
                }
            }
        }

        return seen;
    }

    private int BreakableEntries(int header, int exit) =>
        _rpo.Count(source =>
            _innermost.TryGetValue(source, out var loop) && loop == header
            && _graph.Nodes[source].Switch is null
            && Sites(_graph.Nodes[source]).Contains(exit));

    /// <summary>
    /// 循环体中段的提前退出：整棵支配子树终止于 return/throw，且不是从最内层循环的头或 latch
    /// 出去的（那是循环条件本身，出口应该写在循环后面）。
    /// </summary>
    private bool IsEarlyExit(int source, int exit)
    {
        var loop = _innermost[source];
        return source != loop
            && !Successors(source).Contains(loop)
            && IsTerminalRegion(exit);
    }

    /// <summary>整棵支配子树的每条普通边都留在子树里：只能以 return/throw 结束（或子树内的循环）。</summary>
    private bool IsTerminalRegion(int root)
    {
        var pending = new Stack<int>();
        pending.Push(root);
        while (pending.TryPop(out var block))
        {
            if (AllSuccessors(block).Any(target => !Dominates(root, target)))
            {
                return false;
            }

            foreach (var child in _domChildren[block])
            {
                pending.Push(child);
            }
        }

        return true;
    }

    /// <summary>
    /// 正在写的一张语句表。表里此前（或外层表里、直到最内层 while 体为止）已有跨位置标签时，
    /// 下游可能把这之后的代码当共享尾巴抄进别处：<see cref="NoContinue"/> 表示可能抄进别的循环，
    /// 这里的 <c>continue</c> 写成 goto 循环头；<see cref="NoBreak"/> 表示可能抄进别的
    /// 循环或 switch，这里的 <c>break</c> 写成 goto 出口。抄到哪里都指同一处。
    /// </summary>
    private sealed class Sink(bool noContinue, bool noBreak)
    {
        public List<StructuredStatement> Items { get; } = [];

        public bool NoContinue { get; set; } = noContinue;

        public bool NoBreak { get; set; } = noBreak;

        /// <summary>嵌在本表某句里的子表（if 臂、case 体）：继承本表此刻的限制。</summary>
        public Sink Nested() => new(NoContinue, NoBreak);

        /// <summary>接在本表后面的一段（if 之后的另一臂）：它里面的跨位置标签同样限制本表其后的代码。</summary>
        public void Append(Sink continuation)
        {
            Items.AddRange(continuation.Items);
            NoContinue |= continuation.NoContinue;
            NoBreak |= continuation.NoBreak;
        }
    }

    private StructuredStatement.Block? Emit(out string reason)
    {
        // 跨位置标签要等整份 goto 的位置都出来才知道；改写成 goto 又会给别的标签添入口，
        // 所以迭代到不动点（集合只增不减）。
        for (var round = 0; round <= _labelled.Count + 1; round++)
        {
            _coverage.Clear();
            _emitted.Clear();
            _openLoops.Clear();
            _breakable = long.MinValue;
            _nextSwitch = 0;
            _openSwitchJoins.Clear();
            _joinGrew = false;
            var root = new Sink(false, false);
            try
            {
                DoTree(_graph.EntryBlock, root);
            }
            catch (StructureFailure failure)
            {
                reason = failure.Message;
                return null;
            }
            catch (InsufficientExecutionStackException)
            {
                reason = "支配树过深";
                return null;
            }

            var built = StructuredStatementFactory.Block(root.Items);
            if (_exceptionGuards.Count > 0)
            {
                built = CoalesceTryScopes(built);
            }

            var body = DropUnusedLabels(built);
            if (!GrowCross(body) && !_joinGrew)
            {
                return Finish(body, out reason);
            }
        }

        reason = "continue/break 防护未收敛";
        return null;
    }

    private StructuredStatement.Block? Finish(StructuredStatement.Block body, out string reason)
    {
        if (_emitted.Count + _foldedTrampolines.Count != _graph.ReachableWithExceptions.Count
            || !_graph.ReachableWithExceptions.All(id => _emitted.Contains(id) || _foldedTrampolines.Contains(id)))
        {
            var missing = _graph.ReachableWithExceptions.Where(id => !_emitted.Contains(id) && !_foldedTrampolines.Contains(id)).Take(8);
            var extra = _emitted.Where(id => !_graph.ReachableWithExceptions.Contains(id)).Take(8);
            reason = $"可达块没有恰好各发一次（emitted={_emitted.Count}, folded={_foldedTrampolines.Count}, reachable={_graph.ReachableWithExceptions.Count}, missing=[{string.Join(',', missing)}], extra=[{string.Join(',', extra)}]）";
            return null;
        }

        if (!_coverage.VerifyReachable(_graph).IsComplete)
        {
            reason = "边覆盖不完整";
            return null;
        }

        if (!ControlFlowStructurer.GotoLabelsAreInScope(body))
        {
            reason = "产物含作用域外的 goto";
            return null;
        }

        reason = "";
        return body;
    }

    /// <summary>
    /// 跨位置标签，分两种：有 goto 来自别的最内层循环（下游把它那段抄过去，段里的 continue
    /// 就指错了循环），或来自别的最内层可 break 结构（段里的 break 指错）。跨位置标签那段里
    /// goto 到的标签也算同一种——那段被抄走时，段里的 goto 跟着到了别处。纯循环头标签
    /// （只有回边 goto）不算：那段以 while 开头、里面跳回自己，没有哪趟会抄它。
    /// 有新增时返回 true，需要重发一轮。
    /// </summary>
    private bool GrowCross(StructuredStatement.Block body)
    {
        var labelScope = new Dictionary<string, (object? Loop, object? Breakable)>(StringComparer.Ordinal);
        var gotos = new List<(string Target, (object? Loop, object? Breakable) Scope)>();
        var regions = new Dictionary<string, HashSet<string>>(StringComparer.Ordinal);

        void WalkList(
            ImmutableArray<StructuredStatement> statements,
            object? loop,
            object? breakable,
            ImmutableList<string> enclosing)
        {
            var active = enclosing;
            foreach (var statement in statements)
            {
                if (statement is StructuredStatement.Label label)
                {
                    labelScope[label.Name] = (loop, breakable);
                    regions[label.Name] = [];
                    active = enclosing.Add(label.Name);
                    continue;
                }

                Walk(statement, loop, breakable, active);
            }
        }

        void Walk(
            StructuredStatement statement,
            object? loop,
            object? breakable,
            ImmutableList<string> enclosing)
        {
            switch (statement)
            {
                case StructuredStatement.Goto jump:
                    gotos.Add((jump.TargetLabel, (loop, breakable)));
                    foreach (var region in enclosing)
                    {
                        regions[region].Add(jump.TargetLabel);
                    }

                    break;
                case StructuredStatement.Block block:
                    WalkList(block.Statements, loop, breakable, enclosing);
                    break;
                case StructuredStatement.If conditional:
                    WalkList(conditional.Then.Statements, loop, breakable, enclosing);
                    if (conditional.Else is { } otherwise)
                    {
                        WalkList(otherwise.Statements, loop, breakable, enclosing);
                    }

                    break;
                case StructuredStatement.While whileLoop:
                    WalkList(whileLoop.Body.Statements, whileLoop, whileLoop, enclosing);
                    break;
                case StructuredStatement.DoWhile doWhileLoop:
                    WalkList(doWhileLoop.Body.Statements, doWhileLoop, doWhileLoop, enclosing);
                    break;
                case StructuredStatement.For forLoop:
                    WalkList(forLoop.Body.Statements, forLoop, forLoop, enclosing);
                    break;
                case StructuredStatement.ForEach forEachLoop:
                    WalkList(forEachLoop.Body.Statements, forEachLoop, forEachLoop, enclosing);
                    break;
                case StructuredStatement.Using scope:
                    WalkList(scope.Body.Statements, loop, breakable, enclosing);
                    break;
                case StructuredStatement.Switch selection:
                    foreach (var item in selection.Cases)
                    {
                        WalkList(item.Body.Statements, loop, selection, enclosing);
                    }

                    WalkList(selection.Default.Statements, loop, selection, enclosing);
                    break;
                case StructuredStatement.Try guarded:
                    foreach (var child in StructuredBlocks.Children(guarded))
                    {
                        WalkList(child.Statements, loop, breakable, enclosing);
                    }

                    break;
            }
        }

        WalkList(body.Statements, null, null, []);

        // continue 只看最内层循环（switch 不截 continue）；break 看最内层循环或 switch。
        var grew = Close(_crossLoop, (own, scope) => !ReferenceEquals(own.Loop, scope.Loop));
        grew |= Close(_crossBreak, (own, scope) => !ReferenceEquals(own.Breakable, scope.Breakable));
        return grew;

        bool Close(
            HashSet<int> cross,
            Func<(object? Loop, object? Breakable), (object? Loop, object? Breakable), bool> differs)
        {
            var added = false;
            var pending = new Queue<string>();
            void Mark(string label)
            {
                if (!int.TryParse(label.AsSpan(1), out var block)
                    || (_loops.ContainsKey(block) && !_labelled.Contains(block)))
                {
                    return;
                }

                added |= cross.Add(block);
                pending.Enqueue(label);
            }

            foreach (var (target, scope) in gotos)
            {
                if (labelScope.TryGetValue(target, out var own) && differs(own, scope))
                {
                    Mark(target);
                }
            }

            foreach (var block in cross)
            {
                pending.Enqueue($"B{block}");
            }

            var visited = new HashSet<string>(StringComparer.Ordinal);
            while (pending.TryDequeue(out var label))
            {
                if (!visited.Add(label) || !regions.TryGetValue(label, out var targets))
                {
                    continue;
                }

                foreach (var target in targets)
                {
                    Mark(target);
                }
            }

            return added;
        }
    }

    /// <summary>构造前提在发射途中被证伪（理论上不会发生）：整份交回旧回退。</summary>
    private sealed class StructureFailure(string message) : Exception(message);

    private static StructureFailure Failure(string message) => new(message);

    private void DoTree(int block, Sink sink)
    {
        RuntimeHelpers.EnsureSufficientExecutionStack();
        if (!_emitted.Add(block))
        {
            throw Failure($"B{block} 被发了两次");
        }

        var node = _graph.Nodes[block];
        if (!_loops.ContainsKey(block))
        {
            NodeWithin(node, sink);
            return;
        }

        if (!_labelled.Contains(block))
        {
            // 外层循环的回边要 goto 到这里；没人用的标签最后统一删掉。
            sink.Items.Add(LabelOf(node));
        }

        var saved = _breakable;
        _openLoops.Add(block);
        _breakable = block;
        var body = new Sink(false, false);
        var condition = NodeWithin(node, body);
        _openLoops.RemoveAt(_openLoops.Count - 1);
        _breakable = saved;

        // 循环体末尾的 continue 就是落出循环体，省掉。
        if (body.Items.Count > 1 && body.Items[^1] is StructuredStatement.Continue)
        {
            body.Items.RemoveAt(body.Items.Count - 1);
        }

        var evidence = StructuredStatementFactory.NodeEvidence(node);
        sink.Items.Add(new StructuredStatement.While(
            condition ?? new SemanticExpression.Constant(
                true,
                new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
                evidence),
            StructuredStatementFactory.Block(body.Items),
            evidence));

        // 出口子：能 break 进入的那个紧跟 while，其余按 RPO。
        var first = _firstExit.TryGetValue(block, out var exit) ? exit : (int?)null;
        if (first is { } breakTarget)
        {
            EmitLabelled(breakTarget, sink);
        }

        foreach (var child in _children.GetValueOrDefault(block) ?? [])
        {
            if (child != first && _exitOf.TryGetValue(child, out var loop) && loop == block)
            {
                EmitLabelled(child, sink);
            }
        }
    }

    /// <summary>
    /// 块的载荷 + 终结转移，随后在同一语句表里按序发它放置在循环体内的合流子。
    /// 循环头若是空载荷的条件块、一臂正好 break 出去，返回另一臂（留在循环里那臂）的条件：
    /// 调用方写成 <c>while (cond)</c>，这条转移不再发出。
    /// </summary>
    private SemanticExpression? NodeWithin(ControlFlowNode node, Sink sink)
    {
        var block = node.Block.Id;
        var payload = StructuredStatementFactory.Payload(node);
        SemanticExpression.Local? materializedSwitchSelector = null;
        SemanticExpression.Local? materializedCondition = null;
        if (_exceptionGuards.TryGetValue(block, out var ehGuards))
        {
            var guardedBody = payload;
            // 若受保护块的终结符条件或 switch 选择子本身可能抛异常（如 if (obj.Prop > 0)），
            // 必须在 try 体内先求值到临时局部，再在 try 外分支，防止异常绕过 catch 处理器。
            if (node.Switch is { } guardedTable && !IsNonThrowingExpression(guardedTable.Selector))
            {
                materializedSwitchSelector = new SemanticExpression.Local(
                    AllocateSyntheticLocalId(),
                    $"__switch_{block}",
                    guardedTable.Selector.Type,
                    guardedTable.Selector.Evidence);
                guardedBody = guardedBody.Add(new StructuredStatement.Semantic(
                    new SemanticStatement.Assign(materializedSwitchSelector, guardedTable.Selector, guardedTable.Selector.Evidence),
                    guardedTable.Selector.Evidence));
            }
            else if (node.Switch is null
                && StructuredStatementFactory.Terminator(node.Block) is SemanticStatement.ConditionalBranch guardedBranch
                && !IsNonThrowingExpression(guardedBranch.Condition))
            {
                materializedCondition = new SemanticExpression.Local(
                    AllocateSyntheticLocalId(),
                    null,
                    guardedBranch.Condition.Type,
                    guardedBranch.Condition.Evidence);
                guardedBody = guardedBody.Add(new StructuredStatement.Semantic(
                    new SemanticStatement.Assign(materializedCondition, guardedBranch.Condition, guardedBranch.Condition.Evidence),
                    guardedBranch.Condition.Evidence));
            }

            var innerBody = StructuredStatementFactory.Block(guardedBody);
            var seenHandlers = new HashSet<int>();
            StructuredStatement? wrapped = null;
            foreach (var (handler, edge) in ehGuards)
            {
                _coverage.Cover(edge);
                if (!seenHandlers.Add(handler))
                {
                    continue;
                }

                var tryBody = wrapped is null
                    ? innerBody
                    : StructuredStatementFactory.Block([wrapped]);
                wrapped = new StructuredStatement.Try(
                    tryBody,
                    StructuredStatementFactory.Block([new StructuredStatement.Goto($"B{handler}", edge.Evidence)]),
                    edge.Evidence);
            }

            if (wrapped is not null)
            {
                sink.Items.Add(wrapped);
            }

            if (_trampolineEdges.TryGetValue(block, out var chainEdges))
            {
                foreach (var chainEdge in chainEdges)
                {
                    _coverage.Cover(chainEdge);
                }
            }
        }
        else
        {
            sink.Items.AddRange(payload);
        }

        SemanticExpression? condition = null;
        if (payload.IsEmpty
            && !_exceptionGuards.ContainsKey(block)
            && _loops.ContainsKey(block)
            && node.Switch is null
            && StructuredStatementFactory.Terminator(node.Block) is SemanticStatement.ConditionalBranch guard
            && guard.TrueBlock != guard.FalseBlock
            && (CanBreakTo(block, guard.FalseBlock, sink) || CanBreakTo(block, guard.TrueBlock, sink)))
        {
            // 头上就判出口：while (stay) { 另一臂 }，条件为假时落到紧跟其后的出口子。
            var exitOnFalse = CanBreakTo(block, guard.FalseBlock, sink);
            condition = exitOnFalse
                ? guard.Condition
                : StructuredStatementFactory.Negate(guard.Condition);
            sink.Append(Translate(
                block,
                exitOnFalse ? guard.TrueBlock : guard.FalseBlock,
                guard.Evidence,
                sink));
            _coverage.Cover(node.Successors);
        }
        else if (materializedSwitchSelector is not null && node.Switch is { } rewrittenTable)
        {
            sink.Items.Add(SwitchOf(block, rewrittenTable with { Selector = materializedSwitchSelector }, sink));
            _coverage.Cover(node.Successors);
        }
        else if (materializedCondition is not null
            && StructuredStatementFactory.Terminator(node.Block) is SemanticStatement.ConditionalBranch rewrittenBranch)
        {
            EmitConditional(block, rewrittenBranch with { Condition = materializedCondition }, sink);
            _coverage.Cover(node.Successors);
        }
        else
        {
            EmitTransfer(node, sink);
        }

        foreach (var child in _children.GetValueOrDefault(block) ?? [])
        {
            if (!_exitOf.TryGetValue(child, out var loop) || loop != block)
            {
                EmitLabelled(child, sink);
            }
        }

        return condition;
    }

    private void EmitLabelled(int block, Sink sink)
    {
        sink.Items.Add(LabelOf(_graph.Nodes[block]));
        sink.NoContinue |= _crossLoop.Contains(block);
        sink.NoBreak |= _crossBreak.Contains(block);

        DoTree(block, sink);
    }

    private void EmitTransfer(ControlFlowNode node, Sink sink)
    {
        var block = node.Block.Id;
        if (node.Switch is { } table)
        {
            sink.Items.Add(SwitchOf(block, table, sink));
            _coverage.Cover(node.Successors);
            return;
        }

        switch (StructuredStatementFactory.Terminator(node.Block))
        {
            case SemanticStatement.Branch branch:
                sink.Append(Translate(block, branch.TargetBlock, branch.Evidence, sink));
                _coverage.Cover(node.Successors);
                return;
            case SemanticStatement.ConditionalBranch conditional:
                EmitConditional(block, conditional, sink);
                _coverage.Cover(node.Successors);
                return;
            case SemanticStatement.Return or SemanticStatement.Throw:
                return;
            case SemanticStatement.IndirectBranch:
                throw Failure($"B{block} 的间接分支目标未解析");
        }

        // 缺终结符：同 FallbackStructurer（void 补 return，否则显式失败）。
        var evidence = StructuredStatementFactory.NodeEvidence(node);
        sink.Items.Add(StructuredStatementFactory.IsVoid(_method.ReturnType)
            ? new StructuredStatement.Semantic(
                new SemanticStatement.Return(null, evidence),
                evidence)
            : StructuredStatementFactory.Failure($"B{block} 缺少显式终结符", evidence));
    }

    /// <summary>
    /// 两臂都只是一条跳转时写成 if/else。否则把一臂放进 if、另一臂接在 if 后面——放进 if 的那臂
    /// 必以显式转移收尾，接在后面与 else 等价，嵌套却不加深。放进 if 的优先是唯一的跳转臂，
    /// 其次是较小的一臂；但臂里（不进循环 / switch）若有 goto 就不放进 if：
    /// <c>if (c) { … goto L; … } 后续; L:</c> 会被下游当成「跳过后续」改写，
    /// 那条改写在 goto 不在臂尾时会让跳转改落到后续里。两臂都不行就写 if/else。
    /// </summary>
    private void EmitConditional(
        int block,
        SemanticStatement.ConditionalBranch conditional,
        Sink sink)
    {
        var whenTrue = Translate(block, conditional.TrueBlock, conditional.Evidence, sink);
        var whenFalse = Translate(block, conditional.FalseBlock, conditional.Evidence, sink);
        var trueJump = IsSingleJump(whenTrue.Items);
        var falseJump = IsSingleJump(whenFalse.Items);
        bool? trueInside = (trueJump, falseJump) switch
        {
            (true, true) => null,
            (true, false) => true,
            (false, true) => false,
            _ => (HasShallowGoto(whenTrue.Items), HasShallowGoto(whenFalse.Items)) switch
            {
                (false, false) => Size(whenTrue.Items) <= Size(whenFalse.Items),
                (false, true) => true,
                (true, false) => false,
                _ => null
            }
        };
        if (trueInside is not { } inside)
        {
            sink.Items.Add(new StructuredStatement.If(
                conditional.Condition,
                StructuredStatementFactory.Block(whenTrue.Items),
                StructuredStatementFactory.Block(whenFalse.Items),
                conditional.Evidence));
            return;
        }

        sink.Items.Add(new StructuredStatement.If(
            inside
                ? conditional.Condition
                : StructuredStatementFactory.Negate(conditional.Condition),
            StructuredStatementFactory.Block(inside ? whenTrue.Items : whenFalse.Items),
            null,
            conditional.Evidence));
        sink.Append(inside ? whenFalse : whenTrue);
    }

    /// <summary>
    /// jump table → switch，每个 case 体里放这条边的翻译。case 里的 break 只用来去紧跟 switch
    /// 的那个合流子，而且只在它的入口全都能写成 break 时（否则留着 goto：一个既有 break 又有
    /// goto 进来的标签会被下游的 case 内联当成「只有 goto 入口」删掉）。
    /// case 体从 switch 自己的 break 看是新的一层：外面的限制管不到它（整个 switch 被抄走时
    /// break 仍指抄过去的 switch）。
    /// </summary>
    private StructuredStatement.Switch SwitchOf(int block, SwitchStructure table, Sink sink)
    {
        var saved = _breakable;
        // switch 截住 break：给它一个不会与块号相撞的身份。
        _breakable = long.MinValue + 1 + _nextSwitch++;
        if (_switchJoin.TryGetValue(block, out var join) && !_joinNeedsGoto.Contains(join))
        {
            _openSwitchJoins[_breakable] = join;
        }

        var arms = new Sink(sink.NoContinue, noBreak: false);
        var cases = ImmutableArray.CreateBuilder<StructuredStatement.SwitchCase>();
        var attachedDefault = false;
        foreach (var (target, items) in StructuredStatementFactory.GroupCasesByTarget(table.Cases))
        {
            var evidence = table.Evidence;
            var matches = ImmutableArray.CreateBuilder<SemanticExpression>(items.Count);
            foreach (var item in items)
            {
                evidence = evidence.Union(item.Evidence).Union(item.Match.Evidence);
                matches.Add(item.Match);
            }

            var includesDefault = table.DefaultBlock == target;
            attachedDefault |= includesDefault;
            cases.Add(new StructuredStatement.SwitchCase(
                matches.ToImmutable(),
                StructuredStatementFactory.Block(Translate(block, target, items[0].Evidence, arms).Items),
                evidence,
                includesDefault));
        }

        var fallback = attachedDefault
            ? StructuredStatementFactory.Block([])
            : StructuredStatementFactory.Block(Translate(block, table.DefaultBlock, table.Evidence, arms).Items);
        _breakable = saved;
        return new StructuredStatement.Switch(
            table.Selector,
            cases.ToImmutable(),
            fallback,
            table.Evidence);
    }

    /// <summary>
    /// 一条普通边的翻译：回到最内层循环头 → continue；回到外层循环头 → goto 它 while 前的标签；
    /// 紧跟当前循环之后的出口子、或紧跟当前 switch 之后的合流子 → break；其余带标签的块 → goto；
    /// 唯一入口的块 → 就地内联。
    /// 位于跨位置标签之后的代码里，continue / break 也写成 goto（见 <see cref="Sink"/>）。
    /// </summary>
    private Sink Translate(int source, int target, EvidenceSet evidence, Sink at)
    {
        var arm = at.Nested();
        if (IsBackEdge(source, target))
        {
            if (!_openLoops.Contains(target))
            {
                throw Failure($"回边 B{source}→B{target} 不在它的循环里");
            }

            arm.Items.Add(_openLoops[^1] == target && !at.NoContinue
                ? new StructuredStatement.Continue(evidence)
                : new StructuredStatement.Goto($"B{target}", evidence));
            return arm;
        }

        if (_labelled.Contains(target))
        {
            var exitBreak = _exitOf.TryGetValue(target, out var loop) && CanBreakTo(loop, target, at);
            var joinBreak = _openSwitchJoins.TryGetValue(_breakable, out var join)
                && join == target
                && !at.NoBreak;
            if (!exitBreak && !joinBreak && _joinTargets.Contains(target))
            {
                // 这个合流子有一处入口写不成 break：下一轮它的入口全用 goto。
                _joinGrew |= _joinNeedsGoto.Add(target);
            }

            arm.Items.Add(exitBreak || joinBreak
                ? new StructuredStatement.Break(evidence)
                : new StructuredStatement.Goto($"B{target}", evidence));
            return arm;
        }

        DoTree(target, arm);
        return arm;
    }

    /// <summary>当前位置能否用 break 到达 <paramref name="target"/>：它紧跟 loop 的 while，且最内层可 break 的结构就是这个 while。</summary>
    private bool CanBreakTo(int loop, int target, Sink at) =>
        _firstExit.TryGetValue(loop, out var first)
        && first == target
        && _breakable == loop
        && _openLoops.Count > 0
        && _openLoops[^1] == loop
        && !at.NoBreak;

    private static bool IsSingleJump(List<StructuredStatement> statements) =>
        statements is [StructuredStatement.Goto or StructuredStatement.Continue or StructuredStatement.Break];

    /// <summary>不进循环 / switch 能看到的 goto。</summary>
    private static bool HasShallowGoto(IEnumerable<StructuredStatement> statements) =>
        statements.Any(statement => statement switch
        {
            StructuredStatement.Goto => true,
            StructuredStatement.Block block => HasShallowGoto(block.Statements),
            StructuredStatement.If conditional =>
                HasShallowGoto(conditional.Then.Statements)
                || (conditional.Else is { } otherwise && HasShallowGoto(otherwise.Statements)),
            StructuredStatement.Using scope => HasShallowGoto(scope.Body.Statements),
            StructuredStatement.Try guarded =>
                StructuredBlocks.Children(guarded).Any(child => HasShallowGoto(child.Statements)),
            _ => false
        });

    private static int Size(IEnumerable<StructuredStatement> statements) =>
        statements.Sum(Size);

    private static int Size(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block => Size(block.Statements),
            StructuredStatement.If conditional =>
                1 + Size(conditional.Then) + (conditional.Else is { } otherwise ? Size(otherwise) : 0),
            StructuredStatement.While loop => 1 + Size(loop.Body),
            StructuredStatement.DoWhile loop => 1 + Size(loop.Body),
            StructuredStatement.For loop => 1 + Size(loop.Body),
            StructuredStatement.ForEach loop => 1 + Size(loop.Body),
            StructuredStatement.Using scope => 1 + Size(scope.Body),
            StructuredStatement.Switch selection =>
                1 + selection.Cases.Sum(item => Size(item.Body)) + Size(selection.Default),
            StructuredStatement.Try guarded => 1 + StructuredBlocks.Children(guarded).Sum(Size),
            StructuredStatement.Label => 0,
            _ => 1
        };

    private static StructuredStatement.Label LabelOf(ControlFlowNode node) =>
        new($"B{node.Block.Id}", StructuredStatementFactory.NodeEvidence(node));

    /// <summary>
    /// 自底向上合并共享同一异常处理器标签 <c>catch { goto B_h; }</c> 的受保护作用域：
    /// <list type="bullet">
    /// <item>若 <c>if</c> / <c>while</c> / <c>switch</c> 内所有可抛语句均指向同一处理器 <c>B_h</c>、条件/选择子本身不抛、且内部标签未被外部 goto 引用，则将 <c>try</c> 外提到整个控制流结构外；</item>
    /// <item>若同一块内相邻语句段由若干同处理器 <c>try</c> 与中间保证不抛且无外部跳入标签的缝隙语句组成，则合并为单个 <c>try</c>。</item>
    /// </list>
    /// </summary>
    private static StructuredStatement.Block CoalesceTryScopes(StructuredStatement.Block body)
    {
        var globalGotoCounts = new Dictionary<string, int>(StringComparer.Ordinal);
        CountGotos(body, globalGotoCounts);
        return CoalesceBlock(body, globalGotoCounts);
    }

    private static void CountGotos(StructuredStatement statement, Dictionary<string, int> counts) =>
        StructuredLabels.CountGotos(statement, counts);

    private static bool LabelsContainedWithin(IEnumerable<StructuredStatement> statements, Dictionary<string, int> globalGotoCounts)
    {
        var defined = new HashSet<string>(StringComparer.Ordinal);
        var internalGotos = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (var stmt in statements)
        {
            CollectLabelsAndGotos(stmt, defined, internalGotos);
        }

        foreach (var label in defined)
        {
            if (globalGotoCounts.GetValueOrDefault(label) != internalGotos.GetValueOrDefault(label))
            {
                return false;
            }
        }

        return true;
    }

    private static void CollectLabelsAndGotos(
        StructuredStatement statement,
        HashSet<string> labels,
        Dictionary<string, int> gotos)
    {
        switch (statement)
        {
            case StructuredStatement.Label label:
                labels.Add(label.Name);
                return;
            case StructuredStatement.Goto jump:
                gotos[jump.TargetLabel] = gotos.GetValueOrDefault(jump.TargetLabel) + 1;
                return;
        }

        foreach (var child in StructuredBlocks.Children(statement))
        {
            foreach (var item in child.Statements)
            {
                CollectLabelsAndGotos(item, labels, gotos);
            }
        }
    }

    private static StructuredStatement.Block CoalesceBlock(
        StructuredStatement.Block block,
        Dictionary<string, int> globalGotoCounts)
    {
        var items = new List<StructuredStatement>(block.Statements.Length);
        foreach (var stmt in block.Statements)
        {
            var rewritten = stmt switch
            {
                StructuredStatement.Block nested => CoalesceBlock(nested, globalGotoCounts),
                StructuredStatement.If conditional => TryLiftTryFromIf(
                    conditional with
                    {
                        Then = CoalesceBlock(conditional.Then, globalGotoCounts),
                        Else = conditional.Else is { } otherwise ? CoalesceBlock(otherwise, globalGotoCounts) : null
                    },
                    globalGotoCounts),
                StructuredStatement.While loop => TryLiftTryFromWhile(
                    loop with { Body = CoalesceBlock(loop.Body, globalGotoCounts) },
                    globalGotoCounts),
                StructuredStatement.DoWhile loop => loop with { Body = CoalesceBlock(loop.Body, globalGotoCounts) },
                StructuredStatement.For loop => loop with { Body = CoalesceBlock(loop.Body, globalGotoCounts) },
                StructuredStatement.ForEach loop => loop with { Body = CoalesceBlock(loop.Body, globalGotoCounts) },
                StructuredStatement.Using scope => scope with { Body = CoalesceBlock(scope.Body, globalGotoCounts) },
                StructuredStatement.Switch selection => TryLiftTryFromSwitch(
                    selection with
                    {
                        Cases = [.. selection.Cases.Select(item => item with { Body = CoalesceBlock(item.Body, globalGotoCounts) })],
                        Default = CoalesceBlock(selection.Default, globalGotoCounts)
                    },
                    globalGotoCounts),
                StructuredStatement.Try guarded => guarded.MapBlocks(b => CoalesceBlock(b, globalGotoCounts)),
                _ => stmt
            };
            items.Add(rewritten);
        }

        // 合并同块内连续共享同一 catch-goto 处理器的受保护段。
        var merged = new List<StructuredStatement>(items.Count);
        var i = 0;
        while (i < items.Count)
        {
            if (!TryGetLandingPadTarget(items[i], out var target, out var evidence))
            {
                merged.Add(items[i]);
                i++;
                continue;
            }

            var lastMatch = i;
            var mergedEvidence = evidence;
            for (var j = i + 1; j < items.Count; j++)
            {
                if (TryGetLandingPadTarget(items[j], out var nextTarget, out var nextEv))
                {
                    if (nextTarget != target)
                    {
                        break;
                    }

                    lastMatch = j;
                    mergedEvidence = mergedEvidence.Union(nextEv);
                    continue;
                }

                if (!IsGuaranteedNonThrowing(items[j]))
                {
                    break;
                }
            }

            // 确认合并段内若有标签，绝不被段外 goto 跳入（否则缩回之前的合法位置）。
            while (lastMatch > i)
            {
                if (LabelsContainedWithin(items.GetRange(i, lastMatch - i + 1), globalGotoCounts))
                {
                    break;
                }

                lastMatch--;
                while (lastMatch > i && !TryGetLandingPadTarget(items[lastMatch], out _, out _))
                {
                    lastMatch--;
                }
            }

            if (lastMatch == i)
            {
                merged.Add(items[i]);
                i++;
                continue;
            }

            var combinedBody = new List<StructuredStatement>();
            for (var k = i; k <= lastMatch; k++)
            {
                if (items[k] is StructuredStatement.Try sameTry && TryGetLandingPadTarget(sameTry, out var t, out _) && t == target)
                {
                    combinedBody.AddRange(sameTry.Body.Statements);
                }
                else
                {
                    combinedBody.Add(items[k]);
                }
            }

            merged.Add(new StructuredStatement.Try(
                CoalesceBlock(StructuredStatementFactory.Block(combinedBody), globalGotoCounts),
                StructuredStatementFactory.Block([new StructuredStatement.Goto(target, mergedEvidence)]),
                mergedEvidence));
            i = lastMatch + 1;
        }

        return StructuredStatementFactory.Block(merged);
    }

    private static StructuredStatement TryLiftTryFromIf(
        StructuredStatement.If conditional,
        Dictionary<string, int> globalGotoCounts)
    {
        if (!IsNonThrowingExpression(conditional.Condition)
            || !LabelsContainedWithin([conditional], globalGotoCounts))
        {
            return conditional;
        }

        string? sharedTarget = null;
        var ev = conditional.Evidence;
        if (!CollectSingleHandler(conditional.Then.Statements, ref sharedTarget, ref ev)
            || (conditional.Else is { } otherwise && !CollectSingleHandler(otherwise.Statements, ref sharedTarget, ref ev))
            || sharedTarget is null)
        {
            return conditional;
        }

        var unwrapped = conditional with
        {
            Then = UnwrapHandler(conditional.Then, sharedTarget),
            Else = conditional.Else is { } alt ? UnwrapHandler(alt, sharedTarget) : null
        };
        return new StructuredStatement.Try(
            StructuredStatementFactory.Block([unwrapped]),
            StructuredStatementFactory.Block([new StructuredStatement.Goto(sharedTarget, ev)]),
            ev);
    }

    private static StructuredStatement TryLiftTryFromWhile(
        StructuredStatement.While loop,
        Dictionary<string, int> globalGotoCounts)
    {
        if (!IsNonThrowingExpression(loop.Condition)
            || !LabelsContainedWithin([loop], globalGotoCounts))
        {
            return loop;
        }

        string? sharedTarget = null;
        var ev = loop.Evidence;
        if (!CollectSingleHandler(loop.Body.Statements, ref sharedTarget, ref ev)
            || sharedTarget is null)
        {
            return loop;
        }

        var unwrapped = loop with { Body = UnwrapHandler(loop.Body, sharedTarget) };
        return new StructuredStatement.Try(
            StructuredStatementFactory.Block([unwrapped]),
            StructuredStatementFactory.Block([new StructuredStatement.Goto(sharedTarget, ev)]),
            ev);
    }

    private static StructuredStatement TryLiftTryFromSwitch(
        StructuredStatement.Switch selection,
        Dictionary<string, int> globalGotoCounts)
    {
        if (!IsNonThrowingExpression(selection.Selector)
            || !LabelsContainedWithin([selection], globalGotoCounts))
        {
            return selection;
        }

        string? sharedTarget = null;
        var ev = selection.Evidence;
        foreach (var item in selection.Cases)
        {
            if (!CollectSingleHandler(item.Body.Statements, ref sharedTarget, ref ev))
            {
                return selection;
            }
        }

        if (!CollectSingleHandler(selection.Default.Statements, ref sharedTarget, ref ev)
            || sharedTarget is null)
        {
            return selection;
        }

        var unwrapped = selection with
        {
            Cases = [.. selection.Cases.Select(item => item with { Body = UnwrapHandler(item.Body, sharedTarget) })],
            Default = UnwrapHandler(selection.Default, sharedTarget)
        };
        return new StructuredStatement.Try(
            StructuredStatementFactory.Block([unwrapped]),
            StructuredStatementFactory.Block([new StructuredStatement.Goto(sharedTarget, ev)]),
            ev);
    }

    private static bool CollectSingleHandler(
        ImmutableArray<StructuredStatement> statements,
        ref string? sharedTarget,
        ref EvidenceSet evidence)
    {
        foreach (var stmt in statements)
        {
            if (TryGetLandingPadTarget(stmt, out var target, out var ev))
            {
                if (sharedTarget is not null && sharedTarget != target)
                {
                    return false;
                }

                sharedTarget = target;
                evidence = evidence.Union(ev);
                continue;
            }

            if (!IsGuaranteedNonThrowing(stmt))
            {
                return false;
            }
        }

        return true;
    }

    private static StructuredStatement.Block UnwrapHandler(StructuredStatement.Block block, string target)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var stmt in block.Statements)
        {
            if (stmt is StructuredStatement.Try guarded && TryGetLandingPadTarget(guarded, out var t, out _) && t == target)
            {
                output.AddRange(guarded.Body.Statements);
            }
            else
            {
                output.Add(stmt);
            }
        }

        return StructuredStatementFactory.Block(output);
    }

    private static bool TryGetLandingPadTarget(StructuredStatement statement, out string target, out EvidenceSet evidence)
    {
        if (statement is StructuredStatement.Try
            {
                IsFinally: false,
                Exception: null,
                CatchType: null,
                Finally: null,
                Catches.IsDefaultOrEmpty: true,
                Handler.Statements: [StructuredStatement.Goto jump]
            } guarded)
        {
            target = jump.TargetLabel;
            evidence = guarded.Evidence;
            return true;
        }

        target = string.Empty;
        evidence = EvidenceSet.Empty;
        return false;
    }

    private static bool IsGuaranteedNonThrowing(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Label or StructuredStatement.Goto or StructuredStatement.Break or StructuredStatement.Continue => true,
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var val } } =>
                IsNonThrowingExpression(val),
            StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: var rv } } =>
                rv is null || IsNonThrowingExpression(rv),
            StructuredStatement.Block block => block.Statements.All(IsGuaranteedNonThrowing),
            StructuredStatement.If conditional =>
                IsNonThrowingExpression(conditional.Condition)
                && conditional.Then.Statements.All(IsGuaranteedNonThrowing)
                && (conditional.Else is null || conditional.Else.Statements.All(IsGuaranteedNonThrowing)),
            _ => false
        };

    private int AllocateSyntheticLocalId()
    {
        while (_localIds.Contains(_nextSyntheticLocal) && _nextSyntheticLocal < _bucketLimit)
        {
            _nextSyntheticLocal++;
        }

        var id = _nextSyntheticLocal < _bucketLimit
            ? _nextSyntheticLocal++
            : StructuredLocalNumbering.NextOuterId(_localIds);
        _localIds.Add(id);
        return id;
    }

    private static bool IsNonThrowingExpression(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(node => node switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Local local => local.Type is not TypeConstraint.ManagedByRef,
            SemanticExpression.Parameter param => param.Type is not TypeConstraint.ManagedByRef,
            // 仅已知源与目标均为基元数值/枚举的转换绝不抛异常；从 object/Unknown 拆箱或强转可能抛 InvalidCastException / NullReferenceException。
            SemanticExpression.Unary { Operator: "cast", Type: TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum, Operand.Type: TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum } => true,
            SemanticExpression.Unary unary when !SemanticAliasing.IsMutatingUnary(unary)
                && unary.Operator is not ("*" or "cast" or "unbox" or "unbox_any" or "checked_cast" or "box" or "deref") => true,
            SemanticExpression.Binary { Operator: not ("/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un") } => true,
            SemanticExpression.Binary { Operator: "/" or "%" or "div" or "rem", Type: TypeConstraint.Float, Left.Type: not TypeConstraint.Integer, Right.Type: not TypeConstraint.Integer } => true,
            _ => false
        });

    internal static StructuredStatement.Block DropUnusedLabels(StructuredStatement.Block body)
    {
        var targets = new HashSet<string>(StringComparer.Ordinal);
        CollectGotoTargets(body, targets);
        return Without(body, targets);
    }

    private static void CollectGotoTargets(StructuredStatement statement, HashSet<string> targets)
    {
        var counts = new Dictionary<string, int>(StringComparer.Ordinal);
        StructuredLabels.CountGotos(statement, counts);
        targets.UnionWith(counts.Keys);
    }

    private static StructuredStatement.Block Without(
        StructuredStatement.Block block,
        IReadOnlySet<string> targets) =>
        StructuredStatementFactory.Block(block.Statements
            .Where(statement => statement is not StructuredStatement.Label label
                || targets.Contains(label.Name))
            .Select(statement => Without(statement, targets)));

    private static StructuredStatement Without(
        StructuredStatement statement,
        IReadOnlySet<string> targets) =>
        statement switch
        {
            StructuredStatement.Block block => Without(block, targets),
            StructuredStatement.If conditional => conditional with
            {
                Then = Without(conditional.Then, targets),
                Else = conditional.Else is { } otherwise ? Without(otherwise, targets) : null
            },
            StructuredStatement.While loop => loop with { Body = Without(loop.Body, targets) },
            StructuredStatement.DoWhile loop => loop with { Body = Without(loop.Body, targets) },
            StructuredStatement.For loop => loop with { Body = Without(loop.Body, targets) },
            StructuredStatement.ForEach loop => loop with { Body = Without(loop.Body, targets) },
            StructuredStatement.Using scope => scope with { Body = Without(scope.Body, targets) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = Without(item.Body, targets) })],
                Default = Without(selection.Default, targets)
            },
            StructuredStatement.Try guarded => guarded.MapBlocks(b => Without(b, targets)),
            _ => statement
        };
}
