using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Structuring;

internal sealed record FallbackBuild(
    StructuredStatement.Block Body,
    StructuringFallback Kind);

internal sealed class FallbackStructurer
{
    /// <summary>
    /// 往后找合法段尾的步数上限。封闭性要逐块复查，不设限的话大方法上是平方级开销；
    /// 一个源码级 try 不会横跨这么多块，够用。
    /// </summary>
    private const int MaximumRunLookahead = 256;

    private readonly SemanticMethod _method;
    private readonly ControlFlowGraph _graph;
    private readonly EdgeCoverageTracker _coverage;
    private readonly HashSet<int> _localIds;
    private int _nextSyntheticLocal = int.MinValue;

    public FallbackStructurer(
        SemanticMethod method,
        ControlFlowGraph graph,
        EdgeCoverageTracker coverage)
    {
        _method = method;
        _graph = graph;
        _coverage = coverage;
        _localIds = SemanticLocalCollector.Collect(method);
    }

    /// <summary>
    /// 每块一个标签的 goto 形态：带 jump table 的块由 <see cref="AppendTransfer"/> 发成一条 <c>switch</c>，每个 case 里是 <c>goto B…</c>。
    /// 目标未解析的间接分支在结构化入口已经换成 throw（<see cref="TerminatorNormalization"/>），这里不再有去向不明的边。
    /// 只有 CFG 本身坏了（入口不存在、跳到不存在的块）才没法发，整个方法体写成一句显式失败，错误诊断照报。
    /// </summary>
    public FallbackBuild Build() =>
        _graph.IsValid
            ? new FallbackBuild(BuildGoto(), StructuringFallback.Goto)
            : new FallbackBuild(
                StructuredStatementFactory.Block([
                    StructuredStatementFactory.Failure(
                        "控制流图无效：" + string.Join("；", _graph.Diagnostics.Where(item => item.Severity == DiagnosticSeverity.Error).Select(item => item.Code)),
                        EvidenceSet.Empty)
                ]),
                StructuringFallback.Goto);

    /// <summary>能并进同一个 <c>try</c> 的一段连续块。</summary>
    private sealed record GuardedRun(
        int Length,
        int Handler,
        ImmutableArray<StructuredControlFlowEdge> Guards,
        EvidenceSet Evidence);

    private StructuredStatement.Block BuildGoto()
    {
        var statements = new List<StructuredStatement>();
        var layout = Layout(_method, _graph);
        var predecessors = Predecessors();
        var handlers = HandlerBlocks();
        var index = 0;
        while (index < layout.Count)
        {
            statements.Add(LabelOf(layout[index]));
            if (TakeGuardedRun(layout, predecessors, handlers, index) is not { } run)
            {
                statements.AddRange(BodyOf(layout[index]));
                index++;
                continue;
            }

            // 第一个块的标签留在 try 外面，其余块的标签进 try：C# 不许从 try 外面 goto 进来，
            // 所以只有"入口全在段内"的块才允许并进去，这一条由 TakeGuardedRun 把住。
            var body = new List<StructuredStatement>();
            for (var offset = 0; offset < run.Length; offset++)
            {
                var node = layout[index + offset];
                if (offset > 0)
                {
                    body.Add(LabelOf(node));
                }

                body.AddRange(BodyOf(node));
            }

            statements.Add(new StructuredStatement.Try(
                StructuredStatementFactory.Block(body),
                StructuredStatementFactory.Block([
                    new StructuredStatement.Goto($"B{run.Handler}", run.Evidence)
                ]),
                run.Evidence));
            foreach (var guard in run.Guards)
            {
                _coverage.Cover(guard);
            }

            index += run.Length;
        }

        return StructuredStatementFactory.Block(statements);
    }

    private static StructuredStatement.Label LabelOf(ControlFlowNode node) =>
        new($"B{node.Block.Id}", StructuredStatementFactory.NodeEvidence(node));

    private List<StructuredStatement> BodyOf(ControlFlowNode node)
    {
        var body = new List<StructuredStatement>(
            StructuredStatementFactory.Payload(node));
        AppendTransfer(
            node,
            body,
            (target, evidence) => new StructuredStatement.Goto($"B{target}", evidence));
        return body;
    }

    /// <summary>
    /// 从 <paramref name="start"/> 起，往后收拢能并进同一个 <c>try</c> 的块。
    ///
    /// 源码里的一个 <c>try</c> 会被编译成一串调用点区间：能抛的指令逐段登记，中间夹着"证明
    /// 不会抛"因而没有登记的缝隙。逐块各发一个 <c>try</c> 就把一个 try 拆成了几十个，所以这里
    /// 把落地点折叠到同一处理器的相邻块收成一段，缝隙块一并吸收——它们不会抛，套进 try 不改变
    /// 行为，而在源码里它们本来就在 try 内。
    ///
    /// 三条底线：段尾必须停在受保护块上，不把 try 之后的代码卷进来；处理器与蹦床块自身绝不
    /// 吸收，否则处理器会落进它自己保护的范围；除首块外每个块的入口必须全在段内，否则外面的
    /// <c>goto</c> 就得跳进 try，那是编不过的。
    /// </summary>
    private GuardedRun? TakeGuardedRun(
        IReadOnlyList<ControlFlowNode> layout,
        IReadOnlyDictionary<int, HashSet<int>> predecessors,
        HashSet<int> handlers,
        int start)
    {
        if (ExceptionEdge(layout[start]) is not { } first)
        {
            return null;
        }

        var handler = FoldHandler(first.Target);
        var guards = ImmutableArray.CreateBuilder<StructuredControlFlowEdge>();
        guards.Add(first);
        var evidence = first.Evidence;

        // 只有一个受保护块时就是原先"逐块一个 try"的形状，段长为 1；往后每找到一个更长的
        // 合法段就替换掉它。
        var best = new GuardedRun(1, handler, guards.ToImmutable(), evidence);
        var window = new HashSet<int> { layout[start].Block.Id };
        var limit = Math.Min(layout.Count - start, MaximumRunLookahead);
        for (var offset = 1; offset < limit; offset++)
        {
            var candidate = layout[start + offset];
            var guard = ExceptionEdge(candidate);

            // 处理器与落地点绝不吸收，否则处理器会落进它自己保护的范围；受保护给别的处理器的
            // 块也不能并进来，那是另一个 try。
            if (handlers.Contains(candidate.Block.Id)
                || (guard is not null && FoldHandler(guard.Target) != handler))
            {
                break;
            }

            window.Add(candidate.Block.Id);
            if (guard is null)
            {
                // 缝隙块：仅当块内所有语句确定不会抛出异常时才允许吸收进 try；
                // 含 throw / 调用 / 访存 / 除法 / 转型等可抛语句的无保护块绝不能被吸进无关 try，否则未捕获异常会被错捕。
                if (!IsProvablyNonThrowingBlock(candidate))
                {
                    break;
                }

                continue;
            }

            guards.Add(guard);
            evidence = evidence.Union(guard.Evidence);

            // 段尾必须停在受保护块上，且段内除首块外每个块的入口都要在段内——否则外面的
            // goto 就得跳进 try，那是编不过的。窗口越长内部入口越多，所以不能一见违规就停：
            // 接着往后找，取最后一个两条同时成立的位置。
            if (Closed(predecessors, window, layout, start, offset))
            {
                best = new GuardedRun(
                    offset + 1,
                    handler,
                    guards.ToImmutable(),
                    evidence);
            }
        }

        return best;
    }

    /// <summary>
    /// 把落地点沿"纯转发块"折叠到真正的处理器。
    ///
    /// 编译器给每个 <c>invoke</c> 各发一个落地点，内容往往只有一条跳往公共处理器的分支。
    /// 不折叠，同一个源码级 <c>try</c> 的各块就会指向各不相同的落地点，永远合不成一段。
    /// 只跟"没有语句、终结符是无条件跳转、自己不受保护"的块，遇到别的立刻停。
    /// </summary>
    private int FoldHandler(int handler)
    {
        var visited = new HashSet<int>();
        var current = handler;
        while (visited.Add(current))
        {
            if (!_graph.Nodes.TryGetValue(current, out var node)
                || StructuredStatementFactory.Payload(node).Any()
                || ExceptionEdge(node) is not null
                || StructuredStatementFactory.Terminator(node.Block)
                    is not SemanticStatement.Branch branch)
            {
                break;
            }

            current = branch.TargetBlock;
        }

        return current;
    }

    /// <summary>落地点与它们折叠后的处理器。这些块不能被吸收进受保护段。</summary>
    private HashSet<int> HandlerBlocks()
    {
        var result = new HashSet<int>();
        foreach (var edge in _graph.Nodes.Values
                     .SelectMany(node => node.Successors)
                     .Where(edge => edge.Kind == StructuredEdgeKind.Exception))
        {
            result.Add(edge.Target);
            result.Add(FoldHandler(edge.Target));
        }

        return result;
    }

    /// <summary>
    /// 段内除首块外，每个块的入口是否都来自段内。异常边也算入口：别的块的处理器若指向段内，
    /// 那条 <c>goto</c> 同样得跳进 try。首块不查——它的标签留在 try 外面。
    /// </summary>
    private static bool Closed(
        IReadOnlyDictionary<int, HashSet<int>> predecessors,
        HashSet<int> window,
        IReadOnlyList<ControlFlowNode> layout,
        int start,
        int offset)
    {
        for (var index = start + 1; index <= start + offset; index++)
        {
            if (!predecessors.TryGetValue(layout[index].Block.Id, out var sources)
                || sources.Count == 0
                || !sources.All(window.Contains))
            {
                return false;
            }
        }

        return true;
    }

    private Dictionary<int, HashSet<int>> Predecessors()
    {
        var result = new Dictionary<int, HashSet<int>>();
        foreach (var edge in _graph.Nodes.Values.SelectMany(node => node.Successors))
        {
            if (!result.TryGetValue(edge.Target, out var sources))
            {
                sources = [];
                result[edge.Target] = sources;
            }

            sources.Add(edge.Source);
        }

        return result;
    }

    /// <summary>
    /// 取本块唯一的异常后继。块粒度已按 LSDA 调用点区间切开，正常情况下至多一条；
    /// 万一出现多条，说明区间切分与预期不符，宁可一条都不发，让覆盖校验如实报缺。
    /// </summary>
    private static StructuredControlFlowEdge? ExceptionEdge(ControlFlowNode node)
    {
        StructuredControlFlowEdge? single = null;
        foreach (var edge in node.Successors)
        {
            if (edge.Kind != StructuredEdgeKind.Exception)
            {
                continue;
            }

            if (single is not null)
            {
                return null;
            }

            single = edge;
        }

        return single;
    }

    private void AppendTransfer(
        ControlFlowNode node,
        ICollection<StructuredStatement> statements,
        Func<int, EvidenceSet, StructuredStatement> transfer)
    {
        if (node.Switch is { } jumpTable)
        {
            var selector = MaterializeSelector(node, jumpTable, statements);
            statements.Add(StructuredStatementFactory.SwitchTransfer(
                jumpTable,
                transfer,
                selector));
            _coverage.Cover(node.Successors);
            return;
        }

        var terminal = StructuredStatementFactory.Terminator(node.Block);
        if (terminal is SemanticStatement.Branch branch)
        {
            statements.Add(transfer(branch.TargetBlock, branch.Evidence));
            _coverage.Cover(node.Successors);
            return;
        }

        if (terminal is SemanticStatement.ConditionalBranch conditional)
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FALLBACK") == "1")
            {
                Console.Error.WriteLine(
                    $"[fallback-transfer] B{node.Block.Id}"
                    + $" cond={conditional.Condition.GetType().Name}"
                    + $" true=B{conditional.TrueBlock} false=B{conditional.FalseBlock}");
            }

            statements.Add(new StructuredStatement.If(
                conditional.Condition,
                StructuredStatementFactory.Block([
                    transfer(conditional.TrueBlock, conditional.Evidence)
                ]),
                StructuredStatementFactory.Block([
                    transfer(conditional.FalseBlock, conditional.Evidence)
                ]),
                conditional.Evidence));

            _coverage.Cover(node.Successors);
            return;
        }

        if (terminal is SemanticStatement.Return or SemanticStatement.Throw)
        {
            return;
        }

        var evidence = StructuredStatementFactory.NodeEvidence(node);
        if (terminal is SemanticStatement.IndirectBranch indirect)
        {
            statements.Add(StructuredStatementFactory.Failure(
                $"B{node.Block.Id} 的间接分支目标未解析",
                evidence.Union(indirect.Target.Evidence)));
            return;
        }

        statements.Add(StructuredStatementFactory.IsVoid(_method.ReturnType)
            ? new StructuredStatement.Semantic(
                new SemanticStatement.Return(null, evidence),
                evidence)
            : StructuredStatementFactory.Failure(
                $"B{node.Block.Id} 缺少显式终结符",
                evidence));
    }

    private SemanticExpression.Local MaterializeSelector(
        ControlFlowNode node,
        SwitchStructure jumpTable,
        ICollection<StructuredStatement> statements)
    {
        while (_localIds.Contains(_nextSyntheticLocal))
        {
            _nextSyntheticLocal++;
        }

        var id = _nextSyntheticLocal++;
        _localIds.Add(id);
        var evidence = jumpTable.Evidence.Union(jumpTable.Selector.Evidence);
        var local = new SemanticExpression.Local(
            id,
            $"__switch_{node.Block.Id}",
            jumpTable.Selector.Type,
            evidence);
        var assign = new SemanticStatement.Assign(local, jumpTable.Selector, evidence);
        statements.Add(new StructuredStatement.Semantic(assign, evidence));
        return local;
    }

    /// <summary>
    /// 按控制流线性化，不按块号。Goto 形态里每个块都有标签、每次转移都是显式 <c>goto</c>，
    /// 所以顺序不改变语义，只影响两件事：读起来顺不顺，以及一段受保护区间能不能连成一片。
    ///
    /// 块号顺序会把 φ 边块这类合成块（号都在真块之后）全甩到末尾，控制流上首尾相接的一串块
    /// 因此被隔开；中间那些块的入口来自远处，就不能并进同一个 <c>try</c>。
    ///
    /// 异常边不参与排序：落地点与处理器只能由异常边到达，于是自然留在末尾，不会插进受保护段
    /// 中间把它劈开。
    /// </summary>
    private static IReadOnlyList<ControlFlowNode> Layout(
        SemanticMethod method,
        ControlFlowGraph graph)
    {
        var result = new List<ControlFlowNode>();
        var visited = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(graph.EntryBlock);
        while (pending.TryPop(out var id))
        {
            if (!visited.Add(id) || !graph.Nodes.TryGetValue(id, out var node))
            {
                continue;
            }

            result.Add(node);
            foreach (var target in NormalSuccessors(node).Reverse())
            {
                if (!visited.Contains(target))
                {
                    pending.Push(target);
                }
            }
        }

        // 正常路径走不到的块补在最后：落地点、处理器，以及万一有的孤块。宁可顺序不佳，
        // 也不能漏块——漏一个就是整段逻辑没出现在输出里。
        //
        // 正常和异常两条路都到不了的除外。那不是漏掉的逻辑，是永远不会执行的字节：
        // 数据被当成指令解析出来的残片、整段重复的副本。发出来只能是一串没人跳的标签
        // 和跟在 goto 后面读不到的语句，把真正要读的代码埋掉。
        foreach (var block in method.Blocks)
        {
            if (graph.ReachableWithExceptions.Contains(block.Id)
                && visited.Add(block.Id)
                && graph.Nodes.TryGetValue(block.Id, out var node))
            {
                result.Add(node);
            }
        }

        return result;
    }

    private static bool IsProvablyNonThrowingBlock(ControlFlowNode node)
    {
        foreach (var structured in StructuredStatementFactory.Payload(node))
        {
            if (structured is not StructuredStatement.Semantic { Statement: var statement })
            {
                continue;
            }

            if (statement is SemanticStatement.Throw or SemanticStatement.StoreIntrinsic)
            {
                return false;
            }

            if (MayThrowExpression(SemanticExpressionWalk.Evaluated(statement)))
            {
                return false;
            }
        }

        // 终结符里的条件表达式或 switch 选择子同样可能抛异常（如 if (obj.Prop > 0)），必须纳入判断。
        var terminator = StructuredStatementFactory.Terminator(node.Block);
        if (terminator is SemanticStatement.ConditionalBranch conditional
            && MayThrowExpression(SemanticExpressionWalk.All(conditional.Condition)))
        {
            return false;
        }

        if (node.Switch is { } table && MayThrowExpression(SemanticExpressionWalk.All(table.Selector)))
        {
            return false;
        }

        return true;
    }

    private static bool MayThrowExpression(IEnumerable<SemanticExpression> expressions) =>
        expressions.Any(static expr => expr
            is SemanticExpression.Call
            or SemanticExpression.NewObject
            or SemanticExpression.NewArray
            or SemanticExpression.Await
            or SemanticExpression.Dereference
            or SemanticExpression.StackAlloc
            or SemanticExpression.ArrayElement
            or SemanticExpression.Field { IsStatic: true }
            or SemanticExpression.Field { Receiver: not null and not SemanticExpression.Parameter { Index: -1 } }
            or SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" }
            or SemanticExpression.Unary { Operator: "cast" or "unbox" or "box" or "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec" }
            or SemanticExpression.RuntimeIntrinsic);

    private static IEnumerable<int> NormalSuccessors(ControlFlowNode node) =>
        node.Successors
            .Where(edge => edge.Kind != StructuredEdgeKind.Exception)
            .Select(edge => edge.Target)
            .Distinct();
}
