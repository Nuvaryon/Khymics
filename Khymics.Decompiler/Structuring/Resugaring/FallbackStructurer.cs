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

    public FallbackStructurer(
        SemanticMethod method,
        ControlFlowGraph graph,
        EdgeCoverageTracker coverage)
    {
        _method = method;
        _graph = graph;
        _coverage = coverage;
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
        ImmutableArray<int> Handlers,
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

            StructuredStatement.Block tryBody = StructuredStatementFactory.Block(body);
            foreach (var handler in run.Handlers)
            {
                tryBody = StructuredStatementFactory.Block([
                    new StructuredStatement.Try(
                        tryBody,
                        StructuredStatementFactory.Block([
                            new StructuredStatement.Goto($"B{handler}", run.Evidence)
                        ]),
                        run.Evidence)
                ]);
            }

            statements.AddRange(tryBody.Statements);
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
        var firstEdges = ExceptionEdges(layout[start]);
        if (firstEdges.IsEmpty)
        {
            return null;
        }

        var targetHandlers = FoldedHandlers(firstEdges);
        var guards = ImmutableArray.CreateBuilder<StructuredControlFlowEdge>();
        guards.AddRange(firstEdges);
        var evidence = firstEdges[0].Evidence;
        for (var i = 1; i < firstEdges.Length; i++)
        {
            evidence = evidence.Union(firstEdges[i].Evidence);
        }

        // 只有一个受保护块时就是原先"逐块一个 try"的形状，段长为 1；往后每找到一个更长的
        // 合法段就替换掉它。
        var best = new GuardedRun(1, targetHandlers, guards.ToImmutable(), evidence);
        var window = new HashSet<int> { layout[start].Block.Id };
        var limit = Math.Min(layout.Count - start, MaximumRunLookahead);
        for (var offset = 1; offset < limit; offset++)
        {
            var candidate = layout[start + offset];
            var candidateEdges = ExceptionEdges(candidate);

            // 处理器与落地点绝不吸收，否则处理器会落进它自己保护的范围；受保护给别的处理器的
            // 块也不能并进来，那是另一个 try。
            if (handlers.Contains(candidate.Block.Id)
                || (!candidateEdges.IsEmpty && !FoldedHandlers(candidateEdges).SequenceEqual(targetHandlers)))
            {
                break;
            }

            window.Add(candidate.Block.Id);
            if (candidateEdges.IsEmpty)
            {
                // 缝隙块：仅当块内所有语句确定不会抛出异常时才允许吸收进 try；
                // 含 throw / 调用 / 访存 / 除法 / 转型等可抛语句的无保护块绝不能被吸进无关 try，否则未捕获异常会被错捕。
                if (!IsProvablyNonThrowingBlock(candidate))
                {
                    break;
                }

                continue;
            }

            foreach (var guard in candidateEdges)
            {
                guards.Add(guard);
                evidence = evidence.Union(guard.Evidence);
            }

            // 段尾必须停在受保护块上，且段内除首块外每个块的入口都要在段内——否则外面的
            // goto 就得跳进 try，那是编不过的。窗口越长内部入口越多，所以不能一见违规就停：
            // 接着往后找，取最后一个两条同时成立的位置。
            if (Closed(predecessors, window, layout, start, offset))
            {
                best = new GuardedRun(
                    offset + 1,
                    targetHandlers,
                    guards.ToImmutable(),
                    evidence);
            }
        }

        return best;
    }

    private ImmutableArray<int> FoldedHandlers(ImmutableArray<StructuredControlFlowEdge> edges)
    {
        var seen = new HashSet<int>();
        var result = ImmutableArray.CreateBuilder<int>(edges.Length);
        foreach (var edge in edges)
        {
            var handler = FoldHandler(edge.Target);
            if (seen.Add(handler))
            {
                result.Add(handler);
            }
        }

        return result.ToImmutable();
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
                || node.Successors.Any(edge => edge.Kind == StructuredEdgeKind.Exception)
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

    private static ImmutableArray<StructuredControlFlowEdge> ExceptionEdges(ControlFlowNode node) =>
        [.. node.Successors.Where(edge => edge.Kind == StructuredEdgeKind.Exception)];

    private void AppendTransfer(
        ControlFlowNode node,
        ICollection<StructuredStatement> statements,
        Func<int, EvidenceSet, StructuredStatement> transfer)
    {
        if (node.Switch is { } jumpTable)
        {
            // switch 和选择表达式始终在同一个受保护区内，直接在原分派点求值一次。
            statements.Add(StructuredStatementFactory.SwitchTransfer(jumpTable, transfer));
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

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
                        or SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef },
                    Value: var assignedValue
                }
                && assignedValue is not (SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
                    or SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef }))
            {
                return false;
            }

            if (HasEvaluatedByRefRead(statement)
                || MayThrowExpression(SemanticExpressionWalk.Evaluated(statement)))
            {
                return false;
            }
        }

        // 终结符里的条件表达式或 switch 选择子同样可能抛异常（如 if (obj.Prop > 0)），必须纳入判断。
        var terminator = StructuredStatementFactory.Terminator(node.Block);
        if (terminator is SemanticStatement.ConditionalBranch conditional
            && (HasEvaluatedByRefRead(conditional.Condition)
                || MayThrowExpression(SemanticExpressionWalk.Evaluated(conditional.Condition))))
        {
            return false;
        }

        if (node.Switch is { } table
            && (HasEvaluatedByRefRead(table.Selector)
                || MayThrowExpression(SemanticExpressionWalk.Evaluated(table.Selector))))
        {
            return false;
        }

        return true;
    }

    private static bool HasEvaluatedByRefRead(SemanticStatement statement)
    {
        if (statement is SemanticStatement.Assign { Target: var target, Value: var value })
        {
            if (target is SemanticExpression.Field { Receiver: var receiver } && HasEvaluatedByRefRead(receiver))
            {
                return true;
            }

            if (target is SemanticExpression.ArrayElement element)
            {
                if (HasEvaluatedByRefRead(element.Array)
                    || HasEvaluatedByRefRead(element.Index)
                    || HasEvaluatedByRefRead(element.Second))
                {
                    return true;
                }

                if (!element.ExtraIndices.IsDefaultOrEmpty)
                {
                    foreach (var extra in element.ExtraIndices)
                    {
                        if (HasEvaluatedByRefRead(extra))
                        {
                            return true;
                        }
                    }
                }
            }

            if (target is SemanticExpression.Dereference deref && HasEvaluatedByRefRead(deref.Pointer))
            {
                return true;
            }

            return HasEvaluatedByRefRead(value);
        }

        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            if (HasEvaluatedByRefRead(root))
            {
                return true;
            }
        }

        return false;
    }

    private static bool HasEvaluatedByRefRead(SemanticExpression? expression)
    {
        if (expression is null)
        {
            return false;
        }

        var stack = new Stack<SemanticExpression>();
        var children = new List<SemanticExpression>(4);
        stack.Push(expression);
        while (stack.Count > 0)
        {
            var current = stack.Pop();
            if (current is SemanticExpression.Lambda
                or SemanticExpression.RuntimeIntrinsic { Name: "address_of" })
            {
                continue;
            }

            if (current is SemanticExpression.AddressOf { Target: var addrTarget })
            {
                if (addrTarget is not (SemanticExpression.Local
                    or SemanticExpression.Parameter
                    or SemanticExpression.Field { Receiver: SemanticExpression.Local or SemanticExpression.Parameter }))
                {
                    stack.Push(addrTarget);
                }

                continue;
            }

            if (current is SemanticExpression.Unary unary && SemanticAliasing.IsAddressTakenUnary(unary))
            {
                if (unary.Operand is not (SemanticExpression.Local
                    or SemanticExpression.Parameter
                    or SemanticExpression.Field { Receiver: SemanticExpression.Local or SemanticExpression.Parameter }))
                {
                    stack.Push(unary.Operand);
                }

                continue;
            }

            if (current is SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
                or SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef })
            {
                return true;
            }

            children.Clear();
            children.AddRange(SemanticExpressionWalk.Children(current));
            for (var i = children.Count - 1; i >= 0; i--)
            {
                stack.Push(children[i]);
            }
        }

        return false;
    }

    private static bool MayThrowExpression(IEnumerable<SemanticExpression> expressions) =>
        expressions.Any(static expr => expr switch
        {
            SemanticExpression.Call => true,
            SemanticExpression.NewObject => true,
            SemanticExpression.NewArray => true,
            SemanticExpression.Await => true,
            SemanticExpression.Dereference => true,
            SemanticExpression.StackAlloc => true,
            SemanticExpression.ArrayElement => true,
            SemanticExpression.RuntimeIntrinsic => true,
            SemanticExpression.Field { IsStatic: true } => true,
            SemanticExpression.Field { Receiver: null } => true,
            SemanticExpression.Field { Receiver: not SemanticExpression.Parameter { Index: -1 } } => true,
            SemanticExpression.Unknown unknown => !SemanticAbi.IsPlaceholder(unknown),
            SemanticExpression.Binary
            {
                Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un"
            } binary => !(binary.Operator is "/" or "%" or "div" or "rem"
                && binary.Type is TypeConstraint.Float
                && binary.Left.Type is not TypeConstraint.Integer
                && binary.Right.Type is not TypeConstraint.Integer),
            SemanticExpression.Unary
            {
                Operator: "cast" or "unbox" or "unbox_any" or "checked_cast" or "box" or "*" or "deref"
            } => true,
            SemanticExpression.Unary unary when SemanticAliasing.IsMutatingUnary(unary) => true,
            _ => false
        });

    private static IEnumerable<int> NormalSuccessors(ControlFlowNode node) =>
        node.Successors
            .Where(edge => edge.Kind != StructuredEdgeKind.Exception)
            .Select(edge => edge.Target)
            .Distinct();
}
