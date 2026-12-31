using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>等价性检查的结论。</summary>
internal enum FlowVerdict
{
    Equivalent,
    Mismatch,

    /// <summary>含无法建模的结构（异常边、try 等），或搜索规模超限。</summary>
    Unknown
}

internal readonly record struct FlowResult(FlowVerdict Verdict, string? Reason)
{
    public static FlowResult Equivalent { get; } = new(FlowVerdict.Equivalent, null);

    public static FlowResult Mismatch(string reason) => new(FlowVerdict.Mismatch, reason);

    public static FlowResult Unknown(string reason) => new(FlowVerdict.Unknown, reason);

    public bool IsMismatch => Verdict == FlowVerdict.Mismatch;
}

internal enum FlowKind
{
    /// <summary>执行一条语句；Return / Throw 是终点。</summary>
    Statement,

    /// <summary>原子条件分叉（&amp;&amp; / || / ! 已展开）。</summary>
    Condition,

    Switch,

    /// <summary>不执行任何东西的转移（标签、块头、空跳板）。</summary>
    Jump,

    /// <summary>直落方法末尾，等于不带值的 return。</summary>
    End,

    /// <summary>CFG 里没有终结符也没有后继的块（noreturn 调用之后）：路径到此为止，后面接什么都执行不到。</summary>
    Stop
}

internal sealed class FlowNode(FlowKind kind, string origin)
{
    public FlowKind Kind { get; set; } = kind;

    /// <summary>诊断用：CFG 侧是 <c>B12:3</c>，结构化体侧是语句种类。</summary>
    public string Origin { get; } = origin;

    public SemanticStatement? Statement { get; init; }

    public SemanticExpression? Condition { get; init; }

    private ConditionEffects? _effects;
    private ConditionEffects Effects => _effects ??= ConditionEvaluation.Analyze(Condition!);
    public bool Discardable => ConditionEvaluation.CanDiscard(Effects) && !StructuredConstantConditionPass.MayFaultNullParameter(Condition!);
    public bool Rememberable => ConditionEvaluation.CanRemember(Effects);

    public SemanticExpression? Selector { get; set; }

    /// <summary>顺序后继；条件节点的真分支。</summary>
    public int Next { get; set; } = -1;

    public int FalseNext { get; init; } = -1;

    /// <summary>每个取值一项（同一目标的多个 case 已摊开）。</summary>
    public List<(SemanticExpression Match, int Target)> Cases { get; } = [];

    public int Default { get; set; } = -1;

    /// <summary>
    /// 分发块的 default 走不到：能到分发块的索引都过了前面的越界守卫。结构化体把守卫和分发
    /// 收成同一条 switch 或保留守卫 + switch 两种写法，这里都接受。
    /// </summary>
    public bool DefaultUnreachable { get; init; }

    /// <summary>条件节点是跳转表的越界守卫时，它的分发块节点；结构化体把两者合成一条 switch 时用它去比。</summary>
    public int GuardDispatch { get; init; } = -1;
}

internal sealed class FlowModel
{
    public List<FlowNode> Nodes { get; } = [];
    private FlowTransfers? _transfers;
    public FlowTransfers Transfers => _transfers ??= new FlowTransfers(Nodes, Flags);

    public int Entry { get; set; }

    /// <summary>该模型是否来自 CFG（决定“Stop”与“End”的语义）。</summary>
    public bool FromGraph { get; init; }

    /// <summary>含异常边方法的正常执行路径投影：仅比对所有非异常路径（try 体 + finally + 正常分支/循环）。</summary>
    public bool NormalOnlyForEh { get; init; }

    /// <summary>
    /// 合成的控制标志（goto 消除引入的布尔局部）：只在这份模型里出现，比较时按具体取值跟踪，
    /// 给它们赋常量、按它们分叉都不算“执行的东西”。
    /// </summary>
    public IReadOnlySet<int> Flags
    {
        get;
        set
        {
            field = value;
            _transfers = null;
        }
    } = new HashSet<int>();

    public int Add(FlowNode node)
    {
        _transfers = null;
        Nodes.Add(node);
        return Nodes.Count - 1;
    }

    /// <summary>无法建模：调用方给出“无法判定”。</summary>
    private sealed class UnsupportedException(string message) : Exception(message);

    /// <summary>结构化体本身不合法（goto 到不存在的标签、break 没有目标……）：直接判不等价。</summary>
    private sealed class InvalidBodyException(string message) : Exception(message);

    /// <summary>
    /// switch 的选择子是局部、而整张图里只有一句给它赋值（<c>x = e; … switch (x)</c>）：选择子物化成局部
    /// 与直接 switch 那个表达式等价，两种写法（含越界守卫夹在赋值和 switch 之间）都可能出现。
    /// 把选择子换成 <c>e</c>、赋值那句当成不存在，两边就用同一个写法比。
    /// 控制流闸门不管数据流：这句赋值的目标之后若还有人读，丢没丢在这里看不出来。
    /// </summary>
    private void CanonicalizeSelectors()
    {
        var selectors = new HashSet<int>();
        foreach (var node in Nodes)
        {
            if (node is { Kind: FlowKind.Switch, Selector: SemanticExpression.Local local })
            {
                selectors.Add(local.Id);
            }
        }

        if (selectors.Count == 0)
        {
            return;
        }

        var definitions = new Dictionary<int, List<FlowNode>>();
        foreach (var node in Nodes)
        {
            if (node is { Kind: FlowKind.Statement, Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target } }
                && selectors.Contains(target.Id))
            {
                if (!definitions.TryGetValue(target.Id, out var list))
                {
                    list = [];
                    definitions[target.Id] = list;
                }

                list.Add(node);
            }
        }

        var values = new Dictionary<int, SemanticExpression>();
        List<int>[]? reverse = null;
        (HashSet<int> Locals, HashSet<int> Parameters)? aliased = null;
        foreach (var (id, list) in definitions)
        {
            if (list.Count == 1
                && ((SemanticStatement.Assign)list[0].Statement!).Value is var value
                && !MentionsLocal(value, id)
                && FlowEquivalence.IsPure(value)
                && !ReadOutsideSwitchSelector(id, list[0])
                && !MayMutateBetweenDefAndSwitch(
                    id,
                    list[0],
                    value,
                    aliased ??= FlowEquivalence.CollectAliasedVariables(Nodes),
                    ref reverse))
            {
                values[id] = value;
                list[0].Kind = FlowKind.Jump;
            }
        }

        foreach (var node in Nodes)
        {
            if (node is { Kind: FlowKind.Switch, Selector: SemanticExpression.Local local }
                && values.TryGetValue(local.Id, out var replacement))
            {
                node.Selector = replacement;
            }
        }
    }

    private bool ReadOutsideSwitchSelector(int id, FlowNode defNode)
    {
        foreach (var node in Nodes)
        {
            if (ReferenceEquals(node, defNode))
            {
                continue;
            }

            switch (node.Kind)
            {
                case FlowKind.Statement when node.Statement is not null:
                    if (SemanticExpressionWalk.All(node.Statement).Any(expr => expr is SemanticExpression.Local local && local.Id == id))
                    {
                        return true;
                    }

                    break;
                case FlowKind.Condition when node.Condition is not null:
                    if (MentionsLocal(node.Condition, id))
                    {
                        return true;
                    }

                    break;
                case FlowKind.Switch:
                    if (node.Selector is not SemanticExpression.Local { Id: var selId } || selId != id)
                    {
                        if (node.Selector is not null && MentionsLocal(node.Selector, id))
                        {
                            return true;
                        }
                    }

                    if (node.Cases.Any(item => MentionsLocal(item.Match, id)))
                    {
                        return true;
                    }

                    break;
            }
        }

        return false;
    }

    private bool MayMutateBetweenDefAndSwitch(
        int id,
        FlowNode defNode,
        SemanticExpression value,
        (HashSet<int> Locals, HashSet<int> Parameters) aliased,
        ref List<int>[]? reverse)
    {
        var defIndex = Nodes.IndexOf(defNode);
        if (defIndex < 0)
        {
            return true;
        }

        if (reverse is null)
        {
            var built = new List<int>[Nodes.Count];
            for (var i = 0; i < Nodes.Count; i++)
            {
                built[i] = [];
            }

            void AddRev(int from, int to)
            {
                if (to >= 0 && to < Nodes.Count)
                {
                    built[to].Add(from);
                }
            }

            for (var i = 0; i < Nodes.Count; i++)
            {
                var node = Nodes[i];
                AddRev(i, node.Next);
                AddRev(i, node.FalseNext);
                foreach (var (_, target) in node.Cases)
                {
                    AddRev(i, target);
                }

                AddRev(i, node.Default);
            }

            reverse = built;
        }

        var canReachSwitch = new HashSet<int>();
        var backQueue = new Queue<int>();
        for (var i = 0; i < Nodes.Count; i++)
        {
            if (Nodes[i] is { Kind: FlowKind.Switch, Selector: SemanticExpression.Local sel } && sel.Id == id)
            {
                if (canReachSwitch.Add(i))
                {
                    backQueue.Enqueue(i);
                }
            }
        }

        while (backQueue.TryDequeue(out var current))
        {
            foreach (var prev in reverse[current])
            {
                if (canReachSwitch.Add(prev))
                {
                    backQueue.Enqueue(prev);
                }
            }
        }

        var readLocals = SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Select(l => l.Id).ToHashSet();
        var readParams = SemanticExpressionWalk.All(value).OfType<SemanticExpression.Parameter>().Select(p => p.Index).ToHashSet();
        var readsMemory = readLocals.Overlaps(aliased.Locals)
            || readParams.Overlaps(aliased.Parameters)
            || SemanticExpressionWalk.All(value).Any(n =>
                n is SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference);

        var visited = new HashSet<int>();
        var forward = new Queue<int>();
        if (defNode.Next >= 0 && canReachSwitch.Contains(defNode.Next) && visited.Add(defNode.Next))
        {
            forward.Enqueue(defNode.Next);
        }

        while (forward.TryDequeue(out var idx))
        {
            var node = Nodes[idx];
            if (node.Kind == FlowKind.Statement && node.Statement is { } stmt)
            {
                var writes = StructuredLocalWrites.AnalyzeWrites(SemanticExpressionWalk.Roots(stmt), stmt);
                var touchesMemory = writes.TouchesMemory
                    || writes.Locals.Overlaps(aliased.Locals)
                    || writes.Parameters.Overlaps(aliased.Parameters);
                if (writes.Anything
                    || writes.Locals.Overlaps(readLocals)
                    || writes.Parameters.Overlaps(readParams)
                    || (readsMemory && touchesMemory)
                    || SemanticExpressionWalk.Roots(stmt).SelectMany(SemanticFlow.OutLocals).Any(readLocals.Contains))
                {
                    return true;
                }
            }
            else if (node.Kind == FlowKind.Condition && node.Condition is { } cond)
            {
                if (ExpressionMayMutate(cond))
                {
                    return true;
                }
            }
            else if (node.Kind == FlowKind.Switch)
            {
                if ((node.Selector is not SemanticExpression.Local selLocal || selLocal.Id != id)
                    && node.Selector is { } selExpr
                    && ExpressionMayMutate(selExpr))
                {
                    return true;
                }

                if (node.Cases.Any(c => ExpressionMayMutate(c.Match)))
                {
                    return true;
                }
            }

            static bool ExpressionMayMutate(SemanticExpression expression) =>
                SemanticExpressionWalk.All(expression).Any(n =>
                    n is SemanticExpression.Call
                        or SemanticExpression.NewObject
                        or SemanticExpression.NewArray
                        or SemanticExpression.StackAlloc
                        or SemanticExpression.RuntimeIntrinsic
                        or SemanticExpression.Await
                        or SemanticExpression.Unknown
                    || (n is SemanticExpression.Unary u && SemanticAliasing.IsMutatingUnary(u)));

            void EnqueueNext(int target)
            {
                if (target >= 0 && canReachSwitch.Contains(target) && visited.Add(target))
                {
                    forward.Enqueue(target);
                }
            }

            EnqueueNext(node.Next);
            EnqueueNext(node.FalseNext);
            foreach (var (_, target) in node.Cases)
            {
                EnqueueNext(target);
            }

            EnqueueNext(node.Default);
        }

        return false;
    }

    private static bool MentionsLocal(SemanticExpression expression, int id) =>
        SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Local local && local.Id == id);

    // ------------------------------------------------------------------ 条件展开

    /// <summary>
    /// 条件 <paramref name="expression"/> 为真去 <paramref name="whenTrue"/>、为假去 <paramref name="whenFalse"/>，
    /// 返回入口节点。<c>a &amp;&amp; b</c> / <c>a || b</c> / <c>!a</c> 按短路语义展开成原子分叉，
    /// 常量条件直接折成转移；两边都按同一规则展开，所以 <c>if (a &amp;&amp; b)</c> 与嵌套 if 等价。
    /// </summary>
    private int AddCondition(
        SemanticExpression expression,
        int whenTrue,
        int whenFalse,
        string origin,
        int guardDispatch = -1)
    {
        switch (expression)
        {
            case SemanticExpression.Unary { Operator: "!" } not:
                return AddCondition(not.Operand, whenFalse, whenTrue, origin, guardDispatch);
            case SemanticExpression.Binary { Operator: "&&" } and:
                return AddCondition(
                    and.Left,
                    AddCondition(and.Right, whenTrue, whenFalse, origin),
                    whenFalse,
                    origin,
                    guardDispatch);
            case SemanticExpression.Binary { Operator: "||" } or:
                return AddCondition(
                    or.Left,
                    whenTrue,
                    AddCondition(or.Right, whenTrue, whenFalse, origin),
                    origin,
                    guardDispatch);
        }

        if (ConstantValue(expression) is { } constant)
        {
            return Add(new FlowNode(FlowKind.Jump, origin) { Next = constant ? whenTrue : whenFalse });
        }

        return Add(new FlowNode(FlowKind.Condition, origin)
        {
            Condition = expression,
            Next = whenTrue,
            FalseNext = whenFalse,
            GuardDispatch = guardDispatch
        });
    }

    // 常量条件的真值按 64 位整数的位看（SemanticConstants.TryInt64，ulong 不经可能溢出的转换）；不是整数的常量说不清。
    // 以前用 IConvertible.ToInt64：超过 long 上限的 ulong、NaN / 超范围的 double 在这里抛 OverflowException，整个方法没反编译。
    private static bool? ConstantValue(SemanticExpression condition) =>
        condition switch
        {
            SemanticExpression.Constant { Value: bool value } => value,
            SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out var integer) => integer != 0,
            _ => null
        };

    /// <summary>局部到局部的拷贝（SSA φ 拷贝、寄存器搬运）两边都不计。</summary>
    internal static bool IsRegisterMove(SemanticStatement statement) =>
        statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Local,
            Value: SemanticExpression.Local
        };

    // ------------------------------------------------------------------ CFG → 模型

    /// <summary>
    /// 从 CFG 建模。只看块里的语句和终结符 / 跳转表（切掉的边照样是真实转移），所以同一份尾复制结果上
    /// 所有切边变体共用一个模型。含异常边、间接分支未解析时返回 <c>null</c> 并给出原因。
    /// </summary>
    public static FlowModel? OfGraph(ControlFlowGraph graph, out string? unsupported)
    {
        ArgumentNullException.ThrowIfNull(graph);
        unsupported = null;
        var hasExceptions = graph.ReachableWithExceptions.Any(id =>
            !graph.Nodes[id].Block.ExceptionSuccessors.IsDefaultOrEmpty);
        var normalOnlyForEh = false;
        if (hasExceptions)
        {
            var exceptionTargets = new HashSet<int>();
            foreach (var id in graph.ReachableWithExceptions)
            {
                foreach (var target in graph.Nodes[id].Block.ExceptionSuccessors)
                {
                    exceptionTargets.Add(target);
                }
            }

            // 仅当正常执行路径不直接落入异常处理器（非共享 cleanup 入口）时，CFG 正常图与结构化体的正常执行路径（try 体 + finally）严格同构。
            if (graph.Reachable.Any(exceptionTargets.Contains))
            {
                unsupported = "含正常可达异常处理器";
                return null;
            }

            normalOnlyForEh = true;
        }

        var model = new FlowModel { FromGraph = true, NormalOnlyForEh = normalOnlyForEh };
        var heads = new Dictionary<int, int>();
        foreach (var id in graph.Reachable.Order())
        {
            heads[id] = model.Add(new FlowNode(FlowKind.Jump, $"B{id}"));
        }

        if (!heads.TryGetValue(graph.EntryBlock, out var entry))
        {
            unsupported = "入口块不可达";
            return null;
        }

        int Head(int id) =>
            heads.TryGetValue(id, out var head)
                ? head
                : throw new UnsupportedException($"B{id} 不在可达块里");

        try
        {
            foreach (var id in graph.Reachable.Order())
            {
                model.AddBlock(graph, id, heads, Head);
            }
        }
        catch (UnsupportedException failure)
        {
            unsupported = failure.Message;
            return null;
        }

        model.Entry = entry;
        model.CanonicalizeSelectors();
        return model;
    }

    private void AddBlock(
        ControlFlowGraph graph,
        int id,
        Dictionary<int, int> heads,
        Func<int, int> head)
    {
        var node = graph.Nodes[id];
        var payload = StructuredStatementFactory.Payload(node)
            .Select(item => ((StructuredStatement.Semantic)item).Statement)
            .Where(statement => !IsRegisterMove(statement))
            .ToArray();

        // 先造转移，再从后往前把载荷串起来。
        int tail;
        var terminal = payload.Length > 0 && payload[^1] is SemanticStatement.Return or SemanticStatement.Throw;
        if (terminal)
        {
            tail = -1;
        }
        else if (node.Switch is { } table)
        {
            tail = AddGraphSwitch(table, head, id);
        }
        else
        {
            switch (StructuredStatementFactory.Terminator(node.Block))
            {
                case SemanticStatement.Branch branch:
                    tail = Add(new FlowNode(FlowKind.Jump, $"B{id}->B{branch.TargetBlock}")
                    {
                        Next = head(branch.TargetBlock)
                    });
                    break;
                case SemanticStatement.ConditionalBranch conditional:
                    tail = AddCondition(
                        conditional.Condition,
                        head(conditional.TrueBlock),
                        head(conditional.FalseBlock),
                        $"B{id}?",
                        GuardDispatchOf(graph, id, conditional, head));
                    break;
                case SemanticStatement.IndirectBranch:
                    throw new UnsupportedException($"B{id} 的间接分支目标未解析");
                case null when node.NormalSuccessors.IsEmpty:
                    // 没有终结符也没有后继：noreturn 调用之后，路径到此为止。
                    tail = Add(new FlowNode(FlowKind.Stop, $"B{id}$"));
                    break;
                default:
                    throw new UnsupportedException($"B{id} 缺少终结符却有后继");
            }
        }

        var next = tail;
        for (var index = payload.Length - 1; index >= 0; index--)
        {
            next = Add(new FlowNode(FlowKind.Statement, $"B{id}:{index}")
            {
                Statement = payload[index],
                Next = payload[index] is SemanticStatement.Return or SemanticStatement.Throw ? -1 : next
            });
        }

        Nodes[heads[id]].Next = next;
    }

    private int AddGraphSwitch(SwitchStructure table, Func<int, int> head, int id)
    {
        var result = new FlowNode(FlowKind.Switch, $"B{id}#")
        {
            Selector = table.Selector,
            DefaultUnreachable = table.GuardBlock is not null,
            Default = -1
        };
        foreach (var item in table.Cases)
        {
            result.Cases.Add((item.Match, head(item.TargetBlock)));
        }

        result.Default = head(table.DefaultBlock);
        return Add(result);
    }

    /// <summary>
    /// 块尾条件是提供者核实过的跳转表越界守卫（<see cref="SwitchStructure.GuardBlock"/>）：一侧是没有载荷的分发块、
    /// 另一侧正是那张表的 default。clang 的稠密 switch 先有一个 <c>idx &gt; N</c> 去 default 的守卫，
    /// 归约常把守卫和分发收成同一条 switch。
    /// </summary>
    private static int GuardDispatchOf(
        ControlFlowGraph graph,
        int guardId,
        SemanticStatement.ConditionalBranch branch,
        Func<int, int> head)
    {
        foreach (var (dispatch, other) in new[]
                 {
                     (branch.FalseBlock, branch.TrueBlock),
                     (branch.TrueBlock, branch.FalseBlock)
                 })
        {
            if (graph.Nodes.TryGetValue(dispatch, out var target)
                && target.Switch is { GuardBlock: { } guardBlock } table
                && guardBlock == guardId
                && table.DefaultBlock == other
                && StructuredStatementFactory.Payload(target)
                    .All(item => IsRegisterMove(((StructuredStatement.Semantic)item).Statement)))
            {
                return head(dispatch);
            }
        }

        return -1;
    }

    // ------------------------------------------------------------------ 结构化体 → 模型

    /// <summary>
    /// 从结构化体建模。体里有 try / foreach / using / dispatcher 时返回 <c>null</c>（无法判定）；
    /// 体本身不合法（goto 目标不存在、重复标签、break / continue 无目标）时 <paramref name="invalid"/> 给出原因。
    /// </summary>
    /// <param name="modelRegions">
    /// 为真时 try / foreach / using 也建模：try 的处理器与体之间是一处按位置编号的不透明分叉，finally 体正常路径跟在
    /// 体后面、异常路径之后到此为止；foreach 是带不透明条件的循环；using 是资源赋值加体。只适合比较同一棵树改写前后
    /// （两边这些结构一一对应、先序次序不变）。
    /// </param>
    public static FlowModel? OfBody(
        StructuredStatement.Block body,
        out string? unsupported,
        out string? invalid,
        bool modelRegions = false,
        bool normalOnlyTry = false)
    {
        ArgumentNullException.ThrowIfNull(body);
        unsupported = null;
        invalid = null;
        var model = new FlowModel { NormalOnlyForEh = normalOnlyTry };
        try
        {
            var builder = new BodyBuilder(model, modelRegions, normalOnlyTry);
            builder.CollectLabels(body);
            var end = model.Add(new FlowNode(FlowKind.End, "end"));
            model.Entry = builder.Lower(body, end, breakTarget: null, continueTarget: null);
            model.CanonicalizeSelectors();
            return model;
        }
        catch (UnsupportedException failure)
        {
            unsupported = failure.Message;
            return null;
        }
        catch (InvalidBodyException failure)
        {
            invalid = failure.Message;
            return null;
        }
    }

    private sealed class BodyBuilder(FlowModel model, bool modelRegions = false, bool normalOnlyTry = false)
    {
        private readonly Dictionary<string, int> _labels = [];

        /// <summary>try / foreach 按先序编号（两边同一棵树改写前后次序不变）。</summary>
        private readonly Dictionary<StructuredStatement, int> _ordinals = new(ReferenceEqualityComparer.Instance);

        private (List<(SemanticExpression Match, int Entry)> Cases, int Default)? _currentSwitch;

        /// <summary>
        /// 当前外层 <c>using</c> / <c>try..finally</c> 的清理帧栈（从内向外）：
        /// 任何 <c>goto L</c> 跳出某个清理区域（目标标签不在该区域内部）时，必须按从内向外顺序依次穿过每一层清理（Dispose / finally）。
        /// </summary>
        private readonly Stack<(HashSet<string> InnerLabels, Func<int, int> WrapExit)> _cleanupStack = new();

        private static HashSet<string> CollectDirectLabels(StructuredStatement statement)
        {
            var labels = new HashSet<string>(StringComparer.Ordinal);
            void Walk(StructuredStatement node)
            {
                switch (node)
                {
                    case StructuredStatement.Label label:
                        labels.Add(label.Name);
                        break;
                    case StructuredStatement.Block block:
                        foreach (var child in block.Statements) Walk(child);
                        break;
                    case StructuredStatement.If conditional:
                        Walk(conditional.Then);
                        if (conditional.Else is { } otherwise) Walk(otherwise);
                        break;
                    case StructuredStatement.While loop:
                        Walk(loop.Body);
                        break;
                    case StructuredStatement.DoWhile loop:
                        Walk(loop.Body);
                        break;
                    case StructuredStatement.For loop:
                        Walk(loop.Body);
                        break;
                    case StructuredStatement.ForEach loop:
                        Walk(loop.Body);
                        break;
                    case StructuredStatement.Using scope:
                        Walk(scope.Body);
                        break;
                    case StructuredStatement.Switch selection:
                        foreach (var item in selection.Cases) Walk(item.Body);
                        Walk(selection.Default);
                        break;
                    case StructuredStatement.Try region:
                        Walk(region.Body);
                        foreach (var clause in region.AllCatches()) Walk(clause.Body);
                        if (region.EffectiveFinally is { } fin) Walk(fin);
                        break;
                }
            }

            Walk(statement);
            return labels;
        }

        private int RouteThroughExitedCleanups(string targetLabel, int destination)
        {
            if (_cleanupStack.Count == 0)
            {
                return destination;
            }

            // Stack 迭代顺序为由内向外：依次为每一个被跳出的清理区域套上清理节点（最后进入的最先执行）。
            var frames = _cleanupStack.ToArray();
            var entry = destination;
            for (var i = frames.Length - 1; i >= 0; i--)
            {
                if (!frames[i].InnerLabels.Contains(targetLabel))
                {
                    entry = frames[i].WrapExit(entry);
                }
            }

            return entry;
        }

        public void CollectLabels(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Label label:
                    if (!_labels.TryAdd(label.Name, model.Add(new FlowNode(FlowKind.Jump, $"label {label.Name}"))))
                    {
                        throw new InvalidBodyException($"重复标签 {label.Name}");
                    }

                    break;
                case StructuredStatement.Block block:
                    foreach (var child in block.Statements)
                    {
                        CollectLabels(child);
                    }

                    break;
                case StructuredStatement.If conditional:
                    CollectLabels(conditional.Then);
                    if (conditional.Else is { } otherwise)
                    {
                        CollectLabels(otherwise);
                    }

                    break;
                case StructuredStatement.While loop:
                    CollectLabels(loop.Body);
                    break;
                case StructuredStatement.DoWhile loop:
                    CollectLabels(loop.Body);
                    break;
                case StructuredStatement.For loop:
                    CollectLabels(loop.Body);
                    break;
                case StructuredStatement.Switch selection:
                    foreach (var item in selection.Cases)
                    {
                        CollectLabels(item.Body);
                    }

                    CollectLabels(selection.Default);
                    break;
                case StructuredStatement.ForEach loop when modelRegions:
                    _ordinals[loop] = _ordinals.Count;
                    CollectLabels(loop.Body);
                    break;
                case StructuredStatement.Using scope when modelRegions:
                    CollectLabels(scope.Body);
                    break;
                case StructuredStatement.Try region when modelRegions:
                    _ordinals[region] = _ordinals.Count;
                    CollectLabels(region.Body);
                    if (!normalOnlyTry)
                    {
                        foreach (var clause in region.AllCatches())
                        {
                            CollectLabels(clause.Body);
                        }
                    }

                    if (region.EffectiveFinally is { } finallyBlock)
                    {
                        if (StructuredLabels.ContainsLabel(finallyBlock))
                        {
                            // finally 体要按正常 / 异常两条路各降一次，里面的标签没法同时落在两处。
                            throw new UnsupportedException("finally 里有标签");
                        }

                        CollectLabels(finallyBlock);
                    }

                    break;
                case StructuredStatement.ForEach or StructuredStatement.Using
                    or StructuredStatement.Try:
                    throw new UnsupportedException(statement.GetType().Name);
            }
        }

        private static SemanticExpression Opaque(string name, int ordinal) =>
            new SemanticExpression.RuntimeIntrinsic(
                name,
                [new SemanticExpression.Constant(ordinal, OpaqueIndex, Evidence.EvidenceSet.Empty)],
                OpaqueFlag,
                Evidence.EvidenceSet.Empty);

        private static readonly TypeConstraint OpaqueIndex =
            new TypeConstraint.Integer(32, Signedness.Signed, Evidence.EvidenceSet.Empty);

        private static readonly TypeConstraint OpaqueFlag =
            new TypeConstraint.Integer(1, Signedness.Unsigned, Evidence.EvidenceSet.Empty);

        /// <summary>从后往前降：<paramref name="next"/> 是这条语句执行完之后的去处。</summary>
        public int Lower(
            StructuredStatement statement,
            int next,
            int? breakTarget,
            int? continueTarget)
        {
            System.Runtime.CompilerServices.RuntimeHelpers.EnsureSufficientExecutionStack();
            switch (statement)
            {
                case StructuredStatement.Block block:
                {
                    var entry = next;
                    for (var index = block.Statements.Length - 1; index >= 0; index--)
                    {
                        entry = Lower(block.Statements[index], entry, breakTarget, continueTarget);
                    }

                    return entry;
                }
                case StructuredStatement.Label label:
                    model.Nodes[_labels[label.Name]].Next = next;
                    return _labels[label.Name];
                case StructuredStatement.Goto jump:
                    if (_labels.TryGetValue(jump.TargetLabel, out var target))
                    {
                        return RouteThroughExitedCleanups(jump.TargetLabel, target);
                    }

                    if (modelRegions)
                    {
                        // 改写前后对照时，体外的落点（没发出的处理器块）两边一样：当成按标签名区分的终点，同样穿过已离开的清理帧。
                        var outside = model.Add(new FlowNode(FlowKind.Statement, $"goto {jump.TargetLabel}（体外）")
                        {
                            Statement = new SemanticStatement.Throw(
                                new SemanticExpression.RuntimeIntrinsic(
                                    "flow.outside",
                                    [new SemanticExpression.Constant(jump.TargetLabel, OpaqueFlag, Evidence.EvidenceSet.Empty)],
                                    OpaqueFlag,
                                    Evidence.EvidenceSet.Empty),
                                Evidence.EvidenceSet.Empty)
                        });
                        return RouteThroughExitedCleanups(jump.TargetLabel, outside);
                    }

                    throw new InvalidBodyException($"goto {jump.TargetLabel} 的目标不在体内");
                case StructuredStatement.Break:
                    return breakTarget ?? throw new InvalidBodyException("break 没有可跳出的循环或 switch");
                case StructuredStatement.Continue:
                    return continueTarget ?? throw new InvalidBodyException("continue 没有可继续的循环");
                case StructuredStatement.Semantic { Statement: var semantic }:
                    if (IsRegisterMove(semantic))
                    {
                        return next;
                    }

                    return model.Add(new FlowNode(FlowKind.Statement, semantic.GetType().Name)
                    {
                        Statement = semantic,
                        Next = semantic is SemanticStatement.Return or SemanticStatement.Throw ? -1 : next
                    });
                case StructuredStatement.If conditional:
                {
                    var whenTrue = Lower(conditional.Then, next, breakTarget, continueTarget);
                    var whenFalse = conditional.Else is { } otherwise
                        ? Lower(otherwise, next, breakTarget, continueTarget)
                        : next;
                    return model.AddCondition(conditional.Condition, whenTrue, whenFalse, "if");
                }
                case StructuredStatement.While loop:
                {
                    var header = model.Add(new FlowNode(FlowKind.Jump, "while"));
                    var bodyEntry = Lower(loop.Body, header, next, header);
                    model.Nodes[header].Next = model.AddCondition(loop.Condition, bodyEntry, next, "while");
                    return header;
                }
                case StructuredStatement.DoWhile loop:
                {
                    var latch = model.Add(new FlowNode(FlowKind.Jump, "do-while latch"));
                    var bodyEntry = Lower(loop.Body, latch, next, latch);
                    model.Nodes[latch].Next = model.AddCondition(loop.Condition, bodyEntry, next, "do-while");
                    return bodyEntry;
                }
                case StructuredStatement.For loop:
                {
                    var header = model.Add(new FlowNode(FlowKind.Jump, "for"));
                    var step = header;
                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        for (var i = loop.ExtraIterators.Length - 1; i >= 0; i--)
                        {
                            var extra = loop.ExtraIterators[i];
                            if (!IsRegisterMove(extra))
                            {
                                step = model.Add(new FlowNode(FlowKind.Statement, "for extra step") { Statement = extra, Next = step });
                            }
                        }
                    }

                    if (!IsRegisterMove(loop.Iterator))
                    {
                        step = model.Add(new FlowNode(FlowKind.Statement, "for step") { Statement = loop.Iterator, Next = step });
                    }

                    var bodyEntry = Lower(loop.Body, step, next, step);
                    model.Nodes[header].Next = model.AddCondition(loop.Condition, bodyEntry, next, "for");
                    var initEntry = header;
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        for (var i = loop.ExtraInitializers.Length - 1; i >= 0; i--)
                        {
                            var extra = loop.ExtraInitializers[i];
                            if (!IsRegisterMove(extra))
                            {
                                initEntry = model.Add(new FlowNode(FlowKind.Statement, "for extra init") { Statement = extra, Next = initEntry });
                            }
                        }
                    }

                    return IsRegisterMove(loop.Initializer)
                        ? initEntry
                        : model.Add(new FlowNode(FlowKind.Statement, "for init")
                        {
                            Statement = loop.Initializer,
                            Next = initEntry
                        });
                }
                case StructuredStatement.Switch selection:
                {
                    var node = new FlowNode(FlowKind.Switch, "switch") { Selector = selection.Selector };
                    var attached = -1;
                    var entries = new List<(StructuredStatement.SwitchCase Case, int Entry)>();
                    var savedSwitch = _currentSwitch;
                    // 先为各 case 预留入口跳板，以便 switch 内部 goto case / goto default 解析到真实目标。
                    var caseEntries = new List<(SemanticExpression Match, int Entry)>();
                    var armHeads = new int[selection.Cases.Length];
                    var defaultHead = model.Add(new FlowNode(FlowKind.Jump, "switch default"));
                    for (var i = 0; i < selection.Cases.Length; i++)
                    {
                        armHeads[i] = model.Add(new FlowNode(FlowKind.Jump, $"switch case {i}"));
                        foreach (var match in selection.Cases[i].Matches)
                        {
                            caseEntries.Add((match, armHeads[i]));
                        }
                    }

                    _currentSwitch = (caseEntries, defaultHead);
                    try
                    {
                        model.Nodes[defaultHead].Next = Lower(selection.Default, next, next, continueTarget);
                        for (var i = 0; i < selection.Cases.Length; i++)
                        {
                            var item = selection.Cases[i];
                            var entry = Lower(item.Body, next, next, continueTarget);
                            model.Nodes[armHeads[i]].Next = entry;
                            entries.Add((item, armHeads[i]));
                            foreach (var match in item.Matches)
                            {
                                node.Cases.Add((match, armHeads[i]));
                            }

                            if (item.IncludesDefault && attached < 0)
                            {
                                attached = armHeads[i];
                            }
                        }
                    }
                    finally
                    {
                        _currentSwitch = savedSwitch;
                    }

                    node.Default = attached >= 0 ? attached : defaultHead;
                    return model.Add(node);
                }
                case StructuredStatement.GotoCase gotoCase:
                {
                    if (_currentSwitch is not { } activeSwitch)
                    {
                        throw new InvalidBodyException("goto case 没有外层 switch");
                    }

                    if (gotoCase.CaseValue is null)
                    {
                        return activeSwitch.Default;
                    }

                    foreach (var (match, caseTarget) in activeSwitch.Cases)
                    {
                        if (FlowEquivalence.SameCase(match, gotoCase.CaseValue))
                        {
                            return caseTarget;
                        }
                    }

                    throw new InvalidBodyException("goto case 找不到匹配的 case 分支");
                }
                case StructuredStatement.ForEach loop when modelRegions:
                {
                    var header = model.Add(new FlowNode(FlowKind.Jump, "foreach"));
                    var bodyEntry = Lower(loop.Body, header, next, header);
                    model.Nodes[header].Next = model.AddCondition(
                        Opaque("flow.foreach", _ordinals[loop]),
                        bodyEntry,
                        next,
                        "foreach");
                    return model.Add(new FlowNode(FlowKind.Statement, "foreach collection")
                    {
                        Statement = new SemanticStatement.Expression(loop.Collection, loop.Evidence),
                        Next = header
                    });
                }
                case StructuredStatement.Using scope when modelRegions:
                {
                    // using 退出时（含正常、break、continue、跳出区域的 goto）必执行 Dispose 清理动作：建模合成 Dispose 节点以防止跨越 using 搬运代码。
                    var disposeStmt = new SemanticStatement.Expression(
                        new SemanticExpression.RuntimeIntrinsic("flow.using.dispose", [scope.Resource], OpaqueFlag, scope.Evidence),
                        scope.Evidence);
                    int WithDispose(int target) => model.Add(new FlowNode(FlowKind.Statement, "using dispose") { Statement = disposeStmt, Next = target });
                    var afterUsing = WithDispose(next);
                    var usingBreak = breakTarget is { } bt ? WithDispose(bt) : (int?)null;
                    var usingContinue = continueTarget is { } ct ? WithDispose(ct) : (int?)null;
                    _cleanupStack.Push((CollectDirectLabels(scope.Body), WithDispose));
                    int bodyEntry;
                    try
                    {
                        bodyEntry = Lower(scope.Body, afterUsing, usingBreak, usingContinue);
                    }
                    finally
                    {
                        _cleanupStack.Pop();
                    }

                    return model.Add(new FlowNode(FlowKind.Statement, "using")
                    {
                        Statement = new SemanticStatement.Assign(scope.Resource, scope.Initializer, scope.Evidence),
                        Next = bodyEntry
                    });
                }
                case StructuredStatement.Try region when modelRegions:
                {
                    var exception = Opaque("flow.try", _ordinals[region]);
                    var catches = region.AllCatches().ToList();
                    var fin = region.EffectiveFinally;
                    var afterBody = fin is not null
                        ? Lower(fin, next, breakTarget, continueTarget)
                        : next;
                    // try/finally（以及带 finally 的 catch）内执行 break / continue / 跳出区域的 goto 之前必须先运行 finally！
                    var bodyBreak = fin is not null && breakTarget is { } bt
                        ? Lower(fin, bt, breakTarget: null, continueTarget: null)
                        : breakTarget;
                    var bodyContinue = fin is not null && continueTarget is { } ct
                        ? Lower(fin, ct, breakTarget: null, continueTarget: null)
                        : continueTarget;
                    int WrapFinally(int target) => Lower(fin!, target, breakTarget: null, continueTarget: null);
                    int bodyEntry;
                    if (fin is not null)
                    {
                        _cleanupStack.Push((CollectDirectLabels(region.Body), WrapFinally));
                        try
                        {
                            bodyEntry = Lower(region.Body, afterBody, bodyBreak, bodyContinue);
                        }
                        finally
                        {
                            _cleanupStack.Pop();
                        }
                    }
                    else
                    {
                        bodyEntry = Lower(region.Body, afterBody, bodyBreak, bodyContinue);
                    }

                    if (normalOnlyTry)
                    {
                        return bodyEntry;
                    }

                    if (catches.Count == 0 && fin is not null)
                    {
                        var rethrow = model.Add(new FlowNode(FlowKind.Stop, "finally rethrow"));
                        var onThrow = Lower(fin, rethrow, breakTarget: null, continueTarget: null);
                        return model.AddCondition(exception, onThrow, bodyEntry, "try");
                    }

                    // 多 catch（以及可选 finally）串联为异常选择链：每条 catch 完成后进入 finally（或 next），break/continue/goto 同样先过 finally。
                    var handlerChain = fin is not null
                        ? Lower(fin, model.Add(new FlowNode(FlowKind.Stop, "finally rethrow")), breakTarget: null, continueTarget: null)
                        : model.Add(new FlowNode(FlowKind.Stop, "uncaught"));
                    for (var i = catches.Count - 1; i >= 0; i--)
                    {
                        int catchEntry;
                        if (fin is not null)
                        {
                            _cleanupStack.Push((CollectDirectLabels(catches[i].Body), WrapFinally));
                            try
                            {
                                catchEntry = Lower(catches[i].Body, afterBody, bodyBreak, bodyContinue);
                            }
                            finally
                            {
                                _cleanupStack.Pop();
                            }
                        }
                        else
                        {
                            catchEntry = Lower(catches[i].Body, afterBody, bodyBreak, bodyContinue);
                        }

                        if (catches[i].Filter is { } filter)
                        {
                            catchEntry = model.AddCondition(filter, catchEntry, handlerChain, $"catch.filter.{i}");
                        }

                        handlerChain = i == 0 && catches.Count == 1 && fin is null && catches[i].Filter is null
                            ? catchEntry
                            : model.AddCondition(Opaque($"flow.catch.{i}", _ordinals[region]), catchEntry, handlerChain, $"catch.{i}");
                    }

                    return model.AddCondition(exception, handlerChain, bodyEntry, "try");
                }
                default:
                    throw new UnsupportedException(statement.GetType().Name);
            }
        }
    }

    private int AddCondition(SemanticExpression condition, int whenTrue, int whenFalse, string origin) =>
        AddCondition(condition, whenTrue, whenFalse, origin, -1);
}

/// <summary>
/// 控制流等价性检查：把两份“会执行语句、会做分叉”的东西各自降成同一种小图（<see cref="FlowModel"/>），
/// 同步地走两张图，任何一处对不上就判不等价。
///
/// 两张图可以是 CFG（<see cref="FlowModel.OfGraph"/>）和结构化体（<see cref="FlowModel.OfBody"/>），
/// 也可以是 resugaring 一趟之前和之后的两份结构化体。判据只有一条：
/// 从入口出发，每条路径上依次执行的语句（同一批语句对象，或结构上相等的语句）、
/// 每次条件分叉的极性、switch 每个取值的去向，两边一致。
///
/// 这比“边都被认领了”强：汇合块被内层臂吃掉后外层另一臂落到方法末尾、break 绑到了错误的循环、
/// do-while 的 continue 绕过 latch 条件、switch 臂接反、条件反向——边覆盖照样记全，这里都会认出来。
/// 尾复制出的副本因为共享同一批语句对象、各自带着自己的后继，天然按“同一份语句”合并比较。
///
/// 有几件事不在检查范围内，遇到时给出“无法判定”而不是“不等价”：
/// 带异常边的方法（try/catch/finally 的语义不是一张纯转移图）、结构化体里的 try / foreach / using /
/// dispatcher。局部到局部的拷贝（SSA φ 拷贝、寄存器搬运）两边都不计：循环归约会把回边上的 φ 拷贝
/// 提到 latch 条件之前，退出那一轮多做一遍拷贝，被拷的是环内变量，出环后没人读。
/// 判据只看语句 / 条件结构，跟脚本、类型名、Unity / metadata 版本无关。
/// </summary>
internal static class FlowEquivalence
{
    /// <summary>同步探索的状态数上限。超出按“无法判定”处理。</summary>
    private const int MaximumPairs = 2_000_000;

    /// <summary>结构化体 <paramref name="body"/> 是否实现了 <paramref name="graph"/> 的控制流。</summary>
    public static FlowResult CheckBody(FlowModel graph, StructuredStatement.Block body)
    {
        var actual = FlowModel.OfBody(
            body,
            out var unsupported,
            out var invalid,
            modelRegions: graph.NormalOnlyForEh,
            normalOnlyTry: graph.NormalOnlyForEh);
        if (invalid is not null)
        {
            return FlowResult.Mismatch(invalid);
        }

        return actual is null
            ? FlowResult.Unknown(unsupported ?? "无法建模")
            : Compare(graph, actual);
    }

    /// <summary>便利重载：CFG 建不了模型时无法判定。</summary>
    public static FlowResult CheckBody(ControlFlowGraph graph, StructuredStatement.Block body)
    {
        var expected = FlowModel.OfGraph(graph, out var unsupported);
        return expected is null
            ? FlowResult.Unknown(unsupported ?? "无法建模")
            : CheckBody(expected, body);
    }

    /// <summary>改写之后的结构化体 <paramref name="after"/> 是否与改写之前的 <paramref name="before"/> 控制流相同。</summary>
    public static FlowResult CheckRewrite(
        StructuredStatement.Block before,
        StructuredStatement.Block after)
    {
        if (ReferenceEquals(before, after))
        {
            return FlowResult.Equivalent;
        }

        var expected = FlowModel.OfBody(before, out var unsupportedBefore, out var invalidBefore);
        if (expected is null)
        {
            // 改写之前就不合法或无法建模：没有可比对的基准。
            return FlowResult.Unknown(invalidBefore ?? unsupportedBefore ?? "改写前无法建模");
        }

        var actual = FlowModel.OfBody(after, out var unsupportedAfter, out var invalidAfter);
        if (invalidAfter is not null)
        {
            return FlowResult.Mismatch(invalidAfter);
        }

        return actual is null
            ? FlowResult.Unknown(unsupportedAfter ?? "改写后无法建模")
            : Compare(expected, actual);
    }

    /// <summary>
    /// 带合成控制标志的改写核对：<paramref name="after"/> 里 <paramref name="flags"/> 这些布尔局部只用于控制，
    /// 比较时按具体取值跟踪。两边都建不了模型时判“无法判定”。
    /// </summary>
    public static FlowResult CheckRewrite(
        StructuredStatement.Block before,
        StructuredStatement.Block after,
        IReadOnlySet<int> flags,
        bool modelRegions)
    {
        ArgumentNullException.ThrowIfNull(flags);
        var expected = FlowModel.OfBody(before, out var unsupportedBefore, out var invalidBefore, modelRegions);
        if (expected is null)
        {
            return FlowResult.Unknown(invalidBefore ?? unsupportedBefore ?? "改写前无法建模");
        }

        return CheckRewrite(expected, after, flags, modelRegions);
    }

    internal static FlowResult CheckRewrite(
        FlowModel expected,
        StructuredStatement.Block after,
        IReadOnlySet<int> flags,
        bool modelRegions)
    {
        var actual = FlowModel.OfBody(after, out var unsupportedAfter, out var invalidAfter, modelRegions);
        if (invalidAfter is not null)
        {
            return FlowResult.Mismatch(invalidAfter);
        }

        if (actual is null)
        {
            return FlowResult.Unknown(unsupportedAfter ?? "改写后无法建模");
        }

        actual.Flags = flags;
        return Compare(expected, actual);
    }

    private const int Spin = FlowTransfers.Spin;

    /// <summary>
    /// 带标志一侧的 <see cref="Settle"/>：跳转、给标志赋常量、按标志分叉都按当前取值直接走掉。
    /// 同一（节点，取值）再次出现就是不做事的环。
    /// </summary>
    private static (int Node, long Flags) SettleFlags(
        FlowModel model,
        int node,
        long flags,
        Dictionary<int, int> bits)
    {
        HashSet<(int, long)>? visited = null;
        for (var hops = 0; ; hops++)
        {
            node = Settle(model, node);
            if (node == Spin)
            {
                return (Spin, flags);
            }

            if (hops > model.Nodes.Count)
            {
                visited ??= [];
                if (!visited.Add((node, flags)))
                {
                    return (Spin, flags);
                }
            }

            var current = model.Nodes[node];
            switch (current.Kind)
            {
                case FlowKind.Statement
                    when current.Statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: var value
                    }
                    && bits.TryGetValue(target.Id, out var bit)
                    && ConstantValue(value) is { } constant:
                    flags = constant ? flags | (1L << bit) : flags & ~(1L << bit);
                    node = current.Next;
                    continue;
                case FlowKind.Condition
                    when current.Condition is SemanticExpression.Local tested
                    && bits.TryGetValue(tested.Id, out var testedBit):
                    node = (flags & (1L << testedBit)) != 0 ? current.Next : current.FalseNext;
                    continue;
                default:
                    return (node, flags);
            }
        }
    }

    // 常量条件的真值按 64 位整数的位看（SemanticConstants.TryInt64，ulong 不经可能溢出的转换）；不是整数的常量说不清。
    // 以前用 IConvertible.ToInt64：超过 long 上限的 ulong、NaN / 超范围的 double 在这里抛 OverflowException，整个方法没反编译。
    private static bool? ConstantValue(SemanticExpression condition) =>
        condition switch
        {
            SemanticExpression.Constant { Value: bool value } => value,
            SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out var integer) => integer != 0,
            _ => null
        };

    private static int Settle(FlowModel model, int node) => model.Transfers[node];

    /// <summary>可用于条件记忆与 switch 选择子复用。外部读取即使能舍弃，也不能假设重读的结果相同。</summary>
    internal static bool IsPure(SemanticExpression expression) => ConditionEvaluation.CanRemember(expression);

    /// <summary>
    /// 结构化一侧沿路判定过的纯条件（最多记 <see cref="MaximumRemembered"/> 条）。同一个纯条件、操作数在两次判定之间
    /// 没被改写时，再测一次只能得到同一个结果——两出口循环出环后按头部条件分「找到 / 走完」就是这样的重测。
    /// 记进状态里，重测时只走一致的那一臂；CFG 那侧没有这次测试，否则两臂都试会把不可能的那条路当成不等价。
    /// </summary>
    private sealed class ConditionMemory
    {
        private readonly List<ImmutableArray<(SemanticExpression Condition, bool Value)>> _sets = [[]];
        private readonly Dictionary<int, List<int>> _byHash = new() { [HashSetKey([])] = [0] };

        public int RetainLive(int id, int x, int y, FlowConditionLiveness expected, FlowConditionLiveness actual)
        {
            var entries = _sets[id];
            var keep = 0;
            for (var i = 0; i < entries.Length; i++)
            {
                var condition = entries[i].Condition;
                if (expected.Live(x, condition) || actual.Live(y, condition)) keep |= 1 << i;
            }

            if (keep == 0) return 0;
            if (keep == (1 << entries.Length) - 1) return id;
            var retained = ImmutableArray.CreateBuilder<(SemanticExpression, bool)>(
                System.Numerics.BitOperations.PopCount((uint)keep));
            for (var i = 0; i < entries.Length; i++)
            {
                if ((keep & (1 << i)) != 0) retained.Add(entries[i]);
            }
            return Intern(retained.MoveToImmutable());
        }

        private int Intern(ImmutableArray<(SemanticExpression Condition, bool Value)> set)
        {
            var hash = HashSetKey(set);
            if (_byHash.TryGetValue(hash, out var bucket))
            {
                foreach (var index in bucket)
                {
                    var existing = _sets[index];
                    if (SameSet(existing, set))
                    {
                        return index;
                    }
                }
            }
            else
            {
                bucket = [];
                _byHash[hash] = bucket;
            }

            var id = _sets.Count;
            _sets.Add(set);
            bucket.Add(id);
            return id;
        }

        private static int HashSetKey(ImmutableArray<(SemanticExpression Condition, bool Value)> set)
        {
            var hc = new HashCode();
            hc.Add(set.Length);
            for (var i = 0; i < set.Length; i++)
            {
                hc.Add(System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(set[i].Condition));
                hc.Add(set[i].Value);
            }

            return hc.ToHashCode();
        }

        private static bool SameSet(
            ImmutableArray<(SemanticExpression Condition, bool Value)> left,
            ImmutableArray<(SemanticExpression Condition, bool Value)> right)
        {
            if (left.Length != right.Length)
            {
                return false;
            }

            for (var i = 0; i < left.Length; i++)
            {
                if (!ReferenceEquals(left[i].Condition, right[i].Condition) || left[i].Value != right[i].Value)
                {
                    return false;
                }
            }

            return true;
        }

        public int Remember(int id, SemanticExpression condition, bool value)
        {
            var set = _sets[id]
                .Where(entry => Polarity(entry.Condition, condition) is null)
                .Append((condition, value))
                .ToImmutableArray();
            if (set.Length > MaximumRemembered)
            {
                set = set[^MaximumRemembered..];
            }

            return Intern(set);
        }

        /// <summary>
        /// 执行 <paramref name="statement"/> 之后还成立的那些记忆：改写了条件操作数（局部 / 形参，见
        /// <see cref="StructuredLocalWrites.AnalyzeWrites"/>）的忘掉。字段 / 数组元素 / 取址或按引用局部与形参：任何写内存之后都可能变。
        /// </summary>
        public int After(int id, SemanticStatement statement, (HashSet<int> Locals, HashSet<int> Parameters) aliased) =>
            AfterCore(id, SemanticExpressionWalk.Roots(statement), statement, aliased);

        /// <summary>求值带有副作用的条件或 switch 表达式之后还成立的那些记忆。</summary>
        public int AfterExpression(int id, SemanticExpression expression, (HashSet<int> Locals, HashSet<int> Parameters) aliased) =>
            AfterCore(id, [expression], null, aliased);

        private int AfterCore(
            int id,
            IEnumerable<SemanticExpression> roots,
            SemanticStatement? statement,
            (HashSet<int> Locals, HashSet<int> Parameters) aliased)
        {
            var set = _sets[id];
            if (set.IsEmpty)
            {
                return id;
            }

            var writes = StructuredLocalWrites.AnalyzeWrites(roots, statement);
            if (writes.Anything)
            {
                return Intern([]);
            }

            var touchesMemory = writes.TouchesMemory
                || writes.Locals.Overlaps(aliased.Locals)
                || writes.Parameters.Overlaps(aliased.Parameters);
            var kept = set.Where(entry => !SemanticExpressionWalk.All(entry.Condition).Any(node =>
                    (node is SemanticExpression.Local local
                        && (writes.Locals.Contains(local.Id) || (touchesMemory && aliased.Locals.Contains(local.Id))))
                    || (node is SemanticExpression.Parameter param
                        && (writes.Parameters.Contains(param.Index) || (touchesMemory && aliased.Parameters.Contains(param.Index))))
                    || (touchesMemory && node is SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference)))
                .ToImmutableArray();
            return kept.Length == set.Length ? id : Intern(kept);
        }

        /// <summary>记忆里有同一个条件（或它的反面）：返回它此刻的真假。</summary>
        public bool? Recall(int id, SemanticExpression condition)
        {
            foreach (var (remembered, value) in _sets[id])
            {
                if (Polarity(condition, remembered) is { } same)
                {
                    return same ? value : !value;
                }
            }

            return null;
        }
    }

    internal static bool TouchesMemory(SemanticStatement statement) =>
        StructuredLocalWrites.TouchesMemory(statement);

    internal static bool MutatesVariableInExpression(SemanticStatement statement, HashSet<int> locals, HashSet<int> parameters) =>
        StructuredLocalWrites.MutatesVariableInExpression(statement, locals, parameters);

    private static (HashSet<int> Locals, HashSet<int> Parameters) CollectAliasedVariables(FlowModel expected, FlowModel actual) =>
        CollectAliasedVariables(expected.Nodes.Concat(actual.Nodes));

    internal static HashSet<int> CollectAddressTakenLocals(IEnumerable<FlowNode> nodes) =>
        CollectAliasedVariables(nodes).Locals;

    internal static (HashSet<int> Locals, HashSet<int> Parameters) CollectAliasedVariables(IEnumerable<FlowNode> nodes)
    {
        var locals = new HashSet<int>();
        var parameters = new HashSet<int>();
        foreach (var node in nodes)
        {
            if (node.Statement is { } stmt)
            {
                SemanticAliasing.ScanStatement(stmt, AliasPinOptions.ForFlowAliasing, locals, parameters);
            }

            SemanticAliasing.ScanExpression(node.Condition, AliasPinOptions.ForFlowAliasing, locals, parameters);
            SemanticAliasing.ScanExpression(node.Selector, AliasPinOptions.ForFlowAliasing, locals, parameters);
            foreach (var (match, _) in node.Cases)
            {
                SemanticAliasing.ScanExpression(match, AliasPinOptions.ForFlowAliasing, locals, parameters);
            }
        }

        return (locals, parameters);
    }

    private const int MaximumRemembered = 8;

    /// <summary>同一对（期望节点，实际节点）最多在这么多种不同的条件记忆下各探索一次。</summary>
    private const int MaximumMemoriesPerPair = 64;

    /// <summary>两张图从入口同步走，每一对状态检查一次。</summary>
    public static FlowResult Compare(FlowModel expected, FlowModel actual)
    {
        var fast = CompareCore(expected, actual, useConditionMemory: false);
        if (fast.Verdict == FlowVerdict.Equivalent || fast.Reason == "合成标志过多")
        {
            return fast;
        }

        return CompareCore(expected, actual, useConditionMemory: true);
    }

    private static FlowResult CompareCore(FlowModel expected, FlowModel actual, bool useConditionMemory)
    {
        if (actual.Flags.Count > 62) return FlowResult.Unknown("合成标志过多");
        Dictionary<int, int>? bits = null;
        long[]? liveFlagMasks = null;
        if (actual.Flags.Count > 0)
        {
            bits = new Dictionary<int, int>();
            foreach (var id in actual.Flags.Order()) bits[id] = bits.Count;
            liveFlagMasks = ComputeLiveFlagMasks(actual, bits);
        }

        var memory = useConditionMemory ? new ConditionMemory() : null;
        var expectedLive = useConditionMemory ? new FlowConditionLiveness(expected) : null;
        var actualLive = useConditionMemory ? new FlowConditionLiveness(actual) : null;
        var seen = new HashSet<(int Expected, int Actual, int Memory, long Flags)>();
        var pending = new Stack<(int Expected, int Actual, int Memory, long Flags)>();
        pending.Push((expected.Entry, actual.Entry, 0, 0L));

        var aliased = useConditionMemory ? CollectAliasedVariables(expected, actual) : default;

        // 同一对节点在不同记忆下各走一遍：循环每一圈记下不同的条件时，记忆的组合会爆炸（十几个 case 各测自己的条件，
        // 多条记忆就是几万种组合、一百多万个状态）。一对节点出现的记忆超过上限就判「无法判定」——跑满状态上限也是这个结论，
        // 只是要几分钟。
        var memoriesPerPair = useConditionMemory ? new Dictionary<(int Expected, int Actual, long Flags), int>() : null;
        int Remember(int known, SemanticExpression condition, bool value, bool elsewhereInActual = false, bool elsewhereInExpected = false)
        {
            if (!useConditionMemory) return 0;
            // A synchronized test cannot read its own result. Keep the fact
            // only when another comparison on either side can use it.
            if (bits is not null && SemanticExpressionWalk.All(condition)
                .Any(node => node is SemanticExpression.Local local && bits.ContainsKey(local.Id))) return known;
            return actualLive!.TestCount(condition) > (elsewhereInActual ? 1 : 0)
                || expectedLive!.TestCount(condition) > (elsewhereInExpected ? 1 : 0)
                ? memory!.Remember(known, condition, value)
                : known;
        }

        while (pending.TryPop(out var state))
        {
            if ((seen.Count & 1023) == 0)
            {
                DecompilerCancellation.ThrowIfCancellationRequested();
            }

            var x = Settle(expected, state.Expected);
            var (y, flags) = bits is null
                ? (Settle(actual, state.Actual), 0L)
                : SettleFlags(actual, state.Actual, state.Flags, bits);
            var known = state.Memory;
            if (x == Spin || y == Spin)
            {
                if (x == Spin && y == Spin)
                {
                    continue;
                }

                return FlowResult.Mismatch("一侧是不做事的死循环，另一侧不是");
            }

            if (liveFlagMasks is not null)
            {
                flags &= liveFlagMasks[y];
            }

            if (known != 0)
            {
                known = memory!.RetainLive(known, x, y, expectedLive!, actualLive!);
            }

            if (!seen.Add((x, y, known, flags)))
            {
                continue;
            }

            if (seen.Count > MaximumPairs)
            {
                return FlowResult.Unknown("同步探索规模超限");
            }

            if (memoriesPerPair is not null)
            {
                var variants = memoriesPerPair[(x, y, flags)] = memoriesPerPair.GetValueOrDefault((x, y, flags)) + 1;
                if (variants > MaximumMemoriesPerPair)
                {
                    return FlowResult.Unknown("同一对节点的条件记忆组合超限");
                }
            }

            var left = expected.Nodes[x];
            var right = actual.Nodes[y];
            if (left.Kind == FlowKind.Stop && (expected.FromGraph || right.Kind == FlowKind.Stop))
            {
                continue;
            }

            // 越界守卫：CFG 的条件节点是跳转表的守卫，结构化体把守卫和分发合成了 switch。
            if (left.Kind == FlowKind.Condition
                && left.GuardDispatch >= 0
                && right.Kind == FlowKind.Switch)
            {
                var dispatch = Settle(expected, left.GuardDispatch);
                if (dispatch == Spin)
                {
                    return FlowResult.Mismatch("分发块是死循环");
                }

                pending.Push((dispatch, y, known, flags));
                continue;
            }

            if (IsVoidReturn(left) && right.Kind == FlowKind.End
                || left.Kind == FlowKind.End && IsVoidReturn(right)
                || left.Kind == FlowKind.End && right.Kind == FlowKind.End)
            {
                continue;
            }

            // 结构化一侧或期望一侧重测一个沿路判定过、操作数没变的纯条件：结果已定，只走那一臂。
            if (known != 0
                && right.Kind == FlowKind.Condition
                && right.Rememberable
                && !actual.Transfers.MayDiverge(y)
                && (left.Kind != FlowKind.Condition || Polarity(right.Condition!, left.Condition!) is null)
                && memory!.Recall(known, right.Condition!) is { } decided)
            {
                pending.Push((x, decided ? right.Next : right.FalseNext, known, flags));
                continue;
            }

            if (known != 0
                && left.Kind == FlowKind.Condition
                && left.Rememberable
                && !expected.Transfers.MayDiverge(x)
                && (right.Kind != FlowKind.Condition || Polarity(right.Condition!, left.Condition!) is null)
                && memory!.Recall(known, left.Condition!) is { } decidedLeft)
            {
                pending.Push((decidedLeft ? left.Next : left.FalseNext, y, known, flags));
                continue;
            }

            // 没有副作用的条件：两臂都和对面那一侧等价，这次测试就是多余的（if (c) W else W 与 W 相同）。
            // 两侧走到这里执行过的语句一一相同、状态相同：这一臂上 c 的真假同样记下，对面之后（操作数没被改写时）再测 c
            // 只走一致的那一臂——相同的首句提到 if 之前（先做 S 再测 c）就是这样的先后。
            if (left.Kind == FlowKind.Condition
                && left.Discardable
                && !expected.Transfers.MayDiverge(x)
                && (right.Kind != FlowKind.Condition || Polarity(right.Condition!, left.Condition!) is null))
            {
                pending.Push((left.Next, y, left.Rememberable ? Remember(known, left.Condition!, true, elsewhereInExpected: true) : known, flags));
                pending.Push((left.FalseNext, y, left.Rememberable ? Remember(known, left.Condition!, false, elsewhereInExpected: true) : known, flags));
                continue;
            }

            if (right.Kind == FlowKind.Condition
                && right.Discardable
                && !actual.Transfers.MayDiverge(y)
                && (left.Kind != FlowKind.Condition || Polarity(right.Condition!, left.Condition!) is null))
            {
                pending.Push((x, right.Next, right.Rememberable ? Remember(known, right.Condition!, true, elsewhereInActual: true) : known, flags));
                pending.Push((x, right.FalseNext, right.Rememberable ? Remember(known, right.Condition!, false, elsewhereInActual: true) : known, flags));
                continue;
            }

            if (left.Kind != right.Kind)
            {
                return FlowResult.Mismatch(
                    $"{Describe(left)} 对 {Describe(right)}：路径上执行的东西不同");
            }

            switch (left.Kind)
            {
                case FlowKind.Statement:
                    if (!SameStatement(left.Statement!, right.Statement!))
                    {
                        return FlowResult.Mismatch(
                            $"{left.Origin} 的语句 {Brief(left.Statement!)} 与另一侧的 {Brief(right.Statement!)} 不是同一句");
                    }

                    if (left.Statement is not (SemanticStatement.Return or SemanticStatement.Throw))
                    {
                        pending.Push((left.Next, right.Next, known == 0 ? 0 : memory!.After(known, right.Statement!, aliased), flags));
                    }

                    break;
                case FlowKind.Condition:
                    var condPure = right.Rememberable;
                    var nextMemoryTrue = condPure
                        ? Remember(known, right.Condition!, true, elsewhereInActual: true, elsewhereInExpected: true)
                        : known == 0 ? 0 : memory!.AfterExpression(known, right.Condition!, aliased);
                    var nextMemoryFalse = condPure
                        ? Remember(known, right.Condition!, false, elsewhereInActual: true, elsewhereInExpected: true)
                        : known == 0 ? 0 : memory!.AfterExpression(known, right.Condition!, aliased);
                    switch (Polarity(right.Condition!, left.Condition!))
                    {
                        case true:
                            pending.Push((left.Next, right.Next, nextMemoryTrue, flags));
                            pending.Push((left.FalseNext, right.FalseNext, nextMemoryFalse, flags));
                            break;
                        case false:
                            pending.Push((left.Next, right.FalseNext, nextMemoryFalse, flags));
                            pending.Push((left.FalseNext, right.Next, nextMemoryTrue, flags));
                            break;
                        default:
                            return FlowResult.Mismatch(
                                $"{left.Origin} 的条件与另一侧的条件不是同一个（或不是它的反面）");
                    }

                    break;
                case FlowKind.Switch:
                    var pairs = new List<(int Expected, int Actual)>();
                    if (SwitchPairs(left, right, pairs) is { } failure)
                    {
                        return failure;
                    }

                    var afterSwitch = known == 0 || IsPure(right.Selector!)
                        ? known
                        : memory!.AfterExpression(known, right.Selector!, aliased);
                    if (afterSwitch != 0)
                    {
                        foreach (var (match, _) in right.Cases)
                        {
                            if (!IsPure(match))
                            {
                                afterSwitch = memory!.AfterExpression(afterSwitch, match, aliased);
                            }
                        }
                    }

                    foreach (var (nextExpected, nextActual) in pairs)
                    {
                        pending.Push((nextExpected, nextActual, afterSwitch, flags));
                    }

                    break;
                case FlowKind.End:
                    break;
            }
        }

        return FlowResult.Equivalent;
    }

    private static long[] ComputeLiveFlagMasks(FlowModel model, Dictionary<int, int> bits)
    {
        var count = model.Nodes.Count;
        var gen = new long[count];
        var kill = new long[count];
        var live = new long[count];

        static long ReadBits(SemanticExpression? expr, Dictionary<int, int> flagBits)
        {
            if (expr is null) return 0L;
            var mask = 0L;
            foreach (var sub in SemanticExpressionWalk.All(expr))
            {
                if (sub is SemanticExpression.Local loc && flagBits.TryGetValue(loc.Id, out var b))
                {
                    mask |= 1L << b;
                }
            }

            return mask;
        }

        for (var i = 0; i < count; i++)
        {
            var node = model.Nodes[i];
            if (node.Kind == FlowKind.Statement
                && node.Statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: var val
                }
                && bits.TryGetValue(target.Id, out var kbit)
                && ConstantValue(val) is not null)
            {
                kill[i] = 1L << kbit;
                gen[i] = ReadBits(val, bits);
                continue;
            }

            var g = 0L;
            if (node.Statement is { } stmt)
            {
                foreach (var root in SemanticExpressionWalk.Roots(stmt))
                {
                    g |= ReadBits(root, bits);
                }
            }

            g |= ReadBits(node.Condition, bits);
            g |= ReadBits(node.Selector, bits);
            foreach (var (match, _) in node.Cases)
            {
                g |= ReadBits(match, bits);
            }

            gen[i] = g;
        }

        var changed = true;
        while (changed)
        {
            changed = false;
            for (var i = count - 1; i >= 0; i--)
            {
                var node = model.Nodes[i];
                var outMask = 0L;
                void AddSucc(int succ)
                {
                    if ((uint)succ < (uint)count)
                    {
                        outMask |= live[succ];
                    }
                }

                switch (node.Kind)
                {
                    case FlowKind.Statement:
                        if (node.Statement is not (SemanticStatement.Return or SemanticStatement.Throw))
                        {
                            AddSucc(node.Next);
                        }

                        break;
                    case FlowKind.Condition:
                        AddSucc(node.Next);
                        AddSucc(node.FalseNext);
                        AddSucc(node.GuardDispatch);
                        break;
                    case FlowKind.Switch:
                        AddSucc(node.Default);
                        foreach (var (_, target) in node.Cases)
                        {
                            AddSucc(target);
                        }

                        break;
                    case FlowKind.Jump:
                        AddSucc(node.Next);
                        break;
                }

                var next = gen[i] | (outMask & ~kill[i]);
                if (next != live[i])
                {
                    live[i] = next;
                    changed = true;
                }
            }
        }

        return live;
    }

    private static FlowResult? SwitchPairs(
        FlowNode left,
        FlowNode right,
        List<(int Expected, int Actual)> pending)
    {
        if (!SameExpression(left.Selector!, right.Selector!))
        {
            return FlowResult.Mismatch($"{left.Origin} 的 switch 选择子与另一侧不同");
        }

        // 取值全集：两边出现过的所有取值。每个取值在两边去向必须一致，没出现的取值走 default。
        var values = new List<SemanticExpression>();
        foreach (var (match, _) in left.Cases.Concat(right.Cases))
        {
            if (!values.Any(value => SameCase(value, match)))
            {
                values.Add(match);
            }
        }

        foreach (var value in values)
        {
            pending.Add((TargetOf(left, value), TargetOf(right, value)));
        }

        if (!left.DefaultUnreachable)
        {
            pending.Add((left.Default, right.Default));
        }

        return null;

        static int TargetOf(FlowNode node, SemanticExpression value)
        {
            foreach (var (match, target) in node.Cases)
            {
                if (SameCase(match, value))
                {
                    return target;
                }
            }

            return node.Default;
        }
    }

    private static bool IsVoidReturn(FlowNode node) =>
        node.Kind == FlowKind.Statement && node.Statement is SemanticStatement.Return { Value: null };

    private static string Describe(FlowNode node) =>
        node.Kind switch
        {
            FlowKind.Statement => $"{node.Origin}（{Brief(node.Statement!)}）",
            FlowKind.Condition => $"{node.Origin}（条件分叉 {BriefExpression(node.Condition!)}）",
            FlowKind.Switch => $"{node.Origin}（switch）",
            FlowKind.End => "方法末尾直落",
            _ => node.Origin
        };

    /// <summary>诊断用的语句简述：种类 + 赋值目标 / 调用名。</summary>
    private static string Brief(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign assign =>
                $"Assign({BriefExpression(assign.Target)} = {BriefExpression(assign.Value)})",
            SemanticStatement.Expression expression => $"Expression({BriefExpression(expression.Value)})",
            SemanticStatement.Return { Value: { } value } => $"Return({BriefExpression(value)})",
            _ => statement.GetType().Name
        };

    private static string BriefExpression(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local local => $"L{local.Id}",
            SemanticExpression.Parameter parameter => $"P{parameter.Index}",
            SemanticExpression.Constant constant => Convert.ToString(constant.Value, CultureInfo.InvariantCulture) ?? "null",
            SemanticExpression.Call call => $"{call.DisplayName}(…)",
            SemanticExpression.Binary binary => $"({BriefExpression(binary.Left)} {binary.Operator} {BriefExpression(binary.Right)})",
            _ => expression.GetType().Name
        };

    private static bool SameStatement(SemanticStatement left, SemanticStatement right)
    {
        if (ReferenceEquals(left, right))
        {
            return true;
        }

        return (left, right) switch
        {
            (SemanticStatement.Return a, SemanticStatement.Return b) => SameOptional(a.Value, b.Value),
            (SemanticStatement.Throw a, SemanticStatement.Throw b) =>
                a.IsRethrow == b.IsRethrow
                && a.RuntimeRaised == b.RuntimeRaised
                && SameExpression(a.Value, b.Value),
            (SemanticStatement.Assign a, SemanticStatement.Assign b) =>
                SameExpression(a.Target, b.Target) && SameExpression(a.Value, b.Value),
            (SemanticStatement.Expression a, SemanticStatement.Expression b) => SameExpression(a.Value, b.Value),
            _ => StructuralEquality.Equal(left, right)
        };
    }

    private static bool SameOptional(SemanticExpression? left, SemanticExpression? right) =>
        left is null ? right is null : right is not null && SameExpression(left, right);

    private static bool SameExpression(SemanticExpression left, SemanticExpression right) =>
        StructuralEquality.Equal(left, right);

    internal static bool SameCase(SemanticExpression left, SemanticExpression right)
    {
        if (SameExpression(left, right))
        {
            return true;
        }

        // case 值按 64 位整数的位比（Mono.Security BigInteger.op_Subtraction 的 0xFFFFFFFF_FFFFFFFF 曾在 IConvertible.ToInt64 里溢出，整个方法没反编译）。
        return SemanticConstants.TryInt64(left, out var a)
            && SemanticConstants.TryInt64(right, out var b)
            && a == b;
    }

    /// <summary>
    /// 结构化体的条件是块尾条件本身（<c>true</c>）还是它的反面（<c>false</c>），都不是时为 <c>null</c>。
    /// <see cref="StructuredStatementFactory.Negate"/> 剥 <c>!</c>、翻关系运算符、换 op_Equality / op_Inequality，
    /// 新包的 <c>!</c> 节点类型和证据可能与原节点不同，所以先把两边都化成“去掉所有 ! 之后的核 + 极性”再比。
    /// </summary>
    internal static bool? Polarity(SemanticExpression structured, SemanticExpression original)
    {
        if (SameExpression(structured, original))
        {
            return true;
        }

        if (SameExpression(structured, StructuredStatementFactory.Negate(original)))
        {
            return false;
        }

        var (left, leftPositive) = Strip(structured);
        var (right, rightPositive) = Strip(original);
        if (SameExpression(left, right))
        {
            return leftPositive == rightPositive;
        }

        // Negate(核) 化简后是“核的反面”：结构化条件若等于它，极性要再翻一次。
        var negated = Strip(StructuredStatementFactory.Negate(right));
        return SameExpression(left, negated.Core)
            ? leftPositive == (negated.Positive ^ rightPositive)
            : null;
    }

    private static (SemanticExpression Core, bool Positive) Strip(SemanticExpression expression)
    {
        var positive = true;
        while (expression is SemanticExpression.Unary { Operator: "!" } unary)
        {
            expression = unary.Operand;
            positive = !positive;
        }

        return (expression, positive);
    }
}

/// <summary>
/// 语句 / 表达式的结构相等：忽略证据（<c>Evidence</c>），<see cref="System.Collections.Immutable.ImmutableArray{T}"/>
/// 按元素比。记录类型自带的 <c>Equals</c> 比的是数组引用，resugaring 重建一份内容相同的调用实参就“不等”了；
/// 控制流闸门要问的是“还是不是同一句”，不是“是不是同一个对象”。
/// </summary>
internal static class StructuralEquality
{
    private static readonly System.Collections.Concurrent.ConcurrentDictionary<Type, System.Reflection.PropertyInfo[]> Properties = new();

    private static bool IsBoxedInteger(object? value) =>
        value is sbyte or byte or short or ushort or int or uint or long or ulong;

    private static bool OppositeSignedness(TypeConstraint left, TypeConstraint right) =>
        left is TypeConstraint.Integer { Signedness: var leftSign and not Signedness.Unknown }
        && right is TypeConstraint.Integer { Signedness: var rightSign and not Signedness.Unknown }
        && leftSign != rightSign;

    /// <summary>
    /// 同一个声明类型：一样，或一边是光定义（不带类型实参，结构化的、写在名字里的都没有）、另一边是它的实例。
    /// 两边都带实参时实参得一样——<c>List&lt;int&gt;</c> 与 <c>List&lt;string&gt;</c> 上的同名静态成员不是同一个。
    /// </summary>
    private static bool SameDeclaringType(Model.TypeKey left, Model.TypeKey right) =>
        left == right
        || (IsBareDefinition(left) || IsBareDefinition(right)) && Model.TypeKey.SameDefinition(left, right);

    private static bool IsBareDefinition(Model.TypeKey type) =>
        !type.IsConstructed && !(type.Name?.Contains('<', StringComparison.Ordinal) ?? false);

    public static bool Equal(object? left, object? right)
    {
        if (ReferenceEquals(left, right))
        {
            return true;
        }

        if (left is float lf && right is float rf)
        {
            return float.IsNaN(lf) && float.IsNaN(rf)
                || BitConverter.SingleToInt32Bits(lf) == BitConverter.SingleToInt32Bits(rf);
        }

        if (left is double ld && right is double rd)
        {
            return double.IsNaN(ld) && double.IsNaN(rd)
                || BitConverter.DoubleToInt64Bits(ld) == BitConverter.DoubleToInt64Bits(rd);
        }

        // 常数的装箱类型只是立即数从哪种寄存器、哪一趟来的痕迹（宽度记在 Type 上，Type 本来就不比）：
        // 同一个 `a[7]`，下标一处装成 int、一处装成 long，仍是同一个元素。整数按 64 位补码值比。
        if (IsBoxedInteger(left) && IsBoxedInteger(right))
        {
            return SemanticConstants.TryInt64(left, out var first)
                && SemanticConstants.TryInt64(right, out var second)
                && first == second;
        }

        if (left is null || right is null || left.GetType() != right.GetType())
        {
            return false;
        }

        // 字段键 / 方法键的声明类型有两种拼法：实例上解出来的带类型实参（`Nullable<Vector3>.value`），按位移从定义表查到的是光定义
        // （`Nullable`1.value`）。同一颗接收者上这两把键说的是同一个成员——g4 DOSpiral 的 `axis.GetValueOrDefault().x / .y / .z`
        // 三次读有两种拼法，按键自带的相等比不上，平方和认不回 `sqrMagnitude`。
        if (left is Model.FieldKey leftField && right is Model.FieldKey rightField)
        {
            return string.Equals(leftField.Name, rightField.Name, StringComparison.Ordinal)
                && (leftField.Token is null || rightField.Token is null || leftField.Token == rightField.Token)
                && SameDeclaringType(leftField.DeclaringType, rightField.DeclaringType);
        }

        if (left is Model.MethodKey leftMethod && right is Model.MethodKey rightMethod)
        {
            return leftMethod.Equals(rightMethod)
                || leftMethod.Equals(rightMethod with { DeclaringType = leftMethod.DeclaringType })
                    && SameDeclaringType(leftMethod.DeclaringType, rightMethod.DeclaringType);
        }

        // 结点上的 Type 一律不比（同一颗值在两处可以定成不一样的型），转换除外：转成什么、截到多宽就是这次运算本身。
        // `x as A` 与 `x as B`、截到 8 位与截到 16 位以前算同一个值，两个只差在这里的出口块会被并成一块。
        if (left is SemanticExpression.Unary leftConversion
            && right is SemanticExpression.Unary rightConversion
            && SemanticConversions.IsConversion(leftConversion.Operator)
            && (leftConversion.Operator != rightConversion.Operator
                || !SemanticConversions.SameTarget(leftConversion.Operator, leftConversion.Type, rightConversion.Type)))
        {
            return false;
        }

        // `default(A)` 与 `default(B)` 同理：内建没有操作数，是哪个类型的零值只写在 Type 上。
        if (left is SemanticExpression.RuntimeIntrinsic { Name: "Default" } leftDefault
            && right is SemanticExpression.RuntimeIntrinsic { Name: "Default" } rightDefault
            && !SemanticConversions.SameTarget(leftDefault.Type, rightDefault.Type))
        {
            return false;
        }

        // 涉及有符号/无符号差异的二元运算（序比较、右移、除模），两侧已知整数符号性相反时绝不等价。
        if (left is SemanticExpression.Binary leftBinary
            && right is SemanticExpression.Binary rightBinary
            && leftBinary.Operator == rightBinary.Operator
            && leftBinary.Operator is "<" or "<=" or ">" or ">=" or ">>" or "/" or "%" or "/u" or "%u"
            && (OppositeSignedness(leftBinary.Left.Type, rightBinary.Left.Type)
                || OppositeSignedness(leftBinary.Right.Type, rightBinary.Right.Type)))
        {
            return false;
        }

        // 只往语句 / 表达式 / 它们的集合里递归；其余（方法键、字段键、类型约束……）用自带的相等，
        // 避免顺着对象图一路走进环或庞然大物。lambda 体自己是一棵树，按自带相等比（通常是同一个对象）。
        var recurse = left is SemanticExpression or SemanticStatement or StructuredStatement
            or StructuredStatement.SwitchCase
            || left is System.Collections.IEnumerable and not string;
        if (!recurse || left is SemanticExpression.Lambda)
        {
            return left.Equals(right);
        }

        try
        {
            System.Runtime.CompilerServices.RuntimeHelpers.EnsureSufficientExecutionStack();
        }
        catch (InsufficientExecutionStackException)
        {
            return false;
        }

        var type = left.GetType();
        if (type.IsPrimitive || type.IsEnum || left is string || left is decimal)
        {
            return left.Equals(right);
        }

        if (left is System.Collections.IEnumerable leftItems && right is System.Collections.IEnumerable rightItems)
        {
            // 默认的 ImmutableArray 当空数组。
            if (type.IsGenericType
                && type.GetGenericTypeDefinition() == typeof(System.Collections.Immutable.ImmutableArray<>)
                && type.GetProperty("IsDefault")!.GetValue(left) is true
                    | type.GetProperty("IsDefault")!.GetValue(right) is true)
            {
                var leftEmpty = (bool)type.GetProperty("IsDefaultOrEmpty")!.GetValue(left)!;
                var rightEmpty = (bool)type.GetProperty("IsDefaultOrEmpty")!.GetValue(right)!;
                return leftEmpty && rightEmpty;
            }

            var leftEnumerator = leftItems.GetEnumerator();
            var rightEnumerator = rightItems.GetEnumerator();
            while (true)
            {
                var more = leftEnumerator.MoveNext();
                if (more != rightEnumerator.MoveNext())
                {
                    return false;
                }

                if (!more)
                {
                    return true;
                }

                if (!Equal(leftEnumerator.Current, rightEnumerator.Current))
                {
                    return false;
                }
            }
        }

        var properties = Properties.GetOrAdd(type, static key =>
            [.. key.GetProperties(System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.Public)
                .Where(property => property.CanRead
                    && property.GetIndexParameters().Length == 0
                    && !property.PropertyType.IsByRefLike
                    // SsaIdentity：局部的 SSA 身份记号（来源引擎认回 SSA 值用），不是这颗表达式「是什么」的一部分——
                    // 同一颗局部，降层造的结点带着它、后面的趟重建的结点没有。
                    // DeclaringInstance：完全由 Method 与 UsageInstance 派生（SemanticExpression.Call），避免绕过 MethodKey 的 SameDeclaringType 规则。
                    && property.Name is not ("Evidence" or "EqualityContract" or "Type" or "ParameterTypes" or "PreferredName" or "SsaIdentity" or "DeclaringInstance"))]);
        if (properties.Length == 0)
        {
            // 没有可比的属性：值类型 / 没有结构的类型，退回自带的相等。
            return left.Equals(right);
        }

        foreach (var property in properties)
        {
            if (!Equal(property.GetValue(left), property.GetValue(right)))
            {
                return false;
            }
        }

        return true;
    }
}
