using System.Collections.Immutable;
using System.Diagnostics;
using System.Text.RegularExpressions;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Structuring;

public sealed partial class ControlFlowStructurer
{
    private const int MaximumGotoCuts = 40;

    private const int MaximumSecondRoundCuts = 8;

    /// <summary>
    /// codegen 尾部合并会让一个方法里出现多层交叉汇合（多处源码共享同一段
    /// 「设文案 + 调用」尾巴）。每层要一条显式 goto，两轮组合搜索最多切两条，
    /// 大方法直接摊平。贪心阶段沿失败提示一条条切下去的步数上限。
    /// </summary>
    private const int MaximumGreedyCuts = 12;

    /// <summary>
    /// 切边搜索每次都要重建支配树与区域归约（实际复杂度为 <c>O(块数²)</c>）。大 CFG 上 40×16 次组合会把整个类型导出拖死，
    /// 而 jump table / 间接分支 / 状态机大 try-switch 本来就切不掉。给搜索一个硬上限，超额仍走支配树/显式控制流。
    /// 上限按工作量（每次归约记 <c>块数²</c>）而不是墙钟算：同一份输入在忙闲不同的机器上
    /// 必须得到同一份输出；中小图（≤120 块）仍拥有完整 100+ 次切边搜索能力，300+ 块大图在约 16 次高优尝试后优雅落到支配树。
    /// </summary>
    private const long CutSearchBudget = 1_500_000;

    /// <summary>区域归约的工作量折成预算单位的比例（见 ReductionSearch.ChargeEffort）。</summary>
    private const long EffortPerBudgetUnit = 64;

    public StructuredMethod Structure(
        SemanticMethod method,
        StructuringOptions? options = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        options ??= StructuringOptions.Default;
        var registry = (options.SwitchProvider as JumpTableSwitchProvider)?.Registry;
        // 前向常量传播等分析也必须看到 case 回边，否则首轮的常量会被当成整段循环的不变量。
        using var tableScope = Semantics.SemanticReachability.UseJumpTables(registry);
        var restoreOriginal = TerminalTailDuplication.CaptureJumpTables(method, registry);
        var plain = StructureCore(method, options, compareTrees: false, out var hasCompareTrees);
        WatchVariant("照 if", plain.Body);
        EffectsOfVariant("照 if", method, plain.Body);
        if (!hasCompareTrees)
        {
            return plain;
        }

        // 方法里有同一选择子上的比较树（见 CompareTreeSwitching）：照 switch 再做一遍，两份里取跳转更少、其次读起来更轻的。
        // 归约会改登记表里本方法的跳转表（尾巴复制给分发块换了目标）：第二遍从原样开始，最后留下的是被选中那一份的状态。
        var restorePlain = TerminalTailDuplication.CaptureJumpTables(method, registry);
        restoreOriginal();
        var switched = StructureCore(method, options, compareTrees: true, out _);
        WatchVariant("照 switch", switched.Body);
        EffectsOfVariant("照 switch", method, switched.Body);
        var methodEffects = StructuredEffects.Of(method);
        var plainLost = StructuredEffects.Lost(methodEffects, StructuredEffects.Of(plain.Body)).Count;
        var switchedLost = StructuredEffects.Lost(methodEffects, StructuredEffects.Of(switched.Body)).Count;
        var plainBroken = CountBrokenFlow(plain.Diagnostics);
        var switchedBroken = CountBrokenFlow(switched.Diagnostics);
        var prefers = switchedBroken < plainBroken
            || switchedBroken == plainBroken
                && (switchedLost < plainLost
                    || switchedLost == plainLost && PrefersCompareTrees(switched.Body, plain.Body));
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STRUCTURE") == "1")
        {
            Console.Error.WriteLine(
                $"[structure compare-trees] {method.Method} 照 switch：{switched.Fallback}、丢效果 {switchedLost}、goto {Gotos(switched.Body)}、调用 {Calls(switched.Body)}、标志 {Flags(switched.Body)}、大小 {Size(switched.Body)}；照 if：{plain.Fallback}、丢效果 {plainLost}、goto {Gotos(plain.Body)}、调用 {Calls(plain.Body)}、标志 {Flags(plain.Body)}、大小 {Size(plain.Body)} → {(prefers ? "照 switch" : "照 if")}");
        }

        if (prefers)
        {
            return switched;
        }

        restorePlain();
        return plain;
    }

    private static void EffectsOfVariant(string name, SemanticMethod method, StructuredStatement.Block body)
    {
        if (StructuredEffects.Trace && StructuredEffects.Lost(StructuredEffects.Of(method), StructuredEffects.Of(body)) is { Count: > 0 } lost)
        {
            Console.Error.WriteLine($"[effects 变体 {name}] {method.Method} 丢了：{string.Join(" ", lost)}");
        }
    }

    private static void WatchVariant(string name, StructuredStatement.Block body)
    {
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_WATCH") is { Length: > 0 } watched)
        {
            var text = StructuredDump.Render(body);
            var count = 0;
            for (var at = text.IndexOf(watched, StringComparison.Ordinal); at >= 0; at = text.IndexOf(watched, at + watched.Length, StringComparison.Ordinal))
            {
                count++;
            }

            Console.Error.WriteLine($"[watch 变体 {name}] 「{watched}」{count}");
        }
    }

    /// <summary>
    /// 照 switch 归约的那份比照 if 归约的那份好：goto 更少；一样多时读起来更轻（<see cref="Weight"/>）。
    /// 打平取照 if 的那份——那是原来的写法。
    /// </summary>
    internal static bool PrefersCompareTrees(StructuredStatement.Block switched, StructuredStatement.Block plain)
    {
        var mine = (Gotos(switched), Weight(switched));
        var other = (Gotos(plain), Weight(plain));
        return mine.CompareTo(other) < 0;
    }

    /// <summary>一个调用点在大小之外另算的分量。</summary>
    private const int CallWeight = 4;

    /// <summary>一个标志位在大小之外另算的分量。</summary>
    private const int FlagWeight = 16;

    /// <summary>按语句数打分的地方，一个标志位另算的句数（声明、各路赋值、判断；与 <see cref="FlagWeight"/> 按大小口径的分量相当）。</summary>
    private const int FlagStatements = 4;

    /// <summary>
    /// 读起来有多重：大小，每个调用点另加 <see cref="CallWeight"/>、每个标志位另加 <see cref="FlagWeight"/>。
    /// 调用点单独加码是因为同一次调用被抄进几条臂时大小几乎看不出来（见 <see cref="Calls"/>）；但不能让它压过大小——调用点少四处、
    /// 大小却翻一倍的那份不是更好（bdg BrickCardDetailDialog.GetAttributeName：调用 36 对 40、大小 195 对 106，按调用点优先就选了
    /// 半截 switch 加一串 if 的那份）。归约成没成不单看：退回支配树的那份 goto 消干净之后常常就是好的那份
    /// （g3 SimpleJSON JSONNode.Parse、I2 HindiFixer.Fix），它差在哪由标志位说（见 <see cref="Flags"/>）。
    /// </summary>
    private static int Weight(StructuredStatement.Block body) =>
        Size(body) + CallWeight * Calls(body) + FlagWeight * Flags(body);

    /// <summary>
    /// 只装真假常数的局部有几个（每次赋值都是 <c>true</c> / <c>false</c>）：那是拿变量记「走到了哪」——消 goto、支配树那一路留下的标志位。
    /// 读的人得跨着语句去对，比同样大小的直写重得多：Newtonsoft JavaScriptUtils.WriteEscapedJavaScriptString 照 switch 的那份退回支配树，
    /// 三个标志位、for 也没了，调用点却少八处、大小只多 11。源码里真有的布尔标志两份里都有，抵掉了。
    /// </summary>
    private static int Flags(StructuredStatement.Block body)
    {
        var constantOnly = new Dictionary<int, bool>();
        Collect(body);
        return constantOnly.Count(pair => pair.Value);

        void Collect(StructuredStatement statement)
        {
            if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } })
            {
                constantOnly[target.Id] = constantOnly.GetValueOrDefault(target.Id, true) && value is SemanticExpression.Constant { Value: bool };
            }

            foreach (var child in Nested(statement))
            {
                Collect(child);
            }
        }
    }

    private static IEnumerable<StructuredStatement> Nested(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block => block.Statements,
            StructuredStatement.If conditional => conditional.Else is { } otherwise ? [conditional.Then, otherwise] : [conditional.Then],
            StructuredStatement.While loop => [loop.Body],
            StructuredStatement.DoWhile loop => [loop.Body],
            StructuredStatement.For loop => [loop.Body],
            StructuredStatement.ForEach loop => [loop.Body],
            StructuredStatement.Using resource => [resource.Body],
            StructuredStatement.Switch selection => [.. selection.Cases.Select(item => (StructuredStatement)item.Body), selection.Default],
            StructuredStatement.Try guarded => [.. StructuredBlocks.Children(guarded)],
            _ => []
        };

    /// <summary>
    /// 调用点（含构造）的个数。同一次调用被抄进几条臂是最要紧的坏处：三个 case 各抄一份 <c>flag = "…".Equals(name)</c> 再 <c>if (flag)</c>，
    /// 对三句 <c>text = "…"</c> 接一次 <c>text.Equals(name)</c>——节点数只差一个，前者却多两处调用、还多一个标志位（bdg BrickModel.RefreshBricks）。
    /// </summary>
    private static int Calls(StructuredStatement.Block body) =>
        StructuredExpressionWalk.All(body).Count(node => node is SemanticExpression.Call or SemanticExpression.NewObject);

    /// <summary>写出来有多大：语句的个数加上里面表达式节点的个数。</summary>
    private static int Size(StructuredStatement.Block body) =>
        Statements(body) + StructuredExpressionWalk.All(body).Count();

    /// <summary>
    /// 语句的个数：控制语句自己算一句，return / throw 也算——每个 case 各抄一份的收尾要看得见，只数不是终结的语义语句时
    /// 每个 case 一句 return 的那份是「零句」（g2 LocalizeSlingshotUpgradeName 的字符串 switch 因此输给了按哈希的 switch）。
    /// break / continue / 标签只是写法，不算。
    /// </summary>
    private static int Statements(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block => block.Statements.Sum(Statements),
            StructuredStatement.If conditional => 1 + Statements(conditional.Then) + (conditional.Else is { } otherwise ? Statements(otherwise) : 0),
            StructuredStatement.While loop => 1 + Statements(loop.Body),
            StructuredStatement.DoWhile loop => 1 + Statements(loop.Body),
            StructuredStatement.For loop => 1 + Statements(loop.Body),
            StructuredStatement.ForEach loop => 1 + Statements(loop.Body),
            StructuredStatement.Using resource => 1 + Statements(resource.Body),
            StructuredStatement.Switch selection => 1 + selection.Cases.Sum(item => Statements(item.Body)) + Statements(selection.Default),
            StructuredStatement.Try guarded => 1 + StructuredBlocks.Children(guarded).Sum(Statements),
            StructuredStatement.Break or StructuredStatement.Continue or StructuredStatement.Label => 0,
            _ => 1
        };

    private static int Gotos(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Goto => 1,
            StructuredStatement.Block block => block.Statements.Sum(Gotos),
            StructuredStatement.If conditional => Gotos(conditional.Then) + (conditional.Else is { } otherwise ? Gotos(otherwise) : 0),
            StructuredStatement.While loop => Gotos(loop.Body),
            StructuredStatement.DoWhile loop => Gotos(loop.Body),
            StructuredStatement.For loop => Gotos(loop.Body),
            StructuredStatement.ForEach loop => Gotos(loop.Body),
            StructuredStatement.Using resource => Gotos(resource.Body),
            StructuredStatement.Switch selection => selection.Cases.Sum(item => Gotos(item.Body)) + Gotos(selection.Default),
            StructuredStatement.Try guarded => StructuredBlocks.Children(guarded).Sum(Gotos),
            _ => 0
        };

    private StructuredMethod StructureCore(
        SemanticMethod method,
        StructuringOptions options,
        bool compareTrees,
        out bool hasCompareTrees)
    {
        hasCompareTrees = false;
        var initialLocalSymbols = method.Locals.Symbols.Values.ToList();
        var switchRegistry = (options.SwitchProvider as JumpTableSwitchProvider)?.Registry;
        method = TerminatorNormalization.Apply(method, options.SwitchProvider);
        // end_catch 不会抛：它那条异常边与只经它可达的落地点先去掉，catch 臂才不再自成受保护段。
        method = EndCatchUnwindPruning.Apply(method, switchRegistry, deferPruning: options.SwitchProvider is not null && switchRegistry is null);
        method = Semantics.NonNullFlow.FoldProvenNullTests(method);
        method = Semantics.IntegerStrengthFolding.Apply(method).Method;
        // Preserve the reducibility fact before tail duplication.  The latter
        // may split a shared tail and make an originally irreducible dispatcher
        // look reducible to later resugaring passes; those passes still need to
        // know that the source CFG was a multi-entry SCC.
        var originalGraph = ControlFlowGraph.Build(method, options.SwitchProvider);
        // 正常边与异常边都到不了的块（折掉的类初始化 / once 标志慢路径）先剪掉：
        // 它们会以幽灵前驱的身份给环多出入口，也会骗尾巴复制给它们复制区域。
        var pruned = DeadBlockPruning.Apply(method, originalGraph, out var prunedDiagnostics);
        if (!ReferenceEquals(pruned, method))
        {
            method = pruned;
            originalGraph = ControlFlowGraph.Build(method, options.SwitchProvider);
        }

        // 循环里转手的 φ 拷贝（每条臂 next = cur、latch 上 cur = next）按干扰图并掉：
        // latch 块里只剩它们时，do-while / for 的回边形状才认得出来。只改局部编号，不动边。
        var coalesced = LocalCopyCoalescing.Apply(method, originalGraph);
        if (!ReferenceEquals(coalesced, method))
        {
            method = coalesced;
            originalGraph = ControlFlowGraph.Build(method, options.SwitchProvider);
        }

        // 机器层抄到前驱末尾的测试接回原来那块：测试块恢复成汇合点，一串 `if (bit) { write; r = true; }` 不再嵌套。
        var testsRejoined = DuplicatedTestRejoining.Apply(method);
        if (!ReferenceEquals(testsRejoined, method))
        {
            method = testsRejoined;
            originalGraph = ControlFlowGraph.Build(method, options.SwitchProvider);
        }

        // clang 跳转穿线绕过的汇合测试接回来：汇合点恢复成汇合点，后面的尾巴复制不必一段段地指数级抄写。
        var rejoined = ThreadedEdgeRejoining.Apply(method, originalGraph);
        if (!ReferenceEquals(rejoined, method))
        {
            method = rejoined;
            originalGraph = ControlFlowGraph.Build(method, options.SwitchProvider);
        }

        // 同一选择子上的比较树（稀疏 switch 编成的二分查找）收成一处多路分发：几条路共用的 case 体 / default 不再是一串 if 的交叉汇合。
        if (!compareTrees)
        {
            hasCompareTrees = CompareTreeSwitching.HasTrees(method, originalGraph, switchRegistry);
        }
        else if (CompareTreeSwitching.Apply(method, originalGraph, switchRegistry) is var switched && !ReferenceEquals(switched, method))
        {
            method = switched;
            originalGraph = ControlFlowGraph.Build(method, options.SwitchProvider);
        }

        // 短路求值的条件链（A 测 a、只有 A 一个前驱的 B 只测 b、两者共用一个出口）先收成 a || b / a && b：
        // 共用的出口不再是汇合点，后面的尾巴复制就不会把它抄成 `if (a) X; else if (b) X;`。
        var collapsed = CompoundConditionCollapsing.Apply(method, options.SwitchProvider);
        if (!ReferenceEquals(collapsed, method))
        {
            method = collapsed;
            originalGraph = ControlFlowGraph.Build(method, options.SwitchProvider);
        }

        var hoistedCopies = LandingCopyHoisting.Apply(method, originalGraph);
        if (!ReferenceEquals(hoistedCopies, method))
        {
            method = hoistedCopies;
            originalGraph = ControlFlowGraph.Build(method, options.SwitchProvider);
        }

        var unchanged = RedundantConstantAssignFolding.Apply(method);
        if (!ReferenceEquals(unchanged, method))
        {
            method = unchanged;
            originalGraph = ControlFlowGraph.Build(method, options.SwitchProvider);
        }

        var mergedHeaders = NestedLoopHeaderMerging.Apply(method, originalGraph);
        if (!ReferenceEquals(mergedHeaders, method))
        {
            method = mergedHeaders;
            originalGraph = ControlFlowGraph.Build(method, options.SwitchProvider);
        }

        var terminalsMerged = TerminalBlockMerging.Apply(method, originalGraph);
        if (!ReferenceEquals(terminalsMerged, method))
        {
            method = terminalsMerged;
            originalGraph = ControlFlowGraph.Build(method, options.SwitchProvider);
        }

        var forwarded = ForwardingBlockElimination.Apply(method, originalGraph);
        if (!ReferenceEquals(forwarded, method))
        {
            method = forwarded;
            originalGraph = ControlFlowGraph.Build(method, options.SwitchProvider);
        }

        // 局部合并及空跳转消除后，正常与异常路径共用的清理入口才直接可见。
        if (options.SwitchProvider is null || switchRegistry is not null)
        {
            using var tables = Semantics.SemanticReachability.UseJumpTables(switchRegistry);
            var folded = Semantics.FinallyHandlerFolding.FoldSharedCatchLocals(method);
            if (!ReferenceEquals(folded, method))
            {
                originalGraph = ControlFlowGraph.Build(folded, options.SwitchProvider);
                method = ForwardingBlockElimination.Apply(folded, originalGraph);
                if (!ReferenceEquals(method, folded))
                {
                    originalGraph = ControlFlowGraph.Build(method, options.SwitchProvider);
                }
            }

            var normalizedEh = NormalizeExceptionRegions(method, options);
            if (!ReferenceEquals(normalizedEh, method))
            {
                method = normalizedEh;
                originalGraph = ControlFlowGraph.Build(method, options.SwitchProvider);
            }
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STRUCTURE") == "1")
        {
            // 归约之前的块图（拷贝合并之后）：每块的语句与正常后继。
            Console.Error.WriteLine("[structure blocks]\n" + string.Join(
                "\n",
                method.Blocks.Select(block =>
                    $"B{block.Id} -> [{string.Join(",", originalGraph.Nodes.TryGetValue(block.Id, out var node) ? node.Successors.Select(edge => $"B{edge.Target}") : [])}]\n"
                    + StructuredDump.Render(StructuredStatementFactory.Block(
                        block.Statements.Select(statement => (StructuredStatement)new StructuredStatement.Semantic(statement, statement.Evidence)))))));
        }

        var originalIrreducible = ControlFlowAnalysis.Analyze(originalGraph).IsIrreducible;
        var jumpTableRegistry = options.SwitchProvider is JumpTableSwitchProvider jumpTables
            ? jumpTables.Registry
            : null;
        var restoreJumpTables = TerminalTailDuplication.CaptureJumpTables(method, jumpTableRegistry);
        var rawDuplicated = TerminalTailDuplication.Apply(method, jumpTableRegistry, switches: options.SwitchProvider);
        var rawDuplicatedBlockCount = rawDuplicated.Blocks.Count;
        var duplicated = PrepareCandidate(rawDuplicated, options);
        var graph = ControlFlowGraph.Build(duplicated, options.SwitchProvider);
        var analysis = ControlFlowAnalysis.Analyze(graph);
        var tailsOnly = false;
        var frugalChosen = false;
        string? tailsOnlyReason = null;
        if (!originalIrreducible && analysis.IsIrreducible)
        {
            // 复制前可约、复制后多入口：多入口是复制造出来的（工作链 / 中段重合段 / 穿进 case 的体
            // 被复制给了环外前驱），不是源码的形状。退回只撤销抛异常 / 返回尾巴的合并重跑——那两类区域
            // 封闭，复制只删边不加边，可约性保得住。复制改过的跳转表先恢复原样。
            restoreJumpTables();
            var rawTails = TerminalTailDuplication.Apply(method, jumpTableRegistry, tailsOnly: true, switches: options.SwitchProvider);
            rawDuplicatedBlockCount = rawTails.Blocks.Count;
            duplicated = PrepareCandidate(rawTails, options);
            graph = ControlFlowGraph.Build(duplicated, options.SwitchProvider);
            analysis = ControlFlowAnalysis.Analyze(graph);
            tailsOnly = true;
            tailsOnlyReason = "尾巴复制会把可约 CFG 变成多入口，改为只复制抛异常 / 返回尾巴。";
        }

        // 多入口的环（跳转穿线跳过了环头的判断，直接进环体）：把次入口到环头的那一段为环外前驱各复制一份，环只剩一个入口（受控节点分裂）。
        if (analysis.IsIrreducible
            && options.SplitIrreducibleEntries
            && Environment.GetEnvironmentVariable("IL2CPP_NODESPLIT") != "0"
            && IrreducibleEntrySplitting.Apply(duplicated, jumpTableRegistry) is { } split)
        {
            var splitCandidate = PrepareCandidate(split, options);
            var splitGraph = ControlFlowGraph.Build(splitCandidate, options.SwitchProvider);
            var splitAnalysis = ControlFlowAnalysis.Analyze(splitGraph);
            var commit = !splitAnalysis.IsIrreducible;
            if (!commit && splitGraph.IsValid && CountBrokenFlow(splitGraph.Diagnostics) <= CountBrokenFlow(graph.Diagnostics))
            {
                var beforeMetrics = MeasureIrreducibility(graph);
                var afterMetrics = MeasureIrreducibility(splitGraph);
                commit = afterMetrics.Components < beforeMetrics.Components
                    || (afterMetrics.Components == beforeMetrics.Components && afterMetrics.Nodes < beforeMetrics.Nodes);
            }

            if (commit)
            {
                duplicated = splitCandidate;
                graph = splitGraph;
                analysis = splitAnalysis;
            }
        }

        // 带 jump table 的方法照常尝试归约：区域归约器把它当成 N 路的 if 收成
        // 一条 switch。只有没解出表的间接分支才没法归约——那种目标未知，
        // 连边都建不出来。
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_DUPBLOCKS") == "1")
        {
            // 尾巴复制之后、归约之前的块图（只列正常后继与前驱数），看复制后还有哪些块多前驱。
            var incoming = graph.Nodes.Values
                .SelectMany(node => node.Successors.Select(edge => edge.Target).Distinct())
                .GroupBy(target => target)
                .ToDictionary(group => group.Key, group => group.Count());
            Console.Error.WriteLine("[structure duplicated]\n" + string.Join(
                "\n",
                duplicated.Blocks.Select(block =>
                    $"B{block.Id} preds={incoming.GetValueOrDefault(block.Id)} -> [{string.Join(",", graph.Nodes.TryGetValue(block.Id, out var node) ? node.Successors.Select(edge => $"B{edge.Target}").Distinct() : [])}]"
                    + $" {string.Join(" ; ", block.Statements.Select(statement => StructuredDump.Render(StructuredStatementFactory.Block([new StructuredStatement.Semantic(statement, statement.Evidence)])).Trim().Replace("\n", " ")))}")));
        }

        var reducible = IsReducible(graph, analysis, options);
        string? attemptFailure = null;
        var search = new ReductionSearch(FlowModel.OfGraph(graph, out _), cancellation: options.CancellationToken);
        var attempt = reducible
            ? TryReduce(graph, analysis, search, out attemptFailure)
            : null;
        // 全量复制归约成功（没有切边）时，若它比只拆抛异常 / 返回尾巴的版本多抄了工作链 / 薄汇合，也试一次精简版：
        // 两个都收得成、切边一样少时取抄得少的那个——更接近原来的代码量（源码在 switch 之后的公共收尾就不会被抄进每条臂）。
        SemanticMethod? leanProbe = null;
        if (!tailsOnly && attempt is { CutEdges: 0 })
        {
            var restoreBeforeProbe = TerminalTailDuplication.CaptureJumpTables(method, jumpTableRegistry);
            leanProbe = TerminalTailDuplication.Apply(method, jumpTableRegistry, tailsOnly: true, switches: options.SwitchProvider);
            restoreBeforeProbe();
        }

        var preferLean = leanProbe is not null && leanProbe.Blocks.Count < rawDuplicatedBlockCount;
        if (!tailsOnly && (attempt is null || attempt.CutEdges > 0 || preferLean))
        {
            // 全量复制后归约不了（或要靠显式 goto 才收得成）：工作链 / 薄汇合 / 中段重合段 / 穿进 case 的复制只为归约服务，
            // 有时正是它们把归约器带进了收错的形状（转移核对拒掉）或多出汇合边。只拆抛异常 / 返回尾巴的版本再归约一次，
            // 收得成而且 goto 更少就用它；否则仍用全量复制那一版——它撤销了更多尾部合并，
            // 后面的 goto 整理对它更熟。
            var restoreFull = TerminalTailDuplication.CaptureJumpTables(method, jumpTableRegistry);
            restoreJumpTables();
            var lean = PrepareCandidate(TerminalTailDuplication.Apply(method, jumpTableRegistry, tailsOnly: true, switches: options.SwitchProvider), options);
            var leanGraph = ControlFlowGraph.Build(lean, options.SwitchProvider);
            var leanAnalysis = ControlFlowAnalysis.Analyze(leanGraph);
            var leanSearch = new ReductionSearch(FlowModel.OfGraph(leanGraph, out _), cancellation: options.CancellationToken);
            // 仅当 leanAttempt 满足下方接受条件时才可能被采纳：
            // - attempt == null：任意切边数都可采纳；
            // - attempt.CutEdges == 0（preferLean）：仅接受 0 切边，无需跑切边搜索；
            // - attempt.CutEdges > 0：仅接受严格更少切边（< attempt.CutEdges）。
            // 若 leanGraph 与原 graph 拓扑完全同构且原 attempt 已失败，则无需把同一场切边搜索重跑一遍。
            var leanMaxCuts = attempt is null
                ? int.MaxValue
                : attempt.CutEdges == 0
                    ? 0
                    : attempt.CutEdges - 1;
            var leanAttempt = (attempt is null && SameGraphTopology(graph, leanGraph))
                ? null
                : IsReducible(leanGraph, leanAnalysis, options)
                    ? TryReduce(leanGraph, leanAnalysis, leanSearch, out _, leanMaxCuts)
                    : null;
            // 切边一样少时比的是归约结果真写出来的语句数：复制的块少，归约器自己照抄进各臂的出口 / continue 前奏可能更多。
            // 语句数也一样时再比跳转（break / continue / goto）：精简版常是把循环末尾抄进一条 `…; continue;` 路径、换掉全量版里按臂抄回的尾合并
            // （协程循环里各臂的 `SetNextStep()` 被 clang 并成一块，全量版每臂一份、yield 只有一份），源码不会在 continue 前把循环末尾再写一遍。
            if (leanAttempt is not null
                && (attempt is null
                    || leanAttempt.CutEdges < attempt.CutEdges
                    || preferLean
                        && leanAttempt.CutEdges == attempt.CutEdges
                        && (SemanticStatements(leanAttempt.Body) < SemanticStatements(attempt.Body)
                            || SemanticStatements(leanAttempt.Body) == SemanticStatements(attempt.Body)
                                && Jumps(leanAttempt.Body) <= Jumps(attempt.Body))))
            {
                duplicated = lean;
                graph = leanGraph;
                analysis = leanAnalysis;
                tailsOnly = true;
                search = leanSearch;
                tailsOnlyReason = attempt is null
                    ? "全量尾巴复制后归约不了，只复制抛异常 / 返回尾巴的版本可以归约。"
                    : leanAttempt.CutEdges < attempt.CutEdges
                        ? "只复制抛异常 / 返回尾巴的版本比全量复制少用显式 goto。"
                        : "只复制抛异常 / 返回尾巴的版本同样归约干净，且抄得更少。";
                reducible = true;
                attempt = leanAttempt;
                attemptFailure = null;
            }
            else
            {
                restoreFull();
            }
        }

        // 归约结果比 CFG 多出语句：尾巴复制、或多前驱的出口照抄进了各臂。再试一份只拆抛异常尾巴和小段返回尾巴、
        // 归约时出口也只抄小块的版本——共享的正文在源码里本来只写一次。切边不多于原版、语句更少才用它。
        // 还多就再试一份只抄 return 本身的（<c>if (p) { if (a) { X(); return; } Y(); } Tail();</c>，Singleton.Awake 的 OnAwake 只有一份）。
        // 前两份都归约不了时也试这两份：共享的收尾不抄，它就还是汇合点。try 之后那段以 return 收尾的续流被抄给了 try 里的几个前驱之后，
        // 受保护段有了两个互不后支配的出口（其实是同一段代码的两份），try 收不成——那正是抄出来的毛病，收得成的那份就用。
        foreach (var budget in new[] { FrugalExitCopyBudget, 0 })
        {
            if (attempt is not null && SemanticStatements(attempt.Body) <= PayloadStatements(method))
            {
                break;
            }

            var restoreChosen = TerminalTailDuplication.CaptureJumpTables(method, jumpTableRegistry);
            restoreJumpTables();
            var frugal = PrepareCandidate(
                TerminalTailDuplication.Apply(method, jumpTableRegistry, epilogueBudget: budget, switches: options.SwitchProvider),
                options);
            var frugalGraph = ControlFlowGraph.Build(frugal, options.SwitchProvider);
            var frugalAnalysis = ControlFlowAnalysis.Analyze(frugalGraph);
            var frugalSearch = new ReductionSearch(FlowModel.OfGraph(frugalGraph, out _), budget, options.CancellationToken);
            // 下方接受条件：attempt == null 时只认 0 切边（frugalAttempt.CutEdges == 0）；
            // attempt != null 时只认切边数不超过 attempt.CutEdges。按此上限裁剪无望被采纳的切边轮次，输出严格等价。
            var frugalMaxCuts = attempt is null ? 0 : attempt.CutEdges;
            var frugalAttempt = !frugalAnalysis.IsIrreducible && IsReducible(frugalGraph, frugalAnalysis, options)
                ? TryReduce(frugalGraph, frugalAnalysis, frugalSearch, out _, frugalMaxCuts)
                : null;
            // 还有没解开的读（`x = c ? typeof(A) : typeof(B)` 汇合之后读静态字段）时不省：抄进各臂类型才定得下来。
            // 归约不了时只收不靠显式 goto 的那种：要切边才收得成的未必比支配树形态好。
            if (frugalAttempt is not null
                && (attempt is null && frugalAttempt.CutEdges == 0
                    || attempt is not null
                        && frugalAttempt.CutEdges <= attempt.CutEdges
                        && CountGotos(frugalAttempt.Body) <= CountGotos(attempt.Body)
                        && SemanticStatements(frugalAttempt.Body) < SemanticStatements(attempt.Body)
                        && (budget != 0 || !StructuredExpressionWalk.All(frugalAttempt.Body).Any(node => node is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" }))
                        // 共用的尾巴读各臂定的值（`M(a, b)`，a、b 是汇合局部）时也不省：源码里多半是各臂各调一次，LLVM 把它们并到了一起。尾巴不读汇合局部才是源码就写一次的。
                        && (budget != 0 || MultiplyWritten(frugalAttempt.Body) <= MultiplyWritten(attempt.Body))))
            {
                tailsOnlyReason = attempt is null
                    ? "复制了收尾的两份都归约不了，共享的收尾不抄（按汇合点只写一次）的版本可以归约。"
                    : "共享的收尾正文按汇合点只写一次，比复制进各臂的版本少抄代码。";
                duplicated = frugal;
                graph = frugalGraph;
                analysis = frugalAnalysis;
                tailsOnly = true;
                frugalChosen = true;
                search = frugalSearch;
                attempt = frugalAttempt;
                reducible = true;
                attemptFailure = null;
            }
            else
            {
                restoreChosen();
            }
        }

        var undupped = method;
        method = duplicated;
        var diagnostics = method.Diagnostics.Items
            .Concat(prunedDiagnostics)
            .Concat(graph.Diagnostics)
            .ToList();
        if (tailsOnlyReason is { } why)
        {
            diagnostics.Add(new DecompilerDiagnostic(
                "STR_TAILDUP_TAILS_ONLY",
                DiagnosticSeverity.Info,
                why));
        }

        var hasGraphExceptionEdges = HasGraphExceptionEdges(graph);
        if (HasUnmodeledExceptionRegions(graph, options))
        {
            diagnostics.Add(new DecompilerDiagnostic(
                "STR_EH_UNSUPPORTED",
                DiagnosticSeverity.Warning,
                "SemanticMethod 尚无异常边与 handler 区域；EH 不做猜测并保留显式诊断。"));
        }

        if (graph.Nodes.Values.Any(node => node.Switch is not null))
        {
            diagnostics.Add(new DecompilerDiagnostic(
                "STR_SWITCH_EXPLICIT",
                DiagnosticSeverity.Info,
                "jump table 已通过 switch 接口接入，并以单次求值的显式转移保留。"));
        }

        if (analysis.IsIrreducible)
        {
            diagnostics.Add(new DecompilerDiagnostic(
                "STR_IRREDUCIBLE_CFG",
                DiagnosticSeverity.Warning,
                "检测到多入口强连通分量，不能恢复为自然循环。"));
        }

        var body = StructuredStatementFactory.Block([]);
        StructuringFallback fallback;
        ControlFlowCoverageReport report;
        if (!reducible)
        {
            attemptFailure = DescribeNotReducible(graph, analysis, options);
        }
        if (attempt is not null)
        {
            body = attempt.Body;
            report = attempt.Report;
            fallback = StructuringFallback.Structured;
            if (attempt.CutEdges > 0)
            {
                diagnostics.Add(new DecompilerDiagnostic(
                    "STR_REGION_GOTO_CUT",
                    DiagnosticSeverity.Info,
                    $"{attempt.CutEdges} 条汇合边改由显式 goto 承载后，其余控制流完成归约。"));
            }
        }
        else
        {
            if (attemptFailure is { } reason)
            {
                diagnostics.Add(new DecompilerDiagnostic(
                    "STR_REGION_REDUCTION_FAILED",
                    DiagnosticSeverity.Info,
                    reason));
            }

            // IL2CPP_TRACE_STRFAIL=1：整镜像导出时每个归约失败的方法打一行（方法、块数、失败原因），按原因分族普查。
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STRFAIL") == "1")
            {
                Console.Error.WriteLine($"[strfail] {method.Method}\tblocks={method.Blocks.Count}\t{attemptFailure ?? "(没有记录原因)"}");
            }

            diagnostics.Add(new DecompilerDiagnostic(
                "STR_REGION_FALLBACK",
                DiagnosticSeverity.Info,
                "CFG 无法完全归约为 sequence/if/自然循环，使用显式控制流。"));
            if (search.Rejected > 0)
            {
                diagnostics.Add(new DecompilerDiagnostic(
                    "STR_REGION_FLOW_REJECTED",
                    DiagnosticSeverity.Info,
                    $"区域归约产出 {search.Rejected} 份与 CFG 控制流不等价的结构，已丢弃。"));
            }

            (body, fallback, report) = BuildFallback(
                method,
                graph,
                analysis,
                options,
                diagnostics,
                search.Flow);
        }

        // 区域归约要靠切边（显式 goto 承载汇合边）才收得成时，支配树结构化常常好得多（循环嵌在支配者里，
        // 汇合只在真正的合流点）；两份都跑完 resugaring，取 goto 少的，平手留归约版。
        StructuredStatement.Block Resugar(StructuredStatement.Block body, StructuringFallback fallback, List<DecompilerDiagnostic> diagnostics)
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STRUCTURE") == "1")
            {
                Console.Error.WriteLine($"[structure reduced] {fallback}\n" + StructuredDump.Render(body));
            }

            if (options.EnableResugaring)
            {
                foreach (var sym in initialLocalSymbols)
                {
                    if (!method.Locals.Symbols.ContainsKey(sym.Id))
                    {
                        method.Locals.Declare(sym);
                    }
                }

                var allowSingleUseInlining = options.ResugaringPasses.Any(p => p is ExpressionInliningPass)
                    || options.PostNormalizePasses.Any(p => p is ExpressionInliningPass);
                var context = new StructuredResugaringContext(
                    method,
                    graph,
                    options.FieldLookup,
                    options.Enums,
                    options.Constructors,
                    options.DispatchResolver,
                    originalIrreducible,
                    options.Functions,
                    options.Callees)
                {
                    FuseParameterLocals = options.FuseParameterLocals,
                    AllowSingleUseInlining = allowSingleUseInlining
                };
                // IL2CPP_TRACE_STRUCTURE=1：每趟 resugaring 之后把树打到 stderr，
                // 用来定位是哪一趟把语句（比如循环 latch 的递增）弄丢了。
                var traceStructure = Environment.GetEnvironmentVariable("IL2CPP_TRACE_STRUCTURE") == "1";
                if (traceStructure)
                {
                    Console.Error.WriteLine(
                        "[structure diagnostics]\n"
                        + string.Join(
                            "\n",
                            diagnostics
                                .Where(item => item.Code.StartsWith("STR_", StringComparison.Ordinal))
                                .Select(item => $"{item.Code}: {item.Message}")));
                    Console.Error.WriteLine("[structure raw]\n" + StructuredDump.Render(body));
                }

                var guard = new PassGuard(fallback, context, diagnostics);
                body = LowerInaccessibleStructFields(body, context);
                foreach (var pass in options.ResugaringPasses)
                {
                    options.CancellationToken.ThrowIfCancellationRequested();
                    if (fallback == StructuringFallback.DominatorTree
                        && SkippedForDominatorTree(pass))
                    {
                        continue;
                    }

                    body = guard.Run(pass, body);
                    if (traceStructure)
                    {
                        Console.Error.WriteLine(
                            $"[structure {pass.GetType().Name}]\n" + StructuredDump.Render(body));
                    }
                }

                // 支配树产物：哪一趟把 goto 标签挪出作用域就撤回哪一趟（见 KeepLabelsInScope）。
                StructuredStatement.Block Late(IStructuredResugaringPass pass)
                {
                    options.CancellationToken.ThrowIfCancellationRequested();
                    var result = guard.Run(pass, body);
                    if (traceStructure)
                    {
                        Console.Error.WriteLine(
                            $"[structure {pass.GetType().Name}]\n" + StructuredDump.Render(result));
                    }

                    return result;
                }

                options.CancellationToken.ThrowIfCancellationRequested();
                body = LocalScopeNormalizer.Normalize(body, fallback, options.LocalBucket);
                if (traceStructure)
                {
                    Console.Error.WriteLine("[structure Normalize]\n" + StructuredDump.Render(body));
                }

                var jumpsBeforeElimination = HasJumps(body);
                if (!options.PostNormalizePasses.IsDefaultOrEmpty)
                foreach (var pass in options.PostNormalizePasses)
                {
                    options.CancellationToken.ThrowIfCancellationRequested();
                    switch (pass)
                    {
                        case RepairLabelScopeStagePass:
                            body = guard.Check("RepairLabelScope", body, RepairLabelScope(body));
                            break;

                        case GotoEliminationStagePass:
                        {
                            var eliminatedAny = false;
                            for (var round = 0; round < 3; round++)
                            {
                                var beforeRound = body;
                                body = Late(new StructuredGotoEliminationPass(relayOuterLoopJumps: true));
                                body = Late(new StructuredFlagLoopPass());
                                if (ReferenceEquals(beforeRound, body))
                                {
                                    break;
                                }

                                eliminatedAny = true;
                                body = Late(new StructuredLoopJumpPass());
                                body = Late(new GotoCleanupPass());
                                body = Late(new SwitchJoinBreakPass());
                                body = Late(new SwitchArmInliningPass());
                                body = Late(new GotoCleanupPass());
                                if (!HasJumps(body))
                                {
                                    break;
                                }
                            }

                            if (eliminatedAny || jumpsBeforeElimination && !HasJumps(body))
                            {
                                foreach (var followUp in GotoEliminationStagePass.PostEliminationSyntacticPasses)
                                {
                                    body = Late(followUp);
                                }
                            }

                            break;
                        }

                        case ParameterLocalFusionStagePass:
                            if (options.FuseParameterLocals)
                            {
                                body = ParameterLocalFusion.Apply(body);
                            }

                            break;

                        default:
                            body = Late(pass);
                            break;
                    }
                }

                // 局部函数声明从入口挪到调用点的公共块末尾（之后补声明时按这个位置算它体里用到的外层局部）。
                body = LocalFunctionPlacement.Apply(body);
                body = LowerInaccessibleStructFields(body, context);
                body = StructuredConstantLocalPropagationPass.FoldStackedIntegerOffsets(body);
                // 上面几十趟会复制共享尾巴、反转 skip-goto、收 foreach / using，局部的首次赋值
                // 可能已经挪进更深的块。按最终的树补声明，必须是最后一个结构步骤。
                body = LocalScopeNormalizer.NormalizeFinal(body, options.LocalBucket);
                // 声明都放好了：按引用返回的调用绑的局部换成 ref 局部的写法（此前一直是地址加访存，各趟才不会把经 ref 的写当成对局部的赋值）。
                body = RefLocalBinding.Apply(body, method.ReturnType, options.FieldLookup, method.Method.DeclaringType);
            }
            else
            {
                body = LocalScopeNormalizer.Normalize(body, fallback, options.LocalBucket);
                var fallbackContext = new StructuredResugaringContext(
                    method, graph, options.FieldLookup, options.Enums, options.Constructors, options.DispatchResolver, originalIrreducible, options.Functions);
                body = new StructuredConstantConditionPass().Rewrite(body, fallbackContext);
                body = new StructuredForEachPass().Rewrite(body, fallbackContext);
                body = new StructuredUsingPass().Rewrite(body, fallbackContext);
                body = LocalFunctionPlacement.Apply(body);
                body = LocalScopeNormalizer.NormalizeFinal(body, options.LocalBucket);
                // 声明都放好了：按引用返回的调用绑的局部换成 ref 局部的写法（此前一直是地址加访存，各趟才不会把经 ref 的写当成对局部的赋值）。
                body = RefLocalBinding.Apply(body, method.ReturnType, options.FieldLookup, method.Method.DeclaringType);
            }
            return body;
        }

        if (attempt is { CutEdges: > 0 } && !HasUnmodeledExceptionRegions(graph, options) && !hasGraphExceptionEdges)
        {
            var treeDiagnostics = new List<DecompilerDiagnostic>(diagnostics);
            var (treeBody, treeFallback, treeReport) = BuildFallback(
                method,
                graph,
                analysis,
                options,
                treeDiagnostics,
                search.Flow);
            if (treeFallback == StructuringFallback.DominatorTree && treeReport.IsComplete)
            {
                var regionDiagnostics = new List<DecompilerDiagnostic>(diagnostics);
                var regionBody = Resugar(body, fallback, regionDiagnostics);
                var treeResult = Resugar(treeBody, treeFallback, treeDiagnostics);
                if (CountGotos(treeResult) < CountGotos(regionBody))
                {
                    treeDiagnostics.Add(new DecompilerDiagnostic(
                        "STR_REGION_CUT_DOMTREE",
                        DiagnosticSeverity.Info,
                        $"区域归约要切 {attempt.CutEdges} 条边；支配树结构化的 goto 更少，改用它。"));
                    body = treeResult;
                    fallback = treeFallback;
                    report = treeReport;
                    diagnostics = treeDiagnostics;
                }
                else
                {
                    body = regionBody;
                    diagnostics = regionDiagnostics;
                }
            }
            else
            {
                body = Resugar(body, fallback, diagnostics);
            }
        }
        else if (attempt is { CutEdges: 0 }
            && !frugalChosen
            && !HasUnmodeledExceptionRegions(graph, options)
            && !hasGraphExceptionEdges
            && SemanticStatements(attempt.Body) > PayloadStatements(undupped)
            && !graph.Nodes.Values.Any(node => node.Switch is not null)
            && TailsOnlyAlternative(undupped, options) is { } lean)
        {
            // 全量复制零切边，却把汇合后的正文抄进了各个前驱（一串守卫子句之后的公共收尾被当成 || 的 then 复制、条件穿线后的汇合
            // 收尾被当成共享 epilogue 复制）。只拆小尾巴的节俭版区域归约要切边，按支配树结构化却常常一个 goto 都不剩、代码也少得多。
            // 三份都跑完 resugaring：没还原的残留少的优先，再比 goto、语义语句，都平手留全量版。
            var fullDiagnostics = new List<DecompilerDiagnostic>(diagnostics);
            var fullBody = Resugar(body, fallback, fullDiagnostics);
            var (fullMethod, fullGraph) = (method, graph);
            method = lean.Method;
            graph = lean.Graph;
            var leanDiagnostics = lean.Method.Diagnostics.Items
                .Concat(prunedDiagnostics)
                .Concat(lean.Graph.Diagnostics)
                .Append(new DecompilerDiagnostic(
                    "STR_TAILDUP_TAILS_ONLY",
                    DiagnosticSeverity.Info,
                    "全量复制把汇合后的正文抄进了各个前驱；只拆小尾巴的节俭版 goto 不多、代码更少。"))
                .ToList();
            var regionDiagnostics = new List<DecompilerDiagnostic>(leanDiagnostics);
            StructuredStatement.Block? leanRegion = null;
            if (lean.Attempt is { } leanAttempt)
            {
                regionDiagnostics.Add(new DecompilerDiagnostic(
                    "STR_REGION_GOTO_CUT",
                    DiagnosticSeverity.Info,
                    $"{leanAttempt.CutEdges} 条汇合边改由显式 goto 承载后，其余控制流完成归约。"));
                leanRegion = Resugar(leanAttempt.Body, StructuringFallback.Structured, regionDiagnostics);
            }

            var treeDiagnostics = new List<DecompilerDiagnostic>(leanDiagnostics);
            var (treeBody, treeFallback, treeReport) = BuildFallback(
                lean.Method,
                lean.Graph,
                lean.Analysis,
                options,
                treeDiagnostics,
                lean.Search.Flow);
            var leanTree = treeFallback == StructuringFallback.DominatorTree && treeReport.IsComplete
                ? Resugar(treeBody, treeFallback, treeDiagnostics)
                : null;
            var probe = new CSharpResidueProbe(method);
            // 残留：复制与否会改变 resugaring 认不认得出跨块的模式——类层级检查要先汇成 `depth && slot` 一个条件才收得成
            // `obj is T`，没汇成的就剩成 Il2CppIntrinsics.Invoke。
            // 语句数里一个 `while (true)` 记两句：条件丢在循环里至少多一句 `if (…) break;`，循环头上又少了条件。
            // ViewportVis.UpdateVis 三份语句数相同，full 那份把走完的出口连同收尾留在 `while (true)` 头上，另一份是 `for (…; i < corners.Length; …)`；
            // SpecialOffersManager.CalculateOfferTimer 的 full 那份多抄了一句收尾、换来 `for`，frugal 那份少一句、是 `while (true)`。
            // 源码本来就是 `while (true)` 的，几份一样，不受影响。
            // 标志位（只装真假常数、拿来记「走到了哪」的局部）按语句口径另记 FlagStatements 句：与 Weight 里 FlagWeight 按大小口径的分量相当。
            // 不记的话退回支配树那份靠几个合成标志「少几句」就赢（g2 LocaleFontSwitcher.GetFallbacksForLocale：四个标志、字符串 switch 没了）。
            (int Residue, int Gotos, int Statements, int Unbounded) Score(StructuredStatement.Block candidate) =>
                CountUnboundedLoops(candidate) is var unbounded
                    ? (probe.Count(candidate), CountGotos(candidate), SemanticStatements(candidate) + (2 * unbounded) + (FlagStatements * Flags(candidate)), unbounded)
                    : default;
            var best = (Body: fullBody, Fallback: fallback, Report: report, Diagnostics: fullDiagnostics, Lean: false, Score: Score(fullBody));
            var fullScore = best.Score;
            foreach (var candidate in new[]
                {
                    (Body: leanRegion, Fallback: StructuringFallback.Structured, Report: lean.Attempt?.Report ?? report, Diagnostics: regionDiagnostics),
                    (Body: leanTree, Fallback: treeFallback, Report: treeReport, Diagnostics: treeDiagnostics)
                })
            {
                if (candidate.Body is { } candidateBody && Score(candidateBody) is var score && score.CompareTo(best.Score) < 0)
                {
                    best = (candidateBody, candidate.Fallback, candidate.Report, candidate.Diagnostics, true, score);
                }
            }

            // IL2CPP_TRACE_TAILDUP=1：三份的 (残留, goto, 语义语句) 与选中的那份。
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_TAILDUP") == "1")
            {
                Console.Error.WriteLine(
                    $"[taildup choose] {method.Method} full={fullScore}"
                    + $" frugal={(leanRegion is null ? "-" : Score(leanRegion).ToString())}"
                    + $" tree={(leanTree is null ? "-" : Score(leanTree).ToString())}"
                    + $" → {(best.Lean ? best.Fallback.ToString() : "full")}");
            }

            body = best.Body;
            fallback = best.Fallback;
            report = best.Report;
            diagnostics = best.Diagnostics;
            if (!best.Lean)
            {
                lean.RestoreBefore();
                method = fullMethod;
                graph = fullGraph;
            }
        }
        else
        {
            body = Resugar(body, fallback, diagnostics);
        }

        if (!report.IsComplete)
        {
            diagnostics.Add(new DecompilerDiagnostic(
                "STR_EDGE_COVERAGE_FAILED",
                DiagnosticSeverity.Error,
                $"仍有 {report.MissingEdges.Length} 条 CFG 边未覆盖。"));
        }

        body = StructureNestedLambdas(body, options);
        // 显示类里缓存的 lambda（`<>9__N`）拆成局部之后读写都在内层 lambda 里：要等内层的体结构化完、捕获单元解回局部才看得见。
        body = StructuredCachedLambdaPass.Fold(body);
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STRUCTURE") == "1")
        {
            Console.Error.WriteLine("[structure final]\n" + StructuredDump.Render(body));
        }

        return new StructuredMethod(
            method.Method,
            method.IsStatic,
            method.ReturnType,
            method.Parameters,
            body,
            fallback,
            diagnostics.ToImmutableArray())
        {
            EdgeCoverage = report,
            Locals = method.Locals
        };
    }

    /// <summary>
    /// 每趟只改控制流形状的 resugaring（<see cref="IControlFlowRewrite"/>）的结果过一道闸：控制流必须和这趟之前的体相同（<see cref="FlowEquivalence"/>：
    /// 同样的语句按同样的顺序、同样的分叉极性、switch 每个取值去同样的地方），支配树产物还要
    /// 保证 goto 标签没被挪出作用域。不过关就撤回这一趟，保留改写前的体。
    /// 这是对下游改写“不确定时保持原样”的兜底：它们按局部形状推理，在循环 / switch / 共享标签交错时
    /// 会把 break / continue 绑到另一层、删掉落点、把跳转改落进后续。闸门管的是控制流，不管数据流；
    /// 含 try / foreach / using / dispatcher 的体建不了模型，那几趟照旧放行。改写语句内容或靠值域推理的趟
    /// （内联、for 恢复、枚举 / 区间 switch……）不在此列。
    /// </summary>
    private sealed class PassGuard(
        StructuringFallback fallback,
        StructuredResugaringContext context,
        ICollection<DecompilerDiagnostic> diagnostics)
    {
        private static readonly bool Trace =
            Environment.GetEnvironmentVariable("IL2CPP_TRACE_PASSCHECK") is "1" or "2";

        private FlowModel? _model;
        private StructuredStatement.Block? _modelBody;
        private string? _unsupported;

        /// <summary>IL2CPP_SKIP_PASS=A,B：跳过这几趟（敲掉一层看全量 diff，决定它该不该留）。</summary>
        private static readonly HashSet<string> SkippedPasses =
            [.. (Environment.GetEnvironmentVariable("IL2CPP_SKIP_PASS") ?? string.Empty).Split(',', StringSplitOptions.RemoveEmptyEntries)];

        /// <summary>IL2CPP_TRACE_WATCH=文本：每趟前后数结构化转储里这段文本出现几次，变了就报是哪一趟（追「哪一趟把这句弄丢了」）。</summary>
        private static readonly string? WatchedText = Environment.GetEnvironmentVariable("IL2CPP_TRACE_WATCH");

        private static int Occurrences(string text, string watched)
        {
            var count = 0;
            for (var at = text.IndexOf(watched, StringComparison.Ordinal); at >= 0; at = text.IndexOf(watched, at + watched.Length, StringComparison.Ordinal))
            {
                count++;
            }

            return count;
        }

        /// <summary>IL2CPP_TRACE_PASSTIME=1：报出改写本身或之后的闸门花了 100 毫秒以上的趟（几千语句的方法里找二次方的那一趟）。</summary>
        private static readonly bool TraceTime = Environment.GetEnvironmentVariable("IL2CPP_TRACE_PASSTIME") == "1";

        public StructuredStatement.Block Run(IStructuredResugaringPass pass, StructuredStatement.Block before)
        {
            if (!TraceTime)
            {
                return RunCore(pass, before);
            }

            var clock = Stopwatch.StartNew();
            var result = RunCore(pass, before);
            if (clock.ElapsedMilliseconds >= 100)
            {
                Console.Error.WriteLine($"[pass-time {pass.GetType().Name}] {clock.ElapsedMilliseconds}ms（改写 {_rewriteMilliseconds}ms）");
            }

            return result;
        }

        private long _rewriteMilliseconds;

        private StructuredStatement.Block RunCore(IStructuredResugaringPass pass, StructuredStatement.Block before)
        {
            if (SkippedPasses.Contains(pass.GetType().Name))
            {
                return before;
            }

            var rewriting = TraceTime ? Stopwatch.StartNew() : null;
            var after = pass.Rewrite(before, context);
            _rewriteMilliseconds = rewriting?.ElapsedMilliseconds ?? 0;
            if (ReferenceEquals(before, after) || StructuredEquality.SameStructureWithSameLeaves(before, after))
            {
                return before;
            }

            PassHits.Note(pass, before, after);
            var passName = pass.GetType().Name;
            if (!EffectGateOff && EnforceStrictEffects(pass))
            {
                var beforeCounts = StructuredEffects.CountsOf(before, allowSugar: false);
                var afterCounts = StructuredEffects.CountsOf(after, allowSugar: false);
                if (StructuredEffects.Lost(beforeCounts, afterCounts) is { Count: > 0 } lostStrict)
                {
                    if (StructuredEffects.Trace)
                    {
                        Console.Error.WriteLine($"[effects-revert {passName}] {context.Semantic.Method} 丢了：{string.Join(" ", lostStrict)}");
                    }

                    return Revert(passName, before, after, $"丢掉了可达副作用：{string.Join(" ", lostStrict)}", "副作用");
                }
            }
            else if (StructuredEffects.Trace && StructuredEffects.Lost(StructuredEffects.Of(before), StructuredEffects.Of(after)) is { Count: > 0 } lostEffects)
            {
                Console.Error.WriteLine($"[effects {passName}] {context.Semantic.Method} 丢了：{string.Join(" ", lostEffects)}");
            }

            if (WatchedText is { Length: > 0 } watched)
            {
                var was = Occurrences(StructuredDump.Render(before), watched);
                var now = Occurrences(StructuredDump.Render(after), watched);
                if (was != now)
                {
                    Console.Error.WriteLine($"[watch {pass.GetType().Name}] 「{watched}」{was} → {now}");
                    if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_WATCH_DUMP") == pass.GetType().Name)
                    {
                        Console.Error.WriteLine("[watch-before]\n" + StructuredDump.Render(before) + "\n[watch-after]\n" + StructuredDump.Render(after));
                    }
                }
            }

            if (LostDefinition(before, after) is { } lost)
            {
                return Revert(pass.GetType().Name, before, after, $"局部 {lost} 的定义丢了（还在被读，却一处写它的地方都没有了）", "数据流");
            }

            if (fallback == StructuringFallback.DominatorTree && !GotoLabelsAreInScope(after))
            {
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_DOMTREE") == "1")
                {
                    Console.Error.WriteLine($"[domtree] 撤回 {pass.GetType().Name}：把 goto 标签挪出了作用域");
                }

                return before;
            }

            // 改写把 goto 的标签挪进了跳转够不着的块（C# 不许跳进嵌套块）：能外提就外提，提不回原来的越域条数就撤回。
            if (GotoLabelScope.HasGoto(after))
            {
                var was = GotoLabelScope.CountViolations(before);
                if (GotoLabelScope.CountViolations(after) > was)
                {
                    var repaired = GotoLabelScope.Repair(after);
                    if (GotoLabelScope.CountViolations(repaired) > was)
                    {
                        return Revert(pass.GetType().Name, before, after, "goto 的标签被挪出了作用域");
                    }

                    after = repaired;
                }
            }

            return pass is IControlFlowRewrite and not IfJoinResugarPass { Mode: not IfJoinMode.Standard }
                ? Check(pass.GetType().Name, before, after)
                : after;
        }

        private StructuredStatement.Block? _writtenBody;
        private HashSet<int>? _written;
        private Dictionary<int, int>? _undefinedReads;
        private HashSet<int>? _unproven;
        private bool _unprovenSupported;

        /// <summary>IL2CPP_NO_DEFGATE=1：关掉数据流闸门（对照用）。</summary>
        private static readonly bool DefinitionGateOff = Environment.GetEnvironmentVariable("IL2CPP_NO_DEFGATE") == "1";

        /// <summary>IL2CPP_NO_EFFECTGATE=1：关掉副作用守卫闸门（对照用）。</summary>
        private static readonly bool EffectGateOff = Environment.GetEnvironmentVariable("IL2CPP_NO_EFFECTGATE") == "1";

        /// <summary>
        /// 纯控制流/分支/开关/合并改写趟绝不允许让任一非纯副作用签名整份消失：
        /// 语法糖折叠趟（foreach/using/lock/string-switch/initializer/inlined-value/EH）会合法将低层调用改写为高级语法，不走此严格闸门。
        /// </summary>
        private static bool EnforceStrictEffects(IStructuredResugaringPass pass) =>
            pass is (IControlFlowRewrite and not IfJoinResugarPass { Mode: IfJoinMode.WorkTailMerge })
                or SwitchBoundsGuardPass
                or StructuredEqualitySwitchPass
                or StructuredDecisionTreeSwitchPass
                or BooleanConjunctAssignPass
                or ExpressionInliningPass
                or StructuredConstantLocalPropagationPass;

        /// <summary>
        /// 数据流的闸门：改写之后有局部还在被读、却丢掉了唯一定义或某条到达路径上的支配/兄弟分支定义，
        /// 导致原先确定已赋值的读不再确定已赋值。给出那颗局部的编号；没有为 null。
        /// </summary>
        private int? LostDefinition(StructuredStatement.Block before, StructuredStatement.Block after)
        {
            if (DefinitionGateOff)
            {
                return null;
            }

            var cachedBefore = ReferenceEquals(_writtenBody, before);
            var writtenBefore = cachedBefore && _written is not null
                ? _written
                : LocalScopeNormalizer.WrittenLocals(before);
            var candidates = new HashSet<int>();
            foreach (var local in StructuredExpressionWalk.All(after).OfType<SemanticExpression.Local>())
            {
                if (writtenBefore.Contains(local.Id))
                {
                    candidates.Add(local.Id);
                }
            }

            int? lost = null;
            Dictionary<int, int>? nowUndefined = null;
            if (candidates.Count > 0)
            {
                var wasUndefined = cachedBefore && _undefinedReads is not null
                    ? _undefinedReads
                    : StructuredUndefinedReads.Count(before);
                nowUndefined = StructuredUndefinedReads.Count(after);
                foreach (var id in candidates.Order())
                {
                    if (nowUndefined.GetValueOrDefault(id) > wasUndefined.GetValueOrDefault(id))
                    {
                        lost = id;
                        break;
                    }
                }

                if (lost is null)
                {
                    HashSet<int> beforeUnproven;
                    bool beforeSupported;
                    if (cachedBefore && _unproven is not null)
                    {
                        beforeUnproven = _unproven;
                        beforeSupported = _unprovenSupported;
                    }
                    else
                    {
                        beforeUnproven = StructuredDefiniteAssignment.Unproven(before, writtenBefore, out beforeSupported);
                        _writtenBody = before;
                        _written = writtenBefore;
                        _undefinedReads = wasUndefined;
                        _unproven = beforeUnproven;
                        _unprovenSupported = beforeSupported;
                    }

                    if (beforeSupported)
                    {
                        var afterUnproven = StructuredDefiniteAssignment.Unproven(after, candidates, out var afterSupported);
                        if (afterSupported)
                        {
                            foreach (var id in candidates.Order())
                            {
                                if (afterUnproven.Contains(id) && !beforeUnproven.Contains(id))
                                {
                                    lost = id;
                                    break;
                                }
                            }
                        }
                    }
                }
            }

            if (lost is null)
            {
                _writtenBody = after;
                _written = LocalScopeNormalizer.WrittenLocals(after);
                _undefinedReads = nowUndefined;
                _unproven = null;
                _unprovenSupported = false;
            }

            return lost;
        }

        /// <summary>控制流和 <paramref name="before"/> 相同则收下 <paramref name="after"/>，否则保留 <paramref name="before"/>。</summary>
        public StructuredStatement.Block Check(
            string name,
            StructuredStatement.Block before,
            StructuredStatement.Block after)
        {
            if (ReferenceEquals(before, after))
            {
                return after;
            }

            if (!ReferenceEquals(_modelBody, before))
            {
                _model = FlowModel.OfBody(before, out _unsupported, out _);
                _modelBody = before;
            }

            var isBlockFlattening = name == nameof(BlockFlatteningPass);
            if (_model is null)
            {
                // 体里有 try / foreach / using，普通模型建不了。改写前后这些结构一一对应（先序同种同数）时，
                // 按位置编号把它们建成不透明分叉再比；若区域结构变化或等价性判不出（除纯摊平 BlockFlatteningPass 外），保守撤回。
                if (SameRegions(before, after))
                {
                    var regional = FlowEquivalence.CheckRewrite(before, after, NoFlags, modelRegions: true);
                    if (regional.IsMismatch)
                    {
                        return Revert(name, before, after, regional.Reason!);
                    }

                    if (regional.Verdict == FlowVerdict.Unknown && !isBlockFlattening)
                    {
                        return Revert(name, before, after, $"无法验证区域控制流等价性（{regional.Reason}）");
                    }

                    return after;
                }

                if (isBlockFlattening)
                {
                    return after;
                }

                return Revert(name, before, after, $"无法建模且区域结构发生变化（{_unsupported ?? "结构变化"}）");
            }

            var next = FlowModel.OfBody(after, out var unsupported, out var invalid);
            if (invalid is not null)
            {
                return Revert(name, before, after, invalid);
            }

            if (next is null)
            {
                if (isBlockFlattening)
                {
                    return after;
                }

                return Revert(name, before, after, $"改写后无法建模（{unsupported}）");
            }

            var result = FlowEquivalence.Compare(_model, next);
            if (result.IsMismatch)
            {
                return Revert(name, before, after, result.Reason!);
            }

            if (result.Verdict == FlowVerdict.Unknown && !isBlockFlattening)
            {
                return Revert(name, before, after, $"无法验证控制流等价性（{result.Reason}）");
            }

            _model = next;
            _modelBody = after;
            return after;
        }

        private static readonly IReadOnlySet<int> NoFlags = new HashSet<int>();

        /// <summary>两棵树里的 try / foreach / using 按先序同种同数。</summary>
        private static bool SameRegions(StructuredStatement.Block before, StructuredStatement.Block after)
        {
            var left = new List<string>();
            var right = new List<string>();
            Regions(before, left);
            Regions(after, right);
            return left.Count > 0 && left.SequenceEqual(right);
        }

        private static void Regions(StructuredStatement statement, List<string> output)
        {
            switch (statement)
            {
                case StructuredStatement.Try guarded:
                    var catches = guarded.AllCatches().ToList();
                    var fin = guarded.EffectiveFinally;
                    output.Add($"try:c{catches.Count}:f{(fin is not null ? 1 : 0)}");
                    Regions(guarded.Body, output);
                    foreach (var clause in catches)
                    {
                        Regions(clause.Body, output);
                    }

                    if (fin is not null)
                    {
                        Regions(fin, output);
                    }

                    break;
                case StructuredStatement.ForEach loop:
                    output.Add("foreach");
                    Regions(loop.Body, output);
                    break;
                case StructuredStatement.Using resource:
                    output.Add("using");
                    Regions(resource.Body, output);
                    break;
                case StructuredStatement.Block block:
                    foreach (var child in block.Statements)
                    {
                        Regions(child, output);
                    }

                    break;
                case StructuredStatement.If conditional:
                    Regions(conditional.Then, output);
                    if (conditional.Else is { } otherwise)
                    {
                        Regions(otherwise, output);
                    }

                    break;
                case StructuredStatement.While loop:
                    Regions(loop.Body, output);
                    break;
                case StructuredStatement.DoWhile loop:
                    Regions(loop.Body, output);
                    break;
                case StructuredStatement.For loop:
                    Regions(loop.Body, output);
                    break;
                case StructuredStatement.Switch selection:
                    foreach (var item in selection.Cases)
                    {
                        Regions(item.Body, output);
                    }

                    Regions(selection.Default, output);
                    break;
            }
        }

        private StructuredStatement.Block Revert(
            string name,
            StructuredStatement.Block before,
            StructuredStatement.Block after,
            string reason,
            string what = "控制流")
        {
            if (Trace)
            {
                Console.Error.WriteLine($"[pass-check] 撤回 {name}：{reason}");
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_PASSCHECK") == "2")
                {
                    Console.Error.WriteLine(
                        "[pass-check before]\n" + StructuredDump.Render(before)
                        + "\n[pass-check after]\n" + StructuredDump.Render(after));
                }
            }

            diagnostics.Add(new DecompilerDiagnostic(
                "STR_PASS_REVERTED",
                DiagnosticSeverity.Info,
                $"{name} 改变了{what}，已撤回：{reason}"));
            return before;
        }
    }

    /// <summary>
    /// 支配树产物不跑的两趟。它们按「摊平 goto」的线性布局推理，在合流标签挂在 switch /
    /// 循环之后的产物上会改错语义：
    /// <list type="bullet">
    /// <item><see cref="StructuredSharedGotoTailPass"/>：标签后紧跟另一个有入口的标签时把它当
    /// <c>continue</c>；抄进 goto 现场的 <c>continue</c> 也不看现场在哪层循环。</item>
    /// <item><see cref="SwitchJoinBreakPass"/>：表后几个标签按 CFG 互相可达就把跳到后面那个的
    /// case 收成 <c>break</c>（落到的是前面那个）；它造出的 switch <c>break</c> 又被
    /// <see cref="SwitchArmInliningPass"/> 当成「已跳走」，删掉 break 的落点。</item>
    /// </list>
    /// </summary>
    private static bool SkippedForDominatorTree(IStructuredResugaringPass pass) =>
        pass is GotoCleanupPass { SharedTailsOnly: true } or SwitchJoinBreakPass or StructuredLoopJumpPass;

    /// <summary>树里还有 goto 或标签。</summary>
    private static bool HasJumps(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Goto or StructuredStatement.Label => true,
            StructuredStatement.Block block => block.Statements.Any(HasJumps),
            _ => StructuredBlocks.Children(statement).Any(HasJumps)
        };

    /// <summary>
    /// resugaring 留下的作用域外 goto：能外提的标签外提（<see cref="GotoLabelScope.Repair"/>，只跨 if 臂和普通块，
    /// 保持语义）。越域条数下降才收；提不动的（标签在循环体、try 里，或已经随整段收拢消失）原样留下。
    /// </summary>
    internal static StructuredStatement.Block RepairLabelScope(StructuredStatement.Block body)
    {
        if (!GotoLabelScope.HasGoto(body))
        {
            return body;
        }

        var now = GotoLabelScope.CountViolations(body);
        if (now == 0)
        {
            return body;
        }

        var repaired = GotoLabelScope.Repair(body);
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STRUCTURE") == "1")
        {
            Console.Error.WriteLine(
                $"[structure label-scope] 作用域外 goto {now}→{GotoLabelScope.CountViolations(repaired)}");
        }

        return GotoLabelScope.CountViolations(repaired) < now ? repaired : body;
    }

    /// <summary>
    /// 尾部复制把汇合点拆开以后，φ 合并出来的同名变量在各份尾巴里其实各自独立：按到达定义拆开，
    /// 后面的单次使用内联才认得出每个临时只用一次。只改局部编号，不改块与边，跳转表映射不受影响。
    /// 使用 <see cref="Semantics.JointSolver.UnifiedTypeConstraintSolver.StaleByRefLocals"/> 与
    /// <see cref="Semantics.JointSolver.UnifiedTypeConstraintSolver.RetypeWebs"/> 进行多态与核心库上界重定型。
    /// </summary>
    internal static SemanticMethod SplitWebs(SemanticMethod method, StructuringOptions? options = null)
    {
        options ??= StructuringOptions.Default;
        var split = LocalWebSplitting.Apply(method, ControlFlowGraph.Build(method, options.SwitchProvider));
        if (ReferenceEquals(split, method))
        {
            return method;
        }

        split = Semantics.ArrayLocalRetyping.Apply(split, options.FieldLookup).Method;
        split = Semantics.JointSolver.UnifiedTypeConstraintSolver.StaleByRefLocals(split);
        split = Semantics.JointSolver.UnifiedTypeConstraintSolver.RetypeWebs(split, options.FieldLookup).Method;
        return split;
    }

    private static SemanticMethod PrepareCandidate(SemanticMethod method, StructuringOptions options)
    {
        var split = SplitWebs(method, options);
        return CanonicalizeMultiLatchLoops(split, options);
    }

    /// <summary>
    /// 带块图的 lambda（体里有真正的控制流）在外层结构化完成后递归结构化：同一套归约与 resugaring，
    /// 结果挂在 <see cref="SemanticExpression.Lambda.StructuredBody"/> 上供发射。嵌套 lambda 的图先于外层处理，
    /// 已有结构化体的不再重做。体里被写的外层局部在结构化期间当内存单元（<see cref="CapturedLocalCells"/>）。
    /// </summary>
    private StructuredStatement.Block StructureNestedLambdas(
        StructuredStatement.Block body,
        StructuringOptions options)
    {
        return StructuredExpressionMap.Map(
            body,
            expression =>
            {
                if (expression is not SemanticExpression.Lambda { Graph: { } graph, StructuredBody: null } lambda)
                {
                    return expression;
                }

                var bucket = SemanticLocalRenumbering.OwnBucket(graph);
                var enclosing = options.EnclosingBuckets.Add(options.LocalBucket);
                var encoded = CapturedLocalCells.Encode(graph, enclosing, out var cells);
                var structured = Structure(
                    encoded,
                    options with
                    {
                        HasExceptionRegions = false,
                        LocalBucket = bucket,
                        EnclosingBuckets = enclosing
                    }).Body;
                return lambda with { StructuredBody = CapturedLocalCells.Decode(structured, cells) };
            });
    }

    private static int CountBrokenFlow(ImmutableArray<DecompilerDiagnostic> diagnostics) =>
        diagnostics.IsDefaultOrEmpty
            ? 0
            : diagnostics.Count(item => item.Code is "STR_CFG_INDIRECT_UNRESOLVED" or "STR_CFG_UNREACHABLE");

    private static bool HasGraphExceptionEdges(ControlFlowGraph graph) =>
        graph.Nodes.Values.Any(node => node.Successors.Any(edge => edge.Kind == StructuredEdgeKind.Exception));

    private static bool HasUnmodeledExceptionRegions(ControlFlowGraph graph, StructuringOptions options) =>
        options.HasExceptionRegions && !HasGraphExceptionEdges(graph);

    private static (int Components, int Nodes) MeasureIrreducibility(ControlFlowGraph graph)
    {
        var normalDominators = ControlFlowAnalysis.ComputeNormalDominators(graph);
        var index = 0;
        var indexes = new Dictionary<int, int>();
        var lowLinks = new Dictionary<int, int>();
        var stack = new Stack<int>();
        var onStack = new HashSet<int>();
        var work = new Stack<(int Node, int[] Targets, int Next)>();
        var componentCount = 0;
        var nodeCount = 0;

        int[] ForwardTargets(int id) =>
            [.. graph.Nodes[id].NormalSuccessors
                .Select(edge => edge.Target)
                .Where(target => graph.Reachable.Contains(target)
                    && (!normalDominators.TryGetValue(id, out var doms) || !doms.Contains(target)))];

        void Enter(int node)
        {
            indexes[node] = lowLinks[node] = index++;
            stack.Push(node);
            onStack.Add(node);
            work.Push((node, ForwardTargets(node), 0));
        }

        foreach (var root in graph.Reachable.Order())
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

                var size = 0;
                int item;
                do
                {
                    item = stack.Pop();
                    onStack.Remove(item);
                    size++;
                }
                while (item != node);

                if (size >= 2)
                {
                    componentCount++;
                    nodeCount += size;
                }
            }
        }

        return (componentCount, nodeCount);
    }

    private static bool IsReducible(
        ControlFlowGraph graph,
        ControlFlowAnalysis analysis,
        StructuringOptions options) =>
        !HasUnmodeledExceptionRegions(graph, options)
        && !analysis.IsIrreducible
        && !graph.Reachable.Any(id =>
            graph.Nodes.TryGetValue(id, out var node)
            && node.Switch is null
            && StructuredStatementFactory.Terminator(node.Block) is SemanticStatement.IndirectBranch);

    /// <summary>
    /// 一次归约搜索（原图归约 + 切边组合 + 贪心切边）共用的状态：CFG 的转移模型（每个候选结构化体都拿它核对）
    /// 和确定性的工作量预算。
    /// </summary>
    private sealed class ReductionSearch(FlowModel? flow, int? exitCopyBudget = null, CancellationToken cancellation = default)
    {
        private long _remaining = CutSearchBudget;

        /// <summary>单方法时间预算：每次归约尝试、归约器每进一层序列都查（一次归约本身可能回溯很久）。</summary>
        public CancellationToken Cancellation { get; } = cancellation;

        /// <summary>CFG 的转移模型；含异常边等建不了模型时为空（不核对）。</summary>
        public FlowModel? Flow { get; } = flow;

        /// <summary>归约时多前驱出口最多抄几条可见语句进各臂；空为不限。</summary>
        public int? ExitCopyBudget { get; } = exitCopyBudget;

        /// <summary>被转移核对拒掉的归约结果数。</summary>
        public int Rejected { get; set; }

        public long Remaining => _remaining;

        public bool Exhausted => _remaining <= 0;

        /// <summary>再切一刀时把前面几刀放回图里、只留作标签（见 TryReduce 的第二遍）。</summary>
        public bool RelabelEarlierCuts { get; set; }

        public void Charge(ControlFlowGraph graph)
        {
            Cancellation.ThrowIfCancellationRequested();
            var blocks = Math.Max(graph.Reachable.Count, 1);
            _remaining -= (long)blocks * blocks;
        }

        /// <summary>
        /// 一次尝试实际花的工作量（<see cref="RegionStructurer.Effort"/>）超出按块数估的那部分也记上：正常方法每次尝试的工作量约是块数² 的
        /// 几倍以内，除以 64 后不多扣；病态的图（TipsManager.CheckPossibleCombines 一次 1764 万）几次就把预算用完，转支配树 / goto 的降级路线，
        /// 不再一路试到单方法时间预算把整个方法取消。
        /// </summary>
        public void ChargeEffort(ControlFlowGraph graph, long effort)
        {
            var blocks = Math.Max(graph.Reachable.Count, 1);
            _remaining -= Math.Max(0L, effort / EffortPerBudgetUnit - (long)blocks * blocks);
        }
    }

    /// <summary>精简版归约里多前驱出口最多照抄的可见语句数：<c>return x;</c>、一两句收尾写回。</summary>
    private const int FrugalExitCopyBudget = 2;

    /// <summary>方法各块的载荷语句数（不含转移）。</summary>
    private static int PayloadStatements(SemanticMethod method) =>
        method.Blocks.Sum(block => block.Statements.Count(statement => !StructuredStatementFactory.IsTerminator(statement)));

    /// <summary>结构化结果里的语义语句数：各臂、循环体、try / catch 体都算，复制出来的尾巴会多算。</summary>
    /// <summary>赋值不止一次的局部有几个（出 SSA 之后的汇合局部）。</summary>
    private static int MultiplyWritten(StructuredStatement.Block body) =>
        StructuredComponentwiseVectorPass.Count(body).Writes.Count(pair => pair.Value >= 2);

    /// <summary>结构化结果里的跳转语句数（break / continue / goto），各臂、循环体、try / catch 体都算。</summary>
    private static int Jumps(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Break or StructuredStatement.Continue or StructuredStatement.Goto => 1,
            StructuredStatement.Block block => block.Statements.Sum(Jumps),
            StructuredStatement.If conditional => Jumps(conditional.Then) + (conditional.Else is { } otherwise ? Jumps(otherwise) : 0),
            StructuredStatement.While loop => Jumps(loop.Body),
            StructuredStatement.DoWhile loop => Jumps(loop.Body),
            StructuredStatement.For loop => Jumps(loop.Body),
            StructuredStatement.ForEach loop => Jumps(loop.Body),
            StructuredStatement.Using resource => Jumps(resource.Body),
            StructuredStatement.Switch selection => selection.Cases.Sum(item => Jumps(item.Body)) + Jumps(selection.Default),
            StructuredStatement.Try guarded => guarded.AllBlocks().Sum(Jumps),
            _ => 0
        };

    private static int SemanticStatements(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: var inner } =>
                StructuredStatementFactory.IsTerminator(inner)
                || inner is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" } }
                    ? 0
                    : 1,
            StructuredStatement.Block block => block.Statements.Sum(SemanticStatements),
            StructuredStatement.If conditional => SemanticStatements(conditional.Then)
                + (conditional.Else is { } otherwise ? SemanticStatements(otherwise) : 0),
            StructuredStatement.While loop => SemanticStatements(loop.Body),
            StructuredStatement.DoWhile loop => SemanticStatements(loop.Body),
            StructuredStatement.For loop => SemanticStatements(loop.Body) + 2,
            StructuredStatement.ForEach loop => SemanticStatements(loop.Body),
            StructuredStatement.Using resource => SemanticStatements(resource.Body),
            StructuredStatement.Switch selection => selection.Cases.Sum(item => SemanticStatements(item.Body))
                + SemanticStatements(selection.Default),
            StructuredStatement.Try guarded => SemanticStatements(guarded.Body)
                + guarded.AllCatches().Sum(c => SemanticStatements(c.Body))
                + (guarded.EffectiveFinally is { } fin ? SemanticStatements(fin) : 0),
            _ => 0
        };

    private sealed record ReductionAttempt(
        StructuredStatement.Block Body,
        ControlFlowCoverageReport Report,
        int CutEdges);

    /// <param name="Attempt">区域归约结果；连切边都收不成时为空，只剩支配树那一份可比。</param>
    private sealed record TailsOnly(
        SemanticMethod Method,
        ControlFlowGraph Graph,
        ControlFlowAnalysis Analysis,
        ReductionSearch Search,
        ReductionAttempt? Attempt,
        Action RestoreBefore);

    /// <summary>
    /// 节俭版的那份图：只拆抛异常尾巴和可见载荷不超过 <see cref="FrugalExitCopyBudget"/> 句的返回尾巴，归约时出口也只抄小块。
    /// 它的区域归约零切边的情形前面按语句数已经比过，这里只在要切边或收不成时返回。可约才有意义。
    /// </summary>
    private static TailsOnly? TailsOnlyAlternative(SemanticMethod method, StructuringOptions options)
    {
        var registry = (options.SwitchProvider as JumpTableSwitchProvider)?.Registry;
        var restoreBefore = TerminalTailDuplication.CaptureJumpTables(method, registry);
        var frugal = PrepareCandidate(
            TerminalTailDuplication.Apply(method, registry, epilogueBudget: FrugalExitCopyBudget, switches: options.SwitchProvider),
            options);
        var graph = ControlFlowGraph.Build(frugal, options.SwitchProvider);
        var analysis = ControlFlowAnalysis.Analyze(graph);
        if (analysis.IsIrreducible || !IsReducible(graph, analysis, options))
        {
            restoreBefore();
            return null;
        }

        var search = new ReductionSearch(FlowModel.OfGraph(graph, out _), FrugalExitCopyBudget, options.CancellationToken);
        var attempt = TryReduce(graph, analysis, search, out _);
        if (attempt is { CutEdges: 0 })
        {
            restoreBefore();
            return null;
        }

        return new TailsOnly(frugal, graph, analysis, search, attempt, restoreBefore);
    }

    private static bool SameGraphTopology(ControlFlowGraph left, ControlFlowGraph right)
    {
        if (left.EntryBlock != right.EntryBlock
            || left.Reachable.Count != right.Reachable.Count
            || left.Nodes.Count != right.Nodes.Count)
        {
            return false;
        }

        foreach (var (id, leftNode) in left.Nodes)
        {
            if (!right.Nodes.TryGetValue(id, out var rightNode)
                || leftNode.Successors.Length != rightNode.Successors.Length
                || leftNode.Block.Statements.Length != rightNode.Block.Statements.Length)
            {
                return false;
            }

            for (var i = 0; i < leftNode.Successors.Length; i++)
            {
                if (leftNode.Successors[i].Target != rightNode.Successors[i].Target
                    || leftNode.Successors[i].Kind != rightNode.Successors[i].Kind)
                {
                    return false;
                }
            }
        }

        return true;
    }

    /// <summary>
    /// 先按原图归约；卡住就借 Ghidra 的做法——挑一条汇合边改成显式 goto，再从头归约。
    /// 一条 goto 换回整个方法的结构，比整份摊平成 goto/dispatcher 好得多。
    /// </summary>
    private static ReductionAttempt? TryReduce(
        ControlFlowGraph graph,
        ControlFlowAnalysis analysis,
        ReductionSearch search,
        out string? failure,
        int maxCuts = int.MaxValue)
    {
        var attempt = Reduce(graph, analysis, search, out failure);
        if (attempt is not null || maxCuts <= 0)
        {
            return attempt;
        }

        var firstRound = new List<(ControlFlowGraph Graph, ControlFlowAnalysis Analysis, string? Failure)>();
        foreach (var candidate in GotoCandidates(graph, analysis, failure))
        {
            if (search.Exhausted)
            {
                break;
            }

            if (TryCut(graph, candidate, search) is not { } cut)
            {
                continue;
            }

            if (Reduce(cut.Graph, cut.Analysis, search, out var cutFailure) is { } reduced)
            {
                return reduced;
            }

            if (firstRound.Count < MaximumSecondRoundCuts)
            {
                firstRound.Add((cut.Graph, cut.Analysis, cutFailure));
            }
        }

        if (maxCuts <= 1)
        {
            return null;
        }

        // 先按切边累积（第二刀之后前面几刀都不在图里）走第二轮和贪心；走不通、预算还有，再按「只摘最新一刀、前面几刀留作标签」重走一遍：
        // 前面那几刀的目标块被当成标签边界（区域不吞它），边本身还在图里照常归约。这是 ControlFlowGraph.Cut 修正之前唯一的走法，
        // 有的方法只有它收得成（Newtonsoft JContainer.MergeEnumerableContent 的四段 foreach），累积切边又能收成另一些
        // （g3 MenuShop.RefreshShop 以前退回支配树）。两种都要过同一道路径核对（FlowEquivalence）和边覆盖，结果都是对的。
        var failed = failure;
        if (SecondRoundAndGreedy() is { } accumulated)
        {
            return accumulated;
        }

        if (search.Exhausted)
        {
            return null;
        }

        search.RelabelEarlierCuts = true;
        try
        {
            return SecondRoundAndGreedy();
        }
        finally
        {
            search.RelabelEarlierCuts = false;
        }

        // 一条汇合边不够时再切一条。候选仍按原图失败原因里点名的块排序，
        // 避免被函数出口那十几条共享 return 边占满名额。
        // 不再为每个失败的切边再跑一遍 TryBuild：那只是给第二轮排序，代价却和归约本身一样。
        ReductionAttempt? SecondRoundAndGreedy()
        {
            foreach (var prior in firstRound)
            {
                var already = prior.Graph.CutEdges
                    .Select(edge => (edge.Source, edge.Target))
                    .ToHashSet();
                foreach (var candidate in GotoCandidates(
                             prior.Graph,
                             prior.Analysis,
                             prior.Failure ?? failed).Take(MaximumSecondRoundCuts))
                {
                    if (search.Exhausted)
                    {
                        return null;
                    }

                    if (already.Contains(candidate) || TryCut(prior.Graph, candidate, search) is not { } cut)
                    {
                        continue;
                    }

                    if (Reduce(cut.Graph, cut.Analysis, search, out _) is { } reduced)
                    {
                        return reduced;
                    }
                }
            }

            return maxCuts <= 2 ? null : TryGreedyCuts(firstRound, search);
        }
    }

    /// <summary>
    /// 多层尾部合并：一条条切下去，深挖而不是组合。组合搜索最多切两条，
    /// 大方法里多处源码共享同一段尾巴时，每层都要一条显式 goto，两条不够。
    /// 从每个能归约一步的起点分别贪心；每步沿当前失败原因点名的块切一条边，
    /// 只有失败点真正前移才接受，避免在无关边上原地打转。
    /// 步数与时间都有上限；到头仍不能归约就交回显式控制流。
    /// </summary>
    private static ReductionAttempt? TryGreedyCuts(
        IReadOnlyList<(ControlFlowGraph Graph, ControlFlowAnalysis Analysis, string? Failure)> starts,
        ReductionSearch search)
    {
        var count = starts.Count;
        if (count == 0)
        {
            return null;
        }

        var perStartBudget = Math.Max(1L, search.Remaining / count);
        foreach (var start in starts)
        {
            if (search.Exhausted)
            {
                return null;
            }

            if (GreedyFrom(start.Graph, start.Analysis, start.Failure, search, perStartBudget) is { } reduced)
            {
                return reduced;
            }
        }

        return null;
    }

    /// <param name="failure">起点那次归约失败的原因（第一轮切边时已经得到）。</param>
    private static ReductionAttempt? GreedyFrom(
        ControlFlowGraph graph,
        ControlFlowAnalysis analysis,
        string? failure,
        ReductionSearch search,
        long perStartBudget)
    {
        var trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_CUTS") == "1";
        var startRemaining = search.Remaining;
        var seen = new HashSet<string>(StringComparer.Ordinal);
        if (failure is { })
        {
            seen.Add(failure);
        }

        for (var round = 0; round < MaximumGreedyCuts && failure is { }; round++)
        {
            if (trace)
            {
                Console.Error.WriteLine(
                    $"[greedy {round}] cuts=[{string.Join(",", graph.CutEdges.Select(e => $"B{e.Source}->B{e.Target}"))}] failure={failure}");
            }

            if (search.Exhausted || startRemaining - search.Remaining >= perStartBudget)
            {
                return null;
            }

            // 被切的边仍留在 Edges 里（可达性不变），会被候选枚举再次选中。
            // 沿累积图贪心时必须排除它们，否则原地切同一条边。
            var already = graph.CutEdges
                .Select(edge => (edge.Source, edge.Target))
                .ToHashSet();
            (ControlFlowGraph Graph, ControlFlowAnalysis Analysis)? advanced = null;
            var advancedFailure = failure;
            foreach (var candidate in GotoCandidates(graph, analysis, failure).Take(16))
            {
                if (search.Exhausted || startRemaining - search.Remaining >= perStartBudget)
                {
                    return null;
                }

                if (already.Contains(candidate) || TryCut(graph, candidate, search) is not { } cut)
                {
                    continue;
                }

                if (Reduce(cut.Graph, cut.Analysis, search, out var cutFailure) is { } reduced)
                {
                    if (trace)
                    {
                        Console.Error.WriteLine(
                            $"[greedy {round}] cut B{candidate.Source}->B{candidate.Target} => 成功");
                    }

                    return reduced;
                }

                // 「推进」要求新失败是没见过的状态：文本相同或曾经出现过都算绕圈，
                // 在交叉汇合的几个失败点之间来回换刀口没有意义。
                if (advanced is null
                    && cutFailure is { } nextFailure
                    && seen.Add(nextFailure))
                {
                    if (trace)
                    {
                        Console.Error.WriteLine(
                            $"[greedy {round}] cut B{candidate.Source}->B{candidate.Target} => 推进 {nextFailure}");
                    }

                    advanced = cut;
                    advancedFailure = nextFailure;
                }
                else if (trace)
                {
                    Console.Error.WriteLine(
                        $"[greedy {round}] cut B{candidate.Source}->B{candidate.Target} => 无推进");
                }
            }

            if (advanced is not { } next)
            {
                return null;
            }

            graph = next.Graph;
            analysis = next.Analysis;
            failure = advancedFailure;
        }

        return null;
    }

    private static (ControlFlowGraph Graph, ControlFlowAnalysis Analysis)? TryCut(
        ControlFlowGraph graph,
        (int Source, int Target) candidate,
        ReductionSearch search)
    {
        var cut = graph.Cut(new HashSet<(int, int)> { candidate }, keepEarlierCuts: !search.RelabelEarlierCuts);
        if (ReferenceEquals(cut, graph))
        {
            return null;
        }

        var cutAnalysis = ControlFlowAnalysis.Analyze(cut);
        return cutAnalysis.IsIrreducible ? null : (cut, cutAnalysis);
    }

    /// <summary>
    /// 一次归约尝试：成功给结果；失败时 <paramref name="failure"/> 给出原因，供切边候选排序与贪心判「推进」。
    /// 以前失败后由 Reason 在同一张图上把整个归约再做一遍（再扣一次预算）才拿到原因：贪心阶段一半的预算花在重算上。
    /// </summary>
    private static ReductionAttempt? Reduce(
        ControlFlowGraph graph,
        ControlFlowAnalysis analysis,
        ReductionSearch search,
        out string? failure)
    {
        search.Charge(graph);
        var tracker = new EdgeCoverageTracker();
        var structurer = new RegionStructurer(graph, analysis, tracker, search.ExitCopyBudget, search.Cancellation);
        var built = structurer.TryBuild(out var body);
        search.ChargeEffort(graph, structurer.Effort);
        failure = structurer.FailureReason;
        if (!built)
        {
            return null;
        }

        body = GotoLabelCompletion.Apply(body, graph);

        // 归约整体成功、局部（switch 臂、循环体）却退成了 goto 时，失败原因不会进诊断；
        // 排查"为什么这段没收成结构"要靠这里。
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STRUCTURE") == "1"
            && structurer.FailureReason is { } notes)
        {
            Console.Error.WriteLine($"[structure region-notes] {notes}");
        }

        var report = tracker.VerifyReachable(graph);
        if (!report.IsComplete)
        {
            failure = DescribeCoverageReject(structurer, report);
            return null;
        }

        if (!GotoLabelsAreInScope(body))
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STRUCTURE") == "1")
            {
                Console.Error.WriteLine("[structure label-scope-reject]\n" + StructuredDump.Render(body));
            }

            failure = "归约结果含作用域外的 goto。";
            return null;
        }

        // **静默死循环闸（语义正确性优先）**：`while (true)` / `for (;;)` 体里没有任何
        // 离开循环的手段（break / goto / return / throw），而它**后面还有语句**——
        // 这种形状真实 C# 编译器不会产出（后面的语句是死代码，会被删掉）。
        // 出现它只说明结构化把循环的出口判定吞掉了（实测：环头被 `suppressedLoop` 抑制、
        // 走的普通块遍历，出口判定整块丢失，产物变成永不退出的循环）。
        // 边覆盖查不出来（边是齐的，丢的是**条件表达式**），所以在这里显式挡一道：
        // 判定失败 ⇒ 整份方法退回 label + goto（形状差但**语义对**）。判据只看结构，与脚本、
        // 类型名、Unity 版本无关。
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STRUCTURE") == "1")
        {
            Console.Error.WriteLine(
                $"[structure endless-check] silent={HasSilentEndlessLoop(body)}");
        }

        if (HasSilentEndlessLoop(body))
        {
            // 原因的口径同以前的 Reason：它不看死循环闸，接着做路径核对。
            failure = search.Flow is { } endlessFlow && FlowEquivalence.CheckBody(endlessFlow, body) is { IsMismatch: true } endlessCheck
                ? "归约结果路径核对不通过：" + endlessCheck.Reason
                : structurer.FailureReason;
            return null;
        }

        // 路径核对：边都认领了不等于每条路径都执行对了语句（汇合块被内层臂吃掉、切边在 goto 区域里
        // 没写出来、case 里的 break 只跳出 switch 却想跳出循环、do-while 的 continue 绕过 latch 条件……）。
        // 把结构化体降成转移图和 CFG 同步走一遍（FlowEquivalence），对不上就当这次归约失败，
        // 换切边、换支配树或退回显式控制流。
        if (search.Flow is { } flow
            && FlowEquivalence.CheckBody(flow, body) is { IsMismatch: true } check)
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STRUCTURE") == "1"
                || Environment.GetEnvironmentVariable("IL2CPP_TRACE_PATHCHECK") is "1" or "2")
            {
                Console.Error.WriteLine($"[structure path-check] {check.Reason}");
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_PATHCHECK") == "2")
                {
                    Console.Error.WriteLine(StructuredDump.Render(body));
                }
            }

            search.Rejected++;
            failure = "归约结果路径核对不通过：" + check.Reason;
            return null;
        }

        failure = null;
        return new ReductionAttempt(body, report, graph.CutEdges.Length);
    }

    /// <summary>
    /// C# 只允许跳到当前作用域或其外层的标签。切边生成的标签可能落在某条 if 臂里，
    /// 而跳转在臂外——这在 CFG 上讲得通，写成 C# 却是 CS0159。这种归约结果不能接受，
    /// 应换一条边再试；试不出来就退回显式控制流。
    /// </summary>
    internal static bool GotoLabelsAreInScope(StructuredStatement.Block body) =>
        GotoLabelScope.CountViolations(body) == 0;

    private static string DescribeNotReducible(
        ControlFlowGraph graph,
        ControlFlowAnalysis analysis,
        StructuringOptions options)
    {
        if (HasUnmodeledExceptionRegions(graph, options))
        {
            return "HasExceptionRegions，跳过归约。";
        }

        if (analysis.IsIrreducible)
        {
            return "CFG 不可约。";
        }

        var dangling = graph.Nodes.Values
            .Where(node =>
                node.Switch is null
                && StructuredStatementFactory.Terminator(node.Block)
                    is SemanticStatement.IndirectBranch)
            .Select(node => $"B{node.Block.Id}")
            .ToArray();
        if (dangling.Length > 0)
        {
            return "未挂 switch 的间接分支：" + string.Join("、", dangling);
        }

        return "CFG 不满足归约前置条件。";
    }

    private static string DescribeCoverageReject(
        RegionStructurer structurer,
        ControlFlowCoverageReport report)
    {
        var parts = new List<string>();
        if (structurer.FailureReason is { } reason)
        {
            parts.Add(reason);
        }

        if (structurer.HasUnresolvedGuard)
        {
            parts.Add("仍有未决 try 归约");
        }

        var missing = report.MissingEdges
            .Where(edge => edge.Kind != StructuredEdgeKind.Exception)
            .Take(12)
            .Select(edge => $"B{edge.Source}→B{edge.Target}({edge.Kind})")
            .ToArray();
        if (missing.Length > 0)
        {
            parts.Add("未覆盖普通边 " + string.Join("、", missing));
        }

        var missingException = report.MissingEdges
            .Where(edge => edge.Kind == StructuredEdgeKind.Exception)
            .Take(12)
            .Select(edge => $"B{edge.Source}→B{edge.Target}({edge.Kind})")
            .ToArray();
        if (missingException.Length > 0)
        {
            parts.Add("未覆盖异常边 " + string.Join("、", missingException));
        }

        if (!report.ExtraEdges.IsEmpty)
        {
            parts.Add(
                "多余边 "
                + string.Join(
                    "、",
                    report.ExtraEdges
                        .Take(8)
                        .Select(edge => $"B{edge.Source}→B{edge.Target}({edge.Kind})")));
        }

        return parts.Count == 0
            ? "归约覆盖核对未通过。"
            : string.Join("；", parts);
    }

    /// <summary>
    /// 可以改成 goto 的候选边：进入汇合点、且不是回边（切回边会毁掉循环）。
    /// 优先切靠后的汇合点、来自靠前的前驱，让 goto 尽量落在“提前退出”那一侧。
    /// </summary>
    private static IEnumerable<(int Source, int Target)> GotoCandidates(
        ControlFlowGraph graph,
        ControlFlowAnalysis analysis,
        string? hint = null)
    {
        var order = ReversePostOrder(graph);
        var hinted = HintedBlocks(hint);
        var nonBackNormalPreds = new Dictionary<int, int>();
        var loopDepth = new Dictionary<int, int>();
        foreach (var id in graph.Reachable)
        {
            var node = graph.Nodes[id];
            var count = 0;
            foreach (var pred in node.Predecessors)
            {
                if (pred.Kind != StructuredEdgeKind.Exception
                    && graph.Reachable.Contains(pred.Source)
                    && !IsBackEdge(pred, analysis))
                {
                    count++;
                }
            }

            nonBackNormalPreds[id] = count;
            loopDepth[id] = analysis.Loops.Values.Count(loop => loop.Nodes.Contains(id));
        }

        return graph.Reachable
            .SelectMany(id => graph.Nodes[id].NormalSuccessors)
            .Where(edge =>
                graph.Reachable.Contains(edge.Target)
                && order.ContainsKey(edge.Source)
                && order.ContainsKey(edge.Target)
                && nonBackNormalPreds.GetValueOrDefault(edge.Target) > 1
                && !IsBackEdge(edge, analysis))
            .OrderBy(edge => hinted.Contains(edge.Target) ? 0 : 1)
            .ThenBy(edge => edge.Kind is StructuredEdgeKind.SwitchCase or StructuredEdgeKind.SwitchDefault ? 1 : 0)
            .ThenBy(edge => analysis.Loops.ContainsKey(edge.Target) ? 1 : 0)
            .ThenBy(edge => loopDepth.GetValueOrDefault(edge.Target))
            .ThenByDescending(edge => order[edge.Target])
            .ThenBy(edge => order[edge.Source])
            .Select(edge => (edge.Source, edge.Target))
            .Distinct()
            .Take(MaximumGotoCuts);

        static bool IsBackEdge(
            StructuredControlFlowEdge edge,
            ControlFlowAnalysis analysis) =>
            analysis.Dominators.TryGetValue(edge.Source, out var dominators)
            && dominators.Contains(edge.Target);
    }

    private static readonly Regex HintedBlockPattern = new(
        @"B(\d+)",
        RegexOptions.CultureInvariant | RegexOptions.Compiled);

    private static HashSet<int> HintedBlocks(string? hint)
    {
        var found = new HashSet<int>();
        if (string.IsNullOrEmpty(hint))
        {
            return found;
        }

        foreach (Match match in HintedBlockPattern.Matches(hint))
        {
            if (int.TryParse(match.Groups[1].Value, out var id))
            {
                found.Add(id);
            }
        }

        return found;
    }

    private static Dictionary<int, int> ReversePostOrder(ControlFlowGraph graph)
    {
        var order = new Dictionary<int, int>();
        var visited = new HashSet<int>();
        var postOrder = new List<int>();
        var stack = new Stack<(int Block, int Index)>();
        stack.Push((graph.EntryBlock, 0));
        visited.Add(graph.EntryBlock);
        while (stack.Count > 0)
        {
            var (block, index) = stack.Pop();
            var successors = graph.Nodes[block].Successors;
            if (index < successors.Length)
            {
                stack.Push((block, index + 1));
                var next = successors[index].Target;
                if (graph.Nodes.ContainsKey(next) && visited.Add(next))
                {
                    stack.Push((next, 0));
                }

                continue;
            }

            postOrder.Add(block);
        }

        for (var index = 0; index < postOrder.Count; index++)
        {
            order[postOrder[index]] = postOrder.Count - 1 - index;
        }

        return order;
    }

    /// <summary>
    /// 找"体里没有出口、后面却还有语句"的 `while (true)` / `for (;;)`。
    ///
    /// 真实编译器不会产出这种形状（后面的语句是死代码，会被删掉），出现它说明结构化
    /// 丢了循环的出口判定。判据纯结构性，与脚本、类型名、Unity 版本无关。
    /// </summary>
    internal static bool HasSilentEndlessLoop(StructuredStatement statement) =>
        HasSilentEndlessLoop(statement, followed: false);

    private static bool HasSilentEndlessLoop(
        StructuredStatement statement,
        bool followed) =>
        statement switch
        {
            StructuredStatement.Block block => HasSilentEndlessLoopInList(block.Statements, followed),
            StructuredStatement.If conditional =>
                HasSilentEndlessLoop(conditional.Then, followed)
                || (conditional.Else is { } otherwise
                    && HasSilentEndlessLoop(otherwise, followed)),
            StructuredStatement.While loop => HasSilentEndlessLoop(loop.Body, followed: false),
            StructuredStatement.DoWhile loop => HasSilentEndlessLoop(loop.Body, followed: false),
            StructuredStatement.For loop => HasSilentEndlessLoop(loop.Body, followed: false),
            StructuredStatement.ForEach loop => HasSilentEndlessLoop(loop.Body, followed: false),
            StructuredStatement.Using resource => HasSilentEndlessLoop(resource.Body, followed),
            StructuredStatement.Switch selection =>
                selection.Cases.Any(item => HasSilentEndlessLoop(item.Body, followed))
                || (selection.Default is { } fallback
                    && HasSilentEndlessLoop(fallback, followed)),
            StructuredStatement.Try guarded =>
                guarded.AllBlocks().Any(block => HasSilentEndlessLoop(block, followed)),
            _ => false
        };

    /// <summary>
    /// 语句表里找"体里没有出口、但**后面还有代码**"的 `while (true)` / `for (;;)`。
    ///
    /// `followed` 表示这张语句表**之后**还有代码（外层块的后继、if 之后、方法后续），
    /// 于是表里最后一个【没有出口的】无限循环也会被封住——真实编译器不会产出这种形状
    /// （后面的语句是死代码，会被删掉）。
    /// </summary>
    private static bool HasSilentEndlessLoopInList(
        ImmutableArray<StructuredStatement> statements,
        bool followed)
    {
        for (var index = 0; index < statements.Length; index++)
        {
            var isLast = index == statements.Length - 1;
            var statement = statements[index];
            if ((statement is StructuredStatement.While whileLoop
                    && IsEndlessWhile(whileLoop)
                    && !StructuredStatementFactory.HasLoopExit(whileLoop.Body)
                 || statement is StructuredStatement.DoWhile doWhileLoop
                    && IsEndlessDoWhile(doWhileLoop)
                    && !StructuredStatementFactory.HasLoopExit(doWhileLoop.Body)
                 || statement is StructuredStatement.For forLoop
                    && IsEndlessFor(forLoop)
                    && !StructuredStatementFactory.HasLoopExit(forLoop.Body))
                && (followed || !isLast))
            {
                return true;
            }

            if (HasSilentEndlessLoop(statement, followed: followed || !isLast))
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsEndlessFor(StructuredStatement statement) =>
        statement is StructuredStatement.For loop
        && (loop.Condition is null || IsTrue(loop.Condition));

    private static bool IsEndlessWhile(StructuredStatement statement) =>
        statement is StructuredStatement.While loop
        && IsTrue(loop.Condition);

    private static bool IsEndlessDoWhile(StructuredStatement statement) =>
        statement is StructuredStatement.DoWhile loop
        && IsTrue(loop.Condition);

    /// <summary>条件是常量真的 while / do-while 有几个（不进 lambda）。</summary>
    private static int CountUnboundedLoops(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block => block.Statements.Sum(CountUnboundedLoops),
            StructuredStatement.If conditional => CountUnboundedLoops(conditional.Then)
                + (conditional.Else is { } otherwise ? CountUnboundedLoops(otherwise) : 0),
            StructuredStatement.While loop => (IsTrue(loop.Condition) ? 1 : 0) + CountUnboundedLoops(loop.Body),
            StructuredStatement.DoWhile loop => (IsTrue(loop.Condition) ? 1 : 0) + CountUnboundedLoops(loop.Body),
            StructuredStatement.For loop => CountUnboundedLoops(loop.Body),
            StructuredStatement.ForEach loop => CountUnboundedLoops(loop.Body),
            StructuredStatement.Using scope => CountUnboundedLoops(scope.Body),
            StructuredStatement.Switch selection => selection.Cases.Sum(item => CountUnboundedLoops(item.Body)) + CountUnboundedLoops(selection.Default),
            StructuredStatement.Try guarded => guarded.AllBlocks().Sum(CountUnboundedLoops),
            _ => 0
        };

    private static bool IsTrue(SemanticExpression condition) =>
        condition is SemanticExpression.Constant { Value: true }
        || condition is SemanticExpression.Constant { Value: sbyte or byte or short or ushort or int or uint or long or ulong } constant
            && Semantics.SemanticConstants.TryInt64(constant, out var value)
            && value != 0;

    private static int CountGotos(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Goto => 1,
            StructuredStatement.Block block => block.Statements.Sum(CountGotos),
            StructuredStatement.If conditional => CountGotos(conditional.Then)
                + (conditional.Else is { } otherwise ? CountGotos(otherwise) : 0),
            StructuredStatement.While loop => CountGotos(loop.Body),
            StructuredStatement.DoWhile loop => CountGotos(loop.Body),
            StructuredStatement.For loop => CountGotos(loop.Body),
            StructuredStatement.ForEach loop => CountGotos(loop.Body),
            StructuredStatement.Using scope => CountGotos(scope.Body),
            StructuredStatement.Switch selection => selection.Cases.Sum(item => CountGotos(item.Body)) + CountGotos(selection.Default),
            StructuredStatement.Try guarded => guarded.AllBlocks().Sum(CountGotos),
            _ => 0
        };

    private static (
        StructuredStatement.Block Body,
        StructuringFallback Fallback,
        ControlFlowCoverageReport Report) BuildFallback(
        SemanticMethod method,
        ControlFlowGraph graph,
        ControlFlowAnalysis analysis,
        StructuringOptions options,
        ICollection<DecompilerDiagnostic> diagnostics,
        FlowModel? flow)
    {
        // 可约图先按支配树结构化：循环、内联分支照常写，只有真正的合流点留 goto。
        // 不适用（不可约、带异常边、未解析间接分支）时照旧摊平成每块一个标签。
        if (!HasUnmodeledExceptionRegions(graph, options))
        {
            var treeCoverage = new EdgeCoverageTracker();
            var tree = DominatorTreeStructurer.TryBuild(
                method,
                graph,
                analysis,
                treeCoverage,
                out var skipped,
                options.LocalBucket);
            if (tree is not null
                && flow is not null
                && FlowEquivalence.CheckBody(flow, tree) is { IsMismatch: true } treeCheck)
            {
                skipped = "支配树产物与 CFG 控制流不等价：" + treeCheck.Reason;
                tree = null;
            }

            if (tree is not null)
            {
                diagnostics.Add(new DecompilerDiagnostic(
                    "STR_DOMTREE_STRUCTURED",
                    DiagnosticSeverity.Info,
                    "按支配树结构化：循环与单入口分支照常嵌套，合流点以 goto 进入。"));
                return (tree, StructuringFallback.DominatorTree, treeCoverage.VerifyReachable(graph));
            }

            diagnostics.Add(new DecompilerDiagnostic(
                "STR_DOMTREE_SKIPPED",
                DiagnosticSeverity.Info,
                skipped));
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_DOMTREE") == "1")
            {
                Console.Error.WriteLine($"[domtree] skip {method.Method}: {skipped}");
            }
        }

        var tracker = new EdgeCoverageTracker();
        var builder = new FallbackStructurer(method, graph, tracker);
        var result = builder.Build();
        if (flow is not null
            && FlowEquivalence.CheckBody(flow, result.Body) is { IsMismatch: true } gotoCheck)
        {
            // 最后一道退路与 CFG 不等价：模型或摊平器有 bug，没有更保守的结构可退，只能报出来。
            diagnostics.Add(new DecompilerDiagnostic(
                "STR_FLOW_MISMATCH",
                DiagnosticSeverity.Error,
                "显式控制流产物与 CFG 控制流不等价：" + gotoCheck.Reason));
        }

        return (result.Body, result.Kind, tracker.Verify(graph));
    }

    private enum DiscState : byte
    {
        Bottom = 0,
        Zero = 1,
        NonZero = 2,
        Top = 3
    }

    /// <summary>
    /// 异常区域受控节点分裂预处理（<c>SPEC.md §3.7.1</c>）：
    /// <list type="number">
    /// <item>正常续流与异常落地点共用的清理子图（Clang 合并的 <c>excPtr = 0</c> vs <c>excPtr != 0</c>）按前驱拆成 <c>H_normal</c> 与 <c>H_eh</c>；</item>
    /// <item>兼具落地点序言与用户条件分支的落地点拆出单入口主体块，消除 <c>B_a→H, B_b→H</c> 多入口撕裂；</item>
    /// <item>多臂异常分派共享的有界无环 C++ personality / post-catch 收尾按前驱拆开，使 <c>trueRegion ∩ falseRegion == ∅</c>。</item>
    /// </list>
    /// </summary>
    private static SemanticMethod NormalizeExceptionRegions(SemanticMethod method, StructuringOptions options)
    {
        if (!method.Blocks.Any(block => !block.ExceptionSuccessors.IsDefaultOrEmpty))
        {
            return method;
        }

        var current = method;
        for (var round = 0; round < 16; round++)
        {
            var changed = false;
            var splitCleanups = SplitSharedNormalExceptionCleanups(current);
            if (!ReferenceEquals(splitCleanups, current))
            {
                current = splitCleanups;
                var g = ControlFlowGraph.Build(current, options.SwitchProvider);
                var fwd = ForwardingBlockElimination.Apply(current, g);
                if (!ReferenceEquals(fwd, current))
                {
                    current = fwd;
                }

                changed = true;
            }

            var splitPads = SplitBranchingCatchLandingPads(current);
            if (!ReferenceEquals(splitPads, current))
            {
                current = splitPads;
                changed = true;
            }

            var splitTails = SplitSharedCatchDispatchTails(current, options);
            if (!ReferenceEquals(splitTails, current))
            {
                current = splitTails;
                changed = true;
            }

            if (!changed)
            {
                break;
            }
        }

        return current;
    }

    private static SemanticMethod SplitSharedNormalExceptionCleanups(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var landingPads = method.Blocks
            .Where(b => !b.ExceptionSuccessors.IsDefaultOrEmpty)
            .SelectMany(b => b.ExceptionSuccessors)
            .ToHashSet();
        if (landingPads.Count == 0)
        {
            return method;
        }

        var normalPreds = BuildNormalPredecessors(method);
        var candidateDiscriminators = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch cb
                && TryMatchDiscriminatorZeroBranch(cb, out var discId, out _, out var nonZeroTarget)
                && IsUnwindOrRethrowChain(nonZeroTarget, discId, blocks))
            {
                candidateDiscriminators.Add(discId);
            }
        }

        if (candidateDiscriminators.Count == 0)
        {
            return method;
        }

        var nextBlockId = blocks.Keys.Max() + 1;
        foreach (var discId in candidateDiscriminators.Order())
        {
            var outStates = ComputeDiscriminatorOutStates(method, blocks, landingPads, normalPreds, discId, out var assignedZeroAnywhereOutsidePad);
            foreach (var entry in method.Blocks)
            {
                var c = entry.Id;
                if (c == method.EntryBlockId
                    || !normalPreds.TryGetValue(c, out var preds)
                    || preds.Count == 0)
                {
                    continue;
                }

                var zeroPreds = new List<int>();
                var nonZeroPreds = new List<int>();
                var ambiguous = false;
                foreach (var p in preds)
                {
                    var state = outStates.GetValueOrDefault(p, DiscState.Bottom);
                    switch (state)
                    {
                        case DiscState.Zero:
                            zeroPreds.Add(p);
                            break;
                        case DiscState.NonZero:
                            nonZeroPreds.Add(p);
                            break;
                        case DiscState.Bottom:
                            break;
                        default:
                            ambiguous = true;
                            break;
                    }
                }

                // 仅当正常前驱皆确认为 Zero，且存在显式 NonZero 的异常侧前驱（或 c 自身为直接 LSDA cleanup 落地点且 discId 未在外层方法头预置为全局可跨越内层 catch 的 null 局部）时分裂。
                var isDirectCleanupPad = landingPads.Contains(c)
                    && nonZeroPreds.Count == 0
                    && !assignedZeroAnywhereOutsidePad(zeroPreds);
                if (ambiguous
                    || zeroPreds.Count == 0
                    || (!isDirectCleanupPad && nonZeroPreds.Count == 0))
                {
                    continue;
                }

                if (!TryCollectSharedCleanupSubgraph(
                        c,
                        discId,
                        blocks,
                        normalPreds,
                        landingPads,
                        out var region,
                        out var checkTargets))
                {
                    continue;
                }

                // 克隆 R_C -> R_normal 专供正常路径前驱（disc == 0 -> Branch(zeroTarget)）；
                // 原 R_C 留给异常路径（disc != 0 -> Branch(nonZeroTarget)）。
                var cloneMap = new Dictionary<int, int>(region.Count);
                foreach (var id in region.Order())
                {
                    cloneMap[id] = nextBlockId++;
                }

                var updated = new Dictionary<int, SemanticBlock>();
                var added = new List<SemanticBlock>(region.Count);
                foreach (var p in zeroPreds)
                {
                    var predBlock = updated.GetValueOrDefault(p, blocks[p]);
                    updated[p] = RedirectBlockTargets(predBlock, c, cloneMap[c]);
                }

                foreach (var id in region.Order())
                {
                    var orig = blocks[id];
                    if (checkTargets.TryGetValue(id, out var targets))
                    {
                        // 异常版：直接走向展开 / 再抛分支
                        updated[id] = ReplaceBlockTerminator(
                            orig,
                            new SemanticStatement.Branch(targets.NonZeroTarget, orig.Statements[^1].Evidence));

                        // 正常版：直接走向正常续流分支，内部普通/异常边若指向 R_C 内则重映射到克隆块
                        var normalCheck = ReplaceBlockTerminator(
                            orig,
                            new SemanticStatement.Branch(targets.ZeroTarget, orig.Statements[^1].Evidence));
                        added.Add(RemapRegionBlock(normalCheck, cloneMap[id], cloneMap));
                    }
                    else
                    {
                        added.Add(RemapRegionBlock(orig, cloneMap[id], cloneMap));
                    }
                }

                var rebuiltBlocks = method.Blocks
                    .Select(b => updated.GetValueOrDefault(b.Id, b))
                    .Concat(added)
                    .ToList();
                return Semantics.SemanticReachability.KeepReachable(
                    Semantics.SemanticReachability.WithBlocks(method, rebuiltBlocks),
                    new Dictionary<int, SemanticBlock>());
            }
        }

        return method;
    }

    private static Dictionary<int, DiscState> ComputeDiscriminatorOutStates(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlySet<int> landingPads,
        IReadOnlyDictionary<int, HashSet<int>> normalPreds,
        int discId,
        out Func<IReadOnlyList<int>, bool> assignedZeroOutsideDirectPredecessors)
    {
        _ = landingPads;
        var zeroAssignBlocks = new HashSet<int>();
        foreach (var b in method.Blocks)
        {
            foreach (var s in b.Statements)
            {
                if (s is SemanticStatement.Assign { Target: SemanticExpression.Local t, Value: var rhs }
                    && t.Id == discId
                    && IsZeroOrNullConstant(rhs))
                {
                    zeroAssignBlocks.Add(b.Id);
                }
            }
        }

        assignedZeroOutsideDirectPredecessors = directZeroPreds =>
            zeroAssignBlocks.Any(id => !directZeroPreds.Contains(id));

        var outState = new Dictionary<int, DiscState>();
        var queue = new Queue<int>();
        foreach (var block in method.Blocks)
        {
            outState[block.Id] = DiscState.Bottom;
            queue.Enqueue(block.Id);
        }

        while (queue.TryDequeue(out var id))
        {
            var block = blocks[id];
            var inState = DiscState.Bottom;
            if (id == method.EntryBlockId)
            {
                inState = DiscState.Top;
            }

            if (normalPreds.TryGetValue(id, out var preds))
            {
                foreach (var pred in preds)
                {
                    inState = JoinDisc(inState, outState.GetValueOrDefault(pred, DiscState.Bottom));
                }
            }

            var next = TransferDiscBlock(block, discId, inState, blocks);
            if (next != outState[id])
            {
                outState[id] = next;
                foreach (var succ in Semantics.SemanticReachability.StatementSuccessors(block))
                {
                    if (blocks.ContainsKey(succ))
                    {
                        queue.Enqueue(succ);
                    }
                }
            }
        }

        return outState;
    }

    private static DiscState JoinDisc(DiscState a, DiscState b) =>
        a == b ? a : a == DiscState.Bottom ? b : b == DiscState.Bottom ? a : DiscState.Top;

    private static DiscState TransferDiscBlock(
        SemanticBlock block,
        int discId,
        DiscState current,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var nonZeroLocals = new HashSet<int>();
        var zeroLocals = new HashSet<int>();
        foreach (var stmt in block.Statements)
        {
            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs })
            {
                var rhsState = ClassifyDiscRhs(rhs, discId, current, zeroLocals, nonZeroLocals);
                if (rhsState == DiscState.Zero)
                {
                    zeroLocals.Add(target.Id);
                    nonZeroLocals.Remove(target.Id);
                }
                else if (rhsState == DiscState.NonZero)
                {
                    nonZeroLocals.Add(target.Id);
                    zeroLocals.Remove(target.Id);
                }
                else
                {
                    zeroLocals.Remove(target.Id);
                    nonZeroLocals.Remove(target.Id);
                }

                if (target.Id == discId)
                {
                    current = rhsState;
                }
                else if (StructuredLocalWrites.Writes(stmt, discId))
                {
                    current = DiscState.Top;
                }
            }
            else if (StructuredLocalWrites.Writes(stmt, discId))
            {
                current = DiscState.Top;
            }
        }

        _ = blocks;
        return current;
    }

    private static DiscState ClassifyDiscRhs(
        SemanticExpression rhs,
        int discId,
        DiscState currentDisc,
        HashSet<int> zeroLocals,
        HashSet<int> nonZeroLocals)
    {
        switch (rhs)
        {
            case SemanticExpression.Constant { Value: null or false or 0 or 0L or 0U or 0UL }:
            case SemanticExpression.RuntimeIntrinsic { Name: "Default" or "default" }:
                return DiscState.Zero;

            case SemanticExpression.Constant { Value: true }:
                return DiscState.NonZero;

            case SemanticExpression.Constant c when Semantics.SemanticConstants.TryInt64(c, out var v):
                return v == 0 ? DiscState.Zero : DiscState.NonZero;

            case SemanticExpression.RuntimeIntrinsic
            {
                Name: StructuredCxxPersonality.CaughtExceptionName or StructuredCxxPersonality.CaughtWrapperName
            }:
                return DiscState.NonZero;

            case SemanticExpression.Call or SemanticExpression.RuntimeIntrinsic when StructuredCxxPersonality.IsBeginCatch(rhs):
                return DiscState.NonZero;

            case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [SemanticExpression.Local wrapper, ..] }
                when nonZeroLocals.Contains(wrapper.Id):
                return DiscState.NonZero;

            case SemanticExpression.Local loc:
                if (loc.Id == discId)
                {
                    return currentDisc;
                }

                if (zeroLocals.Contains(loc.Id))
                {
                    return DiscState.Zero;
                }

                if (nonZeroLocals.Contains(loc.Id))
                {
                    return DiscState.NonZero;
                }

                return DiscState.Top;

            case SemanticExpression.Unary { Operator: "cast" or "int_convert" or "uint_convert" or "zero_extend" or "sign_extend" or "bit_cast", Operand: var inner }:
                return ClassifyDiscRhs(inner, discId, currentDisc, zeroLocals, nonZeroLocals);

            default:
                return DiscState.Top;
        }
    }

    private static bool TryCollectSharedCleanupSubgraph(
        int entryId,
        int discId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, HashSet<int>> normalPreds,
        IReadOnlySet<int> landingPads,
        out HashSet<int> region,
        out Dictionary<int, (int ZeroTarget, int NonZeroTarget)> checkTargets)
    {
        region = [];
        checkTargets = [];
        var pending = new Queue<int>();
        pending.Enqueue(entryId);
        while (pending.TryDequeue(out var cur))
        {
            if (!region.Add(cur))
            {
                continue;
            }

            if (region.Count > 48 || !blocks.TryGetValue(cur, out var block) || block.Statements.IsDefaultOrEmpty)
            {
                return false;
            }

            // 区域内不得改写判别变量 discId
            foreach (var stmt in block.Statements)
            {
                if (StructuredLocalWrites.Writes(stmt, discId))
                {
                    return false;
                }
            }

            var term = block.Statements[^1];
            if (term is SemanticStatement.ConditionalBranch cb
                && TryMatchDiscriminatorZeroBranch(cb, out var testedId, out var zeroTarget, out var nonZeroTarget)
                && testedId == discId
                && zeroTarget != entryId
                && nonZeroTarget != entryId
                && IsUnwindOrRethrowChain(nonZeroTarget, discId, blocks))
            {
                checkTargets[cur] = (zeroTarget, nonZeroTarget);
                continue;
            }

            if (term is not SemanticStatement.Branch and not SemanticStatement.ConditionalBranch)
            {
                return false;
            }

            foreach (var succ in Semantics.SemanticReachability.StatementSuccessors(block))
            {
                if (succ == entryId)
                {
                    return false;
                }

                pending.Enqueue(succ);
            }
        }

        if (checkTargets.Count == 0)
        {
            return false;
        }

        // 所有退出目标必须在 R_C 之外；R_C 内部非入口节点只允许来自 R_C 的前驱且不得为外部落地点。
        foreach (var (_, (zeroT, nonZeroT)) in checkTargets)
        {
            if (region.Contains(zeroT) || region.Contains(nonZeroT))
            {
                return false;
            }
        }

        var localRegion = region;
        foreach (var id in localRegion)
        {
            if (id == entryId)
            {
                continue;
            }

            if (landingPads.Contains(id)
                && blocks.Values.Any(b => !localRegion.Contains(b.Id) && !b.ExceptionSuccessors.IsDefaultOrEmpty && b.ExceptionSuccessors.Contains(id)))
            {
                return false;
            }

            if (normalPreds.TryGetValue(id, out var preds) && preds.Any(p => !localRegion.Contains(p)))
            {
                return false;
            }
        }

        return IsSubgraphAcyclic(region, blocks);
    }

    private static bool TryMatchDiscriminatorZeroBranch(
        SemanticStatement.ConditionalBranch branch,
        out int discId,
        out int zeroTarget,
        out int nonZeroTarget)
    {
        discId = -1;
        zeroTarget = -1;
        nonZeroTarget = -1;
        var cond = UnwrapBoolCondition(branch.Condition, out var inverted);
        switch (cond)
        {
            case SemanticExpression.Binary { Operator: "==" or "!=", Left: var left, Right: var right } bin:
            {
                SemanticExpression? subject = null;
                if (IsZeroOrNullConstant(right))
                {
                    subject = left;
                }
                else if (IsZeroOrNullConstant(left))
                {
                    subject = right;
                }

                if (UnwrapTrivialLocal(subject) is not { } loc)
                {
                    return false;
                }

                discId = loc.Id;
                var zeroWhenTrue = (bin.Operator == "==") ^ inverted;
                zeroTarget = zeroWhenTrue ? branch.TrueBlock : branch.FalseBlock;
                nonZeroTarget = zeroWhenTrue ? branch.FalseBlock : branch.TrueBlock;
                return zeroTarget != nonZeroTarget;
            }

            case SemanticExpression.Local boolLoc:
                discId = boolLoc.Id;
                zeroTarget = inverted ? branch.TrueBlock : branch.FalseBlock;
                nonZeroTarget = inverted ? branch.FalseBlock : branch.TrueBlock;
                return zeroTarget != nonZeroTarget;

            default:
                return false;
        }
    }

    private static SemanticExpression UnwrapBoolCondition(SemanticExpression expr, out bool inverted)
    {
        inverted = false;
        var cur = expr;
        while (cur is SemanticExpression.Unary { Operator: "!" or "logical_not", Operand: var inner })
        {
            inverted = !inverted;
            cur = inner;
        }

        return cur;
    }

    private static SemanticExpression.Local? UnwrapTrivialLocal(SemanticExpression? expr)
    {
        var cur = expr;
        while (cur is SemanticExpression.Unary
               {
                   Operator: "cast" or "int_convert" or "uint_convert" or "zero_extend" or "sign_extend" or "bit_cast",
                   Operand: var inner
               })
        {
            cur = inner;
        }

        return cur as SemanticExpression.Local;
    }

    private static bool IsZeroOrNullConstant(SemanticExpression expr) =>
        expr is SemanticExpression.Constant { Value: null or false or 0 or 0L or 0U or 0UL }
        || expr is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "default" }
        || (expr is SemanticExpression.Constant c && Semantics.SemanticConstants.TryInt64(c, out var v) && v == 0);

    private static bool IsUnwindOrRethrowChain(
        int startBlockId,
        int discId,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var cur = startBlockId;
        var seen = new HashSet<int>();
        for (var hop = 0; hop < 6 && seen.Add(cur) && blocks.TryGetValue(cur, out var block); hop++)
        {
            foreach (var stmt in block.Statements)
            {
                switch (stmt)
                {
                    case SemanticStatement.Throw:
                        return true;
                    case SemanticStatement.Expression { Value: var expr } when IsUnwindOrRaiseExpression(expr):
                    case SemanticStatement.Assign { Value: var expr2 } when IsUnwindOrRaiseExpression(expr2):
                        return true;
                }
            }

            if (block.Statements.LastOrDefault() is SemanticStatement.Branch br)
            {
                cur = br.TargetBlock;
                continue;
            }

            if (block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch cb
                && TryMatchDiscriminatorZeroBranch(cb, out var innerId, out _, out var nonZeroNext)
                && innerId == discId)
            {
                cur = nonZeroNext;
                continue;
            }

            break;
        }

        return false;
    }

    private static bool IsUnwindOrRaiseExpression(SemanticExpression expr) =>
        expr switch
        {
            SemanticExpression.RuntimeIntrinsic
            {
                Operation: Semantics.RuntimeOperation.UnwindResume or Semantics.RuntimeOperation.Terminate or Semantics.RuntimeOperation.Throw
            } => true,
            SemanticExpression.RuntimeIntrinsic { Name: var name } =>
                name.Contains("Unwind_Resume", StringComparison.OrdinalIgnoreCase)
                || name.Contains("cxa_rethrow", StringComparison.OrdinalIgnoreCase)
                || name.Contains("raise_exception", StringComparison.OrdinalIgnoreCase)
                || name.Contains("rethrow", StringComparison.OrdinalIgnoreCase),
            SemanticExpression.Call { DisplayName: var dn, Method: var mk } =>
                dn.Contains("_Unwind_Resume", StringComparison.Ordinal)
                || dn.Contains("__cxa_rethrow", StringComparison.Ordinal)
                || dn.Contains("raise_exception", StringComparison.Ordinal)
                || (mk?.Name is { } mName
                    && (mName.Contains("_Unwind_Resume", StringComparison.Ordinal)
                        || mName.Contains("__cxa_rethrow", StringComparison.Ordinal)
                        || mName.Contains("raise_exception", StringComparison.Ordinal))),
            _ => false
        };

    /// <summary>
    /// 当落地点块同时包含捕获绑定序言与非选择子的用户条件分支时，把序言与条件分支拆成两块，
    /// 使内层 <c>try</c> 或分支拥有独立的非落地点单入口。
    /// </summary>
    private static SemanticMethod SplitBranchingCatchLandingPads(SemanticMethod method)
    {
        var landingPads = method.Blocks
            .Where(b => !b.ExceptionSuccessors.IsDefaultOrEmpty)
            .SelectMany(b => b.ExceptionSuccessors)
            .ToHashSet();
        if (landingPads.Count == 0)
        {
            return method;
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var nextBlockId = blocks.Keys.Max() + 1;
        var updated = new Dictionary<int, SemanticBlock>();
        var added = new List<SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (!landingPads.Contains(block.Id)
                || block.Statements.Length < 2
                || block.Statements[^1] is not SemanticStatement.ConditionalBranch cb
                || Semantics.CxxLandingPadFolding.ManagedCatchArm(cb, blocks) is not null
                || IsExceptionTypeOrSelectorCondition(cb.Condition))
            {
                continue;
            }

            var prefixLen = 0;
            while (prefixLen < block.Statements.Length - 1
                   && IsNonThrowingCatchPrologueStatement(block.Statements[prefixLen]))
            {
                prefixLen++;
            }

            if (prefixLen == 0)
            {
                continue;
            }

            var bodyBlockId = nextBlockId++;
            var prefixStmts = block.Statements.Take(prefixLen)
                .Append(new SemanticStatement.Branch(bodyBlockId, block.Statements[prefixLen - 1].Evidence))
                .ToImmutableArray();
            var tailStmts = block.Statements.Skip(prefixLen).ToImmutableArray();

            updated[block.Id] = block with
            {
                Statements = prefixStmts,
                ExceptionSuccessors = []
            };
            added.Add(new SemanticBlock(bodyBlockId, tailStmts, block.ExceptionSuccessors));
        }

        if (added.Count == 0)
        {
            return method;
        }

        var rebuilt = method.Blocks
            .Select(b => updated.GetValueOrDefault(b.Id, b))
            .Concat(added)
            .ToList();
        return Semantics.SemanticReachability.WithBlocks(method, rebuilt);
    }

    private static bool IsExceptionTypeOrSelectorCondition(SemanticExpression condition) =>
        SemanticExpressionWalk.All(condition).Any(expr => expr switch
        {
            SemanticExpression.Unary { Operator: "as" or "is" } => true,
            SemanticExpression.RuntimeIntrinsic
            {
                Operation: Semantics.RuntimeOperation.IsInst or Semantics.RuntimeOperation.IsInstRuntime or Semantics.RuntimeOperation.IsAssignableFrom
            } => true,
            SemanticExpression.RuntimeIntrinsic { Name: var name } =>
                name.Contains("selector", StringComparison.OrdinalIgnoreCase)
                || name.Contains("caught.", StringComparison.Ordinal),
            _ => false
        });

    private static bool IsNonThrowingCatchPrologueStatement(SemanticStatement stmt) =>
        stmt switch
        {
            SemanticStatement.Expression { Value: var expr } when StructuredCxxPersonality.IsPersonalityResidue(stmt) || StructuredCxxPersonality.IsEndCatch(expr) => true,
            SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var val } =>
                val is SemanticExpression.Local or SemanticExpression.Constant or SemanticExpression.Parameter
                || val is SemanticExpression.RuntimeIntrinsic
                {
                    Name: StructuredCxxPersonality.CaughtExceptionName or StructuredCxxPersonality.CaughtWrapperName or "Default" or "default"
                }
                || StructuredCxxPersonality.IsBeginCatch(val)
                || StructuredCxxPersonality.IsEndCatch(val),
            _ => false
        };

    /// <summary>
    /// 异常侧多前驱共享的无环 C++ personality / post-catch 收尾子图按前驱克隆，消除多 <c>catch</c> 分派臂尾部重叠。
    /// </summary>
    private static SemanticMethod SplitSharedCatchDispatchTails(SemanticMethod method, StructuringOptions options)
    {
        var graph = ControlFlowGraph.Build(method, options.SwitchProvider);
        var landingPads = method.Blocks
            .Where(b => !b.ExceptionSuccessors.IsDefaultOrEmpty)
            .SelectMany(b => b.ExceptionSuccessors)
            .ToHashSet();
        if (landingPads.Count == 0)
        {
            return method;
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var normalPreds = BuildNormalPredecessors(method);
        var nextBlockId = blocks.Keys.Max() + 1;
        foreach (var candidate in method.Blocks)
        {
            var t0 = candidate.Id;
            if (graph.Reachable.Contains(t0)
                || !graph.ReachableWithExceptions.Contains(t0)
                || landingPads.Contains(t0)
                || !normalPreds.TryGetValue(t0, out var preds))
            {
                continue;
            }

            var reachablePreds = preds
                .Where(p => graph.ReachableWithExceptions.Contains(p) && !graph.Reachable.Contains(p))
                .Order()
                .ToList();
            if (reachablePreds.Count is < 2 or > 8
                || preds.Any(p => graph.Reachable.Contains(p)))
            {
                continue;
            }

            if (!TryCollectExceptionTailSubgraph(
                    t0,
                    blocks,
                    graph.Reachable,
                    landingPads,
                    normalPreds,
                    out var tailRegion,
                    out var isPurePersonality))
            {
                continue;
            }

            // 仅当各前驱无直接落地点且明确来自异常类型/选择子分派的不同臂（且收尾块自身不受这些前驱之一的异常边循环指向）时按臂克隆，
            // 绝不拆散多调用点落地点汇入同一 catch 处理器的序言或内层落地点合流中段。
            if (reachablePreds.Any(landingPads.Contains)
                || tailRegion.Any(id => !blocks[id].ExceptionSuccessors.IsDefaultOrEmpty
                    && blocks[id].ExceptionSuccessors.Any(h => tailRegion.Contains(h) || reachablePreds.Contains(h)))
                || !PredecessorsSpanCatchDispatchArms(t0, reachablePreds, blocks, normalPreds))
            {
                continue;
            }

            var updated = new Dictionary<int, SemanticBlock>();
            var added = new List<SemanticBlock>();
            // 第一个前驱保留原 tailRegion，其余前驱各克隆一份
            for (var i = 1; i < reachablePreds.Count; i++)
            {
                var predId = reachablePreds[i];
                var cloneMap = new Dictionary<int, int>(tailRegion.Count);
                foreach (var id in tailRegion.Order())
                {
                    cloneMap[id] = nextBlockId++;
                }

                var predBlock = updated.GetValueOrDefault(predId, blocks[predId]);
                updated[predId] = RedirectBlockTargets(predBlock, t0, cloneMap[t0]);
                foreach (var id in tailRegion.Order())
                {
                    added.Add(RemapRegionBlock(blocks[id], cloneMap[id], cloneMap));
                }
            }

            var rebuilt = method.Blocks
                .Select(b => updated.GetValueOrDefault(b.Id, b))
                .Concat(added)
                .ToList();
            return Semantics.SemanticReachability.WithBlocks(method, rebuilt);
        }

        return method;
    }

    private static bool TryCollectExceptionTailSubgraph(
        int rootId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        ImmutableHashSet<int> normalReachable,
        IReadOnlySet<int> landingPads,
        IReadOnlyDictionary<int, HashSet<int>> normalPreds,
        out HashSet<int> region,
        out bool isPurePersonality)
    {
        region = [];
        isPurePersonality = true;
        var pending = new Queue<int>();
        pending.Enqueue(rootId);
        var stmtCount = 0;
        while (pending.TryDequeue(out var cur))
        {
            if (normalReachable.Contains(cur) || !region.Add(cur))
            {
                continue;
            }

            if (region.Count > 16 || !blocks.TryGetValue(cur, out var block) || block.Statements.IsDefaultOrEmpty)
            {
                return false;
            }

            if (cur != rootId)
            {
                if (landingPads.Contains(cur))
                {
                    return false;
                }

                var localTail = region;
                if (normalPreds.TryGetValue(cur, out var preds) && preds.Any(p => !localTail.Contains(p)))
                {
                    return false;
                }
            }

            stmtCount += block.Statements.Length;
            if (stmtCount > 48)
            {
                return false;
            }

            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.IndirectBranch)
                {
                    return false;
                }

                if (stmt is not (SemanticStatement.Branch or SemanticStatement.ConditionalBranch or SemanticStatement.Return or SemanticStatement.Throw)
                    && !IsPersonalityOrCopyStatement(stmt))
                {
                    isPurePersonality = false;
                }
            }

            foreach (var succ in Semantics.SemanticReachability.StatementSuccessors(block))
            {
                if (succ == rootId)
                {
                    return false;
                }

                if (!normalReachable.Contains(succ))
                {
                    pending.Enqueue(succ);
                }
            }
        }

        return region.Count > 0 && IsSubgraphAcyclic(region, blocks);
    }

    private static bool IsPersonalityOrCopyStatement(SemanticStatement stmt) =>
        StructuredCxxPersonality.IsPersonalityResidue(stmt)
        || stmt switch
        {
            SemanticStatement.Expression { Value: var v } => StructuredCxxPersonality.IsEndCatch(v) || IsUnwindOrRaiseExpression(v),
            SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var v } =>
                v is SemanticExpression.Local or SemanticExpression.Constant or SemanticExpression.Parameter
                || StructuredCxxPersonality.IsEndCatch(v)
                || StructuredCxxPersonality.IsBeginCatch(v)
                || IsUnwindOrRaiseExpression(v),
            _ => false
        };

    private static bool PredecessorsSpanCatchDispatchArms(
        int joinId,
        IReadOnlyList<int> tailPreds,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, HashSet<int>> normalPreds)
    {
        foreach (var block in blocks.Values)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch cb
                || (!IsExceptionTypeOrSelectorCondition(cb.Condition)
                    && Semantics.CxxLandingPadFolding.ManagedCatchArm(cb, blocks) is null))
            {
                continue;
            }

            var reachTrue = ReachableStoppingAt(cb.TrueBlock, joinId, blocks);
            var reachFalse = ReachableStoppingAt(cb.FalseBlock, joinId, blocks);
            if (tailPreds.Any(reachTrue.Contains) && tailPreds.Any(reachFalse.Contains))
            {
                _ = normalPreds;
                return true;
            }
        }

        return false;
    }

    private static HashSet<int> ReachableStoppingAt(
        int start,
        int stop,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var seen = new HashSet<int>();
        var queue = new Queue<int>();
        queue.Enqueue(start);
        while (queue.TryDequeue(out var cur))
        {
            if (cur == stop || !seen.Add(cur) || seen.Count > 48 || !blocks.TryGetValue(cur, out var block))
            {
                continue;
            }

            foreach (var succ in Semantics.SemanticReachability.StatementSuccessors(block))
            {
                if (succ != stop)
                {
                    queue.Enqueue(succ);
                }
            }
        }

        return seen;
    }

    /// <summary>
    /// 多回边自然循环规范化（<c>SPEC.md §3.7.1 #4</c>）：
    /// 对任意具有 <c>k &gt; 1</c> 条回边（且无间接跳转表回边）的自然循环 <c>L(h)</c>，
    /// 插入合成单一环内漏斗块 <c>B_continue: Branch(h)</c>，令全部回边汇入 <c>B_continue → h</c>。
    /// </summary>
    private static SemanticMethod CanonicalizeMultiLatchLoops(SemanticMethod method, StructuringOptions options)
    {
        var graph = ControlFlowGraph.Build(method, options.SwitchProvider);
        var analysis = ControlFlowAnalysis.Analyze(graph);
        if (analysis.Loops.Count == 0)
        {
            return method;
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var nextBlockId = blocks.Keys.Max() + 1;
        var updated = new Dictionary<int, SemanticBlock>();
        var added = new List<SemanticBlock>();

        foreach (var (headerId, loop) in analysis.Loops.OrderBy(kv => kv.Key))
        {
            if (loop.Latches.Count <= 1 || !blocks.TryGetValue(headerId, out var headerBlock))
            {
                continue;
            }

            // 若任一回边块以 IndirectBranch（jump table）结尾则跳过；仅当至少存在一条带出环分支的条件 latch（do-while 多回边规范化）时汇流，
            // 避免把纯无条件回边（while / while(true) 薄跳板）与环头隔开。
            var canFunnel = true;
            var hasExitingConditionalLatch = false;
            ImmutableArray<int>? sharedGuards = null;
            foreach (var latchId in loop.Latches)
            {
                var latchBlock = updated.GetValueOrDefault(latchId, blocks[latchId]);
                if (latchBlock.Statements.IsDefaultOrEmpty
                    || latchBlock.Statements[^1] is not (SemanticStatement.Branch or SemanticStatement.ConditionalBranch))
                {
                    canFunnel = false;
                    break;
                }

                if (latchBlock.Statements[^1] is SemanticStatement.ConditionalBranch condLatch
                    && (!loop.Nodes.Contains(condLatch.TrueBlock) || !loop.Nodes.Contains(condLatch.FalseBlock)))
                {
                    hasExitingConditionalLatch = true;
                }

                var guards = latchBlock.ExceptionSuccessors;
                if (sharedGuards is null)
                {
                    sharedGuards = guards;
                }
                else if (!sharedGuards.Value.SequenceEqual(guards))
                {
                    sharedGuards = ImmutableArray<int>.Empty;
                }
            }

            if (!canFunnel || !hasExitingConditionalLatch)
            {
                continue;
            }

            // 若原本存在唯一带退出条件的 do-while 条件 latch 且无其它冲突，仅在存在 >= 2 条回边（原 do-while 已不支持）时汇流。
            var funnelId = nextBlockId++;
            var funnelGuards = sharedGuards is { IsDefaultOrEmpty: false } sg
                && !headerBlock.ExceptionSuccessors.IsDefaultOrEmpty
                && headerBlock.ExceptionSuccessors.SequenceEqual(sg)
                ? sg
                : ImmutableArray<int>.Empty;
            var funnelEv = headerBlock.Statements.FirstOrDefault()?.Evidence ?? Evidence.EvidenceSet.Empty;

            foreach (var latchId in loop.Latches)
            {
                var latchBlock = updated.GetValueOrDefault(latchId, blocks[latchId]);
                updated[latchId] = RedirectBlockTargets(latchBlock, headerId, funnelId);
            }

            added.Add(new SemanticBlock(
                funnelId,
                [new SemanticStatement.Branch(headerId, funnelEv)],
                funnelGuards));
        }

        if (added.Count == 0)
        {
            return method;
        }

        var rebuilt = method.Blocks
            .Select(b => updated.GetValueOrDefault(b.Id, b))
            .Concat(added)
            .ToList();
        return Semantics.SemanticReachability.WithBlocks(method, rebuilt);
    }

    private static Dictionary<int, HashSet<int>> BuildNormalPredecessors(SemanticMethod method)
    {
        var preds = new Dictionary<int, HashSet<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var succ in Semantics.SemanticReachability.StatementSuccessors(block))
            {
                if (!preds.TryGetValue(succ, out var set))
                {
                    set = [];
                    preds[succ] = set;
                }

                set.Add(block.Id);
            }
        }

        return preds;
    }

    private static bool IsSubgraphAcyclic(HashSet<int> region, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var state = new Dictionary<int, int>(region.Count);
        foreach (var id in region)
        {
            if (!Dfs(id))
            {
                return false;
            }
        }

        return true;

        bool Dfs(int u)
        {
            if (state.TryGetValue(u, out var s))
            {
                return s == 2;
            }

            state[u] = 1;
            if (blocks.TryGetValue(u, out var block))
            {
                foreach (var v in Semantics.SemanticReachability.StatementSuccessors(block))
                {
                    if (region.Contains(v) && !Dfs(v))
                    {
                        return false;
                    }
                }
            }

            state[u] = 2;
            return true;
        }
    }

    private static SemanticBlock ReplaceBlockTerminator(SemanticBlock block, SemanticStatement terminator) =>
        block with { Statements = block.Statements.SetItem(block.Statements.Length - 1, terminator) };

    private static SemanticBlock RedirectBlockTargets(SemanticBlock block, int oldTarget, int newTarget)
    {
        if (block.Statements.IsDefaultOrEmpty)
        {
            return block;
        }

        var last = block.Statements[^1];
        var updated = last switch
        {
            SemanticStatement.Branch br when br.TargetBlock == oldTarget =>
                br with { TargetBlock = newTarget },
            SemanticStatement.ConditionalBranch cb when cb.TrueBlock == oldTarget || cb.FalseBlock == oldTarget =>
                cb with
                {
                    TrueBlock = cb.TrueBlock == oldTarget ? newTarget : cb.TrueBlock,
                    FalseBlock = cb.FalseBlock == oldTarget ? newTarget : cb.FalseBlock
                },
            _ => last
        };

        return ReferenceEquals(updated, last) ? block : ReplaceBlockTerminator(block, updated);
    }

    private static SemanticBlock RemapRegionBlock(
        SemanticBlock block,
        int newId,
        IReadOnlyDictionary<int, int> map)
    {
        var stmts = block.Statements;
        if (!stmts.IsDefaultOrEmpty)
        {
            var last = stmts[^1];
            var remappedLast = last switch
            {
                SemanticStatement.Branch br when map.TryGetValue(br.TargetBlock, out var nt) =>
                    br with { TargetBlock = nt },
                SemanticStatement.ConditionalBranch cb when map.ContainsKey(cb.TrueBlock) || map.ContainsKey(cb.FalseBlock) =>
                    cb with
                    {
                        TrueBlock = map.GetValueOrDefault(cb.TrueBlock, cb.TrueBlock),
                        FalseBlock = map.GetValueOrDefault(cb.FalseBlock, cb.FalseBlock)
                    },
                _ => last
            };

            if (!ReferenceEquals(remappedLast, last))
            {
                stmts = stmts.SetItem(stmts.Length - 1, remappedLast);
            }
        }

        var exc = block.ExceptionSuccessors;
        if (!exc.IsDefaultOrEmpty && exc.Any(map.ContainsKey))
        {
            exc = [.. exc.Select(h => map.GetValueOrDefault(h, h))];
        }

        return new SemanticBlock(newId, stmts, exc);
    }
}
