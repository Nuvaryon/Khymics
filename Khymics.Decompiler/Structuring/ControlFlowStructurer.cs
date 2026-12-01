using System.Collections.Immutable;
using System.Diagnostics;
using System.Text.RegularExpressions;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Structuring;

public sealed class ControlFlowStructurer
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
        method = TerminatorNormalization.Apply(method, options.SwitchProvider);
        // end_catch 不会抛：它那条异常边与只经它可达的落地点先去掉，catch 臂才不再自成受保护段。
        method = EndCatchUnwindPruning.Apply(method);
        method = AllocatedNullTestFolding.Apply(method);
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
        var rejoined = ThreadedEdgeRejoining.Apply(method);
        if (!ReferenceEquals(rejoined, method))
        {
            method = rejoined;
            originalGraph = ControlFlowGraph.Build(method, options.SwitchProvider);
        }

        // 同一选择子上的比较树（稀疏 switch 编成的二分查找）收成一处多路分发：几条路共用的 case 体 / default 不再是一串 if 的交叉汇合。
        var switchRegistry = (options.SwitchProvider as JumpTableSwitchProvider)?.Registry;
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
        var duplicated = SplitWebs(TerminalTailDuplication.Apply(method, jumpTableRegistry, switches: options.SwitchProvider), options);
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
            duplicated = SplitWebs(TerminalTailDuplication.Apply(method, jumpTableRegistry, tailsOnly: true, switches: options.SwitchProvider), options);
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
            var splitGraph = ControlFlowGraph.Build(split, options.SwitchProvider);
            var splitAnalysis = ControlFlowAnalysis.Analyze(splitGraph);
            if (!splitAnalysis.IsIrreducible)
            {
                duplicated = split;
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
        var leanProbe = !tailsOnly && attempt is { CutEdges: 0 }
            ? TerminalTailDuplication.Apply(method, null, tailsOnly: true)
            : null;
        var preferLean = leanProbe is not null && leanProbe.Blocks.Count < duplicated.Blocks.Count;
        if (!tailsOnly && (attempt is null || attempt.CutEdges > 0 || preferLean))
        {
            // 全量复制后归约不了（或要靠显式 goto 才收得成）：工作链 / 薄汇合 / 中段重合段 / 穿进 case 的复制只为归约服务，
            // 有时正是它们把归约器带进了收错的形状（转移核对拒掉）或多出汇合边。只拆抛异常 / 返回尾巴的版本再归约一次，
            // 收得成而且 goto 更少就用它；否则仍用全量复制那一版——它撤销了更多尾部合并，
            // 后面的 goto 整理对它更熟。
            var restoreFull = TerminalTailDuplication.CaptureJumpTables(method, jumpTableRegistry);
            restoreJumpTables();
            var lean = SplitWebs(TerminalTailDuplication.Apply(method, jumpTableRegistry, tailsOnly: true, switches: options.SwitchProvider), options);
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
            var frugal = SplitWebs(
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

        if (options.HasExceptionRegions)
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
                var context = new StructuredResugaringContext(
                    method,
                    graph,
                    options.FieldLookup,
                    options.Enums,
                    options.Constructors,
                    options.DispatchResolver,
                    originalIrreducible,
                    options.Functions,
                    options.Callees);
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
                body = Late(new StructuredImplicitNullCheckPass());
                // 补了声明占位（v = Default()）之后，紧跟着往 v 的字段里写零（`.locals init` 的 memset 折成的逐字段写 0）不改值，
                // 随后再收一轮紧邻覆写与平凡构造（含嵌套 readonly 字段结构体，避免 CS1648）。
                body = Late(new StructuredZeroedFieldStorePass());
                body = Late(new StructuredOverwrittenStorePass());
                body = Late(new StructuredTrivialConstructionPass());
                body = Late(new StructuredLostStackSlotPass());
                body = Late(new StructuredLandingPadCatchPass());
                body = Late(new StructuredStraightConstantBranchPass());
                body = Late(new TryFinallyPass());
                body = Late(new StructuredDuplicatedCallPass());
                options.CancellationToken.ThrowIfCancellationRequested();
                body = Late(new StructuredEnumSwitchPass());
                body = Late(new SwitchGuardHoistPass());
                body = Late(new StructuredForIteratorTypingPass());
                body = Late(new StructuredIndexLocalTypingPass());
                body = Late(new ExpressionInliningPass());
                body = Late(new StructuredValueCtorReplayPass());
                body = Late(new StructuredConstantLocalPropagationPass());
                body = Late(new StructuredConstantConditionPass());
                // 逐字段把同一颗源值类型写进数组元素（`a[0].Item1 = r1.Item1; …`）先收成整颗赋值 `a[0] = r1`，
                // 随后的数组初始化器折叠才能把整组收成 `new T[] { r1, r2, r3 }`。
                body = Late(new StructuredWholeValueCopyPass());
                body = Late(new StructuredArrayInitializerPass());
                // 构造之后逐项 Add 收成集合初始化器；与数组初始化器同一处，之后的内联把只用一次的集合局部代进使用点。
                body = Late(new StructuredCollectionInitializerPass());
                // 数组 / 集合初始化器收完之后，「存回字段、紧接着读」的局部才真正挨着（以前隔着一串含调用的元素写）：再认一次。
                body = Late(new StructuredReloadedReadPass());
                // 这时体里还有 goto / 标签的话，上面这一趟整组都不认（数据流跟不过跳转）；它们不一定等到下面的消除才没——
                // 循环跳转、清理那几趟就会消掉（MenuShop.RefreshShop 的 `goto B55` / `goto B302`），之后照样要再认一次。
                var jumpsBeforeElimination = HasJumps(body);
                body = Late(new ExpressionInliningPass());
                body = Late(new StructuredSequentialTypeSplitPass());
                body = Late(new StructuredDiscardedValuePass());
                body = Late(new StructuredDeadArgumentPass());
                body = Late(new StructuredEnumBoxPass());
                body = Late(new StructuredUnboundEnumArgumentPass());
                body = Late(new StructuredWidthMaskPass());
                body = Late(new StructuredProjectedValueCopyPass());
                // 前面的折叠才露出来的逐字段拷贝（字段读折回之后两边才对得上）：收成整颗赋值，下面的死写与内联把临时拷贝收掉。
                body = Late(new StructuredWholeValueCopyPass());
                body = Late(new StructuredStaleArgumentPass());
                body = Late(new StructuredUnusedAssignPass());
                options.CancellationToken.ThrowIfCancellationRequested();
                body = Late(new ExpressionInliningPass());
                body = Late(new StructuredRecoveredBoxPass());
                // 内联之后才两边都是字段读的逐字段拷贝（`t = a[i].x; b[i].x = t;`）。
                body = Late(new StructuredWholeValueCopyPass());
                // 内联掉的默认实参重载（SmoothDamp 补上 Mathf.Infinity, Time.deltaTime 的四参版本）：尾部的取值器代进实参之后才比得上。
                body = Late(new StructuredDefaultArgumentOverloadPass());
                // 单次使用的分量局部代进构造之后，逐分量写的向量运算才整颗对得上：new Vector3(p.x + f.x * s, …) → p + f * s。
                body = Late(new StructuredComponentwiseVectorPass());
                // 分量拼回构造、向量运算整颗还原之后，Internal_FromEulerRad 的实参才看得出是度数乘 Deg2Rad。
                body = Late(new StructuredEulerAnglesPass());
                body = Late(new StructuredCopyCoalescePass());
                body = Late(new StructuredWidthMaskPass());
                // 作用域提升之后各臂同一份尾巴才共用一个局部。须与
                // ResugaringPasses 同步；不要再跑 ExclusiveArmSplit。
                body = Late(new TailMergePass());
                body = Late(new IfJoinResugarPass());
                body = Late(new StructuredRepeatedGuardPass());
                body = Late(new ConditionMergePass());
                // 符号分裂常常先是两条 if，合并成 if/else 之后才长得像 Math.Round。
                body = Late(new MathRoundResugarPass());
                body = Late(new StructuredContinueGuardInvertPass());
                // LLVM 改写过的计数器（头部步进、第二计数器、下一值拷贝）先写回一个，下面的 do-while / for 识别才认得。
                body = Late(new StructuredHoistedExitStatementPass());
                body = Late(new StructuredHeadReadLoopPass());
                body = Late(new StructuredLoopCounterPass());
                body = Late(new StructuredGuardedDoWhilePass());
                body = Late(new StructuredEntryTestedDoWhilePass());
                body = Late(new StructuredInductionCopyMergePass());
                // 字符串 switch 的哈希分发树要整棵看（之后的相等级联会把其中几片叶子先收成对哈希的 switch）。
                body = Late(new StructuredStringSwitchPass());
                body = Late(new StructuredEqualitySwitchPass());
                body = Late(new StructuredPivotSwitchMergePass());
                body = Late(new StructuredDominatedIdentityAssignPass());
                body = Late(new StructuredNullablePackedComparePass());
                body = Late(new StructuredIntegerJoinTypingPass());
                // 越界检查、拷贝都清掉之后下标偏移局部（index = num3; num4 = num3 + 1; num3 = num4 + 2; … a[index] … b[num4]）才露出来，
                // 前段那次还认不出：写回下标、步进沉到体尾。
                body = Late(new StructuredIndexOffsetPass());
                // 体尾的 `if (c) continue; else break;` 先收成 `if (!c) break;`（尾位置的 continue 删掉、只剩 else 的 if 翻过来），
                // 下面才认得出 do-while（RopeVisual.EnsureMeshCapacity 的 `while (true) { …; i++; if (i == n) break; }`）。
                body = Late(new StructuredTailContinuePass());
                body = Late(new StructuredEmptyIfPass());
                // 步进沉到体尾之后，计数循环（n = 0; while (n < len) { …; n += 3; }）才收得成 for。
                // 下一值提前算进另一个寄存器的计数器（`while (t < n) { B(i); t = i + 1; C(i); i = t; }`）合回一个。
                body = Late(new StructuredNextValueWhilePass());
                body = Late(new ForLoopResugaringPass());
                // 后段的内联 / 归纳拷贝合并代进来的叠加偏移（num2 - 1 + 2）在类型定下之后再合一次，与 ResugaringPasses 末尾那次同。
                body = Late(new StructuredArrayLengthLocalPass());
                body = Late(new StructuredConstantOffsetFoldPass());
                // 作用域提升、尾巴合并之后才挨着的零次守卫再认一次；守卫去掉，外提的上界只剩循环条件在用，下一趟折回去。
                body = Late(new StructuredZeroTripGuardPass());
                // 加宽计数收窄之后，入口守卫 / 循环不变量外提留下的 `n = arr.Length; for (…; i < n; …)` 才露出来：只剩这条条件在用就折回去。
                body = Late(new StructuredHoistedBoundPass());
                // 条件、下标都带着数组头偏移的计数器（`for (i = 4; i - 4 < a.Length; i++) … a[i - 4]`）定回源码的 0 基。
                body = Late(new InductionRebasePass());
                body = Late(new StructuredLoopCounterPass());
                // 定基之后刚露出来的 LFTR 出口（i != n）在入口事实下写回 i < n。
                body = Late(new StructuredEntryTestedDoWhilePass());
                // 定基前条件是 `j - 4 < a.Length`，前面那次计数器收窄认不出上界；定基之后再收一次（已是 32 位的原样不动）。
                body = Late(new StructuredForIteratorTypingPass());
                body = Late(new StructuredEnumRangeCheckPass());
                // 运行时检查的臂删干净之后剩下的空 if。
                body = Late(new StructuredEmptyIfPass());
                // 经尾巴合并、条件折叠、switch 归约与空 if 清理后才露出来的 try/finally（及 catch 内嵌 finally 外提），
                // 在 foreach / using 之前再认一趟，让它们能顺利进一步收成 foreach / using。
                body = Late(new TryFinallyPass());
                // GetEnumerator / MoveNext / Current / finally-Dispose 收成 foreach。放在作用域提升之后：
                // 循环变量由 foreach 自己声明，不能再被提到外面。
                body = Late(new StructuredEnumeratorLoopPass());
                body = Late(new StructuredForEachPass());
                // res = expr; try { } finally { res.Dispose(); } → using。
                body = Late(new StructuredUsingPass());
                // 内联的 `new Span<T>(arr)` 认回来之后，提到循环外的数据起点（`p = arr + 32`）没人读了，紧接着的未读赋值清理把它删掉。
                body = Late(new StructuredSpanFromArrayPass());
                // 最后一次代入会把作用域提升的 Default 写进刚赋过值的字段。
                body = Late(new StructuredUnusedAssignPass());
                // finally / catch / foreach / using 都认完之后还留在可见代码里的内联 C++ 重抛写成 throw e。
                body = Late(new StructuredCxaRethrowPass());
                // 本类型方法的接收者算成了 this + c（被调方法不读 x0，寄存器里是残留的字段地址）：写回 this。

                // Late cleanup is intentionally separate from the main resugaring
                // list.  Several passes above (notably foreach/using lowering and
                // the final enum/range rewrites) can introduce a fresh, local
                // fall-through label or a forwarding goto after the last regular
                // GotoCleanupPass.  Running the cleanup here is safe because all
                // loop/latch recognition has already completed; it only removes
                // proven fall-through/alias edges and never rewrites an actual
                // back-edge.  Keeping this as a final, single pass avoids feeding
                // newly exposed labels back into loop resugaring and is valid for
                // all Unity IL2CPP CFGs (2020 through 6000).
                body = Late(new GotoCleanupPass());
                // 支配树为了下游抄写安全，跨循环的 continue / 出循环的 break 都写成 goto；所有改写做完之后，
                // 按结构位置把等价的 goto 写回 break / continue，再清一次没人跳的标签。
                body = Late(new StructuredLoopJumpPass());
                body = Late(new GotoCleanupPass());
                // 一臂已离开的 if 不再嵌套另一臂：离开的那臂做守卫，另一臂接到后面（形状都定下来之后才排，
                // 前面的尾巴合并 / 条件合并会把守卫重新收回 if/else）。
                body = Late(new StructuredReduceNestingPass());
                // 守卫证明等于常数的局部在换类型的位置上写回常数（复用寄存器的 `if (x == 1) return x;` 返回的是 true）。
                body = Late(new StructuredGuardConstantPass());
                // 两臂各给同一个局部赋一次值的 if / else 写回 `x = c ? a : b;`（排在这里：之后只剩控制流与声明的整理，
                // 没有哪一趟再把 select 当成两臂都已算好的值）；紧接着的前推把 `x = c ? a : b; return x;` 并成一句。
                body = Late(new StructuredIfElseSelectPass());
                // 强度削减的乘法（`n + (n << 1) << 1`）是内联把几个临时量拼起来之后才成一条式子的：合并系数（`n * 6`），
                // 被合并的局部只剩一次使用，下面那次内联接着代掉。
                body = Late(new StructuredLinearCombinationPass());
                // 变量除数的取余（`n - n / d * d`）也是内联拼成一条式子之后才看得见；收成 `n % d` 后 n 只剩一次使用，下面那次内联代掉它。
                body = Late(new StructuredRemainderPass());
                // Unity 向量隐式转换内联成的逐分量构造（`new Vector2(p.x, p.y)`）写回 `(Vector2)p`；p 只剩一次使用，下面那次内联代掉它。
                body = Late(new StructuredVectorConversionPass());
                // Lerp 排在分量收拢之后（先折分量会挡住整颗向量的运算 / 模板）、最后一次内联之前：折完起点只剩一次使用，下面那次内联代掉它。
                body = Late(new StructuredLerpPass());
                // 收出来的 `x = c ? a : b;` 多半只用一次（`cam.depthTextureMode = (DepthTextureMode)(x | …)`）：再代一次。
                body = Late(new ExpressionInliningPass());
                // 守卫定形、下一值拷贝代掉之后，体里的步进才落在顶层（`if (c) { i = next; } else break;` 成了 `if (!c) break; i++;`）：
                // 前段认不出的成对计数器（TournamentManager 的 `rank_rewards[num2 / 16]` 与 `num` 同步走）这时才写回下标，再定基、收窄、收成 for。
                body = Late(new StructuredPairedInductionPass());
                body = Late(new StructuredScaledCounterPass());
                body = Late(new StructuredWidenedCounterPass());
                body = Late(new StructuredConstantOffsetFoldPass());
                body = Late(new ForLoopResugaringPass());
                body = Late(new InductionRebasePass());
                body = Late(new StructuredForIteratorTypingPass());
                // 商单独占一个局部的取余（magic 乘法收成的 `q = n / 7; n - q * 7`）这才拼成一条式子。
                body = Late(new StructuredRemainderPass());
                // 提到选择外面的取值器（`(c ? main : this).transform`，两臂类型不同时 CS0173）分回两臂；if / else 收成的选择上一步才代进接收者。
                body = Late(new StructuredSelectMemberPass());
                // DeltaAngle 代进 SmoothDamp 之后才认得出 SmoothDampAngle。
                body = Late(new StructuredMathfPeriodicPass());
                // 分量局部拼回之后又代进构造的（`new Vector3((c.x - s.x) / d, …)`）：内联之后才整颗对得上；折完没人读的取值（m = v.magnitude）一并删。
                body = Late(new StructuredComponentwiseVectorPass());
                // 多算的分量标量上一步才去掉，两臂这才只剩一句赋值：写成条件表达式，v.normalized 才认得出。
                body = Late(new StructuredIfElseSelectPass());
                body = Late(new StructuredAsCastPass());
                body = Late(new StructuredComponentwiseVectorPass());
                body = Late(new StructuredUnusedAssignPass());
                // 向量 Lerp 的差与 Clamp01 常是分量收拢后才只剩一次使用的局部，上面那次内联代进来才露出来。
                body = Late(new StructuredLerpPass());
                // 守卫臂里抄进来的 `v = e; return v;` 写成 `return e;`（之后不再有内联）。
                body = Late(new StructuredReturnForwardPass());
                // 前推删掉的死存储（num = (long)taskState）可能正是某个局部唯一不像布尔 / 枚举的定义：再定一次型。
                body = Late(new StructuredBooleanValuePass());
                body = Late(new StructuredEnumLocalTypingPass());
                // 尾巴抄回各臂之后，显示类实例只剩字段读写：它就是那几个被捕获的局部。
                body = Late(new StructuredDisplayClassLocalPass());
                // 方法头上把形参 / 局部原样抄一份的别名（跨调用保住 x1 抄进 x20）写回原名。
                body = Late(new StructuredAliasCopyPass());
                // 内联之后式子才完整：`GetItem(2).Num`（读到别的类型的私有成员）对得上被调方自己的体。
                body = Late(new StructuredFieldOwnerPass());
                body = Late(new StructuredWordProjectionPass());
                body = Late(new StructuredInlinedValueMethodPass());
                body = Late(new StructuredValuePropertyWritePass());
                // 只为紧跟的一句（多是自更新 `data.count++` / 事件 `+=`）读出来的接收者写回原读，在内联之后（它不收用两次的局部）。
                body = Late(new StructuredSingleStatementReceiverPass());
                // 守卫定形之后主路径上的那份收尾到了块末，与臂里抄的那份对得上：只合带正文的尾巴。
                body = Late(new StructuredWorkTailMergePass());
                // 内联 List.Add 之后紧跟的判断被抄进快慢两臂各一份（BombManager.ThrowBomb），上面合完尾巴两臂才只剩 Add 的那几句。
                body = Late(new StructuredInlineListAddPass());
                body = Late(new StructuredListResiduePass());
                body = Late(new StructuredUnusedAssignPass());
                // 尾巴合完、死赋值删掉、守卫成了单臂之后，外面那层与 for 首轮测试相同的旋转守卫多余（`if (n >= 1) { for (i = 0; i < n; i++) … }`）。
                body = Late(new StructuredRedundantForGuardPass());
                // 循环体尾位置上的 continue（catch 体末、if 臂末）落下去就是下一圈，删掉。
                body = Late(new StructuredTailContinuePass());
                // 尾巴并完留下的第二层汇合拷贝收掉，臂里才只剩那一条 if。
                body = Late(new StructuredJoinTempPass());
                // 守卫与尾巴都定形之后，then 臂只剩一个 if 的 if/else 对调两臂，让链落进 else 写成 else if。
                body = Late(new StructuredElseIfChainPass());
                // 守卫定形之后才看得出越界那一臂和 switch 的 default 是同一份。
                body = Late(new SwitchBoundsGuardPass());
                // 有几趟（if 汇合、提前返回反转、共享尾巴……）会把标签挪进 if 臂而 goto 留在外面（CS0159）。
                // 只跨 if 臂和普通块把标签连同后缀提回 goto 看得见的外层；之后不再有改写，提出来的形状保持原样。
                body = guard.Check("RepairLabelScope", body, RepairLabelScope(body));
                // 按形状收不掉的 goto 一律换成结构化控制流（外移 + 同层消除，必要时一个控制标志），自带控制流核对。
                var withGotos = body;
                body = Late(new StructuredGotoEliminationPass());
                body = Late(new StructuredFlagLoopPass());
                if (!ReferenceEquals(withGotos, body) || jumpsBeforeElimination && !HasJumps(body))
                {
                    // 标签和 goto 没了，夹在中间的形状才露出来（`e = c.GetEnumerator(); L: while (e.MoveNext())`、计数循环）：前面认过一次的那几趟再认一次。
                    body = Late(new StructuredTailContinuePass());
                    // 缓存进局部的上界重读（HindiFixer.Fix 的 `length2 = c ? array.Length : length`）：前一次有 goto 时整组不收。删掉拷贝留下的空臂由 EmptyIf 收。
                    body = Late(new StructuredReloadedReadPass());
                    body = Late(new StructuredEmptyIfPass());
                    body = Late(new ForLoopResugaringPass());
                    body = Late(new StructuredZeroTripGuardPass());
                    body = Late(new StructuredHoistedBoundPass());
                    body = Late(new StructuredForIteratorTypingPass());
                    body = Late(new StructuredEnumeratorLoopPass());
                    body = Late(new StructuredForEachPass());
                    body = Late(new StructuredUsingPass());
                    body = Late(new StructuredUnusedAssignPass());
                    body = Late(new StructuredTailContinuePass());
                    body = Late(new StructuredElseIfChainPass());
                }

                // 各臂折出了自己的 return / 尾巴抄进各臂之后，后面那份执行不到的尾巴删掉（到下一个标签为止）。
                body = Late(new StructuredUnreachableTailPass());
                body = Late(new StructuredLockPass());
                // 前面几十趟收完才露出来的：两臂只差 null 的写（共享尾巴合并之前臂里还带着别的语句）、then 里只剩一条 if（代入之前前面还有句临时量）。
                body = Late(new ConditionalAssignPass());
                body = Late(new ConditionMergePass());
                body = Late(new StructuredBitTestPass());
                body = Late(new StructuredRangeTestPass());
                body = Late(new StructuredImpliedComparisonPass());
                // 蕴含化简把整个条件化成常量时（`add == 0 && …` 在 add 恒不为 0 的那一臂里成了 false），那句 if 只剩一臂。
                body = Late(new StructuredConstantConditionPass());
                body = Late(new StructuredBooleanReturnPass());
                // 各臂的返回 / 收尾都写定之后，才比得出哪些 case 与 default 是同一段代码（jump table 的空号）。
                body = Late(new StructuredDefaultCaseSplitPass());
                body = Late(new StructuredRedundantCasePass());
                body = Late(new StructuredConstantSinkPass());
                // 下标定型之后才看得出是同一格的逐字段拷贝（`a[x8].x = …; a[x24].z = …`，x24 是 x8 的另一份）。
                body = Late(new StructuredWholeValueCopyPass());
                body = Late(new StructuredSelfWritePass());
                // 收成整颗之后，逐字段备值的局部（`d = a[i].distance`）没人读了。
                body = Late(new StructuredUnusedAssignPass());
                // 弧度向量经局部代入之后才成了 Internal_FromEulerRad 的实参（两臂的选择）。
                body = Late(new StructuredEulerAnglesPass());
                body = Late(new StructuredAwaitGuardPass());
                body = Late(new StructuredNullableWritePass());
                body = Late(new StructuredSelfWritePass());
                body = Late(new StructuredOperatorComponentPass());
                body = Late(new StructuredIntegerBitsPass());
                // 按寄存器位宽做的比较（测符号位、零扩展、打包移位）换回按值类型的比较。
                body = Late(new StructuredWidthCompareFoldingPass());
                body = Late(new StructuredFieldOwnerPass());
                // 位域插入展开成掩码和移位之后才看得出比特来自哪个字段。
                body = Late(new StructuredWordProjectionPass());
                // 位运算与字投影消掉最后一次读取之后，对应的打包临时赋值不再被读。
                body = Late(new StructuredUnusedAssignPass());
                body = Late(new StructuredInlinedValueMethodPass());
                // 入口处 x = p、之后 p 不再出现：x 写回形参名（局部合并物化形参之后的收尾）。
                body = ParameterLocalFusion.Apply(body);
                body = Late(new StructuredReceiverCastPass());
                body = Late(new StructuredPackedValueArgumentPass());
                body = Late(new StructuredFullySharedLocalPass());
                body = Late(new StructuredCaughtBindingPass());
                // 整颗结构体拷贝与内联值方法均已收完：对真正残留的外部非托管值类型私有字段读按 Unsafe.As 重写。
                body = Late(new StructuredPrivateStructFieldPass());
                // 局部函数声明从入口挪到调用点的公共块末尾（之后补声明时按这个位置算它体里用到的外层局部）。
                body = LocalFunctionPlacement.Apply(body);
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
                body = new StructuredEmptyIfPass().Rewrite(body, fallbackContext);
                body = new StructuredForEachPass().Rewrite(body, fallbackContext);
                body = new StructuredUsingPass().Rewrite(body, fallbackContext);
                body = LocalFunctionPlacement.Apply(body);
                body = LocalScopeNormalizer.NormalizeFinal(body, options.LocalBucket);
                // 声明都放好了：按引用返回的调用绑的局部换成 ref 局部的写法（此前一直是地址加访存，各趟才不会把经 ref 的写当成对局部的赋值）。
                body = RefLocalBinding.Apply(body, method.ReturnType, options.FieldLookup, method.Method.DeclaringType);
            }
            return body;
        }

        var hasGraphExceptionEdges = graph.Nodes.Values.Any(node => node.Successors.Any(edge => edge.Kind == StructuredEdgeKind.Exception));
        if (attempt is { CutEdges: > 0 } && !options.HasExceptionRegions && !hasGraphExceptionEdges)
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
            && !options.HasExceptionRegions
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
            if (ReferenceEquals(before, after))
            {
                return after;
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

            return pass is IControlFlowRewrite
                ? Check(pass.GetType().Name, before, after)
                : after;
        }

        private StructuredStatement.Block? _writtenBody;
        private HashSet<int>? _written;

        /// <summary>IL2CPP_NO_DEFGATE=1：关掉数据流闸门（对照用）。</summary>
        private static readonly bool DefinitionGateOff = Environment.GetEnvironmentVariable("IL2CPP_NO_DEFGATE") == "1";

        /// <summary>IL2CPP_NO_EFFECTGATE=1：关掉副作用守卫闸门（对照用）。</summary>
        private static readonly bool EffectGateOff = Environment.GetEnvironmentVariable("IL2CPP_NO_EFFECTGATE") == "1";

        /// <summary>
        /// 纯控制流/分支/开关/合并改写趟绝不允许让任一非纯副作用签名整份消失：
        /// 语法糖折叠趟（foreach/using/lock/string-switch/initializer/inlined-value/EH）会合法将低层调用改写为高级语法，不走此严格闸门。
        /// </summary>
        private static bool EnforceStrictEffects(IStructuredResugaringPass pass) =>
            pass is IControlFlowRewrite
                or SwitchBoundsGuardPass
                or StructuredEqualitySwitchPass
                or StructuredDecisionTreeSwitchPass
                or TailMergePass
                or BooleanConjunctAssignPass
                or ExpressionInliningPass
                or StructuredConstantLocalPropagationPass;

        /// <summary>
        /// 数据流的闸门：改写之后有局部还在被读、却一处写它的地方都没有了，而改写之前是有的——这一趟把它的定义弄丢了
        /// （语句挪过了头、当成冗余删了、认成循环计数器之后把另一处用法漏在外面）。给出那颗局部的编号；没有为 null。
        /// 发射器对这种局部写的是「未定义局部值」；以前早一遍补声明时给它补了 <c>= default</c>，读出来悄悄成了 0
        /// （cdmm MMTilemapGridRenderer.DrawGrid 的 <c>grid[i, j]</c> 成了 <c>grid[i, 0]</c>）。写的口径同补声明时用的
        /// （<see cref="LocalScopeNormalizer.WrittenLocals"/>：整值赋值、out 实参、语句头的定义、字段写、按地址写、按引用交出去）。
        /// </summary>
        private int? LostDefinition(StructuredStatement.Block before, StructuredStatement.Block after)
        {
            if (DefinitionGateOff)
            {
                return null;
            }

            var writtenAfter = LocalScopeNormalizer.WrittenLocals(after);
            HashSet<int>? writtenBefore = null;
            HashSet<int>? suspects = null;
            foreach (var local in StructuredExpressionWalk.All(after).OfType<SemanticExpression.Local>())
            {
                if (writtenAfter.Contains(local.Id))
                {
                    continue;
                }

                writtenBefore ??= ReferenceEquals(_writtenBody, before) && _written is not null
                    ? _written
                    : LocalScopeNormalizer.WrittenLocals(before);
                if (writtenBefore.Contains(local.Id))
                {
                    (suspects ??= []).Add(local.Id);
                }
            }

            // 一处写都没有了的局部，剩下的读是不是改写之前就读不到定义：互斥的另一臂上的读、落地点里的异常对象——
            // 那是前面的事（发射器照样写「未定义局部值」），这一趟只是把有定义的那一段拆出去、改了名，或者删掉了碰巧算「可能定义」的一句。
            // 读不到定义的读变多了的才是这一趟弄丢的。
            int? lost = null;
            if (suspects is not null)
            {
                var was = StructuredUndefinedReads.Count(before);
                var now = StructuredUndefinedReads.Count(after);
                foreach (var id in suspects.Order())
                {
                    if (now.GetValueOrDefault(id) > was.GetValueOrDefault(id))
                    {
                        lost = id;
                        break;
                    }
                }
            }

            if (lost is null)
            {
                _writtenBody = after;
                _written = writtenAfter;
            }

            return lost;
        }

        /// <summary>控制流和 <paramref name="before"/> 相同则收下 <paramref name="after"/>，否则保留 <paramref name="before"/>。</summary>
        public StructuredStatement.Block Check(
            string name,
            StructuredStatement.Block before,
            StructuredStatement.Block after)
        {
            if (!ReferenceEquals(_modelBody, before))
            {
                _model = FlowModel.OfBody(before, out _unsupported, out _);
                _modelBody = before;
            }

            if (_model is null)
            {
                // 体里有 try / foreach / using，普通模型建不了。改写前后这些结构一一对应（先序同种同数）时，
                // 按位置编号把它们建成不透明分叉再比——不然这些方法里的 goto 整理、臂内联都没人把关。
                if (SameRegions(before, after))
                {
                    var regional = FlowEquivalence.CheckRewrite(before, after, NoFlags, modelRegions: true);
                    if (regional.IsMismatch)
                    {
                        return Revert(name, before, after, regional.Reason!);
                    }

                    if (Trace && regional.Verdict == FlowVerdict.Unknown)
                    {
                        Console.Error.WriteLine($"[pass-check] 放行 {name}：判不出（{regional.Reason}）");
                    }

                    return after;
                }

                // 改写之前就建不了模型、结构也变了：没有基准，放行。
                if (Trace)
                {
                    Console.Error.WriteLine($"[pass-check] 放行 {name}：改写前建不了模型（{_unsupported}）");
                }

                return after;
            }

            var next = FlowModel.OfBody(after, out var unsupported, out var invalid);
            if (invalid is not null)
            {
                return Revert(name, before, after, invalid);
            }

            if (next is null)
            {
                if (Trace)
                {
                    Console.Error.WriteLine($"[pass-check] 放行 {name}：改写后建不了模型（{unsupported}）");
                }

                return after;
            }

            var result = FlowEquivalence.Compare(_model, next);
            if (result.IsMismatch)
            {
                return Revert(name, before, after, result.Reason!);
            }

            if (Trace && result.Verdict == FlowVerdict.Unknown)
            {
                Console.Error.WriteLine($"[pass-check] 放行 {name}：判不出（{result.Reason}）");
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
        pass is StructuredSharedGotoTailPass or SwitchJoinBreakPass or StructuredLoopJumpPass;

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
    private static StructuredStatement.Block RepairLabelScope(StructuredStatement.Block body)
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
    /// </summary>
    private static SemanticMethod SplitWebs(SemanticMethod method, StructuringOptions options) =>
        LocalWebSplitting.Apply(method, ControlFlowGraph.Build(method, options.SwitchProvider));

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

    private static bool IsReducible(
        ControlFlowGraph graph,
        ControlFlowAnalysis analysis,
        StructuringOptions options) =>
        !options.HasExceptionRegions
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
        ReductionAttempt? Attempt);

    /// <summary>
    /// 节俭版的那份图：只拆抛异常尾巴和可见载荷不超过 <see cref="FrugalExitCopyBudget"/> 句的返回尾巴，归约时出口也只抄小块。
    /// 它的区域归约零切边的情形前面按语句数已经比过，这里只在要切边或收不成时返回。可约才有意义。
    /// </summary>
    private static TailsOnly? TailsOnlyAlternative(SemanticMethod method, StructuringOptions options)
    {
        var frugal = SplitWebs(TerminalTailDuplication.Apply(method, null, epilogueBudget: FrugalExitCopyBudget), options);
        var graph = ControlFlowGraph.Build(frugal, options.SwitchProvider);
        var analysis = ControlFlowAnalysis.Analyze(graph);
        if (analysis.IsIrreducible || !IsReducible(graph, analysis, options))
        {
            return null;
        }

        var search = new ReductionSearch(FlowModel.OfGraph(graph, out _), FrugalExitCopyBudget, options.CancellationToken);
        var attempt = TryReduce(graph, analysis, search, out _);
        return attempt is { CutEdges: 0 } ? null : new TailsOnly(frugal, graph, analysis, search, attempt);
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
                foreach (var candidate in GotoCandidates(
                             prior.Graph,
                             prior.Analysis,
                             failed).Take(MaximumSecondRoundCuts))
                {
                    if (search.Exhausted)
                    {
                        return null;
                    }

                    if (TryCut(prior.Graph, candidate, search) is not { } cut)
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
        foreach (var start in starts)
        {
            if (search.Exhausted)
            {
                return null;
            }

            if (GreedyFrom(start.Graph, start.Analysis, start.Failure, search) is { } reduced)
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
        ReductionSearch search)
    {
        var trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_CUTS") == "1";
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

            if (search.Exhausted)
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
            foreach (var candidate in GotoCandidates(graph, analysis, failure))
            {
                if (search.Exhausted)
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
            // clang 给几乎每个调用插 invoke 落地点。那些异常边不是源码 catch；
            // 普通 CFG 已经归约、且没有「认得出入口却没收成 try」时，为它们
            // 整份退回 goto 会把已经近似源码的方法摊平。
            // 用户 try / foreach finally 走 HasUnresolvedGuard，不能走这条。
            if (structurer.HasUnresolvedGuard
                || report.MissingEdges.Any(edge => edge.Kind != StructuredEdgeKind.Exception)
                || !report.ExtraEdges.IsEmpty)
            {
                failure = DescribeCoverageReject(structurer, report);
                return null;
            }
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
        if (options.HasExceptionRegions)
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
        return graph.Edges
            .Where(edge =>
                graph.Reachable.Contains(edge.Source)
                && graph.Reachable.Contains(edge.Target)
                && order.ContainsKey(edge.Source)
                && order.ContainsKey(edge.Target)
                && graph.Nodes[edge.Target].Predecessors.Length > 1
                && !IsBackEdge(edge, analysis))
            .OrderBy(edge => hinted.Contains(edge.Target) ? 0 : 1)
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
    private static bool HasSilentEndlessLoop(StructuredStatement statement) =>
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
        && loop.Condition is null or SemanticExpression.Constant;

    private static bool IsEndlessWhile(StructuredStatement statement) =>
        statement is StructuredStatement.While
        {
            Condition: SemanticExpression.Constant { Type: TypeConstraint.Integer { Width: 1 } }
        };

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
        || condition is SemanticExpression.Constant constant && Semantics.SemanticConstants.TryInt64(constant, out var value) && value != 0;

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
        if (!options.HasExceptionRegions)
        {
            var treeCoverage = new EdgeCoverageTracker();
            var tree = DominatorTreeStructurer.TryBuild(
                method,
                graph,
                analysis,
                treeCoverage,
                out var skipped);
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
}
