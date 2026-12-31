using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Structuring;

public enum StructuredEdgeKind
{
    Direct,
    True,
    False,
    SwitchCase,
    SwitchDefault,

    /// <summary>受保护区间抛出后到达落地点；由 LSDA 给出，不由终结符推导。</summary>
    Exception
}

public sealed record StructuredControlFlowEdge(
    int Source,
    int Target,
    StructuredEdgeKind Kind,
    int? CaseIndex,
    EvidenceSet Evidence);

public sealed record ControlFlowNode(
    SemanticBlock Block,
    SwitchStructure? Switch,
    ImmutableArray<StructuredControlFlowEdge> Successors,
    ImmutableArray<StructuredControlFlowEdge> Predecessors)
{
    private readonly ImmutableArray<StructuredControlFlowEdge> _successors = Successors;
    private readonly ImmutableArray<StructuredControlFlowEdge> _normalSuccessors = Normal(Successors);

    public ImmutableArray<StructuredControlFlowEdge> Successors
    {
        get => _successors;
        init
        {
            _successors = value;
            _normalSuccessors = Normal(value);
        }
    }

    /// <summary>
    /// 归约只用普通控制流。异常边来自 LSDA，源码里的 try 还没恢复；把它算进后继
    /// 会让直线 <c>return</c> 变成「Direct + Exception」，整份摊成
    /// <c>switch (__block)</c> 再抛「无效 dispatcher block」。
    /// 随 <see cref="Successors"/> 一起定下（<c>with</c> 换后继时重算）：归约器的内层循环每步都要它，以前每次现筛一份新数组。
    /// </summary>
    public ImmutableArray<StructuredControlFlowEdge> NormalSuccessors => _normalSuccessors;

    private static ImmutableArray<StructuredControlFlowEdge> Normal(ImmutableArray<StructuredControlFlowEdge> edges) =>
        edges.IsDefault ? edges : [.. edges.Where(edge => edge.Kind != StructuredEdgeKind.Exception)];
}

public sealed class ControlFlowGraph
{
    private ControlFlowGraph(
        int entryBlock,
        ImmutableDictionary<int, ControlFlowNode> nodes,
        ImmutableArray<StructuredControlFlowEdge> edges,
        ImmutableHashSet<int> reachable,
        ImmutableArray<DecompilerDiagnostic> diagnostics,
        ImmutableArray<StructuredControlFlowEdge> cutEdges,
        ImmutableHashSet<int>? reachableWithExceptions = null)
    {
        EntryBlock = entryBlock;
        Nodes = nodes;
        Edges = edges;
        Reachable = reachable;
        ReachableWithExceptions = reachableWithExceptions ?? reachable;
        Diagnostics = diagnostics;
        CutEdges = cutEdges;
    }

    public int EntryBlock { get; }

    public ImmutableDictionary<int, ControlFlowNode> Nodes { get; }

    public ImmutableArray<StructuredControlFlowEdge> Edges { get; }

    public ImmutableHashSet<int> Reachable { get; }

    /// <summary>
    /// 沿 LSDA 异常边也算上的可达集。落地点只能由抛出到达，但里面是真实的
    /// catch 代码；<see cref="Reachable"/>（只走正常控制流）用于区域归约，
    /// 这一份用于决定哪些块必须出现在输出里。
    /// </summary>
    public ImmutableHashSet<int> ReachableWithExceptions { get; }

    public ImmutableArray<DecompilerDiagnostic> Diagnostics { get; }

    /// <summary>
    /// 被移出归约图、改由显式 goto 承载的边。它们仍然是真实控制流，只是不参与
    /// sequence/if/loop 的形状匹配。
    /// </summary>
    public ImmutableArray<StructuredControlFlowEdge> CutEdges { get; }

    public bool IsValid =>
        Diagnostics.All(item => item.Severity != DiagnosticSeverity.Error);

    /// <summary>
    /// 把若干条边从归约图里摘掉。可达性不变——被摘掉的边在输出里仍以 goto 保留，
    /// 因此目标块照样会被执行到。两份可达集都原样带过去：漏掉含异常边的那份，
    /// 落地点会同时从归约范围和覆盖核对里消失，catch 被静默删掉。
    /// </summary>
    /// <param name="keepEarlierCuts">
    /// 已经切过的边留在图外（默认）。false 时按旧走法：只摘这一刀，前面几刀回到图里、只在 <see cref="CutEdges"/> 里留作标签
    /// （切边搜索的第二遍，见 ControlFlowStructurer.TryReduce）。
    /// </param>
    public ControlFlowGraph Cut(IReadOnlySet<(int Source, int Target)> edges, bool keepEarlierCuts = true)
    {
        ArgumentNullException.ThrowIfNull(edges);
        if (edges.Count == 0)
        {
            return this;
        }

        // Edges 是没切过的全图：在已经切过的图上再切一刀，前面切掉的边不能回到邻接里（以前第二刀会把第一刀放回去，
        // 贪心的多刀实际只有最后一刀；同一条边再切一次也不是新的一刀）。
        var already = keepEarlierCuts ? CutEdges.Select(edge => (edge.Source, edge.Target)).ToHashSet() : [];
        var cut = Edges
            .Where(edge => edges.Contains((edge.Source, edge.Target))
                && !already.Contains((edge.Source, edge.Target)))
            .ToImmutableArray();
        if (cut.IsEmpty)
        {
            return this;
        }

        var remaining = Edges
            .Where(edge => !edges.Contains((edge.Source, edge.Target))
                && !already.Contains((edge.Source, edge.Target)))
            .ToArray();
        var outgoing = remaining.ToLookup(edge => edge.Source);
        var incoming = remaining.ToLookup(edge => edge.Target);
        var nodes = Nodes.ToImmutableDictionary(
            item => item.Key,
            item => item.Value with
            {
                Successors = [.. outgoing[item.Key]],
                Predecessors = [.. incoming[item.Key]]
            });
        return new ControlFlowGraph(
            EntryBlock,
            nodes,
            Edges,
            Reachable,
            Diagnostics,
            CutEdges.AddRange(cut),
            ReachableWithExceptions);
    }

    public static ControlFlowGraph Build(
        SemanticMethod method,
        ISwitchStructureProvider? switchProvider = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var diagnostics = new List<DecompilerDiagnostic>();
        var blocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (!blocks.TryAdd(block.Id, block))
            {
                Error(diagnostics, "STR_CFG_DUPLICATE_BLOCK", $"基本块 B{block.Id} 重复。");
            }
        }

        if (!blocks.ContainsKey(method.EntryBlockId))
        {
            Error(
                diagnostics,
                "STR_CFG_BAD_ENTRY",
                $"入口块 B{method.EntryBlockId} 不存在。");
        }

        var switches = new Dictionary<int, SwitchStructure?>();
        var edges = new List<StructuredControlFlowEdge>();
        foreach (var block in blocks.Values)
        {
            var terminator = StructuredStatementFactory.Terminator(block);
            // 表和目标是机器层读字节自证的（按 br 地址登记，每个目标都在方法体内）。选择子表达式的证据（经局部读的字段算 Candidate）
            // 只说明选择子的来路，不影响这张表成立；拿它否决表，case 体就整段丢了。
            var jumpTable = switchProvider?.GetSwitch(method, block);
            if (jumpTable is not null && !ValidateSwitch(jumpTable, block.Id, diagnostics))
            {
                jumpTable = null;
            }

            if (jumpTable is not null
                && terminator is SemanticStatement.Return or SemanticStatement.Throw)
            {
                Error(
                    diagnostics,
                    "STR_CFG_SWITCH_AFTER_EXIT",
                    $"B{block.Id} 已由 return/throw 终结，不能再附加 jump table。");
                jumpTable = null;
            }

            switches[block.Id] = jumpTable;
            ValidateTerminator(block, jumpTable, diagnostics);
            if (jumpTable is null
                && terminator is SemanticStatement.IndirectBranch)
            {
                var why = switchProvider is JumpTableSwitchProvider provider
                    && provider.LastRejectReason is { } reason
                    ? $"（{reason}）"
                    : "";
                diagnostics.Add(new DecompilerDiagnostic(
                    "STR_CFG_INDIRECT_UNRESOLVED",
                    DiagnosticSeverity.Warning,
                    $"B{block.Id} 的间接分支没有已验证 jump table，输出将显式失败{why}。"));
            }

            if (jumpTable is null
                && terminator is null
                && !StructuredStatementFactory.IsVoid(method.ReturnType))
            {
                Error(
                    diagnostics,
                    "STR_CFG_NONVOID_FALLOFF",
                    $"非 void 方法的 B{block.Id} 缺少显式终结符。");
            }

            if (jumpTable is not null)
            {
                for (var index = 0; index < jumpTable.Cases.Length; index++)
                {
                    var item = jumpTable.Cases[index];
                    edges.Add(new StructuredControlFlowEdge(
                        block.Id,
                        item.TargetBlock,
                        StructuredEdgeKind.SwitchCase,
                        index,
                        item.Evidence));
                }

                edges.Add(new StructuredControlFlowEdge(
                    block.Id,
                    jumpTable.DefaultBlock,
                    StructuredEdgeKind.SwitchDefault,
                    null,
                    jumpTable.Evidence));
                continue;
            }

            if (terminator is SemanticStatement.Branch direct)
            {
                edges.Add(new StructuredControlFlowEdge(
                    block.Id,
                    direct.TargetBlock,
                    StructuredEdgeKind.Direct,
                    null,
                    direct.Evidence));
            }
            else if (terminator is SemanticStatement.ConditionalBranch conditional)
            {
                edges.Add(new StructuredControlFlowEdge(
                    block.Id,
                    conditional.TrueBlock,
                    StructuredEdgeKind.True,
                    null,
                    conditional.Evidence));
                edges.Add(new StructuredControlFlowEdge(
                    block.Id,
                    conditional.FalseBlock,
                    StructuredEdgeKind.False,
                    null,
                    conditional.Evidence));
            }
        }

        // 异常边独立于终结符：一个块可以既正常跳转、又在抛出时转到落地点，带 jump table
        // 的块也不例外，所以放在主循环之后统一补，避开上面的 continue。
        foreach (var block in blocks.Values)
        {
            foreach (var target in block.ExceptionSuccessors)
            {
                edges.Add(new StructuredControlFlowEdge(
                    block.Id,
                    target,
                    StructuredEdgeKind.Exception,
                    null,
                    EvidenceSet.Empty));
            }
        }

        foreach (var edge in edges.Where(edge => !blocks.ContainsKey(edge.Target)))
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_CFG") == "1")
            {
                Console.Error.WriteLine($"[cfg-bad-target] {method.Method} B{edge.Source} -> B{edge.Target} ({edge.Kind})");
            }

            Error(
                diagnostics,
                "STR_CFG_BAD_TARGET",
                $"B{edge.Source} 指向不存在的 B{edge.Target}。");
        }

        var reachable = Reach(method.EntryBlockId, blocks, edges);
        var reachableWithExceptions = Reach(
            method.EntryBlockId,
            blocks,
            edges,
            withExceptions: true);
        foreach (var id in blocks.Keys.Where(id => !reachable.Contains(id)).Order())
        {
            // 只靠异常边到达的落地点不参与区域归约（归约规则里没有"从抛出点进入"
            // 这种入边）。goto/dispatcher 形态会把它们补进输出，Structured 不会——
            // 所以这条诊断只说"不参与归约"，会不会真丢由发射端按形态判断。
            diagnostics.Add(new DecompilerDiagnostic(
                "STR_CFG_UNREACHABLE",
                DiagnosticSeverity.Warning,
                $"基本块 B{id} 从普通入口不可达，不参与可达区域归约"
                + (reachableWithExceptions.Contains(id)
                    ? "；它经 LSDA 异常边可达，显式控制流形态仍会输出它。"
                    : "；经异常边也不可达。")));
        }

        var outgoing = edges.ToLookup(edge => edge.Source);
        var incoming = edges.ToLookup(edge => edge.Target);
        var nodes = blocks.ToImmutableDictionary(
            item => item.Key,
            item => new ControlFlowNode(
                item.Value,
                switches[item.Key],
                [.. outgoing[item.Key]],
                [.. incoming[item.Key]]));
        return new ControlFlowGraph(
            method.EntryBlockId,
            nodes,
            edges.ToImmutableArray(),
            reachable,
            diagnostics.ToImmutableArray(),
            [],
            reachableWithExceptions);
    }

    private static void ValidateTerminator(
        SemanticBlock block,
        SwitchStructure? jumpTable,
        ICollection<DecompilerDiagnostic> diagnostics)
    {
        var terminatorIndexes = block.Statements
            .Select((statement, index) => (statement, index))
            .Where(item => StructuredStatementFactory.IsTerminator(item.statement))
            .Select(item => item.index)
            .ToArray();
        if (terminatorIndexes.Any(index => index != block.Statements.Length - 1))
        {
            Error(
                diagnostics,
                "STR_CFG_MID_BLOCK_TERMINATOR",
                $"B{block.Id} 在块尾之前含控制转移。");
        }

        if (jumpTable is not null && terminatorIndexes.Length > 0)
        {
            diagnostics.Add(new DecompilerDiagnostic(
                "STR_CFG_SWITCH_OVERRIDE",
                DiagnosticSeverity.Warning,
                $"B{block.Id} 的 jump table 事实覆盖普通分支终结符。"));
        }
    }

    /// <param name="withExceptions">
    /// 是否沿 LSDA 异常边走。区域归约只认正常控制流（<c>false</c>）——归约规则里
    /// 没有"从抛出点进入"这种入边。但落地点里是真实的 catch 代码，判断"哪些块该
    /// 出现在输出里"必须算上异常边（<c>true</c>），否则整段 catch 被当成死块丢掉。
    /// </param>
    private static ImmutableHashSet<int> Reach(
        int entry,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IEnumerable<StructuredControlFlowEdge> edges,
        bool withExceptions = false)
    {
        if (!blocks.ContainsKey(entry))
        {
            return [];
        }

        var bySource = edges.ToLookup(edge => edge.Source);
        var seen = new HashSet<int>();
        var pending = new Queue<int>();
        pending.Enqueue(entry);
        while (pending.TryDequeue(out var current))
        {
            if (!seen.Add(current))
            {
                continue;
            }

            foreach (var edge in bySource[current])
            {
                if (edge.Kind == StructuredEdgeKind.Exception && !withExceptions)
                {
                    continue;
                }

                if (blocks.ContainsKey(edge.Target) && !seen.Contains(edge.Target))
                {
                    pending.Enqueue(edge.Target);
                }
            }
        }

        return seen.ToImmutableHashSet();
    }

    private static void Error(
        ICollection<DecompilerDiagnostic> diagnostics,
        string code,
        string message) =>
        diagnostics.Add(new DecompilerDiagnostic(
            code,
            DiagnosticSeverity.Error,
            message));

    private static bool ValidateSwitch(
        SwitchStructure jumpTable,
        int blockId,
        ICollection<DecompilerDiagnostic> diagnostics)
    {
        var constants = jumpTable.Cases
            .Select(item => item.Match)
            .OfType<SemanticExpression.Constant>()
            .ToArray();
        if (constants.Length != jumpTable.Cases.Length)
        {
            Error(
                diagnostics,
                "STR_SWITCH_NON_CONSTANT_CASE",
                $"B{blockId} 的 jump table 包含非常量 case。");
            return false;
        }

        var duplicate = constants
            .GroupBy(CaseDuplicateKey)
            .FirstOrDefault(group => group.Count() > 1);
        if (duplicate is null)
        {
            return true;
        }

        Error(
            diagnostics,
            "STR_SWITCH_DUPLICATE_CASE",
            $"B{blockId} 的 jump table 包含重复 case 值。");
        return false;
    }

    private static (int Kind, decimal Numeric, object? Value) CaseDuplicateKey(SemanticExpression.Constant item) =>
        item.Value switch
        {
            null => (0, 0m, null),
            ulong u => (1, u, null),
            long s => (1, s, null),
            uint u => (1, u, null),
            int s => (1, s, null),
            ushort u => (1, u, null),
            short s => (1, s, null),
            byte u => (1, u, null),
            sbyte s => (1, s, null),
            char c => (1, c, null),
            _ => (2, 0m, item.Value)
        };
}
