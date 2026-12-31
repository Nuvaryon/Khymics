using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

internal sealed partial class RegionStructurer
{
    private readonly ControlFlowGraph _graph;
    private readonly ControlFlowAnalysis _analysis;
    private readonly EdgeCoverageTracker _coverage;
    private readonly HashSet<int> _visited = [];
    private readonly HashSet<int> _absorbed = [];
    private readonly ILookup<int, StructuredControlFlowEdge> _cutsBySource;
    private readonly HashSet<int> _cutTargets;
    private int _nextClonedLocalId = -1;
    private readonly Dictionary<int, HashSet<int>> _virtualGuardsCache = [];

    /// <summary>有 goto 跳过来、发块时要带标签的块。不同于切点：走进去照常归约，不会被写成 goto。</summary>
    private readonly HashSet<int> _jumpLabels = [];

    private readonly List<string> _failures = [];

    private static readonly bool TraceStructure =
        Environment.GetEnvironmentVariable("IL2CPP_TRACE_STRUCTURE") == "1";

    /// <summary>
    /// 多出口循环归约（<c>while (true)</c> + 次要出口写成显式 goto）。默认开；
    /// <c>IL2CPP_MULTIEXIT_LOOP=0</c> 关掉，用来在同一份构建上做 A/B。
    /// </summary>
    private static readonly bool MultiExitLoop =
        Environment.GetEnvironmentVariable("IL2CPP_MULTIEXIT_LOOP") != "0";

    /// <summary>
    /// 某次 try 归约认得出入口却没能收成 <c>try/catch</c>。这时不能把未覆盖的
    /// 异常边当成 invoke 落地点忽略，否则 foreach / 用户 catch 会被静默丢掉。
    /// </summary>
    public bool HasUnresolvedGuard => _guardFailures.Count > 0;

    /// <summary>
    /// 归约失败的原因，按出现顺序去重记下。一份方法里不同区域会卡在不同地方，
    /// 只留第一条会把真正导致回退的那个盖掉。
    ///
    /// try 归约受阻的原因一并带上：它过去只挂在「仍有可达块未消费」那一条失败路径上，
    /// 而循环形状认不出来时走的是另一条，于是最关键的那句（比如「处理器不在当前区域」）
    /// 从来没出现在诊断里，查一次要靠临时加打印。
    /// </summary>
    public string? FailureReason
    {
        get
        {
            // 取前 24 条而不是 6：归约有五六条并列路径，每条失败各记一笔，6 条只够装下最先
            // 试的那两三条。后面那些恰恰是"具名形状为什么都不成立"的答案，被截掉的话读诊断
            // 的人会把"没记录"当成"没执行到"，照着错的方向查。
            var reasons = _failures.Take(24).ToList();
            if (GuardFailure is { } guard)
            {
                reasons.Add($"try 归约受阻：{guard}");
            }

            return reasons.Count == 0 ? null : string.Join("；", reasons);
        }
    }

    /// <summary>已记下的原因条数，配合 <see cref="RollbackFailures"/> 撤销一次失败尝试。</summary>
    private int FailureMark => _failures.Count;

    /// <summary>回滚到某个记号：那次尝试最终成功了，途中记的原因不该留下。</summary>
    private void RollbackFailures(int mark)
    {
        if (_failures.Count > mark)
        {
            _failures.RemoveRange(mark, _failures.Count - mark);
        }
    }

    private void NoteFailure(string why)
    {
        if (TraceStructure)
        {
            Console.Error.WriteLine($"[structure fail] {why}");
        }

        if (!_failures.Contains(why))
        {
            _failures.Add(why);
        }
    }

    /// <summary>
    /// try 归约受阻的原因，按出现顺序去重记下。
    ///
    /// 一份方法里可以有好几处 try 各自卡在不同地方，只留第一条会把后面那些真正
    /// 导致回退的原因盖掉——先撞上的往往还是外层那次无害的尝试。
    /// </summary>
    private readonly List<string> _guardFailures = [];

    private void NoteGuardFailure(string why)
    {
        if (TraceStructure)
        {
            Console.Error.WriteLine($"[structure guard-fail] {why}");
        }

        if (!_guardFailures.Contains(why))
        {
            _guardFailures.Add(why);
        }
    }

    private string? GuardFailure =>
        _guardFailures.Count == 0 ? null : string.Join("；", _guardFailures);

    /// <summary>没有块走到入口那步时的兜底说明，仅在没有真正的受阻原因时才拿来用。</summary>
    private string? _guardNotEntry;

    /// <summary>正在归约的 try 体已经表达掉的异常边，体内查覆盖时与已覆盖同等看待。</summary>
    private readonly HashSet<ControlFlowEdgeIdentity> _guardsInFlight = [];

    /// <summary>正在归约的源码 try 的处理器。体内再碰同一 handler 不是未决 guard。</summary>
    private readonly HashSet<int> _inFlightHandlers = [];

    /// <summary>正在归约的 try 体由外到内的处理器：抄进体里的收尾只能有归最内层那个 catch 管的调用。</summary>
    private readonly List<int> _handlerStack = [];

    /// <summary>正在归约的 try 入口与处理器对（覆盖 try 体与 catch 体）：允许同入口外层包内层，但禁止重入同一 (入口, 处理器)。</summary>
    private readonly HashSet<(int Entry, int Handler)> _inFlightGuardedEntries = [];

    /// <summary>正在归约 catch 体的 try（入口、处理器、受保护段）：catch 中若跳回这些块，禁止无保护复制或无跳转截断。</summary>
    private readonly List<(int Entry, int Handler, ImmutableHashSet<int> Region)> _inFlightCatchTries = [];

    /// <summary>正在复制出口段的起始块，防止环路自递归。</summary>
    private readonly HashSet<int> _inFlightExitRegions = [];


    public RegionStructurer(
        ControlFlowGraph graph,
        ControlFlowAnalysis analysis,
        EdgeCoverageTracker coverage,
        int? exitCopyBudget = null,
        CancellationToken cancellation = default,
        long? workLimit = null)
    {
        _graph = graph;
        _analysis = analysis;
        _coverage = coverage;
        _exitCopyBudget = exitCopyBudget;
        _cancellation = cancellation;
        _workLimit = workLimit;
        _cutsBySource = graph.CutEdges.ToLookup(edge => edge.Source);
        _cutTargets = graph.CutEdges.Select(edge => edge.Target).ToHashSet();
    }

    /// <summary>
    /// 多前驱的出口 / 收尾段最多抄多少条可见语句进各臂；空为不限。超出的段当成普通汇合块，只发一次。
    /// </summary>
    private readonly int? _exitCopyBudget;

    private bool WithinCopyBudget(IEnumerable<int> region) =>
        _exitCopyBudget is not { } budget
        || region.Sum(id => StructuredStatementFactory.Payload(_graph.Nodes[id])
            .Count(item => !StructuredContinuation.IsInvisible(item)
                && !(item is StructuredStatement.Semantic { Statement: var inner }
                    && (StructuredStatementFactory.IsRenamingCopy(inner) || budget == 0 && !StructuredStatementFactory.HasEffect(inner))))) <= budget;

    /// <summary>抄这块出口不会多出一份代码（只有一条前驱），或者在抄写预算之内。</summary>
    private bool MayCopyExit(int id) =>
        _graph.Nodes[id].Predecessors.Select(edge => edge.Source).Distinct().Count() <= 1
        || WithinCopyBudget(TryReturnTrampoline(id, out var exit) ? [id, exit] : [id]);

    public bool TryBuild(out StructuredStatement.Block body)
    {
        body = StructuredStatementFactory.Block([]);
        if (!_graph.IsValid)
        {
            NoteFailure("CFG 含错误诊断。");
            return false;
        }

        // 落地点只由抛出到达，正常可达集里没有它们；TryGuarded 要把它们收成
        // catch 体，所以区域里必须允许。消费不掉就整份退回 goto 形态。
        var universe = _graph.ReachableWithExceptions;
        bool success;
        try
        {
            success = TrySequence(
                _graph.EntryBlock,
                null,
                universe,
                null,
                null,
                out body,
                out _);
        }
        catch (RegionWorkExhaustedException)
        {
            NoteFailure($"区域归约的回溯超出工作量上限（工作量 {_effort}，{_work} 次序列归约，{_graph.Reachable.Count} 块）。");
            body = StructuredStatementFactory.Block([]);
            return false;
        }
        finally
        {
            if (TraceRegionWork)
            {
                Console.Error.WriteLine($"[region-work] {_work} 次序列归约 / {_graph.Reachable.Count} 块 / 上限 {WorkLimit} / 工作量 {_effort}");
            }
        }

        if (!success)
        {
            return false;
        }

        var consumed = _visited.Union(_absorbed).ToHashSet();
        if (!consumed.SetEquals(universe))
        {
            // 子句把 return/throw 尾块抄进 if 之后，那块不再有人走进去。
            // 它仍在 CFG 里可达，但不能因此整份退回 goto——源码里本来就是提前 return。
            foreach (var leftover in universe.Except(consumed).ToArray())
            {
                if (CanAbsorbCopiedExit(leftover))
                {
                    _absorbed.Add(leftover);
                }
            }

            consumed = _visited.Union(_absorbed).ToHashSet();
        }

        if (!consumed.SetEquals(universe))
        {
            // 未消费块是最直接的因，摆在已经记下的那些原因前面。
            _failures.Insert(
                0,
                $"归约后仍有可达块未消费：{string.Join(
                    ", ",
                    universe.Except(consumed).Order().Select(id => $"B{id}"))}"
                + ((GuardFailure ?? _guardNotEntry) is { } why ? $"（try 归约受阻：{why}）" : "")
                + "。");
            return false;
        }

        var coverageReport = _coverage.VerifyReachable(_graph);
        if (!coverageReport.IsComplete)
        {
            foreach (var missing in coverageReport.MissingEdges)
            {
                if (missing.Kind != StructuredEdgeKind.Exception)
                {
                    continue;
                }

                var missingHandler = FoldHandler(missing.Target);
                if (!IsPersonalityOnlyHandler(missingHandler)
                    || missing.Source == missingHandler
                    || HandlerBlocks().Contains(missing.Source)
                    || _graph.Nodes[missing.Source].Successors.Count(edge => edge.Kind == StructuredEdgeKind.Exception) > 1)
                {
                    NoteGuardFailure($"B{missing.Source}(handler B{missingHandler}) 异常边未由 try 覆盖");
                }
            }

            if (HasUnresolvedGuard)
            {
                return false;
            }
        }

        body = EnsureTrailingReturn(body);
        return true;
    }

    /// <summary>
    /// 共享 return 被抄进各条臂之后原块记成已消费；主路径若正好落在那个块上，方法体
    /// 就少了一条 <c>return</c>——发射出的 C# 是 CS0161「并非所有代码路径都返回值」。
    /// 把那条 return 补回体末。
    ///
    /// 只补带值的 return：<c>void</c> 方法直落到末尾本来就合法，补一条空 return 只是噪音。
    /// </summary>
    private StructuredStatement.Block EnsureTrailingReturn(StructuredStatement.Block body)
    {
        if (!FallsThrough(body))
        {
            return body;
        }

        var candidates = _graph.Reachable
            .Where(id => _absorbed.Contains(id)
                && StructuredStatementFactory.Terminator(_graph.Nodes[id].Block)
                    is SemanticStatement.Return { Value: not null })
            .ToArray();
        if (candidates.Length != 1)
        {
            return body;
        }

        return StructuredStatementFactory.Block([
            .. body.Statements,
            .. StructuredStatementFactory.Payload(_graph.Nodes[candidates[0]])
        ]);
    }

    /// <summary>
    /// 这段语句是否可能直落到末尾。以 return/throw/goto/continue/break 收尾、或以体内没有 break 的
    /// <c>while (true)</c> 收尾时都不会。
    /// </summary>
    private static bool FallsThrough(StructuredStatement statement) =>
        StructuredContinuation.CanCompleteNormally(statement);

    /// <summary>
    /// 正在归约的语句序列嵌了几层。<c>stop</c> 为空不等于在方法顶层：无出口子句、终结臂也以空 stop 归约，
    /// 而它们后面还跟着续流——走到共享的光秃 return 时那里不能「直落」，得照抄一句 return。
    /// </summary>
    private int _sequenceDepth;

    /// <summary>单方法时间预算。区域归约带回溯，病态的嵌套循环一次就能跑几分钟（juice TipsManager 的协程 MoveNext）。</summary>
    private readonly CancellationToken _cancellation;

    /// <summary>
    /// 区域归约里各处遇到对不上的形状会退回去换一种切法（候选汇合点、无出口子句、按两臂切开……），每层又按区域走一遍查询（BFS 距离、可达、出口），
    /// 嵌套一深代价就按层相乘：juice-fresh-match3 TipsManager.CheckPossibleCombines 一次尝试最多花了 1764 万（正常方法每次最多几万），
    /// 整个方法被 5 分钟时间预算取消、只剩 NotImplementedException。单次尝试按工作量（<see cref="Effort"/>）封顶，到顶就判这次归约失败；
    /// 外层的切边搜索同样按实际工作量计费。按工作量不按墙钟，同一份输入在忙闲不同的机器上得到同一份输出。
    /// </summary>
    private long WorkLimit => _workLimit ?? Math.Max(4_000_000L, (long)_graph.Reachable.Count * _graph.Reachable.Count * 64L);

    private readonly long? _workLimit;

    private long _work;

    /// <summary>
    /// 这次归约实际花的工作量：序列归约的次数，加上各处按区域走一遍的查询（BFS 距离、可达、区域出口、两臂覆盖）访问的结点数。
    /// 外层的切边搜索按它计费（<see cref="ControlFlowStructurer"/> 的 ReductionSearch）：每次尝试的代价随图的形状差很多，按块数估会低估。
    /// </summary>
    public long Effort => _effort;

    private long _effort;

    private static readonly bool TraceRegionWork = Environment.GetEnvironmentVariable("IL2CPP_TRACE_REGIONWORK") == "1";

    private sealed class RegionWorkExhaustedException : Exception;

    private bool TrySequence(
        int start,
        int? stop,
        ImmutableHashSet<int> allowed,
        LoopContext? loop,
        int? suppressedLoop,
        out StructuredStatement.Block body,
        out bool reachedStop,
        bool suppressStartLabel = false)
    {
        _cancellation.ThrowIfCancellationRequested();
        System.Runtime.CompilerServices.RuntimeHelpers.EnsureSufficientExecutionStack();
        _work++;
        if (++_effort > WorkLimit)
        {
            throw new RegionWorkExhaustedException();
        }

        _sequenceDepth++;
        try
        {
            return TrySequenceCore(start, stop, allowed, loop, suppressedLoop, out body, out reachedStop, suppressStartLabel);
        }
        finally
        {
            _sequenceDepth--;
        }
    }

    private bool TrySequenceCore(
        int start,
        int? stop,
        ImmutableHashSet<int> allowed,
        LoopContext? loop,
        int? suppressedLoop,
        out StructuredStatement.Block body,
        out bool reachedStop,
        bool suppressStartLabel = false)
    {
        var statements = new List<StructuredStatement>();
        int? current = start;
        reachedStop = false;
        while (current is { } id)
        {
            var suppressLabel = suppressStartLabel;
            suppressStartLabel = false;
            if (id == stop)
            {
                EnsureContinuePrelude(stop, loop, statements);
                reachedStop = true;
                break;
            }

            // 外层两出口预先标成切点的共享中途块：臂内只许 goto，标签由外层发。
            // 顶层 stop 为空，会走进去发标签和体。
            if (stop is not null
                && id != start
                && _cutTargets.Contains(id)
                && !_visited.Contains(id))
            {
                statements.Add(new StructuredStatement.Goto(
                    $"B{id}",
                    StructuredStatementFactory.NodeEvidence(_graph.Nodes[id])));
                current = null;
                reachedStop = false;
                break;
            }

            if (_absorbed.Contains(id))
            {
                // 共享「做事 + return」尾巴已经抄进各 case 臂。再走进去只会把
                // 已经归约好的 if 打回 goto。
                //
                // 但这条路径同样得执行那段尾巴：当成「到了 stop」会让本该退出的路径接着跑汇合之后的代码
                // （`if (!busted) { … } else { 旋转; return; }` 的 else 臂变成空臂）。顶层的光秃 void return
                // 直落方法末尾等价，照旧收尾；其余照抄一份出口，抄不了判失败。
                if (stop is null && _sequenceDepth == 1 && IsBareVoidReturn(id))
                {
                    reachedStop = true;
                    break;
                }

                if (TryEmitSharedExit(id, statements)
                    || TryEmitExit(id, statements)
                    || TryEmitExitRegion(id, loop, statements))
                {
                    current = null;
                    continue;
                }

                if (loop is not null && TryEmitPhiCopyContinueHop(id, stop, loop, statements, out var absorbedHopReachedStop))
                {
                    if (absorbedHopReachedStop)
                    {
                        reachedStop = true;
                        break;
                    }

                    current = null;
                    continue;
                }

                NoteFailure($"B{id} 的出口尾巴已抄进别的臂，这条路径又走到它却抄不出来。");
                body = StructuredStatementFactory.Block([]);
                return false;
            }

            if (_visited.Contains(id))
            {
                // catch 分派器两臂常汇到同一块 return：clang 给嵌套 invoke 的落地点
                // 再跳进另一臂的收尾。那块只经异常边到达，第一臂已经发出过 return，
                // 第二臂再走进去不是「抢块」，是同一条 catch 尾巴。
                if (!_graph.Reachable.Contains(id)
                    && (IsTerminalExit(id) || IsSharedReturnClause(id)))
                {
                    reachedStop = true;
                    break;
                }

                // Itanium LSDA 的类型选择子两臂还会共享一段多块 cleanup
                // （Dispose + resume unwind）。单块 return 不够；落地点走进
                // 已经发出的那一段时，把尾巴再抄一份，不能当成抢块。
                if ((IsSharedExceptionCleanup(id)
                        || IsFinallySharedCleanup(start, id))
                    && (TryEmitSharedExit(id, statements)
                        || TryEmitExit(id, statements)
                        || TryEmitExitRegion(id, loop, statements)))
                {
                    current = null;
                    continue;
                }

                if (stop is null
                    && loop is not null
                    && start == loop.Header
                    && suppressedLoop == loop.Header
                    && id == loop.Header
                    && loop.ContinueTarget == loop.Header
                    && loop.ContinuePrelude.IsDefaultOrEmpty)
                {
                    // `while (true)` 体本身那一段（从头起）的续流走回环头（多半是内层循环的出口就是外层环头）：
                    // 体末直落回头就是这条回边，不是抢块，照旧收尾。
                    reachedStop = true;
                    current = null;
                    continue;
                }

                if (stop is null)
                {
                    // 顶层续流走进已经发出的共享尾巴（查找循环 miss 和
                    // 某条 switch 臂的中途汇合）。再走一遍是抢块；写成 goto
                    // 需要标签已在外层。
                    //
                    // 不能「当作这段已经结束」：那块是在别的臂里发出的，这条路径还没执行它。
                    // `if (a) { …; if (c) goto J; … } J: …` 里 J 被内层臂吃掉之后，外层 if 的另一臂
                    // 直接落到方法末尾，J 那段代码在这条路上凭空消失。以 return/throw 收尾的短尾巴
                    // 照抄一份（抄出口语义等价）；抄不了就判失败，交给切边或显式控制流。
                    if (_cutTargets.Contains(id))
                    {
                        statements.Add(new StructuredStatement.Goto(
                            $"B{id}",
                            StructuredStatementFactory.NodeEvidence(_graph.Nodes[id])));
                    }
                    else if (!TryEmitSharedExit(id, statements)
                        && !TryEmitExit(id, statements)
                        && !TryEmitExitRegion(id, loop, statements)
                        && !(loop is not null && TryEmitThinLoopTransfer(id, loop, statements))
                        && !(loop is not null && TryEmitPhiCopyContinueHop(id, stop, loop, statements, out _)))
                    {
                        NoteFailure($"B{id} 已在别的区域里发出，续流又走到它（stop=<exit>）。");
                        body = StructuredStatementFactory.Block([]);
                        return false;
                    }

                    reachedStop = true;
                    current = null;
                    continue;
                }

                // 已经发出过的薄跳板（几句局部赋值、直跳到本段 stop）：几条臂共用的 `x = 0; break;` 尾巴。
                // 再抄一份赋值、当作走到 stop——和尾巴复制拆薄汇合是同一回事，只是在这里按需做。
                if (stop is { } thinStop && TryEmitThinTrampoline(id, thinStop, statements))
                {
                    EnsureContinuePrelude(stop, loop, statements);
                    reachedStop = true;
                    break;
                }

                if (stop is { } clauseStop
                    && loop is not null
                    && TryEmitThinLoopClause(id, clauseStop, loop, statements, out var clauseReachesStop))
                {
                    if (clauseReachesStop)
                    {
                        EnsureContinuePrelude(stop, loop, statements);
                        reachedStop = true;
                        break;
                    }

                    current = null;
                    continue;
                }

                if (stop is { } hopStop
                    && loop is not null
                    && TryEmitPhiCopyContinueHop(id, hopStop, loop, statements, out var hopReachedStop))
                {
                    if (hopReachedStop)
                    {
                        reachedStop = true;
                        break;
                    }

                    current = null;
                    continue;
                }

                // 上一个复合结构（内层循环、try、switch、if 的汇合）的续流落在外层循环的 continue 落点上：和一条直线边跳过去是一回事，
                // 写成 continue。例：foreach 里字符串 switch 的某个 case 体是一段 for 循环，跑完回到 MoveNext——这条臂的汇合点
                // 取的是 default 块时，循环的续流（环头）不是本段的 stop，以前到这里就判「被别的区域消费」，整棵判定树归约不了，
                // 整个方法退回显式控制流（g3 firstpass ES3Type_Mesh.ReadUnityObject：四百多行标志位）。
                if (loop is not null && TryLoopFollowTransfer(id, loop, statements))
                {
                    current = null;
                    continue;
                }

                NoteFailure($"B{id} 已被别的区域消费掉了"
                    + $"（stop={(
                        stop is { } stopId ? $"B{stopId}" : "<exit>")}，"
                    + $"allowed={allowed.Count}）。");
                body = StructuredStatementFactory.Block([]);
                return false;
            }

            if (!allowed.Contains(id))
            {
                // 上一个结构（try 之后 / if 的汇合）的续流落在区域外的收尾段上：区域故意不圈共享的 return / throw 尾巴，
                // 走到它就是这段的出口，照抄一份出口——与直线边走出区域同规。正在归约的 try 体里不抄：
                // 那段收尾本不受这个 try 保护，抄进来它抛的异常就会落进 catch。只有一句返回局部 / 常数的不会抛，照抄。
                // 迭代器的 `yield break` 同样是一句不会抛的返回（折回 yield 之后的 return false）。
                if ((_inFlightHandlers.Count == 0
                        || (!_graph.Reachable.Contains(id) && IsSharedExceptionCleanup(id) && !EscapesInnermostTry([id]))
                        || _graph.Nodes[id].Block.Statements is [SemanticStatement.Return
                    {
                        Value: null or SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant
                            or SemanticExpression.RuntimeIntrinsic { Name: "yield.break", Arguments.IsDefaultOrEmpty: true }
                    }])
                    && (TryEmitSharedExit(id, statements)
                        || TryEmitExit(id, statements)
                        || TryEmitExitRegion(id, loop, statements)))
                {
                    current = null;
                    continue;
                }

                NoteFailure($"B{id} 不在当前区域内"
                    + $"（stop={(
                        stop is { } stopId ? $"B{stopId}" : "<exit>")}，"
                    + $"allowed={allowed.Count}）。");
                body = StructuredStatementFactory.Block([]);
                return false;
            }

            // 循环头同时也是 try 入口：源码 `try { while (…) {…} } catch`，或头块自己
            // 就是受保护调用（il2cpp 的 MoveNext / Dispose 常编成这样）。先收 try，
            // 体内再归约 while；先收循环会把入口消费掉，handler 永远拼不进去。
            // foreach 的 try 在体里、入口不是头，走下面原来的循环优先，不受影响。
            // 循环头也可能是 goto 的落点（切点 / 越过 goto 区域的跳转）：标签发在循环语句之前，跳过去就是从头进循环。
            var headerLabel = !suppressLabel
                && id != suppressedLoop
                && _analysis.Loops.ContainsKey(id)
                && (_cutTargets.Contains(id) || _jumpLabels.Contains(id));
            var beforeGuard = statements.Count;
            if (id != suppressedLoop
                && GuardedEntries().TryGetValue(id, out var loopHandlers)
                && loopHandlers.Any(handler => !_inFlightHandlers.Contains(handler))
                && _analysis.Loops.ContainsKey(id)
                && TryGuardedBeforeLoop(id, allowed, loop, statements, out var afterOuterGuard, suppressLabel))
            {
                if (headerLabel)
                {
                    statements.Insert(beforeGuard, new StructuredStatement.Label(
                        $"B{id}",
                        StructuredStatementFactory.NodeEvidence(_graph.Nodes[id])));
                }

                current = afterOuterGuard;
                continue;
            }

            if (id != suppressedLoop
                && _analysis.Loops.TryGetValue(id, out var naturalLoop)
                && naturalLoop.Nodes.IsSubsetOf(allowed))
            {
                if (headerLabel)
                {
                    statements.Add(new StructuredStatement.Label(
                        $"B{id}",
                        StructuredStatementFactory.NodeEvidence(_graph.Nodes[id])));
                }

                if (!TryBuildLoop(
                        naturalLoop,
                        allowed,
                        loop,
                        out var loopStatement,
                        out current))
                {
                    NoteFailure($"B{id} 的自然循环不能按 while/do-while 规则归约。");
                    body = StructuredStatementFactory.Block([]);
                    return false;
                }

                statements.Add(loopStatement);
                continue;
            }

            if (TraceStructure && _analysis.Loops.TryGetValue(id, out var tracedLoop))
            {
                // 诊断：环头走到这里却**没进**循环归约时，把三件事一次打全——
                // 是不是被 suppressedLoop 抑制、allowed 集合多大、环节点是否超出区域。
                Console.Error.WriteLine(
                    $"[structure loop-skip] header=B{id}"
                    + $" suppressed={id == suppressedLoop}"
                    + $" nodes=[{string.Join(",", tracedLoop.Nodes.Order())}]"
                    + $" subset={tracedLoop.Nodes.IsSubsetOf(allowed)}"
                    + $" allowed={string.Join(",", allowed.Order().Select(item => $"B{item}"))}");
            }

            if (id != suppressedLoop
                && _analysis.Loops.ContainsKey(id)
                && !(_analysis.Loops.TryGetValue(id, out var overflowed)
                    && overflowed.Nodes.IsSubsetOf(allowed)))
            {
                // 循环节点超出当前区域：嵌套循环的父区域没把它整个圈进来。这本身是明确的
                // 形状问题，记下来，免得在外层被误判成普通的「不是单后继」。
                NoteFailure($"B{id} 的自然循环节点超出当前区域（allowed={allowed.Count}），无法整体归约。");
                body = StructuredStatementFactory.Block([]);
                return false;
            }

            var node = _graph.Nodes[id];
            _visited.Add(id);
            if (!suppressLabel && (_cutTargets.Contains(id) || _jumpLabels.Contains(id)))
            {
                statements.Add(new StructuredStatement.Label(
                    $"B{id}",
                    StructuredStatementFactory.NodeEvidence(node)));
            }

            var payloadStart = statements.Count;
            statements.AddRange(StructuredStatementFactory.Payload(node));

            // 受 LSDA 保护的块：本块载荷收进 try，落地点归约成 catch 体。
            // 收不成就原样往下走，让正常控制流规则处理。
            if (TryGuarded(node, payloadStart, allowed, loop, statements, out var afterGuard, suppressLabel))
            {
                current = afterGuard;
                continue;
            }

            if (node.Switch is { } jumpTable)
            {
                if (!TrySwitch(node, jumpTable, stop, allowed, loop, statements, out current))
                {
                    NoteFailure($"B{id} 的 switch 不能在汇合点处归约。");
                    body = StructuredStatementFactory.Block([]);
                    return false;
                }

                continue;
            }

            var cuts = _cutsBySource[id].ToArray();
            if (cuts.Length > 0)
            {
                if (!TryEmitCutTransfer(node, cuts, statements, out current))
                {
                    NoteFailure($"B{id} 的显式 goto 转移无法表达。");
                    body = StructuredStatementFactory.Block([]);
                    return false;
                }

                continue;
            }

            var normal = node.NormalSuccessors.ToArray();
            if (normal.Length == 0)
            {
                current = null;
                continue;
            }

            if (normal.Length == 1
                && normal[0] is { Kind: StructuredEdgeKind.Direct } direct)
            {
                _coverage.Cover(direct);
                // 落到本段 stop 就是自然收尾。do-while 的 stop 正是条件块（也是
                // ContinueTarget），这里若先发 continue，体末会多一条无意义的
                // `continue;`。但条件块上的载荷（i++、重读 Count）仍要写进体末，
                // 否则后判断用的是循环开始时的旧值。
                if (direct.Target == stop)
                {
                    AppendContinuePrelude(stop, loop, statements);
                    current = stop;
                }
                else if (TryLoopTransfer(direct, loop, statements))
                {
                    current = null;
                }
                else if (!allowed.Contains(direct.Target)
                    || IsSharedTerminatingTail(direct.Target)
                    || IsSharedReturnClause(direct.Target))
                {
                    // 子句区域故意不把共享 return/throw 尾块圈进来：那是
                    // `if (!cond) return;` 的出口，不是这个区域的成员。
                    // 枚举 switch 降成 if 链时，StartCoroutine+赋值+return 这类尾巴
                    // 仍在 allowed 里，但有 3+ 条 case 臂汇入；走进去会把 B19 消费两次。
                    if (TryEmitSharedExit(direct.Target, statements)
                        || TryEmitExit(direct.Target, statements)
                        || TryEmitExitRegion(direct.Target, loop, statements))
                    {
                        current = null;
                    }
                    else if (!allowed.Contains(direct.Target))
                    {
                        NoteFailure($"B{id} 到 B{direct.Target} 的直接边越出当前区域，"
                            + "且不能解释为 break/continue/return。");
                        body = StructuredStatementFactory.Block([]);
                        return false;
                    }
                    else
                    {
                        current = direct.Target;
                    }
                }
                else
                {
                    current = direct.Target;
                }

                continue;
            }

            var trueEdge = normal.SingleOrDefault(
                edge => edge.Kind == StructuredEdgeKind.True);
            var falseEdge = normal.SingleOrDefault(
                edge => edge.Kind == StructuredEdgeKind.False);
            if (trueEdge is null
                || falseEdge is null
                || StructuredStatementFactory.Terminator(node.Block)
                    is not SemanticStatement.ConditionalBranch branch)
            {
                NoteFailure($"B{id} 不是可识别的单后继或二路条件块"
                    + $"（后继 {normal.Length} 条：[{string.Join(
                        ", ",
                        normal.Select(edge => $"{edge.Kind}→B{edge.Target}"))}]，"
                    + $"终结符 {StructuredStatementFactory.Terminator(node.Block)?.GetType().Name
                        ?? "无"}）。");
                body = StructuredStatementFactory.Block([]);
                return false;
            }

            if (TryLoopConditional(
                    branch,
                    trueEdge,
                    falseEdge,
                    loop,
                    allowed,
                    stop,
                    statements,
                    out current,
                    out var handled))
            {
                if (handled)
                {
                    AbsorbContinueHop(trueEdge.Target, loop);
                    AbsorbContinueHop(falseEdge.Target, loop);
                    // `if (c) break;` 的另一臂直接落到 do-while 的条件块：那条边和
                    // 直线边一样是真的走进 latch，条件块上的载荷（attempts++）要写进体末。
                    if (current == stop)
                    {
                        AppendContinuePrelude(stop, loop, statements);
                    }

                    continue;
                }
            }
            else
            {
                NoteFailure($"B{id} 的条件边不能解释为当前循环的 break/continue。");
                body = StructuredStatementFactory.Block([]);
                return false;
            }

            if (TryGuardedSwitch(node, trueEdge, falseEdge, stop, allowed, loop, statements, out current))
            {
                continue;
            }

            if (!TryConditional(
                    branch,
                    trueEdge,
                    falseEdge,
                    stop,
                    allowed,
                    loop,
                    statements,
                    out current))
            {
                NoteFailure($"B{id} 的两个分支无法在后支配汇合点处归约。");
                body = StructuredStatementFactory.Block([]);
                return false;
            }
        }

        body = StructuredStatementFactory.Block(statements);
        return true;
    }

    /// <summary>
    /// 跳转表前的上界守卫 <c>if (idx &gt; N) goto default; else goto br块</c>：守卫和 <c>br</c> 是同一个
    /// switch，源码里只有一条 <c>switch</c>。分开归约时结构化图上 <c>br</c> 块有一条 SwitchDefault 边
    /// 指向 default 块，守卫这颗 if 的弱汇合点就算成了 default 块本身（从 <c>br</c> 一步可达），
    /// switch 于是以 default 块为 stop——可各条 case 臂去的是 switch 之后的真汇合，一条都到不了，
    /// 全部退成 goto。这里把守卫吃掉，直接按 switch 归约：default 边就是守卫越界那一侧，
    /// 汇合点由守卫块支配。<c>br</c> 块自己不能带载荷（那些语句只在走表时执行），
    /// 也只能有守卫这一个前驱。
    /// </summary>
    private bool TryGuardedSwitch(
        ControlFlowNode guard,
        StructuredControlFlowEdge trueEdge,
        StructuredControlFlowEdge falseEdge,
        int? stop,
        ImmutableHashSet<int> allowed,
        LoopContext? loop,
        List<StructuredStatement> statements,
        out int? next)
    {
        next = null;
        foreach (var (dispatchEdge, defaultEdge) in new[] { (falseEdge, trueEdge), (trueEdge, falseEdge) })
        {
            if (!_graph.Nodes.TryGetValue(dispatchEdge.Target, out var dispatch)
                || dispatch.Switch is null)
            {
                continue;
            }

            var table = dispatch.Switch;
            if (table.DefaultBlock != defaultEdge.Target
                || dispatch.Block.Id == guard.Block.Id
                || _visited.Contains(dispatch.Block.Id)
                || !allowed.Contains(dispatch.Block.Id)
                || _cutTargets.Contains(dispatch.Block.Id)
                || _cutsBySource[dispatch.Block.Id].Any()
                || _analysis.Loops.ContainsKey(dispatch.Block.Id)
                || GuardedEntries().TryGetValue(dispatch.Block.Id, out var dispatchHandlers)
                    && dispatchHandlers.Any(handler => !_inFlightHandlers.Contains(handler))
                || dispatch.Predecessors.Count(edge => edge.Kind != StructuredEdgeKind.Exception) != 1
                || StructuredStatementFactory.Payload(dispatch).Length != 0)
            {
                continue;
            }

            var before = SnapshotState();
            var mark = FailureMark;
            _visited.Add(dispatch.Block.Id);
            var inner = new List<StructuredStatement>();
            if (TrySwitch(dispatch, table, stop, allowed, loop, inner, out next, guard.Block.Id))
            {
                _coverage.Cover(trueEdge);
                _coverage.Cover(falseEdge);
                statements.AddRange(inner);
                RollbackFailures(mark);
                return true;
            }

            RestoreState(before);
            next = null;
        }

        return false;
    }

    /// <summary>
    /// 把被摘掉的边发成显式 goto。摘边只影响形状匹配，控制流本身必须原样保留。
    /// </summary>
    private bool TryEmitCutTransfer(
        ControlFlowNode node,
        IReadOnlyList<StructuredControlFlowEdge> cuts,
        ICollection<StructuredStatement> statements,
        out int? next)
    {
        next = null;
        if (node.Switch is not null)
        {
            return false;
        }

        var terminator = StructuredStatementFactory.Terminator(node.Block);
        if (terminator is SemanticStatement.Branch && cuts.Count == 1)
        {
            statements.Add(Jump(cuts[0]));
            return true;
        }

        if (terminator is not SemanticStatement.ConditionalBranch branch)
        {
            return false;
        }

        var cutTrue = cuts.FirstOrDefault(
            edge => edge.Kind == StructuredEdgeKind.True);
        var cutFalse = cuts.FirstOrDefault(
            edge => edge.Kind == StructuredEdgeKind.False);
        if (cutTrue is not null && cutFalse is not null)
        {
            statements.Add(new StructuredStatement.If(
                branch.Condition,
                StructuredStatementFactory.Block([Jump(cutTrue)]),
                StructuredStatementFactory.Block([Jump(cutFalse)]),
                branch.Evidence));
            return true;
        }

        var remaining = node.NormalSuccessors.FirstOrDefault(edge =>
            cuts.All(cut => cut.Target != edge.Target || cut.Kind != edge.Kind));
        if (remaining is null
            || node.NormalSuccessors.Count(edge =>
                cuts.All(cut => cut.Target != edge.Target || cut.Kind != edge.Kind)) != 1)
        {
            return false;
        }

        var taken = cutTrue ?? cutFalse!;
        statements.Add(new StructuredStatement.If(
            cutTrue is not null
                ? branch.Condition
                : StructuredStatementFactory.Negate(branch.Condition),
            StructuredStatementFactory.Block([Jump(taken)]),
            null,
            branch.Evidence));
        _coverage.Cover(remaining);
        next = remaining.Target;
        return true;
    }

    private StructuredStatement Jump(StructuredControlFlowEdge edge)
    {
        _coverage.Cover(edge);
        return new StructuredStatement.Goto($"B{edge.Target}", edge.Evidence);
    }

    private bool TryConditional(
        SemanticStatement.ConditionalBranch branch,
        StructuredControlFlowEdge trueEdge,
        StructuredControlFlowEdge falseEdge,
        int? outerStop,
        ImmutableHashSet<int> allowed,
        LoopContext? loop,
        ICollection<StructuredStatement> statements,
        out int? next)
    {
        next = null;
        var sourceId = trueEdge.Source;
        // 外层 if 已经有续流（outerStop），本侧却跳进共享 return：这是源码里的
        // `if (!cond) return;`。必须先按无出口子句收，否则死后支配点落到函数出口，
        // TryArm 会把外层续流（`holdTime +=`）吞进这个 if。
        // 方法末尾的 `if (x != null) { 工作; }` 两侧都回到同一个 return，没有外层续流，
        // 走汇合点才能保持对照源码的形状，不能先收成 `if (x == null) return;`。
        if (outerStop is { } continuation
            && IsEarlyReturnAgainst(
                trueEdge.Target,
                falseEdge.Target,
                continuation,
                allowed))
        {
            var beforeClause = SnapshotState();
            if (TryNoExitClause(
                    branch,
                    trueEdge,
                    falseEdge,
                    allowed,
                    loop,
                    statements,
                    out next))
            {
                return true;
            }

            RestoreState(beforeClause);
        }

        var postDominator = _analysis.NearestCommonPostDominator(
            trueEdge.Target,
            falseEdge.Target);
        var weakJoin = FindWeakJoin(
            sourceId,
            trueEdge.Target,
            falseEdge.Target,
            allowed,
            outerStop);
        // 提前 return 把死后支配点拖到函数出口。更近、且仍受此 if 支配的弱汇合
        // 才是源码里的 if 结束处（`holdTime +=` 而不是最后那个 `return`）。
        var join = postDominator is { } pd
            && IsTerminalExit(pd)
            && weakJoin is { } closer
            && closer != pd
            ? closer
            : postDominator ?? weakJoin;
        // 外层 arm 的 stop 是共享续流（读字段、null 检查），不是函数出口。
        // 内层 `if (c) goto 续流;` 并不支配那块——外层另一臂也会走进去——
        // FindWeakJoin 要求支配，死后支配点又被提前 return 拖到出口。
        // 两侧都能到达（或本身就是）这块续流时，它才是这个 if 的汇合点。
        // 后支配点是所在循环的下一圈（头 / continue 目标）或循环出口（break 目标）也一样：两臂只在
        // continue / break 之后才重新汇合，走不到那块续流的路就是 continue / break。这时只要有一臂在本圈内
        // 走得到续流就够了：另一臂本圈内走不到，它的每条路都离开这一圈（continue / break / return / throw），
        // 臂末不直落，汇合块由走得到的那臂承载。可达性不许绕过下一圈再回来。
        var continuesLoop = join is { } joined
            && loop is { } enclosingLoop
            && (joined == enclosingLoop.Header || joined == enclosingLoop.ContinueTarget || joined == enclosingLoop.Exit);
        var withinIteration = continuesLoop
            ? allowed.Remove(loop!.Header).Remove(loop.ContinueTarget)
            : allowed;
        var weakCovers = _weakJoinCovers;
        // 抄不得的出口（多前驱、超出抄写预算）不当出口看：各臂不会各写一份 return，它就是外层留下的汇合块。
        if (outerStop is { } armJoin
            && (!IsExitLike(armJoin) || !MayCopyExit(armJoin))
            && (continuesLoop
                ? CanReach(trueEdge.Target, armJoin, withinIteration)
                    || CanReach(falseEdge.Target, armJoin, withinIteration)
                : (join is null
                        || IsTerminalExit(join.Value)
                        || postDominator is null && join == weakJoin && !weakCovers)
                    && CanReach(trueEdge.Target, armJoin, allowed)
                    && CanReach(falseEdge.Target, armJoin, allowed)))
        {
            join = armJoin;
        }

        // 死后支配点落在外层 arm 的 stop 上，两侧其实更早就汇合了。
        // 仍用更近、且受此 if 支配的弱汇合，避免 TryArm 把共享后缀消费两次。
        // 弱汇合是 return / throw 块时不算：两侧只是都有提前退出，真正接着走的是外层 stop。
        // 有路绕得过去的弱汇合也不算：它只是几条臂共用的中途块（`case A: x = 0; break;`），两侧真正汇合在外层 stop。
        if (outerStop is { } parentStop
            && join == parentStop
            && weakJoin is { } nearer
            && nearer != parentStop
            && !IsTerminalExit(nearer)
            && weakCovers)
        {
            join = nearer;
        }

        if (TraceStructure)
        {
            Console.Error.WriteLine(
                $"[structure if] B{sourceId} true=B{trueEdge.Target} false=B{falseEdge.Target} "
                + $"pdom={(postDominator is { } p ? $"B{p}" : "none")} weak={(weakJoin is { } w ? $"B{w}" : "none")} "
                + $"join={(join is { } j ? $"B{j}" : "none")} outerStop={(outerStop is { } o ? $"B{o}" : "none")} "
                + $"allowed={allowed.Count}"
                + (postDominator is null
                    ? $" pdomT=[{string.Join(",", _analysis.PostDominators.GetValueOrDefault(trueEdge.Target)?.Order().Select(id => $"B{id}") ?? [])}]"
                        + $" pdomF=[{string.Join(",", _analysis.PostDominators.GetValueOrDefault(falseEdge.Target)?.Order().Select(id => $"B{id}") ?? [])}]"
                        + $" succF=[{string.Join(",", _graph.Nodes[falseEdge.Target].NormalSuccessors.Select(edge => $"B{edge.Target}:{edge.Kind}:{_graph.ReachableWithExceptions.Contains(edge.Target)}"))}]"
                    : ""));
        }

        if (join is null)
        {
            // 异常侧类型分派：两臂都要留下。无出口子句会先把 cleanup 臂收成
            // `if (selector != 1) { unwind }`，匹配的 catch 臂变成 leftover。
            // 必须先按两臂切开；失败再退回无出口子句。
            // 只有一臂走得到外层续流时不是分派：`catch (E) { x = null; }` 的 as 判断，判不中的那臂再抛，判中的那臂汇回 try 之后。
            // 按两臂切开会把续流连同后面的整段方法都圈进判中的那臂。
            var dispatchMark = FailureMark;
            if (!_graph.Reachable.Contains(sourceId)
                && !(outerStop is { } handlerStop
                    && CanReach(trueEdge.Target, handlerStop, allowed) != CanReach(falseEdge.Target, handlerStop, allowed))
                && TryCatchDispatchArms(
                    branch,
                    trueEdge,
                    falseEdge,
                    allowed,
                    loop,
                    statements,
                    out next))
            {
                return true;
            }

            if (TryNoExitClause(
                    branch,
                    trueEdge,
                    falseEdge,
                    allowed,
                    loop,
                    statements,
                    out next))
            {
                RollbackFailures(dispatchMark);
                return true;
            }

            // 无出口的循环（`while (true) { …; yield return …; }`，出口占位就是头）里没有后支配点：每条路都只在
            // 下一圈才汇合。循环头就是这个 if 的汇合点，按 continue 子句两臂各收到头为止——和后支配点恰好落在
            // 循环头的情形同一条路。有出口的循环里后支配点总有定义，不走这里。
            if (loop is { } endless
                && endless.Exit == endless.Header
                && TryContinueClause(
                    branch,
                    trueEdge,
                    falseEdge,
                    endless.ContinueTarget,
                    allowed,
                    loop,
                    statements,
                    out next))
            {
                RollbackFailures(dispatchMark);
                return true;
            }

            NoteFailure($"B{sourceId} 无后支配汇合点（B{trueEdge.Target}/B{falseEdge.Target}），"
                + DescribeNoExitFailure(sourceId, trueEdge.Target, falseEdge.Target, allowed));
        }
        if (join is { } joinId
            && joinId != outerStop
            && !allowed.Contains(joinId))
        {
            // 当全局后支配汇合点 joinId 落在当前区域外、且位于当前区域出口边界 outerStop 之后
            // （即 joinId 后支配 outerStop，例如 try 体内的 if 一条臂正常出到 finally/continuation，另一条臂提前返回/退出到公共尾声），
            // 在当前区域内部的真实汇合边界是 outerStop（双臂均达）或由后续 outerStop 分裂处理单臂早退（仅一臂达）。
            if (outerStop is { } stopBound
                && _analysis.PostDominators.TryGetValue(stopBound, out var stopPostDoms)
                && stopPostDoms.Contains(joinId))
            {
                var trueToStop = CanReach(trueEdge.Target, stopBound, allowed);
                var falseToStop = CanReach(falseEdge.Target, stopBound, allowed);
                if (trueToStop && falseToStop)
                {
                    join = stopBound;
                }
                else if (trueToStop != falseToStop)
                {
                    join = null;
                }
            }
        }

        if (join is { } outsideJoin
            && outsideJoin != outerStop
            && !allowed.Contains(outsideJoin))
        {
            // 封闭子句故意不把共享 return 圈进来（见 TryClosedExclusiveRegion）。
            // 子句里再来一个 if，死后支配点就是那块共享 return——它不在 allowed 里，
            // 但不能因此整份 Fallback。这正是源码里的 `if (b) return; work; return;`。
            // 汇合点是所在循环的头或 continue 落点：两臂各自 continue 回去，不需要在区域内汇合。
            if (loop is { } enclosing
                && (outsideJoin == enclosing.Header || outsideJoin == enclosing.ContinueTarget)
                && TryContinueClause(
                    branch,
                    trueEdge,
                    falseEdge,
                    outsideJoin,
                    allowed,
                    loop,
                    statements,
                    out next))
            {
                return true;
            }

            if (IsSharedReturnClause(outsideJoin) || IsTerminalExit(outsideJoin))
            {
                var beforeExit = SnapshotState();
                if (TryNoExitClause(
                        branch,
                        trueEdge,
                        falseEdge,
                        allowed,
                        loop,
                        statements,
                        out next))
                {
                    return true;
                }

                RestoreState(beforeExit);
            }

            NoteFailure($"B{sourceId} 的汇合点 B{outsideJoin} 不在当前区域。");
            return false;
        }

        _coverage.Cover(trueEdge);
        _coverage.Cover(falseEdge);
        if (join is null)
        {
            if (outerStop is { } stop)
            {
                var trueReachesStop = CanReach(
                    trueEdge.Target,
                    stop,
                    allowed);
                var falseReachesStop = CanReach(
                    falseEdge.Target,
                    stop,
                    allowed);
                if (trueReachesStop != falseReachesStop)
                {
                    var terminalEdge = trueReachesStop
                        ? falseEdge
                        : trueEdge;
                    var continuationEdge = trueReachesStop
                        ? trueEdge
                        : falseEdge;
                    var terminalRegion = ReachArm(
                        terminalEdge.Target,
                        allowed);
                    if (!TrySequence(
                            terminalEdge.Target,
                            null,
                            terminalRegion,
                            loop,
                            null,
                            out var terminalBlock,
                            out _))
                    {
                        return false;
                    }

                    statements.Add(new StructuredStatement.If(
                        trueReachesStop
                            ? StructuredStatementFactory.Negate(
                                branch.Condition)
                            : branch.Condition,
                        terminalBlock,
                        null,
                        branch.Evidence));
                    next = continuationEdge.Target;
                    return true;
                }
            }

            return TryCatchDispatchArms(
                branch,
                trueEdge,
                falseEdge,
                allowed,
                loop,
                statements,
                out next);
        }

        var beforeArms = SnapshotState();
        var trueArmOk = TryArm(
            trueEdge.Target,
            join.Value,
            allowed,
            loop,
            out var thenBlock,
            out var trueSequenceFailed);
        var falseSequenceFailed = false;
        StructuredStatement.Block elseBlock = StructuredStatementFactory.Block([]);
        var falseArmOk = trueArmOk && TryArm(
            falseEdge.Target,
            join.Value,
            allowed,
            loop,
            out elseBlock,
            out falseSequenceFailed);
        if (!trueArmOk || !falseArmOk)
        {
            RestoreState(beforeArms);
            // 死后支配点太远时，换更近的弱汇合。tail-duplication 把共享 continue
            // 尾巴拆成两条 latch 时，死后支配点会落在其中一条 latch 上，另一臂到不了；
            // 两侧都能回到循环头时，头才是这个 if 的汇合点。
            if (weakJoin is { } fallbackJoin
                && fallbackJoin != join.Value
                && TryArm(trueEdge.Target, fallbackJoin, allowed, loop, out thenBlock)
                && TryArm(falseEdge.Target, fallbackJoin, allowed, loop, out elseBlock))
            {
                join = fallbackJoin;
            }
            else
            {
                RestoreState(beforeArms);
                if (loop is not null
                    && outerStop is { } headerJoin
                    && headerJoin == loop.Header
                    && headerJoin != join.Value
                    && CanReach(trueEdge.Target, headerJoin, allowed)
                    && CanReach(falseEdge.Target, headerJoin, allowed)
                    && TryArm(trueEdge.Target, headerJoin, allowed, loop, out thenBlock)
                    && TryArm(falseEdge.Target, headerJoin, allowed, loop, out elseBlock))
                {
                    join = headerJoin;
                }
                else
                {
                    RestoreState(beforeArms);
                    // 剪枝 O(2^D) 指数回溯：若 join == outerStop 且 TrySequence(trueEdge.Target, outerStop, ...) 已在未消费任何 false 块时失败，
                    // 则 TryNoExitClause 发出 false 侧后把 next 设为 trueEdge.Target 继续跑同一段 (trueEdge.Target -> outerStop) 必然再次失败；
                    // 对称地，若 true 臂成功后 TrySequence(falseEdge.Target, outerStop, ...) 失败，仅允许 TryEmitSharedExit（不消费共享出口），
                    // 跳过与 trueArm 消费等价的 TryClosedExclusiveRegion(trueEdge) → continuation=falseEdge。
                    var skipAllContinuation = trueSequenceFailed && join == outerStop ? trueEdge.Target : (int?)null;
                    var skipExclusiveContinuation = falseSequenceFailed && join == outerStop ? falseEdge.Target : (int?)null;
                    return TryNoExitClause(
                        branch,
                        trueEdge,
                        falseEdge,
                        allowed,
                        loop,
                        statements,
                        out next,
                        skipAllContinuation,
                        skipExclusiveContinuation);
                }
            }
        }

        // 汇合点就是 do-while 的条件块：两臂里落到它的那条尾巴各自带上了条件块载荷（i++、重读 Count），
        // 而直接跳到汇合点的空臂什么都没有——载荷只会出现在一侧。把它从臂尾摘下来，在 if 之后写一次。
        var hoistPrelude = loop is { } latchLoop
            && join.Value == latchLoop.ContinueTarget
            && !latchLoop.ContinuePrelude.IsEmpty;
        if (hoistPrelude)
        {
            thenBlock = StripTrailingPrelude(thenBlock, loop!.ContinuePrelude);
            elseBlock = StripTrailingPrelude(elseBlock, loop.ContinuePrelude);
        }

        if (trueEdge.Target == join.Value && falseEdge.Target != join.Value)
        {
            statements.Add(new StructuredStatement.If(
                StructuredStatementFactory.Negate(branch.Condition),
                elseBlock,
                null,
                branch.Evidence));
        }
        else
        {
            statements.Add(new StructuredStatement.If(
                branch.Condition,
                thenBlock,
                falseEdge.Target == join.Value ? null : elseBlock,
                branch.Evidence));
        }

        if (hoistPrelude)
        {
            AppendContinuePrelude(join, loop, statements);
        }

        next = join;
        return true;
    }

    private const int MaximumThinTrampolineStatements = 3;

    /// <summary>
    /// 从 <paramref name="start"/> 沿单后继的薄块（只有局部 / 字段赋值，不调用、不抛）走到 <paramref name="stop"/>：
    /// 把这些赋值抄进当前段。走不到、块太厚或带异常边都不抄。
    /// </summary>
    private bool TryEmitThinTrampoline(int start, int stop, ICollection<StructuredStatement> statements)
    {
        var payload = new List<StructuredStatement>();
        var seen = new HashSet<int>();
        for (var current = start; current != stop; )
        {
            if (!seen.Add(current) || !_graph.Nodes.TryGetValue(current, out var node))
            {
                return false;
            }

            if (node.NormalSuccessors.Length != 1
                || _cutsBySource[current].Any()
                || node.Successors.Any(edge => edge.Kind == StructuredEdgeKind.Exception))
            {
                return false;
            }

            foreach (var item in StructuredStatementFactory.Payload(node))
            {
                if (StructuredContinuation.IsInvisible(item))
                {
                    continue;
                }

                if (!IsThinAssignment(item) || payload.Count >= MaximumThinTrampolineStatements)
                {
                    return false;
                }

                payload.Add(item);
            }

            current = node.NormalSuccessors[0].Target;
        }

        foreach (var item in payload)
        {
            statements.Add(item);
        }

        return true;
    }

    /// <summary>
    /// 没有 stop 的段（各臂自行收尾的 switch）走到已经发出过的薄跳板，而它的去向是所在循环的 continue / break：
    /// 抄一份赋值、接上那句转移。几条 case 臂共用的 <c>pos++; continue;</c>（<c>case ' ': case '\t':</c> 的体和
    /// <c>case '\0':</c> 里的 else 支被尾部合并成一块）——和 <see cref="TryEmitThinTrampoline"/> 同理，只是终点是循环转移而不是 stop。
    /// </summary>
    private bool TryEmitThinLoopTransfer(int id, LoopContext loop, ICollection<StructuredStatement> statements)
    {
        if (ThinLoopTransfer(id, loop) is not { } copied
            || !TryLoopTransfer(_graph.Nodes[id].NormalSuccessors[0], loop, copied))
        {
            return false;
        }

        foreach (var item in copied)
        {
            statements.Add(item);
        }

        return true;
    }

    /// <summary>
    /// 这一块是薄跳板（几句不调用的局部 / 字段赋值、不抛、单后继）且去向是所在循环的转移落点（与 <see cref="TryLoopTransfer"/> 认的那几种一致）时，
    /// 给出要抄的赋值；转移那一句由调用方接。只看图，不动归约状态。
    /// </summary>
    private List<StructuredStatement>? ThinLoopTransfer(int id, LoopContext loop)
    {
        if (!_graph.Nodes.TryGetValue(id, out var node)
            || _cutsBySource[id].Any()
            || node.NormalSuccessors is not [{ Target: var target }]
            || node.Successors.Any(edge => edge.Kind == StructuredEdgeKind.Exception)
            || !LoopTransferTargets(loop).Contains(target))
        {
            return null;
        }

        var copied = new List<StructuredStatement>();
        foreach (var item in StructuredStatementFactory.Payload(node))
        {
            if (StructuredContinuation.IsInvisible(item))
            {
                continue;
            }

            if (!IsThinAssignment(item) || copied.Count >= MaximumThinTrampolineStatements)
            {
                return null;
            }

            copied.Add(item);
        }

        return copied;
    }

    /// <summary>跳到这些块就是所在循环的 continue / break（<see cref="TryLoopTransfer"/> 认的那几种落点）。</summary>
    private static ImmutableHashSet<int> LoopTransferTargets(LoopContext loop)
    {
        var targets = ImmutableHashSet.Create(loop.Header, loop.ContinueTarget, loop.Exit);
        if (loop.IncrementTarget is { } increment)
        {
            targets = targets.Add(increment);
        }

        return targets
            .Union(loop.ContinueTrampolines ?? [])
            .Union(loop.ExtraExits ?? []);
    }

    /// <summary>薄跳板里容得下的语句：给局部 / 字段赋值，右边与接收者均不含调用、分配、访存、取下标或可抛运算。</summary>
    private static bool IsThinAssignment(StructuredStatement item) =>
        item is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign { Target: SemanticExpression.Local or SemanticExpression.Field, Value: var value } assign
        }
        && IsThinPureExpression(value)
        && (assign.Target is not SemanticExpression.Field { Receiver: { } receiver } || IsThinPureExpression(receiver));

    private static bool IsThinPureExpression(SemanticExpression root) =>
        !SemanticExpressionWalk.All(root).Any(expression =>
            expression is SemanticExpression.Call
                or SemanticExpression.NewObject
                or SemanticExpression.NewArray
                or SemanticExpression.Await
                or SemanticExpression.RuntimeIntrinsic
                or SemanticExpression.ArrayElement
                or SemanticExpression.Dereference
                or SemanticExpression.StackAlloc
                or SemanticExpression.Unknown
            || expression is SemanticExpression.Unary
                {
                    Operator: "*" or "deref" or "box" or "unbox" or "unbox_any" or "checked_cast" or "cast"
                }
            || (expression is SemanticExpression.Unary unary && SemanticAliasing.IsMutatingUnary(unary))
            || (expression is SemanticExpression.Binary
                {
                    Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un"
                } binary
                && !(binary.Operator is "/" or "%" or "div" or "rem"
                    && binary.Type is TypeConstraint.Float
                    && binary.Left.Type is not TypeConstraint.Integer
                    && binary.Right.Type is not TypeConstraint.Integer)));

    /// <summary>
    /// 已经发出过的薄子句又被别的臂走到：几句局部 / 字段赋值（不调用、不抛）加一条条件跳转，一个去向是当前循环的 break / continue，
    /// 另一个是本段的 stop 或同样是 break / continue——循环体里两个 case 共用的 <c>nesting--; if (nesting &lt; 1) 出环;</c>
    /// （<c>case '}': case ']':</c> 编成两处比较跳到同一块）。照抄一份：与薄跳板同理，只是收尾带一次判断；抄的是同样的语句、同样的去向。
    /// </summary>
    private bool TryEmitThinLoopClause(
        int id,
        int stop,
        LoopContext loop,
        List<StructuredStatement> statements,
        out bool reachesStop)
    {
        reachesStop = false;
        if (!_graph.Nodes.TryGetValue(id, out var node)
            || _cutsBySource[id].Any()
            || node.Successors.Any(edge => edge.Kind == StructuredEdgeKind.Exception)
            || StructuredStatementFactory.Terminator(node.Block) is not SemanticStatement.ConditionalBranch branch
            || node.NormalSuccessors.SingleOrDefault(edge => edge.Kind == StructuredEdgeKind.True) is not { } whenTrue
            || node.NormalSuccessors.SingleOrDefault(edge => edge.Kind == StructuredEdgeKind.False) is not { } whenFalse
            || whenTrue.Target == whenFalse.Target)
        {
            return false;
        }

        var payload = new List<StructuredStatement>();
        foreach (var item in StructuredStatementFactory.Payload(node))
        {
            if (StructuredContinuation.IsInvisible(item))
            {
                continue;
            }

            if (!IsThinAssignment(item) || payload.Count >= MaximumThinTrampolineStatements)
            {
                return false;
            }

            payload.Add(item);
        }

        if (!IsThinPureExpression(branch.Condition))
        {
            return false;
        }

        var trueAction = LoopAction(whenTrue, loop, stop);
        var falseAction = LoopAction(whenFalse, loop, stop);
        if (trueAction is null && whenTrue.Target != stop
            || falseAction is null && whenFalse.Target != stop
            || trueAction is null && falseAction is null
            || trueAction is StructuredStatement.Goto
            || falseAction is StructuredStatement.Goto)
        {
            return false;
        }

        statements.AddRange(payload);
        if (trueAction is not null && falseAction is not null)
        {
            statements.Add(new StructuredStatement.If(
                branch.Condition,
                StructuredStatementFactory.Block([trueAction]),
                StructuredStatementFactory.Block([falseAction]),
                branch.Evidence));
            return true;
        }

        statements.Add(trueAction is not null
            ? new StructuredStatement.If(branch.Condition, StructuredStatementFactory.Block([trueAction]), null, branch.Evidence)
            : new StructuredStatement.If(
                StructuredStatementFactory.Negate(branch.Condition),
                StructuredStatementFactory.Block([falseAction!]),
                null,
                branch.Evidence));
        reachesStop = true;
        return true;
    }

    /// <summary>
    /// 这段直落进 do-while 的条件块（ContinueTarget）收尾：条件块载荷（i++、重读 Count）要写在体末。
    /// 直线边和 if / switch 的汇合已经各自写过（体末正是那批对象），无出口子句等其余形状走到 stop 时在这里补；
    /// 体末以跳转收尾（return / break / continue）就不会落到条件块，不补。
    /// </summary>
    private static void EnsureContinuePrelude(
        int? stop,
        LoopContext? loop,
        List<StructuredStatement> statements)
    {
        if (loop is null
            || stop != loop.ContinueTarget
            || loop.ContinuePrelude.IsDefaultOrEmpty
            || statements.Count == 0
            || StructuredContinuation.EndsWithTransfer(StructuredStatementFactory.Block(statements))
            || EndsWith(statements, loop.ContinuePrelude))
        {
            return;
        }

        statements.AddRange(loop.ContinuePrelude);
    }

    private static bool EndsWith(List<StructuredStatement> statements, ImmutableArray<StructuredStatement> tail)
    {
        if (statements.Count < tail.Length)
        {
            return false;
        }

        var start = statements.Count - tail.Length;
        for (var index = 0; index < tail.Length; index++)
        {
            if (!ReferenceEquals(statements[start + index], tail[index]))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>臂尾若正是（同一批对象的）条件块载荷，摘掉；臂以 continue/break/return 收尾的不动。</summary>
    private static StructuredStatement.Block StripTrailingPrelude(
        StructuredStatement.Block arm,
        ImmutableArray<StructuredStatement> prelude)
    {
        var statements = arm.Statements;
        if (statements.Length < prelude.Length)
        {
            return arm;
        }

        var start = statements.Length - prelude.Length;
        for (var index = 0; index < prelude.Length; index++)
        {
            if (!ReferenceEquals(statements[start + index], prelude[index]))
            {
                return arm;
            }
        }

        return StructuredStatementFactory.Block(statements.RemoveRange(start, prelude.Length));
    }

    /// <summary>
    /// 把「受保护块 + 落地点」归约成 <c>try { } catch { }</c>。
    ///
    /// il2cpp 把托管 <c>try/catch</c> 编译成 C++ 的
    /// <c>try { } catch (Il2CppExceptionWrapper&amp;)</c>（该结构 2020.3–6000.3 未变），
    /// 落到 ARM64 就是 Itanium ABI 的 <c>.gcc_except_table</c>：调用点区间加落地点。
    /// 判据因此在平台 ABI 层面，与 Unity 版本无关。
    ///
    /// 只收最规整的一种：受保护块有唯一正常出口（或自身以 return/throw 收尾），
    /// 落地点自成区域且不与正常续流重叠。再复杂就交回 goto 形态。
    /// </summary>
    private bool TryGuardedBeforeLoop(
        int id,
        ImmutableHashSet<int> allowed,
        LoopContext? loop,
        List<StructuredStatement> statements,
        out int? next,
        bool suppressStartLabel = false)
    {
        next = null;
        var node = _graph.Nodes[id];
        var payloadStart = statements.Count;
        statements.AddRange(StructuredStatementFactory.Payload(node));
        if (TryGuarded(node, payloadStart, allowed, loop, statements, out next, suppressStartLabel))
        {
            return true;
        }

        while (statements.Count > payloadStart)
        {
            statements.RemoveAt(statements.Count - 1);
        }

        return false;
    }

    private bool TryGuarded(
        ControlFlowNode node,
        int payloadStart,
        ImmutableHashSet<int> allowed,
        LoopContext? loop,
        List<StructuredStatement> statements,
        out int? next,
        bool suppressStartLabel = false)
    {
        next = null;
        // 入口不一定自己受保护：源码 `try { switch(x){…} } catch {…}` 里，登记调用点的
        // 是各 case 臂里的调用块，而 try 的入口是那个 switch 块。所以按「支配所有受
        // 同一处理器保护的块」来定入口，而不是从受保护块自己出发。
        var entries = GuardedEntries();
        if (TraceStructure && entries.Count > 0)
        {
            Console.Error.WriteLine(
                $"[structure guard] at=B{node.Block.Id} entries=[{string.Join(",", entries.Select(item => $"B{item.Key}->[{string.Join(",", item.Value.Select(h => $"B{h}"))}]"))}] allowed={allowed.Count}");
        }

        if (!entries.TryGetValue(node.Block.Id, out var handlers))
        {
            if (entries.Count > 0)
            {
                // 不是入口只说明这条规则不适用，别占掉入口块真正卡住的那个原因。
                _guardNotEntry ??=
                    "受保护段入口是 "
                    + string.Join(
                        "、",
                        entries.SelectMany(item => item.Value.Select(h => $"B{item.Key}→handler B{h}")))
                    + $"，当前块 B{node.Block.Id} 不是其中之一";
            }

            return false;
        }

        foreach (var handler in handlers)
        {
            if (_inFlightHandlers.Contains(handler))
            {
                continue;
            }

            // clang 给 catch 体里的 invoke 再登记调用点。落地点只有
            // end_catch / resume 时，那不是源码嵌套 try。当成 personality
            // 吃掉，否则两出口（用户 catch 成功 vs 再抛）没有公共后支配点，
            // 整段退回 goto。using 的 Dispose 落地点有用户调用，不会走进这里。
            if (IsPersonalityOnlyHandler(handler))
            {
                if (TraceStructure)
                {
                    Console.Error.WriteLine($"[structure guard] B{node.Block.Id} handler B{handler} 只有 personality，当脚手架吃掉");
                }

                AbsorbPersonalityGuard(handler, allowed);
                foreach (var self in ExceptionEdgesOf(node).Where(edge => FoldHandler(edge.Target) == handler))
                {
                    _coverage.Cover(self);
                    AbsorbTrampolines(self.Target, handler);
                }

                continue;
            }

            return TryGuardedForHandler(
                node,
                handler,
                payloadStart,
                allowed,
                loop,
                statements,
                out next,
                suppressStartLabel);
        }

        return false;
    }

    private bool TryGuardedForHandler(
        ControlFlowNode node,
        int handler,
        int payloadStart,
        ImmutableHashSet<int> allowed,
        LoopContext? loop,
        List<StructuredStatement> statements,
        out int? next,
        bool suppressStartLabel)
    {
        next = null;

        if (!allowed.Contains(handler))
        {
            if (TraceStructure)
            {
                Console.Error.WriteLine($"[structure guard] B{node.Block.Id} handler B{handler} 不在区域里（在办={_inFlightHandlers.Contains(handler)}）");
            }

            if (!_inFlightHandlers.Contains(handler))
            {
                NoteGuardFailure($"handler B{handler} 不在当前区域（allowed={allowed.Count}）");
            }

            return false;
        }

        if (!TryCollectGuardedRegion(
                node.Block.Id,
                handler,
                allowed,
                loop,
                out var region,
                out var continuation,
                out var guardEdges))
        {
            NoteGuardFailure($"B{node.Block.Id}(handler B{handler}) 受保护段收集失败");
            return false;
        }

        // 收出来的段还要过一遍 SESE 边界：不许外面的转移跳进段中间，也不许有第二个
        // 出口。只有指向落地点的异常边可以离开——try/catch 就是要表达那几条。
        //
        // 部分路径直跳进 landing / catch（clang cleanup）时，续流并不后支配入口，
        // 教科书 SESE 会判否。收集器已经保证单入口和唯一正常续流；多出来的出口
        // 若全是本 try 的 handler / 落地点，那就是 catch，不是第二续流。
        if (continuation is { } sese
            && SeseRegion.TryFind(
                _graph,
                _analysis,
                node.Block.Id,
                sese,
                allowed,
                ExceptionTargets()) is null
            && !RegionLeavesOnlyViaExitOrCatch(region, sese, handler, loop))
        {
            NoteGuardFailure(
                $"B{node.Block.Id}→B{sese}(handler B{handler}) 不是单入口单出口区域");
            return false;
        }

        if (region.Contains(handler))
        {
            // 下面三处都是认出了入口却没收成 try：必须记下，否则未覆盖的异常边会被当成
            // invoke 落地点放过，catch 被静默丢掉。
            NoteGuardFailure($"B{node.Block.Id}(handler B{handler}) 受保护段把处理器也收进去了");
            return false;
        }

        if (_inFlightCatchTries.Any(active => active.Entry == node.Block.Id)
            || !_inFlightGuardedEntries.Add((node.Block.Id, handler)))
        {
            NoteGuardFailure($"B{node.Block.Id}(handler B{handler}) 正在归约中，不可重入");
            return false;
        }

        var before = SnapshotState();
        // try 体整段重新归约：首块的载荷已经进过 statements，这里连它一起收。
        foreach (var id in region)
        {
            _visited.Remove(id);
        }

        var hadOuterLabel = suppressStartLabel || _cutTargets.Contains(node.Block.Id) || _jumpLabels.Contains(node.Block.Id);
        StructuredStatement.Block? tryBody;
        StructuredStatement.Block? catchBody = null;
        try
        {
            // 归约体内会再碰到这些异常边——它们正是这个 try 要表达的东西。覆盖标记要等
            // 整个 try 拼成才打，中途查「这条边表达了吗」只会看到没有，于是体内的 switch
            // 判定自己会丢 catch 而放弃，连带整个 try 拼不成。先记成在办，归约完撤回，
            // 免得半途而废的尝试把「打算表达」留给别处当成「已经表达」。
            var inFlight = guardEdges
                .Select(ControlFlowEdgeIdentity.From)
                .Where(_guardsInFlight.Add)
                .ToList();
            _inFlightHandlers.Add(handler);
            _handlerStack.Add(handler);
            bool reduced;
            try
            {
                reduced = TrySequence(
                    node.Block.Id,
                    continuation,
                    region,
                    loop,
                    null,
                    out tryBody,
                    out _,
                    suppressStartLabel: hadOuterLabel);
            }
            finally
            {
                _inFlightHandlers.Remove(handler);
                _handlerStack.RemoveAt(_handlerStack.Count - 1);
                foreach (var edge in inFlight)
                {
                    _guardsInFlight.Remove(edge);
                }
            }

            if (!reduced)
            {
                RestoreState(before);
                NoteGuardFailure($"B{node.Block.Id}(handler B{handler}) try 体归约失败");
                return false;
            }

            // catch 体有三种收尾：汇回 try 之后接着走（和 if/else 的两臂一样）、
            // 落地点直跳进 try 体已经在走的清理（clang 给 catch / finally 里的
            // invoke 再登记调用点，落地点常并进同一段 Dispose）、或者自己
            // return/throw/rethrow 收掉。先试前两种，不成再试自终结。
            var afterArm = SnapshotState();
            _inFlightCatchTries.Add((node.Block.Id, handler, region));
            try
            {
                if (continuation is { } join
                    && TryArm(handler, join, allowed, loop, out var joined))
                {
                    catchBody = joined;
                }
                else
                {
                    // 汇回续流那条路没走通，它半路标记的块要先撤干净：不撤的话第二条路会
                    // 撞上「B… 已被其他区域消费」，明明只是上一次没成的尝试留下的痕迹。
                    RestoreState(afterArm);
                    if (HandlerJoinIntoRegion(handler, region) is { } shared
                        && CanHandlerSilentlyJoin(shared, continuation, region)
                        && TryArm(handler, shared, allowed, loop, out var midArm))
                    {
                        catchBody = midArm;
                    }
                    else
                    {
                        RestoreState(afterArm);
                        var handlerRegion = ReachArm(handler, allowed);
                        var terminalAllowed = !handlerRegion.IsEmpty && handlerRegion.Overlaps(region)
                            ? ReachArm(handler, allowed.Except(region))
                            : handlerRegion;
                        if (!terminalAllowed.IsEmpty
                            && !terminalAllowed.Overlaps(region)
                            && TrySequence(
                                handler,
                                null,
                                terminalAllowed,
                                loop,
                                null,
                                out var terminal,
                                out _))
                        {
                            catchBody = terminal;
                        }
                        else
                        {
                            RestoreState(afterArm);
                        }
                    }
                }
            }
            finally
            {
                _inFlightCatchTries.RemoveAt(_inFlightCatchTries.Count - 1);
            }
        }
        finally
        {
            _inFlightGuardedEntries.Remove((node.Block.Id, handler));
        }

        if (catchBody is null)
        {
            RestoreState(before);
            NoteGuardFailure($"B{node.Block.Id}(handler B{handler}) catch 臂归约失败");
            return false;
        }

        // 首块载荷已经收进 try 体，从外层语句里撤掉。
        while (statements.Count > payloadStart)
        {
            statements.RemoveAt(statements.Count - 1);
        }

        // 续流就是所在循环的 latch：try 体、catch 体流到它时各自写过 latch 上的那段（步进），try 之后外层还要写一份。留外层那一份。
        if (loop is { ContinuePrelude.IsDefaultOrEmpty: false } && continuation == loop.ContinueTarget)
        {
            tryBody = StripTrailingPrelude(tryBody!, loop.ContinuePrelude);
            catchBody = StripTrailingPrelude(catchBody, loop.ContinuePrelude);
        }

        if (!hadOuterLabel
            && (_cutTargets.Contains(node.Block.Id) || _jumpLabels.Contains(node.Block.Id))
            && !ContainsLabel(tryBody!, $"B{node.Block.Id}"))
        {
            statements.Add(new StructuredStatement.Label(
                $"B{node.Block.Id}",
                StructuredStatementFactory.NodeEvidence(node)));
        }

        var evidence = guardEdges.Aggregate(
            StructuredStatementFactory.NodeEvidence(node),
            (current, edge) => current.Union(edge.Evidence));
        statements.Add(new StructuredStatement.Try(tryBody, catchBody, evidence));
        if (TraceStructure)
        {
            Console.Error.WriteLine($"[structure guard] B{node.Block.Id}(handler B{handler}) 收成 try，续流 {(continuation is { } after ? "B" + after : "无")}");
        }

        _visited.Add(node.Block.Id);
        foreach (var edge in guardEdges)
        {
            _coverage.Cover(edge);
            AbsorbTrampolines(edge.Target, handler);
        }

        next = continuation;
        return true;
    }

    /// <summary>
    /// 折叠掉的蹦床块记成已吸收，连它们那条通往真处理器的边一起记账。
    ///
    /// 蹦床只有一条跳往公共处理器的分支，<c>catch</c> 一发出来就没人再走进去。
    /// 块不记账会被当成"归约后仍有块未消费"，边不记账则会留成覆盖缺口——
    /// 两种都会让整份退回 goto。
    /// </summary>
    private void AbsorbTrampolines(int landingPad, int handler)
    {
        var visited = new HashSet<int>();
        var current = landingPad;
        while (current != handler
            && visited.Add(current)
            && _graph.Nodes.TryGetValue(current, out var node)
            && StructuredStatementFactory.Terminator(node.Block)
                is SemanticStatement.Branch branch)
        {
            _absorbed.Add(current);
            foreach (var edge in node.Successors.Where(
                item => item.Target == branch.TargetBlock))
            {
                _coverage.Cover(edge);
            }

            current = branch.TargetBlock;
        }
    }

    /// <summary>
    /// 落地点独占段里的语句是否全是 end_catch / resume。
    /// 出现 <c>__cxa_begin_catch</c> 就是源码 catch 入口；出现其它调用
    /// （Dispose、用户代码）就是真正的嵌套 try。
    ///
    /// 选择子 miss 与 catch 内 invoke 的 landing 常共享同一段 resume
    /// 尾巴。那段尾巴有来自选择子的普通前驱，不是这段 handler 的独占
    /// 体——算进去会把「只是 personality」判否，或把 miss 臂吸掉、
    /// 外层 if 归约失败。只看独占前缀。2020–6000 都是这个 Itanium 形状。
    /// </summary>
    private bool IsPersonalityOnlyHandler(int handler)
    {
        if (_graph.Reachable.Contains(handler))
        {
            return false;
        }

        var exclusive = ExclusivePersonalityBlocks(handler);
        if (exclusive.Count == 0)
        {
            return false;
        }

        var sawResidue = false;
        var sawUserStatement = false;
        foreach (var id in exclusive)
        {
            if (!_graph.Nodes.TryGetValue(id, out var node))
            {
                return false;
            }

            foreach (var statement in StructuredStatementFactory.Payload(node))
            {
                if (statement is not StructuredStatement.Semantic { Statement: var semantic })
                {
                    return false;
                }

                if (StructuredCxxPersonality.ContainsBeginCatch(semantic))
                {
                    return false;
                }

                if (!StructuredCxxPersonality.IsPersonalityResidue(semantic))
                {
                    sawUserStatement = true;
                    continue;
                }

                sawResidue = true;
            }
        }

        // 空落地点并进共享 return 也是 landing pad，但那是源码空 catch，
        // 不是 personality。必须真看到 end_catch / resume，不能只凭
        // 「是异常边目标」就吸掉。
        if (!sawResidue)
        {
            return false;
        }

        // 仅当包含用户语句的清理区明确终结于 __clang_call_terminate / std::terminate（即 catch 内 __cxa_end_catch 的异常二次展开兜底）时才视作纯 personality；
        // 普通以 _Unwind_Resume / throw 结尾的处理器是真实的 finally / using / lock 清理区，绝不可删掉！
        return !sawUserStatement || IsTerminateOnlyCleanupRegion(exclusive);
    }

    private bool IsTerminateOnlyCleanupRegion(HashSet<int> exclusive)
    {
        if (!IsTerminatingCleanupRegion(exclusive))
        {
            return false;
        }

        foreach (var id in exclusive)
        {
            var node = _graph.Nodes[id];
            foreach (var stmt in node.Block.Statements)
            {
                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic { Operation: Semantics.RuntimeOperation.Terminate }
                        || expr is SemanticExpression.RuntimeIntrinsic { Name: var name }
                            && IsCxxTerminateSymbol(name)
                        || expr is SemanticExpression.Call { DisplayName: var callName }
                            && IsCxxTerminateSymbol(callName))
                    {
                        return true;
                    }
                }
            }
        }

        return false;
    }

    private static bool IsCxxTerminateSymbol(string name) =>
        name is "__clang_call_terminate" or "call.__clang_call_terminate"
            or "_ZSt9terminatev" or "call._ZSt9terminatev"
            or "std::terminate" or "call.std::terminate"
        || name.EndsWith(".__clang_call_terminate", StringComparison.Ordinal)
        || name.EndsWith("._ZSt9terminatev", StringComparison.Ordinal);

    private readonly Dictionary<int, bool> _cleanupHandlers = [];

    /// <summary>
    /// 真正接住异常的 catch（不是每条路都再抛的清理）。为它放宽的出口规则（try 体直接 break 到循环出口、并进区域外自终结的收尾）
    /// 不用于 finally / using / foreach / lock：那些 try 的每个正常出口都先经过 finally 体在正常路径上的副本，
    /// 放宽之后副本被并进 try 体，就认不回 finally / lock 了（GameInit TimerHeap.Tick）。
    /// </summary>
    private bool IsCatchHandler(int handler) => !IsCleanupHandler(handler);

    private bool IsCleanupHandler(int handler)
    {
        if (!_cleanupHandlers.TryGetValue(handler, out var cleanup))
        {
            _cleanupHandlers[handler] = cleanup = IsUnwindCleanupHandler(handler);
        }

        return cleanup;
    }

    private bool IsUnwindCleanupHandler(int handler)
    {
        if (_graph.Reachable.Contains(handler)
            || !_graph.ReachableWithExceptions.Contains(handler))
        {
            return false;
        }

        var visited = new HashSet<int>();
        var pending = new Queue<int>();
        visited.Add(handler);
        pending.Enqueue(handler);
        var sawTerminate = false;
        var hasUnwindOrEndCatch = false;
        var throws = new List<SemanticStatement.Throw>();
        while (pending.TryDequeue(out var current))
        {
            if (!_graph.Nodes.TryGetValue(current, out var node))
            {
                return false;
            }

            foreach (var stmt in node.Block.Statements)
            {
                if (StructuredCxxPersonality.ContainsBeginCatch(stmt))
                {
                    return false;
                }

                foreach (var expr in SemanticExpressionWalk.Evaluated(stmt))
                {
                    if (StructuredCxxPersonality.IsCxaThrow(expr))
                    {
                        return false;
                    }

                    if (StructuredCxxPersonality.IsBoundUnwind(expr)
                        || StructuredCxxPersonality.IsEndCatch(expr))
                    {
                        hasUnwindOrEndCatch = true;
                    }
                }
            }

            var terminator = StructuredStatementFactory.Terminator(node.Block);
            switch (terminator)
            {
                case SemanticStatement.Branch or SemanticStatement.ConditionalBranch:
                    if (node.NormalSuccessors.Length == 0)
                    {
                        return false;
                    }

                    foreach (var edge in node.NormalSuccessors)
                    {
                        var target = edge.Target;
                        if (_graph.Reachable.Contains(target)
                            || !_graph.ReachableWithExceptions.Contains(target))
                        {
                            return false;
                        }

                        if (visited.Add(target))
                        {
                            pending.Enqueue(target);
                        }
                    }

                    break;
                case SemanticStatement.Throw thrown:
                    sawTerminate = true;
                    throws.Add(thrown);
                    break;
                default:
                    return false;
            }
        }

        if (!sawTerminate)
        {
            return false;
        }

        return hasUnwindOrEndCatch || throws.All(thrown =>
            SyntheticNoreturn.IsTerminator(thrown)
            || thrown.Value is null or SemanticExpression.Unknown);
    }

    private bool IsTerminatingCleanupRegion(HashSet<int> exclusive)
    {
        var sawTerminate = false;
        foreach (var id in exclusive)
        {
            var node = _graph.Nodes[id];
            var terminator = StructuredStatementFactory.Terminator(node.Block);
            switch (terminator)
            {
                case SemanticStatement.Branch or SemanticStatement.ConditionalBranch:
                    if (node.NormalSuccessors.Any(edge => !exclusive.Contains(edge.Target)))
                    {
                        return false;
                    }

                    break;
                case SemanticStatement.Throw:
                    sawTerminate = true;
                    break;
                default:
                    return false;
            }
        }

        return sawTerminate;
    }

    /// <summary>
    /// 从 personality handler 出发、尚未被选择子 miss 等外来普通前驱
    /// 共享的那些块。共享 resume 尾巴停在边界上，留给类型分派那条 if。
    /// </summary>
    private HashSet<int> ExclusivePersonalityBlocks(int handler, bool includeExceptionEdges = false)
    {
        var exclusive = new HashSet<int>();
        if (_graph.Reachable.Contains(handler)
            || !_graph.ReachableWithExceptions.Contains(handler))
        {
            return exclusive;
        }

        var pending = new Queue<int>();
        exclusive.Add(handler);
        pending.Enqueue(handler);
        while (pending.TryDequeue(out var current))
        {
            if (!_graph.Nodes.TryGetValue(current, out var node))
            {
                continue;
            }

            // 判定是否为真实 finally 时仅沿普通出边收集，绝不把嵌套 __clang_call_terminate 卷进真实 finally 导致误判；
            // 已确认是纯 personality 处理器（如 __cxa_end_catch）并准备吸收时，一并吸收其独占的嵌套异常落地点（如 terminate pad）。
            var outgoing = includeExceptionEdges ? node.Successors : node.NormalSuccessors;
            foreach (var edge in outgoing)
            {
                var target = edge.Target;
                if (exclusive.Contains(target)
                    || _graph.Reachable.Contains(target)
                    || !_graph.ReachableWithExceptions.Contains(target)
                    || !_graph.Nodes.TryGetValue(target, out var targetNode))
                {
                    continue;
                }

                // 选择子 miss 也会走进这段 resume：有外来普通前驱（或外来异常前驱，当沿异常边吸收时）就停。
                if (targetNode.Predecessors.Any(item =>
                    (includeExceptionEdges || item.Kind != StructuredEdgeKind.Exception)
                    && _graph.ReachableWithExceptions.Contains(item.Source)
                    && !exclusive.Contains(item.Source)))
                {
                    continue;
                }

                exclusive.Add(target);
                pending.Enqueue(target);
            }
        }

        return exclusive;
    }

    private void AbsorbPersonalityGuard(int handler, ImmutableHashSet<int> allowed)
    {
        foreach (var id in _graph.ReachableWithExceptions)
        {
            if (!_graph.Nodes.TryGetValue(id, out var node))
            {
                continue;
            }

            foreach (var guard in ExceptionEdgesOf(node))
            {
                if (FoldHandler(guard.Target) != handler)
                {
                    continue;
                }

                _coverage.Cover(guard);
                AbsorbTrampolines(guard.Target, handler);
            }
        }

        foreach (var id in ExclusivePersonalityBlocks(handler, includeExceptionEdges: true))
        {
            _absorbed.Add(id);
            if (!_graph.Nodes.TryGetValue(id, out var absorbed))
            {
                continue;
            }

            // 独占段走到共享 resume / 续流的普通边也要记账：块被吸收
            // 之后没人再走这条边，不标就会被覆盖核对当成缺口，
            // 空落地点并进共享 return 的 using / 循环会整份退回 goto。
            foreach (var edge in absorbed.Successors)
            {
                _coverage.Cover(edge);
            }
        }
    }

    private HashSet<int>? _exceptionTargets;

    /// <summary>
    /// 落地点、蹦床与处理器：这些块允许被异常边从区域内指到。
    ///
    /// 归约会反复回溯重试，每次重算要对每条异常边跑一遍 <see cref="FoldHandler"/>，
    /// 在块多的方法上累积成明显开销。图在归约期间不变，算一次存下来。
    /// </summary>
    private HashSet<int> ExceptionTargets()
    {
        if (_exceptionTargets is not null)
        {
            return _exceptionTargets;
        }

        var result = HandlerBlocks();
        result.UnionWith(_graph.Nodes.Values
            .SelectMany(item => item.Successors)
            .Where(edge => edge.Kind == StructuredEdgeKind.Exception)
            .Select(edge => edge.Target));
        _exceptionTargets = result;
        return result;
    }

    /// <summary>
    /// 从受保护块出发，沿正常控制流收出「受同一处理器保护」的那一段。
    ///
    /// 段里允许夹缝隙块（LSDA 没给它登记调用点，因为它不会抛）——源码里它本来就在
    /// try 内。受别的处理器保护的块、处理器自身、落地点都不收，那是另一个 try。
    ///
    /// 段必须单入口（除首块外每个块的入边都在段内，否则外面的转移要跳进 try，
    /// C# 编不过）、单出口（try 正常结束后只有一个去处，或整段自终结）。
    /// </summary>
    private bool TryCollectGuardedRegion(
        int entry,
        int handler,
        ImmutableHashSet<int> allowed,
        LoopContext? loop,
        out ImmutableHashSet<int> region,
        out int? continuation,
        out ImmutableArray<StructuredControlFlowEdge> guardEdges)
    {
        region = [];
        continuation = null;
        guardEdges = [];

        bool Fail(string why)
        {
            NoteGuardFailure($"B{entry}(handler B{handler}) {why}");
            return false;
        }

        var handlers = HandlerBlocks();
        // 嵌在这个 try 里的内层 try：受它们保护的块和它们的 catch 臂都在段内（见 NestedHandlers）。
        var nested = NestedHandlers(handler, allowed);
        // 入口就是循环头、循环里会抛的块全落到这个处理器（或嵌在里面的 try）、处理器不回到循环：这个 try 包着整个循环。
        var wholeLoop = _analysis.Loops.TryGetValue(entry, out var natural)
            && !natural.Nodes.Contains(handler)
            && natural.Nodes.IsSubsetOf(allowed)
            && natural.Nodes.All(id => IsWholeLoopGuardedBlock(_graph.Nodes[id], handler, nested))
                ? natural
                : null;
        var members = new HashSet<int>();
        var guards = ImmutableArray.CreateBuilder<StructuredControlFlowEdge>();
        var exits = new HashSet<int>();
        var pending = new Queue<int>();
        pending.Enqueue(entry);
        while (pending.TryDequeue(out var current))
        {
            if (!members.Add(current))
            {
                continue;
            }

            var node = _graph.Nodes[current];
            foreach (var guard in ExceptionEdgesOf(node))
            {
                var folded = FoldHandler(guard.Target);
                if (folded == handler)
                {
                    guards.Add(guard);
                }
                else if (nested.Contains(folded) && allowed.Contains(guard.Target))
                {
                    // 内层 try 的落地点：它的 catch 臂随段一起收，由内层 try 自己归约。
                    pending.Enqueue(guard.Target);
                }
            }

            foreach (var edge in node.NormalSuccessors)
            {
                if (edge.Kind != StructuredEdgeKind.Direct
                    && edge.Kind != StructuredEdgeKind.True
                    && edge.Kind != StructuredEdgeKind.False
                    && edge.Kind != StructuredEdgeKind.SwitchCase
                    && edge.Kind != StructuredEdgeKind.SwitchDefault)
                {
                    return false;
                }

                var target = edge.Target;
                // try 包住整个循环：循环里的块不管受不受保护都在段内，走到不会抛的体尾也还在 try 里。
                if (wholeLoop is not null && wholeLoop.Nodes.Contains(target))
                {
                    pending.Enqueue(target);
                    continue;
                }

                if (!allowed.Contains(target)
                    || handlers.Contains(target) && !nested.Contains(FoldHandler(target))
                    || IsForeignGuardedTarget(target, handler, nested)
                    // 回到段外的循环头：这个 try 在循环体里，回边是离开 try，不是段的延续。
                    || !members.Contains(target) && IsBackEdge(current, target))
                {
                    // 出段：要么是 try 之后的续流，要么属于别的（并列的）try。
                    exits.Add(target);
                    continue;
                }

                // 段内允许三类块：受同一处理器保护的，受嵌在里面的 try 保护的，以及不会抛但去处仍在段内的
                // 缝隙块（源码里它们本来就在 try 内）。
                if (!HasRelevantExceptionEdge(_graph.Nodes[target], handler, nested)
                    && !LeadsIntoGuarded(target, handler, allowed, handlers, members, nested))
                {
                    exits.Add(target);
                    continue;
                }

                pending.Enqueue(target);
            }
        }

        if (guards.Count == 0)
        {
            return Fail("段内没有受保护块");
        }

        if (TraceStructure)
        {
            Console.Error.WriteLine($"[structure guard-collect] B{entry}(handler B{handler}) wholeLoop={wholeLoop is not null} members=[{string.Join(",", members.Order())}] exits=[{string.Join(",", exits.Order())}] nested=[{string.Join(",", nested.Order())}]");
        }

        // 出口不唯一时按公共后支配点收：`try { switch(x){ case…: work(); break; } }`
        // 里每个 case 做完事各自往外走，那些尾块都不受保护，但它们在 try 内——
        // try 真正的出口是它们汇合之后的那一点。
        // handler / 落地点不是 try 的续流。clang 常给 cleanup 再挂一条普通边，
        // 于是 handler 也在 Reachable 里；若留在出口里，多出口合并会把 catch
        // 分派臂并进 try，报「来自段外的入边」。
        // 唯一出口就是 handler 时不能拿掉——那是落地点和正常续流同一块，
        // 必须拒绝收成 try，见 HandlerSharedWithContinuation。
        var handlerExits = exits
            .Where(id => id == handler || FoldHandler(id) == handler)
            .ToList();
        if (handlerExits.Count > 0 && exits.Count > handlerExits.Count)
        {
            foreach (var catchBlock in handlerExits)
            {
                exits.Remove(catchBlock);
            }
        }

        if (exits.Count > 1)
        {
            // 自己 return/throw 收尾、再也走不出去的出口不参与汇合。
            // `catch { if (c) { Debug.Log(…); return; } … }` 里那条提前返回和另一条
            // 继续往下的路当然没有公共后支配点，可它并不妨碍这段是单出口——
            // 它压根不出去。要求它跟别人汇到一处，整段就白白退回 goto。
            var flowing = exits
                .Where(id => !ExitTerminates(id, handler, allowed, members) && !(IsCatchHandler(handler) && IsLoopExitTransfer(id, loop)))
                .ToList();
            // 几个出口各自 return，却共用一段尾巴（foreach 里 `return true` 和走完之后的 `return false` 共用 Dispose）：单看一个有别人跳进来，合起来是封闭的，都不流出去。
            if (flowing.Count > 1 && ExitsTerminateTogether(flowing, handler, allowed, members))
            {
                flowing.Clear();
            }

            int? merged = null;
            foreach (var exit in flowing)
            {
                merged = merged is null
                    ? exit
                    : _analysis.NearestCommonPostDominator(merged.Value, exit);
                if (merged is null)
                {
                    break;
                }
            }

            // 某条出口上挂着空检查/越界 throw 侧边时，标准后支配树会因虚拟出口汇合而返回 null；
            // 若所有非终结普通路径仍唯一收敛到同一续流块 join（且未逸出 allowed），即可安全以 join 作为 try 续流。
            if (merged is null && flowing.Count > 1)
            {
                merged = TryFindNormalFlowJoin(flowing, handler, allowed, loop, members);
            }

            if (merged is null && flowing.Count > 0)
            {
                return Fail(
                    $"出口 {string.Join("、", flowing.Select(id => $"B{id}"))} 没有公共后支配点");
            }

            // 只有一条路流出去时它就是续流，和单出口一样，可以正好是当前区域的边界（循环体里的 try 流到 latch）。
            // 汇合点是大家共用的那段收尾（ReachArm 不把它算进任何一臂）也一样：try 之后接着写它。
            // 几条路都回到所在循环的 continue 落点（try/catch 之后接着下一轮：`do { … try { … } catch { … } } while (!finished)` 穿线后
            // 各 case 直接跳回头）：汇合点就是这段的边界，和单出口流到 latch 同规。
            if (flowing.Count > 1 && merged is { } join && !allowed.Contains(join) && !IsSharedTerminatingTail(join)
                && !(loop is not null && (join == loop.ContinueTarget || join == loop.Header)))
            {
                return Fail($"出口汇合点 B{join} 不在当前区域");
            }

            // 汇合点之前那些尾块并进段里；它们不受保护，套进 try 不改变行为。
            // BFS 必须在 merged（汇合点）和 handler 处截断，否则会穿过 merged 把续流之后的块一并卷进段内，
            // 随后因「有来自段外 merged 的入边」整段归约失败。
            var tailAllowed = (merged is { } stopAt ? allowed.Remove(stopAt) : allowed).Remove(handler);
            foreach (var exit in exits.Where(id => id != merged && !(IsCatchHandler(handler) && IsLoopExitTransfer(id, loop))))
            {
                // 自己收尾的臂不带大家共用的那段（别处也跳它），写的时候抄进来。
                foreach (var id in flowing.Contains(exit) ? ReachArm(exit, tailAllowed) : PrivatePart(ReachArm(exit, tailAllowed), members))
                {
                    if (id == merged || id == handler || FoldHandler(id) == handler)
                    {
                        continue;
                    }

                    members.Add(id);
                }
            }

            if (merged is { } joined && members.Contains(joined))
            {
                return Fail($"汇合点 B{joined} 落在段内");
            }

            if (members.Contains(handler))
            {
                return Fail("handler 落在段内");
            }

            exits.Clear();
            if (merged is { } exit2)
            {
                exits.Add(exit2);
            }
        }

        continuation = exits.Count == 1 ? exits.Single() : null;
        if (continuation == handler || members.Contains(handler))
        {
            return Fail("段的续流就是 handler");
        }

        // using / finally 的短收尾：`if (obj != null) Dispose(); return`。
        // catch 常不走进这颗 if，而是按对象是否为空分别汇入 Dispose 或
        // return 跳板。收集若停在 if 上，终端 catch 会先吞掉共享收尾。
        // 只在「两臂直线汇到出口、且延长后仍单入口」时并进；否则保持
        // 原续流。绝不能因为延长失败而把已经收好的 try 整段作废——
        // 那会把 `try { work(); } if (c) …` 这种后面还有第二入口的 if
        // 打回 goto。2020.3–6000.3 的 using 都是这个形状。
        if (continuation is { } epilogueExit
            && TryAbsorbFinallyEpilogue(
                handler,
                epilogueExit,
                allowed,
                members,
                out var finallyJoin))
        {
            continuation = finallyJoin;
        }

        // 单入口：除首块外，每个成员来自普通可达集的入边都必须来自段内。
        //
        // 只经异常边到达的前驱是同一 catch 的另一份落地点跳进来——clang 给
        // catch 里的 invoke 再登记调用点，落地点常直跳进已经在段里的清理臂。
        // TryClosedExclusiveRegion 已经按这个认「不是第二入口」；这里对齐，
        // 否则 foreach 的 finally / catch 里 Dispose 永远拼不成内层 try。
        // 那些跳板并进段里，避免 leftover 把整份打回 goto。
        AbsorbExceptionSideEntrances(members, handler, entry);

        foreach (var member in members.Where(id => id != entry && id != handler))
        {
            var incoming = _graph.Nodes[member].Predecessors
                .Where(edge => _graph.ReachableWithExceptions.Contains(edge.Source))
                .ToList();
            var fromNormal = incoming
                .Where(edge => _graph.Reachable.Contains(edge.Source))
                .ToList();
            if (incoming.Count == 0)
            {
                return Fail($"B{member} 没有任何入边");
            }

            if (fromNormal.Any(edge => !members.Contains(edge.Source)))
            {
                return Fail(
                    $"B{member} 有来自段外的入边 "
                    + string.Join(
                        "、",
                        fromNormal.Where(edge => !members.Contains(edge.Source))
                            .Select(edge => $"B{edge.Source}({edge.Kind})")));
            }
        }

        region = members.ToImmutableHashSet();
        guardEdges = guards.ToImmutable();
        return true;
    }

    /// <summary>
    /// using / finally 的短收尾：<c>if (obj != null) Dispose(); return;</c>。
    /// 一臂可以是空跳过。catch 走进某一臂或 return 跳板，但不一定走进
    /// 这颗 if。if 上若已有段外普通前驱，那是 try 之后的真汇合，不能并。
    /// 延长后仍会引入段外入边时放弃延长，不把整段 try 作废。
    /// </summary>
    private bool TryAbsorbFinallyEpilogue(
        int handler,
        int exit,
        ImmutableHashSet<int> allowed,
        HashSet<int> members,
        out int join)
    {
        join = 0;
        // 清理/finally 处理器保护的 try 绝不可把正常路径上的 Dispose() 收尾吸进 try 体：
        // 否则 Dispose() 抛异常时会再次进入 finally 处理器，导致 Dispose() 重复执行两次！
        if (IsCleanupHandler(handler))
        {
            return false;
        }

        var ifBlock = FollowEmptyPayloadHops(exit, allowed);
        if (!_graph.Nodes.TryGetValue(ifBlock, out var node)
            || StructuredStatementFactory.Terminator(node.Block)
                is not SemanticStatement.ConditionalBranch branch
            || HasReachablePredecessorOutside(ifBlock, members))
        {
            return false;
        }

        var left = branch.TrueBlock;
        var right = branch.FalseBlock;
        if (!TryStraightJoin(left, right, allowed, out var candidate)
            || candidate == ifBlock
            || candidate == handler
            || members.Contains(candidate)
            || !IsExitLike(candidate) && !IsTerminalExit(candidate)
            || !HandlerReachesAny(handler, [candidate, left, right], allowed))
        {
            return false;
        }

        var extra = new HashSet<int> { exit, ifBlock };
        foreach (var hop in EmptyPayloadHopPath(exit, ifBlock, allowed))
        {
            extra.Add(hop);
        }

        foreach (var arm in new[] { left, right })
        {
            if (arm == candidate)
            {
                continue;
            }

            foreach (var id in StraightPathTo(arm, candidate, allowed))
            {
                if (id == candidate || members.Contains(id) || HandlerBlocks().Contains(id))
                {
                    continue;
                }

                if (ExceptionEdgesOf(_graph.Nodes[id]).Any(other => FoldHandler(other.Target) != handler))
                {
                    return false;
                }

                extra.Add(id);
            }
        }

        if (extra.Count is 0 or > 12)
        {
            return false;
        }

        var proposed = members.ToHashSet();
        proposed.UnionWith(extra);
        if (extra.Any(id => HasReachablePredecessorOutside(id, proposed)))
        {
            return false;
        }

        foreach (var id in extra)
        {
            members.Add(id);
        }

        join = candidate;
        return true;
    }

    private int FollowEmptyPayloadHops(int start, ImmutableHashSet<int> allowed)
    {
        var seen = new HashSet<int>();
        var current = start;
        while (seen.Add(current)
            && allowed.Contains(current)
            && _graph.Nodes.TryGetValue(current, out var node)
            && !HasExceptionEdge(node)
            && node.NormalSuccessors.Length == 1
            && StructuredStatementFactory.Payload(node).IsDefaultOrEmpty)
        {
            current = node.NormalSuccessors[0].Target;
        }

        return current;
    }

    private IEnumerable<int> EmptyPayloadHopPath(
        int start,
        int end,
        ImmutableHashSet<int> allowed)
    {
        var current = start;
        var seen = new HashSet<int>();
        while (current != end && seen.Add(current) && allowed.Contains(current))
        {
            yield return current;
            if (!_graph.Nodes.TryGetValue(current, out var node)
                || node.NormalSuccessors.Length != 1)
            {
                yield break;
            }

            current = node.NormalSuccessors[0].Target;
        }
    }

    private bool TryStraightJoin(
        int left,
        int right,
        ImmutableHashSet<int> allowed,
        out int join)
    {
        join = 0;
        if (left == right)
        {
            join = left;
            return allowed.Contains(join);
        }

        var leftExit = UniqueStraightExit(left, allowed);
        var rightExit = UniqueStraightExit(right, allowed);
        if (leftExit == right)
        {
            join = right;
            return true;
        }

        if (rightExit == left)
        {
            join = left;
            return true;
        }

        if (leftExit is { } shared && leftExit == rightExit && allowed.Contains(shared))
        {
            join = shared;
            return true;
        }

        return false;
    }

    private int? UniqueStraightExit(int start, ImmutableHashSet<int> allowed)
    {
        var seen = new HashSet<int>();
        var current = start;
        while (allowed.Contains(current)
            && _graph.Nodes.TryGetValue(current, out var node)
            && seen.Add(current))
        {
            var forwards = node.NormalSuccessors
                .Select(edge => edge.Target)
                .Where(target =>
                    allowed.Contains(target)
                    && !(_analysis.Dominators.TryGetValue(current, out var dominating)
                        && dominating.Contains(target)))
                .Distinct()
                .ToArray();
            if (forwards.Length != 1)
            {
                return forwards.Length == 0 ? current : null;
            }

            current = forwards[0];
        }

        return seen.Contains(current) ? null : current;
    }

    private IEnumerable<int> StraightPathTo(
        int start,
        int stop,
        ImmutableHashSet<int> allowed)
    {
        var current = start;
        var seen = new HashSet<int>();
        while (current != stop && seen.Add(current) && allowed.Contains(current))
        {
            yield return current;
            if (!_graph.Nodes.TryGetValue(current, out var node))
            {
                yield break;
            }

            var forwards = node.NormalSuccessors
                .Select(edge => edge.Target)
                .Where(allowed.Contains)
                .Distinct()
                .ToArray();
            if (forwards.Length != 1)
            {
                yield break;
            }

            current = forwards[0];
        }
    }

    private bool HandlerReachesAny(
        int handler,
        IEnumerable<int> targets,
        ImmutableHashSet<int> allowed)
    {
        var want = targets.ToHashSet();
        var seen = new HashSet<int>();
        var pending = new Queue<int>();
        pending.Enqueue(handler);
        while (pending.TryDequeue(out var current))
        {
            if (!seen.Add(current) || !allowed.Contains(current))
            {
                continue;
            }

            if (want.Contains(current))
            {
                return true;
            }

            if (!_graph.Nodes.TryGetValue(current, out var node))
            {
                continue;
            }

            foreach (var edge in node.NormalSuccessors)
            {
                pending.Enqueue(edge.Target);
            }
        }

        return false;
    }

    /// <summary>
    /// 把只经异常边到达、并且只走进本段的落地点并进段。
    /// 它们不是第二入口；不并的话会变成 leftover，整份退回 goto。
    /// 处理器本身不能并进来。
    ///
    /// 只跟异常边或空转发蹦床。选择子另一臂也是异常侧，但沿普通边走进
    /// 共享 cleanup；并进去会把整条分派臂吞进内层 try，从副本入口起跳，
    /// 臂前缀 leftover。2020.3–6000.3 的 personality 选择子都是这个形状。
    /// </summary>
    private void AbsorbExceptionSideEntrances(
        HashSet<int> members,
        int handler,
        int entry)
    {
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var member in members.ToArray())
            {
                foreach (var edge in _graph.Nodes[member].Predecessors)
                {
                    var pred = edge.Source;
                    if (pred == handler
                        || pred == entry
                        || members.Contains(pred)
                        || !_graph.ReachableWithExceptions.Contains(pred)
                        || _graph.Reachable.Contains(pred)
                        || edge.Kind != StructuredEdgeKind.Exception
                            && !IsEmptyLandingHop(pred)
                        || IsNormalPredecessorOf(pred, entry)
                        || HasReachablePredecessorOutside(pred, members)
                        || !EntersOnlyIntoRegion(pred, members, handler))
                    {
                        continue;
                    }

                    members.Add(pred);
                    changed = true;
                }
            }
        }
    }

    /// <summary>
    /// catch 臂里内层 try 的入口常有普通前驱（begin_catch、选择子之后的第一块）。
    /// 那是臂的前缀，不是落地点。并进体内后归约从入口起跳，前缀变成 leftover。
    /// </summary>
    private bool IsNormalPredecessorOf(int pred, int entry) =>
        _graph.Nodes.TryGetValue(entry, out var node)
        && node.Predecessors.Any(edge =>
            edge.Source == pred && edge.Kind != StructuredEdgeKind.Exception);

    /// <summary>
    /// 落地点若有来自普通可达、且不在本段里的前驱，那是外层 try 体的 landing，
    /// 不能并进内层 catch。本段里的 invoke（含 catch 内又登记的调用点）指向
    /// 这块 landing 则正好相反：它属于本段，前驱在 members 里。
    /// </summary>
    private bool HasReachablePredecessorOutside(int id, HashSet<int> members) =>
        _graph.Nodes.TryGetValue(id, out var node)
        && node.Predecessors.Any(edge =>
            _graph.Reachable.Contains(edge.Source) && !members.Contains(edge.Source));

    /// <summary>
    /// 落地点沿普通边走进已经收进 try 体的那一块。那是同一段 cleanup，不是
    /// 第二条续流；catch 臂收到汇入点为止即可。
    /// </summary>
    private int? HandlerJoinIntoRegion(int handler, ImmutableHashSet<int> region)
    {
        if (!_graph.Nodes.TryGetValue(handler, out _))
        {
            return null;
        }

        var seen = new HashSet<int>();
        var pending = new Queue<int>();
        var hits = new HashSet<int>();
        pending.Enqueue(handler);
        while (pending.TryDequeue(out var id))
        {
            if (!seen.Add(id))
            {
                continue;
            }

            if (id != handler && region.Contains(id))
            {
                hits.Add(id);
                continue;
            }

            // 走出异常侧进到普通可达、且不在本段里的块：那是 try 之后的续流，
            // 由前面 TryArm(handler, continuation) 负责，这里不再当中段汇入。
            if (id != handler && _graph.Reachable.Contains(id))
            {
                return null;
            }

            if (!_graph.Nodes.TryGetValue(id, out var node))
            {
                continue;
            }

            foreach (var edge in node.NormalSuccessors)
            {
                pending.Enqueue(edge.Target);
            }
        }

        if (hits.Count == 1)
        {
            return hits.Single();
        }

        if (hits.Count < 2)
        {
            return null;
        }

        int? join = null;
        foreach (var hit in hits)
        {
            join = join is null
                ? hit
                : _analysis.NearestCommonPostDominator(join.Value, hit);
            if (join is null || !region.Contains(join.Value))
            {
                return null;
            }
        }

        return join;
    }

    private bool EntersOnlyIntoRegion(int id, HashSet<int> members, int handler)
    {
        if (!_graph.Nodes.TryGetValue(id, out var node))
        {
            return false;
        }

        var successors = node.NormalSuccessors;
        return successors.Length > 0
            && successors.All(edge =>
                members.Contains(edge.Target) || edge.Target == handler);
    }

    /// <summary>
    /// 段的正常出口只有续流，其余离开都进本 try 的 catch / 落地点。
    /// clang 把一臂收尾做成直跳 landing 时，续流后支配不了入口，但形状仍是一个 try。
    /// </summary>
    /// <summary>
    /// 这条边去的是所在循环的出口（主出口或多出口循环的次要出口）：try 体里写成 break / goto，
    /// 出口那段代码在循环之后写，不并进 try，也不必和 try 的其他出口汇合。
    /// </summary>
    private static bool IsLoopExitTransfer(int target, LoopContext? loop) =>
        loop is not null
        && (target == loop.ContinueTarget
            || (loop.Exit != loop.Header
                && (target == loop.Exit || loop.ExtraExits?.Contains(target) == true)));

    private bool RegionLeavesOnlyViaExitOrCatch(
        ImmutableHashSet<int> region,
        int exit,
        int handler,
        LoopContext? loop = null)
    {
        foreach (var id in region)
        {
            if (!_graph.Nodes.TryGetValue(id, out var node))
            {
                return false;
            }

            foreach (var edge in node.Successors)
            {
                var target = edge.Target;
                if (region.Contains(target)
                    || target == exit
                    || target == handler
                    || FoldHandler(target) == handler
                    // 收进来的提前出口上那份 finally 体还在外层 try 里：它抛出来落到外层的处理器，不是这一段的第二个出口。
                    || edge.Kind == StructuredEdgeKind.Exception && IsEnclosingGuardOfCleanup(edge, handler)
                    // 去所在循环的出口：try 体里写成 break / goto，代码在循环之后，不是第二条续流。
                    || IsCatchHandler(handler) && IsLoopExitTransfer(target, loop)
                    // 段里自己 return 收尾：try 里的 return 不是第二条续流。收尾可以是一小段（读出返回值、写回字段再 return）；
                    // 里面不能有不受这个处理器保护却会抛的调用——那段在源码里在 try 外，抛出来不归这个 catch。
                    || edge.Kind != StructuredEdgeKind.Exception
                        && (IsCatchHandler(handler)
                            ? TryCollectTerminatingRegion(target, out var tail) && !tail.Any(block => ThrowsPastHandler(block, handler))
                            : IsTerminalExit(target)))
                {
                    continue;
                }

                return false;
            }
        }

        return true;
    }

        private bool IsCopyableTerminatingTail(int id) =>
            _graph.Nodes.TryGetValue(id, out var node)
            && node.Predecessors.Length >= 2
            && TryCollectTerminatingRegion(id, out var region)
            && WithinCopyBudget(region);

        /// <summary>
        /// 这个出口自己 return/throw 收尾：从它出发能走到的块全留在这一段里，没有一条边
        /// 通向别处。这样的分支不需要和 try 的其他出口汇合，直接并进受保护段即可。
        ///
        /// 段里若混进受别的处理器保护的块，那是另一个 try 的地盘，不能一并收走。
        /// </summary>
        private bool ExitTerminates(
            int id,
            int handler,
            ImmutableHashSet<int> allowed,
            HashSet<int> members)
        {
            var reach = ReachArm(id, allowed);
            if (reach.IsEmpty)
            {
                // 出口在当前区域之外（try 在循环体里，`return` / 不返回的抛出在循环外）：它自己只以 return / throw 收尾、
                // 不回到任何地方时，也是自己收尾，写的时候抄进来。以前一律算流出去，和回到环头那条凑不出公共后支配点，
                // `do { try { … if (t == EndArray) return list; … } catch { … } } while (…)` 整段退回显式控制流（Newtonsoft PopulateList）。
                if (IsCatchHandler(handler) && TryCollectTerminatingRegion(id, out var tail) && !tail.Any(block => ThrowsPastHandler(block, handler)))
                {
                    return true;
                }

                TraceExit(id, "臂为空（不在当前区域）");
                return false;
            }

            if (IsCopyableTerminatingTail(id)
                && TryCollectTerminatingRegion(id, out var copyableTail)
                && !copyableTail.Any(block => ThrowsPastHandler(block, handler)))
            {
                return true;
            }

        var region = PrivatePart(reach, members);
        foreach (var block in region)
        {
            var node = _graph.Nodes[block];
            if (ExceptionEdgesOf(node).FirstOrDefault(guard => FoldHandler(guard.Target) != handler && !IsEnclosingGuardOfCleanup(guard, handler)) is { } guard)
            {
                TraceExit(id, $"B{block} 受别的处理器 B{guard.Target} 保护");
                return false;
            }

            if (ThrowsPastHandler(block, handler))
            {
                TraceExit(id, $"B{block} 有不受这个处理器保护、却会抛的调用");
                return false;
            }

            // 出到当前区域之外的 return（try 在循环体里，return 块在循环外）也是自己收尾；大家共用的那段收尾同样抄得进来。
            if (node.NormalSuccessors.Any(edge => !region.Contains(edge.Target) && !IsTerminalExit(edge.Target) && !IsSharedTerminatingTail(edge.Target) && !IsCopyableTerminatingTail(edge.Target) && !IsSharedReturnClause(edge.Target)))
            {
                TraceExit(id, $"B{block} 流出到 {string.Join(",", node.NormalSuccessors.Where(edge => !region.Contains(edge.Target)).Select(edge => $"B{edge.Target}"))}");
                return false;
            }

            // 段外还有人跳进来，那它是大家共用的出口，不是这个 try 的私有尾巴。
            // il2cpp 把方法里所有 return 并到同一块，那块就长这样。
            if (node.Predecessors.Any(edge =>
                    !region.Contains(edge.Source)
                    && !members.Contains(edge.Source)
                    && _graph.ReachableWithExceptions.Contains(edge.Source)))
            {
                TraceExit(id, $"B{block} 有段外入边");
                return false;
            }
        }

        return true;

        static void TraceExit(int exit, string why)
        {
            if (TraceStructure)
            {
                Console.Error.WriteLine($"[structure exit] B{exit} 不算自己收尾：{why}");
            }
        }
    }

    /// <summary>
    /// 这块抛出来不会落到 <paramref name="handler"/>：受别的处理器保护，或者不受任何保护却有调用 / throw。
    /// LSDA 按调用点精确登记，源码 try 里每个会抛的调用都挂着它的落地点；不挂的那些在源码里就在 try 外
    /// （clang 把 `finished = true; break;` 之后的 `OnDeserialized(…); return list;`、`if (!finished) Throw…()` 直接穿到了 try 里的条件后面）。
    /// 把它们写进 try 体，它们抛的异常就会被这个 catch 接住——行为变了。只读字段 / 局部、赋值、return 不会抛，可以写进去。
    /// </summary>
    private bool ThrowsPastHandler(int block, int handler)
    {
        var node = _graph.Nodes[block];
        var guards = ExceptionEdgesOf(node).ToArray();
        if (guards.Length > 0)
        {
            return !guards.Any(guard => FoldHandler(guard.Target) == handler)
                && !guards.All(guard => IsEnclosingGuardOfCleanup(guard, handler));
        }

        // 处理器独占的那段每条路都以再抛收尾：finally / using / foreach / lock 的清理（跑完自己那份 finally 体再抛）。
        // 出口路上不挂落地点的调用正是 finally 体在正常路径上的那份（`Dispose(); return y;`），随出口收进来，
        // 之后按 finally 认回；拒掉它，带提前 return 的 foreach / lock 就整段退回显式控制流。
        if (IsCleanupHandler(handler))
        {
            return false;
        }

        return node.Block.Statements.Any(statement =>
            statement is SemanticStatement.Throw
            || SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All).Any(expression =>
                expression is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                || expression is SemanticExpression.RuntimeIntrinsic intrinsic && intrinsic.Name.StartsWith("call.", StringComparison.Ordinal)));
    }

    /// <summary>
    /// 嵌在外层 try 里的 finally（using / foreach / lock 的清理）：它的提前出口上那份 finally 体还在外层 try 里，
    /// 挂的是外层的落地点（<c>foreach (a) foreach (b) if (x) return;</c> 的 <c>b.Dispose()</c> 受 a 的处理器保护）。
    /// 这不是「别的 try 的地盘」——外层正在归约、这个 try 整个在它的体里，出口臂随这个 try 收进去，仍然在外层 try 里面。
    /// 只对清理处理器放宽：真 catch 的出口上受别处保护的调用写进 try 体会被这个 catch 接住。
    /// </summary>
    private bool IsEnclosingGuardOfCleanup(StructuredControlFlowEdge guard, int handler) =>
        IsCleanupHandler(handler) && _inFlightHandlers.Contains(FoldHandler(guard.Target));

    /// <summary>出口臂里这个 try 私有的部分：去掉段外也跳的那段共用收尾（return / 小尾巴，写的时候抄）。</summary>
    private ImmutableHashSet<int> PrivatePart(ImmutableHashSet<int> reach, HashSet<int> members)
    {
        var shared = new HashSet<int>();
        foreach (var id in reach)
        {
            if (_graph.Nodes[id].Predecessors.Any(edge => !reach.Contains(edge.Source) && !members.Contains(edge.Source) && _graph.ReachableWithExceptions.Contains(edge.Source))
                && (IsExitLike(id) && MayCopyExit(id) || IsSharedTerminatingTail(id) || IsCopyableTerminatingTail(id) || IsSharedReturnClause(id))
                && TryCollectTerminatingRegion(id, out var tail))
            {
                shared.UnionWith(tail);
            }
        }

        return shared.Count == 0 ? reach : reach.Except(shared);
    }

    private bool ExitsTerminateTogether(
        IReadOnlyList<int> exits,
        int handler,
        ImmutableHashSet<int> allowed,
        HashSet<int> members)
    {
        var region = new HashSet<int>();
        foreach (var exit in exits)
        {
            var arm = ReachArm(exit, allowed);
            if (arm.IsEmpty)
            {
                return false;
            }

            region.UnionWith(arm);
        }

        foreach (var block in region)
        {
            var node = _graph.Nodes[block];
            if (ExceptionEdgesOf(node).Any(guard => FoldHandler(guard.Target) != handler)
                || node.NormalSuccessors.Any(edge => !region.Contains(edge.Target) && !IsTerminalExit(edge.Target))
                || node.Predecessors.Any(edge => !region.Contains(edge.Source) && !members.Contains(edge.Source) && _graph.ReachableWithExceptions.Contains(edge.Source)))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 缝隙块：自己不受保护（LSDA 没给它登记调用点，因为它不会抛），但顺着正常控制流
    /// 还能走到受同一处理器保护的块。把它收进 try 不改变行为，源码里它本来也在 try 内。
    ///
    /// 沿链往下找而不是只看一跳：<c>try { switch(x){ case 0: goto L; } }</c> 里
    /// case 臂可能先经过几个空跳板才到真正的调用块。
    /// </summary>
    private bool LeadsIntoGuarded(
        int id,
        int handler,
        ImmutableHashSet<int> allowed,
        HashSet<int> handlers,
        IReadOnlySet<int> members,
        IReadOnlySet<int>? nested = null)
    {
        // 内层 try 的处理器自己就在段里：它的 catch 臂开头常是一颗不会抛的判空（`if (e != null) e.Dispose(); throw;`，
        // 判空那块没有异常边），顺着它走到受外层保护的 Dispose / 再抛，和别的缝隙块一样。
        bool Foreign(int block) => handlers.Contains(block) && nested?.Contains(FoldHandler(block)) != true;
        if (Foreign(id) || !allowed.Contains(id))
        {
            return false;
        }

        // 虚拟异常保护传播（SPEC.md §3.7.1 #1）：若非抛块 B 的所有正常出路均必进入受 handler（或其内嵌 handler）保护的块，
        // 则不受 MaximumGapLookahead 跳数限制，O(1) 判定属于本 try 段内。
        if ((nested is null || nested.Count == 0) && VirtualGuardedBlocks(handler).Contains(id))
        {
            return true;
        }

        var seen = new HashSet<int>();
        var pending = new Queue<int>();
        pending.Enqueue(id);
        while (pending.TryDequeue(out var current))
        {
            if (!seen.Add(current)
                || seen.Count > MaximumGapLookahead
                || !allowed.Contains(current)
                || Foreign(current))
            {
                continue;
            }

            if (ExceptionEdgesOf(_graph.Nodes[current]).Any(guard =>
                    FoldHandler(guard.Target) == handler || nested?.Contains(FoldHandler(guard.Target)) == true))
            {
                return true;
            }

            foreach (var edge in _graph.Nodes[current].NormalSuccessors)
            {
                // 顺着回边绕到下一圈的 try 不算「还在这个 try 里」：循环体里的两段 lock 落地点并在同一处时，尾块会被当成缝隙块一路收到循环头。
                // 循环头已经在段里时循环整个在 try 里（using 里的 for），回边就是段内的路。
                if (!IsBackEdge(current, edge.Target) || members.Contains(edge.Target))
                {
                    pending.Enqueue(edge.Target);
                }
            }
        }

        return false;
    }

    private bool IsBackEdge(int source, int target) =>
        _analysis.Loops.TryGetValue(target, out var natural) && natural.Nodes.Contains(source);

    private const int MaximumGapLookahead = 24;

    /// <summary>
    /// 嵌在 <paramref name="handler"/> 那个 try 里的内层处理器：它自己的 catch 臂（只经异常边可达的那部分）里有块受
    /// handler、或受已认定嵌在里面的处理器保护——内层 catch 的清理 / 再抛还在外层 try 里。2021+ 的 FinallyHelper
    /// （using / foreach 的 Dispose：catch 里存下异常、跑自己那份 finally、再抛）与源码的嵌套 try/catch 都是这个形状：
    /// 内层 catch 的调用登记给外层落地点。只看 catch 臂自己的块：catch 汇回正常流以后碰到的受保护块（循环里先后两个 try）
    /// 不算——那是并列的 try。
    /// </summary>
    private HashSet<int> NestedHandlers(int handler, ImmutableHashSet<int> allowed)
    {
        var candidates = HandlerBlocks()
            .Select(FoldHandler)
            .Where(id => id != handler && allowed.Contains(id) && !_graph.Reachable.Contains(id))
            .ToHashSet();
        var sourcesByHandler = CollectProtectedSourcesByHandler();
        var nested = new HashSet<int>();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var inner in candidates)
            {
                if (!nested.Contains(inner)
                    && (CatchArmGuardedBy(inner, allowed, folded => folded == handler || nested.Contains(folded))
                        || IsProtectedRegionNestedIn(inner, handler, nested, allowed, sourcesByHandler)))
                {
                    nested.Add(inner);
                    changed = true;
                }
            }
        }

        return nested;
    }

    private Dictionary<int, HashSet<int>> CollectProtectedSourcesByHandler()
    {
        var result = new Dictionary<int, HashSet<int>>();
        foreach (var id in _graph.ReachableWithExceptions)
        {
            if (!_graph.Nodes.TryGetValue(id, out var node))
            {
                continue;
            }

            foreach (var edge in ExceptionEdgesOf(node))
            {
                var folded = FoldHandler(edge.Target);
                if (!result.TryGetValue(folded, out var sources))
                {
                    sources = [];
                    result[folded] = sources;
                }

                sources.Add(id);
            }
        }

        return result;
    }

    private bool IsProtectedRegionNestedIn(
        int inner,
        int outerRoot,
        HashSet<int> nested,
        ImmutableHashSet<int> allowed,
        Dictionary<int, HashSet<int>> sourcesByHandler)
    {
        if (!sourcesByHandler.TryGetValue(inner, out var innerSources)
            || innerSources.Count == 0
            || innerSources.Contains(inner)
            || innerSources.Contains(outerRoot)
            || !innerSources.All(allowed.Contains))
        {
            return false;
        }

        foreach (var outer in nested.Append(outerRoot))
        {
            if (!sourcesByHandler.TryGetValue(outer, out var outerSources)
                || innerSources.Count >= outerSources.Count
                || !innerSources.IsSubsetOf(outerSources))
            {
                continue;
            }

            return true;
        }

        return false;
    }

    private int ExceptionHandlerOrderIndex(ControlFlowNode node, int handler)
    {
        var index = 0;
        foreach (var edge in ExceptionEdgesOf(node))
        {
            if (FoldHandler(edge.Target) == handler)
            {
                return index;
            }

            index++;
        }

        return -1;
    }

    private bool IsWholeLoopGuardedBlock(ControlFlowNode node, int handler, HashSet<int> nested)
    {
        var hasEdges = false;
        var hasLocalOrNested = false;
        foreach (var edge in ExceptionEdgesOf(node))
        {
            hasEdges = true;
            var folded = FoldHandler(edge.Target);
            if (folded == handler || nested.Contains(folded))
            {
                hasLocalOrNested = true;
            }
            else if (!_inFlightHandlers.Contains(folded))
            {
                return false;
            }
        }

        return !hasEdges || hasLocalOrNested;
    }

    private bool IsForeignGuardedTarget(int target, int handler, HashSet<int> nested)
    {
        var node = _graph.Nodes[target];
        var hasEdges = false;
        var hasLocalOrNested = false;
        foreach (var edge in ExceptionEdgesOf(node))
        {
            hasEdges = true;
            var folded = FoldHandler(edge.Target);
            if (folded == handler || nested.Contains(folded))
            {
                hasLocalOrNested = true;
            }
            else if (!_inFlightHandlers.Contains(folded))
            {
                return true;
            }
        }

        return hasEdges && !hasLocalOrNested;
    }

    private bool HasRelevantExceptionEdge(ControlFlowNode node, int handler, HashSet<int> nested)
    {
        foreach (var edge in ExceptionEdgesOf(node))
        {
            var folded = FoldHandler(edge.Target);
            if (folded == handler || nested.Contains(folded))
            {
                return true;
            }
        }

        return false;
    }

    private bool CatchArmGuardedBy(int start, ImmutableHashSet<int> allowed, Func<int, bool> outer)
    {
        var seen = new HashSet<int>();
        var pending = new Queue<int>();
        pending.Enqueue(start);
        while (pending.TryDequeue(out var current))
        {
            if (!seen.Add(current)
                || seen.Count > MaximumGapLookahead
                || !allowed.Contains(current)
                || _graph.Reachable.Contains(current))
            {
                continue;
            }

            var node = _graph.Nodes[current];
            if (ExceptionEdgesOf(node).Any(guard => outer(FoldHandler(guard.Target))))
            {
                return true;
            }

            foreach (var edge in node.NormalSuccessors)
            {
                pending.Enqueue(edge.Target);
            }
        }

        return false;
    }

    private static IEnumerable<StructuredControlFlowEdge> ExceptionEdgesOf(ControlFlowNode node) =>
        node.Successors.Where(edge => edge.Kind == StructuredEdgeKind.Exception);

    private static bool HasExceptionEdge(ControlFlowNode node) =>
        node.Successors.Any(edge => edge.Kind == StructuredEdgeKind.Exception);

    private static StructuredControlFlowEdge? ExceptionEdgeOf(ControlFlowNode node) =>
        node.Successors.FirstOrDefault(
            edge => edge.Kind == StructuredEdgeKind.Exception);

    private Dictionary<int, List<int>>? _guardedEntries;

    /// <summary>
    /// 受保护区域的入口块到它的处理器列表（按由外到内排序）。
    ///
    /// 一个源码 <c>try</c> 里的每次调用都会在 LSDA 里登记一个调用点，落地点各是一个
    /// 蹦床，折叠后指向同一个处理器。所以「受同一处理器保护的那组块」就是一个 try 的
    /// 范围，而 try 的入口是支配这组块的那个块——它自己往往并不受保护
    /// （<c>try { switch(x){…} }</c> 里就是那个 switch 块）。
    ///
    /// 取交集里最深的支配者：那是离这组块最近、仍支配它们全部的块。
    /// </summary>
    private Dictionary<int, List<int>> GuardedEntries()
    {
        if (_guardedEntries is not null)
        {
            return _guardedEntries;
        }

        var byHandler = new Dictionary<int, HashSet<int>>();
        foreach (var node in _graph.Nodes.Values)
        {
            foreach (var edge in ExceptionEdgesOf(node))
            {
                var handler = FoldHandler(edge.Target);
                if (!byHandler.TryGetValue(handler, out var sources))
                {
                    sources = [];
                    byHandler[handler] = sources;
                }

                sources.Add(node.Block.Id);
            }
        }

        _guardedEntries = [];
        void AddEntry(int entryId, int handlerId)
        {
            if (!_guardedEntries.TryGetValue(entryId, out var list))
            {
                list = [];
                _guardedEntries[entryId] = list;
            }

            if (!list.Contains(handlerId))
            {
                list.Add(handlerId);
            }
        }

        foreach (var (handler, sources) in byHandler)
        {
            // 只用正常可达的受保护块来定入口。catch 内部的调用也会登记调用点，
            // 那些块只经异常边到达，而且本来就属于 catch 不属于外层正常流 try——
            // 当存在正常可达受保护块时，仅在正常可达子集上求公共支配者，防止内层异常侧块拉偏入口。
            var primarySources = sources.Any(_graph.Reachable.Contains)
                ? sources.Where(_graph.Reachable.Contains).ToList()
                : sources.ToList();
            ImmutableHashSet<int>? common = null;
            foreach (var source in primarySources)
            {
                if (!_analysis.Dominators.TryGetValue(source, out var dominators))
                {
                    continue;
                }

                common = common is null ? dominators : common.Intersect(dominators);
            }

            if (common is null || common.IsEmpty)
            {
                continue;
            }

            // 支配集越大的块位置越深：它被更多块支配。
            var entry = common
                .OrderByDescending(id => _analysis.Dominators[id].Count)
                .First();
            entry = LiftGuardedEntryAlongEmptyHops(entry, handler, common);
            if (entry == handler)
            {
                continue;
            }

            // 支配分析若把异常侧也算进去，公共支配者会落到外层 LSDA 选择子上。
            // 不能直接把 sources 逐个打散成 B_a→H, B_b→H 多入口（会丢失受保护调用前的非抛分支头 B_cur）；
            // 在去掉落地点之后的支配子树上按连通分量求最深非落地点公共支配者，使每个 catch 臂内的内层 try 仍保持单一入口。
            if (!_graph.Reachable.Contains(entry) && LandingPads().Contains(entry))
            {
                foreach (var subEntry in ResolveSubEntriesBelowLandingPads(primarySources, handler))
                {
                    AddEntry(subEntry, handler);
                }

                continue;
            }

            AddEntry(entry, handler);
        }

        foreach (var (entryId, list) in _guardedEntries)
        {
            if (list.Count <= 1)
            {
                continue;
            }

            var entryNode = _graph.Nodes[entryId];
            list.Sort((left, right) =>
            {
                var leftCount = byHandler[left].Count;
                var rightCount = byHandler[right].Count;
                var byCount = rightCount.CompareTo(leftCount);
                if (byCount != 0)
                {
                    return byCount;
                }

                // 同规模（例如同一块上的 [inner, outer]）：ExceptionSuccessors 靠后的外层排前面。
                var leftOrder = ExceptionHandlerOrderIndex(entryNode, left);
                var rightOrder = ExceptionHandlerOrderIndex(entryNode, right);
                return rightOrder.CompareTo(leftOrder);
            });
        }

        return _guardedEntries;
    }

    /// <summary>
    /// foreach / while 的 try 常包住整个循环，但第一处受保护调用在头后面：
    /// 循环头是空跳板，continue 也跳到这块。入口若停在调用块，空跳板变成
    /// 「段外 Direct 入边」，整段 try 作废。沿仍支配所有调用点的空跳板往前抬。
    /// </summary>
    private const int MaximumGuardedEntryHops = 8;

    private int LiftGuardedEntryAlongEmptyHops(
        int entry,
        int handler,
        ImmutableHashSet<int> common)
    {
        for (var hops = 0; hops < MaximumGuardedEntryHops; hops++)
        {
            if (!_graph.Nodes.TryGetValue(entry, out var node))
            {
                break;
            }

            var predecessors = node.Predecessors
                .Where(edge => edge.Kind != StructuredEdgeKind.Exception
                    && _graph.Reachable.Contains(edge.Source))
                .Select(edge => edge.Source)
                .Distinct()
                .ToArray();
            if (predecessors.Length != 1)
            {
                break;
            }

            var pred = predecessors[0];
            if (pred == handler
                || pred == entry
                || !common.Contains(pred)
                || !_graph.Nodes.TryGetValue(pred, out var predNode)
                || predNode.NormalSuccessors.Length != 1
                || predNode.NormalSuccessors[0].Target != entry
                || HasExceptionEdge(predNode)
                || !StructuredStatementFactory.Payload(predNode).IsDefaultOrEmpty && !IsCopyOnlyLoopHeadOf(pred, predNode, handler))
            {
                break;
            }

            entry = pred;
        }

        return entry;
    }

    /// <summary>
    /// 循环头只有寄存器拷贝（<c>x19 = enumerator</c>，不会抛，LSDA 不给它登记调用点）、紧接着才是受保护的调用：
    /// 循环里会抛的块全落到这个处理器、处理器不回到循环时，try 包着整个循环，入口就是这个循环头——停在调用块上
    /// try 就被拆进循环体里，循环后面那份 F 对不上，留成 catch + 再抛。循环头里是别的语句、或处理器回到循环（体里的 try/catch）的不抬。
    /// </summary>
    private bool IsCopyOnlyLoopHeadOf(int head, ControlFlowNode node, int handler) =>
        _analysis.Loops.TryGetValue(head, out var natural)
        && !natural.Nodes.Contains(handler)
        && natural.Nodes.All(id => !_graph.Nodes.TryGetValue(id, out var member)
            || ExceptionEdgesOf(member).All(thrown => FoldHandler(thrown.Target) == handler))
        && StructuredStatementFactory.Payload(node).All(statement => statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Target: SemanticExpression.Local,
                Value: SemanticExpression.Local or SemanticExpression.Constant or SemanticExpression.Parameter
            }
        });

    /// <summary>
    /// 落地点沿「纯转发块」折到真正的处理器：编译器逐 invoke 发的蹦床往往只有一条
    /// 跳往公共处理器的分支。不折，同一个源码 try 的各块就永远合不成一段。
    /// </summary>
    private readonly Dictionary<int, int> _foldedHandlers = [];

    private int FoldHandler(int handler)
    {
        if (_foldedHandlers.TryGetValue(handler, out var cached))
        {
            return cached;
        }

        var folded = FoldHandlerCore(handler);
        _foldedHandlers[handler] = folded;
        return folded;
    }

    private int FoldHandlerCore(int handler)
    {
        var visited = new HashSet<int>();
        var current = handler;
        while (visited.Add(current))
        {
            if (!_graph.Nodes.TryGetValue(current, out var node)
                || HasExceptionEdge(node)
                || StructuredStatementFactory.Terminator(node.Block)
                    is not SemanticStatement.Branch branch)
            {
                break;
            }

            // catch 体里的调用抛出时的落地点常只做一句 __cxa_end_catch 就转给外层落地点：也是转发。
            if (StructuredStatementFactory.Payload(node).Any()
                && !IsSharedCatchPrologue(current, branch.TargetBlock)
                && !(LandingPads().Contains(branch.TargetBlock)
                    && StructuredStatementFactory.Payload(node).All(statement => statement is StructuredStatement.Semantic { Statement: var semantic }
                        && StructuredCxxPersonality.IsPersonalityResidue(semantic)
                        && !StructuredCxxPersonality.ContainsBeginCatch(semantic))))
            {
                break;
            }

            // 空落地点常直跳到 try 之后的续流（方法共享 return、循环假边）。
            // 那是正常控制流上的汇合，不是 catch 体。折过去的话 handler 变成续流，
            // TryCollectGuardedRegion 会报「段的续流就是 handler」，整段 try 作废。
            // 只沿异常侧的纯转发走；判据看可达性，跟 Unity / metadata 版本无关。
            if (_graph.Reachable.Contains(branch.TargetBlock)
                && !LandingPads().Contains(branch.TargetBlock))
            {
                break;
            }

            current = branch.TargetBlock;
        }

        return current;
    }

    private HashSet<int>? _landingPads;

    /// <summary>异常边直接指向的块。</summary>
    private HashSet<int> LandingPads()
    {
        _landingPads ??=
        [
            .. _graph.Nodes.Values
                .SelectMany(node => node.Successors)
                .Where(edge => edge.Kind == StructuredEdgeKind.Exception)
                .Select(edge => edge.Target)
        ];
        return _landingPads;
    }

    /// <summary>
    /// 源码里的一个 <c>catch</c> 在机器码里有几份落地点：clang 给每条 invoke 各发一个，
    /// 各自把异常对象解包到同一个位置，再汇到公共的类型匹配块。
    ///
    /// 两种序言都要折到类型匹配：
    /// 多调用点时，几份落地点的普通前驱全是 pad，汇到同一块；
    /// 单调用点（foreach 里 MoveNext / Current 各登记一次，其中一次先空跳再拷选择子）
    /// 是 <c>pad → 只从 pad 进来的赋值块 → if (type)</c>。原先只认第一种，
    /// 第二种会把同一个 try 拆成两个 handler，段外入边把整份打回 goto。
    ///
    /// 只沿异常侧走：序言和目标都不能普通可达，免得折进续流。
    /// 判据看边和可达性，跟 Unity / metadata 版本无关。
    /// </summary>
    private bool IsSharedCatchPrologue(int from, int target)
    {
        if (_graph.Reachable.Contains(from)
            || _graph.Reachable.Contains(target)
            || !_graph.Nodes.TryGetValue(target, out var targetNode))
        {
            return false;
        }

        var targetIncoming = targetNode.Predecessors
            .Where(edge => edge.Kind != StructuredEdgeKind.Exception)
            .Select(edge => edge.Source)
            .Distinct()
            .ToList();
        if (targetIncoming.Count > 1 && targetIncoming.All(LandingPads().Contains))
        {
            // 空蹦床合并后，选择子 miss 和 end_catch 都可能已是落地点。
            // 二者共享的展开尾巴不是 catch 序言，保留清理块作为独占区边界。
            if (targetIncoming.Any(source => source != from && IsCatchTypeDispatch(_graph.Nodes[source]))
                && _graph.Nodes[from].Block.Statements.Any(statement =>
                    SemanticExpressionWalk.Evaluated(statement).Any(StructuredCxxPersonality.IsEndCatch)))
            {
                return false;
            }

            return true;
        }

        return IsLandingSidePrologue(from) && IsCatchTypeDispatch(targetNode);
    }

    private bool IsLandingSidePrologue(int id)
    {
        if (_graph.Reachable.Contains(id) || !_graph.Nodes.TryGetValue(id, out var node))
        {
            return false;
        }

        if (LandingPads().Contains(id))
        {
            return true;
        }

        var incoming = node.Predecessors
            .Where(edge => edge.Kind != StructuredEdgeKind.Exception
                && _graph.ReachableWithExceptions.Contains(edge.Source))
            .Select(edge => edge.Source)
            .Distinct()
            .ToArray();
        return incoming.Length > 0
            && incoming.All(source =>
                LandingPads().Contains(source) || IsEmptyLandingHop(source));
    }

    private bool IsEmptyLandingHop(int id)
    {
        if (_graph.Reachable.Contains(id)
            || !LandingPads().Contains(id)
            || !_graph.Nodes.TryGetValue(id, out var node)
            || node.NormalSuccessors.Length != 1
            || HasExceptionEdge(node))
        {
            return false;
        }

        return StructuredStatementFactory.Payload(node).IsDefaultOrEmpty;
    }

    private static bool IsCatchTypeDispatch(ControlFlowNode node) =>
        StructuredStatementFactory.Terminator(node.Block)
            is SemanticStatement.ConditionalBranch;

    private HashSet<int>? _handlerBlocks;

    /// <summary>落地点与它们折叠后的处理器：这些块不能被吸收进受保护段。</summary>
    private HashSet<int> HandlerBlocks()
    {
        if (_handlerBlocks is not null)
        {
            return _handlerBlocks;
        }

        var result = new HashSet<int>();
        foreach (var edge in _graph.Nodes.Values
            .SelectMany(node => node.Successors)
            .Where(edge => edge.Kind == StructuredEdgeKind.Exception))
        {
            result.Add(edge.Target);
            result.Add(FoldHandler(edge.Target));
        }

        _handlerBlocks = result;
        return result;
    }

    /// <summary>
    /// 把 jump table 归约成一条 C# <c>switch</c>。
    ///
    /// 和 <see cref="TryConditional"/> 是同一套规则，只是从二路推广到 N 路：所有出口
    /// （各 case 加 default）的公共后支配点就是 switch 的收尾处，每个出口按
    /// <see cref="TryArm"/> 归约成 case 体，体末隐含 <c>break</c>。
    ///
    /// 几个 case 指向同一块是常态（源码里的多标签 case）。C# 只允许空 case 往下贯穿，
    /// 所以除最后一个标签外都发空体，语义与源码一致。目标就是汇合点的 case 是空 case。
    ///
    /// jump table 槽还可能指向汇合之后的共享收尾中段。源码里那也是空 case：
    /// <c>break</c> 之后走完整收尾，不能 <see cref="TryArm"/> 把收尾切片抄进去。
    /// 算汇合点时把「能从其它 case 目标走到的块」排除，以免 NCD 被中途入口拖后。
    /// </summary>
    private bool TrySwitch(
        ControlFlowNode node,
        SwitchStructure jumpTable,
        int? outerStop,
        ImmutableHashSet<int> allowed,
        LoopContext? loop,
        ICollection<StructuredStatement> statements,
        out int? next,
        int? guard = null)
    {
        next = null;
        var targets = jumpTable.Cases
            .Select(item => item.TargetBlock)
            .Append(jumpTable.DefaultBlock)
            .Distinct()
            .ToArray();
        // 区域的续流本身是合法去处：`try { switch(x){ … } } catch` 归约 try 体时，
        // 落在 try 之后那一点的 case（多半是 default）指的正是续流，它按定义在体外。
        //
        // 共享尾巴上的 case（查找循环 break 进 switch 后，若干臂直接跳进公共收尾）
        // 也不在当前 allowed 里。那不是归约失败：写成 `goto` 标签，由外层发出那个
        // 收尾。整份方法为此退回 goto 形态才是错的。
        var escaped = targets
            .Where(target => !allowed.Contains(target) && target != outerStop)
            .ToArray();
        var inside = targets
            .Where(target => allowed.Contains(target) || target == outerStop)
            .ToArray();
        var switchBlock = node.Block.Id;
        var exclusiveInside = inside
            .Where(target => !ReachedFromOtherSwitchTarget(target, targets, switchBlock))
            .ToArray();

        var before = SnapshotState();
        var bodies = new Dictionary<int, StructuredStatement.Block>();
        var deferred = new HashSet<int>();
        var join = FindSwitchJoin(
            exclusiveInside.Length > 0
                ? exclusiveInside
                : inside.Length > 0 ? inside : targets,
            outerStop,
            allowed,
            guard ?? switchBlock,
            targets);
        join = LiftSoleExclusiveJoin(
            join,
            exclusiveInside,
            targets,
            switchBlock,
            outerStop,
            allowed);
        var sharedTail = SharedTailTargets(targets, join, switchBlock);
        if (TraceStructure)
        {
            Console.Error.WriteLine(
                $"[structure switch] B{switchBlock} join={(join is { } j ? $"B{j}" : "none")} "
                + $"outerStop={(outerStop is { } s ? $"B{s}" : "none")} inside={inside.Length} "
                + $"exclusive={exclusiveInside.Length} escaped={escaped.Length} "
                + $"sharedTail={string.Join(",", sharedTail.Select(id => $"B{id}"))}");
        }

        var escapedCuts = new HashSet<int>();
        foreach (var target in escaped)
        {
            // 区域外的共享收尾同样写成 goto：只有正好是 switch 汇合点的那一块才能用 break 落过去
            //（循环里的 switch 跳到循环出口时 break 只跳出 switch）。
            bodies[target] = GotoArm(target, jumpTable.Evidence);
            if (_cutTargets.Add(target))
            {
                escapedCuts.Add(target);
            }
        }

        var tailGotos = new HashSet<int>();
        EnterSwitchArms(loop);
        try
        {
        // 直接跳到所在循环的头 / 下一圈 / 出口的 case 是循环转移：continue（带条件块 / 增量载荷）或到出口的 goto。
        // 它们常常也是别的 case 走得到的「共享尾巴」，按尾巴写成 break 就只是跳出 switch。正好是汇合点的不算。
        var transfers = new HashSet<int>();
        if (loop is not null)
        {
            foreach (var target in targets)
            {
                if (target == join
                    || !(target == loop.Header
                        || target == loop.ContinueTarget
                        || target == loop.Exit
                        || target == loop.IncrementTarget
                        || loop.ContinueTrampolines is { } hops && hops.Contains(target)
                        || loop.ExtraExits is { } extra && extra.Contains(target)
                        || IsPhiCopyContinueHop(target, loop))
                    || node.Successors.FirstOrDefault(edge => edge.Target == target
                        && edge.Kind is StructuredEdgeKind.SwitchCase or StructuredEdgeKind.SwitchDefault) is not { } caseEdge)
                {
                    continue;
                }

                var transfer = new List<StructuredStatement>();
                if (TryLoopTransfer(caseEdge, loop, transfer))
                {
                    bodies[target] = StructuredStatementFactory.Block(transfer);
                    transfers.Add(target);
                }
                else if (TryEmitPhiCopyContinueHop(target, null, loop, transfer, out _))
                {
                    AbsorbContinueHop(target, loop);
                    bodies[target] = StructuredStatementFactory.Block(transfer);
                    transfers.Add(target);
                }
            }
        }

        // 区域外的出口（各臂各抄一份的 return / throw，见 StripSharedExits）：case 直接指到它、又不是循环转移时同样抄一份
        // （与直线边走出区域同规：先看是不是 break / continue，再抄出口）。它被从区域里摘掉的前提正是「每条走到它的边各写一份」——
        // if 的两臂都这样做；这里留成 goto 的话，标签落在别的臂抄的那一份里（作用域外），整份归约作废、退回支配树。
        foreach (var target in escaped)
        {
            var copied = new List<StructuredStatement>();
            if (!transfers.Contains(target) && (TryEmitSharedExit(target, copied) || TryEmitExit(target, copied)))
            {
                bodies[target] = StructuredStatementFactory.Block(copied);
                if (escapedCuts.Contains(target))
                {
                    _cutTargets.Remove(target);
                }
            }
        }

        // 汇合点之后的收尾中段：break 先走汇合点再走到那里，只有中间什么都不做时才等价，
        // 否则写成 goto，标签由走到那里的外层发。
        if (join is { } tailJoin)
        {
            foreach (var target in inside)
            {
                if (target != tailJoin
                    && sharedTail.Contains(target)
                    && !transfers.Contains(target)
                    && !PassesSilently(tailJoin, target))
                {
                    bodies[target] = GotoArm(target, jumpTable.Evidence);
                    _cutTargets.Add(target);
                    tailGotos.Add(target);
                }
            }
        }

        var afterTransfers = SnapshotState();
        if (join is { } joinId)
        {
            foreach (var target in inside)
            {
                if (sharedTail.Contains(target) || transfers.Contains(target))
                {
                    continue;
                }

                var armMark = SnapshotState();
                var failureMark = FailureMark;
                if (TryArm(target, joinId, allowed, loop, out var arm))
                {
                    bodies[target] = arm;
                    continue;
                }

                if (TraceStructure)
                {
                    Console.Error.WriteLine(
                        $"[structure switch] B{switchBlock} arm B{target} -> B{joinId} deferred: "
                        + string.Join("；", _failures.Skip(failureMark)));
                }

                RestoreState(armMark);
                bodies[target] = GotoArm(target, jumpTable.Evidence);
                _cutTargets.Add(target);
                deferred.Add(target);
            }
        }
        else if (inside.Length > 0
            && inside.Any(target => !transfers.Contains(target))
            && !TryTerminalArms([.. inside.Where(target => !transfers.Contains(target))], allowed, loop, bodies))
        {
            RestoreState(afterTransfers);
            foreach (var target in inside)
            {
                if (transfers.Contains(target) || tailGotos.Contains(target))
                {
                    continue;
                }

                bodies[target] = GotoArm(target, jumpTable.Evidence);
                _cutTargets.Add(target);
                deferred.Add(target);
            }
        }
        }
        finally
        {
            LeaveSwitchArms(loop);
        }

        var checkedArms = inside
            .Where(target => !tailGotos.Contains(target) && (bodies.ContainsKey(target) || deferred.Contains(target)))
            .ToArray();
        if (checkedArms.Length > 0
            && !ExceptionEdgesExpressed(checkedArms, join, allowed))
        {
            RestoreState(before);
            NoteFailure($"B{node.Block.Id} 的 switch 臂内仍有未表达的异常边，归约会丢掉 catch"
                + ((GuardFailure ?? _guardNotEntry) is { } why
                    ? $"（try 归约受阻：{why}）"
                    : "")
                + "。");
            return false;
        }

        foreach (var edge in node.Successors.Where(edge =>
            edge.Kind is StructuredEdgeKind.SwitchCase or StructuredEdgeKind.SwitchDefault))
        {
            _coverage.Cover(edge);
        }

        // 汇合点就是 do-while 的条件块：落到它的臂尾各自带着条件块载荷（i++、重读 Count），直接以 break
        // 落过去的 case 什么都没有。与 if 同规：从臂尾摘下，在 switch 之后写一次。
        // 若存在延迟臂（EmitGotoRegion 排在 switch 之后），绝不能提前提升 ContinuePrelude，否则延迟臂落向 join 时会跳过循环步进！
        var hoistPrelude = deferred.Count == 0
            && loop is { } latchLoop
            && join is { } switchJoin
            && switchJoin == latchLoop.ContinueTarget
            && !latchLoop.ContinuePrelude.IsEmpty;
        if (hoistPrelude)
        {
            foreach (var target in bodies.Keys.ToArray())
            {
                bodies[target] = StripTrailingPrelude(bodies[target], loop!.ContinuePrelude);
            }
        }

        var built = BuildSwitch(jumpTable, join, bodies, sharedTail);
        statements.Add(built);
        if (hoistPrelude)
        {
            AppendContinuePrelude(join, loop, statements);
        }

        if (deferred.Count > 0)
        {
            var extra = new HashSet<int>();
            foreach (var target in deferred)
            {
                foreach (var id in ReachToward(target, join, allowed))
                {
                    if (!_visited.Contains(id))
                    {
                        extra.Add(id);
                    }
                }
            }

            // 臂的 goto 区域就排在 switch 后面：switch 能落出去（break / 落到底的分支 / 空 default）时，
            // 先越过这段直接去汇合点，否则落出 switch 的路径会顺着走进第一块。
            if (extra.Count > 0 && join is { } skipTo && SwitchFallsOut(built))
            {
                statements.Add(SkipToJoin(skipTo, loop, hoistPrelude, jumpTable.Evidence));
            }

            EmitGotoRegion(extra, statements, loop, join);
        }

        next = join ?? outerStop;
        return true;
    }

    /// <summary>switch 语句能不能落到下一句：有跳出它的 break、某个分支能落到底，或者没有 default。</summary>
    private static bool SwitchFallsOut(StructuredStatement.Switch selection) =>
        StructuredContinuation.CanCompleteNormally(selection);

    /// <summary>越过排在后面的 goto 区域去汇合点：所在循环的下一圈 / 出口用 continue / break，其余写 goto 并给汇合块记标签。</summary>
    private StructuredStatement SkipToJoin(int join, LoopContext? loop, bool preludeEmitted, EvidenceSet evidence)
    {
        if (loop is not null && join == loop.Exit)
        {
            return LoopExitTransfer(loop, evidence);
        }

        if (loop is not null
            && join == loop.ContinueTarget
            && (preludeEmitted || loop.ContinuePrelude.IsDefaultOrEmpty))
        {
            return new StructuredStatement.Continue(evidence);
        }

        _jumpLabels.Add(join);
        return new StructuredStatement.Goto($"B{join}", evidence);
    }

    /// <summary>
    /// 从 <paramref name="from"/> 只经无载荷的直跳块走到 <paramref name="to"/>：break 落到前者和直接去后者一回事。
    /// </summary>
    private bool PassesSilently(int from, int to)
    {
        var seen = new HashSet<int>();
        for (var current = from; current != to; )
        {
            var node = _graph.Nodes[current];
            if (!seen.Add(current)
                || node.NormalSuccessors.Length != 1
                || node.Successors.Any(edge => edge.Kind == StructuredEdgeKind.Exception)
                || StructuredStatementFactory.Payload(node).Any(item => !StructuredContinuation.IsInvisible(item)))
            {
                return false;
            }

            current = node.NormalSuccessors[0].Target;
        }

        return true;
    }

    /// <summary>
    /// 其它 case 目标已经能走到 T：T 不是独有臂入口，而是共享收尾上的中途块。
    /// 不穿过 switch 分发块，避免环绕回表头把所有 case 互相标成中途入口。
    /// </summary>
    private bool ReachedFromOtherSwitchTarget(
        int target,
        IReadOnlyList<int> targets,
        int switchBlock) =>
        targets.Any(other =>
            other != target && CanReachAvoiding(other, target, switchBlock));

    /// <summary>
    /// 只剩一条独有臂时，NCD 就是臂入口本身，不是汇合点。若后继已经能走到
    /// 其它 case 目标（收尾中段），把汇合点抬到那个后继，独有臂才归约得到入口。
    /// </summary>
    private int? LiftSoleExclusiveJoin(
        int? join,
        IReadOnlyList<int> exclusive,
        IReadOnlyList<int> targets,
        int switchBlock,
        int? outerStop,
        ImmutableHashSet<int> allowed)
    {
        if (join is not { } joinId
            || exclusive.Count != 1
            || exclusive[0] != joinId)
        {
            return join;
        }

        if (ImmediatePostDominator(joinId) is not { } lifted
            || lifted != outerStop && !allowed.Contains(lifted)
            || !targets.Any(target =>
                target != joinId && CanReachAvoiding(lifted, target, switchBlock)))
        {
            // 后支配点被独有臂里的提前 return 拖到出口：所有 case 目标都走得到、离它们最近的那块（多半就是中途入口本身）
            // 才是 switch 收尾的地方，独有臂归约到那里，提前 return 照抄出口。
            return FindSwitchWeakJoin(targets, allowed, switchBlock) is { } weak
                && weak != joinId
                && CanReachAvoiding(joinId, weak, switchBlock)
                    ? weak
                    : join;
        }

        return lifted;
    }

    private int? ImmediatePostDominator(int id)
    {
        if (!_analysis.PostDominators.TryGetValue(id, out var set))
        {
            return null;
        }

        return set
            .Where(item => item != id)
            .OrderByDescending(item => _analysis.PostDominators[item].Count)
            .ThenBy(item => item)
            .Select(item => (int?)item)
            .FirstOrDefault();
    }

    private HashSet<int> SharedTailTargets(
        IReadOnlyList<int> targets,
        int? join,
        int switchBlock)
    {
        var shared = new HashSet<int>();
        if (join is not { } joinId)
        {
            return shared;
        }

        foreach (var target in targets)
        {
            if (CanReachAvoiding(joinId, target, switchBlock))
            {
                shared.Add(target);
            }
        }

        return shared;
    }

    /// <summary>
    /// 从 <paramref name="start"/> 沿普通边走到 <paramref name="target"/>，
    /// 不走进 <paramref name="avoid"/>（通常是 switch 分发块），也不走回边——绕循环一圈谁都走得到谁，
    /// 循环里的 switch 会把各 case 都当成汇合之后的收尾。
    /// </summary>
    private bool CanReachAvoiding(int start, int target, int avoid)
    {
        if (start == target)
        {
            return true;
        }

        var seen = new HashSet<int>();
        var pending = new Queue<int>();
        pending.Enqueue(start);
        while (pending.TryDequeue(out var current))
        {
            if (!seen.Add(current)
                || current == avoid
                || !_graph.Nodes.TryGetValue(current, out var node))
            {
                continue;
            }

            foreach (var successor in ForwardSuccessors(current))
            {
                if (successor == target)
                {
                    return true;
                }

                if (successor != avoid && !seen.Contains(successor))
                {
                    pending.Enqueue(successor);
                }
            }
        }

        return false;
    }

    private static StructuredStatement.Block GotoArm(int target, EvidenceSet evidence) =>
        StructuredStatementFactory.Block([
            new StructuredStatement.Goto($"B{target}", evidence)
        ]);

    /// <summary>
    /// 结构化语句里的 <c>goto BN</c> 目标。两出口 if 的一臂若跳到另一臂入口，
    /// 标签必须提到 if 外面，否则 C# 作用域不合法。
    /// </summary>
    private static HashSet<int> GotoTargets(StructuredStatement statement)
    {
        var targets = new HashSet<int>();
        CollectGotoTargets(statement, targets);
        return targets;
    }

    private static void CollectGotoTargets(StructuredStatement statement, ISet<int> targets)
    {
        if (statement is StructuredStatement.Goto jump
            && jump.TargetLabel.StartsWith('B')
            && int.TryParse(jump.TargetLabel.AsSpan(1), out var id))
        {
            targets.Add(id);
            return;
        }

        foreach (var child in StructuredBlocks.Children(statement))
        {
            foreach (var item in child.Statements)
            {
                CollectGotoTargets(item, targets);
            }
        }
    }

    /// <summary>
    /// 从 <paramref name="start"/> 沿普通边走到 <paramref name="stop"/>（不含）的节点。
    /// </summary>
    internal ImmutableHashSet<int> ReachToward(
        int start,
        int? stop,
        ImmutableHashSet<int> allowed)
    {
        var seen = new HashSet<int>();
        var pending = new Queue<int>();
        if (start != stop && allowed.Contains(start))
        {
            pending.Enqueue(start);
        }

        while (pending.TryDequeue(out var current))
        {
            if (!seen.Add(current) || !_graph.Nodes.TryGetValue(current, out var node))
            {
                continue;
            }

            foreach (var edge in node.NormalSuccessors)
            {
                if (edge.Target != stop
                    && allowed.Contains(edge.Target)
                    && !seen.Contains(edge.Target))
                {
                    pending.Enqueue(edge.Target);
                }
            }
        }

        return seen.ToImmutableHashSet();
    }

    /// <summary>
    /// <paramref name="start"/> 能走到、而 <paramref name="other"/> 走不到的节点。
    /// 两臂共享的收尾不在这里，留给汇合点之后的续流。
    /// </summary>
    internal ImmutableHashSet<int> UniqueReach(
        int start,
        int other,
        int? stop,
        ImmutableHashSet<int> allowed)
    {
        var mine = ReachToward(start, stop, allowed);
        var theirs = ReachToward(other, stop, allowed);
        return mine.Except(theirs);
    }

    /// <summary>
    /// 从 <paramref name="start"/> 沿很短的前缀找到 jump table，收集 case / default。
    /// 查找循环 break 之后常先有 <c>cmp; b.hi</c> 守卫，表在下一块。
    /// 只认表本身，不走进 case 体，免得把嵌套 switch 算进来。
    /// </summary>
    internal HashSet<int> NearbySwitchTargets(
        int start,
        int? stop,
        ImmutableHashSet<int> allowed)
    {
        var targets = new HashSet<int>();
        CollectNearbySwitchTargets(start, stop, allowed, depth: 4, targets, new HashSet<int>());
        return targets;
    }

    private void CollectNearbySwitchTargets(
        int start,
        int? stop,
        ImmutableHashSet<int> allowed,
        int depth,
        ISet<int> targets,
        ISet<int> seen)
    {
        if (depth < 0
            || start == stop
            || !seen.Add(start)
            || !allowed.Contains(start)
            || !_graph.Nodes.TryGetValue(start, out var node))
        {
            return;
        }

        if (node.Switch is { } table)
        {
            foreach (var item in table.Cases)
            {
                targets.Add(item.TargetBlock);
            }

            targets.Add(table.DefaultBlock);
            return;
        }

        foreach (var edge in node.NormalSuccessors)
        {
            CollectNearbySwitchTargets(
                edge.Target,
                stop,
                allowed,
                depth - 1,
                targets,
                seen);
        }
    }

    /// <summary>
    /// 从 <paramref name="start"/> 沿普通边走到的第一个 <paramref name="targets"/> 节点。
    /// 两出口 if 要把「switch 臂跳进另一臂中途」的块提到 if 外时，停在最先碰到的那个。
    /// </summary>
    internal int? FirstReached(
        int start,
        IReadOnlySet<int> targets,
        int? stop,
        ImmutableHashSet<int> allowed)
    {
        if (targets.Count == 0)
        {
            return null;
        }

        if (targets.Contains(start))
        {
            return start;
        }

        var seen = new HashSet<int>();
        var pending = new Queue<int>();
        pending.Enqueue(start);
        while (pending.TryDequeue(out var current))
        {
            if (!seen.Add(current)
                || current == stop
                || !allowed.Contains(current)
                || !_graph.Nodes.TryGetValue(current, out var node))
            {
                continue;
            }

            foreach (var edge in node.NormalSuccessors)
            {
                if (targets.Contains(edge.Target))
                {
                    return edge.Target;
                }

                if (edge.Target != stop && allowed.Contains(edge.Target))
                {
                    pending.Enqueue(edge.Target);
                }
            }
        }

        return null;
    }

    /// <summary>
    /// 独有前缀走完之后第一条共享后继。没有独有节点时，起点本身就是共享入口。
    /// </summary>
    internal int? FirstSharedExit(
        int start,
        ImmutableHashSet<int> unique,
        int? join)
    {
        if (unique.IsEmpty)
        {
            return start;
        }

        var exits = new HashSet<int>();
        foreach (var id in unique)
        {
            if (!_graph.Nodes.TryGetValue(id, out var node))
            {
                continue;
            }

            foreach (var edge in node.NormalSuccessors)
            {
                if (!unique.Contains(edge.Target))
                {
                    exits.Add(edge.Target);
                }
            }
        }

        if (exits.Count == 0)
        {
            return join;
        }

        if (join is { } joinId && exits.Contains(joinId))
        {
            return joinId;
        }

        return exits.Count == 1 ? exits.Single() : join ?? exits.Min();
    }

    private void EmitGotoRegion(
        IReadOnlyCollection<int> ids,
        ICollection<StructuredStatement> statements,
        LoopContext? loop,
        int? fallthrough = null)
    {
        var remaining = ids.Where(id => !_visited.Contains(id)).ToHashSet();
        if (remaining.Count == 0)
        {
            return;
        }

        // 只有布局里的最后一块落出去才到得了汇合点（区域之后由外层接着发）；其余块后面紧跟着别的块，
        // 到汇合点要写成 goto，汇合块随之带标签。
        var layout = LayoutGotoRegion(remaining);
        for (var index = 0; index < layout.Count; index++)
        {
            var id = layout[index];
            if (!_visited.Add(id) || !_graph.Nodes.TryGetValue(id, out var node))
            {
                continue;
            }

            statements.Add(new StructuredStatement.Label(
                $"B{id}",
                StructuredStatementFactory.NodeEvidence(node)));
            foreach (var payload in StructuredStatementFactory.Payload(node))
            {
                statements.Add(payload);
            }

            var last = index == layout.Count - 1;
            var transfer = new List<StructuredStatement>();
            EmitExplicitTransfer(node, transfer, loop, last ? fallthrough : null);
            if (!last && fallthrough is { } join && transfer.Any(item => JumpsTo(item, $"B{join}")))
            {
                _jumpLabels.Add(join);
            }

            foreach (var item in transfer)
            {
                statements.Add(item);
            }
        }
    }

    /// <summary>语句里有没有跳到 <paramref name="label"/> 的 goto。</summary>
    private static bool JumpsTo(StructuredStatement statement, string label) =>
        statement is StructuredStatement.Goto jump
            ? jump.TargetLabel == label
            : StructuredBlocks.Children(statement).Any(child =>
                child.Statements.Any(item => JumpsTo(item, label)));

    private List<int> LayoutGotoRegion(HashSet<int> ids)
    {
        var order = new List<int>();
        var seen = new HashSet<int>();
        var pending = new Stack<int>();
        foreach (var root in ids.Order())
        {
            pending.Push(root);
            while (pending.TryPop(out var id))
            {
                if (!ids.Contains(id) || !seen.Add(id))
                {
                    continue;
                }

                order.Add(id);
                if (!_graph.Nodes.TryGetValue(id, out var node))
                {
                    continue;
                }

                foreach (var edge in node.NormalSuccessors.Reverse())
                {
                    if (ids.Contains(edge.Target) && !seen.Contains(edge.Target))
                    {
                        pending.Push(edge.Target);
                    }
                }
            }
        }

        return order;
    }

    private void EmitExplicitTransfer(
        ControlFlowNode node,
        ICollection<StructuredStatement> statements,
        LoopContext? loop,
        int? fallthrough = null)
    {
        if (node.Switch is { } jumpTable)
        {
            statements.Add(StructuredStatementFactory.SwitchTransfer(
                jumpTable,
                (target, evidence) =>
                {
                    if (target == fallthrough)
                    {
                        return new StructuredStatement.Break(evidence);
                    }

                    _jumpLabels.Add(target);
                    return new StructuredStatement.Goto($"B{target}", evidence);
                }));
            foreach (var edge in node.Successors.Where(edge =>
                edge.Kind is StructuredEdgeKind.SwitchCase or StructuredEdgeKind.SwitchDefault))
            {
                _coverage.Cover(edge);
            }

            return;
        }

        // 切边从归约图里摘掉了，NormalSuccessors 看不见它们；goto 区域里的块照样要把它们写成显式 goto，
        // 否则只有一条（被切的）出边的块什么都不写，直接落进布局里的下一块。
        var cuts = _graph.CutEdges
            .Where(edge => edge.Source == node.Block.Id && edge.Kind != StructuredEdgeKind.Exception)
            .ToArray();
        var normal = node.NormalSuccessors.Concat(cuts).ToArray();
        if (normal.Length == 1)
        {
            if (cuts.Contains(normal[0]))
            {
                statements.Add(Jump(normal[0]));
                return;
            }

            if (TryLoopTransfer(normal[0], loop, statements))
            {
                _coverage.Cover(normal[0]);
                return;
            }

            if (normal[0].Target == fallthrough)
            {
                _coverage.Cover(normal[0]);
                return;
            }

            _jumpLabels.Add(normal[0].Target);
            statements.Add(new StructuredStatement.Goto(
                $"B{normal[0].Target}",
                normal[0].Evidence));
            _coverage.Cover(normal[0]);
            return;
        }

        if (normal.Length == 2
            && StructuredStatementFactory.Terminator(node.Block)
                is SemanticStatement.ConditionalBranch branch)
        {
            var trueEdge = normal.Single(edge => edge.Kind == StructuredEdgeKind.True);
            var falseEdge = normal.Single(edge => edge.Kind == StructuredEdgeKind.False);
            var trueArm = cuts.Contains(trueEdge)
                ? StructuredStatementFactory.Block([Jump(trueEdge)])
                : TransferBlock(trueEdge, loop, fallthrough);
            var falseArm = cuts.Contains(falseEdge)
                ? StructuredStatementFactory.Block([Jump(falseEdge)])
                : TransferBlock(falseEdge, loop, fallthrough);
            statements.Add(new StructuredStatement.If(
                branch.Condition,
                trueArm,
                falseArm.Statements.IsDefaultOrEmpty ? null : falseArm,
                branch.Evidence));
            _coverage.Cover(trueEdge);
            _coverage.Cover(falseEdge);
        }
    }

    private StructuredStatement.Block TransferBlock(
        StructuredControlFlowEdge edge,
        LoopContext? loop,
        int? fallthrough = null)
    {
        if (edge.Target == fallthrough)
        {
            return StructuredStatementFactory.Block([]);
        }

        var statements = new List<StructuredStatement>();
        if (TryLoopTransfer(edge, loop, statements))
        {
            return StructuredStatementFactory.Block(statements);
        }

        _jumpLabels.Add(edge.Target);
        return StructuredStatementFactory.Block([
            new StructuredStatement.Goto($"B{edge.Target}", edge.Evidence)
        ]);
    }

    /// <summary>
    /// 各臂区域内的异常边是否都已经表达成 <c>try/catch</c>。
    ///
    /// 没表达就意味着落地点没进输出——那是丢代码，比退回 goto 严重得多。
    /// 汇合点本身不算进区域：它在 switch 之后由外层发出。
    /// </summary>
    private bool ExceptionEdgesExpressed(
        IReadOnlyList<int> targets,
        int? join,
        ImmutableHashSet<int> allowed)
    {
        var covered = _coverage.Covered.ToHashSet();
        covered.UnionWith(_guardsInFlight);
        var seen = new HashSet<int>();
        var pending = new Queue<int>();
        foreach (var target in targets.Where(id => id != join))
        {
            pending.Enqueue(target);
        }

        while (pending.TryDequeue(out var current))
        {
            if (current == join || !seen.Add(current) || !allowed.Contains(current))
            {
                continue;
            }

            var node = _graph.Nodes[current];
            foreach (var edge in node.Successors)
            {
                if (edge.Kind == StructuredEdgeKind.Exception
                    && !covered.Contains(ControlFlowEdgeIdentity.From(edge)))
                {
                    return false;
                }

                pending.Enqueue(edge.Target);
            }
        }

        return true;
    }

    /// <summary>
    /// 每个 case 各自 <c>return</c> / <c>throw</c>：没有汇合点，switch 之后也没有续流。
    /// 各臂的区域必须互不相交，否则是共享尾巴，得按汇合点收。
    /// </summary>
    private bool TryTerminalArms(
        IReadOnlyList<int> targets,
        ImmutableHashSet<int> allowed,
        LoopContext? loop,
        IDictionary<int, StructuredStatement.Block> bodies)
    {
        // 这里不剥共享出口：各 case 自己的 return 块只有一条前驱，剥掉臂就空了。
        // 真正共享的尾巴会让两臂区域相交，下面的判据会挡住。两臂只共用照抄得了的小块时不算相交：
        // 循环里的 switch，几条臂共用一句 `pos++; continue;` 的薄跳板或同一句 return（尾部合并），后到的那条臂抄一份。
        // 臂的区域不含所在循环的转移落点（环头、continue 落点、出口）：走到那里是 continue / break，不是臂的一部分。
        // switch 就在 `while (true)` 的环头上时 allowed 里还有环头，不排除的话每条臂都绕回环头、圈进整个循环。
        if (loop is not null)
        {
            allowed = allowed.Except(LoopTransferTargets(loop));
        }

        var regions = new Dictionary<int, ImmutableHashSet<int>>();
        foreach (var target in targets)
        {
            var region = ReachArm(target, allowed);
            if (region.IsEmpty
                || regions.Values.Any(other => other.Intersect(region).Any(shared => !IsCopiedWhenRevisited(shared, loop))))
            {
                if (TraceStructure)
                {
                    Console.Error.WriteLine(
                        $"[structure switch] 自行收尾的臂 B{target} 与别的臂相交："
                        + string.Join(",", regions.Values.SelectMany(other => other.Intersect(region)).Distinct().Order().Select(id => $"B{id}{(IsCopiedWhenRevisited(id, loop) ? "(可抄)" : "")}")));
                }

                return false;
            }

            regions[target] = region;
        }

        foreach (var target in targets)
        {
            if (!TrySequence(
                    target,
                    null,
                    regions[target],
                    loop,
                    null,
                    out var arm,
                    out _))
            {
                return false;
            }

            bodies[target] = arm;
        }

        return true;
    }

    /// <summary>
    /// 没有 stop 的段第二次走到这一块时会照抄一份（见 <see cref="TrySequenceCore"/> 里已发出的块那一支）：
    /// 抄写预算之内的 return / throw 出口块，或去向是所在循环转移的薄跳板。
    /// </summary>
    private bool IsCopiedWhenRevisited(int id, LoopContext? loop) =>
        IsTerminalExit(id) && MayCopyExit(id) && !EscapesInnermostTry([id])
        || loop is not null && ThinLoopTransfer(id, loop) is not null;

    /// <summary>
    /// switch 的收尾处：所有出口的公共后支配点。死后支配点被提前 return 拖到函数出口
    /// 时，退回外层续流——和 if 的处理一致。
    /// </summary>
    private int? FindSwitchJoin(
        IReadOnlyList<int> targets,
        int? outerStop,
        ImmutableHashSet<int> allowed,
        int dominator,
        IReadOnlyList<int> allTargets)
    {
        int? join = null;
        foreach (var target in targets)
        {
            join = join is null
                ? target
                : _analysis.NearestCommonPostDominator(join.Value, target);
            if (join is null)
            {
                break;
            }
        }

        // 共享的 return/throw 也可以当汇合点——`switch` 各 case 做完事一起落到方法
        // 尾部那个 return 是最常见的形状。但这会让各臂被归约到那个 return 为止，
        // 臂内受保护块的异常边有可能没人表达、catch 整段静默消失。所以
        // <see cref="TrySwitch"/> 在组装前会核对臂内异常边是否都已表达，
        // 没表达就退回显式控制流。
        if (join is { } found
            && (allowed.Contains(found) || found == outerStop))
        {
            return found;
        }

        // 臂里的提前 return 把死后支配点拖到函数出口。与 if 的 FindWeakJoin 同理：所有目标
        // （含 default）都能走到、且受 switch（或它的守卫）支配的最近一块，才是源码里 switch
        // 结束的地方。
        if (FindSwitchWeakJoin(allTargets, allowed, dominator) is { } weak
            && (join is null || IsTerminalExit(join.Value) || !allowed.Contains(join.Value)))
        {
            return weak;
        }

        // 死后支配点被各臂的 return 拖到了函数出口。外层续流两侧都能到达时，
        // 那才是这条 switch 的收尾处；否则就是各臂自终结，没有汇合点。
        if (outerStop is { } stop
            && !IsExitLike(stop)
            && targets.All(target => target == stop || CanReach(target, stop, allowed)))
        {
            return stop;
        }

        // 外层两出口把某一 case 定成收尾（循环 miss 和该 case 共享的中途块）。
        // 其它 case 走不到那里，NCD 又在 allowed 外。若这里返回 null，
        // TryTerminalArms 会按「各臂自终结」把那一块吃掉，外层再走进去就抢块。
        // 用外层收尾当 join：命中的 case 发空体，其余臂走不到就改成 goto。
        if (outerStop is { } sharedStop && targets.Any(target => target == sharedStop))
        {
            return sharedStop;
        }

        // 有的 case 自己 return / throw（源码里的 `case B: return x;`），其余各臂才在后面汇合：全体目标的后支配点
        // 落到方法出口，弱汇合又要求每个目标都走得到，两样都落空，整张表只能写成一串 goto。
        // 走得到汇合的那几臂按它收，自终结的臂（无环、叶子都是 return / throw 的封闭段）原样收尾。
        return FindPartialSwitchJoin(allTargets, allowed, dominator);
    }

    private int? FindPartialSwitchJoin(
        IReadOnlyList<int> targets,
        ImmutableHashSet<int> allowed,
        int dominator)
    {
        var distinct = targets.Distinct().ToArray();
        if (distinct.Length < 3)
        {
            return null;
        }

        var tables = distinct.ToDictionary(target => target, target => Distances(target, allowed));
        var best = tables.Values
            .SelectMany(table => table.Keys)
            .Distinct()
            .Where(candidate => candidate != dominator
                && !_visited.Contains(candidate)
                && IsDominatedBy(candidate, dominator))
            .Select(candidate => (
                Candidate: candidate,
                Reaching: distinct.Where(target => tables[target].ContainsKey(candidate)).ToArray()))
            .Where(item => item.Reaching.Length >= 2
                && distinct.Except(item.Reaching).All(target =>
                    TryCollectTerminatingRegion(target, out var region) && !region.Contains(item.Candidate)))
            .OrderBy(item => IsExitLike(item.Candidate) ? 1 : 0)
            .ThenByDescending(item => item.Reaching.Length)
            .ThenBy(item => item.Reaching.Max(target => tables[target][item.Candidate]))
            .ThenBy(item => item.Reaching.Sum(target => tables[target][item.Candidate]))
            .ThenBy(item => item.Candidate)
            .FirstOrDefault();
        return best.Reaching is null ? null : best.Candidate;
    }

    /// <summary>
    /// 每个目标都能在区域内走到、受 <paramref name="dominator"/> 支配、离各目标都最近的块。
    /// 目标自己也可以是汇合（空 case 直接落到 switch 之后）。
    /// </summary>
    private int? FindSwitchWeakJoin(
        IReadOnlyList<int> targets,
        ImmutableHashSet<int> allowed,
        int dominator)
    {
        if (targets.Count == 0)
        {
            return null;
        }

        var distances = targets
            .Distinct()
            .Select(target => Distances(target, allowed))
            .ToArray();
        IEnumerable<int> candidates = distances[0].Keys;
        foreach (var table in distances.Skip(1))
        {
            candidates = candidates.Intersect(table.Keys);
        }

        return candidates
            .Where(candidate =>
                candidate != dominator
                && !_visited.Contains(candidate)
                && IsDominatedBy(candidate, dominator))
            .OrderBy(candidate => IsExitLike(candidate) ? 1 : 0)
            .ThenBy(candidate => distances.Max(table => table[candidate]))
            .ThenBy(candidate => distances.Sum(table => table[candidate]))
            .ThenBy(candidate => candidate)
            .Select(candidate => (int?)candidate)
            .FirstOrDefault();
    }

    private static StructuredStatement.Switch BuildSwitch(
        SwitchStructure jumpTable,
        int? join,
        IReadOnlyDictionary<int, StructuredStatement.Block> bodies,
        IReadOnlySet<int> sharedTail)
    {
        var empty = StructuredStatementFactory.Block([]);
        var cases = ImmutableArray.CreateBuilder<StructuredStatement.SwitchCase>();
        var defaultAttached = false;
        foreach (var (target, items) in StructuredStatementFactory.GroupCasesByTarget(
            jumpTable.Cases))
        {
            var evidence = jumpTable.Evidence;
            var matches = ImmutableArray.CreateBuilder<SemanticExpression>(items.Count);
            foreach (var item in items)
            {
                evidence = evidence.Union(item.Evidence).Union(item.Match.Evidence);
                matches.Add(item.Match);
            }

            var onSharedTail = target == join || sharedTail.Contains(target) && !bodies.ContainsKey(target);
            var includesDefault = jumpTable.DefaultBlock == target && !onSharedTail;
            defaultAttached |= includesDefault;
            StructuredStatement.Block body;
            if (onSharedTail)
            {
                body = StructuredStatementFactory.Block(
                    [new StructuredStatement.Break(jumpTable.Evidence)]);
            }
            else if (bodies.TryGetValue(target, out var found))
            {
                body = Terminated(found, jumpTable.Evidence);
            }
            else
            {
                body = empty;
            }

            cases.Add(new StructuredStatement.SwitchCase(
                matches.ToImmutable(),
                body,
                evidence,
                includesDefault));
        }

        var defaultBody = defaultAttached
            || jumpTable.DefaultBlock == join
            || sharedTail.Contains(jumpTable.DefaultBlock) && !bodies.ContainsKey(jumpTable.DefaultBlock)
            ? empty
            : Terminated(
                bodies.GetValueOrDefault(jumpTable.DefaultBlock, empty),
                jumpTable.Evidence);
        return new StructuredStatement.Switch(
            jumpTable.Selector,
            cases.ToImmutable(),
            defaultBody,
            jumpTable.Evidence);
    }

    /// <summary>
    /// C# 不许非空 case 往下贯穿，每个分支都得以跳转语句收尾。归约出来的臂末尾
    /// 若不是 return/throw/goto/break/continue，就补一条 <c>break</c>——臂本来
    /// 就是归约到 switch 的汇合点为止，落出去正是 break 的语义。
    /// </summary>
    private static StructuredStatement.Block Terminated(
        StructuredStatement.Block body,
        EvidenceSet evidence)
    {
        if (body.Statements.IsEmpty || StructuredContinuation.EndsWithTransfer(body))
        {
            return body;
        }

        return StructuredStatementFactory.Block(
            [.. body.Statements, new StructuredStatement.Break(evidence)]);
    }

    private bool TryArm(
        int start,
        int stop,
        ImmutableHashSet<int> allowed,
        LoopContext? loop,
        out StructuredStatement.Block block) =>
        TryArm(start, stop, allowed, loop, out block, out _);

    private bool TryArm(
        int start,
        int stop,
        ImmutableHashSet<int> allowed,
        LoopContext? loop,
        out StructuredStatement.Block block,
        out bool sequenceFailed)
    {
        sequenceFailed = false;
        if (start == stop)
        {
            block = StructuredStatementFactory.Block([]);
            return true;
        }

        var success = TrySequence(
                start,
                stop,
                allowed,
                loop,
                null,
                out block,
                out var reached);
        if (!success)
        {
            sequenceFailed = true;
            return false;
        }

        if (!reached)
        {
            // 切边把这条臂的汇合边改成了显式 goto（或臂本身以 return/throw 收尾）：
            // 臂不直落就是合法终止，汇合块由另一臂或 goto 的 label 承载。
            if (!FallsThrough(block))
            {
                return true;
            }

            NoteFailure($"从 B{start} 开始的分支在到达汇合块 B{stop} 前终止。");
        }

        return reached;
    }

    /// <summary>
    /// Ghidra <c>ruleBlockIfNoExit</c> 的等价规则：一条分支进入的区域自己就把控制流吃掉了
    /// （里面没有任何一条边离开该区域），另一条分支就是这个 if 之后的续流。
    ///
    /// 在不做块折叠的区域归约里，"clause 单入单出" 要换成两条可证条件：
    /// 该区域对后继封闭（不会绕回续流），且只能经这条分支边进入（区域内每个块的前驱
    /// 都在区域内或就是分支块本身）。少了后者就会把别处也要走的块吞掉。
    /// </summary>
    /// <summary>
    /// 两臂各自 <c>continue</c> 回循环头的分支。源码里是
    /// <c>if (c) { …; continue; } else { …; continue; }</c>，或者更常见的
    /// <c>if (bad) continue;</c> 后面接着一段——il2cpp 的循环体里每次边界检查、空检查失败
    /// 都走这个形状，一个循环里能有好几处。
    ///
    /// 循环头按定义不在子区域的 <paramref name="allowed"/> 里（它是区域边界），所以后支配
    /// 汇合点落在它身上时，「汇合点不在当前区域」那条判据会把整个分支判死，连带循环退回
    /// goto。可这里根本不需要在区域内汇合：两臂各自跳回头，<c>TryLoopTransfer</c> 会把那条
    /// 边收成 <c>continue</c>。
    ///
    /// 跟 <see cref="TryNoExitClause"/> 是一对：那条管两臂各自 <c>return</c>/<c>throw</c>
    /// 收尾，这条管各自 <c>continue</c> 收尾。判据只看 CFG 与循环上下文，与 Unity 版本、
    /// metadata 版本无关。
    /// </summary>
    private bool TryContinueClause(
        SemanticStatement.ConditionalBranch branch,
        StructuredControlFlowEdge trueEdge,
        StructuredControlFlowEdge falseEdge,
        int header,
        ImmutableHashSet<int> allowed,
        LoopContext? loop,
        ICollection<StructuredStatement> statements,
        out int? next)
    {
        next = null;
        // 两臂都归约成了才打覆盖标记：RestoreState 能撤 _visited/_absorbed，但撤不了边覆盖，
        // 提前打上的话这次没成的尝试会让别处误以为那两条边已经表达过了。
        // 把覆盖接进 RestoreState 试过：单元测试全绿，但 game_4 从 145 涨到 495——
        // AesFileDecryption / GameLevelMgr 的成功路径在吃失败尝试留下的覆盖
        //（CanAbsorbCopiedExit）。不能整份撤回。
        var before = SnapshotState();
        if (TryArm(trueEdge.Target, header, allowed, loop, out var thenBody)
            && TryArm(falseEdge.Target, header, allowed, loop, out var elseBody))
        {
            _coverage.Cover(trueEdge);
            _coverage.Cover(falseEdge);
            statements.Add(new StructuredStatement.If(
                branch.Condition,
                thenBody,
                elseBody,
                branch.Evidence));
            return true;
        }

        RestoreState(before);
        return false;
    }

    private bool TryNoExitClause(
        SemanticStatement.ConditionalBranch branch,
        StructuredControlFlowEdge trueEdge,
        StructuredControlFlowEdge falseEdge,
        ImmutableHashSet<int> allowed,
        LoopContext? loop,
        ICollection<StructuredStatement> statements,
        out int? next,
        int? skipAllContinuation = null,
        int? skipExclusiveContinuation = null)
    {
        next = null;
        foreach (var takeTrue in new[] { true, false })
        {
            var clauseEdge = takeTrue ? trueEdge : falseEdge;
            var continuationEdge = takeTrue ? falseEdge : trueEdge;
            if (continuationEdge.Target == skipAllContinuation)
            {
                continue;
            }

            if (clauseEdge.Target != continuationEdge.Target
                && TryEmitSharedExit(clauseEdge.Target, out var exitBody))
            {
                // 检查边跳进共享 return/throw，或跳进通向它的空跳板。
                // 不能把那块圈进区域（会标成已消费），只把尾块上的语句抄进这个 if。
                _coverage.Cover(trueEdge);
                _coverage.Cover(falseEdge);
                statements.Add(new StructuredStatement.If(
                    takeTrue
                        ? branch.Condition
                        : StructuredStatementFactory.Negate(branch.Condition),
                    exitBody,
                    null,
                    branch.Evidence));
                next = continuationEdge.Target;
                return true;
            }

            if (continuationEdge.Target == skipExclusiveContinuation
                || !TryClosedExclusiveRegion(
                    clauseEdge.Source,
                    clauseEdge.Target,
                    continuationEdge.Target,
                    allowed,
                    out var region))
            {
                continue;
            }

            if (!TrySequence(
                    clauseEdge.Target,
                    null,
                    region,
                    loop,
                    null,
                    out var clause,
                    out _))
            {
                return false;
            }

            _coverage.Cover(trueEdge);
            _coverage.Cover(falseEdge);
            statements.Add(new StructuredStatement.If(
                takeTrue
                    ? branch.Condition
                    : StructuredStatementFactory.Negate(branch.Condition),
                clause,
                null,
                branch.Evidence));
            next = continuationEdge.Target;
            return true;
        }

        return false;
    }

    private bool TryClosedExclusiveRegion(
        int source,
        int start,
        int continuation,
        ImmutableHashSet<int> allowed,
        out ImmutableHashSet<int> region)
    {
        region = [];
        if (start == continuation
            || start == source
            || !allowed.Contains(start)
            || _visited.Contains(start))
        {
            return false;
        }

        var members = new HashSet<int>();
        var pending = new Queue<int>();
        pending.Enqueue(start);
        while (pending.TryDequeue(out var current))
        {
            if (!members.Add(current))
            {
                continue;
            }

            if (current == source
                || current == continuation
                || !allowed.Contains(current)
                || _visited.Contains(current))
            {
                return false;
            }

            // 异常边也走，与 ReachArm 同规：受保护块的落地点属于同一段区域——源码里
            // catch 就写在 try 旁边。只走普通边的话落地点进不来，区域里的 try/catch 就
            // 没有处理器可归约，那条异常边留成覆盖缺口，整份退回 goto。
            //
            // 独占性不受影响：落地点只经异常边进入，除了这段区域没人走得到；几个落地点
            // 共用的那个真处理器，前驱也全在区域内。
            foreach (var edge in _graph.Nodes[current].Successors)
            {
                // 共享 return/throw 尾块有许多前驱，圈进去会让"独占区域"直接失败。
                // 它是子句的出口，不是成员；发射时按越出区域的 return/throw 写。
                //
                // 但这条只对正常控制流上的块成立。几个落地点汇聚到的那个真处理器也是
                // 「多前驱 + return 收尾」，长得一样，可它是 catch 体本身——排在区域外
                // try 就没处理器可归约了。普通可达集合里没有它，正好用来区分。
                if (edge.Target != start
                    && _graph.Reachable.Contains(edge.Target)
                    && (IsSharedReturnClause(edge.Target)
                        || IsSharedTerminatingTail(edge.Target)))
                {
                    continue;
                }

                pending.Enqueue(edge.Target);
            }
        }

        foreach (var member in members)
        {
            foreach (var edge in _graph.Nodes[member].Predecessors)
            {
                if (edge.Source == source || members.Contains(edge.Source))
                {
                    continue;
                }

                // 只经异常边到达的前驱是其他落地点跳进同一 catch 体，不是第二入口。
                // 认成「不独占」会让 catch 里的 if 两臂永远收不成无出口子句。
                if (!_graph.Reachable.Contains(edge.Source))
                {
                    continue;
                }

                return false;
            }
        }

        region = members.ToImmutableHashSet();
        return true;
    }

    /// <summary>
    /// 「无出口子句」被否掉时给出一个能指认形状的原因：多数情况是子句区域把控制流绕回了
    /// 后续块（比如接口派发快路径里，慢路径结束后又跳回快路径出口继续），而不是真的封闭。
    /// </summary>
    private string DescribeNoExitFailure(
        int source,
        int trueTarget,
        int falseTarget,
        ImmutableHashSet<int> allowed)
    {
        foreach (var candidate in new[] { trueTarget, falseTarget })
        {
            if (candidate == source || candidate == trueTarget && falseTarget == trueTarget)
            {
                continue;
            }

            var other = candidate == trueTarget ? falseTarget : trueTarget;
            if (allowed.Contains(candidate) && CanReach(candidate, other, allowed))
            {
                return $"子句 B{candidate} 会绕回到续流 B{other}（非封闭区域）";
            }
        }

        return "子句区域不封闭或不止一个入口";
    }

    private int? FindWeakJoin(
        int source,
        int left,
        int right,
        ImmutableHashSet<int> allowed,
        int? outerStop = null)
    {
        var leftDistances = Distances(left, allowed);
        var rightDistances = Distances(right, allowed);
        var exceptionJoin = ImmediateExceptionSideJoin(
            source,
            left,
            right,
            leftDistances,
            rightDistances);
        var ordered = leftDistances.Keys
            .Intersect(rightDistances.Keys)
            .Where(candidate =>
                candidate != source
                && !_visited.Contains(candidate)
                && (IsDominatedBy(candidate, source)
                    || candidate == exceptionJoin))
            .OrderBy(candidate => IsExitLike(candidate) ? 1 : 0)
            .ThenBy(candidate => Math.Max(
                leftDistances[candidate],
                rightDistances[candidate]))
            .ThenBy(candidate =>
                leftDistances[candidate] + rightDistances[candidate])
            .ThenBy(candidate => candidate)
            .ToList();
        // 最近的那块若有路绕得过去（只是几条臂共用的中途块），记下来：外层续流两臂都走得到时由续流当汇合点。
        _weakJoinCovers = ordered.Count == 0 || CoversArms(ordered[0], left, right, allowed, outerStop);
        return ordered.Count == 0 ? null : ordered[0];
    }

    /// <summary>上一次 <see cref="FindWeakJoin"/> 给出的弱汇合是不是两臂都绕不过去的那块。</summary>
    private bool _weakJoinCovers;

    /// <summary>
    /// 从两臂出发、不经 <paramref name="candidate"/> 的正向路径（不走回边）碰不到它后面的块：
    /// 每条路要么经过它，要么自己收尾（return / throw / 离开区域）。
    /// </summary>
    private bool CoversArms(int candidate, int left, int right, ImmutableHashSet<int> allowed, int? outerStop)
    {
        bool Inside(int id) => allowed.Contains(id) || id == outerStop;
        var beyond = new HashSet<int>();
        var pending = new Stack<int>();
        foreach (var next in ForwardSuccessors(candidate).Where(Inside))
        {
            pending.Push(next);
        }

        while (pending.TryPop(out var id))
        {
            _effort++;
            if (id == candidate || !beyond.Add(id))
            {
                continue;
            }

            foreach (var next in ForwardSuccessors(id).Where(Inside))
            {
                pending.Push(next);
            }
        }

        if (beyond.Count == 0)
        {
            return true;
        }

        var seen = new HashSet<int>();
        pending.Push(left);
        pending.Push(right);
        while (pending.TryPop(out var id))
        {
            _effort++;
            if (id == candidate || !seen.Add(id) || !Inside(id))
            {
                continue;
            }

            if (beyond.Contains(id))
            {
                return false;
            }

            foreach (var next in ForwardSuccessors(id))
            {
                pending.Push(next);
            }
        }

        return true;
    }

    /// <summary>普通后继里不是回边（指向自己支配者）的那些。</summary>
    private IEnumerable<int> ForwardSuccessors(int id) =>
        _graph.Nodes[id].NormalSuccessors
            .Select(edge => edge.Target)
            .Where(target => !(_analysis.Dominators.TryGetValue(id, out var dominating) && dominating.Contains(target)));

    private bool IsDominatedBy(int candidate, int source) =>
        _analysis.Dominators.TryGetValue(candidate, out var dominators)
        && dominators.Contains(source);

    /// <summary>
    /// 嵌套 <c>using</c> / <c>finally</c>：<c>end_catch</c> 的 landing
    /// 也会走进同一段 <c>if (obj != null) Dispose()</c>。选择子或
    /// 正常路径上的 null 检查因此不支配汇合点——catch 同样汇到 return。
    /// 不能改成「两臂都能到达的任意块」——多层选择子会误认到更外层
    /// 的续流。只认两臂独占前缀沿普通边共同走出去的那一块。
    /// 2020.3–6000.3 都是 <c>catch (Il2CppExceptionWrapper&amp;)</c>，clang
    /// 给 finally 里的 Dispose 再登记调用点，形状与版本无关。
    /// </summary>
    private int? ImmediateExceptionSideJoin(
        int source,
        int left,
        int right,
        Dictionary<int, int> leftDistances,
        Dictionary<int, int> rightDistances)
    {
        var leftExclusive = leftDistances.Keys
            .Except(rightDistances.Keys)
            .Append(left)
            .ToImmutableHashSet();
        var rightExclusive = rightDistances.Keys
            .Except(leftDistances.Keys)
            .Append(right)
            .ToImmutableHashSet();
        var common = NormalExitsOf(leftExclusive)
            .Intersect(NormalExitsOf(rightExclusive))
            .Where(id => id != source && !_visited.Contains(id))
            .ToArray();
        if (common.Length != 1)
        {
            return null;
        }

        var candidate = common[0];
        if (!_graph.Nodes.TryGetValue(candidate, out var node))
        {
            return null;
        }

        var fromArms = leftExclusive.Union(rightExclusive).Add(source);
        return node.Predecessors.All(edge =>
            edge.Kind == StructuredEdgeKind.Exception
            || fromArms.Contains(edge.Source)
            || !_graph.Reachable.Contains(edge.Source))
            ? candidate
            : null;
    }

    private HashSet<int> NormalExitsOf(ImmutableHashSet<int> region)
    {
        _effort += region.Count;
        var exits = new HashSet<int>();
        foreach (var id in region)
        {
            if (!_graph.Nodes.TryGetValue(id, out var node))
            {
                continue;
            }

            foreach (var target in node.NormalSuccessors.Select(edge => edge.Target))
            {
                if (!region.Contains(target))
                {
                    exits.Add(target);
                }
            }
        }

        return exits;
    }

    /// <summary>
    /// 这个块本身就是 return/throw。il2cpp 把方法里所有提前退出都跳到同一块，
    /// 复制它会把干净的 if/else 拆碎，所以尾巴去重故意不碰它；归约时把它当成
    /// 出口而不是区域成员。
    /// </summary>
    private bool IsTerminalExit(int id) =>
        _graph.Nodes.TryGetValue(id, out var node)
        && StructuredStatementFactory.Terminator(node.Block)
            is SemanticStatement.Return or SemanticStatement.Throw;

    /// <summary>块里只有一条不带值的 <c>return</c>。</summary>
    private bool IsBareVoidReturn(int id) =>
        _graph.Nodes.TryGetValue(id, out var node)
        && node.Block.Statements is [SemanticStatement.Return { Value: null }];

    private bool IsSharedTerminalExit(int id) =>
        IsTerminalExit(id) && _graph.Nodes[id].Predecessors.Length > 1 && WithinCopyBudget([id]);

    /// <summary>
    /// 空跳板或块本身就是 return/throw。用于决定要不要先走无出口子句。
    /// </summary>
    private bool IsReturnClause(int id)
    {
        if (IsTerminalExit(id))
        {
            return true;
        }

        return TryReturnTrampoline(id, out _);
    }

    private bool IsExitLike(int id) =>
        IsTerminalExit(id) || TryReturnTrampoline(id, out _);

    private bool IsEarlyReturnAgainst(
        int trueTarget,
        int falseTarget,
        int continuation,
        ImmutableHashSet<int> allowed) =>
        IsReturnClause(trueTarget)
        && CanReach(falseTarget, continuation, allowed)
        && !CanReach(trueTarget, continuation, allowed)
        || IsReturnClause(falseTarget)
        && CanReach(trueTarget, continuation, allowed)
        && !CanReach(falseTarget, continuation, allowed);

    private bool IsSharedReturnClause(int id) =>
        IsSharedTerminalExit(id)
        || TryReturnTrampoline(id, out var exit) && _graph.Nodes[id].Predecessors.Length > 1 && WithinCopyBudget([exit]);

    private bool TryReturnTrampoline(int id, out int exit)
    {
        exit = 0;
        if (!_graph.Nodes.TryGetValue(id, out var node)
            || node.NormalSuccessors.Length != 1
            || !IsTerminalExit(node.NormalSuccessors[0].Target)
            || !StructuredStatementFactory.Payload(node).IsDefaultOrEmpty)
        {
            return false;
        }

        exit = node.NormalSuccessors[0].Target;
        return true;
    }

    /// <summary>
    /// 把共享尾块（或通向它的空跳板）上的 return/throw 抄进当前子句。
    /// 跳板和真正的出口块都记成已消费；主路径若还要走到同一块，仍可再 visit。
    /// </summary>
    /// <summary>
    /// 正在归约某个 try 的体时，这几块抄进体里会有不归最内层那个 catch 管的调用 / throw（见 <see cref="ThrowsPastHandler"/>）。
    /// 那样的收尾在源码里在 try 外：抄进来，它抛的异常就会被这个 catch 接住（PopulateList 的 `OnDeserialized(…); return list;`）。
    /// 不抄，那条边留给循环转移（break / goto）或别的写法。
    /// </summary>
    private bool ReentersActiveTry(int id)
    {
        if (_inFlightGuardedEntries.Any(pair => pair.Entry == id))
        {
            return true;
        }

        if (!_graph.Nodes.TryGetValue(id, out var node))
        {
            return false;
        }

        foreach (var active in _inFlightCatchTries)
        {
            if (!active.Region.Contains(id))
            {
                continue;
            }

            if (id == active.Entry)
            {
                return true;
            }

            if (ExceptionEdgesOf(node).Any(guard => FoldHandler(guard.Target) == active.Handler)
                && (!IsTerminalExit(id) || BlockMayThrow(node)))
            {
                return true;
            }
        }

        return false;
    }

    private static bool BlockMayThrow(ControlFlowNode node)
    {
        foreach (var item in StructuredStatementFactory.Payload(node))
        {
            if (item is not StructuredStatement.Semantic { Statement: var statement })
            {
                continue;
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef },
                    Value: var assigned
                }
                && IsThinPureExpression(assigned))
            {
                continue;
            }

            if (statement is SemanticStatement.Return { Value: var returned }
                && (returned is null || IsThinPureExpression(returned)))
            {
                continue;
            }

            return true;
        }

        return false;
    }

    private bool RegionReentersActiveTry(IEnumerable<int> blocks) =>
        blocks.Any(ReentersActiveTry);

    private static bool ContainsLabel(StructuredStatement statement, string labelName) =>
        statement is StructuredStatement.Label label && string.Equals(label.Name, labelName, StringComparison.Ordinal)
        || StructuredBlocks.Children(statement).Any(child => child.Statements.Any(item => ContainsLabel(item, labelName)));

    private bool CanHandlerSilentlyJoin(int shared, int? continuation, ImmutableHashSet<int> region)
    {
        if (ReentersActiveTry(shared) || !_graph.Nodes.TryGetValue(shared, out _))
        {
            return false;
        }

        if (continuation is not { } join)
        {
            return _sequenceDepth == 1
                && IsBareVoidReturn(shared)
                && !HasExceptionEdge(_graph.Nodes[shared]);
        }

        var seen = new HashSet<int>();
        var pending = new Queue<int>();
        pending.Enqueue(shared);
        while (pending.TryDequeue(out var current))
        {
            if (current == join)
            {
                continue;
            }

            if (!seen.Add(current)
                || !region.Contains(current)
                || ReentersActiveTry(current)
                || !_graph.Nodes.TryGetValue(current, out var node)
                || HasExceptionEdge(node))
            {
                return false;
            }

            foreach (var item in StructuredStatementFactory.Payload(node))
            {
                if (!StructuredContinuation.IsInvisible(item))
                {
                    return false;
                }
            }

            if (node.NormalSuccessors.Length == 0)
            {
                return false;
            }

            foreach (var edge in node.NormalSuccessors)
            {
                if (edge.Kind is not (StructuredEdgeKind.Direct or StructuredEdgeKind.True or StructuredEdgeKind.False))
                {
                    return false;
                }

                if (edge.Target != join && seen.Contains(edge.Target))
                {
                    return false;
                }

                pending.Enqueue(edge.Target);
            }
        }

        return !RegionHasCycle(seen);
    }

    private bool EscapesInnermostTry(IEnumerable<int> blocks) =>
        _handlerStack.Count > 0
        && blocks.Any(block => ThrowsPastHandler(block, _handlerStack[^1]));

    private bool TryEmitSharedExit(int target, ICollection<StructuredStatement> statements)
    {
        if (!TryEmitSharedExit(target, out var body))
        {
            return false;
        }

        foreach (var statement in body.Statements)
        {
            statements.Add(statement);
        }

        return true;
    }

    private bool TryEmitSharedExit(int target, out StructuredStatement.Block body)
    {
        body = StructuredStatementFactory.Block([]);
        if (IsSharedTerminalExit(target))
        {
            if (ReentersActiveTry(target) || EscapesInnermostTry([target]))
            {
                return false;
            }

            _absorbed.Add(target);
            body = StructuredStatementFactory.Block(
                StructuredStatementFactory.Payload(_graph.Nodes[target]));
            return true;
        }

        if (!TryReturnTrampoline(target, out var exit)
            || !MayCopyExit(exit)
            || RegionReentersActiveTry([target, exit])
            || EscapesInnermostTry([target, exit]))
        {
            return false;
        }

        _absorbed.Add(target);
        _coverage.Cover(_graph.Nodes[target].NormalSuccessors[0]);
        // 抄的是出口块的语句。空跳板折叠故意不吃「指向 return」的跳板，
        // 出口块因此永远没人走进去，必须一起记成已消费。
        _absorbed.Add(exit);
        body = StructuredStatementFactory.Block(
            StructuredStatementFactory.Payload(_graph.Nodes[exit]));
        return true;
    }

    /// <summary>
    /// 把独占或共享尾块上的 return/throw 抄进当前子句。
    /// 单前驱的尾块抄走之后不会再有人走进去，必须记成已消费，否则
    /// <c>TryBuild</c> 会把整份方法打回 goto。
    /// </summary>
    private bool TryEmitExit(int target, ICollection<StructuredStatement> statements)
    {
        if (!IsTerminalExit(target) || !MayCopyExit(target) || ReentersActiveTry(target) || EscapesInnermostTry([target]))
        {
            return false;
        }

        foreach (var statement in StructuredStatementFactory.Payload(_graph.Nodes[target]))
        {
            statements.Add(statement);
        }

        if (_graph.Nodes[target].Predecessors.Length <= 1
            || _graph.Nodes[target].Predecessors.All(edge =>
                _visited.Contains(edge.Source) || _absorbed.Contains(edge.Source)))
        {
            _absorbed.Add(target);
        }

        return true;
    }

    /// <summary>
    /// 编译器把若干 case / 提前 return 的「做事 + return」尾巴并到同一段。
    /// 它不是某个 if 的真汇合点（光秃 return 才是），圈进任一臂都会让两臂重叠，
    /// 整份方法只能摊成 goto。当出口抄进各自的 if。
    /// </summary>
    private const int MaximumExitRegionBlocks = 8;

    private const int MaximumExitRegionStatements = 24;

    // 两条前驱经常是真汇合：if/else 的汇合，或 Update 里两条守卫共享的 cancel。
    // 那种尾巴必须留在原处，ConditionMerge 才能收成 `if (a && b)`。
    // 三条及以上才是编译器把多个 case 并到同一段「做事 + return」。
    private bool IsSharedTerminatingTail(int id) =>
        _graph.Nodes.TryGetValue(id, out var node)
        && node.Predecessors.Length > 2
        && TryCollectTerminatingRegion(id, out var region)
        && region.Count > 1
        && WithinCopyBudget(region);

    private ImmutableHashSet<int> StripSharedExits(ImmutableHashSet<int> region)
    {
        var exits = new HashSet<int>();
        foreach (var id in region)
        {
            if (IsExitLike(id) && !IsExclusiveConditionalExit(id) && MayCopyExit(id))
            {
                exits.Add(id);
                continue;
            }

            if ((IsSharedTerminatingTail(id) || IsSharedReturnClause(id))
                && TryCollectTerminatingRegion(id, out var tail))
            {
                exits.UnionWith(tail);
            }
        }

        return region.Except(exits);
    }

    /// <summary>
    /// 嵌套 using 的 <c>if (exc == null) 继续 finally else 再抛</c>：再抛
    /// 是这个 if 的独占臂，常常是单块 throw。按共享出口剥掉之后，父层
    /// 选择子的 allowed 里没有它，内层 if 分派 <c>剥空</c>。
    ///
    /// 真正的共享 return 有多条普通前驱（多个 case 并到同一段）。
    /// 只有一个普通前驱、且那是二路条件、另一臂还要继续走时，这是臂，
    /// 不是共享尾巴。判据只看边，与 Unity / metadata 版本无关。
    /// </summary>
    private bool IsExclusiveConditionalExit(int id)
    {
        if (!_graph.Nodes.TryGetValue(id, out var node))
        {
            return false;
        }

        // 内层分派按臂单独剥离时，if 本身不在 {throw} 里。
        // 只认全局唯一普通前驱：再抛只有那一个 if 走进来。
        var predecessors = node.Predecessors
            .Where(edge => edge.Kind != StructuredEdgeKind.Exception)
            .Select(edge => edge.Source)
            .Distinct()
            .ToArray();
        if (predecessors.Length != 1
            || !_graph.Nodes.TryGetValue(predecessors[0], out var pred))
        {
            return false;
        }

        var arms = pred.NormalSuccessors
            .Select(edge => edge.Target)
            .Distinct()
            .ToArray();
        if (arms.Length != 2 || !arms.Contains(id))
        {
            return false;
        }

        var other = arms[0] == id ? arms[1] : arms[0];
        // 两臂都是 return/throw：那是 catch 匹配臂末尾的
        // `if (exc == null) return; else throw;`，应继续当共享出口剥掉，
        // 让外层选择子走无出口子句，landing 才不会 leftover。
        // 另一臂还要继续清理（跳进 finally / 下一层选择子）时，再抛才是
        // 必须留在区域内的独占臂。
        return !IsExitLike(other);
    }

    /// <summary>
    /// 共享 return 可以剥，但受 LSDA 保护的收尾块不行：它的落地点还在臂里，
    /// 剥掉之后 catch 里的 invoke 没有处理器，落地点变成 leftover。
    /// </summary>
    private ImmutableHashSet<int> StripSharedExitsKeepingGuards(ImmutableHashSet<int> region)
    {
        var stripped = StripSharedExits(region);
        foreach (var id in region.Except(stripped))
        {
            if (!_graph.Nodes.TryGetValue(id, out var node))
            {
                continue;
            }

            foreach (var guard in ExceptionEdgesOf(node))
            {
                var handler = FoldHandler(guard.Target);
                if (region.Contains(guard.Target) || region.Contains(handler))
                {
                    stripped = stripped.Add(id);
                    break;
                }
            }
        }

        return stripped;
    }

    /// <summary>
    /// Itanium LSDA 落地点按选择子分派：一臂是匹配的 catch，另一臂继续
    /// unwind，两臂常在同一段 cleanup 汇合。clang 给 catch 里的 invoke 再
    /// 登记调用点，落地点也跳进这段 cleanup。
    ///
    /// 普通 ReachArm 会把这段尾巴算进两臂，if 因重叠退回 goto。按「谁沿
    /// 普通边先走到」切开：只有异常边能到的那一侧不拥有这块，走进去时
    /// 再抄一份尾巴。判据看边和可达性，跟 Unity / metadata 版本无关——
    /// 2020.3–6000.3 都是 <c>catch (Il2CppExceptionWrapper&amp;)</c>。
    /// 只处理异常侧分派（源块本身普通不可达），不动普通 if/else。
    /// </summary>
    private bool TryPartitionCatchDispatchArms(
        int source,
        int trueStart,
        int falseStart,
        ImmutableHashSet<int> allowed,
        out ImmutableHashSet<int> trueRegion,
        out ImmutableHashSet<int> falseRegion)
    {
        trueRegion = [];
        falseRegion = [];
        if (_graph.Reachable.Contains(source))
        {
            return false;
        }

        var trueAll = ReachArm(trueStart, allowed);
        var falseAll = ReachArm(falseStart, allowed);
        if (trueAll.IsEmpty || falseAll.IsEmpty || !trueAll.Overlaps(falseAll))
        {
            return false;
        }

        var trueOwned = trueAll.Except(falseAll).ToHashSet();
        var falseOwned = falseAll.Except(trueAll).ToHashSet();
        var overlap = trueAll.Intersect(falseAll);
        foreach (var id in overlap)
        {
            var viaTrue = CanReach(trueStart, id, allowed);
            var viaFalse = CanReach(falseStart, id, allowed);
            if (viaTrue && !viaFalse)
            {
                trueOwned.Add(id);
            }
            else if (viaFalse && !viaTrue)
            {
                falseOwned.Add(id);
            }
        }

        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var id in overlap)
            {
                if (trueOwned.Contains(id) || falseOwned.Contains(id)
                    || !_graph.Nodes.TryGetValue(id, out var node))
                {
                    continue;
                }

                var fromTrue = node.Predecessors.Any(edge => trueOwned.Contains(edge.Source));
                var fromFalse = node.Predecessors.Any(edge => falseOwned.Contains(edge.Source));
                if (fromTrue == fromFalse)
                {
                    continue;
                }

                (fromTrue ? trueOwned : falseOwned).Add(id);
                changed = true;
            }
        }

        // 若一臂本身就是另一臂（经异常边或尾跳）共用的 unwind/cleanup 尾巴（如 `if (sel == k) { catchBody; } else { unwind; }`），
        // 该臂与对方重叠后差集为空；只要另一臂入口不落在它之内且它不含回边，由它拥有该共享尾巴、另一臂保留独占前缀，
        // 下游 `falseFirst` / `trueFirst` 已原生支持让独占臂按需复制共享终结尾巴。
        if (falseOwned.Count == 0
            && trueOwned.Count > 0
            && !falseAll.Contains(trueStart)
            && !CanReach(falseStart, trueStart, allowed))
        {
            falseOwned.UnionWith(falseAll);
            trueOwned.ExceptWith(falseOwned);
        }
        else if (trueOwned.Count == 0
            && falseOwned.Count > 0
            && !trueAll.Contains(falseStart)
            && !CanReach(trueStart, falseStart, allowed))
        {
            trueOwned.UnionWith(trueAll);
            falseOwned.ExceptWith(trueOwned);
        }

        var remainingOverlap = overlap.Except(trueOwned).Except(falseOwned).ToList();
        if (remainingOverlap.Count > 0
            && trueOwned.Count > 0
            && falseOwned.Count > 0
            && remainingOverlap.All(id => IsSharedExceptionCleanup(id) || IsCopyableTerminatingTail(id) || IsTerminalExit(id) || IsSharedReturnClause(id)))
        {
            falseOwned.UnionWith(remainingOverlap);
        }

        trueRegion = StripSharedExitsNonEmpty(trueOwned.ToImmutableHashSet());
        falseRegion = StripSharedExitsNonEmpty(falseOwned.ToImmutableHashSet());
        return !trueRegion.IsEmpty
            && !falseRegion.IsEmpty
            && !trueRegion.Overlaps(falseRegion);
    }

    private ImmutableHashSet<int> StripSharedExitsNonEmpty(ImmutableHashSet<int> region)
    {
        if (region.IsEmpty)
        {
            return region;
        }

        var stripped = StripSharedExitsKeepingGuards(region);
        return stripped.IsEmpty ? region : stripped;
    }

    /// <summary>
    /// 当多出口 <c>try</c> 因某条出口上存在 <c>throw</c> 侧边而缺少严格后支配汇合点时，
    /// 沿普通控制流寻找唯一最小汇合块 <c>join</c>：所有出口的每条非终结普通路径要么停在 <c>join</c>，
    /// 要么在 <c>allowed</c> 内以 return/throw、本 handler 或（catch 场景下的）循环转移结束。
    /// </summary>
    private int? TryFindNormalFlowJoin(
        IReadOnlyList<int> flowing,
        int handler,
        ImmutableHashSet<int> allowed,
        LoopContext? loop,
        HashSet<int> members)
    {
        var candidates = new HashSet<int>();
        foreach (var exit in flowing)
        {
            if (!members.Contains(exit) && exit != handler && FoldHandler(exit) != handler)
            {
                candidates.Add(exit);
            }

            if (_graph.Nodes.TryGetValue(exit, out var exitNode))
            {
                foreach (var edge in exitNode.NormalSuccessors)
                {
                    if (!members.Contains(edge.Target)
                        && edge.Target != handler
                        && FoldHandler(edge.Target) != handler
                        && (allowed.Contains(edge.Target)
                            || IsSharedTerminatingTail(edge.Target)
                            || (loop is not null && (edge.Target == loop.ContinueTarget || edge.Target == loop.Header))))
                    {
                        candidates.Add(edge.Target);
                    }
                }
            }
        }

        var valid = new List<int>();
        foreach (var candidate in candidates)
        {
            if (AllFlowingConvergeTo(flowing, candidate, handler, allowed, loop, members))
            {
                valid.Add(candidate);
            }
        }

        if (valid.Count == 1)
        {
            return valid[0];
        }

        if (valid.Count > 1)
        {
            // 若存在唯一的最近汇合点（所有其它合法候选皆可从它到达，而它不可从别的候选到达），选它。
            var minimal = valid.Where(c => valid.All(other => other == c || !CanReach(other, c, allowed))).ToList();
            if (minimal.Count == 1)
            {
                return minimal[0];
            }
        }

        return null;
    }

    private bool AllFlowingConvergeTo(
        IReadOnlyList<int> flowing,
        int join,
        int handler,
        ImmutableHashSet<int> allowed,
        LoopContext? loop,
        HashSet<int> members)
    {
        var catchHandler = IsCatchHandler(handler);
        foreach (var start in flowing)
        {
            if (start == join)
            {
                continue;
            }

            var visited = new HashSet<int>();
            var queue = new Queue<int>();
            queue.Enqueue(start);
            var reachedJoin = false;
            while (queue.Count > 0)
            {
                var current = queue.Dequeue();
                if (current == join)
                {
                    reachedJoin = true;
                    continue;
                }

                if (current == handler || FoldHandler(current) == handler)
                {
                    continue;
                }

                if (catchHandler && IsLoopExitTransfer(current, loop))
                {
                    continue;
                }

                if (members.Contains(current) || !allowed.Contains(current) || visited.Count > 64)
                {
                    return false;
                }

                if (!visited.Add(current))
                {
                    continue;
                }

                if (!_graph.Nodes.TryGetValue(current, out var node))
                {
                    return false;
                }

                if (node.NormalSuccessors.IsDefaultOrEmpty)
                {
                    // 正常终结（return / throw）不阻止汇合
                    continue;
                }

                foreach (var edge in node.NormalSuccessors)
                {
                    if (IsBackEdge(current, edge.Target))
                    {
                        return false;
                    }

                    queue.Enqueue(edge.Target);
                }
            }

            if (!reachedJoin)
            {
                return false;
            }
        }

        return true;
    }

    private bool TryCatchDispatchArms(
        SemanticStatement.ConditionalBranch branch,
        StructuredControlFlowEdge trueEdge,
        StructuredControlFlowEdge falseEdge,
        ImmutableHashSet<int> allowed,
        LoopContext? loop,
        ICollection<StructuredStatement> statements,
        out int? next)
    {
        next = null;
        var trueRegion = StripSharedExitsNonEmpty(ReachArm(trueEdge.Target, allowed));
        var falseRegion = StripSharedExitsNonEmpty(ReachArm(falseEdge.Target, allowed));
        if (trueRegion.IsEmpty || falseRegion.IsEmpty)
        {
            NoteFailure(
                $"B{trueEdge.Source} catch 分派臂剥空"
                + $"（true={trueRegion.Count} false={falseRegion.Count}）");
            return false;
        }

        if (trueRegion.Overlaps(falseRegion)
            && !TryPartitionCatchDispatchArms(
                trueEdge.Source,
                trueEdge.Target,
                falseEdge.Target,
                allowed,
                out trueRegion,
                out falseRegion))
        {
            NoteFailure(
                $"B{trueEdge.Source} catch 分派两臂重叠且无法切开"
                + $"（B{trueEdge.Target}/B{falseEdge.Target}）");
            return false;
        }

        var before = SnapshotState();
        if (trueRegion.Overlaps(falseRegion))
        {
            NoteFailure(
                $"B{trueEdge.Source} catch 分派臂归约失败"
                + $"（true={trueRegion.Count} false={falseRegion.Count}）");
            return false;
        }

        var shared = ReachArm(trueEdge.Target, allowed)
            .Intersect(ReachArm(falseEdge.Target, allowed));
        var falseOwnsShared = falseRegion.Overlaps(shared);
        var trueOwnsShared = trueRegion.Overlaps(shared);
        StructuredStatement.Block thenTerminal;
        StructuredStatement.Block elseTerminal;
        var falseFirst = falseOwnsShared && !trueOwnsShared;
        if (falseFirst
            ? !TrySequence(
                    falseEdge.Target,
                    null,
                    falseRegion,
                    loop,
                    null,
                    out elseTerminal,
                    out _)
                || !TrySequence(
                    trueEdge.Target,
                    null,
                    trueRegion,
                    loop,
                    null,
                    out thenTerminal,
                    out _)
            : !TrySequence(
                    trueEdge.Target,
                    null,
                    trueRegion,
                    loop,
                    null,
                    out thenTerminal,
                    out _)
                || !TrySequence(
                    falseEdge.Target,
                    null,
                    falseRegion,
                    loop,
                    null,
                    out elseTerminal,
                    out _))
        {
            NoteFailure(
                $"B{trueEdge.Source} catch 分派臂归约失败"
                + $"（true={trueRegion.Count} false={falseRegion.Count}）");
            RestoreState(before);
            return false;
        }

        _coverage.Cover(trueEdge);
        _coverage.Cover(falseEdge);
        statements.Add(new StructuredStatement.If(
            branch.Condition,
            thenTerminal,
            elseTerminal,
            branch.Evidence));
        return true;
    }

    /// <summary>
    /// 只经异常边到达、且有两条以上异常侧前驱的收尾段：catch 分派两臂
    /// 共享的 cleanup，或嵌套落地点并进另一臂的尾巴。
    /// </summary>
    private bool IsSharedExceptionCleanup(int id)
    {
        if (_graph.Reachable.Contains(id) || !_graph.Nodes.TryGetValue(id, out var node))
        {
            return false;
        }

        var exceptionSidePreds = node.Predecessors.Count(edge =>
            _graph.ReachableWithExceptions.Contains(edge.Source)
            && !_graph.Reachable.Contains(edge.Source));
        if (exceptionSidePreds < 2)
        {
            return false;
        }

        return IsTerminalExit(id)
            || IsSharedReturnClause(id)
            || TryCollectTerminatingRegion(id, out _);
    }

    /// <summary>
    /// catch 走进 using / finally 已经发出的 Dispose / return。
    /// 只在从异常侧出发的归约里认：正常路径上的二次访问仍是抢块。
    /// 块必须同时有正常前驱和异常侧前驱，并且是一小段自终结尾巴。
    /// </summary>
    private bool IsFinallySharedCleanup(int walkStart, int id)
    {
        if (_graph.Reachable.Contains(walkStart)
            || !_graph.Reachable.Contains(id)
            || !_graph.Nodes.TryGetValue(id, out var node)
            || node.Predecessors.All(edge => _graph.Reachable.Contains(edge.Source))
            || ReentersActiveTry(id))
        {
            return false;
        }

        if (TryCollectTerminatingRegion(id, out var tail))
        {
            return !RegionReentersActiveTry(tail);
        }

        return IsTerminalExit(id)
            || (IsSharedReturnClause(id) && (!TryReturnTrampoline(id, out var exit) || !ReentersActiveTry(exit)));
    }

    /// <summary>
    /// 从 <paramref name="start"/> 出发的一小段闭包：无环、叶子全是 return/throw。
    /// 这就是编译器合并出来的 case 尾巴，可以整段抄进 if。
    /// </summary>
    private bool TryCollectTerminatingRegion(int start, out HashSet<int> region)
    {
        region = [];
        if (!_graph.Nodes.ContainsKey(start))
        {
            return false;
        }

        var pending = new Stack<int>();
        pending.Push(start);
        var statements = 0;
        while (pending.TryPop(out var current))
        {
            if (!region.Add(current))
            {
                continue;
            }

            if (region.Count > MaximumExitRegionBlocks
                || !_graph.Nodes.TryGetValue(current, out var node))
            {
                return false;
            }

            statements += node.Block.Statements.Length;
            if (statements > MaximumExitRegionStatements)
            {
                return false;
            }

            var terminator = StructuredStatementFactory.Terminator(node.Block);
            if (terminator is SemanticStatement.IndirectBranch)
            {
                return false;
            }

            if (terminator is SemanticStatement.Return or SemanticStatement.Throw)
            {
                continue;
            }

            if (terminator is not SemanticStatement.Branch
                and not SemanticStatement.ConditionalBranch)
            {
                return false;
            }

            foreach (var target in node.NormalSuccessors.Select(edge => edge.Target))
            {
                if (target == start)
                {
                    return false;
                }

                pending.Push(target);
            }
        }

        if (region.Count == 0
            || RegionHasCycle(region)
            || !region.Any(IsTerminalExit))
        {
            return false;
        }

        var members = region;
        foreach (var id in members)
        {
            foreach (var edge in _graph.Nodes[id].NormalSuccessors)
            {
                if (!members.Contains(edge.Target))
                {
                    return false;
                }
            }
        }

        return true;
    }

    private void AbsorbExceptionCleanupHandlers(HashSet<int> region)
    {
        var pending = new Queue<int>();
        foreach (var id in region)
        {
            if (!_graph.Nodes.TryGetValue(id, out var node))
            {
                continue;
            }

            foreach (var edge in node.Successors)
            {
                if (edge.Kind == StructuredEdgeKind.Exception
                    && !_graph.Reachable.Contains(edge.Target))
                {
                    pending.Enqueue(edge.Target);
                }
            }
        }

        while (pending.TryDequeue(out var id))
        {
            if (region.Count >= MaximumExitRegionBlocks
                || !region.Add(id)
                || _graph.Reachable.Contains(id)
                || !_graph.Nodes.TryGetValue(id, out var node))
            {
                continue;
            }

            if (IsTerminalExit(id))
            {
                continue;
            }

            foreach (var edge in node.Successors)
            {
                if (!_graph.Reachable.Contains(edge.Target))
                {
                    pending.Enqueue(edge.Target);
                }
            }
        }
    }

    private bool RegionHasCycle(HashSet<int> region)
    {
        foreach (var id in region)
        {
            var seen = new HashSet<int>();
            var pending = new Queue<int>();
            foreach (var next in _graph.Nodes[id].NormalSuccessors
                         .Select(edge => edge.Target)
                         .Where(region.Contains))
            {
                pending.Enqueue(next);
            }

            while (pending.TryDequeue(out var current))
            {
                if (current == id)
                {
                    return true;
                }

                if (!seen.Add(current))
                {
                    continue;
                }

                foreach (var next in _graph.Nodes[current].NormalSuccessors
                             .Select(edge => edge.Target)
                             .Where(region.Contains))
                {
                    pending.Enqueue(next);
                }
            }
        }

        return false;
    }

    private bool TryEmitExitRegion(
        int target,
        LoopContext? loop,
        ICollection<StructuredStatement> statements)
    {
        // 区域里有 goto 的落点（切点 / 跳转标签）时不抄：标签只能发一次，抄出来的那份要么重复标签、要么让 goto 落空。
        if (_inFlightExitRegions.Contains(target)
            || ReentersActiveTry(target)
            || !TryCollectTerminatingRegion(target, out var region)
            || region.Count <= 1
            || !WithinCopyBudget(region)
            || region.Any(id => _cutTargets.Contains(id) || _jumpLabels.Contains(id))
            || RegionReentersActiveTry(region)
            || EscapesInnermostTry(region))
        {
            return false;
        }

        // 异常侧共享 cleanup 自己也受 LSDA 保护：抄尾巴时把只经异常边
        // 到达的 handler 一并带上，否则体内 try 报「处理器不在区域」。
        AbsorbExceptionCleanupHandlers(region);
        if (region.Count > MaximumExitRegionBlocks
            || RegionReentersActiveTry(region)
            || RegionHasCycle(region))
        {
            return false;
        }

        var allowed = region.ToImmutableHashSet();
        var before = SnapshotState();
        // 已经抄进别的臂（记成 absorbed）的尾巴再抄一份：照样从头走一遍，否则一进门就被当成「已到 stop」，
        // 这一份抄出来是空的。
        foreach (var id in region)
        {
            _visited.Remove(id);
            _absorbed.Remove(id);
        }

        _inFlightExitRegions.Add(target);
        bool sequenced;
        StructuredStatement.Block body;
        try
        {
            sequenced = TrySequence(
                target,
                null,
                allowed,
                loop,
                null,
                out body,
                out _);
        }
        finally
        {
            _inFlightExitRegions.Remove(target);
        }

        if (!sequenced)
        {
            RestoreState(before);
            return false;
        }

        var wasAlreadyEmitted = region.Any(id => before.Visited.Contains(id) || before.Absorbed.Contains(id));
        if (wasAlreadyEmitted)
        {
            body = RenameClonedExitLocals(body);
        }

        foreach (var id in region)
        {
            _absorbed.Add(id);
        }

        foreach (var statement in body.Statements)
        {
            statements.Add(statement);
        }

        return true;
    }

    private StructuredStatement.Block RenameClonedExitLocals(StructuredStatement.Block body)
    {
        var readBeforeWrite = new HashSet<int>();
        var definedBeforeRead = new HashSet<int>();
        CollectBlockLocalOrder(body, readBeforeWrite, definedBeforeRead);
        if (definedBeforeRead.Count == 0)
        {
            return body;
        }

        if (_nextClonedLocalId < 0)
        {
            var maxExisting = _graph.Nodes.Values
                .SelectMany(n => n.Block.Statements)
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>()
                .Select(l => l.Id)
                .DefaultIfEmpty(0)
                .Max();
            _nextClonedLocalId = Math.Max(maxExisting + 1, 10_000);
        }

        var map = new Dictionary<int, int>(definedBeforeRead.Count);
        foreach (var id in definedBeforeRead.Order())
        {
            if (id < SemanticLocalRenumbering.NestedBase)
            {
                map[id] = _nextClonedLocalId++;
            }
        }

        if (map.Count == 0)
        {
            return body;
        }

        return StructuredExpressionMap.Map(
            body,
            expr => expr is SemanticExpression.Local loc && map.TryGetValue(loc.Id, out var fresh)
                ? loc with { Id = fresh, PreferredName = loc.PreferredName is { } p ? $"{p}_c{fresh}" : null }
                : expr);
    }

    private static void CollectBlockLocalOrder(
        StructuredStatement stmt,
        HashSet<int> readFirst,
        HashSet<int> writeFirst)
    {
        switch (stmt)
        {
            case StructuredStatement.Block block:
                foreach (var item in block.Statements)
                {
                    CollectBlockLocalOrder(item, readFirst, writeFirst);
                }

                break;

            case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs } }:
                foreach (var r in SemanticExpressionWalk.All(rhs).OfType<SemanticExpression.Local>())
                {
                    if (!writeFirst.Contains(r.Id))
                    {
                        readFirst.Add(r.Id);
                    }
                }

                if (!readFirst.Contains(target.Id))
                {
                    writeFirst.Add(target.Id);
                }

                break;

            default:
                foreach (var r in StructuredExpressionWalk.All(stmt).OfType<SemanticExpression.Local>())
                {
                    if (!writeFirst.Contains(r.Id))
                    {
                        readFirst.Add(r.Id);
                    }
                }

                break;
        }
    }

    private HashSet<int> VirtualGuardedBlocks(int handler)
    {
        if (_virtualGuardsCache.TryGetValue(handler, out var cached))
        {
            return cached;
        }

        var handlerReach = ReachableFromHandler(handler);
        var handlers = HandlerBlocks();
        var guarded = new HashSet<int>();
        foreach (var node in _graph.Nodes.Values)
        {
            if (ExceptionEdgesOf(node).Any(e => FoldHandler(e.Target) == handler))
            {
                guarded.Add(node.Block.Id);
            }
        }

        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var node in _graph.Nodes.Values)
            {
                var id = node.Block.Id;
                if (guarded.Contains(id)
                    || id == handler
                    || FoldHandler(id) == handler
                    || handlers.Contains(id)
                    || handlerReach.Contains(id)
                    || HasExceptionEdge(node)
                    || BlockMayThrow(node)
                    || node.NormalSuccessors.Length == 0)
                {
                    continue;
                }

                if (node.NormalSuccessors.All(e => guarded.Contains(e.Target)))
                {
                    guarded.Add(id);
                    changed = true;
                }
            }
        }

        _virtualGuardsCache[handler] = guarded;
        return guarded;
    }

    private HashSet<int> ReachableFromHandler(int handler)
    {
        var seen = new HashSet<int>();
        var queue = new Queue<int>();
        queue.Enqueue(handler);
        while (queue.TryDequeue(out var cur))
        {
            if (!seen.Add(cur) || !_graph.Nodes.TryGetValue(cur, out var node))
            {
                continue;
            }

            foreach (var edge in node.NormalSuccessors)
            {
                queue.Enqueue(edge.Target);
            }
        }

        return seen;
    }

    private IEnumerable<int> ResolveSubEntriesBelowLandingPads(IReadOnlyList<int> sources, int handler)
    {
        var pads = LandingPads();
        var nonPadSources = sources
            .Where(s => s != handler && !pads.Contains(s) && _analysis.Dominators.ContainsKey(s))
            .ToList();
        if (nonPadSources.Count == 0)
        {
            yield break;
        }

        // 若两个受保护源共享至少一个严格位于所有支配落地点之下的非落地点支配者，则归为同一内层 try 子树。
        int DeepestPadDominatorDepth(int s)
        {
            var doms = _analysis.Dominators[s];
            var maxDepth = -1;
            foreach (var d in doms)
            {
                if (pads.Contains(d) && _analysis.Dominators.TryGetValue(d, out var padDoms) && padDoms.Count > maxDepth)
                {
                    maxDepth = padDoms.Count;
                }
            }

            return maxDepth;
        }

        var groups = new Dictionary<int, List<int>>();
        foreach (var s in nonPadSources)
        {
            var padDepth = DeepestPadDominatorDepth(s);
            var nonPadDomsBelowPad = _analysis.Dominators[s]
                .Where(d => !pads.Contains(d)
                    && d != handler
                    && _analysis.Dominators.TryGetValue(d, out var dDoms)
                    && dDoms.Count > padDepth)
                .OrderBy(d => _analysis.Dominators[d].Count)
                .ToList();

            var rootBelowPad = nonPadDomsBelowPad.Count > 0 ? nonPadDomsBelowPad[0] : s;
            if (!groups.TryGetValue(rootBelowPad, out var group))
            {
                group = [];
                groups[rootBelowPad] = group;
            }

            group.Add(s);
        }

        foreach (var (_, group) in groups.OrderBy(kv => kv.Key))
        {
            ImmutableHashSet<int>? subCommon = null;
            foreach (var s in group)
            {
                var doms = _analysis.Dominators[s];
                subCommon = subCommon is null ? doms : subCommon.Intersect(doms);
            }

            if (subCommon is null)
            {
                continue;
            }

            var padDepth = group.Max(DeepestPadDominatorDepth);
            var candidates = subCommon
                .Where(d => !pads.Contains(d)
                    && d != handler
                    && _analysis.Dominators.TryGetValue(d, out var dDoms)
                    && dDoms.Count > padDepth)
                .OrderByDescending(d => _analysis.Dominators[d].Count)
                .ToList();
            if (candidates.Count == 0)
            {
                continue;
            }

            var subEntry = LiftGuardedEntryAlongEmptyHops(candidates[0], handler, subCommon);
            if (subEntry != handler && !pads.Contains(subEntry))
            {
                yield return subEntry;
            }
        }
    }

    /// <summary>
    /// 尾块上的语句已经被某条 <c>if</c> 抄走过，且所有进来的边都记过账。
    /// 再要求走进这个块，只会把已经归约好的 if/return 链整份作废。
    /// </summary>
    private bool CanAbsorbCopiedExit(int id)
    {
        if (!IsTerminalExit(id) && !IsReturnClause(id) && !IsSharedTerminatingTail(id))
        {
            return false;
        }

        var incoming = _graph.Nodes[id].Predecessors
            .Where(edge => _graph.Reachable.Contains(edge.Source))
            .ToArray();
        return incoming.Length > 0
            && incoming.All(edge =>
                _coverage.Covered.Contains(ControlFlowEdgeIdentity.From(edge)));
    }

    /// <summary>
    /// 正在归约 switch 分支的循环上下文（按引用计数）：在这些分支里，到该循环出口的边不能写成 <c>break</c>——
    /// C# 的 <c>break</c> 在 switch 里只跳出 switch。分支里的循环自己另有上下文，不受影响。
    /// </summary>
    private readonly Dictionary<LoopContext, int> _switchArmLoops = new(ReferenceEqualityComparer.Instance);

    /// <summary>离开循环：平常是 <c>break</c>；在这个循环里的 switch 分支中写成到循环出口的 goto，标签在出口块上发出。</summary>
    private StructuredStatement LoopExitTransfer(LoopContext loop, Khymics.Decompiler.Evidence.EvidenceSet evidence)
    {
        if (_switchArmLoops.GetValueOrDefault(loop) > 0)
        {
            _cutTargets.Add(loop.Exit);
            return new StructuredStatement.Goto($"B{loop.Exit}", evidence);
        }

        return new StructuredStatement.Break(evidence);
    }

    private void EnterSwitchArms(LoopContext? loop)
    {
        if (loop is not null)
        {
            _switchArmLoops[loop] = _switchArmLoops.GetValueOrDefault(loop) + 1;
        }
    }

    private void LeaveSwitchArms(LoopContext? loop)
    {
        if (loop is not null && _switchArmLoops.TryGetValue(loop, out var depth))
        {
            if (depth <= 1)
            {
                _switchArmLoops.Remove(loop);
            }
            else
            {
                _switchArmLoops[loop] = depth - 1;
            }
        }
    }

    private (int[] Visited, int[] Absorbed, int[] Cuts, int[] Labels) SnapshotState() =>
        (_visited.ToArray(), _absorbed.ToArray(), _cutTargets.ToArray(), _jumpLabels.ToArray());

    private void RestoreState((int[] Visited, int[] Absorbed, int[] Cuts, int[] Labels) snapshot)
    {
        Replace(_visited, snapshot.Visited);
        Replace(_absorbed, snapshot.Absorbed);
        Replace(_cutTargets, snapshot.Cuts);
        Replace(_jumpLabels, snapshot.Labels);
    }

    private static void Replace(HashSet<int> target, int[] items)
    {
        target.Clear();
        foreach (var id in items)
        {
            target.Add(id);
        }
    }

    /// <summary>
    /// 到各块的前向距离，只供 <see cref="FindWeakJoin"/> 用。
    ///
    /// 刻意不走回边：循环里绕一圈几乎能"到达"任何块，把那种块当成弱汇合会让
    /// <c>if (bad) continue;</c> 的 continue 臂被要求走到它跳过的那段代码去。
    /// 与 tail duplication 的 ReachesForward 同规。
    /// </summary>
    private Dictionary<int, int> Distances(
        int start,
        ImmutableHashSet<int> allowed)
    {
        var distances = new Dictionary<int, int>();
        var pending = new Queue<(int Block, int Distance)>();
        if (allowed.Contains(start))
        {
            pending.Enqueue((start, 0));
        }

        while (pending.TryDequeue(out var item))
        {
            _effort++;
            if (!distances.TryAdd(item.Block, item.Distance))
            {
                continue;
            }

            foreach (var target in _graph.Nodes[item.Block].NormalSuccessors
                         .Select(edge => edge.Target)
                         .Where(allowed.Contains))
            {
                if (_analysis.Dominators.TryGetValue(item.Block, out var dominating)
                    && dominating.Contains(target))
                {
                    continue;
                }

                pending.Enqueue((target, item.Distance + 1));
            }
        }

        return distances;
    }

    private bool CanReach(
        int start,
        int target,
        ImmutableHashSet<int> allowed)
    {
        if (start == target)
        {
            return true;
        }

        var seen = new HashSet<int>();
        var pending = new Queue<int>();
        if (allowed.Contains(start))
        {
            pending.Enqueue(start);
        }

        while (pending.TryDequeue(out var current))
        {
            _effort++;
            if (!seen.Add(current))
            {
                continue;
            }

            foreach (var successor in _graph.Nodes[current].NormalSuccessors
                         .Select(edge => edge.Target))
            {
                if (successor == target)
                {
                    return true;
                }

                if (allowed.Contains(successor) && !seen.Contains(successor))
                {
                    pending.Enqueue(successor);
                }
            }
        }

        return false;
    }

    private ImmutableHashSet<int> ReachArm(
        int start,
        ImmutableHashSet<int> allowed)
    {
        var seen = new HashSet<int>();
        var pending = new Queue<int>();
        if (allowed.Contains(start))
        {
            pending.Enqueue(start);
        }

        while (pending.TryDequeue(out var current))
        {
            if (!seen.Add(current))
            {
                continue;
            }

            // 异常边也走：受保护块的落地点属于同一个臂——源码里 catch 就写在
            // try 旁边。不纳进来，臂内的 try/catch 就没有落地点可归约，
            // 那条异常边会留成覆盖缺口，整份退回 goto。
            foreach (var target in _graph.Nodes[current].Successors.Select(edge => edge.Target))
            {
                if (allowed.Contains(target) && !seen.Contains(target))
                {
                    pending.Enqueue(target);
                }
            }
        }

        return seen.ToImmutableHashSet();
    }

    private static void AppendContinuePrelude(
        int? stop,
        LoopContext? loop,
        ICollection<StructuredStatement> statements)
    {
        if (loop is null || stop != loop.ContinueTarget)
        {
            return;
        }

        foreach (var statement in loop.ContinuePrelude)
        {
            statements.Add(statement);
        }
    }

    private bool TryLoopTransfer(
        StructuredControlFlowEdge edge,
        LoopContext? loop,
        ICollection<StructuredStatement> statements)
    {
        if (loop is null)
        {
            return false;
        }

        if (edge.Target == loop.ContinueTarget)
        {
            AppendContinuePrelude(edge.Target, loop, statements);
            statements.Add(new StructuredStatement.Continue(
                edge.Evidence));
            return true;
        }

        if (loop.IncrementTarget is { } increment && edge.Target == increment)
        {
            if (!loop.IncrementPrelude.IsDefaultOrEmpty)
            {
                foreach (var statement in loop.IncrementPrelude)
                {
                    statements.Add(statement);
                }
            }

            statements.Add(new StructuredStatement.Continue(
                edge.Evidence));
            return true;
        }

        if (loop.ContinueTrampolines is { } trampolines && trampolines.Contains(edge.Target))
        {
            statements.Add(new StructuredStatement.Continue(
                edge.Evidence));
            return true;
        }

        if (edge.Target == loop.Header && edge.Target != loop.ContinueTarget)
        {
            statements.Add(new StructuredStatement.Continue(
                edge.Evidence));
            return true;
        }

        if (edge.Target == loop.Exit)
        {
            statements.Add(LoopExitTransfer(loop, edge.Evidence));
            return true;
        }

        // 多出口循环的次要续流：while/do-while 只允许唯一续流，但 `for` 的递增块、
        // 「命中就跳回测试」这类出口会各自跳回同一段循环头链。它们写成显式 goto，
        // 标签由外层区域在走到那块时发出——比把整份方法摊平好得多。
        if (loop.ExtraExits is { } extraExits && extraExits.Contains(edge.Target))
        {
            statements.Add(new StructuredStatement.Goto(
                $"B{edge.Target}",
                edge.Evidence));
            return true;
        }

        return false;
    }

    /// <summary>
    /// 复合结构的续流 <paramref name="target"/> 就是当前循环的 continue 落点（环头、公共尾、递增块、空跳板）：写成 <c>continue</c>。
    /// 与 <see cref="TryLoopTransfer"/> 对直线边的规则一致，只是这里没有边——那条边已经在复合结构里（内层循环的出口边等）覆盖过了。
    /// </summary>
    private bool TryLoopFollowTransfer(
        int target,
        LoopContext loop,
        ICollection<StructuredStatement> statements)
    {
        var evidence = StructuredStatementFactory.NodeEvidence(_graph.Nodes[target]);
        if (target == loop.ContinueTarget)
        {
            AppendContinuePrelude(target, loop, statements);
            statements.Add(new StructuredStatement.Continue(evidence));
            return true;
        }

        if (loop.IncrementTarget is { } increment && target == increment)
        {
            if (!loop.IncrementPrelude.IsDefaultOrEmpty)
            {
                foreach (var statement in loop.IncrementPrelude)
                {
                    statements.Add(statement);
                }
            }

            statements.Add(new StructuredStatement.Continue(evidence));
            return true;
        }

        if (loop.ContinueTrampolines is { } trampolines && trampolines.Contains(target)
            || target == loop.Header)
        {
            statements.Add(new StructuredStatement.Continue(evidence));
            return true;
        }

        return false;
    }

    private sealed record LoopContext(
        ImmutableHashSet<int> Nodes,
        int ContinueTarget,
        int Exit,
        ImmutableArray<StructuredStatement> ContinuePrelude,
        int Header,
        int? IncrementTarget = null,
        ImmutableArray<StructuredStatement> IncrementPrelude = default,
        ImmutableHashSet<int>? ContinueTrampolines = null,
        ImmutableHashSet<int>? ExtraExits = null);
}
