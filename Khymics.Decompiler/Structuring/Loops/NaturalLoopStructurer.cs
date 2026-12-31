using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

internal sealed partial class RegionStructurer
{
    /// <summary>
    /// 吸收死胡同出口时的规模上限。更大的区域更像循环之后的续流，别吞；
    /// 但整段只以 <c>return</c>/<c>throw</c> 收尾的提前退出可以更大——那是循环里的
    /// early-return，不是续流。
    /// </summary>
    private const int MaximumDeadEndBlocks = 48;

    private bool TryBuildLoop(
        NaturalLoop loop,
        ImmutableHashSet<int> allowed,
        LoopContext? enclosing,
        out StructuredStatement statement,
        out int? next)
    {
        statement = StructuredStatementFactory.Block([]);
        next = null;
        var coreLoop = AbsorbDeadEndExits(loop, allowed);
        var naturalLoop = AbsorbExceptionHandlers(coreLoop, allowed);
        var exitTargets = CollapseSwitchFanoutExits(
            ContinuationExits(coreLoop, naturalLoop),
            naturalLoop);
        if (exitTargets.Length == 0)
        {
            // 一条出口都没有：源码里的 `while (true) { …; yield return null; }`。
            // 这种循环之后没有续流，教科书的「出口唯一」前提对它不适用。
            var beforeEndless = SnapshotState();
            if (TryEndlessLoop(naturalLoop, out statement, out next))
            {
                return true;
            }

            RestoreState(beforeEndless);
            NoteFailure(
                $"B{naturalLoop.Header} 是无出口循环，但循环体不能按 while (true) 归约。");
            return false;
        }

        if (exitTargets.Length == 2)
        {
            var beforeTwoExits = SnapshotState();
            var twoExitMark = FailureMark;
            if (TryWhileWithBreak(naturalLoop, exitTargets, allowed, enclosing, out statement, out next))
            {
                RollbackFailures(twoExitMark);
                return true;
            }

            RestoreState(beforeTwoExits);
        }

        if (exitTargets.Length > 2)
        {
            // 多条续流：`for` 的递增块、命中臂各自跳回同一段头链时就是这样。
            // while/do-while 的形状认不出来，但 `while (true) { … }` 加显式
            // goto 出口一样是结构化控制流，比整份方法摊成 label + goto 好得多。
            var beforeMany = SnapshotState();
            var manyMark = FailureMark;
            if (MultiExitLoop
                && TryWhileTrueWithGotoExits(
                    naturalLoop,
                    exitTargets,
                    allowed,
                    enclosing,
                    out statement,
                    out next))
            {
                RollbackFailures(manyMark);
                return true;
            }

            RestoreState(beforeMany);
            NoteFailure(
                $"B{naturalLoop.Header} 吸收死胡同后仍有 {exitTargets.Length} 个出口目标"
                + $"（{string.Join(", ", exitTargets.Order().Select(id => $"B{id}"))}），"
                + "while/do-while 都要求唯一续流。");
            return false;
        }

        if (TraceStructure)
        {
            Console.Error.WriteLine(
                $"[structure loop] header=B{naturalLoop.Header}"
                + $" nodes=[{string.Join(",", naturalLoop.Nodes.Order())}]"
                + $" latches=[{string.Join(",", naturalLoop.Latches.Order())}]"
                + $" exits=[{string.Join(",", exitTargets.Select(item => $"B{item}"))}]"
                + $" follow={(exitTargets.Length == 1 ? "B" + exitTargets[0] : "-")}");
        }

        var follow = exitTargets.Length == 1
            ? exitTargets[0]
            : PreferHeaderExit(naturalLoop, exitTargets);
        var header = _graph.Nodes[naturalLoop.Header];
        var headerTerminator = StructuredStatementFactory.Terminator(header.Block);
        if (headerTerminator is SemanticStatement.ConditionalBranch headerBranch)
        {
            var inside = header.NormalSuccessors
                .Where(edge => naturalLoop.Nodes.Contains(edge.Target))
                .ToArray();
            var outside = header.NormalSuccessors
                .Where(edge => !naturalLoop.Nodes.Contains(edge.Target))
                .ToArray();
            if (inside.Length == 1 && outside.Length == 1)
            {
                var before = SnapshotState();
                if (TryWhile(
                        naturalLoop,
                        headerBranch,
                        inside[0],
                        outside[0],
                        follow,
                        out statement,
                        out next))
                {
                    return true;
                }

                RestoreState(before);
            }
        }

        // 头不是条件并不等于不是循环：il2cpp 常把 `for` 旋成「无条件头 + 体末条件 +
        // 空 latch 回边」。那种先走 do-while，失败了再报形状。
        var failureMark = FailureMark;
        if (exitTargets.Length == 1)
        {
            var beforeDoWhile = SnapshotState();
            if (TryDoWhile(naturalLoop, follow, out statement, out next))
            {
                return true;
            }

            RestoreState(beforeDoWhile);

            // `while (Time.time < end) { …; yield return null; }`：头块先算 Time.time，
            // 条件在下一块，latch 是 yield 之后的 φ 拷贝回边。do-while 要条件贴在 latch 上，
            // 认不出；沿着头部那条只做赋值的直落链找到「一进一出」的条件才是 while。
            var beforeHeaderChain = SnapshotState();
            if (TryWhileFromHeaderChain(naturalLoop, follow, out statement, out next))
            {
                RollbackFailures(failureMark);
                return true;
            }

            RestoreState(beforeHeaderChain);

            // 头链条件的两侧都还在环里：`while (Time.time < end || stillBusy) yield;`
            // 真正的出口在更后面的 if。1-in-1-out 的 while 认不出。
            var beforeBothIn = SnapshotState();
            if (TryWhileTrueFromHeaderIf(naturalLoop, follow, out statement, out next))
            {
                RollbackFailures(failureMark);
                return true;
            }

            RestoreState(beforeBothIn);

            // 具名形状都不成立时，退到 `while (true) { … break; }`。仍是结构化控制流，
            // 比把整份方法摊成 label + goto 好得多。
            var beforeWhileTrue = SnapshotState();
            if (TryWhileTrue(naturalLoop, follow, out statement, out next))
            {
                // 兜底成立，具名形状那几条不算数。
                RollbackFailures(failureMark);
                return true;
            }

            RestoreState(beforeWhileTrue);
        }
        // 兜底也不成立时，它的原因比具名形状的更有诊断价值：具名形状本来就只覆盖
        // 特定写法，而 while (true) 失败说明循环体自身归约不掉。两条都留着。

        // 两个出口、头部又不带条件（`while (true) { try { if (!ok) …Throw; … if (t == End) break; … } catch { … } }` 里
        // 留在 try 外的两段收尾）：单出口的写法只认得一个，另一个写成 goto，和三个以上出口同一条路。
        if (exitTargets.Length == 2 && MultiExitLoop)
        {
            var beforeTwoGoto = SnapshotState();
            if (TryWhileTrueWithGotoExits(naturalLoop, exitTargets, allowed, enclosing, out statement, out next))
            {
                RollbackFailures(failureMark);
                return true;
            }

            RestoreState(beforeTwoGoto);
        }

        var latchList = string.Join(
            ", ",
            naturalLoop.Latches.Order().Select(id => $"B{id}"));
        NoteFailure(
            $"B{naturalLoop.Header} 的循环既非 while（头部终结符 {headerTerminator?.GetType().Name ?? "无"}）"
            + $"也非 do-while（latch {latchList} 不满足「条件 latch 回边到 head、出口到 B{follow}」"
            + "或「空 latch 回边、唯一前驱是到出口的条件」）。");
        return false;
    }

    /// <summary>
    /// 无出口循环：<c>while (true) { …; yield return null; }</c>、消息泵、TMP 的
    /// EnvMapAnimator 那种每帧刷矩阵的协程。体内每条路径都回到头部，没有 break、
    /// return、也没有 throw 出口。
    ///
    /// 归约只要把体从头走到回边即可；循环之后没有续流，<c>next</c> 保持 null。
    /// 死胡同吸收会把体内的 throw 并进来，所以走到这里时出口集合真的是空的。
    /// </summary>
    private bool TryEndlessLoop(
        NaturalLoop naturalLoop,
        out StructuredStatement statement,
        out int? next) =>
        TryWhileTrue(naturalLoop, null, out statement, out next);

    /// <summary>
    /// 兜底：把整个循环体按 <c>while (true)</c> 归约，出口边写成 <c>break</c>。
    ///
    /// il2cpp 把接口调用（<c>IList&lt;T&gt;.Count</c>）编成"遍历接口表找 slot"的内层
    /// 循环，而这段查找就贴在外层 <c>for</c> 的回边目标上。于是外层循环的头是个条件块、
    /// 两臂却都在环内，真正的出口在体内更深处：while 的一进一出认不出，do-while 的
    /// 条件 latch 也认不出（latch 是 <c>i++</c> 后的空跳板）。
    ///
    /// 这条路径必须排在所有具名形状之后——<c>while (true) { … break; }</c> 总能成立，
    /// 抢在前面会把本该是 for/while 的循环写成兜底形状，可读性反而更差。
    /// </summary>
    /// <summary>循环体里有没有"离开循环"的手段（break / goto / return / throw）。</summary>
    /// <summary>体里有没有跳出这层循环的 break（switch 里的 break 只出 switch，内层循环的归内层）。</summary>
    private static bool BreaksOutOfLoop(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Break => true,
            StructuredStatement.Block block => block.Statements.Any(BreaksOutOfLoop),
            StructuredStatement.If conditional => BreaksOutOfLoop(conditional.Then)
                || conditional.Else is { } otherwise && BreaksOutOfLoop(otherwise),
            StructuredStatement.Using resource => BreaksOutOfLoop(resource.Body),
            StructuredStatement.Try guarded => StructuredBlocks.Children(guarded).Any(BreaksOutOfLoop),
            _ => false
        };


    private bool TryWhileTrue(
        NaturalLoop naturalLoop,
        int? exit,
        out StructuredStatement statement,
        out int? next)
    {
        // 先试"体末有公共尾部"的写法。il2cpp 的 for 循环把 `i++` 放在所有 continue
        // 汇合之后，直接从头归约到回边会把那些 continue 边当成到不了汇合点的臂。
        var beforeTail = SnapshotState();
        if (TryWhileTrueWithCommonTail(naturalLoop, exit, out statement, out next))
        {
            return true;
        }

        RestoreState(beforeTail);
        statement = StructuredStatementFactory.Block([]);
        next = null;
        var header = naturalLoop.Header;
        var continueHops = EmptyHeaderContinueHops(naturalLoop);
        var context = new LoopContext(
            naturalLoop.Nodes,
            header,
            // 无出口时用头部占位：不会有边落到这个"出口"上，TryLoopTransfer
            // 只会把回边认成 continue。
            exit ?? header,
            [],
            header,
            ContinueTrampolines: continueHops);
        if (!TrySequence(
                header,
                null,
                naturalLoop.Nodes,
                context,
                header,
                out var body,
                out _))
        {
            return false;
        }

        ConsumeUnvisitedHeaderHops(continueHops);

        if (!LoopNodesConsumed(naturalLoop))
        {
            if (TraceStructure)
            {
                Console.Error.WriteLine(
                    $"[structure loop-left] B{header} while (true) 体归约后环里仍有未消费的块："
                    + string.Join(",", naturalLoop.Nodes.Where(id => !_visited.Contains(id) && !_absorbed.Contains(id) && _graph.Reachable.Contains(id)).Order().Select(id => $"B{id}")));
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_LOOPBODY") == "1")
                {
                    Console.Error.WriteLine(StructuredDump.Render(body!));
                }
            }

            return false;
        }

        // **安全闸（语义正确性优先于形状）**：真出口必须**能从循环体里出去**。
        // 有一类首轮守卫形态（`if (len >= 1) { num = 0; …; num++; } while (num <= len-1)`）
        // 归约时会把出口判定整块吞掉，产物变成一个**永不退出**的 `while (true)`——
        // 那是错的代码，不是"不好看"。这里检查：有真出口、而体里没有任何离开循环的手段
        // （break / goto / return / throw）⇒ 放弃这条归约，让整份方法退回 label + goto
        // （形状差但**语义对**）。判据只看结构与出口存在性，与脚本、类型名、Unity 版本无关。
        if (exit is not null && !StructuredStatementFactory.HasLoopExit(body))
        {
            NoteFailure(
                $"B{header} 的 while (true) 归约会让出口不可达（体里没有 break/goto/return/throw），"
                + "放弃这条归约以免产出死循环。");
            return false;
        }

        var evidence = StructuredStatementFactory.NodeEvidence(_graph.Nodes[header]);
        statement = new StructuredStatement.While(
            new SemanticExpression.Constant(
                true,
                new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
                evidence),
            body,
            evidence);
        next = exit;
        return true;
    }

    /// <summary>
    /// 多出口循环：<c>while (true) { … }</c>，主续流写成 <c>break</c>，其余出口写成
    /// 显式 <c>goto</c>，标签由外层区域发。
    ///
    /// il2cpp 把 <c>for</c> 的递增编成挂在环外的跳板块，把「命中就跳回测试」编成另一条
    /// 回边：于是同一个源码循环在 CFG 上出现多个出口目标（递增块、命中臂、真正离开
    /// 循环的那条）。while/do-while 的形状都要求唯一续流，认不出就整份方法退回
    /// label + goto。这里按多出口归约，主续流取循环的直接后支配点，退一步取头部自己
    /// 那条假出口——判据只看出口集合与支配关系，不绑脚本、Unity 版本或 metadata 版本。
    /// </summary>
    private bool TryWhileTrueWithGotoExits(
        NaturalLoop naturalLoop,
        int[] exitTargets,
        ImmutableHashSet<int> allowed,
        LoopContext? enclosing,
        out StructuredStatement statement,
        out int? next)
    {
        statement = StructuredStatementFactory.Block([]);
        next = null;
        var follow = ImmediatePostDominator(naturalLoop.Header) is { } postDominator
            && exitTargets.Contains(postDominator)
            ? postDominator
            : PreferHeaderExit(naturalLoop, exitTargets);
        var extras = exitTargets
            .Where(id => id != follow)
            .ToImmutableHashSet();
        if (TraceStructure)
        {
            Console.Error.WriteLine(
                $"[structure loop-many] B{naturalLoop.Header} follow=B{follow} "
                + $"extras={string.Join(",", extras.Order().Select(id => $"B{id}"))} "
                + $"inside={extras.Count(allowed.Contains)}/{extras.Count}");
        }

        // 标签得由外层区域发得出来：位于 allowed 内、或是外围尚未访问的循环出口时均可安全打标。
        if (!extras.All(extra => allowed.Contains(extra)
                || (enclosing is not null && extra == enclosing.Exit && !_visited.Contains(extra))))
        {
            return false;
        }

        var before = SnapshotState();
        var header = naturalLoop.Header;
        var continueHops = EmptyHeaderContinueHops(naturalLoop);
        var bodyNodes = naturalLoop.Nodes;
        if (!TryTakeCommonTail(naturalLoop, header, [header], ref bodyNodes, out var tail))
        {
            RestoreState(before);
            return false;
        }

        var continueTarget = tail is null ? header : tail[0];
        var context = new LoopContext(
            naturalLoop.Nodes,
            continueTarget,
            follow,
            TailPayload(tail),
            header,
            ContinueTrampolines: continueHops,
            ExtraExits: extras);
        if (!TrySequence(
                header,
                tail?[0],
                bodyNodes,
                context,
                header,
                out var body,
                out _))
        {
            if (TraceStructure)
            {
                Console.Error.WriteLine(
                    $"[structure loop-many] B{naturalLoop.Header} 体归约失败："
                    + string.Join("；", _failures.Skip(Math.Max(0, FailureMark - 6))));
            }

            RestoreState(before);
            return false;
        }

        ConsumeUnvisitedHeaderHops(continueHops);
        if (!LoopNodesConsumed(naturalLoop))
        {
            RestoreState(before);
            return false;
        }

        var evidence = StructuredStatementFactory.NodeEvidence(_graph.Nodes[header]);
        var statements = new List<StructuredStatement>
        {
            new StructuredStatement.While(
                new SemanticExpression.Constant(
                    true,
                    new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
                    evidence),
                body,
                evidence)
        };
        var deferred = new HashSet<int>();
        foreach (var extra in extras)
        {
            foreach (var id in ReachToward(extra, follow, allowed))
            {
                if (!_visited.Contains(id))
                {
                    deferred.Add(id);
                }
            }
        }

        foreach (var extra in extras)
        {
            _cutTargets.Add(extra);
            if (!allowed.Contains(extra))
            {
                _jumpLabels.Add(extra);
            }
        }

        // 次要出口的 goto 区域紧跟在循环后面：break 出来的主续流先越过它，不然顺着走进第一块。
        if (deferred.Count > 0 && BreaksOutOfLoop(body))
        {
            statements.Add(SkipToJoin(follow, enclosing, preludeEmitted: false, evidence));
        }

        EmitGotoRegion(deferred, statements, enclosing, follow);
        statement = StructuredStatementFactory.Block(statements);
        next = follow;
        return true;
    }

    /// <summary>
    /// 循环体末尾常有一段所有 continue 都要经过的公共尾部——源码里 <c>for</c> 的
    /// <c>i++</c>。把它从体里摘出来当汇合点，那些 <c>if (bad) continue;</c> 的边就自然
    /// 汇到那里（写成 if/else 链），尾部的载荷再追加到体末。
    ///
    /// 不摘的话，从头一路归约到回边，continue 边会被当成"到不了汇合点的臂"，
    /// 整个循环归约不掉。
    /// </summary>
    private bool TryWhileTrueWithCommonTail(
        NaturalLoop naturalLoop,
        int? exit,
        out StructuredStatement statement,
        out int? next)
    {
        statement = StructuredStatementFactory.Block([]);
        next = null;
        if (!TryCommonLoopTail(naturalLoop, out var tail))
        {
            return false;
        }

        var header = naturalLoop.Header;
        var tailEntry = tail[0];
        foreach (var id in tail)
        {
            if (!_visited.Add(id))
            {
                return false;
            }
        }

        foreach (var id in tail)
        {
            foreach (var edge in _graph.Nodes[id].NormalSuccessors)
            {
                _coverage.Cover(edge);
            }
        }

        // 尾巴载荷就是 continue 的前奏：体里跳到尾巴入口的 continue 也得先跑一遍它，体末落到尾巴时照样写一次。
        var tailPayload = tail
            .SelectMany(id => StructuredStatementFactory.Payload(_graph.Nodes[id]))
            .ToImmutableArray();
        var context = new LoopContext(
            naturalLoop.Nodes,
            tailEntry,
            exit ?? header,
            tailPayload,
            header);
        if (!TrySequence(
                header,
                tailEntry,
                naturalLoop.Nodes,
                context,
                header,
                out var body,
                out var reached)
            || !reached
            || !LoopNodesConsumed(naturalLoop)
            || (exit is not null && !StructuredStatementFactory.HasLoopExit(body)))
        {
            return false;
        }

        var evidence = StructuredStatementFactory.NodeEvidence(_graph.Nodes[header]);
        statement = new StructuredStatement.While(
            new SemanticExpression.Constant(
                true,
                new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
                evidence),
            body,
            evidence);
        next = exit;
        return true;
    }

    /// <summary>
    /// 体末的公共尾巴（所有 continue 汇合后的 <c>i++</c> / 游标步进）：先摘出来当汇合点，
    /// 各条 <c>if (bad) continue;</c> 的边就自然汇到那里，尾巴载荷再追加到体末。
    /// 不摘的话每条 continue 边都得各抄一份递增，for 也就认不出来。
    /// 尾巴与体入口 / 头链重合时不摘。摘成功后尾巴已标记消费、边已覆盖、并从体里移除；
    /// 尾巴已被别处消费则整个形状作废（返回 <c>false</c>）。
    /// </summary>
    private bool TryTakeCommonTail(
        NaturalLoop naturalLoop,
        int bodyEntry,
        IEnumerable<int> prefix,
        ref ImmutableHashSet<int> bodyNodes,
        out List<int>? tail)
    {
        tail = null;
        if (!TryCommonLoopTail(naturalLoop, out var commonTail)
            || commonTail[0] == bodyEntry
            || prefix.Contains(commonTail[0]))
        {
            return true;
        }

        foreach (var id in commonTail)
        {
            if (!_visited.Add(id))
            {
                return false;
            }

            foreach (var edge in _graph.Nodes[id].NormalSuccessors)
            {
                _coverage.Cover(edge);
            }

            bodyNodes = bodyNodes.Remove(id);
        }

        tail = commonTail;
        return true;
    }

    /// <summary>公共尾巴的载荷：体末落到尾巴入口时写一次，跳到它的 continue 之前也写一次。</summary>
    private ImmutableArray<StructuredStatement> TailPayload(List<int>? tail) =>
        tail is null
            ? []
            : [.. tail.SelectMany(id => StructuredStatementFactory.Payload(_graph.Nodes[id]))];

    private StructuredStatement.Block AppendTailPayload(
        StructuredStatement.Block body,
        List<int>? tail)
    {
        if (tail is null)
        {
            return body;
        }

        var tailPayload = tail
            .SelectMany(id => StructuredStatementFactory.Payload(_graph.Nodes[id]))
            .ToImmutableArray();
        return tailPayload.IsEmpty
            ? body
            : StructuredStatementFactory.Block([.. body.Statements, .. tailPayload]);
    }

    /// <summary>
    /// 从唯一回边的源往回走直线链，直到遇到多前驱块。那个多前驱块就是所有 continue
    /// 的汇合点；链上其余块是它到回边之间的直线尾巴。
    /// </summary>
    private bool TryCommonLoopTail(NaturalLoop naturalLoop, out List<int> tail)
    {
        tail = [];
        if (naturalLoop.Latches.Count != 1)
        {
            return false;
        }

        // 尾巴是直线：回边源只能落回头部。回边源自己带条件（自环的头、内层循环的回边、
        // 条件出口）时，另一条边会被当成尾巴载荷一起吞掉，内层循环 / 出口就丢了。
        var latch = naturalLoop.Latches.Single();
        if (_graph.Nodes[latch].NormalSuccessors.Any(edge => edge.Target != naturalLoop.Header))
        {
            return false;
        }

        var chain = new List<int>();
        var current = latch;
        var seen = new HashSet<int>();
        while (seen.Add(current))
        {
            if (current == naturalLoop.Header
                || !naturalLoop.Nodes.Contains(current)
                || _visited.Contains(current)
                || !_graph.Nodes[current].Block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                return false;
            }

            chain.Add(current);
            var predecessors = _graph.Nodes[current].Predecessors
                .Where(edge => edge.Kind != StructuredEdgeKind.Exception)
                .Select(edge => edge.Source)
                .Where(_graph.Reachable.Contains)
                .Distinct()
                .ToArray();
            if (predecessors.Length != 1)
            {
                break;
            }

            // 前驱还有别的出边，说明它是条件块，尾巴到此为止。
            var predecessor = predecessors[0];
            if (predecessor == naturalLoop.Header
                || !naturalLoop.Nodes.Contains(predecessor)
                || _graph.Nodes[predecessor].NormalSuccessors.Length != 1)
            {
                break;
            }

            current = predecessor;
        }

        chain.Reverse();
        tail = chain;
        // 尾巴必须真的是汇合点：单前驱的尾巴不需要摘出来，原路归约就能走通。
        return chain.Count > 0
            && _graph.Nodes[chain[0]].Predecessors
                .Where(edge => edge.Kind != StructuredEdgeKind.Exception)
                .Select(edge => edge.Source)
                .Where(_graph.Reachable.Contains)
                .Distinct()
                .Count() > 1;
    }

    /// <summary>
    /// il2cpp 的循环体里塞满了越界检查与空引用检查，每条检查失败都跳去一段抛异常的尾巴；
    /// 循环里的 <c>return</c> 也是一条出口。按"出口目标必须唯一"的教科书规则，这种循环
    /// 一条都归约不掉。
    ///
    /// 但这些出口并不是循环的续流：它们是死胡同——只能从循环内部进入，进去就再也回不来，
    /// 也走不到循环之后的代码。把死胡同并进循环体（在体内直接写成 <c>throw</c>/
    /// <c>return</c>），剩下的那个出口才是真正的续流。这与 Ghidra 把"自己吃掉控制流"的
    /// 分支并入 clause 是同一条规则，只是搬到循环出口上用。
    /// </summary>
    /// <summary>
    /// 把循环体抛出时到达的落地点并进循环。
    ///
    /// 自然循环是沿普通边找出来的，落地点只经异常边进入，所以不在循环节点里。可循环体里的
    /// <c>try/catch</c> 要归约，处理器就得和受保护的块待在同一个区域——<c>foreach</c> 的
    /// 迭代器 <c>Dispose</c> 编出来正是「整个循环体被 try 包着」，不并进来整份只能退回 goto。
    ///
    /// 只并「除了这个循环没人走得到」的块：普通可达集合里没有它们，说明只由抛出进入；再要求
    /// 它们在 <paramref name="allowed"/> 里（顶层给的是含异常边的可达集合），免得跨出当前
    /// 区域去抢别处的块。沿后继往下扩，撞到普通可达的块就停——那已经是正常控制流的地盘。
    ///
    /// catch 体里的调用同样在 LSDA 里登记调用点（嵌套 try、cleanup、finally 里的释放），
    /// 那些落地点也只经异常边进入。只跟普通边会把它们留在循环外面，体内再归约 try 时
    /// 报「handler 不在当前区域」。并进来的块上的异常边也要跟。
    ///
    /// 判据只看边的种类与可达性，跟 Unity 版本、metadata 版本都无关。
    /// </summary>
    private NaturalLoop AbsorbExceptionHandlers(
        NaturalLoop loop,
        ImmutableHashSet<int> allowed)
    {
        var nodes = loop.Nodes;
        var pending = new Queue<int>();
        foreach (var id in loop.Nodes)
        {
            foreach (var edge in _graph.Nodes[id].Successors
                .Where(edge => edge.Kind == StructuredEdgeKind.Exception))
            {
                pending.Enqueue(edge.Target);
            }
        }

        // 环外也有块抛到的落地点不是这个循环的：那个 try 比循环大（`using (w) { …; while (…) { … } … }` 里的内层 while，
        // 落地点是外面 using 的清理），并进来它在环体里永远没人写，「环里的块都写出来了」这一关过不去，循环归约不了、
        // 整个方法退回显式控制流（g3 firstpass ES3JSONReader.ReadElement）。一个落地点的抛出前驱可能要等别的落地点并进来之后才算齐，所以转到不动为止。
        var waiting = new HashSet<int>();
        while (pending.TryDequeue(out var current))
        {
            if (nodes.Contains(current)
                || !allowed.Contains(current)
                || _graph.Reachable.Contains(current)
                || !_graph.Nodes.TryGetValue(current, out var node))
            {
                continue;
            }

            if (node.Predecessors.Any(edge => !nodes.Contains(edge.Source) && _graph.ReachableWithExceptions.Contains(edge.Source)))
            {
                waiting.Add(current);
                continue;
            }

            nodes = nodes.Add(current);
            foreach (var edge in node.Successors)
            {
                pending.Enqueue(edge.Target);
            }

            // 刚并进来的这块可能正是别的候选等着的那个前驱：再看一遍。
            foreach (var deferred in waiting)
            {
                pending.Enqueue(deferred);
            }

            waiting.Clear();
        }

        return nodes.Count == loop.Nodes.Count ? loop : loop with { Nodes = nodes };
    }

    /// <summary>
    /// 这段死胡同是从循环体里一个 try 中途离开的出口，而且它自己有不归那个 catch 管的调用 / throw：
    /// 进它的那块受某个处理器保护（或被受它保护的块支配），处理器处理完回到循环（catch 在循环体里），
    /// 死胡同里却有不挂那个落地点的调用（源码里它在 try 之外：`if (!finished) ThrowUnexpectedEnd…()`、
    /// `OnDeserialized(…); return list;`）。并进循环体就只能写进那个 try，它抛出来的异常会被 catch 接住，行为变了。
    /// 留作循环出口（break / goto），代码写到循环之后。
    /// </summary>
    private bool LeavesInnerTry(int header, ImmutableHashSet<int> nodes, int entry, ImmutableHashSet<int> region)
    {
        foreach (var edge in _graph.Nodes[entry].Predecessors)
        {
            if (edge.Kind == StructuredEdgeKind.Exception || !nodes.Contains(edge.Source))
            {
                continue;
            }

            foreach (var handler in GuardingHandlers(edge.Source, nodes))
            {
                if (HandlerReturnsTo(handler, header) && region.Any(block => ThrowsPastHandler(block, handler)))
                {
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>这块自己的落地点，以及环里支配它的受保护块的落地点（try 里不调用的缝隙块自己不挂落地点）。</summary>
    private IEnumerable<int> GuardingHandlers(int block, ImmutableHashSet<int> nodes)
    {
        var dominators = _analysis.Dominators.TryGetValue(block, out var set) ? set : [];
        return dominators
            .Where(id => id == block || nodes.Contains(id))
            .Select(id => ExceptionEdgeOf(_graph.Nodes[id]))
            .Where(guard => guard is not null)
            .Select(guard => FoldHandler(guard!.Target))
            .Distinct();
    }

    /// <summary>处理器沿任意边走得回循环头：catch 在循环体里，处理完接着下一圈。</summary>
    private bool HandlerReturnsTo(int handler, int header)
    {
        var seen = new HashSet<int>();
        var pending = new Queue<int>();
        pending.Enqueue(handler);
        while (pending.TryDequeue(out var current))
        {
            if (current == header)
            {
                return true;
            }

            if (!seen.Add(current) || seen.Count > 256 || !_graph.Nodes.TryGetValue(current, out var node))
            {
                continue;
            }

            foreach (var next in node.Successors)
            {
                pending.Enqueue(next.Target);
            }
        }

        return false;
    }

    private NaturalLoop AbsorbDeadEndExits(
        NaturalLoop loop,
        ImmutableHashSet<int> allowed)
    {
        var nodes = loop.Nodes;
        while (true)
        {
            var targets = ExitTargets(nodes);
            if (targets.Length <= 1)
            {
                break;
            }

            var deadEnds = new List<(int Target, ImmutableHashSet<int> Region)>();
            foreach (var target in targets)
            {
                if (TryDeadEndRegion(nodes, target, allowed, out var region))
                {
                    deadEnds.Add((target, region));
                }
            }

            // 有两个以上出口不是死胡同：续流本身就不唯一——除非其余的都是做完就去同一个出口的子句。
            if (deadEnds.Count < targets.Length - 1)
            {
                if (BreakingClauses(nodes, targets, deadEnds, allowed) is not { } clauses)
                {
                    break;
                }

                nodes = nodes.Union(clauses).Union(deadEnds.SelectMany(item => item.Region));
                continue;
            }

            // 出口全是死胡同、其中恰有一个从内层 try 里出来（`try { if (!r.ReadForType(…)) break; … } catch { … }` 之后的 `if (!finished) throw`）：
            // 它吸不进循环（放进体里就被那个 catch 保护了），只能留在循环之后当续流；其余的死胡同吸进来。按别的规则挑续流的话，
            // 挑中的那个不吸、这个又吸不进，两个出口都留在外面，循环归约不了（PopulateMultidimensionalArray）。
            var stuck = deadEnds.Count == targets.Length
                ? deadEnds.Where(item => LeavesInnerTry(loop.Header, nodes, item.Target, item.Region)).ToArray()
                : [];
            var follow = stuck is [var only] ? only.Target : ChooseFollow(loop.Header, nodes, targets, deadEnds);
            var absorbed = nodes;
            foreach (var deadEnd in deadEnds.Where(item => item.Target != follow && !LeavesInnerTry(loop.Header, nodes, item.Target, item.Region)))
            {
                absorbed = absorbed.Union(deadEnd.Region);
            }

            if (absorbed.Count == nodes.Count)
            {
                break;
            }

            nodes = absorbed;
        }

        if (nodes.Count == loop.Nodes.Count)
        {
            return loop;
        }

        return loop with
        {
            Nodes = nodes,
            // 与 ControlFlowAnalysis 算 Exits 的方式保持一致：只看普通边。
            Exits = nodes
                .SelectMany(id => _graph.Nodes[id].NormalSuccessors)
                .Where(edge => !nodes.Contains(edge.Target))
                .ToImmutableArray()
        };
    }

    /// <summary>出口子句的规模上限：更大的一段更像循环之后的续流。</summary>
    private const int MaximumBreakingClauseBlocks = 16;

    /// <summary>
    /// 循环里的 <c>if (found) { Insert(…); break; }</c>：那段子句只能从循环里进去，做完直接去循环的续流 <c>f</c>。
    /// 按「出口目标必须唯一」它和 <c>f</c> 是两个出口；其实它是循环体里带 <c>break</c> 的一臂。
    /// 非死胡同的出口里恰有一个 <c>f</c>，其余每个都是这样「独占、无环、只流向 <c>f</c>（或共享 return / throw 尾块）」
    /// 的一段时，返回这些段的并集，并进循环之后续流就只剩 <c>f</c>。判据只看边与可达性。
    /// </summary>
    private ImmutableHashSet<int>? BreakingClauses(
        ImmutableHashSet<int> nodes,
        int[] targets,
        List<(int Target, ImmutableHashSet<int> Region)> deadEnds,
        ImmutableHashSet<int> allowed)
    {
        var dead = deadEnds.Select(item => item.Target).ToHashSet();
        var alive = targets.Where(target => !dead.Contains(target)).ToArray();
        ImmutableHashSet<int>? found = null;
        foreach (var follow in alive)
        {
            var union = ImmutableHashSet<int>.Empty;
            var all = true;
            foreach (var target in alive.Where(target => target != follow))
            {
                if (!TryBreakingClauseRegion(nodes, target, follow, allowed, out var region))
                {
                    all = false;
                    break;
                }

                union = union.Union(region);
            }

            if (!all || union.Contains(follow))
            {
                continue;
            }

            if (found is not null)
            {
                // 两个出口都能当续流：选哪个都说不清，不动。
                return null;
            }

            found = union;
        }

        return found;
    }

    private bool TryBreakingClauseRegion(
        ImmutableHashSet<int> nodes,
        int entry,
        int follow,
        ImmutableHashSet<int> allowed,
        out ImmutableHashSet<int> region)
    {
        region = [];
        var members = new HashSet<int>();
        var pending = new Stack<int>();
        var reachesFollow = false;
        pending.Push(entry);
        while (pending.TryPop(out var current))
        {
            if (!members.Add(current))
            {
                continue;
            }

            if (members.Count > MaximumBreakingClauseBlocks
                || nodes.Contains(current)
                || !allowed.Contains(current)
                || _visited.Contains(current)
                || _cutTargets.Contains(current)
                || _graph.Nodes[current].Switch is not null
                || current != entry && (IsSharedReturnClause(current) || IsSharedTerminatingTail(current)))
            {
                return false;
            }

            foreach (var edge in _graph.Nodes[current].NormalSuccessors)
            {
                if (edge.Target == follow)
                {
                    reachesFollow = true;
                    continue;
                }

                // 共享 return / throw 尾块是子句的出口，不是成员（与死胡同同规）。
                if (IsSharedReturnClause(edge.Target) || IsSharedTerminatingTail(edge.Target))
                {
                    continue;
                }

                pending.Push(edge.Target);
            }
        }

        // 独占：只从循环节点或子句自己进入。
        foreach (var member in members)
        {
            foreach (var edge in _graph.Nodes[member].Predecessors)
            {
                if (_graph.Reachable.Contains(edge.Source)
                    && !nodes.Contains(edge.Source)
                    && !members.Contains(edge.Source))
                {
                    return false;
                }
            }
        }

        if (!reachesFollow || !IsAcyclic(members))
        {
            return false;
        }

        region = members.ToImmutableHashSet();
        return true;
    }

    private bool IsAcyclic(HashSet<int> members)
    {
        var state = new Dictionary<int, bool>();
        return members.All(Visit);

        bool Visit(int id)
        {
            if (state.TryGetValue(id, out var done))
            {
                return done;
            }

            state[id] = false;
            foreach (var edge in _graph.Nodes[id].NormalSuccessors)
            {
                if (members.Contains(edge.Target) && !Visit(edge.Target))
                {
                    return false;
                }
            }

            state[id] = true;
            return true;
        }
    }

    private int[] ExitTargets(ImmutableHashSet<int> nodes) =>
        nodes
            .SelectMany(id => _graph.Nodes[id].NormalSuccessors)
            .Select(edge => edge.Target)
            .Where(target => !nodes.Contains(target))
            .Distinct()
            .Order()
            .ToArray();

    /// <summary>
    /// 循环的续流只看核心节点（自然循环 + 死胡同）。落地点是后面并进来给体内
    /// try 用的，它们再跳到共享 return / finally 尾巴，不能当成第二条续流。
    ///
    /// <c>foreach</c> 编出来就是这个样子：正常出口先 Dispose 再走到 return，
    /// landing 也 Dispose 再跳进同一个 return。并进 landing 之后看起来像
    /// 「Dispose 块 + return 块」两个出口，其实第二出口只从异常侧出去。
    /// 判据只看边从哪边离开，跟 Unity / metadata 版本无关。
    /// </summary>
    private int[] ContinuationExits(NaturalLoop core, NaturalLoop full)
    {
        var coreExits = PreferNonHandlerExits(core.Nodes, ExitTargets(core.Nodes));
        if (coreExits.Length == 1)
        {
            return coreExits;
        }

        return PreferNonHandlerExits(full.Nodes, ExitTargets(full.Nodes));
    }

    /// <summary>
    /// 循环体里的普通 cleanup 边会让 handler 变成 Reachable 出口。它不是续流：
    /// 真正的续流是 foreach 的 Dispose / 循环之后的那一块。有其它出口时拿掉。
    /// </summary>
    private int[] PreferNonHandlerExits(ImmutableHashSet<int> nodes, int[] exits)
    {
        if (exits.Length <= 1)
        {
            return exits;
        }

        var handlers = new HashSet<int>();
        foreach (var id in nodes)
        {
            foreach (var edge in _graph.Nodes[id].Successors)
            {
                if (edge.Kind != StructuredEdgeKind.Exception)
                {
                    continue;
                }

                handlers.Add(edge.Target);
                handlers.Add(FoldHandler(edge.Target));
            }
        }

        var kept = exits
            .Where(id => !handlers.Contains(id) && !handlers.Contains(FoldHandler(id)))
            .ToArray();
        if (kept.Length == 0)
        {
            return exits;
        }

        if (kept.Length > 1)
        {
            var nonSharedTerminating = kept
                .Where(id => !((IsSharedReturnClause(id) || IsSharedTerminatingTail(id)) && !ReentersActiveTry(id)))
                .ToArray();
            if (nonSharedTerminating.Length > 0)
            {
                return nonSharedTerminating;
            }
        }

        return kept;
    }

    /// <summary>
    /// 循环 <c>break</c> 进 jump table 时，每个 case 都像一条独立出口。
    /// 那些出口其实是同一张表的扇出，真正的续流只有「表的分发块」本身。
    ///
    /// 形状来自 clang 稠密 switch：<c>cmp idx, #N; b.hi default; br table</c>。
    /// default 边常常从循环体直接出去，和分发块并列出现在出口集合里。
    /// 把表覆盖的出口收成那一个分发块，剩下的才是循环自己的续流。
    /// 判据只看 CFG 上已经接好的 switch 边，不绑某个脚本或 Unity 版本。
    /// </summary>
    private int[] CollapseSwitchFanoutExits(int[] exits, NaturalLoop loop)
    {
        if (exits.Length <= 1)
        {
            return exits;
        }

        // 环内条件「一臂留在环里、一臂出去」的那条出边是循环自己的续流
        // （while 的假出口，或查找循环的 break），不是 switch 的 case。
        // default 碰巧和它同块时不能收进分发块，否则两出口被压成一条。
        var conditionExits = new HashSet<int>();
        foreach (var id in loop.Nodes)
        {
            var successors = _graph.Nodes[id].NormalSuccessors;
            if (successors.All(edge => loop.Nodes.Contains(edge.Target))
                || successors.All(edge => !loop.Nodes.Contains(edge.Target)))
            {
                continue;
            }

            foreach (var edge in successors.Where(item => !loop.Nodes.Contains(item.Target)))
            {
                conditionExits.Add(edge.Target);
            }
        }
        var collapsed = exits.ToHashSet();
        foreach (var node in _graph.Nodes.Values)
        {
            if (node.Switch is not { } jumpTable)
            {
                continue;
            }

            var covered = new HashSet<int>(
                jumpTable.Cases.Select(item => item.TargetBlock)
                    .Append(jumpTable.DefaultBlock));
            var dispatch = node.Block.Id;
            if (collapsed.Contains(dispatch))
            {
                covered.Add(dispatch);
            }

            var hit = collapsed.Where(covered.Contains).ToArray();
            if (hit.Length < 2)
            {
                continue;
            }

            foreach (var id in hit)
            {
                if (conditionExits.Contains(id) && id != dispatch)
                {
                    continue;
                }

                collapsed.Remove(id);
            }

            if (!loop.Nodes.Contains(dispatch))
            {
                collapsed.Add(dispatch);
            }
        }

        return collapsed.Count == 0 || collapsed.Count == exits.Length
            ? exits
            : collapsed.Order().ToArray();
    }

    private int PreferHeaderExit(NaturalLoop loop, int[] exits)
    {
        var fromHeader = _graph.Nodes[loop.Header].NormalSuccessors
            .Select(edge => edge.Target)
            .FirstOrDefault(exits.Contains, -1);
        return fromHeader >= 0 ? fromHeader : exits[0];
    }

    /// <summary>
    /// 头块条件假时离开、体里再 <c>break</c> 到另一处：源码里的查找循环
    /// <c>for (; i &lt; n; i++) if (match) break;</c> 之后按 <c>i &lt; n</c>
    /// 区分「找到了」和「走完了」。
    ///
    /// 两条续流常在更后面汇合（switch 臂和 miss 臂共享一段收尾）。臂的独有前缀
    /// 收进 <c>if</c>，共享尾巴留给循环之后的续流，避免把汇合点吞进某一臂。
    /// </summary>
    private bool TryWhileWithBreak(
        NaturalLoop naturalLoop,
        int[] exits,
        ImmutableHashSet<int> allowed,
        LoopContext? enclosing,
        out StructuredStatement statement,
        out int? next)
    {
        statement = StructuredStatementFactory.Block([]);
        next = null;
        if (!TryResolveTwoExitCondition(
                naturalLoop,
                exits,
                out var prefix,
                out var branch,
                out var inside,
                out var outside))
        {
            return false;
        }

        var headerExit = outside.Target;
        var breakExit = exits.First(id => id != headerExit);
        if (!IsPureLoopCondition(branch.Condition)
            || ModifiesConditionBeforeBreak(naturalLoop, inside.Target, prefix, breakExit, branch.Condition))
        {
            return false;
        }

        foreach (var id in prefix)
        {
            if (!_visited.Add(id))
            {
                return false;
            }
        }

        for (var i = 0; i < prefix.Length - 1; i++)
        {
            foreach (var edge in _graph.Nodes[prefix[i]].NormalSuccessors)
            {
                _coverage.Cover(edge);
            }
        }

        _coverage.Cover(inside);
        _coverage.Cover(outside);
        var bodyNodes = naturalLoop.Nodes;
        foreach (var id in prefix)
        {
            bodyNodes = bodyNodes.Remove(id);
        }

        var continueHops = EmptyHeaderContinueHops(naturalLoop);
        if (!TryTakeCommonTail(naturalLoop, inside.Target, prefix, ref bodyNodes, out var tail))
        {
            return false;
        }

        var continueTarget = tail is null ? naturalLoop.Header : tail[0];
        var context = new LoopContext(
            naturalLoop.Nodes,
            continueTarget,
            breakExit,
            TailPayload(tail),
            naturalLoop.Header,
            ContinueTrampolines: continueHops);
        StructuredStatement.Block body;
        if (inside.Target == naturalLoop.Header)
        {
            body = AppendTailPayload(StructuredStatementFactory.Block([]), tail);
        }
        else if (!TrySequence(
                     inside.Target,
                     continueTarget,
                     bodyNodes,
                     context,
                     null,
                     out body,
                     out _))
        {
            NoteFailure(
                $"B{naturalLoop.Header} 两出口循环的体（自 B{inside.Target}）归约不出来。");
            return false;
        }
        ConsumeUnvisitedHeaderHops(continueHops);
        if (!LoopNodesConsumed(naturalLoop))
        {
            return false;
        }

        var condition = inside.Kind == StructuredEdgeKind.True
            ? branch.Condition
            : StructuredStatementFactory.Negate(branch.Condition);
        var headerPayload = prefix
            .SelectMany(id => StructuredStatementFactory.Payload(_graph.Nodes[id]))
            .ToImmutableArray();
        var evidence = StructuredStatementFactory.NodeEvidence(
            _graph.Nodes[naturalLoop.Header]);
        StructuredStatement loopStatement;
        if (headerPayload.IsEmpty)
        {
            loopStatement = new StructuredStatement.While(condition, body, evidence);
        }
        else
        {
            var guard = new StructuredStatement.If(
                StructuredStatementFactory.Negate(condition),
                StructuredStatementFactory.Block([
                    new StructuredStatement.Break(branch.Evidence)
                ]),
                null,
                branch.Evidence);
            loopStatement = new StructuredStatement.While(
                new SemanticExpression.Constant(
                    true,
                    new TypeConstraint.Integer(1, Signedness.Unsigned, branch.Evidence),
                    branch.Evidence),
                StructuredStatementFactory.Block(
                    headerPayload.Append(guard).Concat(body.Statements)),
                evidence);
        }

        var join = _analysis.NearestCommonPostDominator(breakExit, headerExit);
        var uniqueBreak = UniqueReach(breakExit, headerExit, join, allowed);
        var uniqueHeader = UniqueReach(headerExit, breakExit, join, allowed);
        var shared = FirstSharedExit(breakExit, uniqueBreak, join)
            ?? FirstSharedExit(headerExit, uniqueHeader, join)
            ?? join;
        var parts = new List<StructuredStatement> { loopStatement };
        var deferred = new HashSet<int>();
        var headerReach = ReachToward(headerExit, shared, allowed);
        var hoist = NearbySwitchTargets(breakExit, shared, allowed)
            .Where(id => id == headerExit || id == shared || headerReach.Contains(id))
            .ToHashSet();
        if (headerReach.Contains(breakExit))
        {
            hoist.Add(breakExit);
        }

        foreach (var id in hoist)
        {
            deferred.Add(id);
            _cutTargets.Add(id);
        }

        if (!TryReduceTwoExitArm(
                breakExit,
                shared,
                uniqueBreak.Add(breakExit),
                enclosing,
                branch.Evidence,
                deferred,
                out var thenArm))
        {
            return false;
        }

        foreach (var id in GotoTargets(thenArm)
            .Where(item => item == headerExit || item == shared || headerReach.Contains(item)))
        {
            hoist.Add(id);
            deferred.Add(id);
            _cutTargets.Add(id);
        }

        var elseStop = hoist.Count > 0
            ? FirstReached(headerExit, hoist, shared, allowed) ?? shared
            : shared;
        if (!TryReduceTwoExitArm(
                headerExit,
                elseStop,
                uniqueHeader.Add(headerExit),
                enclosing,
                branch.Evidence,
                deferred,
                out var elseArm))
        {
            return false;
        }

        if (hoist.Count == 0
            && GotoTargets(elseArm).Contains(breakExit)
            && !_visited.Contains(breakExit))
        {
            deferred.Add(breakExit);
            _cutTargets.Add(breakExit);
            thenArm = GotoArm(breakExit, branch.Evidence);
        }

        var extra = new HashSet<int>();
        foreach (var target in deferred)
        {
            foreach (var id in ReachToward(target, shared, allowed))
            {
                if (!_visited.Contains(id))
                {
                    extra.Add(id);
                }
            }
        }

        // goto 区域紧跟在这颗 if 后面：落出 if 的臂会顺着走进区域的第一块。各臂落出去要到的地方
        // （then 到汇合、else 到它的 stop）写成显式 goto，谁也不靠布局直落。
        if (extra.Count > 0)
        {
            thenArm = JumpAtEnd(thenArm, shared, branch.Evidence);
            elseArm = JumpAtEnd(elseArm, elseStop, branch.Evidence);
        }

        parts.Add(new StructuredStatement.If(condition, thenArm, elseArm, branch.Evidence));
        if (extra.Count > 0)
        {
            EmitGotoRegion(extra, parts, enclosing, shared);
        }

        statement = StructuredStatementFactory.Block(parts);
        next = shared;
        return true;
    }

    /// <summary>
    /// 检验循环体内是否存在从 <paramref name="bodyEntry"/> 到达 <paramref name="breakExit"/>（不经由循环头回边）的路径，
    /// 其上某条语句改写了 <paramref name="condition"/> 读取的变量或内存：
    /// 若存在（例如 <c>while (cur != null) { cur = cur.Next; if (match) break; }</c>），则循环跳出后重算 <c>if (condition)</c>
    /// 无法可靠区分 break 出口与正常耗尽出口，必须拒绝 <see cref="TryWhileWithBreak"/>。
    /// </summary>
    private bool ModifiesConditionBeforeBreak(
        NaturalLoop naturalLoop,
        int bodyEntry,
        IReadOnlyList<int> prefix,
        int breakExit,
        SemanticExpression condition)
    {
        var readLocals = new HashSet<int>();
        var readParams = new HashSet<int>();
        var readsMemory = false;
        foreach (var node in SemanticExpressionWalk.All(condition))
        {
            switch (node)
            {
                case SemanticExpression.Local local:
                    readLocals.Add(local.Id);
                    break;
                case SemanticExpression.Parameter param:
                    readParams.Add(param.Index);
                    break;
                case SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference:
                    readsMemory = true;
                    break;
                case SemanticExpression.RuntimeIntrinsic { Name: ['l', 'o', 'a', 'd', '.', ..] }:
                    readsMemory = true;
                    break;
            }
        }

        if (readLocals.Count == 0 && readParams.Count == 0 && !readsMemory)
        {
            return false;
        }

        var prefixSet = prefix.ToHashSet();
        // 从 breakExit 反向回溯循环体内部所有能到达 breakExit 的块（不含循环头/prefix，不跨回边）。
        var canReachBreak = new HashSet<int>();
        var reverseWork = new Stack<int>();
        foreach (var id in naturalLoop.Nodes)
        {
            if (prefixSet.Contains(id) || !_graph.Nodes.TryGetValue(id, out var node))
            {
                continue;
            }

            if (node.NormalSuccessors.Any(edge => edge.Target == breakExit))
            {
                if (canReachBreak.Add(id))
                {
                    reverseWork.Push(id);
                }
            }
        }

        while (reverseWork.TryPop(out var current))
        {
            if (!_graph.Nodes.TryGetValue(current, out var node))
            {
                continue;
            }

            foreach (var edge in node.Predecessors)
            {
                if (edge.Kind == StructuredEdgeKind.Exception)
                {
                    continue;
                }

                var pred = edge.Source;
                if (naturalLoop.Nodes.Contains(pred) && !prefixSet.Contains(pred) && canReachBreak.Add(pred))
                {
                    reverseWork.Push(pred);
                }
            }
        }

        foreach (var id in canReachBreak)
        {
            if (!_graph.Nodes.TryGetValue(id, out var node))
            {
                continue;
            }

            foreach (var stmt in node.Block.Statements)
            {
                if (StructuredLocalWrites.Writes(stmt, expr =>
                    (expr is SemanticExpression.Local l && readLocals.Contains(l.Id))
                    || (expr is SemanticExpression.Parameter p && readParams.Contains(p.Index))))
                {
                    return true;
                }

                if (stmt is SemanticStatement.Assign assign)
                {
                    if (readsMemory && assign.Target is not SemanticExpression.Local and not SemanticExpression.Parameter)
                    {
                        return true;
                    }
                }
                else if (readsMemory && stmt is SemanticStatement.StoreIntrinsic or SemanticStatement.MemoryFence)
                {
                    return true;
                }

                if (readsMemory && SemanticExpressionWalk.All(stmt).Any(expr =>
                    expr is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                        or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] }))
                {
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>
    /// 两出口循环的条件不一定贴在头块上。il2cpp 把
    /// <c>for (; i &lt; Enum.GetValues(typeof(T)).Length; i++)</c> 编成
    /// <c>GetValues</c> / <c>get_Length</c> 一串赋值，比较在后面那块。
    /// 形状来自 clang 把调用和 cmp 拆开，跟 Unity / metadata 版本无关。
    /// </summary>
    private bool TryResolveTwoExitCondition(
        NaturalLoop loop,
        int[] exits,
        out ImmutableArray<int> prefix,
        out SemanticStatement.ConditionalBranch branch,
        out StructuredControlFlowEdge inside,
        out StructuredControlFlowEdge outside)
    {
        prefix = [];
        branch = null!;
        inside = null!;
        outside = null!;
        var header = _graph.Nodes[loop.Header];
        if (StructuredStatementFactory.Terminator(header.Block)
            is SemanticStatement.ConditionalBranch headerBranch)
        {
            return TryPickTwoExitCondition(
                loop,
                exits,
                [loop.Header],
                header,
                headerBranch,
                out prefix,
                out branch,
                out inside,
                out outside);
        }

        if (!TryWalkHeaderPrefix(loop, out var chain, out var conditionId))
        {
            return false;
        }

        var node = _graph.Nodes[conditionId];
        if (StructuredStatementFactory.Terminator(node.Block)
            is not SemanticStatement.ConditionalBranch found)
        {
            return false;
        }

        return TryPickTwoExitCondition(
            loop,
            exits,
            [.. chain, conditionId],
            node,
            found,
            out prefix,
            out branch,
            out inside,
            out outside);
    }

    private bool TryPickTwoExitCondition(
        NaturalLoop loop,
        int[] exits,
        ImmutableArray<int> candidatePrefix,
        ControlFlowNode node,
        SemanticStatement.ConditionalBranch candidate,
        out ImmutableArray<int> prefix,
        out SemanticStatement.ConditionalBranch branch,
        out StructuredControlFlowEdge inside,
        out StructuredControlFlowEdge outside)
    {
        prefix = [];
        branch = candidate;
        inside = null!;
        outside = null!;
        var insides = node.NormalSuccessors
            .Where(edge => loop.Nodes.Contains(edge.Target))
            .ToArray();
        var outsides = node.NormalSuccessors
            .Where(edge => !loop.Nodes.Contains(edge.Target))
            .ToArray();
        if (insides.Length != 1
            || outsides.Length != 1
            || node.NormalSuccessors.Length != 2
            || !exits.Contains(outsides[0].Target)
            || IsThinHeaderBackEdge(loop, insides[0].Target)
            || HasUncoveredExceptionEdge(node))
        {
            NoteFailure(
                $"B{loop.Header} 的两出口条件 B{node.Block.Id} 不成一进一出："
                + $"环内 {insides.Length} 条、出口 {outsides.Length} 条"
                + (outsides.Length == 1 && !exits.Contains(outsides[0].Target)
                    ? $"（出口 B{outsides[0].Target} 不在续流集合）"
                    : string.Empty)
                + "。");
            return false;
        }

        prefix = candidatePrefix;
        inside = insides[0];
        outside = outsides[0];
        return true;
    }

    /// <summary>
    /// 循环之后按条件拆开的两臂。归约失败时写成 <c>goto</c>，由外层发标签。
    /// 不能因为某一臂是 jump table / 共享收尾就把已经认出来的 while 整段作废。
    /// </summary>
    /// <summary>臂能落到底时在末尾补一句到 <paramref name="target"/> 的 goto（目标块随之带标签）。</summary>
    private StructuredStatement.Block JumpAtEnd(StructuredStatement.Block arm, int? target, EvidenceSet evidence)
    {
        if (target is not { } label || !FallsThrough(arm))
        {
            return arm;
        }

        _jumpLabels.Add(label);
        return StructuredStatementFactory.Block([.. arm.Statements, new StructuredStatement.Goto($"B{label}", evidence)]);
    }

    private bool TryReduceTwoExitArm(
        int start,
        int? stop,
        ImmutableHashSet<int> allowed,
        LoopContext? enclosing,
        EvidenceSet evidence,
        ISet<int> deferred,
        out StructuredStatement.Block result)
    {
        if (stop is { } join)
        {
            var mark = SnapshotState();
            if (TryArm(start, join, allowed.Add(join), enclosing, out result))
            {
                return true;
            }

            RestoreState(mark);
        }

        if (enclosing is not null && start != stop)
        {
            var transfer = new List<StructuredStatement>();
            if (TryLoopFollowTransfer(start, enclosing, transfer))
            {
                result = StructuredStatementFactory.Block(transfer);
                return true;
            }

            if (start == enclosing.Exit)
            {
                result = StructuredStatementFactory.Block([LoopExitTransfer(enclosing, evidence)]);
                return true;
            }

            if (enclosing.ExtraExits is { } extraExits && extraExits.Contains(start))
            {
                _cutTargets.Add(start);
                result = GotoArm(start, evidence);
                return true;
            }
        }

        if (stop is null)
        {
            var copied = new List<StructuredStatement>();
            if (TryEmitSharedExit(start, copied) || TryEmitExit(start, copied))
            {
                result = StructuredStatementFactory.Block(copied);
                return true;
            }
        }

        if (_visited.Contains(start) && !_cutTargets.Contains(start) && !_jumpLabels.Contains(start))
        {
            result = StructuredStatementFactory.Block([]);
            return false;
        }

        deferred.Add(start);
        _cutTargets.Add(start);
        _jumpLabels.Add(start);
        result = GotoArm(start, evidence);
        return true;
    }

    /// <summary>
    /// 循环条件要能在循环之后再写一次来区分两条出口。带调用的条件再求值会改变语义，
    /// 只认局部 / 形参 / 常量 / 字段上的比较。
    /// </summary>
    private static bool IsPureLoopCondition(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter
                or SemanticExpression.Constant => true,
            SemanticExpression.Field field =>
                field.Receiver is null || IsPureLoopCondition(field.Receiver),
            SemanticExpression.ArrayElement element =>
                IsPureLoopCondition(element.Array)
                && IsPureLoopCondition(element.Index)
                && (element.Second is null || IsPureLoopCondition(element.Second))
                && (element.ExtraIndices.IsDefaultOrEmpty || element.ExtraIndices.All(IsPureLoopCondition)),
            SemanticExpression.Unary unary =>
                unary.Operator is not ("++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec" or "cast" or "unbox" or "box")
                && IsPureLoopCondition(unary.Operand),
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" } binary =>
                binary.Operator is "/" or "%" && binary.Type is TypeConstraint.Float
                && IsPureLoopCondition(binary.Left) && IsPureLoopCondition(binary.Right),
            SemanticExpression.Binary binary =>
                IsPureLoopCondition(binary.Left) && IsPureLoopCondition(binary.Right),
            _ => false
        };

    /// <summary>
    /// 全是死胡同时得留一个当续流，否则循环体里到处是 <c>return</c>、读起来更差。
    /// 头块那条出边常常是 while 的假分支，但 il2cpp 旋过的数组 <c>for</c> 把头
    /// 做成越界 <c>throw</c>，真正的续流是体末条件的假分支（常常是后面的
    /// <c>return</c>）。有唯一 return 尾巴时留它；否则再退回头块出边。
    /// </summary>
    private int ChooseFollow(
        int header,
        ImmutableHashSet<int> nodes,
        IReadOnlyList<int> targets,
        IReadOnlyList<(int Target, ImmutableHashSet<int> Region)> deadEnds)
    {
        var candidates = deadEnds.Select(item => item.Target).ToHashSet();
        var alive = targets.Where(target => !candidates.Contains(target)).ToArray();
        if (alive.Length == 1)
        {
            return alive[0];
        }

        // 循环的守卫（循环外、支配循环头）自己也分到某个出口：`if (n >= 1) { do … while (…); } return …;`——
        // 跳过循环时接着走的就是它，它才是循环之后的续流；别处也跳来的另一块 return 写成体内的 return。
        // 否则那块续流被吸进循环、跳过循环那条路再抄一份（OreHandler.CheckIfCanSpawnOreInThisPos 越界检查折掉之后）。
        // 几个出口都有这样的前驱时（更早的 `if (a) return false;` 也支配循环头），取离循环最近的那道守卫——支配树里最深的。
        // 只抛异常的不算：循环前的 null 检查也支配循环头，那块 throw 不是续流。
        if (_analysis.Dominators.TryGetValue(header, out var dominators))
        {
            var guards = deadEnds
                .Where(item => !RegionIsThrowOnly(item.Region))
                .Select(item => (item.Target, Depth: _graph.Nodes[item.Target].Predecessors
                    .Where(edge => !nodes.Contains(edge.Source) && dominators.Contains(edge.Source))
                    .Select(edge => _analysis.Dominators.TryGetValue(edge.Source, out var above) ? above.Count : 0)
                    .DefaultIfEmpty(-1)
                    .Max()))
                .Where(item => item.Depth >= 0)
                .OrderByDescending(item => item.Depth)
                .ToArray();
            if (guards.Length == 1 || guards.Length > 1 && guards[0].Depth > guards[1].Depth)
            {
                return guards[0].Target;
            }
        }

        var returning = deadEnds
            .Where(item => RegionHasReturn(item.Region))
            .ToArray();
        if (returning.Length == 1)
        {
            return returning[0].Target;
        }

        var fromHeader = _graph.Nodes[header].NormalSuccessors
            .Select(edge => edge.Target)
            .FirstOrDefault(candidates.Contains, -1);
        if (fromHeader >= 0)
        {
            var headerRegion = deadEnds.First(item => item.Target == fromHeader).Region;
            if (!RegionIsThrowOnly(headerRegion) || returning.Length == 0)
            {
                return fromHeader;
            }
        }

        if (returning.Length > 0)
        {
            return returning[0].Target;
        }

        return fromHeader >= 0 ? fromHeader : targets[0];
    }

    private bool RegionHasReturn(ImmutableHashSet<int> region) =>
        region.Any(id =>
            StructuredStatementFactory.Terminator(_graph.Nodes[id].Block)
                is SemanticStatement.Return);

    private bool RegionIsThrowOnly(ImmutableHashSet<int> region)
    {
        var hasThrow = false;
        foreach (var id in region)
        {
            switch (StructuredStatementFactory.Terminator(_graph.Nodes[id].Block))
            {
                case SemanticStatement.Return:
                    return false;
                case SemanticStatement.Throw:
                    hasThrow = true;
                    break;
            }
        }

        return hasThrow;
    }

    /// <summary>
    /// 只能从 <paramref name="nodes"/> 进入、且进去就出不来的封闭区域。
    /// </summary>
    private bool TryDeadEndRegion(
        ImmutableHashSet<int> nodes,
        int entry,
        ImmutableHashSet<int> allowed,
        out ImmutableHashSet<int> region)
    {
        region = [];
        if (!allowed.Contains(entry) || _visited.Contains(entry))
        {
            return false;
        }

        // il2cpp 把方法里所有 return/throw 并到同一块。那一块一定有循环外的前驱，
        // 「只能从循环内进入」这条对它不成立；它也不是续流——续流是循环做完之后
        // 还要干的事。吸收进来，体内写成 return，剩下的那个出口才是 foreach / 后继。
        if (IsSharedReturnClause(entry) || IsSharedTerminatingTail(entry))
        {
            region = ImmutableHashSet.Create(entry);
            return true;
        }

        var members = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(entry);
        while (pending.TryPop(out var current))
        {
            if (!members.Add(current))
            {
                continue;
            }

            if (nodes.Contains(current)
                || !allowed.Contains(current)
                || _visited.Contains(current)
                || _cutTargets.Contains(current)
                || _graph.Nodes[current].Switch is not null)
            {
                return false;
            }

            // 只跟普通边。异常边指向 LSDA 的 landing pad，那些块从普通入口不可达
            // （见 STR_CFG_UNREACHABLE），跟进去会让 allowed 检查立刻判否，
            // 于是 null 检查的 throw 死胡同一个都吸收不掉，循环凭空多出一个出口。
            foreach (var edge in _graph.Nodes[current].NormalSuccessors)
            {
                // 共享 return/throw 尾块的前驱遍布全方法，圈进死胡同会让下面
                // 「只能从循环内进入」的检查直接失败——`for (…) { if (bad) return false; }`
                // 里每条 return 都跳同一个光秃 ret，于是一条死胡同都吸收不掉。
                // 它是死胡同的出口，不是成员；发射时按越出区域的 return/throw 写。
                // 与 TryClosedExclusiveRegion 同规。
                if (edge.Target != entry
                    && (IsSharedReturnClause(edge.Target)
                        || IsSharedTerminatingTail(edge.Target)))
                {
                    continue;
                }

                pending.Push(edge.Target);
            }
        }

        foreach (var member in members)
        {
            foreach (var edge in _graph.Nodes[member].Predecessors)
            {
                if (_graph.Reachable.Contains(edge.Source)
                    && !nodes.Contains(edge.Source)
                    && !members.Contains(edge.Source))
                {
                    return false;
                }
            }
        }

        if (members.Count > MaximumDeadEndBlocks && !IsReturnOrThrowOnly(members))
        {
            return false;
        }

        region = members.ToImmutableHashSet();
        return true;
    }

    /// <summary>
    /// 每个叶子都是 <c>return</c>/<c>throw</c> 时，这段只能从循环里走进去、进去就结束。
    /// 规模再大也是 early-return，不是循环之后的续流。
    /// </summary>
    private bool IsReturnOrThrowOnly(HashSet<int> members)
    {
        if (members.Count == 0)
        {
            return false;
        }

        foreach (var id in members)
        {
            var node = _graph.Nodes[id];
            if (node.NormalSuccessors.Any(edge => !members.Contains(edge.Target)))
            {
                return false;
            }

            if (node.NormalSuccessors.Length != 0)
            {
                continue;
            }

            if (StructuredStatementFactory.Terminator(node.Block)
                is not (SemanticStatement.Return or SemanticStatement.Throw))
            {
                return false;
            }
        }

        return true;
    }

    private bool TryWhile(
        NaturalLoop naturalLoop,
        SemanticStatement.ConditionalBranch branch,
        StructuredControlFlowEdge inside,
        StructuredControlFlowEdge outside,
        int exit,
        out StructuredStatement statement,
        out int? next)
    {
        statement = StructuredStatementFactory.Block([]);
        next = null;
        if (outside.Target != exit || !_visited.Add(naturalLoop.Header))
        {
            return false;
        }

        _coverage.Cover(inside);
        _coverage.Cover(outside);
        var continueHops = EmptyHeaderContinueHops(naturalLoop);
        var bodyNodes = naturalLoop.Nodes.Remove(naturalLoop.Header);
        if (!TryTakeCommonTail(naturalLoop, inside.Target, [naturalLoop.Header], ref bodyNodes, out var tail))
        {
            return false;
        }

        var continueTarget = tail is null ? naturalLoop.Header : tail[0];
        var context = new LoopContext(
            naturalLoop.Nodes,
            continueTarget,
            exit,
            TailPayload(tail),
            naturalLoop.Header,
            ContinueTrampolines: continueHops);
        StructuredStatement.Block body;
        if (inside.Target == naturalLoop.Header || inside.Target == continueTarget && tail is not null)
        {
            body = AppendTailPayload(StructuredStatementFactory.Block([]), tail);
        }
        else if (!TrySequence(
                     inside.Target,
                     tail is null ? naturalLoop.Header : continueTarget,
                     bodyNodes,
                     context,
                     null,
                     out body,
                     out _))
        {
            return false;
        }

        ConsumeUnvisitedHeaderHops(continueHops);
        if (!LoopNodesConsumed(naturalLoop))
        {
            return false;
        }

        var condition = inside.Kind == StructuredEdgeKind.True
            ? branch.Condition
            : StructuredStatementFactory.Negate(branch.Condition);
        var header = _graph.Nodes[naturalLoop.Header];
        var headerPayload = StructuredStatementFactory.Payload(header);
        if (headerPayload.IsEmpty)
        {
            statement = new StructuredStatement.While(
                condition,
                body,
                StructuredStatementFactory.NodeEvidence(header));
        }
        else
        {
            var guard = new StructuredStatement.If(
                StructuredStatementFactory.Negate(condition),
                StructuredStatementFactory.Block([
                    new StructuredStatement.Break(branch.Evidence)
                ]),
                null,
                branch.Evidence);
            var loopBody = StructuredStatementFactory.Block(
                headerPayload
                    .Append(guard)
                    .Concat(body.Statements));
            statement = new StructuredStatement.While(
                new SemanticExpression.Constant(
                    true,
                    new TypeConstraint.Integer(1, Signedness.Unsigned, branch.Evidence),
                    branch.Evidence),
                loopBody,
                StructuredStatementFactory.NodeEvidence(header));
        }

        next = exit;
        return true;
    }

    /// <summary>
    /// <c>while (Time.time &lt; end) { …; yield return null; }</c> 的 il2cpp 形状：
    /// 头块只算循环条件用的值，条件在沿唯一直落下一块；latch 是 yield 之后的 φ 拷贝。
    /// 条件的环内侧若是跳回头的薄回边，那是旋过的 do-while，交给
    /// <see cref="TryDoWhile"/>，这里不抢。
    /// </summary>
    private bool TryWhileFromHeaderChain(
        NaturalLoop naturalLoop,
        int exit,
        out StructuredStatement statement,
        out int? next)
    {
        statement = StructuredStatementFactory.Block([]);
        next = null;
        if (!TryFindHeaderConditionChain(
                naturalLoop,
                exit,
                out var prefix,
                out var branch,
                out var inside,
                out var outside))
        {
            return false;
        }

        foreach (var id in prefix)
        {
            if (!_visited.Add(id))
            {
                NoteFailure(
                    $"B{naturalLoop.Header} 头链的 B{id} 已被别处消费，前测循环这条路作废。");
                return false;
            }
        }

        for (var i = 0; i < prefix.Length - 1; i++)
        {
            foreach (var edge in _graph.Nodes[prefix[i]].NormalSuccessors)
            {
                _coverage.Cover(edge);
            }
        }

        _coverage.Cover(inside);
        _coverage.Cover(outside);

        var header = naturalLoop.Header;
        var continueHops = EmptyHeaderContinueHops(naturalLoop);
        var bodyNodes = naturalLoop.Nodes;
        foreach (var id in prefix)
        {
            bodyNodes = bodyNodes.Remove(id);
        }

        if (!TryTakeCommonTail(naturalLoop, inside.Target, prefix, ref bodyNodes, out var tail))
        {
            return false;
        }

        var continueTarget = tail is null ? header : tail[0];
        var context = new LoopContext(
            naturalLoop.Nodes,
            continueTarget,
            exit,
            TailPayload(tail),
            header,
            ContinueTrampolines: continueHops);

        StructuredStatement.Block body;
        if (inside.Target == header)
        {
            body = AppendTailPayload(StructuredStatementFactory.Block([]), tail);
        }
        else if (!TrySequence(
                     inside.Target,
                     continueTarget,
                     bodyNodes,
                     context,
                     null,
                     out body,
                     out _))
        {
            NoteFailure($"B{naturalLoop.Header} 前测循环的体（自 B{inside.Target}）归约不出来。");
            return false;
        }
        ConsumeUnvisitedHeaderHops(continueHops);
        if (!LoopNodesConsumed(naturalLoop))
        {
            NoteFailure(
                $"B{naturalLoop.Header} 前测循环归约后仍有环内块没消费："
                + string.Join(", ", naturalLoop.Nodes.Where(id => !_visited.Contains(id) && !_absorbed.Contains(id)).Order().Select(id => $"B{id}"))
                + "。");
            return false;
        }

        var condition = inside.Kind == StructuredEdgeKind.True
            ? branch.Condition
            : StructuredStatementFactory.Negate(branch.Condition);
        var headerPayload = prefix
            .SelectMany(id => StructuredStatementFactory.Payload(_graph.Nodes[id]))
            .ToImmutableArray();
        var evidence = StructuredStatementFactory.NodeEvidence(_graph.Nodes[header]);
        if (headerPayload.IsEmpty)
        {
            statement = new StructuredStatement.While(condition, body, evidence);
        }
        else
        {
            var guard = new StructuredStatement.If(
                StructuredStatementFactory.Negate(condition),
                StructuredStatementFactory.Block([
                    new StructuredStatement.Break(branch.Evidence)
                ]),
                null,
                branch.Evidence);
            statement = new StructuredStatement.While(
                new SemanticExpression.Constant(
                    true,
                    new TypeConstraint.Integer(1, Signedness.Unsigned, branch.Evidence),
                    branch.Evidence),
                StructuredStatementFactory.Block(
                    headerPayload.Append(guard).Concat(body.Statements)),
                evidence);
        }

        next = exit;
        return true;
    }

    /// <summary>
    /// 条件两侧都在环里：<c>while (Time.time &lt; end || stillBusy) yield return null;</c>
    /// 的 il2cpp 形状。头块先取 Time.time，真正的 break 在后面的 if。把前缀放进
    /// <c>while (true)</c>，从条件块按循环上下文归约，共享的 yield 尾巴只出现一次。
    /// </summary>
    private bool TryWhileTrueFromHeaderIf(
        NaturalLoop naturalLoop,
        int exit,
        out StructuredStatement statement,
        out int? next)
    {
        statement = StructuredStatementFactory.Block([]);
        next = null;
        if (!TryWalkHeaderPrefix(naturalLoop, out var prefix, out var conditionId))
        {
            return false;
        }

        var condition = _graph.Nodes[conditionId];
        if (condition.NormalSuccessors.Length != 2
            || condition.NormalSuccessors.Any(edge => !naturalLoop.Nodes.Contains(edge.Target)))
        {
            return false;
        }

        foreach (var id in prefix)
        {
            if (!_visited.Add(id))
            {
                return false;
            }
        }

        foreach (var id in prefix)
        {
            foreach (var edge in _graph.Nodes[id].NormalSuccessors)
            {
                _coverage.Cover(edge);
            }
        }

        var header = naturalLoop.Header;
        var context = new LoopContext(
            naturalLoop.Nodes, header, exit, [], header);
        var bodyNodes = naturalLoop.Nodes;
        foreach (var id in prefix)
        {
            bodyNodes = bodyNodes.Remove(id);
        }

        if (!TrySequence(
                conditionId,
                header,
                bodyNodes,
                context,
                null,
                out var body,
                out var reached)
            || !reached
            || !LoopNodesConsumed(naturalLoop)
            || !StructuredStatementFactory.HasLoopExit(body))
        {
            return false;
        }

        var headerPayload = prefix
            .SelectMany(id => StructuredStatementFactory.Payload(_graph.Nodes[id]))
            .ToImmutableArray();
        var evidence = StructuredStatementFactory.NodeEvidence(_graph.Nodes[header]);
        var loopBody = headerPayload.IsEmpty
            ? body
            : StructuredStatementFactory.Block(headerPayload.Concat(body.Statements));
        statement = new StructuredStatement.While(
            new SemanticExpression.Constant(
                true,
                new TypeConstraint.Integer(
                    1,
                    Signedness.Unsigned,
                    evidence),
                evidence),
            loopBody,
            evidence);
        next = exit;
        return true;
    }

    private bool TryWalkHeaderPrefix(
        NaturalLoop naturalLoop,
        out ImmutableArray<int> prefix,
        out int conditionId)
    {
        prefix = [];
        conditionId = -1;
        var chain = new List<int>();
        var current = naturalLoop.Header;
        var seen = new HashSet<int>();
        while (true)
        {
            if (!naturalLoop.Nodes.Contains(current) || !seen.Add(current))
            {
                NoteFailure(
                    $"B{naturalLoop.Header} 头链走到 B{current} 出了环（环内 {naturalLoop.Nodes.Count} 块）或已回环。");
                return false;
            }

            var node = _graph.Nodes[current];
            var terminator = StructuredStatementFactory.Terminator(node.Block);
            if (terminator is SemanticStatement.ConditionalBranch)
            {
                if (chain.Count == 0)
                {
                    NoteFailure(
                        $"B{naturalLoop.Header} 自己就是条件块，头链前缀是空的。");
                    return false;
                }

                prefix = [.. chain];
                conditionId = current;
                return true;
            }

            if (terminator is not SemanticStatement.Branch
                || node.NormalSuccessors.Length != 1
                || !IsHeaderPrefixPayload(node)
                || !naturalLoop.Nodes.Contains(node.NormalSuccessors[0].Target))
            {
                NoteFailure(
                    $"B{naturalLoop.Header} 头链在 B{current} 断开："
                    + $"终结符 {StructuredStatementFactory.Terminator(node.Block)?.GetType().Name ?? "无"}、"
                    + $"正常后继 {node.NormalSuccessors.Length} 条、"
                    + $"载荷纯赋值 {IsHeaderPrefixPayload(node)}、"
                    + $"后继在环内 {node.NormalSuccessors.Length == 1 && naturalLoop.Nodes.Contains(node.NormalSuccessors[0].Target)}。");
                return false;
            }

            chain.Add(current);
            current = node.NormalSuccessors[0].Target;
        }
    }

    private bool TryFindHeaderConditionChain(
        NaturalLoop naturalLoop,
        int exit,
        out ImmutableArray<int> prefix,
        out SemanticStatement.ConditionalBranch branch,
        out StructuredControlFlowEdge inside,
        out StructuredControlFlowEdge outside)
    {
        prefix = [];
        branch = null!;
        inside = null!;
        outside = null!;
        if (!TryWalkHeaderPrefix(naturalLoop, out var payload, out var conditionId))
        {
            return false;
        }

        var node = _graph.Nodes[conditionId];
        if (StructuredStatementFactory.Terminator(node.Block)
            is not SemanticStatement.ConditionalBranch found)
        {
            return false;
        }

        var insides = node.NormalSuccessors
            .Where(edge => naturalLoop.Nodes.Contains(edge.Target))
            .ToArray();
        var outsides = node.NormalSuccessors
            .Where(edge =>
                !naturalLoop.Nodes.Contains(edge.Target) && edge.Target == exit)
            .ToArray();
        if (insides.Length != 1
            || outsides.Length != 1
            || node.NormalSuccessors.Length != 2
            || IsThinHeaderBackEdge(naturalLoop, insides[0].Target)
            || HasUncoveredExceptionEdge(node))
        {
            // 记下是哪一项不成立：这条路管的是「头块只算条件、条件在下一块」那种 while，
            // 认不出来时整个循环会退到 do-while 甚至 goto，而光看那边的失败原因看不出
            // 前测这条路卡在哪。
            NoteFailure(
                $"B{naturalLoop.Header} 头链条件 B{conditionId} 不成一进一出："
                + $"环内 {insides.Length} 条、出口 {outsides.Length} 条、"
                + $"正常后继 {node.NormalSuccessors.Length} 条"
                + (insides.Length == 1 && IsThinHeaderBackEdge(naturalLoop, insides[0].Target)
                    ? "，环内那条是薄回边"
                    : string.Empty)
                + "。");
            return false;
        }

        prefix = [.. payload, conditionId];
        branch = found;
        inside = insides[0];
        outside = outsides[0];
        return true;
    }

    private bool TryDoWhile(
        NaturalLoop naturalLoop,
        int exit,
        out StructuredStatement statement,
        out int? next)
    {
        statement = StructuredStatementFactory.Block([]);
        next = null;
        if (naturalLoop.Latches.Count == 1)
        {
            var latchId = naturalLoop.Latches.Single();
            if (TryDoWhileFromCondition(
                    naturalLoop,
                    latchId,
                    exit,
                    thinLatchId: null,
                    thinBackEdge: null,
                    out statement,
                    out next))
            {
                return true;
            }

            // 头/latch 都是无条件跳、条件在体末尾：`goto head` 那块只是 SSA 回边的空壳。
            // 把它剥掉，真正的 latch 是它唯一的条件前驱。continue 会再给这块加前驱。
            if (TryResolveThinLatch(naturalLoop, latchId, exit, out var conditionId, out var thinBack)
                && TryDoWhileFromCondition(
                    naturalLoop,
                    conditionId,
                    exit,
                    latchId,
                    thinBack,
                    out statement,
                    out next))
            {
                return true;
            }
        }
        else if (TryDoWhileFromContinueLatches(naturalLoop, exit, out statement, out next)
                 || TryDoWhileFromThinLatches(naturalLoop, exit, out statement, out next))
        {
            return true;
        }

        var latchList = string.Join(
            ", ",
            naturalLoop.Latches.Order().Select(id => $"B{id}"));
        NoteFailure(
            $"B{naturalLoop.Header} do-while 需要能识别的条件 latch，实际 {naturalLoop.Latches.Count} 个"
            + $"（{latchList}）。");
        return false;
    }

    /// <summary>
    /// 循环里的 <c>continue</c> 是第二条回边，教科书「唯一 latch」会把整段打成 goto。
    /// 仍要求恰好一个带出口的条件 latch，其余回边只能是跳回头的 continue。
    /// </summary>
    private bool TryDoWhileFromContinueLatches(
        NaturalLoop naturalLoop,
        int exit,
        out StructuredStatement statement,
        out int? next)
    {
        statement = StructuredStatementFactory.Block([]);
        next = null;
        var conditionLatches = naturalLoop.Latches
            .Where(id => IsExitingConditionLatch(id, exit, naturalLoop))
            .ToArray();
        if (conditionLatches.Length != 1)
        {
            return false;
        }

        var latchId = conditionLatches[0];
        // 直接跳回头部的回边会绕过 latchId 底部的条件检查；do-while 里的 continue 却先求底部条件，
        // 两者语义不等价（FlowEquivalence 会拒掉并阻止 while (true) 回退）。只要存在绕过 latchId 的其余回边就交回 while (true)。
        if (naturalLoop.Latches.Any(other => other != latchId))
        {
            return false;
        }

        return TryDoWhileFromCondition(
            naturalLoop,
            latchId,
            exit,
            thinLatchId: null,
            thinBackEdge: null,
            out statement,
            out next);
    }

    /// <summary>
    /// continue 跳到空块再回 head，增量也是空回边：两条 latch 都是
    /// <c>b header</c>。条件在增量的前驱上。把空 continue 块当成 continue 跳板，
    /// 增量仍是 IncrementTarget。
    /// </summary>
    private bool TryDoWhileFromThinLatches(
        NaturalLoop naturalLoop,
        int exit,
        out StructuredStatement statement,
        out int? next)
    {
        statement = StructuredStatementFactory.Block([]);
        next = null;
        if (naturalLoop.Latches.Count < 2
            || naturalLoop.Latches.Any(id => !IsThinHeaderBackEdge(naturalLoop, id)))
        {
            return false;
        }

        int? incrementId = null;
        var conditionId = -1;
        StructuredControlFlowEdge? thinBack = null;
        foreach (var latchId in naturalLoop.Latches)
        {
            if (!TryResolveThinLatch(naturalLoop, latchId, exit, out var cond, out var back))
            {
                continue;
            }

            if (incrementId is not null)
            {
                return false;
            }

            incrementId = latchId;
            conditionId = cond;
            thinBack = back;
        }

        if (incrementId is not { } increment || thinBack is null)
        {
            return false;
        }

        // 其他直接跳回 header 的回边会绕过 conditionId 的底部条件；在 do-while 里写成 continue 会变成先测 conditionId，违反语义等价性。
        if (naturalLoop.Latches.Any(other => other != increment))
        {
            return false;
        }

        var trampolines = naturalLoop.Latches
            .Where(id => id != increment)
            .Concat(EmptyHeaderContinueHops(naturalLoop).Where(id => id != increment))
            .ToImmutableHashSet();
        return TryDoWhileFromCondition(
            naturalLoop,
            conditionId,
            exit,
            increment,
            thinBack,
            out statement,
            out next,
            trampolines);
    }

    private bool IsThinHeaderBackEdge(NaturalLoop loop, int latchId)
    {
        var latch = _graph.Nodes[latchId];
        return StructuredStatementFactory.Terminator(latch.Block)
                is SemanticStatement.Branch { TargetBlock: var target }
            && target == loop.Header
            && latch.NormalSuccessors.Length == 1
            && latch.NormalSuccessors[0].Target == loop.Header
            && IsBackEdgePayload(latch);
    }

    /// <summary>
    /// clang 在回边路径上插的空块：从该块沿「空、单后继、环内」走到循环头。
    /// 这是 C++ 后端的稳定形状，跟 Unity / metadata 版本无关；带载荷的 latch
    ///（增量、tail-dup）不收，那些必须走进去才能发出语句。
    /// </summary>
    private const int MaximumHeaderHopLength = 8;

    private ImmutableHashSet<int> EmptyHeaderContinueHops(NaturalLoop loop)
    {
        var hops = new HashSet<int>();
        foreach (var id in loop.Nodes)
        {
            if (id != loop.Header && IsEmptyPathToHeader(id, loop))
            {
                hops.Add(id);
            }
        }

        return hops.ToImmutableHashSet();
    }

    private bool IsEmptyPathToHeader(int start, NaturalLoop loop)
    {
        var seen = new HashSet<int>();
        var current = start;
        for (var hops = 0; hops < MaximumHeaderHopLength; hops++)
        {
            if (current == loop.Header
                || !seen.Add(current)
                || !loop.Nodes.Contains(current)
                || !_graph.Nodes.TryGetValue(current, out var node)
                || node.NormalSuccessors.Length != 1
                || !IsEmptyHopPayload(node))
            {
                return false;
            }

            var dest = node.NormalSuccessors[0].Target;
            if (dest == loop.Header)
            {
                return true;
            }

            current = dest;
        }

        return false;
    }

    private static bool IsEmptyHopPayload(ControlFlowNode node) =>
        StructuredStatementFactory.Payload(node).IsDefaultOrEmpty;

    private void ConsumeUnvisitedHeaderHops(ImmutableHashSet<int> hops)
    {
        foreach (var id in hops)
        {
            if (_visited.Contains(id) || _absorbed.Contains(id))
            {
                continue;
            }

            _absorbed.Add(id);
            if (!_graph.Nodes.TryGetValue(id, out var node))
            {
                continue;
            }

            foreach (var edge in node.NormalSuccessors)
            {
                _coverage.Cover(edge);
            }
        }
    }

    private bool IsEmptyHeaderHopEdge(StructuredControlFlowEdge edge, LoopContext loop) =>
        loop.ContinueTrampolines is { } hops && hops.Contains(edge.Target)
        || edge.Target == loop.Header;

    private static bool IsBreakAction(StructuredStatement? action) =>
        action is StructuredStatement.Break
        || action is StructuredStatement.Block { Statements: [StructuredStatement.Break] };

    private static bool IsBareContinueAction(StructuredStatement? action) =>
        action is StructuredStatement.Continue
        || action is StructuredStatement.Block { Statements: [StructuredStatement.Continue] };

    private bool IsExitingConditionLatch(int latchId, int exit, NaturalLoop loop)
    {
        var node = _graph.Nodes[latchId];
        return StructuredStatementFactory.Terminator(node.Block)
                is SemanticStatement.ConditionalBranch
            && node.NormalSuccessors.Length == 2
            && node.NormalSuccessors.Any(edge => edge.Target == loop.Header)
            && node.NormalSuccessors.Any(edge => edge.Target == exit);
    }

    private bool IsContinueLatch(int latchId, int header, ImmutableHashSet<int> loopNodes)
    {
        var node = _graph.Nodes[latchId];
        var terminator = StructuredStatementFactory.Terminator(node.Block);
        if (terminator is SemanticStatement.Branch { TargetBlock: var target } && target == header)
        {
            return true;
        }

        return terminator is SemanticStatement.ConditionalBranch
            && node.NormalSuccessors.Any(edge => edge.Target == header)
            && node.NormalSuccessors.All(edge =>
                edge.Target == header || loopNodes.Contains(edge.Target));
    }

    /// <summary>
    /// 回边块：终结符是回 head 的直落。载荷可以是 SSA 拷贝，也可以是方法调用——
    /// tail-duplication 常把循环体末尾的 <c>set_enabled</c> 之类抄到回边上。
    /// 循环内带出口的那条前驱才是条件；其余前驱只进 latch。
    /// </summary>
    private bool TryResolveThinLatch(
        NaturalLoop naturalLoop,
        int latchId,
        int exit,
        out int conditionId,
        out StructuredControlFlowEdge thinBackEdge)
    {
        conditionId = -1;
        thinBackEdge = null!;
        var latch = _graph.Nodes[latchId];
        if (StructuredStatementFactory.Terminator(latch.Block)
                is not SemanticStatement.Branch { TargetBlock: var target }
            || target != naturalLoop.Header
            || latch.NormalSuccessors.Length != 1
            || latch.NormalSuccessors[0].Target != naturalLoop.Header
            || !IsBackEdgePayload(latch))
        {
            return false;
        }

        var predecessors = latch.Predecessors
            .Where(edge => naturalLoop.Nodes.Contains(edge.Source) && edge.Source != latchId)
            .Select(edge => edge.Source)
            .Distinct()
            .ToArray();
        // 空回边块若有多条环内前驱（如多回边汇流漏斗 B_continue），其它前驱绕过了底部条件块 conditionId，
        // 绝不可将 conditionId 视作 do-while 底部条件（否则 continue 会误跑 conditionId 改变语义）。
        if (predecessors.Length != 1)
        {
            return false;
        }

        var exiting = predecessors
            .Where(id => PredecessorExitsLoop(id, exit, naturalLoop))
            .ToArray();
        if (exiting.Length != 1)
        {
            return false;
        }

        var candidate = _graph.Nodes[exiting[0]];
        if (StructuredStatementFactory.Terminator(candidate.Block)
                is not SemanticStatement.ConditionalBranch
            || candidate.NormalSuccessors.Length != 2
            || candidate.NormalSuccessors.Count(edge => edge.Target == latchId) != 1)
        {
            return false;
        }

        var outside = candidate.NormalSuccessors.Single(edge => edge.Target != latchId);
        if (outside.Target != exit)
        {
            return false;
        }

        conditionId = exiting[0];
        thinBackEdge = latch.NormalSuccessors.First();
        return true;
    }

    private bool PredecessorExitsLoop(int predecessor, int exit, NaturalLoop loop)
    {
        var node = _graph.Nodes[predecessor];
        return node.NormalSuccessors.Any(edge => edge.Target == exit);
    }

    /// <summary>
    /// 越界检查的 throw 尾巴常被 <see cref="TryEmitSharedExit"/> 抄进 if，只记
    /// <c>_absorbed</c> 不记 <c>_visited</c>。那些块已经被 AbsorbDeadEnd 并进循环，
    /// 不能因此把整段 do-while 打回 goto。
    /// </summary>
    /// <summary>
    /// 环里的块都写出来了。落地点和 catch 体只经异常边可达，也算在内：catch 在循环体里、处理完回到环头时它们是环的节点，
    /// 体归约没把它们收成 try / catch 就是把 catch 丢了。以前只数普通可达的块，头链把 try 的入口当载荷吞掉的形状
    /// （`while (true) { item = contract.ItemContract; try { … } catch { … } }`）照样「收成」，到顶层才发现处理器没人写，整份退回显式控制流。
    /// </summary>
    private bool LoopNodesConsumed(NaturalLoop loop) =>
        loop.Nodes.All(id =>
            _visited.Contains(id)
            || _absorbed.Contains(id)
            || !_graph.ReachableWithExceptions.Contains(id));

    private bool HasUncoveredExceptionEdge(ControlFlowNode node) =>
        node.Successors.Any(edge =>
            edge.Kind == StructuredEdgeKind.Exception
            && !_guardsInFlight.Contains(ControlFlowEdgeIdentity.From(edge))
            && !_coverage.Covered.Contains(ControlFlowEdgeIdentity.From(edge)));

    /// <summary>
    /// φ 拷贝跳板只能是纯搬运（<c>x = y</c>、<c>x = 常量</c>），且不带异常边。<c>i = 1 + i</c>、
    /// 游标步进是循环的递增载荷，把它当跳板吸掉就丢了一轮递增。
    /// </summary>
    private static bool IsPhiCopyPayload(ControlFlowNode node) =>
        node.Block.ExceptionSuccessors.IsDefaultOrEmpty
        && !node.Successors.Any(edge => edge.Kind == StructuredEdgeKind.Exception)
        && StructuredStatementFactory.Payload(node)
            .All(statement => statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local,
                    Value: SemanticExpression.Local
                        or SemanticExpression.Parameter
                        or SemanticExpression.Constant
                        or SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
                }
            });

    /// <summary>
    /// 头部链的载荷原样进 <c>while (true)</c> 体，不会丢，所以比 φ 跳板宽：
    /// <c>x = GetValues(t)</c>、<c>n = arr.Length</c> 这种给条件算值的调用赋值都算，但不能带异常边。
    /// 只挡表达式语句 / 返回等——那说明这块已经是体，不是条件前缀。
    /// </summary>
    private static bool IsHeaderPrefixPayload(ControlFlowNode node) =>
        node.Block.ExceptionSuccessors.IsDefaultOrEmpty
        && !node.Successors.Any(edge => edge.Kind == StructuredEdgeKind.Exception)
        && StructuredStatementFactory.Payload(node)
            .All(statement => statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign or SemanticStatement.StoreIntrinsic
            });

    /// <summary>
    /// 回边可以比头部链更肥：头部链若收进 <c>yield.return</c> / 调用会把循环体当成条件前缀。
    /// 回边只要求「做完就跳回头」，调用是 tail-duplication 的常见产物。
    /// 受异常处理器保护的块（带 LSDA 异常边）不算：它的语句属于一个 try，原样抄成回边载荷，
    /// try 就再也拼不出来，处理器整段丢失（<c>foreach { try { a(); } catch { … } }</c> 的头链形状）。
    /// </summary>
    private static bool IsBackEdgePayload(ControlFlowNode latch) =>
        latch.Block.ExceptionSuccessors.IsDefaultOrEmpty
        && StructuredStatementFactory.Payload(latch)
            .All(statement => statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                    or SemanticStatement.StoreIntrinsic
                    or SemanticStatement.Expression
            });

    private bool TryDoWhileFromCondition(
        NaturalLoop naturalLoop,
        int latchId,
        int exit,
        int? thinLatchId,
        StructuredControlFlowEdge? thinBackEdge,
        out StructuredStatement statement,
        out int? next,
        ImmutableHashSet<int>? continueTrampolines = null)
    {
        statement = StructuredStatementFactory.Block([]);
        next = null;
        var latch = _graph.Nodes[latchId];
        if (StructuredStatementFactory.Terminator(latch.Block)
                is not SemanticStatement.ConditionalBranch branch)
        {
            return false;
        }

        var continueTarget = thinLatchId ?? naturalLoop.Header;
        var backEdges = latch.NormalSuccessors
            .Where(edge => edge.Target == continueTarget)
            .ToArray();
        var outsideEdges = latch.NormalSuccessors
            .Where(edge => edge.Target == exit)
            .ToArray();
        if (backEdges.Length != 1
            || outsideEdges.Length != 1
            || latch.NormalSuccessors.Length != 2)
        {
            return false;
        }

        var back = backEdges[0];
        var outside = outsideEdges[0];
        // 薄 latch 上的载荷会被拼到体末、条件之前：出环那条路也会多跑一遍，路径核对按句比，哪怕只是回边拷贝也判不等价，
        // 整份区域归约就被丢弃。带载荷的薄 latch 不收成 do-while，留给 while (true) { …; if (!c) break; 载荷; } 那条路。
        if (thinLatchId is { } thinLatch
            && StructuredStatementFactory.Payload(_graph.Nodes[thinLatch]).Any(item => !StructuredContinuation.IsInvisible(item)))
        {
            return false;
        }

        var bodyNodes = naturalLoop.Nodes.Remove(latchId);
        if (thinLatchId is { } thinId)
        {
            bodyNodes = bodyNodes.Remove(thinId);
        }

        if (continueTrampolines is { } extraLatches)
        {
            foreach (var trampoline in extraLatches)
            {
                bodyNodes = bodyNodes.Remove(trampoline);
            }
        }

        StructuredStatement.Block body;
        if (latchId == naturalLoop.Header)
        {
            if (naturalLoop.Nodes.Count != 1 || thinLatchId is not null || !_visited.Add(latchId))
            {
                return false;
            }

            body = StructuredStatementFactory.Block(
                StructuredStatementFactory.Payload(latch));
        }
        else
        {
            var latchPayload = StructuredStatementFactory.Payload(latch);
            ImmutableArray<StructuredStatement> incrementPayload = [];
            var context = new LoopContext(
                naturalLoop.Nodes,
                latchId,
                exit,
                latchPayload,
                naturalLoop.Header,
                thinLatchId,
                incrementPayload,
                continueTrampolines);
            if (!TrySequence(
                    naturalLoop.Header,
                    latchId,
                    bodyNodes,
                    context,
                    naturalLoop.Header,
                    out body,
                    out _)
                || !_visited.Add(latchId))
            {
                return false;
            }
        }

        if (thinLatchId is { } visitedThin && !_visited.Add(visitedThin))
        {
            return false;
        }

        if (continueTrampolines is { } visitedTrampolines)
        {
            foreach (var trampoline in visitedTrampolines)
            {
                if (!_visited.Add(trampoline))
                {
                    return false;
                }

                foreach (var edge in _graph.Nodes[trampoline].NormalSuccessors)
                {
                    _coverage.Cover(edge);
                }
            }
        }

        _coverage.Cover(back);
        _coverage.Cover(outside);
        if (thinBackEdge is { } thinBack)
        {
            _coverage.Cover(thinBack);
        }

        if (!LoopNodesConsumed(naturalLoop))
        {
            return false;
        }

        var condition = back.Kind == StructuredEdgeKind.True
            ? branch.Condition
            : StructuredStatementFactory.Negate(branch.Condition);
        statement = new StructuredStatement.DoWhile(
            body,
            condition,
            StructuredStatementFactory.NodeEvidence(latch));
        next = exit;
        return true;
    }

    private bool TryLoopConditional(
        SemanticStatement.ConditionalBranch branch,
        StructuredControlFlowEdge trueEdge,
        StructuredControlFlowEdge falseEdge,
        LoopContext? loop,
        ImmutableHashSet<int> allowed,
        int? stop,
        ICollection<StructuredStatement> statements,
        out int? next,
        out bool handled)
    {
        next = null;
        handled = false;
        if (loop is null)
        {
            return true;
        }

        // 菱形 `if (c) x = a; else x = b;` 汇在本区域的 stop（do-while 的条件块）上：一臂若按 φ 拷贝跳板收成
        // `x = a; <条件块载荷>; continue;`，另一臂落到体末再写一遍载荷，条件块就抄成了两份
        // （RopeVisual.SeedPositionsIfNeeded，越界检查折掉之后条件块直接接在菱形后面）。两臂都是只落到 stop 的单块时，
        // 那就是普通的 if / else，交给汇合点归约，载荷只在体末写一次。
        if (stop is { } joinAtStop
            && (IsPhiCopyContinueHop(trueEdge.Target, loop) || IsPhiCopyContinueHop(falseEdge.Target, loop))
            && IsArmIntoStop(trueEdge.Target, joinAtStop, allowed)
            && IsArmIntoStop(falseEdge.Target, joinAtStop, allowed))
        {
            return true;
        }

        // 一臂落到 φ 拷贝跳板（几句赋值后进 continue 落点），而那块正是这颗 if 两臂的汇合点（另一臂也必经它）：
        // 它是本区域里的普通汇合，`if (HaveUIInputFromJoystick()) { … } showInfo = false;`，不是 `{ showInfo = false; continue; }`。
        // 按 continue 收走它，另一臂走到同一块时它已被吸收、抄不出来，整条臂退回 goto 和标志（game_9 Tutorial.TutorialBase 的 case 63）。
        if ((IsPhiCopyContinueHop(trueEdge.Target, loop) || IsPhiCopyContinueHop(falseEdge.Target, loop))
            && _analysis.NearestCommonPostDominator(trueEdge.Target, falseEdge.Target) is { } hopJoin
            && (hopJoin == trueEdge.Target || hopJoin == falseEdge.Target)
            && allowed.Contains(hopJoin)
            && !_visited.Contains(hopJoin)
            && !_absorbed.Contains(hopJoin))
        {
            return true;
        }

        var trueAction = LoopAction(trueEdge, loop, stop);
        var falseAction = LoopAction(falseEdge, loop, stop);
        if (trueAction is null && falseAction is null)
        {
            return loop.Nodes.Contains(trueEdge.Target)
                && loop.Nodes.Contains(falseEdge.Target);
        }

        if (trueAction is null && !IsFallthrough(trueEdge.Target, stop, allowed)
            || falseAction is null && !IsFallthrough(falseEdge.Target, stop, allowed))
        {
            return false;
        }

        _coverage.Cover(trueEdge);
        _coverage.Cover(falseEdge);
        handled = true;
        // `if (c) break;` 之后落到回边：回边是隐式 continue，不能收成
        // `if (c) break; else continue;`（RecoversWhileBreakAndContinue）。
        // 带增量载荷的 continue 不是隐式回边，仍走 if/else。
        if (IsBreakAction(trueAction)
            && IsBareContinueAction(falseAction)
            && IsEmptyHeaderHopEdge(falseEdge, loop))
        {
            falseAction = null;
        }
        else if (IsBreakAction(falseAction)
            && IsBareContinueAction(trueAction)
            && IsEmptyHeaderHopEdge(trueEdge, loop))
        {
            trueAction = null;
        }

        if (trueAction is not null && falseAction is not null)
        {
            statements.Add(new StructuredStatement.If(
                branch.Condition,
                StructuredStatementFactory.Block([trueAction]),
                StructuredStatementFactory.Block([falseAction]),
                branch.Evidence));
            return true;
        }

        if (trueAction is not null)
        {
            statements.Add(new StructuredStatement.If(
                branch.Condition,
                StructuredStatementFactory.Block([trueAction]),
                null,
                branch.Evidence));
            next = falseEdge.Target;
            return true;
        }

        statements.Add(new StructuredStatement.If(
            StructuredStatementFactory.Negate(branch.Condition),
            StructuredStatementFactory.Block([falseAction!]),
            null,
            branch.Evidence));
        next = trueEdge.Target;
        return true;
    }

    private static bool IsFallthrough(
        int target,
        int? stop,
        ImmutableHashSet<int> allowed) =>
        target == stop || allowed.Contains(target);

    /// <summary>菱形的一臂：区域内、只有一条普通后继且就是 stop、没有异常边的单块。</summary>
    private bool IsArmIntoStop(int target, int stop, ImmutableHashSet<int> allowed) =>
        target != stop
        && allowed.Contains(target)
        && !_visited.Contains(target)
        && _graph.Nodes.TryGetValue(target, out var node)
        && node.NormalSuccessors is [{ Target: var only }]
        && only == stop
        && node.Block.ExceptionSuccessors.IsDefaultOrEmpty
        && node.Predecessors.Length == 1;

    private StructuredStatement? LoopAction(
        StructuredControlFlowEdge edge,
        LoopContext loop,
        int? stop)
    {
        if (stop is { } stopId && edge.Target == stopId)
        {
            return null;
        }

        // 多出口循环的次要续流：写成显式 goto，标签由外层区域在走到那块时发。
        // 放在最前面：这些边已经确定不是本循环的 break/continue，别让后面的
        // φ 拷贝跳板判据把它们收成 continue。
        if (loop.ExtraExits is { } extraExits && extraExits.Contains(edge.Target))
        {
            return new StructuredStatement.Goto($"B{edge.Target}", edge.Evidence);
        }

        if (loop.IncrementTarget is { } increment && edge.Target == increment)
        {
            return loop.IncrementPrelude.IsDefaultOrEmpty
                ? new StructuredStatement.Continue(edge.Evidence)
                : StructuredStatementFactory.Block(
                    loop.IncrementPrelude.Append(
                        new StructuredStatement.Continue(edge.Evidence)));
        }

        if (loop.ContinueTrampolines is { } trampolines && trampolines.Contains(edge.Target))
        {
            return new StructuredStatement.Continue(edge.Evidence);
        }

        if (edge.Target == loop.ContinueTarget)
        {
            return loop.ContinuePrelude.IsEmpty
                ? new StructuredStatement.Continue(edge.Evidence)
                : StructuredStatementFactory.Block(
                    loop.ContinuePrelude.Append(
                        new StructuredStatement.Continue(edge.Evidence)));
        }

        if (edge.Target == loop.Header && edge.Target != loop.ContinueTarget)
        {
            return new StructuredStatement.Continue(edge.Evidence);
        }

        if (IsPhiCopyContinueHop(edge.Target, loop))
        {
            // 跳板上的 φ 拷贝 / 常量赋值（`x = 0; continue;`）要跟着 continue 走；跳板落到
            // 条件块或增量块时，那边的载荷（i++）同样要先写，否则 do-while 的 continue 会跳过它。
            var hop = _graph.Nodes[edge.Target];
            var next = hop.NormalSuccessors[0].Target;
            var prelude = next == loop.ContinueTarget
                ? loop.ContinuePrelude
                : loop.IncrementTarget is { } incrementBlock && next == incrementBlock && !loop.IncrementPrelude.IsDefaultOrEmpty
                    ? loop.IncrementPrelude
                    : [];
            return StructuredStatementFactory.Block([
                .. StructuredStatementFactory.Payload(hop),
                .. prelude,
                new StructuredStatement.Continue(edge.Evidence)
            ]);
        }

        // 多层空跳板不在这里沿链走、也不在这里记账。空 hop 由
        // <see cref="EmptyHeaderContinueHops"/> 在已经确认的 while/do-while
        // 上登记成 ContinueTrampolines；共享 hop 等体归约成功后再消费。
        // 独占空出口 hop 同样：只认、不在这里吸收。
        return edge.Target == loop.Exit
            ? LoopExitTransfer(loop, edge.Evidence)
            : null;
    }

    /// <summary>
    /// continue 常先落到 SSA φ 拷贝再进增量 / 条件块，不是空跳板也不是增量本身。
    /// 不认的话，<c>if (i &lt;= end) continue;</c> 会按普通 if 找汇合点，throw 边把死后支配点掏空。
    /// </summary>
    private bool IsPhiCopyContinueHop(int target, LoopContext loop)
    {
        if (target == loop.ContinueTarget
            || target == loop.Header
            || target == loop.IncrementTarget
            || loop.ContinueTrampolines is { } known && known.Contains(target)
            || !_graph.Nodes.TryGetValue(target, out var node)
            || node.NormalSuccessors.Length != 1
            || !IsPhiCopyPayload(node)
            || StructuredStatementFactory.Payload(node).Length == 0)
        {
            return false;
        }

        var next = node.NormalSuccessors[0].Target;
        return next == loop.ContinueTarget
            || next == loop.IncrementTarget
            || next == loop.Header
            || loop.ContinueTrampolines is { } hops && hops.Contains(next);
    }

    private bool TryEmitPhiCopyContinueHop(
        int id,
        int? stop,
        LoopContext loop,
        ICollection<StructuredStatement> statements,
        out bool reachedStop)
    {
        reachedStop = false;
        if (!IsPhiCopyContinueHop(id, loop))
        {
            return false;
        }

        var hop = _graph.Nodes[id];
        var next = hop.NormalSuccessors[0].Target;
        foreach (var item in StructuredStatementFactory.Payload(hop))
        {
            statements.Add(item);
        }

        if (stop is { } stopId && next == stopId)
        {
            AppendContinuePrelude(stopId, loop, statements);
            reachedStop = true;
            return true;
        }

        var prelude = next == loop.ContinueTarget
            ? loop.ContinuePrelude
            : loop.IncrementTarget is { } incrementBlock && next == incrementBlock && !loop.IncrementPrelude.IsDefaultOrEmpty
                ? loop.IncrementPrelude
                : [];
        foreach (var item in prelude)
        {
            statements.Add(item);
        }

        statements.Add(new StructuredStatement.Continue(hop.NormalSuccessors[0].Evidence));
        return true;
    }

    private void AbsorbContinueHop(int target, LoopContext loop)
    {
        if (!IsPhiCopyContinueHop(target, loop)
            || !_graph.Nodes.TryGetValue(target, out var node))
        {
            return;
        }

        _visited.Add(target);
        _absorbed.Add(target);
        foreach (var edge in node.NormalSuccessors)
        {
            _coverage.Cover(edge);
        }
    }
}
