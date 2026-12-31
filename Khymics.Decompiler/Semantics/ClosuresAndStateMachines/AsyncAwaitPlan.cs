using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 按协议锚规划 <c>MoveNext</c> 里的每一个 await。awaiter 的 <c>GetAwaiter</c> / <c>IsCompleted</c> / <c>GetResult</c> 都可能被
/// 内联成任意形状（值类型 awaiter、接口调用、字段读），调用名靠不住；内联消不掉的只有 Roslyn 协议写在 MoveNext 自己身上的副作用：
/// <c>state = k</c>、<c>&lt;&gt;u__N</c> 的写、以状态机自身为实参的 <c>Await*OnCompleted</c>、恢复块里的 <c>state = -1</c>。
///
/// 对每个挂起点 k：
/// <list type="number">
/// <item>挂起链：从 <c>state = k</c> 起，按效果证明只有协议存储写和一次 Await*OnCompleted，然后 return。</item>
/// <item>恢复块：把分发按 state = k 求值，第一个写 <c>state = -1</c> 的块；它的后继（穿过 φ 拷贝块）是汇合点 J。</item>
/// <item>完成测试：从挂起链往回长。一个条件块算完成测试，要求一条边进挂起区、另一条边到 J，而且条件只由 awaitable / awaiter 向前推出；
/// 用户的 <c>if (flag) await 内联的Yield</c> 条件读的是用户数据，不算，await 就落在那条分支里。</item>
/// <item>被 await 的值：<c>GetAwaiter</c> 调用的接收者；否则是测试 / 挂起链读到的、类型按元数据声明了返回这个 awaiter 的 <c>GetAwaiter()</c> 的值。</item>
/// <item>结果切片：从 J 起，读 awaiter 存储的语句归协议（内联的 GetResult）。结果值在切片之外才被读，读它的语句是用户代码，切片停在那里。</item>
/// </list>
/// </summary>
internal sealed class AsyncAwaitPlan
{
    private static readonly bool Trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ASYNC") == "1";

    /// <summary>一次 await：在 <see cref="Head"/> 块的 <see cref="Anchor"/> 处放 <c>await</c>，然后跳到 <see cref="Continuation"/>。</summary>
    public sealed class Site
    {
        public required int State { get; init; }
        public required int Head { get; init; }
        public required SemanticStatement Anchor { get; init; }
        public required int Continuation { get; init; }
        public required SemanticExpression Awaitable { get; init; }

        /// <summary>切片里定义的局部：哪个在切片之外被读，哪个就是 await 的结果。</summary>
        public required HashSet<int> Defined { get; init; }

        /// <summary>await 可能抛出的落地点：测试区与切片里所有块的异常边之并。</summary>
        public required ImmutableArray<int> Exceptions { get; init; }
    }

    private readonly Dictionary<SemanticStatement, Site> _anchors = new(ReferenceEqualityComparer.Instance);

    /// <summary>规划时认定属于协议的语句（内联的 IsCompleted / GetResult 等），重建时跳过。</summary>
    public HashSet<SemanticStatement> Excised { get; } = new(ReferenceEqualityComparer.Instance);

    /// <summary>切片里按 awaiter 分叉的条件：两臂都是内联的 GetResult，重建时直接跳到汇合点。</summary>
    public Dictionary<SemanticStatement, int> SliceJumps { get; } = new(ReferenceEqualityComparer.Instance);

    /// <summary>保留臂里直接读 <c>awaiter.task.result</c> 子字段时，用单颗 await 结果局部代换整颗结果字段读（块号 → (原字段读, 结果局部)）。</summary>
    public Dictionary<int, (SemanticExpression Target, SemanticExpression.Local Replacement)> ResultSubstitutions { get; } = [];

    /// <summary>规划阶段需要原地改写的语句（如 ARM64 x8 间接返回 awaitable 中间夹有副作用时，将 <c>expr Foo()[sret: t]</c> 改为 <c>task = Foo()</c>）。</summary>
    public Dictionary<SemanticStatement, SemanticStatement> StatementReplacements { get; } = new(ReferenceEqualityComparer.Instance);

    /// <summary>规划阶段合成的局部最大编号（供重建期 <c>HoistedLocals</c> 避开，防止 ID 碰撞）。</summary>
    internal static bool SameGetResultCall(SemanticExpression node, SemanticExpression target)
    {
        if (ReferenceEquals(node, target))
        {
            return true;
        }

        if (node is SemanticExpression.Call a && target is SemanticExpression.Call b)
        {
            return string.Equals(a.Method?.Name ?? a.DisplayName, b.Method?.Name ?? b.DisplayName, StringComparison.Ordinal)
                && a.Arguments.Length == b.Arguments.Length
                && ((a.Receiver is null && b.Receiver is null)
                    || (a.Receiver is { } ar && b.Receiver is { } br && SemanticDefinitions.StructurallyEqual(ar, br)))
                && a.Arguments.Zip(b.Arguments, SemanticDefinitions.StructurallyEqual).All(eq => eq);
        }

        return SemanticDefinitions.StructurallyEqual(node, target);
    }

    public int MaxSynthesizedLocalId
    {
        get
        {
            var max = ResultSubstitutions.Count == 0
                ? -1
                : ResultSubstitutions.Values.Max(entry => entry.Replacement.Id);
            foreach (var replacement in StatementReplacements.Values)
            {
                if (replacement is SemanticStatement.Assign { Target: SemanticExpression.Local loc } && loc.Id > max)
                {
                    max = loc.Id;
                }
            }

            return max;
        }
    }

    /// <summary>awaiter 存储的局部：写它们的语句在没有别人读时一并摘掉。</summary>
    public HashSet<int> AwaiterLocals { get; } = [];

    /// <summary>是否在规划中切除了由 <c>GetAwaiter()</c> 定义的 awaiter 局部：切除后在存活图中不得再留未定义的 awaiter 读取。</summary>
    public bool HasExcisedGetAwaiter { get; private set; }

    public IReadOnlyList<Site> Sites => [.. _anchors.Values];

    public Site? SiteAt(SemanticStatement statement) => _anchors.GetValueOrDefault(statement);

    public static AsyncAwaitPlan? Build(
        SemanticMethod moveNext,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IInstanceFieldLookup? fields,
        ISwitchStructureProvider? switches,
        out string? reject)
    {
        reject = null;
        var plan = new AsyncAwaitPlan();
        var builder = new Builder(moveNext, blocks, fields, switches, plan);
        foreach (var block in moveNext.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                // Roslyn 给普通 await 分配 state >= 0，给 IAsyncEnumerable<T> 中 finally/DisposeAsync 内的 await 分配负状态（-4, -5, ...）；
                // 仅跳过运行态 -1、完成态 -2 与异步迭代器初始态 -3。
                if (AsyncStateMachineGraph.StateWritten(block.Statements[index]) is not { } state || state is -1 or -2 or -3)
                {
                    continue;
                }

                if (!builder.Add(block, index, state, out reject))
                {
                    return null;
                }
            }
        }

        return builder.Finish(out reject) ? plan : null;
    }

    private sealed class Builder(
        SemanticMethod moveNext,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IInstanceFieldLookup? fields,
        ISwitchStructureProvider? switches,
        AsyncAwaitPlan plan)
    {
        private readonly Dictionary<int, List<int>> _predecessors = Predecessors(moveNext, switches);
        private readonly HashSet<int> _sliceBlocks = [];
        private readonly HashSet<int> _protocolEdges = [];

        /// <summary>按 state 分发进恢复块的那条边（分发块 → 恢复块）：恢复块里有被摘的前缀时，只有这条边进来才算协议路径。</summary>
        private readonly HashSet<(int From, int To)> _protocolEntries = [];
        private readonly Dictionary<int, int> _postDominators = PostDominators(moveNext, switches);
        private readonly Dictionary<int, List<SemanticExpression>> _definitions = AllDefinitions(moveNext);
        private readonly HashSet<int> _following = [];
        private int _nextSynthLocal = NextLocalId(moveNext);

        public bool Add(SemanticBlock suspend, int stateIndex, int state, out string? reject)
        {
            reject = null;
            if (!AsyncStateMachineGraph.IsProvenSuspendChain(blocks, suspend.Id, stateIndex, state, fields))
            {
                // 没有 Await*OnCompleted 跟着的 state 写不是挂起点（写回折叠配错字段留下的假写）；有却证不出，形状不认识，不能摘。
                if (!AsyncStateMachineGraph.ReachesBuilderAwait(blocks, suspend.Id))
                {
                    return true;
                }

                reject = "unproven-suspension";
                return false;
            }

            var awaiterLocals = new HashSet<int>();
            CollectSuspendFacts(suspend, stateIndex, awaiterLocals, out var awaiterType, out var payloads);
            // 恢复块只是佐证和 awaiter 局部的来源：分发解不开（表没解出来）时完成测试只看条件。
            var resumeBlocks = FindResume(state, out var dispatchedFrom);
            int? resume = resumeBlocks.Count > 0 ? resumeBlocks[^1] : null;
            foreach (var resumed in resumeBlocks)
            {
                CollectResumeFacts(resumed, awaiterLocals, ref awaiterType);
            }

            CloseOverCopies(awaiterLocals, awaiterType);
            CollectUnassignedAwaiterAliases(awaiterLocals, awaiterType);
            plan.AwaiterLocals.UnionWith(awaiterLocals);
            var facts = new AwaitFacts(awaiterLocals, awaiterType, payloads);

            var resumeChain = resume is { } target ? ResumeChain(target) : [];
            var region = GrowTestRegion(suspend.Id, resumeChain, facts);
            if (region is null)
            {
                reject = "multiple-test-entries";
                return false;
            }

            if (Trace)
            {
                Console.Error.WriteLine($"[async-plan] state={state} suspend=B{suspend.Id} resume=B{resume?.ToString() ?? "?"} join=[{string.Join(",", resumeChain)}] head=B{region.Head} region=[{string.Join(",", region.Blocks.Order())}] awaiter=[{string.Join(",", awaiterLocals.Order())}] type={awaiterType}");
            }

            var head = suspend.Id;
            SemanticStatement anchor = suspend.Statements[stateIndex];
            int? continuation = resumeChain.Count > 0 ? resumeChain[^1] : null;
            var exceptions = new HashSet<int>(suspend.ExceptionSuccessors);
            var tests = new List<SemanticExpression>();
            if (region.Head != suspend.Id && blocks[region.Head].Statements[^1] is SemanticStatement.ConditionalBranch test)
            {
                head = region.Head;
                anchor = test;
                continuation = !region.Blocks.Contains(test.TrueBlock) ? test.TrueBlock
                    : !region.Blocks.Contains(test.FalseBlock) ? test.FalseBlock
                    : continuation;
                if (continuation is null)
                {
                    var regionExits = region.Blocks
                        .SelectMany(id => NormalSuccessors(moveNext, blocks[id], switches))
                        .Distinct()
                        .Where(succ => !region.Blocks.Contains(succ))
                        .ToList();
                    if (regionExits is [var uniqueExit])
                    {
                        continuation = uniqueExit;
                    }
                }
                var definitions = new HashSet<SemanticStatement>(ReferenceEqualityComparer.Instance);
                IsDerived(test.Condition, blocks[head], blocks[head].Statements.Length - 1, facts, definitions, 0, region.Blocks);
                plan.Excised.UnionWith(definitions);
                foreach (var id in region.Blocks)
                {
                    _protocolEdges.Add(id);
                    exceptions.UnionWith(blocks[id].ExceptionSuccessors);
                    if (blocks[id].Statements[^1] is SemanticStatement.ConditionalBranch branch)
                    {
                        tests.Add(branch.Condition);
                        foreach (var edge in new[] { branch.TrueBlock, branch.FalseBlock })
                        {
                            if (!region.Blocks.Contains(edge))
                            {
                                _protocolEdges.UnionWith(Chain(edge));
                            }
                        }
                    }
                }

                // 倒着找 awaitable：入口的测试优先。
                tests.Remove(test.Condition);
                tests.Add(test.Condition);
            }
            else if (continuation is null
                && region.Head == suspend.Id
                && resume is { } resumedAlone
                && dispatchedFrom is { } dispatch
                && TakeResumePrefix(blocks[resumedAlone].Statements) is { Count: > 0 } prefix)
            {
                // 挂起是无条件的：awaiter 的 IsCompleted 内联后恒为 false（YieldAwaitable、Task.Yield 的 awaiter），clang 把完成测试连同
                // 完成路径一起删了；恢复块又不以跳转收尾。await 之后的代码只在恢复路径上，紧接在恢复块的协议前缀
                // （清 <>u__N、写 state、把 <>u__N 读进局部）后面：续点就是恢复块，前缀摘掉，分发进它的那条边是协议边。
                plan.Excised.UnionWith(prefix);
                _sliceBlocks.Add(resumedAlone);
                _protocolEntries.Add((dispatch, resumedAlone));
                continuation = resumedAlone;
            }

            if (continuation is not { } next)
            {
                reject = "no-completion-edge";
                return false;
            }

            if (FindAwaitable(head, anchor, tests, facts, exceptions) is not { } awaitable)
            {
                reject = $"awaitable-not-found state={state} head=B{head}";
                return false;
            }

            facts = facts with { AwaitableType = AsyncStateMachineGraph.TypeOf(awaitable) };

            // 切片从恢复路径与完成路径的汇合点开始：两边各自的 φ 拷贝块不算。
            var completedChain = Chain(next);
            var start = completedChain.FirstOrDefault(resumeChain.Contains, completedChain[^1]);
            var defined = new HashSet<int>();
            if (!TrySlice(start, facts, defined, exceptions, out reject))
            {
                return false;
            }

            _protocolEdges.UnionWith(resumeBlocks);
            _protocolEdges.UnionWith(resumeChain.TakeWhile(id => id != start));
            if (resume is { } resId)
            {
                _protocolEntries.Add((resId, start));
                foreach (var chainId in resumeChain)
                {
                    if (chainId != start)
                    {
                        _protocolEntries.Add((chainId, start));
                    }
                }
            }

            _protocolEdges.Add(head);
            plan._anchors[anchor] = new Site
            {
                State = state,
                Head = head,
                Anchor = anchor,
                Continuation = next,
                Awaitable = awaitable,
                Defined = defined,
                Exceptions = [.. exceptions.Order()]
            };
            return true;
        }

        /// <summary>切片有语句被摘时，它所在的块只能从协议边进来；否则别的路径也走这段代码，不能摘。</summary>
        public bool Finish(out string? reject)
        {
            reject = null;
            var completionEdges = new HashSet<int>(_protocolEdges);
            foreach (var site in plan._anchors.Values)
            {
                completionEdges.UnionWith(Chain(site.Continuation));
            }

            foreach (var id in _sliceBlocks)
            {
                if (!blocks.TryGetValue(id, out var block)
                    || !block.Statements.Any(plan.Excised.Contains))
                {
                    continue;
                }

                if (_predecessors.GetValueOrDefault(id)?.FirstOrDefault(predecessor =>
                        !_sliceBlocks.Contains(predecessor) && !completionEdges.Contains(predecessor) && !_protocolEntries.Contains((predecessor, id)), -1)
                    is { } outsider and >= 0)
                {
                    reject = $"slice-shared-with-user-path B{id}<-B{outsider}";
                    return false;
                }
            }

            return true;
        }

        // ---------------------------------------------------------------- 恢复

        /// <summary>
        /// 把分发按 <c>state = k</c> 求值，走到恢复前缀（清 <c>&lt;&gt;u__N</c> / 读出 awaiter / 写 <c>state = -1</c>）；
        /// 完全共享泛型或带写屏障的代码里清 <c>&lt;&gt;u__N</c> 与 <c>state = -1</c> 常落在连续两块，返回整段恢复块序列，
        /// 末尾那块的后继才是真正的汇合点。<paramref name="dispatchedFrom"/> 是分发进首块的那一块。
        /// </summary>
        private List<int> FindResume(int state, out int? dispatchedFrom)
        {
            dispatchedFrom = null;
            var stateLocals = new HashSet<int>();
            var knownLocals = new Dictionary<int, long>();
            var current = moveNext.EntryBlockId;
            int? previous = null;
            var seen = new HashSet<int>();
            while (seen.Add(current) && blocks.TryGetValue(current, out var block))
            {
                int? next = null;
                foreach (var statement in block.Statements)
                {
                    if (AsyncStateMachineGraph.StateWritten(statement) == -1
                        || IsAwaiterResumeTransfer(statement))
                    {
                        dispatchedFrom = previous;
                        return CollectResumeBlockChain(current, seen);
                    }

                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local targetLocal, Value: var rhs })
                    {
                        if (AsyncStateMachineGraph.IsDirectStateCopy(rhs, stateLocals))
                        {
                            stateLocals.Add(targetLocal.Id);
                            knownLocals[targetLocal.Id] = state;
                        }
                        else if (AsyncStateMachineGraph.EvaluateKnownInt(rhs, stateLocals, state, knownLocals) is { } evaluated)
                        {
                            if (SemanticConstants.TryInt64(rhs, out _) && (int)evaluated == state)
                            {
                                stateLocals.Add(targetLocal.Id);
                            }
                            else
                            {
                                stateLocals.Remove(targetLocal.Id);
                            }

                            knownLocals[targetLocal.Id] = evaluated;
                        }
                        else
                        {
                            stateLocals.Remove(targetLocal.Id);
                            knownLocals.Remove(targetLocal.Id);
                        }

                        continue;
                    }

                    switch (statement)
                    {
                        case SemanticStatement.Branch jump:
                            next = jump.TargetBlock;
                            break;
                        case SemanticStatement.ConditionalBranch branch:
                            if ((!AsyncStateMachineGraph.ReadsState(branch.Condition, stateLocals)
                                    && !AsyncStateMachineGraph.ReadsKnownLocal(branch.Condition, knownLocals))
                                || AsyncStateMachineGraph.EvaluateWithKnownLocals(branch.Condition, stateLocals, state, knownLocals) is not { } taken)
                            {
                                return [];
                            }

                            next = taken ? branch.TrueBlock : branch.FalseBlock;
                            break;
                        case SemanticStatement.IndirectBranch:
                            next = AsyncStateMachineGraph.TableTarget(moveNext, block, switches, stateLocals, state, knownLocals);
                            if (next is null)
                            {
                                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_ASYNC") == "1")
                                {
                                    var sw = switches?.GetSwitch(moveNext, block);
                                    Console.Error.WriteLine(
                                        $"[async-plan]   B{block.Id} state={state}: IndirectBranch failed, sw={(sw is null ? "null" : SemanticDump.Expression(sw.Selector))}, reject={ClosureSwitchHelper.GetLastRejectReason(switches)}");
                                }

                                return [];
                            }

                            break;
                        case SemanticStatement.Return or SemanticStatement.Throw:
                            return [];
                    }
                }

                if (next is not { } target)
                {
                    return [];
                }

                previous = current;
                current = target;
            }

            return [];
        }

        /// <summary>从首个恢复块沿无条件跳转吸收后续纯恢复块（如前块清 <c>&lt;&gt;u__N</c>、后块写 <c>state = -1</c>），写完 <c>state = -1</c> 即止。</summary>
        private List<int> CollectResumeBlockChain(int first, HashSet<int> visited)
        {
            var chain = new List<int> { first };
            var pendingTrampolines = new List<int>();
            var current = first;
            var resumeLocals = new HashSet<int>();
            while (chain.Count + pendingTrampolines.Count < blocks.Count
                && blocks.TryGetValue(current, out var block)
                && !block.Statements.Any(statement => AsyncStateMachineGraph.StateWritten(statement) == -1)
                && IsResumePrefixBlock(block, resumeLocals)
                && block.Statements.LastOrDefault() is SemanticStatement.Branch jump
                && blocks.TryGetValue(jump.TargetBlock, out var next)
                && visited.Add(jump.TargetBlock))
            {
                var hasResumeWork = next.Statements.Any(statement =>
                    AsyncStateMachineGraph.StateWritten(statement) == -1
                    || IsAwaiterResumeTransfer(statement, resumeLocals));
                if (hasResumeWork)
                {
                    chain.AddRange(pendingTrampolines);
                    pendingTrampolines.Clear();
                    chain.Add(jump.TargetBlock);
                    current = jump.TargetBlock;
                    continue;
                }

                if (IsResumePrefixBlock(next, resumeLocals))
                {
                    pendingTrampolines.Add(jump.TargetBlock);
                    current = jump.TargetBlock;
                    continue;
                }

                break;
            }

            return chain;
        }

        private static bool IsResumePrefixBlock(SemanticBlock block, HashSet<int> resumeLocals)
        {
            for (var index = 0; index < block.Statements.Length - 1; index++)
            {
                if (!IsResumePrefix(block.Statements[index], resumeLocals))
                {
                    return false;
                }
            }

            return true;
        }

        private static List<SemanticStatement> TakeResumePrefix(ImmutableArray<SemanticStatement> statements)
        {
            var prefix = new List<SemanticStatement>();
            var resumeLocals = new HashSet<int>();
            foreach (var statement in statements)
            {
                if (!IsResumePrefix(statement, resumeLocals))
                {
                    break;
                }

                prefix.Add(statement);
            }

            return prefix;
        }

        /// <summary>
        /// Clang 在 try/finally 或单挂起点状态机里常死存储消除恢复块中的 <c>this.&lt;&gt;1__state = -1</c>，
        /// 仅留下从 <c>this.&lt;&gt;u__N</c> 取回 awaiter（含多字段值类型 awaiter 经临时局部逐字段拷贝进目标局部）或清零 <c>this.&lt;&gt;u__N</c> 的无副作用赋值；
        /// 分发路径上首次出现这种协议迁移的块同样是恢复块。
        /// </summary>
        private static bool IsAwaiterResumeTransfer(SemanticStatement statement, HashSet<int>? resumeLocals = null)
        {
            if (statement is not SemanticStatement.Assign { Target: var target, Value: var value }
                || !IsSideEffectFreeOrValueCopy(value))
            {
                return false;
            }

            if (target is SemanticExpression.Field targetField && IsAwaiterField(targetField))
            {
                return true;
            }

            if (LocalStorageWritten(statement) is not { } written)
            {
                return false;
            }

            if (SemanticExpressionWalk.All(value).Any(node => node is SemanticExpression.Field field && IsAwaiterField(field)))
            {
                resumeLocals?.Add(written);
                return true;
            }

            if (resumeLocals is { Count: > 0 })
            {
                var locals = SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().ToList();
                if (locals.Count > 0 && locals.All(local => resumeLocals.Contains(local.Id)))
                {
                    resumeLocals.Add(written);
                    return true;
                }
            }

            return false;
        }

        private static bool IsSideEffectFreeOrValueCopy(SemanticExpression expression) =>
            AsyncStateMachineGraph.IsSideEffectFree(expression)
            || (expression is SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue } created
                && created.Arguments.All(AsyncStateMachineGraph.IsSideEffectFree));

        /// <summary>恢复块之后穿过 φ 拷贝块依次到达的块：完成路径要汇到其中一个。恢复块自己以条件分支收尾（GetResult 被复制进来）时认不出。</summary>
        private List<int> ResumeChain(int resume) =>
            blocks[resume].Statements.LastOrDefault() is SemanticStatement.Branch jump ? Chain(jump.TargetBlock) : [];

        /// <summary>恢复块开头的协议簿记：写状态机的协议存储（清 <c>&lt;&gt;u__N</c>、<c>state = -1</c>），把 <c>&lt;&gt;u__N</c> 读进局部（含对引用 awaiter 的强转及值类型 awaiter 的逐字段拼装）。</summary>
        private static bool IsResumePrefix(SemanticStatement statement, HashSet<int>? resumeLocals = null) =>
            statement switch
            {
                SemanticStatement.Assign { Value: var value } when AsyncStateMachineFolding.IsProtocolStorageWrite(statement) =>
                    AsyncStateMachineGraph.IsSideEffectFree(value),
                _ when IsAwaiterResumeTransfer(statement, resumeLocals) => true,
                _ => false
            };

        /// <summary>恢复块（及其 φ 拷贝块）写的局部装的是 awaiter：只收集确实从 <c>&lt;&gt;u__N</c> 或已知 awaiter 局部读出的局部，
        /// 绝不把状态副本（<c>num = -1</c>）或 <c>this</c> 副本误标成 awaiter（否则后续 finally 守卫 <c>if (num &gt;= 0)</c> 会被当成内联 GetResult 分支切除）。</summary>
        private void CollectResumeFacts(int resume, HashSet<int> awaiterLocals, ref TypeKey? awaiterType)
        {
            foreach (var statement in blocks[resume].Statements)
            {
                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    if (node is SemanticExpression.Field field && IsAwaiterField(field))
                    {
                        awaiterType ??= AsyncStateMachineGraph.TypeOf(field);
                    }
                }
            }

            for (var grown = true; grown;)
            {
                grown = false;
                foreach (var statement in blocks[resume].Statements)
                {
                    if (LocalStorageWritten(statement) is not { } written || awaiterLocals.Contains(written))
                    {
                        continue;
                    }

                    SemanticExpression? rhs = statement switch
                    {
                        SemanticStatement.Assign { Value: var value } => value,
                        SemanticStatement.StoreIntrinsic { Arguments: [var stored, ..] } => stored,
                        _ => null
                    };
                    if (rhs is not null
                        && SemanticExpressionWalk.All(rhs).Any(node =>
                            node is SemanticExpression.Field field && IsAwaiterField(field)
                            || node is SemanticExpression.Local local && awaiterLocals.Contains(local.Id)))
                    {
                        grown |= awaiterLocals.Add(written);
                    }
                }
            }
        }

        // ---------------------------------------------------------------- 挂起

        private void CollectSuspendFacts(
            SemanticBlock suspend,
            int stateIndex,
            HashSet<int> awaiterLocals,
            out TypeKey? awaiterType,
            out List<SemanticExpression> payloads)
        {
            awaiterType = null;
            payloads = [];
            var seen = new HashSet<int>();
            var pending = new Stack<(SemanticBlock Block, int From)>();
            // 挂起块从头看：写 <>u__N 和写 state 谁先谁后由指令调度定（game_4 ReviewAsync 第二个 await 先存 awaiter 再写 state）。
            pending.Push((suspend, 0));
            while (pending.TryPop(out var item) && seen.Count < blocks.Count)
            {
                if (!seen.Add(item.Block.Id))
                {
                    continue;
                }

                for (var index = item.From; index < item.Block.Statements.Length; index++)
                {
                    var statement = item.Block.Statements[index];
                    if (statement is SemanticStatement.Expression { Value: SemanticExpression.Call { Method: var awaitMethod, Arguments: [var firstAwaitArg, ..] } }
                        && AsyncStateMachineGraph.IsBuilderAwait(statement))
                    {
                        var unwrappedAwaiter = firstAwaitArg switch
                        {
                            SemanticExpression.AddressOf { Target: SemanticExpression.Local loc } => loc,
                            SemanticExpression.Unary { Operator: "copy" or "cast", Operand: SemanticExpression.Local loc } => loc,
                            SemanticExpression.Local loc => loc,
                            _ => null
                        };
                        if (unwrappedAwaiter is not null)
                        {
                            awaiterLocals.Add(unwrappedAwaiter.Id);
                            awaiterType ??= AsyncStateMachineGraph.TypeOf(unwrappedAwaiter);
                        }

                        if (awaiterType is null
                            && awaitMethod is { GenericArguments: [var tAwaiter, ..] }
                            && (!string.IsNullOrEmpty(tAwaiter.Namespace) || !string.IsNullOrEmpty(tAwaiter.Assembly)))
                        {
                            awaiterType = tAwaiter;
                        }
                    }

                    if (statement is SemanticStatement.StoreIntrinsic
                        {
                            Arguments: [.., SemanticExpression.Parameter { Index: -1 } selfParam, SemanticExpression.Constant smOffConst]
                        } smStore
                        && fields is not null
                        && SemanticConstants.TryInt64(smOffConst, out var smOff)
                        && AsyncStateMachineGraph.TypeOf(selfParam) is { } smOwner
                        && (fields.FindEnclosingValueField(smOwner, smOff, out _, smOwner)
                            ?? fields.FindInstanceField(smOwner, smOff, smOwner)) is { } smBinding
                        && CompilerGeneratedNames.IsStateMachineField(smBinding.Key.Name)
                        && CompilerGeneratedNames.ContainsNormalized(smBinding.Key.Name, "u__"))
                    {
                        awaiterType ??= AsyncStateMachineGraph.TypeOf(smBinding.Type);
                        for (var valIdx = 0; valIdx < smStore.Arguments.Length - 2; valIdx++)
                        {
                            payloads.Add(smStore.Arguments[valIdx]);
                        }
                    }

                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field target, Value: var value })
                    {
                        // 存进 <>u__N（或它的子字段）的值：awaiter 的载荷，往往就是 awaitable 本身。
                        for (var field = target; field is not null; field = field.Receiver as SemanticExpression.Field)
                        {
                            if (IsAwaiterField(field))
                            {
                                awaiterType ??= AsyncStateMachineGraph.TypeOf(field);
                                payloads.Add(value);
                                if (ReferenceEquals(field, target))
                                {
                                    var unwrapped = value is SemanticExpression.Unary { Operator: "copy" or "cast", Operand: var inner } ? inner : value;
                                    if (unwrapped is SemanticExpression.Local storedAwaiter
                                        && awaiterType is { } at
                                        && AsyncStateMachineGraph.TypeOf(storedAwaiter) is { } st
                                        && TypeKey.SameDefinition(st, at))
                                    {
                                        awaiterLocals.Add(storedAwaiter.Id);
                                    }
                                }

                                break;
                            }
                        }
                    }
                }

                foreach (var successor in SemanticReachability.StatementSuccessors(item.Block))
                {
                    if (blocks.TryGetValue(successor, out var next))
                    {
                        pending.Push((next, 0));
                    }
                }
            }
        }

        private static bool IsAwaiterField(SemanticExpression.Field field) =>
            field is { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: -1 } }
            && CompilerGeneratedNames.IsStateMachineField(field.Key.Name)
            && CompilerGeneratedNames.ContainsNormalized(field.Key.Name, "u__");

        // ---------------------------------------------------------------- 完成测试

        private sealed record AwaitFacts(HashSet<int> AwaiterLocals, TypeKey? AwaiterType, List<SemanticExpression> Payloads, TypeKey? AwaitableType = null);

        private sealed record TestRegion(int Head, HashSet<int> Blocks);

        /// <summary>
        /// 完成测试区：从挂起块往回收。一个前驱块归进来，要求它的边只进区域或（穿过 φ 拷贝块）到 J、至少一条进区域，条件只由 awaitable / awaiter 向前推出；
        /// 内联 IsCompleted 里没有被折掉的接口搜索循环也这样收进来。块里还有用户语句的只能当入口，不再往上收。
        /// 区域只能有一个入口；区域顶上只算值、不做测试的直线块不算（await 放在第一次测试上）。
        /// </summary>
        private TestRegion? GrowTestRegion(int suspend, List<int> resumeChain, AwaitFacts facts)
        {
            var region = new HashSet<int> { suspend };
            var bestSingleEntry = new HashSet<int> { suspend };
            var closed = new HashSet<int>();
            var changed = true;
            while (changed)
            {
                changed = false;
                foreach (var member in region.ToList())
                {
                    if (closed.Contains(member))
                    {
                        continue;
                    }

                    foreach (var predecessor in _predecessors.GetValueOrDefault(member) ?? [])
                    {
                        if (region.Contains(predecessor)
                            || !blocks.TryGetValue(predecessor, out var block)
                            || !IsTestBlock(block, region, resumeChain, facts))
                        {
                            continue;
                        }

                        region.Add(predecessor);
                        changed = true;
                        if (!OnlyTestStatements(block, facts))
                        {
                            closed.Add(predecessor);
                        }

                        var currentEntryCount = region.Count(id =>
                            (_predecessors.GetValueOrDefault(id) ?? []).Any(p => !region.Contains(p))
                            || id == moveNext.EntryBlockId);
                        if (currentEntryCount == 1)
                        {
                            bestSingleEntry = [.. region];
                        }
                    }
                }
            }

            // 区域里只进不出的尾巴（挂起块之外还没连上的块）不会出现：每次都是从区域往前驱收。收完找入口。
            var entries = region.Where(id => (_predecessors.GetValueOrDefault(id) ?? []).Any(predecessor => !region.Contains(predecessor))
                || id == moveNext.EntryBlockId).ToList();
            if (entries.Count == 0)
            {
                return new TestRegion(suspend, region);
            }

            if (entries.Count > 1)
            {
                if (Trace)
                {
                    Console.Error.WriteLine($"[async-plan]   挂起块 B{suspend}: 测试区 [{string.Join(",", region.Order())}] 有多个入口 [{string.Join(",", entries.Order())}]");
                }

                // 收多了（例如循环头或短路 await 汇合块恰好也满足判据）：优先退回扩张过程中记录到的最大单入口测试区，
                // 保留真正的完成测试头，而非把整段测试区退成裸 `[suspend]`。
                if (bestSingleEntry.Count > 1)
                {
                    region = bestSingleEntry;
                    entries = region.Where(id => (_predecessors.GetValueOrDefault(id) ?? []).Any(predecessor => !region.Contains(predecessor))
                        || id == moveNext.EntryBlockId).ToList();
                }
                else
                {
                    return region.Count == 1 ? null : new TestRegion(suspend, [suspend]);
                }
            }

            if (entries.Count != 1)
            {
                return region.Count == 1 ? null : new TestRegion(suspend, [suspend]);
            }

            var head = entries[0];
            var seen = new HashSet<int>();
            while (seen.Add(head) && blocks[head].Statements.LastOrDefault() is SemanticStatement.Branch jump && region.Contains(jump.TargetBlock))
            {
                region.Remove(head);
                head = jump.TargetBlock;
            }

            return new TestRegion(head, region);
        }

        private bool IsTestBlock(SemanticBlock block, HashSet<int> region, List<int> resumeChain, AwaitFacts facts)
        {
            switch (block.Statements.LastOrDefault())
            {
                case SemanticStatement.Branch jump:
                    return region.Contains(jump.TargetBlock) && OnlyTestStatements(block, facts);
                case SemanticStatement.ConditionalBranch branch:
                    var trueIn = region.Contains(branch.TrueBlock);
                    var falseIn = region.Contains(branch.FalseBlock);
                    if (!trueIn && !falseIn || branch.TrueBlock == branch.FalseBlock)
                    {
                        return false;
                    }

                    foreach (var edge in new[] { branch.TrueBlock, branch.FalseBlock })
                    {
                        if (!region.Contains(edge) && resumeChain.Count > 0 && !Chain(edge).Any(resumeChain.Contains))
                        {
                            if (Trace)
                            {
                                Console.Error.WriteLine($"[async-plan]   B{block.Id}: 边 B{edge} 到不了汇合点（链 {string.Join(",", Chain(edge))}）");
                            }

                            return false;
                        }
                    }

                    var derived = IsDerived(branch.Condition, block, block.Statements.Length - 1, facts, [], 0, region);
                    if (Trace && !derived)
                    {
                        Console.Error.WriteLine($"[async-plan]   B{block.Id}: 条件推不出 {SemanticDump.Statement(branch)}");
                    }

                    return derived;
                default:
                    return false;
            }
        }

        /// <summary>条件的每个叶子都是 awaiter 存储 / awaitable，或由它们在本块算出来的局部。用户数据（别的局部、状态机上的字段）一读到就不算。</summary>
        private bool IsDerived(
            SemanticExpression expression,
            SemanticBlock block,
            int before,
            AwaitFacts facts,
            HashSet<SemanticStatement> definitions,
            int depth,
            IReadOnlySet<int>? activeRegion = null)
        {
            if (depth > Math.Max(64, blocks.Count * 4))
            {
                return false;
            }

            switch (expression)
            {
                case SemanticExpression.Constant:
                    return true;
                case SemanticExpression.Unknown when activeRegion is not null
                    && FramePointerAddressFolding.IsStackPointerLiveIn(expression)
                    && IsInteriorAwaiterSlotTypeTestBlock(block, activeRegion, facts):
                    return true;
                case SemanticExpression.Local local:
                    if (IsAwaitRoot(local, facts))
                    {
                        return true;
                    }

                    if (activeRegion is not null
                        && AsyncStateMachineGraph.IsFrameRootLocal(local)
                        && IsInteriorAwaiterSlotTypeTestBlock(block, activeRegion, facts))
                    {
                        return true;
                    }

                    // 定义在本块之前，或沿唯一前驱往上（调用点把块切开了：x0 = source.GetStatus(token) 在上一块）。
                    var seen = new HashSet<int>();
                    for (var from = block; seen.Add(from.Id);)
                    {
                        for (var index = (from == block ? before : from.Statements.Length) - 1; index >= 0; index--)
                        {
                            if (from.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } statement
                                && target.Id == local.Id)
                            {
                                definitions.Add(statement);
                                return IsDerived(value, from, index, facts, definitions, depth + 1, activeRegion);
                            }
                        }

                        if (_predecessors.GetValueOrDefault(from.Id) is not [var above]
                            || !blocks.TryGetValue(above, out var upper)
                            || upper.Statements.LastOrDefault() is not SemanticStatement.Branch)
                        {
                            break;
                        }

                        from = upper;
                    }

                    // 再往上隔着分支（内联的接口搜索）：这个局部的每个定义都得能推出来。循环里的归纳变量（i = 0、i = i + 1）读自己不算新依据。
                    if (!_following.Add(local.Id))
                    {
                        return true;
                    }

                    try
                    {
                        return _definitions.TryGetValue(local.Id, out var values)
                            && values.All(value => IsDerived(value, block, 0, facts, definitions, depth + 1, activeRegion));
                    }
                    finally
                    {
                        _following.Remove(local.Id);
                    }

                case SemanticExpression.Field field:
                    return IsAwaitRelated(AsyncStateMachineGraph.TypeOf(field), facts.AwaiterType)
                        || field.Receiver is { } receiver && IsDerived(receiver, block, before, facts, definitions, depth + 1, activeRegion);
                case SemanticExpression.Binary binary:
                    return IsDerived(binary.Left, block, before, facts, definitions, depth + 1, activeRegion)
                        && IsDerived(binary.Right, block, before, facts, definitions, depth + 1, activeRegion);
                case SemanticExpression.Unary unary:
                    return IsDerived(unary.Operand, block, before, facts, definitions, depth + 1, activeRegion);
                case SemanticExpression.Call { Receiver: { } instance }:
                    // 经 awaitable 发起的调用（内联的 IsCompleted 里 source.GetStatus(token)）：其余实参（拆进寄存器的 token）只是输入。
                    return IsDerived(instance, block, before, facts, definitions, depth + 1, activeRegion);
                case SemanticExpression.Call { Arguments: [not SemanticExpression.Constant and var first, ..] }:
                    return IsDerived(first, block, before, facts, definitions, depth + 1, activeRegion);
                case SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic
                    when name.StartsWith("load.", StringComparison.Ordinal)
                        || name is "as" or "isinst" or "cast" or "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub":
                    return intrinsic.Arguments.All(argument => IsDerived(argument, block, before, facts, definitions, depth + 1, activeRegion));
                case SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Arguments: [not SemanticExpression.Constant and var first, ..] }:
                    return IsDerived(first, block, before, facts, definitions, depth + 1, activeRegion);
                default:
                    return false;
            }
        }

        /// <summary>
        /// <c>ValueTaskAwaiter.get_IsCompleted</c> 内联时，外层块判空 <c>awaiter._value._obj == null</c>，非空臂对 awaiter 栈槽地址执行
        /// <c>as Task != null</c> 并分流到已经在测试区里的 <c>Task.get_IsCompleted</c> 与 <c>IValueTaskSource.GetStatus</c> 两臂。
        /// 当该块被严格夹在已证派生前驱与已入区双后继之间，且条件本身为类型判别时，栈槽地址属于内联协议判别的一部分。
        /// </summary>
        private bool IsInteriorAwaiterSlotTypeTestBlock(
            SemanticBlock block,
            IReadOnlySet<int> activeRegion,
            AwaitFacts facts) =>
            block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch cb
            && activeRegion.Contains(cb.TrueBlock)
            && activeRegion.Contains(cb.FalseBlock)
            && SemanticExpressionWalk.All(cb.Condition).Any(n =>
                n is SemanticExpression.Unary { Operator: "as" or "isinst" }
                || n is SemanticExpression.RuntimeIntrinsic { Name: "as" or "isinst" })
            && _predecessors.GetValueOrDefault(block.Id) is [var solePred]
            && blocks.TryGetValue(solePred, out var predBlk)
            && predBlk.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch predCb
            && IsDerived(predCb.Condition, predBlk, predBlk.Statements.Length - 1, facts, [], 0, activeRegion: null);

        private bool IsAwaitRoot(SemanticExpression.Local local, AwaitFacts facts) =>
            facts.AwaiterLocals.Contains(local.Id)
            || IsAwaitRelated(AsyncStateMachineGraph.TypeOf(local), facts.AwaiterType)
            || facts.Payloads.Any(payload => RootLocal(payload)?.Id == local.Id);

        /// <summary>这个类型是 awaiter 本身，或按元数据声明了返回这个 awaiter 的 <c>GetAwaiter()</c> / <c>ConfigureAwait(bool).GetAwaiter()</c>（按类型定义比：共享泛型擦了实参）。</summary>
        private bool IsAwaitRelated(TypeKey? type, TypeKey? awaiter, TypeKey? awaitable = null) =>
            type is { } key
            && ((awaiter is { } expected
                    && (TypeKey.SameDefinition(key, expected)
                        || DeclaresAwaiter(key, expected)
                        || DeclaresConfiguredAwaiter(key, expected, out _, out _)))
                || (awaitable is { } source && TypeKey.SameDefinition(key, source)));

        private bool DeclaresAwaiter(TypeKey awaitable, TypeKey awaiter) =>
            fields is IMethodReturnTypeLookup returns
            && (returns.MethodReturnTypeDefinition(new MethodKey(awaitable, "GetAwaiter"))
                ?? (awaitable.IsConstructed ? returns.MethodReturnTypeDefinition(new MethodKey(awaitable.Definition, "GetAwaiter")) : null)) is { } declared
            && TypeKey.SameDefinition(declared, awaiter);

        private bool DeclaresConfiguredAwaiter(
            TypeKey awaitable,
            TypeKey expectedAwaiter,
            out TypeConstraint configuredConstraint,
            out TypeKey configuredType)
        {
            configuredConstraint = null!;
            configuredType = default;
            if (fields is not IMethodReturnTypeLookup returns)
            {
                return false;
            }

            if (returns.MethodReturnType(new MethodKey(awaitable, "ConfigureAwait")) is { } exact
                && AsyncStateMachineGraph.TypeOf(exact) is { } exactType
                && DeclaresAwaiter(exactType, expectedAwaiter))
            {
                configuredConstraint = exact;
                configuredType = exactType;
                return true;
            }

            if ((returns.MethodReturnTypeDefinition(new MethodKey(awaitable, "ConfigureAwait"))
                    ?? (awaitable.IsConstructed ? returns.MethodReturnTypeDefinition(new MethodKey(awaitable.Definition, "ConfigureAwait")) : null)) is { } defType
                && DeclaresAwaiter(defType, expectedAwaiter))
            {
                configuredType = !awaitable.Arguments.IsDefaultOrEmpty
                    ? defType with { GenericArguments = awaitable.Arguments }
                    : defType;
                configuredConstraint = new TypeConstraint.ManagedValue(configuredType, EvidenceSet.Empty);
                return true;
            }

            return false;
        }

        private SemanticExpression WrapConfigureAwait(
            SemanticExpression receiver,
            TypeKey receiverType,
            TypeConstraint configuredConstraint,
            bool continueOnCapturedContext)
        {
            var evidence = receiver.Evidence;
            var boolType = new TypeConstraint.Integer(1, Signedness.Unsigned, evidence);
            return new SemanticExpression.Call(
                new MethodKey(receiverType, "ConfigureAwait"),
                "ConfigureAwait",
                receiver,
                [new SemanticExpression.Constant(continueOnCapturedContext, boolType, evidence)],
                CallDispatch.Direct,
                configuredConstraint,
                evidence,
                [boolType]);
        }

        private bool InferContinueOnCapturedContext(int head, SemanticStatement anchor, AwaitFacts facts)
        {
            const long bit48 = 1L << 48;
            const long clearBit48Mask = bit48 - 1;

            bool? Inspect(SemanticExpression expr, HashSet<int> seen, int depth)
            {
                if (depth > 6)
                {
                    return null;
                }

                foreach (var node in SemanticExpressionWalk.All(expr))
                {
                    if (node is SemanticExpression.Binary { Operator: "&", Left: var al, Right: var ar }
                        && ((SemanticConstants.TryInt64(al, out var ml) && ml == clearBit48Mask)
                            || (SemanticConstants.TryInt64(ar, out var mr) && mr == clearBit48Mask)))
                    {
                        return false;
                    }

                    if (node is SemanticExpression.Binary { Operator: "|", Left: var ol, Right: var or }
                        && ((SemanticConstants.TryInt64(ol, out var sl) && (sl & bit48) != 0)
                            || (SemanticConstants.TryInt64(or, out var sr) && (sr & bit48) != 0)))
                    {
                        return true;
                    }

                    if (node is SemanticExpression.Local loc
                        && seen.Add(loc.Id)
                        && _definitions.TryGetValue(loc.Id, out var defs)
                        && defs.Count == 1
                        && Inspect(defs[0], seen, depth + 1) is { } fromDef)
                    {
                        return fromDef;
                    }
                }

                return null;
            }

            foreach (var payload in facts.Payloads)
            {
                if (Inspect(payload, [], 0) is { } inferredFromPayload)
                {
                    return inferredFromPayload;
                }
            }

            foreach (var statement in BackwardsFrom(head, anchor))
            {
                if (LocalStorageWritten(statement) is not { } written || !facts.AwaiterLocals.Contains(written))
                {
                    continue;
                }

                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { Key.Name: var fieldName },
                        Value: var fieldRhs
                    }
                    && fieldName.Contains("continueOnCapturedContext", StringComparison.OrdinalIgnoreCase))
                {
                    if (fieldRhs is SemanticExpression.Constant { Value: bool b })
                    {
                        return b;
                    }

                    if (SemanticConstants.TryInt64(fieldRhs, out var n))
                    {
                        return n != 0;
                    }
                }

                foreach (var root in SemanticExpressionWalk.Roots(statement))
                {
                    if (Inspect(root, [], 0) is { } inferred)
                    {
                        return inferred;
                    }
                }
            }

            return false;
        }

        /// <summary>
        /// 块里除终结符外只算测试值：无副作用的取值（拆进寄存器的 token 可能从帧上读），或能由 awaitable 推出的调用。
        /// 这些块只在「还没完成」时才走到，源码语句不会只在这条路上执行。
        /// </summary>
        private bool OnlyTestStatements(SemanticBlock block, AwaitFacts facts) =>
            block.Statements.SkipLast(1).All(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
                && (AsyncStateMachineGraph.IsSideEffectFree(value) || IsDerived(value, block, 0, facts, [], 0)));

        // ---------------------------------------------------------------- 被 await 的值

        private SemanticExpression? FindAwaitable(
            int head,
            SemanticStatement anchor,
            List<SemanticExpression> tests,
            AwaitFacts facts,
            HashSet<int> exceptions)
        {
            if (FindGetAwaiter(head, anchor, facts, exceptions) is { } named)
            {
                return named;
            }

            // 测试读到的 awaitable（穿过测试里的局部与栈槽回到它们的定义）；挂起链存进 <>u__N 的载荷；写进 awaiter 局部（内联的 GetAwaiter）的值。
            var sources = new List<SemanticExpression>(tests.AsEnumerable().Reverse());
            sources.AddRange(facts.Payloads);
            foreach (var statement in BackwardsFrom(head, anchor))
            {
                SemanticExpression? writtenValue = statement switch
                {
                    SemanticStatement.Assign { Value: var value } => value,
                    SemanticStatement.StoreIntrinsic { Arguments: [var stored, ..] } => stored,
                    _ => null
                };
                if (writtenValue is not null
                    && LocalStorageWritten(statement) is { } written
                    && facts.AwaiterLocals.Contains(written))
                {
                    sources.Add(writtenValue);
                }
            }

            var followed = new HashSet<int>();
            for (var position = 0; position < sources.Count && position < 128; position++)
            {
                foreach (var node in SemanticExpressionWalk.All(sources[position]))
                {
                    if (AwaitableValue(node, facts, head, anchor) is { } value)
                    {
                        return value;
                    }

                    if (node is SemanticExpression.Local local && followed.Add(local.Id))
                    {
                        foreach (var statement in BackwardsFrom(head, anchor))
                        {
                            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var defined } && target.Id == local.Id)
                            {
                                sources.Add(defined);
                                break;
                            }

                            if (statement is SemanticStatement.StoreIntrinsic { Arguments: [var stored, SemanticExpression.Local slotLoc, ..] } && slotLoc.Id == local.Id)
                            {
                                sources.Add(stored);
                                break;
                            }
                        }
                    }
                }
            }

            return null;
        }

        /// <summary>局部或字段读，类型按元数据声明了返回这个 awaiter 的 <c>GetAwaiter()</c>（或内联 <c>ConfigureAwait(bool).GetAwaiter()</c>），而且不是 awaiter 存储本身。</summary>
        private SemanticExpression? AwaitableValue(
            SemanticExpression candidate,
            AwaitFacts facts,
            int head,
            SemanticStatement anchor)
        {
            if (candidate is not (SemanticExpression.Local or SemanticExpression.Field)
                || facts.AwaiterType is not { } awaiter
                || AsyncStateMachineGraph.TypeOf(candidate) is not { } type
                || TypeKey.SameDefinition(type, awaiter))
            {
                return null;
            }

            // awaiter 自己肚子里的那颗 awaitable（UniTask.Awaiter 的 task）是搬进去的副本，不是被 await 的值。
            if (candidate is SemanticExpression.Field field
                && (IsRootedAtProtocolStorage(field) || StorageRoot(field) is { } root && facts.AwaiterLocals.Contains(root)))
            {
                return null;
            }

            if (DeclaresAwaiter(type, awaiter))
            {
                return candidate;
            }

            if (DeclaresConfiguredAwaiter(type, awaiter, out var configuredConstraint, out _))
            {
                var continueOnCapturedContext = InferContinueOnCapturedContext(head, anchor, facts);
                return WrapConfigureAwait(candidate, type, configuredConstraint, continueOnCapturedContext);
            }

            return null;
        }

        /// <summary>
        /// 只由 awaiter 局部的拷贝或 <c>&lt;&gt;u__N</c> 的读定义的局部也是 awaiter：引用类型的 awaiter 在寄存器里，完成路径的 x0 和恢复路径从字段读回的那颗
        /// 汇进同一个局部，<c>GetResult</c> 就经它发起（g4 IAP3Mgr 的 <c>x8 = awaiter / (T)&lt;&gt;u__1; x8.GetResult()</c>）。
        /// </summary>
        private void CloseOverCopies(HashSet<int> awaiterLocals, TypeKey? awaiterType)
        {
            if (awaiterLocals.Count == 0)
            {
                return;
            }

            for (var grown = true; grown;)
            {
                grown = false;
                foreach (var (local, values) in _definitions)
                {
                    if (!awaiterLocals.Contains(local)
                        && values.Count > 0
                        && values.All(value =>
                            value is SemanticExpression.Local copied && awaiterLocals.Contains(copied.Id)
                            || AsyncStateMachineGraph.IsSideEffectFree(value)
                                && SemanticExpressionWalk.All(value).Any(node => node is SemanticExpression.Field field && IsAwaiterField(field))))
                    {
                        grown |= awaiterLocals.Add(local);
                    }
                    else if (awaiterLocals.Contains(local)
                        && awaiterType is { } at
                        && values is [SemanticExpression.Local src]
                        && !awaiterLocals.Contains(src.Id)
                        && AsyncStateMachineGraph.TypeOf(src) is { } st
                        && TypeKey.SameDefinition(st, at))
                    {
                        grown |= awaiterLocals.Add(src.Id);
                    }
                }
            }
        }

        private void CollectUnassignedAwaiterAliases(HashSet<int> awaiterLocals, TypeKey? awaiterType)
        {
            if (awaiterType is not { } at)
            {
                return;
            }

            foreach (var block in moveNext.Blocks)
            {
                foreach (var statement in block.Statements)
                {
                    foreach (var expr in SemanticExpressionWalk.All(statement))
                    {
                        if (expr is SemanticExpression.Local loc
                            && !_definitions.ContainsKey(loc.Id)
                            && AsyncStateMachineGraph.TypeOf(loc) is { } lt
                            && TypeKey.SameDefinition(lt, at))
                        {
                            awaiterLocals.Add(loc.Id);
                        }
                    }
                }
            }
        }

        private static bool IsRootedAtProtocolStorage(SemanticExpression.Field field) =>
            AsyncStateMachineFolding.IsProtocolStorageRead(field);

        /// <summary>从 await 往回找 <c>awaiter = e.GetAwaiter()</c> 或 ARM64 x8 间接返回的 <c>expr Foo()[sret: awaiter]</c>（穿过局部拷贝）。</summary>
        private SemanticExpression? FindGetAwaiter(
            int head,
            SemanticStatement anchor,
            AwaitFacts facts,
            HashSet<int> exceptions)
        {
            var aliases = new HashSet<int>(facts.AwaiterLocals);
            var copyStatements = new List<SemanticStatement>();
            var sawSideEffect = false;
            var writtenLocals = new HashSet<int>();
            var writesMemory = false;
            foreach (var (blockId, statement) in BackwardsWithBlocksFrom(head, anchor))
            {
                if (AsyncStateMachineFolding.TryAwaiterSource(statement, out var source))
                {
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local awaiter }
                        && !aliases.Contains(awaiter.Id))
                    {
                        RecordInterveningEffects(statement, aliases, ref sawSideEffect, writtenLocals, ref writesMemory);
                        continue;
                    }

                    // 保留原 GetAwaiter() 所在块的异常边，避免将可能抛异常的 awaitable 表达式移出 try 区域。
                    if (blocks.TryGetValue(blockId, out var sourceBlock) && !sourceBlock.ExceptionSuccessors.IsDefaultOrEmpty)
                    {
                        exceptions.UnionWith(sourceBlock.ExceptionSuccessors);
                    }

                    plan.HasExcisedGetAwaiter = true;
                    // 若 GetAwaiter() 与 await 挂起点之间存在副作用语句，或后续语句覆写了 source 依赖的局部/内存
                    // （如 `t = First(); awaiter = t.GetAwaiter(); t = Second();`），绝不能把 source 下移到 anchor 处重算！
                    // 原地落成 `task = source;` 临时快照并 await 该快照，完整保持求值顺序与原始值。
                    var sourceHasSideEffect = !AsyncStateMachineGraph.IsSideEffectFree(source);
                    var clobbered = ClobbersExpression(source, writtenLocals, writesMemory);
                    if ((sawSideEffect && sourceHasSideEffect) || clobbered)
                    {
                        var synthTask = new SemanticExpression.Local(_nextSynthLocal++, "task", source.Type, source.Evidence);
                        plan.StatementReplacements[statement] = new SemanticStatement.Assign(synthTask, source, statement.Evidence);
                        return synthTask;
                    }

                    plan.Excised.Add(statement);
                    return source;
                }

                // ARM64 x8 间接返回（>16B 值类型 awaitable，如 UniTask<string> / ValueTask<T>）：
                // 被调方直接把返回值写进 awaiter 帧槽（单字段 awaiter 与 awaitable 同布局），形成 `expr Foo(...)[sret: awaiterSlot]`。
                if (statement is SemanticStatement.Expression { Value: SemanticExpression.Call { StructureReturn: SemanticExpression.Local sret } sretCall }
                    && aliases.Contains(sret.Id)
                    && facts.AwaiterType is { } expectedAwaiter
                    && AsyncStateMachineGraph.TypeOf(sretCall) is { } returnedAwaitable)
                {
                    var isDirect = DeclaresAwaiter(returnedAwaitable, expectedAwaiter);
                    TypeConstraint configuredConstraint = null!;
                    var isConfigured = !isDirect && DeclaresConfiguredAwaiter(returnedAwaitable, expectedAwaiter, out configuredConstraint, out _);
                    if (isDirect || isConfigured)
                    {
                        if (blocks.TryGetValue(blockId, out var sretBlock) && !sretBlock.ExceptionSuccessors.IsDefaultOrEmpty)
                        {
                            exceptions.UnionWith(sretBlock.ExceptionSuccessors);
                        }

                        var cleanCall = sretCall with { StructureReturn = null };
                        plan.AwaiterLocals.UnionWith(aliases);
                        if (!sawSideEffect && !ClobbersExpression(cleanCall, writtenLocals, writesMemory))
                        {
                            plan.Excised.Add(statement);
                            foreach (var copy in copyStatements)
                            {
                                plan.Excised.Add(copy);
                            }

                            return isConfigured
                                ? WrapConfigureAwait(cleanCall, returnedAwaitable, configuredConstraint, InferContinueOnCapturedContext(head, anchor, facts))
                                : cleanCall;
                        }

                        var synthTask = new SemanticExpression.Local(_nextSynthLocal++, "task", sretCall.Type, sretCall.Evidence);
                        plan.StatementReplacements[statement] = new SemanticStatement.Assign(synthTask, cleanCall, statement.Evidence);
                        foreach (var copy in copyStatements)
                        {
                            plan.Excised.Add(copy);
                        }

                        return isConfigured
                            ? WrapConfigureAwait(synthTask, returnedAwaitable, configuredConstraint, InferContinueOnCapturedContext(head, anchor, facts))
                            : synthTask;
                    }
                }

                // 拷贝、按字段搬进 awaiter 局部（t.m_task = x）、纯复合存储搬运（store.compound(v0, t, 0)）或值类型 awaiter 构造包装（awaiter = new UniTask.Awaiter(task)）：
                // 来源也是这个 awaiter 的值。
                if (statement is SemanticStatement.Assign { Value: SemanticExpression.Local from }
                    && LocalStorageWritten(statement) is { } written
                    && aliases.Contains(written))
                {
                    aliases.Add(from.Id);
                    copyStatements.Add(statement);
                    continue;
                }

                if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } aliasStore
                    && LocalStorageWritten(aliasStore) is { } writtenStore
                    && aliases.Contains(writtenStore)
                    && StoreDestinationIndex(aliasStore) is { } aliasDestIdx
                    && aliasStore.Arguments.Where((_, idx) => idx != aliasDestIdx).All(AsyncStateMachineGraph.IsSideEffectFree))
                {
                    // 若写入值本身就是已声明该 awaiter 的值类型 awaitable（例如 StackByRefFolding 折叠出的 `store.unknown(uniTask, awaiterSlot, 0)`），
                    // 直接在原地识别并切除该协议写！
                    if (aliasStore.Name == "store.unknown"
                        && aliasDestIdx == 1
                        && facts.AwaiterType is { } expAwaiterOnAlias
                        && AwaitableValue(aliasStore.Arguments[0], facts, head, anchor) is { } directAliasAwaitable)
                    {
                        if (blocks.TryGetValue(blockId, out var aliasStoreBlk) && !aliasStoreBlk.ExceptionSuccessors.IsDefaultOrEmpty)
                        {
                            exceptions.UnionWith(aliasStoreBlk.ExceptionSuccessors);
                        }

                        plan.AwaiterLocals.UnionWith(aliases);
                        if (!sawSideEffect && !ClobbersExpression(directAliasAwaitable, writtenLocals, writesMemory))
                        {
                            plan.Excised.Add(aliasStore);
                            plan.Excised.UnionWith(copyStatements);
                            return directAliasAwaitable;
                        }
                    }

                    for (var vi = 0; vi < aliasDestIdx; vi++)
                    {
                        if (aliasStore.Arguments[vi] is SemanticExpression.Local vLoc)
                        {
                            aliases.Add(vLoc.Id);
                        }
                    }

                    copyStatements.Add(aliasStore);
                    continue;
                }

                // 内联值类型 `GetAwaiter(&tmp)` 协议栈槽写入：`store.unknown(awaitable, sp, constOff)`（例如 16B `UniTask` 写进栈槽再转拷进 `UniTask.Awaiter`）。
                // 当无后续中间副作用遮蔽、且该栈槽在切除协议搬运后不再有任何其他读取或地址逃逸时，识别被 await 的值并一并切除残留栈槽写。
                if (statement is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.unknown",
                        Arguments: [var stackAwaitableCandidate, SemanticExpression.Local spLoc, .. var spRest]
                    } stackAwaitableStore
                    && spRest.Length <= 1
                    && AsyncStateMachineGraph.IsFrameRootLocal(spLoc)
                    && (spRest.Length == 0 || SemanticConstants.TryInt64(spRest[0], out _))
                    && AwaitableValue(stackAwaitableCandidate, facts, head, anchor) is { } stackAwaitable
                    && !sawSideEffect
                    && !ClobbersExpression(stackAwaitable, writtenLocals, writesMemory))
                {
                    var slotOff = spRest.Length == 1 && SemanticConstants.TryInt64(spRest[0], out var parsedOff) ? parsedOff : 0L;
                    if (blocks.TryGetValue(blockId, out var stackStoreBlk) && !stackStoreBlk.ExceptionSuccessors.IsDefaultOrEmpty)
                    {
                        exceptions.UnionWith(stackStoreBlk.ExceptionSuccessors);
                    }

                    plan.AwaiterLocals.UnionWith(aliases);
                    plan.Excised.UnionWith(copyStatements);
                    if (CanExciseFrameAwaitableStore(stackAwaitableStore, spLoc.Id, slotOff, copyStatements, out var deadSlotStmts))
                    {
                        plan.Excised.Add(stackAwaitableStore);
                        plan.Excised.UnionWith(deadSlotStmts);
                    }

                    return stackAwaitable;
                }

                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local wrapperTarget,
                        Value: SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue, Arguments: [SemanticExpression.Local wrappedFrom] }
                    }
                    && aliases.Contains(wrapperTarget.Id))
                {
                    aliases.Add(wrappedFrom.Id);
                    copyStatements.Add(statement);
                    continue;
                }

                RecordInterveningEffects(statement, aliases, ref sawSideEffect, writtenLocals, ref writesMemory);
            }

            return null;
        }

        private void RecordInterveningEffects(
            SemanticStatement statement,
            HashSet<int> aliases,
            ref bool sawSideEffect,
            HashSet<int> writtenLocals,
            ref bool writesMemory)
        {
            if (plan.Excised.Contains(statement)
                || AsyncStateMachineFolding.IsBookkeeping(statement)
                || AsyncStateMachineFolding.IsProtocolStorageWrite(statement)
                || statement is SemanticStatement.Branch or SemanticStatement.ConditionalBranch or SemanticStatement.IndirectBranch)
            {
                return;
            }

            var writes = SemanticVariableWrites.Of(statement);
            writtenLocals.UnionWith(writes.Locals);
            if (statement is SemanticStatement.StoreIntrinsic or SemanticStatement.MemoryFence
                || statement is SemanticStatement.Assign { Target: SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference })
            {
                writesMemory = true;
            }

            var isPureLocalProtocolAssign = statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var assigned }
                && (IsSideEffectFreeOrValueCopy(assigned)
                    || (assigned is SemanticExpression.Call
                        {
                            DisplayName: "get_IsCompleted" or "IsCompleted" or "GetStatus" or "UnsafeGetStatus",
                            Receiver: { } recv
                        }
                        && StorageRoot(recv) is { } rootId
                        && aliases.Contains(rootId)));
            if (!isPureLocalProtocolAssign)
            {
                sawSideEffect = true;
                writesMemory = true;
            }
        }

        private static bool ClobbersExpression(
            SemanticExpression expression,
            HashSet<int> writtenLocals,
            bool writesMemory)
        {
            foreach (var node in SemanticExpressionWalk.All(expression))
            {
                switch (node)
                {
                    case SemanticExpression.Local local when writtenLocals.Contains(local.Id):
                        return true;
                    case SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference when writesMemory:
                        return true;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" or "load.compound_part" } when writesMemory:
                        return true;
                }
            }

            return false;
        }

        /// <summary>head 里 await 之前的语句（倒序），再沿唯一前驱往上：awaiter 可能在前面的块里取。</summary>
        private IEnumerable<SemanticStatement> BackwardsFrom(int head, SemanticStatement anchor)
        {
            foreach (var (_, statement) in BackwardsWithBlocksFrom(head, anchor))
            {
                yield return statement;
            }
        }

        private IEnumerable<(int BlockId, SemanticStatement Statement)> BackwardsWithBlocksFrom(int head, SemanticStatement anchor)
        {
            var current = head;
            var seen = new HashSet<int>();
            var first = true;
            while (seen.Add(current) && blocks.TryGetValue(current, out var block))
            {
                var statements = block.Statements;
                var end = first ? statements.IndexOf(anchor) : statements.Length;
                first = false;
                for (var index = end - 1; index >= 0; index--)
                {
                    yield return (current, statements[index]);
                }

                if (_predecessors.GetValueOrDefault(current) is not [var predecessor])
                {
                    yield break;
                }

                current = predecessor;
            }
        }

        // ---------------------------------------------------------------- 结果切片

        /// <summary>
        /// 从 J 起的内联 GetResult：读 awaiter 存储的取值、经 awaiter 发起的调用、按 awaiter 分叉的菱形。结果值（调用返回 / 菱形里写的局部）不再带污点：
        /// 读它的语句是用户代码。值的类型正好是 await 的结果类型的读同理。
        /// </summary>
        private bool TrySlice(int start, AwaitFacts facts, HashSet<int> defined, HashSet<int> exceptions, out string? reject)
        {
            reject = null;
            var taint = new HashSet<int>(facts.AwaiterLocals);
            var resultType = ResultTypeOf(facts);
            var current = start;
            var visited = new HashSet<int>();
            while (visited.Add(current) && blocks.TryGetValue(current, out var block))
            {
                var stopped = false;
                SemanticStatement? terminator = null;
                for (var statementIndex = 0; statementIndex < block.Statements.Length; statementIndex++)
                {
                    var statement = block.Statements[statementIndex];
                    terminator = statement;
                    if (statement is SemanticStatement.Branch or SemanticStatement.ConditionalBranch or SemanticStatement.IndirectBranch or SemanticStatement.Return or SemanticStatement.Throw)
                    {
                        break;
                    }

                    // 续在恢复块上时它的协议前缀已经摘了。
                    if (plan.Excised.Contains(statement))
                    {
                        continue;
                    }

                    if (!TryTakeSliceStatement(statement, taint, defined, resultType, facts))
                    {
                        // try/finally 状态机的汇合块开头常带一条纯局部拷贝/常量溢出（保存 state 供异常处理器 `if (num < 0)` 使用），
                        // 紧跟其后才是 `awaiter.GetResult()`。保留这条无副作用状态拷贝（不切除），继续扫描本块后续带污点的切片语句。
                        if (statement is SemanticStatement.Assign
                            {
                                Target: SemanticExpression.Local spillTarget,
                                Value: SemanticExpression.Local or SemanticExpression.Constant
                            }
                            && !taint.Contains(spillTarget.Id)
                            && HasLaterTaintedStatement(block.Statements, statementIndex + 1, taint))
                        {
                            continue;
                        }

                        stopped = true;
                        break;
                    }

                    plan.Excised.Add(statement);
                    _sliceBlocks.Add(current);
                    exceptions.UnionWith(block.ExceptionSuccessors);
                }

                if (stopped)
                {
                    return true;
                }

                switch (terminator)
                {
                    case SemanticStatement.Branch jump:
                        // 下一块还有别的入口（循环头、用户汇合点）：切片到此为止。
                        if (_predecessors.GetValueOrDefault(jump.TargetBlock) is not [_])
                        {
                            return true;
                        }

                        current = jump.TargetBlock;
                        continue;
                    case SemanticStatement.ConditionalBranch branch
                        when SemanticExpressionWalk.All(branch.Condition).OfType<SemanticExpression.Local>().Any(local => taint.Contains(local.Id))
                            || SemanticExpressionWalk.All(branch.Condition).OfType<SemanticExpression.Field>().Any(IsAwaiterField):
                        if (TrySubstituteDirectGetResultInBranch(current, branch, taint, defined))
                        {
                            return true;
                        }

                        if (TryThreadedUserTest(branch, taint, defined, exceptions, facts) is { } threaded)
                        {
                            plan.SliceJumps[branch] = threaded;
                            _sliceBlocks.Add(current);
                            return true;
                        }

                        if (_postDominators.TryGetValue(current, out var joined)
                            && TakeArms(current, joined, taint, defined, exceptions, resultType, facts))
                        {
                            plan.SliceJumps[branch] = joined;
                            _sliceBlocks.Add(current);
                            current = joined;
                            continue;
                        }

                        if (TryCollapseInlinedGetResultSplit(current, branch, taint, defined, exceptions, resultType, facts))
                        {
                            return true;
                        }

                        reject = $"slice-arm-has-user-effect B{current}";
                        return false;
                    default:
                        return true;
                }
            }

            return true;
        }

        /// <summary>
        /// 直线部分的一条语句归不归切片。读 awaiter 的纯取值进切片（类型正好是结果类型的是结果）；接收者带污点的调用进切片，返回值是结果；
        /// 静态调用要声明在 awaiter / awaitable 类型上（<c>TaskAwaiter.ValidateEnd(task)</c>），用户的 <c>Use(x)</c> 不算。
        /// </summary>
        private static bool HasLaterTaintedStatement(
            ImmutableArray<SemanticStatement> statements,
            int fromIndex,
            HashSet<int> taint)
        {
            for (var index = fromIndex; index < statements.Length; index++)
            {
                var candidate = statements[index];
                if (candidate is SemanticStatement.Branch or SemanticStatement.ConditionalBranch or SemanticStatement.IndirectBranch or SemanticStatement.Return or SemanticStatement.Throw)
                {
                    break;
                }

                if (SemanticExpressionWalk.All(candidate).Any(node =>
                    node is SemanticExpression.Local local && taint.Contains(local.Id)
                    || node is SemanticExpression.Field field && IsAwaiterField(field)))
                {
                    return true;
                }
            }

            return false;
        }

        private bool TryTakeSliceStatement(
            SemanticStatement statement,
            HashSet<int> taint,
            HashSet<int> defined,
            TypeKey? resultType,
            AwaitFacts facts)
        {
            bool Tainted(SemanticExpression expression) =>
                SemanticExpressionWalk.All(expression).Any(node =>
                    node is SemanticExpression.Local local && taint.Contains(local.Id)
                    || node is SemanticExpression.Field field && IsAwaiterField(field));
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } when Tainted(value):
                    defined.Add(target.Id);
                    if (AsyncStateMachineGraph.IsSideEffectFree(value))
                    {
                        if (IsAwaiterMetadataField(value)
                            || resultType is not { } expected
                            || AsyncStateMachineGraph.TypeOf(value) is not { } actual
                            || !TypeKey.SameDefinition(expected, actual))
                        {
                            taint.Add(target.Id);
                        }

                        return true;
                    }

                    return IsAwaiterOperation(value, Tainted, facts);
                // 往 awaiter 存储里搬字节：只认纯值。写的值是调用的结果就是用户代码拿这格另作他用。
                case SemanticStatement.Assign { Value: var value } when LocalStorageWritten(statement) is { } written
                    && taint.Contains(written)
                    && AsyncStateMachineGraph.IsSideEffectFree(value):
                    return true;
                case SemanticStatement.StoreIntrinsic { Arguments: var arguments } when LocalStorageWritten(statement) is { } written
                    && taint.Contains(written)
                    && arguments.All(AsyncStateMachineGraph.IsSideEffectFree):
                    return true;
                case SemanticStatement.Expression { Value: var value } when Tainted(value):
                    return AsyncStateMachineGraph.IsSideEffectFree(value) || IsAwaiterOperation(value, Tainted, facts);
                default:
                    return false;
            }
        }

        private bool CanExciseFrameAwaitableStore(
            SemanticStatement.StoreIntrinsic targetStore,
            int frameLocalId,
            long slotOffset,
            List<SemanticStatement> copyStatements,
            out List<SemanticStatement> extraDeadStatements)
        {
            extraDeadStatements = [];
            var copySet = copyStatements.ToHashSet(ReferenceEqualityComparer.Instance);
            var feedLocals = new HashSet<int>();

            foreach (var blk in moveNext.Blocks)
            {
                foreach (var stmt in blk.Statements)
                {
                    if (ReferenceEquals(stmt, targetStore) || plan.Excised.Contains(stmt) || copySet.Contains(stmt))
                    {
                        continue;
                    }

                    if (stmt is SemanticStatement.StoreIntrinsic
                        {
                            Name: "store.unknown",
                            Arguments: [var zeroVal, SemanticExpression.Local zRoot, .. var zRest]
                        } zeroStore
                        && zRoot.Id == frameLocalId
                        && zRest.Length <= 1
                        && SemanticConstants.TryInt64(zeroVal, out var zv)
                        && zv == 0
                        && (zRest.Length == 0 ? 0L : (SemanticConstants.TryInt64(zRest[0], out var zo) ? zo : long.MinValue)) == slotOffset)
                    {
                        extraDeadStatements.Add(zeroStore);
                        continue;
                    }

                    if (stmt is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local feedTarget,
                            Value: SemanticExpression.RuntimeIntrinsic
                            {
                                Name: "load.compound" or "load.unknown",
                                Arguments: [SemanticExpression.Local ldRoot, .. var ldRest]
                            } ldIntr
                        }
                        && ldRoot.Id == frameLocalId
                        && ldRest.Length <= 1
                        && ldRest.All(a => SemanticConstants.TryInt64(a, out _)))
                    {
                        var ldOff = ldRest.Length == 1 && SemanticConstants.TryInt64(ldRest[0], out var lo) ? lo : 0L;
                        var ldWidth = ldIntr.AccessWidth > 0 ? ldIntr.AccessWidth : (ldIntr.Name == "load.compound" ? 16 : 8);
                        if (ldOff < slotOffset + 16 && slotOffset < ldOff + ldWidth)
                        {
                            feedLocals.Add(feedTarget.Id);
                            extraDeadStatements.Add(stmt);
                            continue;
                        }
                    }

                    foreach (var expr in SemanticExpressionWalk.All(stmt))
                    {
                        if (expr is SemanticExpression.RuntimeIntrinsic { Name: var ln, Arguments: [SemanticExpression.Local lRoot, .. var lRest] } lIntr
                            && ln.StartsWith("load.", StringComparison.Ordinal)
                            && lRoot.Id == frameLocalId)
                        {
                            if (lRest.Length <= 1 && (lRest.Length == 0 || SemanticConstants.TryInt64(lRest[0], out _)))
                            {
                                var lOff = lRest.Length == 1 && SemanticConstants.TryInt64(lRest[0], out var lo) ? lo : 0L;
                                var lWidth = lIntr.AccessWidth > 0 ? lIntr.AccessWidth : (ln == "load.compound" ? 16 : 8);
                                if (lOff < slotOffset + 16 && slotOffset < lOff + lWidth)
                                {
                                    return false;
                                }
                            }
                            else
                            {
                                return false;
                            }
                        }
                        else if (expr is SemanticExpression.Call call
                            && ((call.Receiver is { } cr && MentionsLocal(cr, frameLocalId))
                                || (call.StructureReturn is { } cs && MentionsLocal(cs, frameLocalId))
                                || call.Arguments.Any(ca => MentionsLocal(ca, frameLocalId))))
                        {
                            return false;
                        }
                    }
                }
            }

            if (feedLocals.Count > 0)
            {
                var excisedSet = extraDeadStatements.ToHashSet(ReferenceEqualityComparer.Instance);
                foreach (var blk in moveNext.Blocks)
                {
                    foreach (var stmt in blk.Statements)
                    {
                        if (ReferenceEquals(stmt, targetStore)
                            || plan.Excised.Contains(stmt)
                            || copySet.Contains(stmt)
                            || excisedSet.Contains(stmt))
                        {
                            continue;
                        }

                        if (SemanticExpressionWalk.All(stmt).Any(n => n is SemanticExpression.Local l && feedLocals.Contains(l.Id)))
                        {
                            return false;
                        }
                    }
                }
            }

            return true;

            static bool MentionsLocal(SemanticExpression e, int id) =>
                SemanticExpressionWalk.All(e).Any(n => n is SemanticExpression.Local l && l.Id == id);
        }

        private bool IsAwaiterOperation(SemanticExpression value, Func<SemanticExpression, bool> tainted, AwaitFacts facts) =>
            value switch
            {
                SemanticExpression.Call { Receiver: { } receiver } call =>
                    tainted(receiver)
                    && (call.Method is { DeclaringType: var recvDeclaring } && IsAwaitRelated(recvDeclaring, facts.AwaiterType, facts.AwaitableType)
                        || (call.Method?.Name ?? call.DisplayName) is "GetResult" or "get_Result" or "get_IsCompleted" or "OnCompleted" or "UnsafeOnCompleted" or "GetAwaiter" or "ConfigureAwait"),
                SemanticExpression.Call { Method.DeclaringType: var declaring, Arguments: [var first, ..] } =>
                    tainted(first)
                    && (IsAwaitRelated(declaring, facts.AwaiterType, facts.AwaitableType)
                        || IsCompilerAwaiterHelperType(declaring)),
                // 降层把接口上的 GetResult 错解成构造（RGCTX 查不到时）：仅当目标类型本身是 await/task/awaiter 相关类型时才视作协议操作，
                // 绝不把用户 `new UserClass(awaitResult)` 吞进切片。
                SemanticExpression.NewObject created =>
                    created.Arguments.Any(tainted) && IsAwaitRelated(created.ObjectType, facts.AwaiterType, facts.AwaitableType),
                SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Arguments.Any(tainted),
                _ => false
            };

        private static bool IsCompilerAwaiterHelperType(TypeKey declaring) =>
            declaring.Namespace == "System.Runtime.CompilerServices"
            && (declaring.Name is "TaskAwaiter" or "ValueTaskAwaiter" or "ConfiguredTaskAwaitable" or "ConfiguredValueTaskAwaitable"
                || declaring.Name.StartsWith("TaskAwaiter`", StringComparison.Ordinal)
                || declaring.Name.StartsWith("ValueTaskAwaiter`", StringComparison.Ordinal));

        /// <summary>
        /// clang 把结果上的用户测试抄进了内联 GetResult 的两臂：
        /// <list type="bullet">
        /// <item>同局部比较：<c>x = source.GetResult(token); if (x == null) …</c> 与 <c>x = task.result; if (x != null) …</c></item>
        /// <item>直接布尔测试（常见于 <c>if (await task.SuppressCancellationThrow()) return;</c>）：快路径直接测 <c>if (v0.task.result) goto T else F</c>，慢路径 <c>x0 = source.GetResult(token); if (x0) goto T else F</c></item>
        /// </list>
        /// 两臂除了那句测试都是内联 GetResult。await 之后留一份测试：续在由臂内局部定义结果的哪一臂上，两臂前缀归切片。
        /// </summary>
        /// <summary>
        /// 单用前向代换把 <c>bool r = awaiter.GetResult(); if (r) …</c> 内联成 <c>if (awaiter.GetResult()) …</c> 时，
        /// 条件分支引用的是 <c>await</c> 的直接返回值而非内联 <c>GetResult</c> 内部的 <c>source != null</c> 判空。
        /// 用合成结果局部替换条件里的 <c>awaiter.GetResult()</c> 调用即可在当前块干净结束切片，保留用户分支。
        /// </summary>
        private bool TrySubstituteDirectGetResultInBranch(
            int blockId,
            SemanticStatement.ConditionalBranch branch,
            HashSet<int> taint,
            HashSet<int> defined)
        {
            SemanticExpression.Call? getResultCall = null;
            foreach (var expr in SemanticExpressionWalk.All(branch.Condition))
            {
                if (expr is SemanticExpression.Call call
                    && SemanticCallNames.IsMethod(call, "GetResult")
                    && call.Receiver is { } receiver
                    && (SemanticExpressionWalk.All(receiver).OfType<SemanticExpression.Local>().Any(local => taint.Contains(local.Id))
                        || SemanticExpressionWalk.All(receiver).OfType<SemanticExpression.Field>().Any(IsAwaiterField)))
                {
                    if (getResultCall is null)
                    {
                        getResultCall = call;
                    }
                    else if (!SameGetResultCall(getResultCall, call))
                    {
                        return false;
                    }
                }
            }

            if (getResultCall is null)
            {
                return false;
            }

            var synth = new SemanticExpression.Local(_nextSynthLocal++, null, getResultCall.Type, getResultCall.Evidence);
            var replacedCondition = SemanticExpressionMap.Map(
                branch.Condition,
                node => SameGetResultCall(node, getResultCall) ? synth : node);
            if (SemanticExpressionWalk.All(replacedCondition).OfType<SemanticExpression.Local>().Any(local => taint.Contains(local.Id))
                || SemanticExpressionWalk.All(replacedCondition).OfType<SemanticExpression.Field>().Any(IsAwaiterField))
            {
                return false;
            }

            plan.ResultSubstitutions[blockId] = (getResultCall, synth);
            defined.Add(synth.Id);
            return true;
        }

        private int? TryThreadedUserTest(
            SemanticStatement.ConditionalBranch split,
            HashSet<int> taint,
            HashSet<int> defined,
            HashSet<int> exceptions,
            AwaitFacts facts)
        {
            if (!blocks.TryGetValue(split.TrueBlock, out var first)
                || !blocks.TryGetValue(split.FalseBlock, out var second)
                || first.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch firstTest
                || second.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch secondTest
                || !TryExtractBranchTest(firstTest, out var firstSubject, out var firstNegated, out var firstConst)
                || !TryExtractBranchTest(secondTest, out var secondSubject, out var secondNegated, out var secondConst)
                || firstConst != secondConst)
            {
                return null;
            }

            var sameSense = firstNegated == secondNegated;
            var targetsMatch = sameSense
                ? firstTest.TrueBlock == secondTest.TrueBlock && firstTest.FalseBlock == secondTest.FalseBlock
                : firstTest.TrueBlock == secondTest.FalseBlock && firstTest.FalseBlock == secondTest.TrueBlock;
            if (!targetsMatch)
            {
                return null;
            }

            var firstArm = new HashSet<int>(taint);
            var firstDefined = new HashSet<int>();
            foreach (var statement in first.Statements.SkipLast(1))
            {
                if (!IsArmStatement(statement, firstArm, facts))
                {
                    return null;
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                {
                    firstDefined.Add(target.Id);
                    firstArm.Add(target.Id);
                }
            }

            var secondArm = new HashSet<int>(taint);
            var secondDefined = new HashSet<int>();
            foreach (var statement in second.Statements.SkipLast(1))
            {
                if (!IsArmStatement(statement, secondArm, facts))
                {
                    return null;
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                {
                    secondDefined.Add(target.Id);
                    secondArm.Add(target.Id);
                }
            }

            bool IsValidSubject(SemanticExpression subject, HashSet<int> armTaint, HashSet<int> armDefs) =>
                subject is SemanticExpression.Local loc
                    ? armDefs.Contains(loc.Id)
                    : AsyncStateMachineGraph.IsSideEffectFree(subject)
                        && SemanticExpressionWalk.All(subject).Any(node =>
                            node is SemanticExpression.Local l && armTaint.Contains(l.Id)
                            || node is SemanticExpression.Field f && IsAwaiterField(f));

            if (!IsValidSubject(firstSubject, firstArm, firstDefined)
                || !IsValidSubject(secondSubject, secondArm, secondDefined))
            {
                return null;
            }

            // 优先续在测试操作数是臂内局部（可由 BindAwaitResults 直接代换为 await 结果）的那一臂。
            int keptId;
            if (firstSubject is SemanticExpression.Local fl && firstDefined.Contains(fl.Id))
            {
                keptId = first.Id;
            }
            else if (secondSubject is SemanticExpression.Local sl && secondDefined.Contains(sl.Id))
            {
                keptId = second.Id;
            }
            else
            {
                return null;
            }

            plan.Excised.UnionWith(first.Statements.SkipLast(1));
            plan.Excised.UnionWith(second.Statements.SkipLast(1));
            defined.UnionWith(firstDefined);
            defined.UnionWith(secondDefined);
            exceptions.UnionWith(first.ExceptionSuccessors);
            exceptions.UnionWith(second.ExceptionSuccessors);
            _sliceBlocks.Add(first.Id);
            _sliceBlocks.Add(second.Id);
            return keptId;
        }

        /// <summary>
        /// 把条件分支拆成统一形态：<c>subject</c> 为被测值（局部或纯字段读），<c>compareConst</c> 为非零比较常数（布尔真假测试为 null），
        /// <c>negated</c> 表示条件取反（<c>== 0</c> / <c>!x</c> / <c>!= c</c>）。
        /// </summary>
        private static bool TryExtractBranchTest(
            SemanticStatement.ConditionalBranch branch,
            out SemanticExpression subject,
            out bool negated,
            out long? compareConst)
        {
            subject = branch.Condition;
            negated = false;
            compareConst = null;

            while (subject is SemanticExpression.Unary { Operator: "!" } notExpr)
            {
                negated = !negated;
                subject = notExpr.Operand;
            }

            if (subject is SemanticExpression.Binary { Operator: "==" or "!=" } binary)
            {
                SemanticExpression? operand = null;
                long value = 0;
                if (SemanticConstants.TryInt64(binary.Right, out value))
                {
                    operand = binary.Left;
                }
                else if (SemanticConstants.TryInt64(binary.Left, out value))
                {
                    operand = binary.Right;
                }

                if (operand is null)
                {
                    return false;
                }

                subject = operand;
                if (value == 0)
                {
                    // `x == 0` 等价于 `!x`，`x != 0` 等价于 `x`。
                    if (binary.Operator == "==")
                    {
                        negated = !negated;
                    }

                    return subject is SemanticExpression.Local or SemanticExpression.Field;
                }

                compareConst = value;
                if (binary.Operator == "!=")
                {
                    negated = !negated;
                }

                return subject is SemanticExpression.Local or SemanticExpression.Field;
            }

            return subject is SemanticExpression.Local or SemanticExpression.Field;
        }

        /// <summary>按 awaiter 分叉的两臂到汇合点之前都是内联 GetResult：只写局部、只调经 awaiter 或臂内值发起的调用。写堆或调用户对象就不是。</summary>
        private bool TakeArms(int split, int joined, HashSet<int> taint, HashSet<int> defined, HashSet<int> exceptions, TypeKey? resultType, AwaitFacts facts)
        {
            var arm = new HashSet<int>(taint);
            var region = new List<SemanticBlock>();
            var seen = new HashSet<int> { split, joined };
            var pending = new Stack<int>(SemanticReachability.StatementSuccessors(blocks[split]));
            while (pending.TryPop(out var id))
            {
                if (!seen.Add(id) || !blocks.TryGetValue(id, out var block))
                {
                    continue;
                }

                region.Add(block);
                foreach (var successor in SemanticReachability.StatementSuccessors(block))
                {
                    pending.Push(successor);
                }

                if (region.Count > 64)
                {
                    return false;
                }
            }

            // 两轮：循环（内联的接口搜索）里后面定义的局部前面就读。
            for (var pass = 0; pass < 2; pass++)
            {
                foreach (var statement in region.SelectMany(block => block.Statements))
                {
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                    {
                        arm.Add(target.Id);
                    }
                }
            }

            // 菱形内的块只能由本次分叉或其内部块进入：若某块还有外部前驱（例如其他用户早退路径也共享 `x = 0; goto epilogue;`），
            // 切除其中的语句会删掉外部路径的赋值、留下未定义局部，应交由 TryCollapseInlinedGetResultSplit 按单臂处理。
            var regionBlockIds = region.Select(block => block.Id).ToHashSet();
            regionBlockIds.Add(split);
            foreach (var block in region)
            {
                if (_predecessors.TryGetValue(block.Id, out var preds)
                    && preds.Any(pred => !regionBlockIds.Contains(pred)))
                {
                    return false;
                }
            }

            var taken = new List<SemanticStatement>();
            var armDefined = new HashSet<int>();
            foreach (var statement in region.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.Branch or SemanticStatement.ConditionalBranch or SemanticStatement.Throw)
                {
                    continue;
                }

                if (!IsArmStatement(statement, arm, facts))
                {
                    if (Trace)
                    {
                        Console.Error.WriteLine($"[async-arm] B{split}→B{joined} 臂里这一句不是内联的 GetResult：{SemanticDump.Statement(statement)}");
                    }

                    return false;
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                {
                    armDefined.Add(target.Id);
                }

                taken.Add(statement);
            }

            // 菱形内定义且在菱形外仍有读取的局部超过 1 个（例如两臂都把 ValueTuple 结果拆成多颗局部再汇合）时，
            // 整段切除必然导致 BindAwaitResults 报 multiple-await-results；
            // 或者唯一外泄局部实际上是 await 结果的字段投影/用户运算（例如两臂都只把 `ValueTuple<bool,...>.Item1` 赋给外泄局部），
            // 整段切除会丢掉 `.Item1` 并把整颗元组误赋给布尔局部；均放弃整段切除，交由
            // TryCollapseInlinedGetResultSplit 仅切除单臂的 GetResult 前缀并保留拆字段后的用户代码。
            if (armDefined.Count >= 1)
            {
                var regionIds = region.Select(block => block.Id).ToHashSet();
                regionIds.Add(split);
                var liveOut = new HashSet<int>();
                foreach (var block in moveNext.Blocks)
                {
                    if (regionIds.Contains(block.Id))
                    {
                        continue;
                    }

                    foreach (var stmt in block.Statements)
                    {
                        if (plan.Excised.Contains(stmt))
                        {
                            continue;
                        }

                        var valueReads = stmt switch
                        {
                            SemanticStatement.Assign { Value: var v } when LocalStorageWritten(stmt) is not null => SemanticExpressionWalk.All(v),
                            SemanticStatement.StoreIntrinsic { Arguments: var a } s when LocalStorageWritten(stmt) is not null =>
                                a.Where((_, i) => i != StoreDestinationIndex(s)).SelectMany(SemanticExpressionWalk.All),
                            _ => SemanticExpressionWalk.All(stmt)
                        };
                        foreach (var node in valueReads)
                        {
                            if (node is SemanticExpression.Local loc && armDefined.Contains(loc.Id))
                            {
                                liveOut.Add(loc.Id);
                                if (liveOut.Count > 1)
                                {
                                    return false;
                                }
                            }
                        }
                    }
                }

                // void await（GetResult 返回 System.Void）或结果类型未知时，不产出结果值：菱形内若仍有外泄局部定义
                // （如两臂都尾复制了 `retVal = 0`），那是紧随 await 之后的用户语句，绝不能整段切除并误绑成 `retVal = await voidTask`。
                if (liveOut.Count > 0 && (resultType is null || resultType is { Namespace: "System", Name: "Void" }))
                {
                    return false;
                }

                if (liveOut.Count == 1 && resultType is { } expectedResult && expectedResult is not { Namespace: "System", Name: "Void" })
                {
                    var outId = liveOut.First();
                    var armAssigns = new Dictionary<int, List<SemanticExpression>>();
                    foreach (var stmt in taken)
                    {
                        if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var val })
                        {
                            if (!armAssigns.TryGetValue(tgt.Id, out var list))
                            {
                                armAssigns[tgt.Id] = list = [];
                            }

                            list.Add(val);
                        }
                    }

                    if (IsProjectedOrComputedFromResult(outId, armAssigns, expectedResult, depth: 0))
                    {
                        if (Trace)
                        {
                            Console.Error.WriteLine($"[async-arm] B{split}→B{joined} 外泄局部 t{outId} 是 await 结果 {expectedResult.Name} 的子字段投影或运算，交由 TryCollapseInlinedGetResultSplit");
                        }

                        return false;
                    }
                }
            }

            static bool IsProjectedOrComputedFromResult(
                int localId,
                Dictionary<int, List<SemanticExpression>> assigns,
                TypeKey expectedResult,
                int depth)
            {
                if (depth > 4 || !assigns.TryGetValue(localId, out var values))
                {
                    return false;
                }

                foreach (var value in values)
                {
                    if (value is SemanticExpression.Local rhsLoc
                        && rhsLoc.Id != localId
                        && IsProjectedOrComputedFromResult(rhsLoc.Id, assigns, expectedResult, depth + 1))
                    {
                        return true;
                    }

                    if (value is SemanticExpression.Binary or SemanticExpression.Unary { Operator: "!" or "-" or "~" })
                    {
                        return true;
                    }

                    if (value is SemanticExpression.Field { Receiver: not null } projected
                        && ContainsResultReceiver(projected.Receiver, expectedResult))
                    {
                        return true;
                    }
                }

                return false;
            }

            static bool ContainsResultReceiver(SemanticExpression receiver, TypeKey expectedResult) =>
                receiver.Type is TypeConstraint.ManagedValue { Type: var recvType } && TypeKey.SameDefinition(recvType, expectedResult)
                || receiver is SemanticExpression.Field { Receiver: { } outer } && ContainsResultReceiver(outer, expectedResult);

            plan.Excised.UnionWith(taken);
            defined.UnionWith(armDefined);
            foreach (var block in region)
            {
                _sliceBlocks.Add(block.Id);
                exceptions.UnionWith(block.ExceptionSuccessors);
            }

            return true;
        }

        /// <summary>
        /// 内联 <c>UniTask&lt;T&gt;.Awaiter.GetResult()</c> 的快/慢分叉（<c>if (task.source == null) { r = task.result; U(r) } else { r = source.GetResult(token); U(r) }</c>）：
        /// Clang 常把用户续体 <c>U(r)</c>（<c>op_Equality</c>、<c>new TransactionInfo</c>、<c>LogLoadFailure</c>、或 <c>ValueTuple</c> 多字段拆解）
        /// 尾复制或跳线进两臂，导致 <see cref="TakeArms"/> 遇到用户副作用或多结果外泄。
        /// 在证明分支条件是 awaiter 源的空值判别后，选出最干净的一臂（优先快臂，否则慢臂），仅切除该臂取得单颗 await 结果的前缀
        /// （或把该臂直接读取的唯一 <c>awaiter.task.result</c> 替换为单颗结果局部），并把另一臂的异常边并入 <paramref name="exceptions"/>，
        /// 随后把分叉直接跳入保留臂的续体。
        /// </summary>
        private bool TryCollapseInlinedGetResultSplit(
            int splitBlockId,
            SemanticStatement.ConditionalBranch branch,
            HashSet<int> taint,
            HashSet<int> defined,
            HashSet<int> exceptions,
            TypeKey? resultType,
            AwaitFacts facts)
        {
            if (!TryExtractNullCheck(branch, taint, out var nullArmId, out var nonNullArmId))
            {
                return false;
            }

            var isVoidResult = resultType is null or { Namespace: "System", Name: "Void" };
            var hasJoin = _postDominators.TryGetValue(splitBlockId, out var joinId);

            // 优先选不需要字段代换的干净臂：
            // 1) 快臂 void 或整颗结果局部前缀；
            // 2) 慢臂真正的 GetResult 调用（整颗结果局部，例如 UpdateLoopAsync 的 B137/B138 保留干净的 .Item1/.Item2）；
            // 3) 快臂的整颗 result 字段代换（例如 LoadSceneAsync 的 B35 直接拆 ValueTuple<Handle, bool, Exception> 子字段）。
            if (TryKeepFastNullArm(splitBlockId, nullArmId, taint, resultType, isVoidResult, facts, hasJoin ? joinId : null, allowSubstitution: false,
                    out var entry, out var excised, out var touchedBlocks, out var resultLocal, out var substitution, out var armExceptions)
                || TryKeepSlowCallArm(splitBlockId, nonNullArmId, taint, resultType, isVoidResult, facts, hasJoin ? joinId : null,
                    out entry, out excised, out touchedBlocks, out resultLocal, out substitution, out armExceptions)
                || TryKeepFastNullArm(splitBlockId, nullArmId, taint, resultType, isVoidResult, facts, hasJoin ? joinId : null, allowSubstitution: true,
                    out entry, out excised, out touchedBlocks, out resultLocal, out substitution, out armExceptions))
            {
                plan.Excised.UnionWith(excised);
                _sliceBlocks.Add(splitBlockId);
                _sliceBlocks.UnionWith(touchedBlocks);
                if (substitution is { } sub)
                {
                    plan.ResultSubstitutions[sub.BlockId] = (sub.Target, sub.Replacement);
                }

                if (resultLocal is { } id)
                {
                    defined.Add(id);
                }

                exceptions.UnionWith(armExceptions);
                CollectArmPrefixExceptions(nonNullArmId, hasJoin ? joinId : null, exceptions);
                CollectArmPrefixExceptions(nullArmId, hasJoin ? joinId : null, exceptions);
                plan.SliceJumps[branch] = entry;
                return true;
            }

            return false;
        }

        private static bool TryExtractNullCheck(
            SemanticStatement.ConditionalBranch branch,
            HashSet<int> taint,
            out int nullArmId,
            out int nonNullArmId)
        {
            nullArmId = 0;
            nonNullArmId = 0;
            if (!TryExtractBranchTest(branch, out var subject, out var negated, out var compareConst)
                || compareConst is not null)
            {
                return false;
            }

            var isTainted = SemanticExpressionWalk.All(subject).Any(node =>
                node is SemanticExpression.Local local && taint.Contains(local.Id)
                || node is SemanticExpression.Field field && IsAwaiterField(field));
            if (!isTainted || !AsyncStateMachineGraph.IsSideEffectFree(subject))
            {
                return false;
            }

            // negated == true 表示条件是 `subject == 0` / `!subject`，故 TrueBlock 是 nullArm；反之 FalseBlock 是 nullArm。
            nullArmId = negated ? branch.TrueBlock : branch.FalseBlock;
            nonNullArmId = negated ? branch.FalseBlock : branch.TrueBlock;
            return true;
        }

        private bool TryKeepFastNullArm(
            int splitBlockId,
            int armId,
            HashSet<int> taint,
            TypeKey? resultType,
            bool isVoidResult,
            AwaitFacts facts,
            int? joinId,
            bool allowSubstitution,
            out int entryBlockId,
            out List<SemanticStatement> excised,
            out HashSet<int> touchedBlocks,
            out int? resultLocalId,
            out (int BlockId, SemanticExpression Target, SemanticExpression.Local Replacement)? substitution,
            out HashSet<int> armExceptions)
        {
            entryBlockId = armId;
            excised = [];
            touchedBlocks = [];
            resultLocalId = null;
            substitution = null;
            armExceptions = [];
            if (!blocks.TryGetValue(armId, out var armBlock))
            {
                return false;
            }

            bool ContainsTaint(SemanticExpression expr, HashSet<int> activeTaint) =>
                SemanticExpressionWalk.All(expr).Any(node =>
                    node is SemanticExpression.Local loc && activeTaint.Contains(loc.Id)
                    || node is SemanticExpression.Field f && IsAwaiterField(f));

            bool RemainingHasTaint(SemanticBlock block, int fromIndex, HashSet<int> activeTaint, SemanticExpression? ignored = null)
            {
                for (var i = fromIndex; i < block.Statements.Length; i++)
                {
                    var stmt = block.Statements[i];
                    if (plan.Excised.Contains(stmt))
                    {
                        continue;
                    }

                    // 只检查语句的值读取：后续另一个 await 覆写复用的 awaiter 局部目标不算读取本次 awaiter。
                    var reads = stmt switch
                    {
                        SemanticStatement.Assign { Value: var v } when LocalStorageWritten(stmt) is not null => SemanticExpressionWalk.All(v),
                        SemanticStatement.StoreIntrinsic { Arguments: var a } s when LocalStorageWritten(stmt) is not null =>
                            a.Where((_, idx) => idx != StoreDestinationIndex(s)).SelectMany(SemanticExpressionWalk.All),
                        _ => SemanticExpressionWalk.All(stmt)
                    };
                    if (ignored is not null)
                    {
                        var mapped = SemanticExpressionMap.Map(stmt, node => SemanticDefinitions.StructurallyEqual(node, ignored)
                            ? new SemanticExpression.Constant(0L, node.Type, node.Evidence)
                            : node);
                        reads = mapped switch
                        {
                            SemanticStatement.Assign { Value: var v } when LocalStorageWritten(mapped) is not null => SemanticExpressionWalk.All(v),
                            SemanticStatement.StoreIntrinsic { Arguments: var a } s when LocalStorageWritten(mapped) is not null =>
                                a.Where((_, idx) => idx != StoreDestinationIndex(s)).SelectMany(SemanticExpressionWalk.All),
                            _ => SemanticExpressionWalk.All(mapped)
                        };
                    }

                    if (reads.Any(node =>
                        node is SemanticExpression.Local loc && activeTaint.Contains(loc.Id)
                        || node is SemanticExpression.Field f && IsAwaiterField(f)))
                    {
                        return true;
                    }
                }

                return false;
            }

            // 情况 1：void await，或在慢臂 TryKeepSlowCallArm 确认没有 GetResult 绑定后的丢弃结果 await
            // （例如 `await task.SuppressCancellationThrow();`）：
            // 非 void await 在尝试慢臂之前绝不能靠 pureNoReadArm 抢先走快臂——当 Clang 在 `source == null` 同步快臂里
            // 常量传播了 `result = default`（如 `r = await (cond ? UniTask.FromResult(0) : FetchAsync());`），
            // 抢先走快臂会把 `r = await task;` 错折成 `await task; r = 0;` 并丢弃慢臂的 GetResult()！
            var pureNoReadArm = (isVoidResult || allowSubstitution) && !RemainingHasTaint(armBlock, 0, taint);
            if (pureNoReadArm
                && armBlock.Statements.Count(s => !plan.Excised.Contains(s)) == 1
                && armBlock.Statements[^1] is SemanticStatement.Branch emptyJump
                && blocks.TryGetValue(emptyJump.TargetBlock, out var jumpTarget)
                && RemainingHasTaint(jumpTarget, 0, taint))
            {
                pureNoReadArm = false;
            }

            if (pureNoReadArm)
            {
                return true;
            }

            // 需要切除或代换臂内语句时，该臂必须仅由当前分叉块进入，保证不污染其他路径。
            if (_predecessors.GetValueOrDefault(armId) is not [var solePred] || solePred != splitBlockId)
            {
                return false;
            }

            // 情况 2：臂开头有 1..k 条取 awaiter.task.result 的纯前缀，恰好定义 1 颗整颗结果局部，之后用户续体不再碰 awaiter。
            var armTaint = new HashSet<int>(taint);
            var prefixExcised = new List<SemanticStatement>();
            int? definedResult = null;
            var stopIndex = 0;
            for (var i = 0; i < armBlock.Statements.Length; i++)
            {
                var stmt = armBlock.Statements[i];
                if (stmt is SemanticStatement.Branch or SemanticStatement.ConditionalBranch or SemanticStatement.IndirectBranch or SemanticStatement.Return or SemanticStatement.Throw)
                {
                    stopIndex = i;
                    break;
                }

                if (plan.Excised.Contains(stmt))
                {
                    stopIndex = i + 1;
                    continue;
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                    && ContainsTaint(value, armTaint)
                    && AsyncStateMachineGraph.IsSideEffectFree(value))
                {
                    var valueType = AsyncStateMachineGraph.TypeOf(value);
                    var isMetadata = IsAwaiterMetadataField(value);
                    var isWholeResult = !isMetadata
                        && ((resultType is { } expected
                                && valueType is { } actual
                                && TypeKey.SameDefinition(expected, actual))
                            // 共享泛型 `UniTask<T>.Awaiter` 的 `task.result` 字段在 IR 里常被擦成 Unknown/object：
                            // 只要是从 awaiter/task 直接读出的 `.result` 字段，即整颗 await 结果。
                            || (!isVoidResult
                                && valueType is null
                                && value is SemanticExpression.Field { Key.Name: "result" }));
                    if (isWholeResult)
                    {
                        if (definedResult is not null && definedResult != target.Id)
                        {
                            definedResult = null;
                            break;
                        }

                        definedResult = target.Id;
                        prefixExcised.Add(stmt);
                        stopIndex = i + 1;
                        // 取到整颗结果后立刻停下：紧随其后的 `.Item1`/`.Item2` 拆解与用户条件留在续体里。
                        break;
                    }

                    // 尚未定义结果且结果类型未知时，允许接受单条纯结果取出（例如 `x21 = awaiter.task.result`），
                    // 但绝不把 awaiter 自身的 metadata 字段（version/token/source/state）当作结果。
                    if (!isMetadata && resultType is null && !isVoidResult && definedResult is null)
                    {
                        definedResult = target.Id;
                        prefixExcised.Add(stmt);
                        stopIndex = i + 1;
                        break;
                    }

                    prefixExcised.Add(stmt);
                    armTaint.Add(target.Id);
                    stopIndex = i + 1;
                    continue;
                }

                stopIndex = i;
                break;
            }

            if (definedResult is { } foundResult && !RemainingHasTaint(armBlock, stopIndex, armTaint))
            {
                excised = prefixExcised;
                touchedBlocks.Add(armId);
                resultLocalId = foundResult;
                armExceptions.UnionWith(armBlock.ExceptionSuccessors);
                return true;
            }

            // 情况 3：快臂没有先把 `awaiter.task.result` 拷进单颗局部，而是直接从其子字段拆解（如 ValueTuple<Handle, bool, Exception> 的 Item1/Item2/Item3）。
            // 若臂内所有对 awaiter 的读取都完全包含在唯一一个与 resultType 同定义的无副作用字段读 `resultExpr` 下，
            // 则用一颗合成结果局部代换该字段读并绑定为 await 的唯一结果。
            if (allowSubstitution && resultType is { } expectedResult)
            {
                SemanticExpression? uniqueResultExpr = null;
                var consistent = true;
                foreach (var stmt in armBlock.Statements)
                {
                    if (plan.Excised.Contains(stmt))
                    {
                        continue;
                    }

                    foreach (var node in SemanticExpressionWalk.All(stmt))
                    {
                        if (node is SemanticExpression.Field field
                            && !IsAwaiterMetadataField(field)
                            && AsyncStateMachineGraph.IsSideEffectFree(field)
                            && AsyncStateMachineGraph.TypeOf(field) is { } fieldType
                            && TypeKey.SameDefinition(expectedResult, fieldType)
                            && ContainsTaint(field, taint))
                        {
                            if (uniqueResultExpr is null)
                            {
                                uniqueResultExpr = field;
                            }
                            else if (!SemanticDefinitions.StructurallyEqual(uniqueResultExpr, field))
                            {
                                consistent = false;
                                break;
                            }
                        }
                    }

                    if (!consistent)
                    {
                        break;
                    }
                }

                if (consistent && uniqueResultExpr is not null && !RemainingHasTaint(armBlock, 0, taint, uniqueResultExpr))
                {
                    var synth = new SemanticExpression.Local(_nextSynthLocal++, null, uniqueResultExpr.Type, uniqueResultExpr.Evidence);
                    touchedBlocks.Add(armId);
                    resultLocalId = synth.Id;
                    substitution = (armId, uniqueResultExpr, synth);
                    armExceptions.UnionWith(armBlock.ExceptionSuccessors);
                    return true;
                }
            }

            return false;
        }

        private bool TryKeepSlowCallArm(
            int splitBlockId,
            int armId,
            HashSet<int> taint,
            TypeKey? resultType,
            bool isVoidResult,
            AwaitFacts facts,
            int? joinId,
            out int entryBlockId,
            out List<SemanticStatement> excised,
            out HashSet<int> touchedBlocks,
            out int? resultLocalId,
            out (int BlockId, SemanticExpression Target, SemanticExpression.Local Replacement)? substitution,
            out HashSet<int> armExceptions)
        {
            entryBlockId = armId;
            excised = [];
            touchedBlocks = [];
            resultLocalId = null;
            substitution = null;
            armExceptions = [];

            var armTaint = new HashSet<int>(taint);
            var setupLocals = new HashSet<int>();
            var currentId = armId;
            var expectedPred = splitBlockId;
            var seen = new HashSet<int>();
            var sawAwaiterCall = false;
            int? definedResult = null;

            bool ContainsTaint(SemanticExpression expr) =>
                SemanticExpressionWalk.All(expr).Any(node =>
                    node is SemanticExpression.Local loc && armTaint.Contains(loc.Id)
                    || node is SemanticExpression.Field f && IsAwaiterField(f));

            bool ContainsArmRef(SemanticExpression expr) =>
                SemanticExpressionWalk.All(expr).Any(node =>
                    node is SemanticExpression.Local loc && (armTaint.Contains(loc.Id) || setupLocals.Contains(loc.Id))
                    || node is SemanticExpression.Field f && IsAwaiterField(f));

            for (var hops = 0; hops < 4 && seen.Add(currentId) && blocks.TryGetValue(currentId, out var block); hops++)
            {
                if (_predecessors.GetValueOrDefault(currentId) is not [var solePred] || solePred != expectedPred)
                {
                    return false;
                }

                var stopIndex = -1;
                for (var i = 0; i < block.Statements.Length; i++)
                {
                    var stmt = block.Statements[i];
                    if (stmt is SemanticStatement.Branch or SemanticStatement.ConditionalBranch or SemanticStatement.IndirectBranch or SemanticStatement.Return or SemanticStatement.Throw)
                    {
                        stopIndex = i;
                        break;
                    }

                    if (plan.Excised.Contains(stmt))
                    {
                        continue;
                    }

                    var isCallStmt = stmt switch
                    {
                        SemanticStatement.Assign { Value: var v } => !AsyncStateMachineGraph.IsSideEffectFree(v) && IsAwaiterOperation(v, ContainsTaint, facts),
                        SemanticStatement.Expression { Value: var v } => !AsyncStateMachineGraph.IsSideEffectFree(v) && IsAwaiterOperation(v, ContainsTaint, facts),
                        _ => false
                    };

                    if (isCallStmt)
                    {
                        if (sawAwaiterCall)
                        {
                            stopIndex = i;
                            break;
                        }

                        sawAwaiterCall = true;
                        excised.Add(stmt);
                        touchedBlocks.Add(currentId);
                        armExceptions.UnionWith(block.ExceptionSuccessors);
                        if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                        {
                            definedResult = target.Id;
                        }

                        stopIndex = i + 1;
                        break;
                    }

                    if (!sawAwaiterCall && TryTakeSliceStatement(stmt, armTaint, new HashSet<int>(), resultType, facts))
                    {
                        excised.Add(stmt);
                        touchedBlocks.Add(currentId);
                        armExceptions.UnionWith(block.ExceptionSuccessors);
                        continue;
                    }

                    // GetResult 调用前的纯实参准备（例如从栈溢出槽读回 short token：`x22 = load.unknown(sp, 136)`）：
                    // 无副作用写进单用局部，后续校验该局部不逃出当前切除前缀即可安全随调用一起切除。
                    if (!sawAwaiterCall
                        && stmt is SemanticStatement.Assign { Target: SemanticExpression.Local setupTarget, Value: var setupValue }
                        && AsyncStateMachineGraph.IsSideEffectFree(setupValue))
                    {
                        setupLocals.Add(setupTarget.Id);
                        excised.Add(stmt);
                        touchedBlocks.Add(currentId);
                        armExceptions.UnionWith(block.ExceptionSuccessors);
                        continue;
                    }

                    stopIndex = i;
                    break;
                }

                if (!sawAwaiterCall)
                {
                    if (stopIndex >= 0
                        && block.Statements[stopIndex] is SemanticStatement.Branch jump
                        && jump.TargetBlock != joinId)
                    {
                        expectedPred = currentId;
                        currentId = jump.TargetBlock;
                        continue;
                    }

                    return false;
                }

                // 若切除了调用前的纯实参准备局部，确认这些局部在切除块之外没有读者。
                if (setupLocals.Count > 0)
                {
                    foreach (var other in moveNext.Blocks)
                    {
                        if (touchedBlocks.Contains(other.Id))
                        {
                            continue;
                        }

                        foreach (var otherStmt in other.Statements)
                        {
                            if (!plan.Excised.Contains(otherStmt)
                                && SemanticExpressionWalk.All(otherStmt).Any(node => node is SemanticExpression.Local loc && setupLocals.Contains(loc.Id)))
                            {
                                return false;
                            }
                        }
                    }
                }

                // 已在当前块切除了唯一的 GetResult 调用：校验剩余语句不再读 awaiter 或被切除的准备局部。
                if (stopIndex < block.Statements.Length
                    && block.Statements[stopIndex] is SemanticStatement.Branch nextJump)
                {
                    entryBlockId = nextJump.TargetBlock;
                    // 若后继块还有残留 awaiter 读则放弃。
                    if (blocks.TryGetValue(entryBlockId, out var nextBlock)
                        && nextBlock.Statements.Any(s => !plan.Excised.Contains(s)
                            && SemanticExpressionWalk.All(s).Any(ContainsArmRef)))
                    {
                        return false;
                    }

                    resultLocalId = definedResult;
                    return true;
                }

                for (var i = stopIndex; i < block.Statements.Length; i++)
                {
                    var rest = block.Statements[i];
                    if (!plan.Excised.Contains(rest)
                        && SemanticExpressionWalk.All(rest).Any(ContainsArmRef))
                    {
                        return false;
                    }
                }

                entryBlockId = currentId;
                resultLocalId = definedResult;
                return true;
            }

            return false;
        }

        private void CollectArmPrefixExceptions(int startId, int? joinId, HashSet<int> exceptions)
        {
            var seen = new HashSet<int>();
            var pending = new Stack<int>();
            pending.Push(startId);
            while (pending.TryPop(out var id) && seen.Count < 8)
            {
                if (id == joinId || !seen.Add(id) || !blocks.TryGetValue(id, out var block))
                {
                    continue;
                }

                exceptions.UnionWith(block.ExceptionSuccessors);
                if (block.Statements.LastOrDefault() is SemanticStatement.Branch jump)
                {
                    pending.Push(jump.TargetBlock);
                }
            }
        }

        private static int NextLocalId(SemanticMethod method) =>
            method.Blocks
                .SelectMany(block => block.Statements)
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .DefaultIfEmpty(0)
                .Max() + 1;

        /// <summary>臂里的一条语句：无副作用的取值写局部 / 帧内存储；调用的接收者（静态调用的首实参）、构造或运行时操作的实参读到 awaiter 或臂内的值。其余实参（拆进寄存器的 token）只是输入。</summary>
        private bool IsArmStatement(SemanticStatement statement, HashSet<int> arm, AwaitFacts facts)
        {
            bool Reads(SemanticExpression expression) =>
                SemanticExpressionWalk.All(expression).Any(node =>
                    node is SemanticExpression.Local local && (arm.Contains(local.Id) || IsAwaitRoot(local, facts))
                    || node is SemanticExpression.Field field && IsAwaiterField(field));
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }:
                    return AsyncStateMachineGraph.IsSideEffectFree(value) || IsAwaiterOperation(value, Reads, facts);
                case SemanticStatement.Expression { Value: var value }:
                    return AsyncStateMachineGraph.IsSideEffectFree(value) || IsAwaiterOperation(value, Reads, facts);
                case SemanticStatement.Assign { Value: var value } when LocalStorageWritten(statement) is { } written && arm.Contains(written):
                    return AsyncStateMachineGraph.IsSideEffectFree(value);
                case SemanticStatement.StoreIntrinsic { Arguments: var arguments } when LocalStorageWritten(statement) is { } written && arm.Contains(written):
                    return arguments.All(AsyncStateMachineGraph.IsSideEffectFree);
                default:
                    return false;
            }
        }

        /// <summary>
        /// 按 await 模式从元数据推出的结果类型：结果值的读不带污点。awaitable 还没定时只能靠 awaiter 类型。推不出（void、未解析）时为空。
        /// </summary>
        private TypeKey? ResultTypeOf(AwaitFacts facts) =>
            facts.AwaiterType is { } awaiter
            && fields is IMethodReturnTypeLookup returns
            && returns.MethodReturnType(new MethodKey(awaiter, "GetResult")) is { } result
            && result is not TypeConstraint.Unknown
                ? AsyncStateMachineGraph.TypeOf(result)
                : null;

        // ---------------------------------------------------------------- 图

        /// <summary><paramref name="start"/> 穿过只写帧内存储的块（φ 拷贝、awaiter 的逐字段搬运）依次到达的块。</summary>
        private List<int> Chain(int start)
        {
            var chain = new List<int>();
            var current = start;
            var seen = new HashSet<int>();
            while (seen.Add(current) && blocks.TryGetValue(current, out var block))
            {
                chain.Add(current);
                if (block.Statements.LastOrDefault() is not SemanticStatement.Branch jump
                    || !block.Statements.SkipLast(1).All(statement => statement is SemanticStatement.Assign { Value: var value }
                        && LocalStorageWritten(statement) is not null
                        && AsyncStateMachineGraph.IsSideEffectFree(value)))
                {
                    break;
                }

                current = jump.TargetBlock;
            }

            return chain;
        }

        /// <summary>从入口走得到的块（含异常边、跳转表边）：折叠留下的死块不能算前驱，否则唯一前驱、切片入口都判错。</summary>
        private static HashSet<int> Reachable(SemanticMethod method, ISwitchStructureProvider? switches)
        {
            var blocks = method.Blocks.ToDictionary(block => block.Id);
            var seen = new HashSet<int>();
            var pending = new Stack<int>();
            pending.Push(method.EntryBlockId);
            while (pending.TryPop(out var id))
            {
                if (!seen.Add(id) || !blocks.TryGetValue(id, out var block))
                {
                    continue;
                }

                foreach (var successor in NormalSuccessors(method, block, switches).Concat(block.ExceptionSuccessors))
                {
                    pending.Push(successor);
                }
            }

            return seen;
        }

        private static Dictionary<int, List<int>> Predecessors(SemanticMethod method, ISwitchStructureProvider? switches)
        {
            var reachable = Reachable(method, switches);
            var predecessors = new Dictionary<int, List<int>>();
            foreach (var block in method.Blocks.Where(block => reachable.Contains(block.Id)))
            {
                foreach (var successor in NormalSuccessors(method, block, switches))
                {
                    if (!predecessors.TryGetValue(successor, out var list))
                    {
                        predecessors[successor] = list = [];
                    }

                    if (!list.Contains(block.Id))
                    {
                        list.Add(block.Id);
                    }
                }
            }

            return predecessors;
        }

        private static IEnumerable<int> NormalSuccessors(SemanticMethod method, SemanticBlock block, ISwitchStructureProvider? switches)
        {
            if (block.Statements.LastOrDefault() is SemanticStatement.IndirectBranch
                && switches?.GetSwitch(method, block) is { } table)
            {
                return table.Cases.Select(item => item.TargetBlock).Append(table.DefaultBlock);
            }

            return SemanticReachability.StatementSuccessors(block);
        }

        /// <summary>
        /// 每块的直接后支配块（只看 return 出口：throw 的路径不算走到汇合点，内联 GetResult 里抛异常的一臂不挡汇合）。走不到 return 的块没有。
        /// </summary>
        private static Dictionary<int, int> PostDominators(SemanticMethod method, ISwitchStructureProvider? switches)
        {
            const int exit = int.MinValue;
            var successors = method.Blocks.ToDictionary(
                block => block.Id,
                block => block.Statements.LastOrDefault() is SemanticStatement.Return
                    ? [exit]
                    : NormalSuccessors(method, block, switches).Distinct().ToArray());
            var sets = new Dictionary<int, HashSet<int>>();
            var changed = true;
            while (changed)
            {
                changed = false;
                foreach (var block in method.Blocks.AsEnumerable().Reverse())
                {
                    HashSet<int>? meet = null;
                    foreach (var successor in successors[block.Id])
                    {
                        if (successor == exit)
                        {
                            meet = [];
                            continue;
                        }

                        if (!sets.TryGetValue(successor, out var next))
                        {
                            continue;
                        }

                        if (meet is null)
                        {
                            meet = [.. next];
                        }
                        else
                        {
                            meet.IntersectWith(next);
                        }
                    }

                    if (meet is null)
                    {
                        continue;
                    }

                    meet.Add(block.Id);
                    if (!sets.TryGetValue(block.Id, out var old) || !old.SetEquals(meet))
                    {
                        sets[block.Id] = meet;
                        changed = true;
                    }
                }
            }

            var result = new Dictionary<int, int>();
            foreach (var (id, set) in sets)
            {
                // 严格后支配者里集合最大的那个离得最近。
                var nearest = set.Where(other => other != id).OrderByDescending(other => sets[other].Count).Cast<int?>().FirstOrDefault();
                if (nearest is { } found)
                {
                    result[id] = found;
                }
            }

            return result;
        }

        private static Dictionary<int, List<SemanticExpression>> AllDefinitions(SemanticMethod method)
        {
            var definitions = new Dictionary<int, List<SemanticExpression>>();
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    if (!definitions.TryGetValue(target.Id, out var list))
                    {
                        definitions[target.Id] = list = [];
                    }

                    list.Add(value);
                }
            }

            return definitions;
        }

        private static SemanticExpression.Local? RootLocal(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Local local => local,
                SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } => RootLocal(receiver),
                _ => null
            };

        /// <summary>这条语句只写帧内存储：局部本身、值类型局部的字段、地址是局部的 store。写到的局部。</summary>
        private static int? LocalStorageWritten(SemanticStatement statement) =>
            statement switch
            {
                SemanticStatement.Assign { Target: var target } => StorageRoot(target),
                SemanticStatement.StoreIntrinsic store => StoreDestination(store),
                _ => null
            };

        private static int? StorageRoot(SemanticExpression target) =>
            target switch
            {
                SemanticExpression.Local local => local.Id,
                SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } receiver } => StorageRoot(receiver),
                _ => null
            };
    }

    /// <summary>规划外也要用：这条语句只写帧内存储时写到的局部。</summary>
    internal static int? WrittenLocal(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign { Target: var target } => Root(target),
            SemanticStatement.StoreIntrinsic store => StoreDestination(store),
            _ => null
        };

    /// <summary><c>store.unknown(v, 基址, 位移?)</c> / <c>store.compound(v, v2?, 基址, 位移?)</c> 的基址是局部时给出它。</summary>
    internal static int? StoreDestination(SemanticStatement.StoreIntrinsic store) =>
        store.Name.StartsWith("store.", StringComparison.Ordinal)
        && StoreDestinationIndex(store) is { } index
        && store.Arguments[index] is SemanticExpression.Local address
            ? address.Id
            : null;

    /// <summary>基址实参的下标：统一按 <c>StoreIntrinsic</c> 的显式 <c>ValueCount</c> 或 <c>store.unknown</c> / <c>store.compound</c> 元数判定。</summary>
    internal static int? StoreDestinationIndex(SemanticStatement.StoreIntrinsic store) =>
        AsyncStateMachineGraph.StoreBaseIndex(store);

    private static bool IsAwaiterMetadataField(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Field { Key.Name: { } name })
        {
            return false;
        }

        var stem = CompilerGeneratedNames.AutoPropertyStem(name);
        return stem.Equals("version", StringComparison.OrdinalIgnoreCase)
            || stem.Equals("_version", StringComparison.OrdinalIgnoreCase)
            || stem.Equals("m_version", StringComparison.OrdinalIgnoreCase)
            || stem.Equals("token", StringComparison.OrdinalIgnoreCase)
            || stem.Equals("_token", StringComparison.OrdinalIgnoreCase)
            || stem.Equals("m_token", StringComparison.OrdinalIgnoreCase)
            || stem.Equals("source", StringComparison.OrdinalIgnoreCase)
            || stem.Equals("_source", StringComparison.OrdinalIgnoreCase)
            || stem.Equals("m_source", StringComparison.OrdinalIgnoreCase)
            || stem.Equals("state", StringComparison.OrdinalIgnoreCase)
            || stem.Equals("_state", StringComparison.OrdinalIgnoreCase)
            || stem.Equals("m_state", StringComparison.OrdinalIgnoreCase)
            || stem.Equals("flags", StringComparison.OrdinalIgnoreCase)
            || stem.Equals("_flags", StringComparison.OrdinalIgnoreCase)
            || stem.Equals("continuation", StringComparison.OrdinalIgnoreCase)
            || stem.Equals("_continuation", StringComparison.OrdinalIgnoreCase);
    }

    private static int? Root(SemanticExpression target) =>
        target switch
        {
            SemanticExpression.Local local => local.Id,
            SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } receiver } => Root(receiver),
            _ => null
        };
}
