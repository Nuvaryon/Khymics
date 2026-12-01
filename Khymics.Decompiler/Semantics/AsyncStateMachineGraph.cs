using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 在 async 状态机 <c>MoveNext</c> 的 CFG 上摘掉编译器簿记、保留用户控制流，得到 <c>async</c> 方法体的块图。
///
/// Roslyn 的形状与 Unity 版本无关：入口按 <c>&lt;&gt;1__state</c> 分发到各 resume 标签（初值 -1 走 begin）；
/// 每个 await 是 <c>awaiter = e.GetAwaiter(); if (!awaiter.IsCompleted) { state = k; &lt;&gt;u__k = awaiter;
/// builder.AwaitUnsafeOnCompleted(ref awaiter, ref this); return; }</c>，完成路径落到 <c>awaiter.GetResult()</c>；
/// resume_k 是 <c>awaiter = &lt;&gt;u__k; &lt;&gt;u__k = default; state = -1</c> 再落到同一个 GetResult；整段裹在
/// <c>catch (Exception ex) { state = -2; builder.SetException(ex); return; }</c> 里；正常结束是
/// <c>state = -2; builder.SetResult(r); return</c>。
///
/// 改写：从 begin 起沿正常边走；IsCompleted 测试直接落到完成路径（挂起块与 resume 块因此不可达，不复制）；
/// <c>GetResult()</c> 换成 <c>await e</c>；<c>SetResult(r)</c> 换成 <c>return r</c>；指向编译器 catch-all
/// 的异常边摘掉（用户自己的 try/catch 是嵌套区域，照抄）；状态机字段换回 this / 形参 / 提升的局部。
/// 认不出分发（比如跳转表）或体里没有一个 await 就放弃，启动方法保持诚实的状态机形态。
/// </summary>
internal static class AsyncStateMachineGraph
{
    private const int InitialState = -1;

    private const int CompletedState = -2;

    private static readonly bool TraceRejects = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ASYNC") == "1";

    /// <summary>重建放弃：<c>IL2CPP_TRACE_ASYNC=1</c> 时报出放弃原因，统计哪条规则卡住最多。</summary>
    private static ImmutableArray<SemanticBlock> Reject(string reason)
    {
        if (TraceRejects)
        {
            Console.Error.WriteLine($"[async-reject] {reason}");
        }

        return [];
    }

    public static ImmutableArray<SemanticBlock> Reconstruct(
        SemanticMethod moveNext,
        IReadOnlyDictionary<string, SemanticExpression> captures,
        SemanticExpression.Parameter? enclosingThis,
        MethodKey enclosing,
        IInstanceFieldLookup? fields = null,
        Structuring.ISwitchStructureProvider? switches = null,
        IReadOnlyDictionary<string, AsyncStateMachineFolding.KickoffDisplayInit>? kickoffDisplays = null,
        bool isAsyncIterator = false,
        IClosureMethodResolver? closures = null)
    {
        var blocks = moveNext.Blocks.ToDictionary(block => block.Id);
        if (blocks.Count == 0 || !blocks.ContainsKey(moveNext.EntryBlockId))
        {
            return Reject("empty-graph");
        }

        using var activeBuilderScope = AsyncStateMachineFolding.PushActiveBuilderType(
            AsyncStateMachineFolding.ResolveStateMachineBuilderType(moveNext, fields));

        if (AsyncAwaitPlan.Build(moveNext, blocks, fields, switches, out var unplanned) is not { } plan)
        {
            return Reject(unplanned ?? "unplanned");
        }

        // 若 MoveNext 仍包含未规划进任何 await 站点的 Await*OnCompleted 挂起调用，绝不输出半折残体（会残留 raw awaiter / state machine local）。
        if (plan.Sites.Count == 0 && blocks.Values.Any(b => b.Statements.Any(IsBuilderAwait)))
        {
            return Reject("unplanned-builder-await");
        }

        Dictionary<string, MethodKey?>? baseWrapperCache = null;
        MethodKey? ResolveBaseWrapper(SemanticExpression wrapperExpr)
        {
            if (closures is null)
            {
                return null;
            }

            var wrapperName = SemanticCallNames.MethodName(wrapperExpr);
            if (string.IsNullOrEmpty(wrapperName))
            {
                return null;
            }

            var owner = wrapperExpr is SemanticExpression.Call { Method: { DeclaringType: var decl } }
                ? decl
                : enclosing.DeclaringType;
            var cacheKey = owner.FullName + "::" + wrapperName;
            baseWrapperCache ??= new Dictionary<string, MethodKey?>(StringComparer.Ordinal);
            if (baseWrapperCache.TryGetValue(cacheKey, out var cached))
            {
                return cached;
            }

            var type = owner.Name.Replace('+', '.').Replace('/', '.');
            var fullName = string.IsNullOrEmpty(owner.Namespace) ? type : owner.Namespace + "." + type;
            var usage = string.IsNullOrEmpty(owner.Assembly)
                ? $"metadata.method::{fullName}::{wrapperName}"
                : $"metadata.method:{owner.Assembly}:{fullName}::{wrapperName}";
            MethodKey? target = null;
            if (closures.ResolveClosure(usage, enclosing.DeclaringType) is { } wrapperBody)
            {
                // 从 <>n__k 包装体里提取它实际转发的基类方法调用（忽略元数据初始化/空检等运行时辅助）。
                var calls = wrapperBody.Blocks
                    .SelectMany(b => b.Statements)
                    .SelectMany(SemanticExpressionWalk.All)
                    .OfType<SemanticExpression.Call>()
                    .Where(c => c.Method is { } m && !DisplayClassLambdaFolding.IsAsyncWrapperMethod(m.Name))
                    .Select(c => c.Method!.Value)
                    .Distinct()
                    .ToList();
                if (calls.Count == 1)
                {
                    target = calls[0];
                }
            }

            baseWrapperCache[cacheKey] = target;
            return target;
        }

        var initialState = isAsyncIterator ? InferAsyncIteratorInitialState(moveNext) : InitialState;
        var awaitStates = plan.Sites.Select(site => site.State).ToHashSet();
        var yieldResumes = isAsyncIterator
            ? BuildAsyncIteratorYieldResumes(moveNext, blocks, switches, initialState, awaitStates)
            : new Dictionary<int, int>();

        var catchAllPads = FindCompilerCatchAllPads(blocks);
        var hoisted = new HoistedLocals(moveNext, captures, plan.MaxSynthesizedLocalId);
        var initialBuilderLocals = CollectBuilderLocals(moveNext, fields);
        var blockPredecessors = BuildBlockPredecessors(moveNext.Blocks);
        var order = new List<int>();
        var orderSet = new HashSet<int>();
        var pending = new Queue<int>();
        var queued = new HashSet<int> { moveNext.EntryBlockId };
        // 流敏感逐块入口状态：每条路径独立跟踪 stateLocals / disposeModeLocals / builderLocals 以及跨块异步迭代器 yield 值/状态，
        // 汇合点严格取交集，彻底杜绝一条分支复用寄存器后污染另一条分支、或跨块 `yield return` 被吞成 `yield break;`。
        var entryStates = new Dictionary<int, BlockFlowState>
        {
            [moveNext.EntryBlockId] = new BlockFlowState([], [], new HashSet<int>(initialBuilderLocals), false, null)
        };
        pending.Enqueue(moveNext.EntryBlockId);
        var rewritten = new Dictionary<int, ImmutableArray<SemanticStatement>>();
        var exceptionEdges = new Dictionary<int, ImmutableArray<int>>();
        var awaits = new Dictionary<SemanticStatement, AsyncAwaitPlan.Site>(ReferenceEqualityComparer.Instance);
        var blockAwaitBlocks = new Dictionary<int, int>();
        var nextBlock = blocks.Keys.Max() + 1;
        SemanticExpression.Local? crossBlockYieldLocal = null;
        var flowIterations = 0;
        var flowLimit = Math.Max(256, blocks.Count * 16);
        while (pending.TryDequeue(out var id))
        {
            queued.Remove(id);
            if (++flowIterations > flowLimit)
            {
                return Reject("flow-iteration-limit");
            }

            if (!blocks.TryGetValue(id, out var block))
            {
                return Reject("missing-block");
            }

            if (orderSet.Add(id))
            {
                order.Add(id);
            }

            // 重访块时清掉上次写出的 await 登记，避免过期引用留在 awaits 表里。
            if (rewritten.TryGetValue(id, out var previousStatements))
            {
                foreach (var oldStmt in previousStatements)
                {
                    awaits.Remove(oldStmt);
                }
            }

            var flow = entryStates[id].Clone();
            var stateLocals = flow.StateLocals;
            var disposeModeLocals = flow.DisposeModeLocals;
            var builderLocals = flow.BuilderLocals;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var terminated = false;
            var kept = block.ExceptionSuccessors.Where(target => !catchAllPads.Contains(target)).ToImmutableArray();
            SemanticExpression? pendingYieldValue = null;
            var pendingYieldEv = EvidenceSet.Empty;
            var pendingYieldState = flow.PendingYieldState;
            for (var index = 0; index < block.Statements.Length && !terminated; index++)
            {
                var statement = block.Statements[index];
                if (plan.SiteAt(statement) is { } site)
                {
                    var awaited = AsyncStateMachineFolding.RewriteWrapper(hoisted.Substitute(site.Awaitable, enclosingThis), enclosing, enclosingThis, ResolveBaseWrapper);
                    var emitted = new SemanticStatement.Expression(
                        new SemanticExpression.Await(awaited, AwaitResultType(awaited, fields) ?? new TypeConstraint.Unknown(statement.Evidence), statement.Evidence),
                        statement.Evidence);
                    awaits[emitted] = site;
                    var continuationFlow = flow.Clone();
                    PropagateBypassedStateCopies(
                        site.Head,
                        site.Continuation,
                        blocks,
                        blockPredecessors,
                        continuationFlow.StateLocals,
                        initialState);
                    var thrown = site.Exceptions.Where(target => !catchAllPads.Contains(target)).ToImmutableArray();
                    if (thrown.ToHashSet().SetEquals(kept))
                    {
                        statements.Add(emitted);
                        statements.Add(new SemanticStatement.Branch(site.Continuation, statement.Evidence));
                        foreach (var target in thrown)
                        {
                            PropagateBypassedStateCopies(
                                site.Head,
                                target,
                                blocks,
                                blockPredecessors,
                                continuationFlow.StateLocals,
                                initialState);
                        }

                        foreach (var stateId in continuationFlow.StateLocals)
                        {
                            flow.StateLocals.Add(stateId);
                        }
                    }
                    else
                    {
                        // await 抛出的落地点比这一块多（测试块只有 cbz，没有调用点）：单独成块，前面的语句不被算进 try。
                        if (!blockAwaitBlocks.TryGetValue(id, out var awaitBlock))
                        {
                            awaitBlock = nextBlock++;
                            blockAwaitBlocks[id] = awaitBlock;
                        }

                        if (rewritten.TryGetValue(awaitBlock, out var prevAwaitStmts))
                        {
                            foreach (var oldStmt in prevAwaitStmts)
                            {
                                awaits.Remove(oldStmt);
                            }
                        }

                        statements.Add(new SemanticStatement.Branch(awaitBlock, statement.Evidence));
                        rewritten[awaitBlock] = [emitted, new SemanticStatement.Branch(site.Continuation, statement.Evidence)];
                        exceptionEdges[awaitBlock] = thrown;
                        if (orderSet.Add(awaitBlock))
                        {
                            order.Add(awaitBlock);
                        }

                        foreach (var target in thrown)
                        {
                            var thrownFlow = continuationFlow.Clone();
                            PropagateBypassedStateCopies(
                                site.Head,
                                target,
                                blocks,
                                blockPredecessors,
                                thrownFlow.StateLocals,
                                initialState);
                            Enqueue(target, thrownFlow);
                        }
                    }

                    Enqueue(site.Continuation, continuationFlow);
                    terminated = true;
                    continue;
                }

                if (plan.Excised.Contains(statement))
                {
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local excisedTarget, Value: var excisedValue }
                        && (ReadsState(excisedValue, stateLocals)
                            || (stateLocals.Contains(excisedTarget.Id) && IsStateConstant(excisedValue, initialState))))
                    {
                        stateLocals.Add(excisedTarget.Id);
                    }

                    continue;
                }

                if (plan.StatementReplacements.TryGetValue(statement, out var replacedStatement))
                {
                    statement = replacedStatement;
                }

                if (plan.SliceJumps.TryGetValue(statement, out var joined))
                {
                    statements.Add(new SemanticStatement.Branch(joined, statement.Evidence));
                    Enqueue(joined, flow);
                    terminated = true;
                    continue;
                }

                if (plan.ResultSubstitutions.TryGetValue(id, out var substitution))
                {
                    statement = SemanticExpressionMap.Map(
                        statement,
                        node => AsyncAwaitPlan.SameGetResultCall(node, substitution.Target)
                            ? substitution.Replacement
                            : node);
                }

                // async IAsyncEnumerable<T>：识别 `<>2__current = v` + `<>1__state = k`（同块或跨块、两序皆可）+ `v__promiseOfValueOrEnd.SetResult(true); return;`
                // 并折为 `yield return v; goto resume_k;`，同时按正常迭代路径（`<>w__disposeMode == false`）折叠 dispose 检查。
                if (isAsyncIterator)
                {
                    if (TryCurrentWrite(statement, out var currentVal))
                    {
                        if (pendingYieldState is { } ps
                            && yieldResumes.TryGetValue(ps, out var resumeTarget)
                            && IsAsyncIteratorYieldTail(blocks, id, index + 1))
                        {
                            var yielded = AsyncStateMachineFolding.RewriteWrapper(hoisted.Substitute(currentVal, enclosingThis), enclosing, enclosingThis, ResolveBaseWrapper);
                            statements.Add(YieldReturnStatement(yielded, statement.Evidence));
                            statements.Add(new SemanticStatement.Branch(resumeTarget, statement.Evidence));
                            flow.HasPendingYieldValue = false;
                            flow.PendingYieldState = null;
                            Enqueue(resumeTarget, flow);
                            pendingYieldValue = null;
                            pendingYieldState = null;
                            terminated = true;
                            continue;
                        }

                        // 若本块剩余语句里有同块的 state=k + yield 尾，留在块内直接转发；
                        // 否则（跨块 `yield return cond ? a : b;` 等场景）落入合成局部 `yieldCurrent` 并沿控制流传播，绝不丢失值而退化成 `yield break;`！
                        var hasSameBlockStateTail = false;
                        for (var look = index + 1; look < block.Statements.Length; look++)
                        {
                            if (StateWritten(block.Statements[look]) is { } st
                                && st != InitialState
                                && st != CompletedState
                                && yieldResumes.ContainsKey(st)
                                && IsAsyncIteratorYieldTail(blocks, id, look + 1))
                            {
                                hasSameBlockStateTail = true;
                                break;
                            }
                        }

                        if (hasSameBlockStateTail)
                        {
                            pendingYieldValue = currentVal;
                            pendingYieldEv = statement.Evidence;
                        }
                        else
                        {
                            var substitutedVal = AsyncStateMachineFolding.RewriteWrapper(hoisted.Substitute(currentVal, enclosingThis), enclosing, enclosingThis, ResolveBaseWrapper);
                            crossBlockYieldLocal ??= hoisted.AllocateSynthetic("yieldCurrent", substitutedVal.Type, statement.Evidence);
                            statements.Add(new SemanticStatement.Assign(crossBlockYieldLocal, substitutedVal, statement.Evidence));
                            flow.HasPendingYieldValue = true;
                            pendingYieldValue = null;
                        }

                        continue;
                    }

                    if (StateWritten(statement) is { } yieldState
                        && yieldState != InitialState
                        && yieldState != CompletedState
                        && yieldResumes.TryGetValue(yieldState, out var yieldResume))
                    {
                        if (pendingYieldValue is not null && IsAsyncIteratorYieldTail(blocks, id, index + 1))
                        {
                            var yielded = AsyncStateMachineFolding.RewriteWrapper(hoisted.Substitute(pendingYieldValue, enclosingThis), enclosing, enclosingThis, ResolveBaseWrapper);
                            statements.Add(YieldReturnStatement(yielded, pendingYieldEv));
                            statements.Add(new SemanticStatement.Branch(yieldResume, statement.Evidence));
                            flow.HasPendingYieldValue = false;
                            flow.PendingYieldState = null;
                            Enqueue(yieldResume, flow);
                            pendingYieldValue = null;
                            pendingYieldState = null;
                            terminated = true;
                            continue;
                        }

                        if (flow.HasPendingYieldValue && crossBlockYieldLocal is not null && IsAsyncIteratorYieldTail(blocks, id, index + 1))
                        {
                            statements.Add(YieldReturnStatement(crossBlockYieldLocal, statement.Evidence));
                            statements.Add(new SemanticStatement.Branch(yieldResume, statement.Evidence));
                            flow.HasPendingYieldValue = false;
                            flow.PendingYieldState = null;
                            Enqueue(yieldResume, flow);
                            pendingYieldState = null;
                            terminated = true;
                            continue;
                        }

                        pendingYieldState = yieldState;
                        flow.PendingYieldState = yieldState;
                        continue;
                    }

                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local dmLocal, Value: SemanticExpression.Field { Key.Name: { } dmName } }
                        && dmName.Contains("w__disposeMode", StringComparison.Ordinal))
                    {
                        disposeModeLocals.Add(dmLocal.Id);
                        continue;
                    }

                    if (statement is SemanticStatement.ConditionalBranch dmBranch
                        && ReadsDisposeMode(dmBranch.Condition, disposeModeLocals)
                        && EvaluateDisposeMode(dmBranch.Condition, disposeModeLocals) is { } dmTaken)
                    {
                        var nextBlockId = dmTaken ? dmBranch.TrueBlock : dmBranch.FalseBlock;
                        statements.Add(new SemanticStatement.Branch(nextBlockId, dmBranch.Evidence));
                        Enqueue(nextBlockId, flow);
                        terminated = true;
                        continue;
                    }
                }

                // state = -2 之后到 return 全是 builder 协议：只取完成值。
                // 若 Clang 将 `state = -2` 提前调度到用户清理/堆写语句之前，绝不能立即截断当前块蒸发用户语句：
                // 仅跳过 `state = -2` 自身，继续发射后续用户语句直到真正的 SetResult / builder 分支。
                if (StateWritten(statement) == CompletedState)
                {
                    if (!IsPureCompletionRegion(blocks, id, index + 1, builderLocals))
                    {
                        continue;
                    }

                    if (!TryCompletion(blocks, id, index, out var returned, builderLocals))
                    {
                        // finally 走完还有未决异常时，il2cpp 不重抛、直接跳进外层的 catch（`state = -2; SetException(e)`）。对源码就是这个异常继续往外抛。
                        if (BuilderException(blocks, id, index) is not { } escaping)
                        {
                            return Reject("setexception-on-user-path");
                        }

                        statements.Add(new SemanticStatement.Throw(hoisted.Substitute(escaping, enclosingThis), statement.Evidence));
                        terminated = true;
                        continue;
                    }

                    if (isAsyncIterator)
                    {
                        TrimDeadHoistedZeroCleanups(statements, hoisted, null);
                        statements.Add(YieldBreakStatement(statement.Evidence));
                        terminated = true;
                        continue;
                    }

                    var returnValue = returned is null ? null : hoisted.Substitute(returned, enclosingThis);
                    TrimDeadHoistedZeroCleanups(statements, hoisted, returnValue);
                    statements.Add(new SemanticStatement.Return(returnValue, statement.Evidence));
                    terminated = true;
                    continue;
                }

                // Clang 对无后续状态读取的完成路径（如 UniTaskVoid 或 try/finally 尾部的 runnerPromise 分支）
                // 会死存储消除 `this.<>1__state = -2`，直接调用 `builder.SetResult(...)` 或按 `builder.runnerPromise` 分叉。
                if (AsyncStateMachineFolding.TryCompletion(statement, out var directReturned, out _)
                    && IsPureReturnTail(blocks, id, index + 1))
                {
                    if (isAsyncIterator)
                    {
                        // 若此处是 `SetResult(true)` 且前驱块已挂起 `<>2__current` 与 `<>1__state = k`，发 `yield return` 而非 `yield break;`！
                        if (IsTrueConstant(directReturned)
                            && pendingYieldState is { } crossState
                            && yieldResumes.TryGetValue(crossState, out var crossResume)
                            && (pendingYieldValue is not null || (flow.HasPendingYieldValue && crossBlockYieldLocal is not null)))
                        {
                            var yieldedExpr = pendingYieldValue is not null
                                ? AsyncStateMachineFolding.RewriteWrapper(hoisted.Substitute(pendingYieldValue, enclosingThis), enclosing, enclosingThis, ResolveBaseWrapper)
                                : crossBlockYieldLocal!;
                            statements.Add(YieldReturnStatement(yieldedExpr, statement.Evidence));
                            statements.Add(new SemanticStatement.Branch(crossResume, statement.Evidence));
                            flow.HasPendingYieldValue = false;
                            flow.PendingYieldState = null;
                            Enqueue(crossResume, flow);
                            terminated = true;
                            continue;
                        }

                        TrimDeadHoistedZeroCleanups(statements, hoisted, null);
                        statements.Add(YieldBreakStatement(statement.Evidence));
                        terminated = true;
                        continue;
                    }

                    var returnValue = directReturned is null ? null : hoisted.Substitute(directReturned, enclosingThis);
                    TrimDeadHoistedZeroCleanups(statements, hoisted, returnValue);
                    statements.Add(new SemanticStatement.Return(returnValue, statement.Evidence));
                    terminated = true;
                    continue;
                }

                if (statement is SemanticStatement.ConditionalBranch builderBranch
                    && ReadsAnyLocal(builderBranch.Condition, builderLocals)
                    && IsPureBuilderCompletionTail(blocks, id, index, builderLocals)
                    && TryCompletion(blocks, id, index, out var inlinedReturned, builderLocals))
                {
                    if (isAsyncIterator)
                    {
                        TrimDeadHoistedZeroCleanups(statements, hoisted, null);
                        statements.Add(YieldBreakStatement(statement.Evidence));
                        terminated = true;
                        continue;
                    }

                    var returnValue = inlinedReturned is null ? null : hoisted.Substitute(inlinedReturned, enclosingThis);
                    TrimDeadHoistedZeroCleanups(statements, hoisted, returnValue);
                    statements.Add(new SemanticStatement.Return(returnValue, statement.Evidence));
                    terminated = true;
                    continue;
                }

                // 入口分发：`num = state; if (num != k) …`。state 初值 -1（异步迭代器为 -3），按它求值直接落到 begin；resume 标签因此不可达。
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local stateCopy, Value: var copied }
                    && (ReadsState(copied, stateLocals)
                        || (stateLocals.Contains(stateCopy.Id) && IsStateConstant(copied, initialState))))
                {
                    stateLocals.Add(stateCopy.Id);
                    continue;
                }

                if (statement is SemanticStatement.ConditionalBranch dispatch && ReadsState(dispatch.Condition, stateLocals))
                {
                    if (Evaluate(dispatch.Condition, stateLocals, initialState) is not { } taken)
                    {
                        return Reject("dispatch-not-evaluable");
                    }

                    var dispatched = taken ? dispatch.TrueBlock : dispatch.FalseBlock;
                    statements.Add(new SemanticStatement.Branch(dispatched, dispatch.Evidence));
                    Enqueue(dispatched, flow);
                    terminated = true;
                    continue;
                }

                // 沿正常路径走到了 builder 的 Await*OnCompleted：规划没有认出这个挂起点。摘掉它会把挂起后的 `return` 当成方法结束，
                // resume 之后的代码整段丢失。
                if (IsBuilderAwait(statement))
                {
                    return Reject("unrecognized-suspension");
                }

                // 已证不返回的调用之后合成的 throw 是这一块的终结符（用户 catch 里不匹配时的再抛、throw helper 之后）：
                // 块图里摘掉它，块就没了终结符。
                if (statement is SemanticStatement.Throw { Value: var noreturn } && SyntheticNoreturn.IsThrowValue(noreturn))
                {
                    statements.Add(statement);
                    terminated = true;
                    continue;
                }

                if (AsyncStateMachineFolding.IsBookkeeping(statement)
                    || AsyncStateMachineFolding.IsSuspend(statement)
                    || IsProtocolFieldCopy(statement))
                {
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local builderCopy, Value: SemanticExpression.Field copiedField }
                        && ReadsBuilderStorage(copiedField))
                    {
                        builderLocals.Add(builderCopy.Id);
                    }

                    continue;
                }

                switch (statement)
                {
                    case SemanticStatement.Branch jump:
                        statements.Add(jump);
                        Enqueue(jump.TargetBlock, flow);
                        terminated = true;
                        break;
                    case SemanticStatement.ConditionalBranch branch:
                        statements.Add(hoisted.Substitute(branch, enclosingThis));
                        Enqueue(branch.TrueBlock, flow);
                        Enqueue(branch.FalseBlock, flow);
                        terminated = true;
                        break;
                    case SemanticStatement.IndirectBranch:
                        if (switches?.GetSwitch(moveNext, block) is not { } table)
                        {
                            return Reject($"indirect-branch {(switches as Structuring.JumpTableSwitchProvider)?.LastRejectReason}");
                        }

                        // 按状态分发的表：state 初值落到表外或某一格。用户的 switch：语句留着（块号不变，表还对得上），每格都走。
                        if (ReadsState(table.Selector, stateLocals))
                        {
                            if (TableTarget(moveNext, block, switches, stateLocals, initialState) is not { } begin)
                            {
                                return Reject("dispatch-not-evaluable");
                            }

                            statements.Add(new SemanticStatement.Branch(begin, statement.Evidence));
                            Enqueue(begin, flow);
                        }
                        else
                        {
                            statements.Add(statement);
                            foreach (var target in table.Cases.Select(item => item.TargetBlock).Append(table.DefaultBlock))
                            {
                                Enqueue(target, flow);
                            }
                        }

                        terminated = true;
                        break;
                    case SemanticStatement.Return or SemanticStatement.Throw:
                        statements.Add(hoisted.Substitute(statement, enclosingThis));
                        terminated = true;
                        break;
                    default:
                        // 非状态/disposeMode/builder 赋值覆写了对应寄存器局部时必须立即将其移出本路径追踪集，
                        // 防止 Clang 复用状态寄存器后误删或误求值后续用户分支。
                        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local overwrittenLocal })
                        {
                            stateLocals.Remove(overwrittenLocal.Id);
                            disposeModeLocals.Remove(overwrittenLocal.Id);
                            builderLocals.Remove(overwrittenLocal.Id);
                        }

                        // 仅作状态机 `this` 别名的簿记局部（如 Clang 经 `csel` 合成的 `alias = cond ? this : null; alias = this; alias.<x>5__k = v`）：
                        // 字段读写已按 `this.<x>5__k` 提升成普通局部，别名赋值本身不再有任何读取，直接跳过避免向宿主泄露状态机类型。
                        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local aliasTarget, Value: var aliasValue }
                            && hoisted.IsPureSelfAlias(aliasTarget.Id)
                            && IsSideEffectFree(aliasValue))
                        {
                            break;
                        }

                        // `<>n__0()` 非虚基类调用包装：源码里是 base.X()。
                        statements.Add(SemanticExpressionMap.Map(
                            hoisted.Substitute(statement, enclosingThis),
                            node => AsyncStateMachineFolding.RewriteWrapper(node, enclosing, enclosingThis, ResolveBaseWrapper)));
                        break;
                }
            }

            rewritten[id] = statements.ToImmutable();
            exceptionEdges[id] = kept;
            foreach (var target in kept)
            {
                Enqueue(target, flow);
            }
        }

        if (!BindAwaitResults(rewritten, exceptionEdges, awaits, plan, out var rejected))
        {
            return Reject(rejected!);
        }

        // 启动方法里已经 new 好并写进状态机 `<>8__N` 字段的显示类：若 MoveNext 自己没有再给这个提升局部赋值，
        // 把分配语句与启动期初始字段写前置到入口块开头，供后续 DisplayClassLambdaFolding 正常标量化。
        if (kickoffDisplays is { Count: > 0 } && order.Count > 0)
        {
            var definedIds = new HashSet<int>();
            foreach (var stmt in rewritten.Values.SelectMany(s => s))
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local defLocal })
                {
                    definedIds.Add(defLocal.Id);
                }
            }

            var preamble = new List<SemanticStatement>();
            foreach (var (fieldName, hoistedLocal) in hoisted.Locals)
            {
                if (definedIds.Contains(hoistedLocal.Id))
                {
                    continue;
                }

                if (!kickoffDisplays.TryGetValue(fieldName, out var init)
                    && !kickoffDisplays.TryGetValue(CompilerGeneratedNames.Normalize(fieldName), out init))
                {
                    continue;
                }

                preamble.Add(new SemanticStatement.Assign(hoistedLocal, init.Allocation, hoistedLocal.Evidence));
                foreach (var (field, value) in init.FieldWrites)
                {
                    preamble.Add(new SemanticStatement.Assign(
                        field with { Receiver = hoistedLocal },
                        value,
                        hoistedLocal.Evidence));
                }
            }

            if (preamble.Count > 0)
            {
                var entryId = order[0];
                rewritten[entryId] = [.. preamble, .. rewritten[entryId]];
            }
        }

        var result = ImmutableArray.CreateBuilder<SemanticBlock>(order.Count);
        foreach (var id in order)
        {
            result.Add(new SemanticBlock(id, rewritten[id], [.. exceptionEdges[id].Where(rewritten.ContainsKey).Distinct().Order()]));
        }

        return result.ToImmutable();

        void Enqueue(int target, BlockFlowState outgoing)
        {
            if (!entryStates.TryGetValue(target, out var existing))
            {
                entryStates[target] = outgoing.Clone();
                if (queued.Add(target))
                {
                    pending.Enqueue(target);
                }
            }
            else if (existing.MergeFrom(outgoing) && queued.Add(target))
            {
                pending.Enqueue(target);
            }
        }
    }

    private static Dictionary<int, List<int>> BuildBlockPredecessors(IReadOnlyList<SemanticBlock> blocks)
    {
        var preds = new Dictionary<int, List<int>>(blocks.Count);
        void AddEdge(int from, int to)
        {
            if (!preds.TryGetValue(to, out var list))
            {
                list = [];
                preds[to] = list;
            }

            if (!list.Contains(from))
            {
                list.Add(from);
            }
        }

        foreach (var block in blocks)
        {
            foreach (var stmt in block.Statements)
            {
                switch (stmt)
                {
                    case SemanticStatement.Branch b:
                        AddEdge(block.Id, b.TargetBlock);
                        break;
                    case SemanticStatement.ConditionalBranch cb:
                        AddEdge(block.Id, cb.TrueBlock);
                        AddEdge(block.Id, cb.FalseBlock);
                        break;
                }
            }

            foreach (var ex in block.ExceptionSuccessors)
            {
                AddEdge(block.Id, ex);
            }
        }

        return preds;
    }

    private static bool IsStateConstant(SemanticExpression expression, int initialState) =>
        expression is SemanticExpression.Constant c
        && SemanticConstants.TryInt64(c, out var v)
        && unchecked((int)v) == initialState;

    /// <summary>
    /// 跨过 await 切片直接跳到 <paramref name="continuation"/> 时，切片内部的 φ 合并边（例如同步快路径 <c>phi = oldState</c>
    /// 与异步恢复路径 <c>phi = -1</c>，可能位于续流前 1–N 跳的 <c>GetResult</c> 分叉块之前）被跳过；
    /// 沿前驱反向收集切片内块，若某局部在切片内只承接已知状态局部或初始态常量，且至少一条边直接拷贝自已知状态局部，
    /// 则它就是跨 await 后的状态局部，必须传播到 <paramref name="stateLocals"/>。
    /// </summary>
    private static void PropagateBypassedStateCopies(
        int head,
        int continuation,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        HashSet<int> stateLocals,
        int initialState)
    {
        // 从 continuation 沿前驱反向收集被绕过的 await 切片块（遇 head 停止，限制深度与块数防止扩散到外层循环）。
        var sliceBlocks = new HashSet<int>();
        var walk = new Queue<(int BlockId, int Depth)>();
        if (predecessors.TryGetValue(continuation, out var directPreds))
        {
            foreach (var p in directPreds)
            {
                if (p != head && p != continuation && sliceBlocks.Add(p))
                {
                    walk.Enqueue((p, 1));
                }
            }
        }

        while (walk.Count > 0 && sliceBlocks.Count < 48)
        {
            var (cur, depth) = walk.Dequeue();
            if (depth >= 8 || !predecessors.TryGetValue(cur, out var curPreds))
            {
                continue;
            }

            foreach (var p in curPreds)
            {
                if (p != head && p != continuation && sliceBlocks.Add(p))
                {
                    walk.Enqueue((p, depth + 1));
                }
            }
        }

        if (sliceBlocks.Count == 0)
        {
            return;
        }

        var changed = true;
        while (changed)
        {
            changed = false;
            var sawStateCopy = new HashSet<int>();
            var disqualified = new HashSet<int>();
            foreach (var predId in sliceBlocks)
            {
                if (!blocks.TryGetValue(predId, out var predBlock))
                {
                    continue;
                }

                foreach (var stmt in predBlock.Statements)
                {
                    if (stmt is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                    {
                        continue;
                    }

                    if (ReadsState(value, stateLocals))
                    {
                        sawStateCopy.Add(target.Id);
                    }
                    else if (!IsStateConstant(value, initialState))
                    {
                        disqualified.Add(target.Id);
                    }
                }
            }

            foreach (var id in sawStateCopy)
            {
                if (!disqualified.Contains(id) && stateLocals.Add(id))
                {
                    changed = true;
                }
            }
        }
    }

    private sealed class BlockFlowState(
        HashSet<int> stateLocals,
        HashSet<int> disposeModeLocals,
        HashSet<int> builderLocals,
        bool hasPendingYieldValue,
        int? pendingYieldState)
    {
        public HashSet<int> StateLocals { get; } = stateLocals;

        public HashSet<int> DisposeModeLocals { get; } = disposeModeLocals;

        public HashSet<int> BuilderLocals { get; } = builderLocals;

        public bool HasPendingYieldValue { get; set; } = hasPendingYieldValue;

        public int? PendingYieldState { get; set; } = pendingYieldState;

        public BlockFlowState Clone() =>
            new([.. StateLocals], [.. DisposeModeLocals], [.. BuilderLocals], HasPendingYieldValue, PendingYieldState);

        public bool MergeFrom(BlockFlowState incoming)
        {
            var changed = false;
            var prevStateCount = StateLocals.Count;
            StateLocals.IntersectWith(incoming.StateLocals);
            changed |= StateLocals.Count != prevStateCount;

            var prevDisposeCount = DisposeModeLocals.Count;
            DisposeModeLocals.IntersectWith(incoming.DisposeModeLocals);
            changed |= DisposeModeLocals.Count != prevDisposeCount;

            var prevBuilderCount = BuilderLocals.Count;
            BuilderLocals.IntersectWith(incoming.BuilderLocals);
            changed |= BuilderLocals.Count != prevBuilderCount;

            if (HasPendingYieldValue && !incoming.HasPendingYieldValue)
            {
                HasPendingYieldValue = false;
                changed = true;
            }

            if (PendingYieldState != incoming.PendingYieldState && PendingYieldState is not null)
            {
                PendingYieldState = null;
                changed = true;
            }

            return changed;
        }
    }

    private static bool IsTrueConstant(SemanticExpression? expression) =>
        expression is SemanticExpression.Constant { Value: true }
        || (expression is SemanticExpression.Constant constant && SemanticConstants.TryInt64(constant, out var n) && n == 1);

    /// <summary>
    /// 重建之后才知道谁还在读：切片里定义、切片外还被读的局部就是 await 的结果。awaiter 存储没有人读了，取它的帧写一并摘掉
    /// （留着的话内联 GetAwaiter 的 store 成了残留）；还有人读就是栈着色复用的用户变量，写要留着。
    /// </summary>
    private static bool BindAwaitResults(
        Dictionary<int, ImmutableArray<SemanticStatement>> rewritten,
        Dictionary<int, ImmutableArray<int>> exceptionEdges,
        Dictionary<SemanticStatement, AsyncAwaitPlan.Site> awaits,
        AsyncAwaitPlan plan,
        out string? rejected)
    {
        rejected = null;
        var reads = new Dictionary<int, int>();
        var locals = new Dictionary<int, SemanticExpression.Local>();
        foreach (var statement in rewritten.Values.SelectMany(statements => statements))
        {
            foreach (var node in ValueReads(statement))
            {
                if (node is SemanticExpression.Local local)
                {
                    reads[local.Id] = reads.GetValueOrDefault(local.Id) + 1;
                    locals.TryAdd(local.Id, local);
                }
            }
        }

        RemoveDeadPureReads(rewritten, reads);

        var retyped = new Dictionary<int, TypeConstraint>();
        var bound = new Dictionary<SemanticStatement, SemanticStatement>(ReferenceEqualityComparer.Instance);
        foreach (var (statement, site) in awaits)
        {
            var results = site.Defined.Where(reads.ContainsKey).ToList();
            if (results.Count > 1)
            {
                rejected = "multiple-await-results";
                return false;
            }

            if (results is not [var id])
            {
                continue;
            }

            var value = (SemanticExpression.Await)((SemanticStatement.Expression)statement).Value;
            var target = locals[id];
            if (value.Type is TypeConstraint.Unknown)
            {
                value = value with { Type = target.Type };
            }
            else
            {
                retyped[id] = value.Type;
            }

            bound[statement] = new SemanticStatement.Assign(target, value, statement.Evidence);
        }

        foreach (var id in rewritten.Keys.ToList())
        {
            rewritten[id] = [.. rewritten[id]
                // 裸的帧写（内联 GetAwaiter 把 awaitable 搬进栈着色复用的格子）或已无任何读取的值类型 awaiter 构造
                // （如 `awaiter = new TaskAwaiter(task)` / `new UniTask.Awaiter(task)`）均为协议残留，无读即摘。
                .Where(statement => !(AsyncAwaitPlan.WrittenLocal(statement) is { } written
                    && (plan.AwaiterLocals.Contains(written) || statement is SemanticStatement.StoreIntrinsic)
                    && IsPureWrite(statement, allowValueAwaiterCtor: plan.AwaiterLocals.Contains(written))
                    && !ReachesRead(rewritten, exceptionEdges, id, statement, written)))
                .Select(statement => bound.GetValueOrDefault(statement, statement))
                .Select(statement => retyped.Count == 0
                    ? statement
                    : SemanticExpressionMap.Map(statement, node => node is SemanticExpression.Local local && retyped.TryGetValue(local.Id, out var type)
                        ? local with { Type = type }
                        : node))];
        }

        // 数据流不变量：切除 GetAwaiter() 后，存活图里不得仍有未定义 awaiter 局部的读取（例如切片提前停止导致 GetResult() 悬空）。
        if (plan.HasExcisedGetAwaiter && plan.AwaiterLocals.Count > 0)
        {
            var survivingDefinitions = new HashSet<int>();
            foreach (var statement in rewritten.Values.SelectMany(statements => statements))
            {
                if (AsyncAwaitPlan.WrittenLocal(statement) is { } written)
                {
                    survivingDefinitions.Add(written);
                }
            }

            foreach (var statement in rewritten.Values.SelectMany(statements => statements))
            {
                if (ValueReads(statement)
                    .OfType<SemanticExpression.Local>()
                    .Any(local => plan.AwaiterLocals.Contains(local.Id) && !survivingDefinitions.Contains(local.Id)))
                {
                    rejected = "dangling-awaiter-use";
                    return false;
                }
            }
        }

        return true;
    }

    /// <summary>协议切除后没人读的纯取值（内联 IsCompleted 的取字段）：先删掉，它们读 awaiter 存储不算真读。</summary>
    private static void RemoveDeadPureReads(Dictionary<int, ImmutableArray<SemanticStatement>> rewritten, Dictionary<int, int> reads)
    {
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var id in rewritten.Keys.ToList())
            {
                var kept = ImmutableArray.CreateBuilder<SemanticStatement>(rewritten[id].Length);
                foreach (var statement in rewritten[id])
                {
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                        && !reads.ContainsKey(target.Id)
                        && IsSideEffectFree(value))
                    {
                        changed = true;
                        foreach (var read in SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>())
                        {
                            if (reads.TryGetValue(read.Id, out var count))
                            {
                                if (count <= 1)
                                {
                                    reads.Remove(read.Id);
                                }
                                else
                                {
                                    reads[read.Id] = count - 1;
                                }
                            }
                        }

                        continue;
                    }

                    kept.Add(statement);
                }

                rewritten[id] = kept.ToImmutable();
            }
        }
    }

    /// <summary>这次写之后沿正常边与异常边，还没被整颗重写之前有没有读到这个局部。栈着色让 awaiter 和别的变量共用一格，只看全方法有没有读会把取 awaiter 的写留下。</summary>
    internal static bool ReachesRead(
        Dictionary<int, ImmutableArray<SemanticStatement>> rewritten,
        Dictionary<int, ImmutableArray<int>> exceptionEdges,
        int block,
        SemanticStatement write,
        int local)
    {
        var seen = new HashSet<int>();
        var pending = new Stack<(int Block, int From)>();
        pending.Push((block, rewritten[block].IndexOf(write) + 1));
        while (pending.TryPop(out var item))
        {
            if (item.From == 0 && !seen.Add(item.Block) || !rewritten.TryGetValue(item.Block, out var statements))
            {
                continue;
            }

            // 这段里任何一处抛出都可能带着这次写进入落地点（块内再写一次也挡不住前面那段抛出）。
            foreach (var pad in exceptionEdges.GetValueOrDefault(item.Block, []))
            {
                pending.Push((pad, 0));
            }

            var killed = false;
            for (var index = item.From; index < statements.Length; index++)
            {
                var statement = statements[index];
                if (ValueReads(statement).Any(node => node is SemanticExpression.Local read && read.Id == local))
                {
                    return true;
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && target.Id == local)
                {
                    killed = true;
                    break;
                }

                if (statement is SemanticStatement.Branch jump)
                {
                    pending.Push((jump.TargetBlock, 0));
                }
                else if (statement is SemanticStatement.ConditionalBranch branch)
                {
                    pending.Push((branch.TrueBlock, 0));
                    pending.Push((branch.FalseBlock, 0));
                }
                else if (statement is SemanticStatement.IndirectBranch)
                {
                    return true;
                }
            }

            if (killed)
            {
                continue;
            }
        }

        return false;
    }

    private static bool IsPureWrite(SemanticStatement statement, bool allowValueAwaiterCtor = false) =>
        statement switch
        {
            SemanticStatement.Assign { Value: var value } =>
                IsSideEffectFree(value)
                || (allowValueAwaiterCtor
                    && value is SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue } created
                    && created.Arguments.All(IsSideEffectFree)),
            SemanticStatement.StoreIntrinsic { Arguments: var arguments } => arguments.All(IsSideEffectFree),
            _ => false
        };

    /// <summary>语句读到的值：写局部（含值类型局部的字段、帧上 store 的地址）不算读那个局部。</summary>
    private static IEnumerable<SemanticExpression> ValueReads(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign { Target: var target, Value: var value } when AsyncAwaitPlan.WrittenLocal(statement) is not null =>
                SemanticExpressionWalk.All(value),
            SemanticStatement.StoreIntrinsic { Arguments: var arguments } store when AsyncAwaitPlan.WrittenLocal(statement) is not null =>
                arguments.Where((_, position) => position != AsyncAwaitPlan.StoreDestinationIndex(store)).SelectMany(SemanticExpressionWalk.All),
            _ => SemanticExpressionWalk.All(statement)
        };

    /// <summary>
    /// <c>state = -2</c> 之后沿正常边走到 return：只有 builder 协议（内联的 <c>SetResult</c> 分两臂，一臂调 runnerPromise、一臂写 builder 的结果字段）。
    /// 完成值取 <c>SetResult</c> 的实参或写进 builder 的值；这段里定义的局部代回去，它们随协议一起消失。走到 SetException 就不是正常完成。
    /// </summary>
    private static bool IsInlinedBuilderDispatch(SemanticStatement statement, string methodSuffix) =>
        SemanticExpressionWalk.All(statement).Any(node =>
            node is SemanticExpression.RuntimeIntrinsic { Name: var name }
            && name.StartsWith("metadata.method:", StringComparison.Ordinal)
            && name.Contains(methodSuffix, StringComparison.Ordinal));

    private static bool TryIndirectPromiseArgument(SemanticStatement statement, out SemanticExpression argument)
    {
        if (statement is SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.indirect",
                    Arguments: [var receiver, var firstArg, ..]
                }
            }
            && (receiver is SemanticExpression.Field { Key.Name: "runnerPromise" }
                || receiver.Type is TypeConstraint.ManagedReference { Type.Name: var ifaceName }
                    && ifaceName.StartsWith("IStateMachineRunnerPromise", StringComparison.Ordinal)))
        {
            argument = firstArg;
            return true;
        }

        argument = null!;
        return false;
    }

    /// <summary>从 <c>state = -2</c> 往下走到 <c>SetException(e)</c> 或内联的 <c>builder.ex = e</c> 时的异常表达式 e。</summary>
    private static SemanticExpression? BuilderException(IReadOnlyDictionary<int, SemanticBlock> blocks, int start, int index)
    {
        var seen = new HashSet<int>();
        var pending = new Stack<(int Block, int From)>();
        pending.Push((start, index + 1));
        SemanticExpression? fromCall = null;
        SemanticExpression? fromField = null;
        SemanticExpression? fromIndirect = null;
        var sawInlinedSetException = false;
        while (pending.TryPop(out var item) && seen.Count < 16)
        {
            if (!seen.Add(item.Block) || !blocks.TryGetValue(item.Block, out var current))
            {
                continue;
            }

            for (var position = item.From; position < current.Statements.Length; position++)
            {
                var statement = current.Statements[position];
                if (IsInlinedBuilderDispatch(statement, "::SetException"))
                {
                    sawInlinedSetException = true;
                }

                if (AsyncStateMachineFolding.IsSetException(statement)
                    && statement is SemanticStatement.Expression { Value: SemanticExpression.Call { Arguments: [var thrown] } })
                {
                    fromCall ??= thrown;
                }
                else if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field target, Value: var stored }
                    && AsyncStateMachineFolding.IsProtocolStorageWrite(statement)
                    && IsDirectBuilderMember(target)
                    && TypeOf(target) is { Namespace: "System", Name: "Exception" })
                {
                    fromField ??= stored;
                }
                else if (TryIndirectPromiseArgument(statement, out var indirectThrown))
                {
                    fromIndirect ??= indirectThrown;
                }
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(current))
            {
                pending.Push((successor, 0));
            }
        }

        return fromCall ?? fromField ?? (sawInlinedSetException ? fromIndirect : null);
    }

    private static bool TryCompletion(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int start,
        int index,
        out SemanticExpression? value,
        IReadOnlySet<int>? builderLocals = null)
    {
        value = null;
        var definitions = new Dictionary<int, SemanticExpression>();
        // 定义之后又按字段就地写过的局部（`t = default; t.Idfa = s; t.AdTrackingEnabled = b; SetResult(t)`）：值不是定义本身。
        var fieldWrites = new Dictionary<int, List<(SemanticExpression.Field Target, SemanticExpression Value)>>();
        var writtenInPlace = new HashSet<int>();
        // 内联的 `builder.result.SubField = v` 逐字段写入（值类型任务结果无 runnerPromise 快路径）。
        SemanticExpression.Field? builderResultField = null;
        var builderSubfieldWrites = new List<(SemanticExpression.Field Target, SemanticExpression Value)>();
        var builderSubfieldAborted = false;
        SemanticExpression? written = null;
        SemanticExpression? argument = null;
        SemanticExpression? indirectArgument = null;
        var sawInlinedSetResult = false;
        var seen = new HashSet<int>();
        var pending = new Stack<(int Block, int From)>();
        pending.Push((start, index + 1));
        while (pending.TryPop(out var item))
        {
            if (!seen.Add(item.Block) || !blocks.TryGetValue(item.Block, out var block))
            {
                continue;
            }

            for (var position = item.From; position < block.Statements.Length; position++)
            {
                var statement = block.Statements[position];
                if (AsyncStateMachineFolding.IsSetException(statement)
                    || IsInlinedBuilderDispatch(statement, "::SetException"))
                {
                    return false;
                }

                if (IsInlinedBuilderDispatch(statement, "::SetResult"))
                {
                    sawInlinedSetResult = true;
                }

                if (AsyncStateMachineFolding.TryCompletion(statement, out var returned, out _) && returned is not null)
                {
                    argument ??= returned;
                }
                else if (TryIndirectPromiseArgument(statement, out var indirectReturned))
                {
                    indirectArgument ??= indirectReturned;
                }
                else if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field target, Value: var stored }
                    && ((AsyncStateMachineFolding.IsProtocolStorageWrite(statement)
                            && StateWritten(statement) is null
                            && !IsBuilderRootField(target))
                        || IsBuilderLocalMember(target, builderLocals)))
                {
                    if (IsDirectBuilderMember(target, builderLocals))
                    {
                        written ??= stored;
                    }
                    else if (target.Receiver is SemanticExpression.Field parentField
                        && IsDirectBuilderMember(parentField, builderLocals)
                        && parentField.Type is TypeConstraint.ManagedValue)
                    {
                        if (builderResultField is null)
                        {
                            builderResultField = parentField;
                        }
                        else if (builderResultField.Key != parentField.Key)
                        {
                            builderSubfieldAborted = true;
                        }

                        if (!builderSubfieldAborted
                            && !builderSubfieldWrites.Any(w => w.Target.Key == target.Key))
                        {
                            builderSubfieldWrites.Add((target, stored));
                        }
                    }
                }
                else if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var defined })
                {
                    definitions[local.Id] = defined;
                    fieldWrites.Remove(local.Id);
                    writtenInPlace.Remove(local.Id);
                }
                else if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner } field, Value: var fieldValue })
                {
                    (fieldWrites.TryGetValue(owner.Id, out var writes) ? writes : fieldWrites[owner.Id] = []).Add((field, fieldValue));
                }
                else if (statement is SemanticStatement.Assign { Target: { } deeper } && LocalRoot(deeper) is { } root)
                {
                    writtenInPlace.Add(root);
                }
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                pending.Push((successor, 0));
            }
        }

        // 就地写过的局部按「定义 + 那几次字段写」代回：从零开始的值类型（Default / Uninitialized）或直接逐字段写满的
        // 协议局部（如 runnerPromise.SetResult(t) 之前在完成区逐字段拼出来的结构体临时量）都还原成对象初始化器；
        // 别的定义上再改字段、写得更深的（`t.a.b = v`），代回定义就丢了那几次写，这段不能当协议整段删掉。
        foreach (var (id, writes) in fieldWrites)
        {
            if (writtenInPlace.Contains(id)
                || writes.Select(write => write.Target.Key).Distinct().Count() != writes.Count)
            {
                if (definitions.ContainsKey(id))
                {
                    return false;
                }

                continue;
            }

            if (definitions.TryGetValue(id, out var initial))
            {
                if (initial is not SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized", Arguments.Length: 0, Type: TypeConstraint.ManagedValue { Type: var created } cleared })
                {
                    return false;
                }

                definitions[id] = new SemanticExpression.NewObject(created, [.. writes.Select(write => write.Value)], cleared, initial.Evidence, [.. writes.Select(write => write.Target.Type)])
                {
                    Members = [.. writes.Select(write => write.Target.Key)]
                };
            }
            else if (argument is SemanticExpression.Local argLocal
                && argLocal.Id == id
                && argLocal.Type is TypeConstraint.ManagedValue { Type: var argStruct } argConstraint)
            {
                definitions[id] = new SemanticExpression.NewObject(argStruct, [.. writes.Select(write => write.Value)], argConstraint, argLocal.Evidence, [.. writes.Select(write => write.Target.Type)])
                {
                    Members = [.. writes.Select(write => write.Target.Key)]
                };
            }
        }

        if (writtenInPlace.Any(definitions.ContainsKey))
        {
            return false;
        }

        SemanticExpression? reconstructedBuilderResult = null;
        if (written is null
            && !builderSubfieldAborted
            && builderResultField is { Type: TypeConstraint.ManagedValue { Type: var resultStruct } resultConstraint }
            && builderSubfieldWrites.Count > 0)
        {
            reconstructedBuilderResult = new SemanticExpression.NewObject(
                resultStruct,
                [.. builderSubfieldWrites.Select(w => w.Value)],
                resultConstraint,
                builderResultField.Evidence,
                [.. builderSubfieldWrites.Select(w => w.Target.Type)])
            {
                Members = [.. builderSubfieldWrites.Select(w => w.Target.Key)]
            };
        }

        // 写进 builder 结果字段的值优先：另一臂是内联的接口调用，没折干净时 SetResult 的实参是搜索槽号之类；
        // 泛型共享的内联 SetResult（`metadata.method:...::SetResult` + `call.indirect(runnerPromise, resultVal, ...)`）
        // 在 runnerPromise 非空臂才传递结果，当 builder 字段写被消除时由 `indirectArgument` 兜底取回真实返回值。
        value = written ?? argument ?? (sawInlinedSetResult ? indirectArgument : null) ?? reconstructedBuilderResult;
        if (value is { } found)
        {
            for (var depth = 0; depth < 8; depth++)
            {
                var substituted = SemanticExpressionMap.Map(found, node => node is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var defined) ? defined : node);
                if (Equals(substituted, found))
                {
                    break;
                }

                found = substituted;
            }

            // 完成值读的局部在这段之前就有、这段里又就地写过：整段随协议删掉时那几次写也没了。
            var modified = fieldWrites.Keys.Concat(writtenInPlace).Where(id => !definitions.ContainsKey(id)).ToHashSet();
            if (modified.Count > 0 && SemanticExpressionWalk.All(found).Any(node => node is SemanticExpression.Local { Id: var id } && modified.Contains(id)))
            {
                return false;
            }

            // 若对象初始化器的所有成员值都是同一颗同类型结构体 `s` 的对应同名字段（`new T { A = s.A, B = s.B }`），直接收为 `s`。
            if (found is SemanticExpression.NewObject
                {
                    Type: TypeConstraint.ManagedValue { Type: var initType },
                    Members.IsDefaultOrEmpty: false,
                    Arguments.Length: > 0
                } initObj
                && initObj.Members.Length == initObj.Arguments.Length)
            {
                SemanticExpression? commonSource = null;
                var allSameStruct = true;
                for (var i = 0; i < initObj.Arguments.Length; i++)
                {
                    if (initObj.Arguments[i] is SemanticExpression.Field { IsStatic: false, Receiver: { } rec } srcField
                        && string.Equals(srcField.Key.Name, initObj.Members[i].Name, StringComparison.Ordinal)
                        && TypeOf(rec) is { } recType
                        && TypeKey.SameDefinition(recType, initType))
                    {
                        if (commonSource is null)
                        {
                            commonSource = rec;
                        }
                        else if (!SemanticDefinitions.StructurallyEqual(commonSource, rec))
                        {
                            allSameStruct = false;
                            break;
                        }
                    }
                    else
                    {
                        allSameStruct = false;
                        break;
                    }
                }

                if (allSameStruct && commonSource is not null)
                {
                    found = commonSource;
                }
            }

            value = found;
        }

        return true;
    }

    /// <summary>赋值目标是某个局部里面的一处（<c>t.a.b</c>、<c>t[i]</c>）时那个局部。</summary>
    private static int? LocalRoot(SemanticExpression target)
    {
        var current = target;
        for (var depth = 0; depth < 8; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Field { IsStatic: false, Receiver: { } receiver }:
                    current = receiver;
                    continue;
                case SemanticExpression.ArrayElement { Array: var array } when array.Type is TypeConstraint.ManagedValue:
                    current = array;
                    continue;
                case SemanticExpression.Local local when !ReferenceEquals(local, target):
                    return local.Id;
            }

            return null;
        }

        return null;
    }

    /// <summary>写的是 builder 字段本身（<c>this.&lt;&gt;t__builder = …</c>）而不是它里面的结果字段。</summary>
    private static bool IsBuilderRootField(SemanticExpression.Field field) =>
        field.Receiver is SemanticExpression.Parameter { Index: -1 };

    /// <summary>写的是 <c>this.&lt;&gt;t__builder</c> 或 builder 局部的直接成员（例如 <c>.result</c> 或 <c>.ex</c>），而非更深的子字段。</summary>
    private static bool IsDirectBuilderMember(SemanticExpression.Field field, IReadOnlySet<int>? builderLocals = null) =>
        (field.Receiver is SemanticExpression.Field { Key.Name: { } rootName } root
            && IsBuilderRootField(root)
            && rootName.Contains("t__builder", StringComparison.Ordinal))
        || (builderLocals is { Count: > 0 }
            && field.Receiver is SemanticExpression.Local receiverLocal
            && builderLocals.Contains(receiverLocal.Id));

    private static bool IsBuilderLocalMember(SemanticExpression.Field field, IReadOnlySet<int>? builderLocals)
    {
        if (builderLocals is not { Count: > 0 })
        {
            return false;
        }

        for (SemanticExpression? current = field.Receiver; current is not null;)
        {
            if (current is SemanticExpression.Local loc)
            {
                return builderLocals.Contains(loc.Id);
            }

            if (current is SemanticExpression.Field parent)
            {
                current = parent.Receiver;
                continue;
            }

            return false;
        }

        return false;
    }

    /// <summary>收集承载状态机 <c>&lt;&gt;t__builder</c>（例如由框架恢复出的同类型局部）的局部编号。</summary>
    private static HashSet<int> CollectBuilderLocals(SemanticMethod moveNext, IInstanceFieldLookup? fields)
    {
        var result = new HashSet<int>();
        TypeKey? builderType = null;
        if (fields is not null)
        {
            foreach (var name in new[] { "<>t__builder", "t__builder", "_t__builder", "__t__builder" })
            {
                if (fields.FindInstanceFieldByName(moveNext.Method.DeclaringType, name) is { } binding
                    && TypeOf(binding.Type) is { } found)
                {
                    builderType = found;
                    break;
                }
            }
        }

        foreach (var statement in moveNext.Blocks.SelectMany(b => b.Statements))
        {
            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (builderType is null
                    && node is SemanticExpression.Field { Key.Name: { } fieldName } f
                    && IsBuilderRootField(f)
                    && fieldName.Contains("t__builder", StringComparison.Ordinal)
                    && TypeOf(f) is { } inferred)
                {
                    builderType = inferred;
                }
            }
        }

        if (builderType is not { } expected)
        {
            return result;
        }

        foreach (var statement in moveNext.Blocks.SelectMany(b => b.Statements))
        {
            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (node is SemanticExpression.Local local
                    && TypeOf(local) is { } localType
                    && TypeKey.SameDefinition(localType, expected))
                {
                    result.Add(local.Id);
                }
            }
        }

        return result;
    }

    /// <summary>这条语句写 <c>&lt;&gt;1__state</c> 时写进去的常量（32 位补码）。</summary>
    internal static int? StateWritten(SemanticStatement statement) =>
        statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Field { Key.Name: { } name },
            Value: var value
        }
        && name.Contains("1__state", StringComparison.Ordinal)
        && SemanticConstants.TryInt64(value, out var constant)
            ? unchecked((int)constant)
            : null;

    /// <summary>以间接分支收尾的块按 state 求值的落点：表内取那一格，表外取 default。</summary>
    internal static int? TableTarget(
        SemanticMethod method,
        SemanticBlock block,
        Structuring.ISwitchStructureProvider? switches,
        IReadOnlySet<int> stateLocals,
        int state)
    {
        if (switches?.GetSwitch(method, block) is not { } table
            || AtState(table.Selector, stateLocals, state) is not { } selected)
        {
            return null;
        }

        return table.Cases.FirstOrDefault(item => SemanticConstants.TryInt64(item.Match, out var match) && match == selected)?.TargetBlock
            ?? table.DefaultBlock;
    }

    internal static bool ReachesBuilderAwait(IReadOnlyDictionary<int, SemanticBlock> blocks, int start)
    {
        var seen = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(start);
        while (pending.TryPop(out var id))
        {
            if (!seen.Add(id) || seen.Count > 16 || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            if (block.Statements.Any(IsBuilderAwait))
            {
                return true;
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                pending.Push(successor);
            }
        }

        return false;
    }

    private static void TrimDeadHoistedZeroCleanups(
        ImmutableArray<SemanticStatement>.Builder statements,
        HoistedLocals hoisted,
        SemanticExpression? returnValue)
    {
        // Roslyn 在 SetResult 之前把引用类型的提升局部清成 null（免得状态机拖住对象）：之后只剩 return，
        // 这些写是死的，源码里也没有。留着的话局部多出一次 null 定义，后面的访存折叠会把它当成 φ 上不可靠的宿主。
        while (statements.Count > 0
            && statements[^1] is SemanticStatement.Assign { Target: SemanticExpression.Local cleared, Value: SemanticExpression.Constant cleanup }
            && hoisted.IsHoisted(cleared.Id)
            && SemanticConstants.TryInt64(cleanup, out var bits) && bits == 0
            && (returnValue is null || !SemanticExpressionWalk.All(returnValue).Any(node => node is SemanticExpression.Local read && read.Id == cleared.Id)))
        {
            statements.RemoveAt(statements.Count - 1);
        }
    }

    private static bool ReadsBuilderStorage(SemanticExpression.Field field)
    {
        for (SemanticExpression? current = field; current is SemanticExpression.Field step; current = step.Receiver)
        {
            if (step.Key.Name.Contains("t__builder", StringComparison.Ordinal))
            {
                return true;
            }
        }

        return false;
    }

    private static bool ReadsAnyLocal(SemanticExpression expression, IReadOnlySet<int> locals) =>
        locals.Count > 0
        && SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Local local && locals.Contains(local.Id));

    /// <summary>检查从 <c>state = -2</c> 之后到达方法返回前是否存在用户副作用（非 builder/协议调用、非 builder 堆写等）。</summary>
    private static bool IsPureCompletionRegion(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int startBlock,
        int fromIndex,
        IReadOnlySet<int> builderLocals)
    {
        var seen = new HashSet<int>();
        var pending = new Stack<(int Block, int From)>();
        pending.Push((startBlock, fromIndex));
        while (pending.TryPop(out var item))
        {
            if (item.From == 0 && !seen.Add(item.Block))
            {
                continue;
            }

            if (seen.Count > 32 || !blocks.TryGetValue(item.Block, out var block))
            {
                return false;
            }

            for (var i = item.From; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                if (AsyncStateMachineFolding.IsSetException(stmt)
                    || IsInlinedBuilderDispatch(stmt, "::SetException")
                    || AsyncStateMachineFolding.TryCompletion(stmt, out _, out _)
                    || IsInlinedBuilderDispatch(stmt, "::SetResult")
                    || AsyncStateMachineFolding.IsBookkeeping(stmt)
                    || AsyncStateMachineFolding.IsProtocolStorageWrite(stmt)
                    || IsProtocolFieldCopy(stmt)
                    || TryIndirectPromiseArgument(stmt, out _))
                {
                    continue;
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Field target, Value: var val }
                    && IsBuilderLocalMember(target, builderLocals)
                    && IsSideEffectFree(val))
                {
                    continue;
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var localVal }
                    && IsSideEffectFree(localVal))
                {
                    continue;
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedValue } }, Value: var structVal }
                    && IsSideEffectFree(structVal))
                {
                    continue;
                }

                if (stmt is SemanticStatement.Return or SemanticStatement.Branch or SemanticStatement.ConditionalBranch)
                {
                    continue;
                }

                if (IsUnobservableAfterReturn(stmt))
                {
                    continue;
                }

                // 遇到用户调用、用户堆字段写、数组写、Throw、MemoryFence 等副作用：说明 state = -2 被 Clang 提前调度。
                return false;
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                pending.Push((successor, 0));
            }
        }

        return true;
    }

    /// <summary>某条 <c>SetResult</c> 之后的路径只做纯跳转并返回，无其他用户副作用。</summary>
    private static bool IsPureReturnTail(IReadOnlyDictionary<int, SemanticBlock> blocks, int startBlock, int fromIndex)
    {
        var seen = new HashSet<int>();
        var pending = new Stack<(int Block, int From)>();
        pending.Push((startBlock, fromIndex));
        while (pending.TryPop(out var item))
        {
            if (item.From == 0 && !seen.Add(item.Block))
            {
                continue;
            }

            if (seen.Count > 16 || !blocks.TryGetValue(item.Block, out var block))
            {
                return false;
            }

            var terminated = false;
            for (var i = item.From; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                switch (stmt)
                {
                    case SemanticStatement.Return { Value: null }:
                        terminated = true;
                        break;
                    case SemanticStatement.Branch jump:
                        pending.Push((jump.TargetBlock, 0));
                        terminated = true;
                        break;
                    default:
                        if (!IsUnobservableAfterReturn(stmt))
                        {
                            return false;
                        }

                        continue;
                }

                break;
            }

            if (!terminated)
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>从 <c>if (builder.runnerPromise == null)</c> 分叉往下的所有路径仅含 builder 完成协议（至少一条 SetResult / builder 结果写）并以 return 结束。</summary>
    private static bool IsPureBuilderCompletionTail(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int branchBlock,
        int branchIndex,
        IReadOnlySet<int> builderLocals)
    {
        if (!blocks.TryGetValue(branchBlock, out var head)
            || branchIndex >= head.Statements.Length
            || head.Statements[branchIndex] is not SemanticStatement.ConditionalBranch branch)
        {
            return false;
        }

        var sawCompletion = false;
        var seen = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(branch.TrueBlock);
        pending.Push(branch.FalseBlock);
        while (pending.TryPop(out var id))
        {
            if (!seen.Add(id))
            {
                continue;
            }

            if (seen.Count > 16 || !blocks.TryGetValue(id, out var block))
            {
                return false;
            }

            var terminated = false;
            foreach (var stmt in block.Statements)
            {
                if (AsyncStateMachineFolding.IsSetException(stmt))
                {
                    return false;
                }

                if (AsyncStateMachineFolding.TryCompletion(stmt, out _, out _))
                {
                    sawCompletion = true;
                    continue;
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Field target, Value: var value }
                    && ((AsyncStateMachineFolding.IsProtocolStorageWrite(stmt) && !IsBuilderRootField(target))
                        || IsBuilderLocalMember(target, builderLocals))
                    && IsSideEffectFree(value))
                {
                    sawCompletion = true;
                    continue;
                }

                switch (stmt)
                {
                    case SemanticStatement.Return { Value: null }:
                        terminated = true;
                        break;
                    case SemanticStatement.Branch jump:
                        pending.Push(jump.TargetBlock);
                        terminated = true;
                        break;
                    case SemanticStatement.ConditionalBranch nested when IsSideEffectFree(nested.Condition):
                        pending.Push(nested.TrueBlock);
                        pending.Push(nested.FalseBlock);
                        terminated = true;
                        break;
                    default:
                        if (!IsUnobservableAfterReturn(stmt))
                        {
                            return false;
                        }

                        continue;
                }

                break;
            }

            if (!terminated)
            {
                return false;
            }
        }

        return sawCompletion;
    }

    /// <summary>把协议字段（<c>&lt;&gt;t__builder</c> / <c>&lt;&gt;u__k</c> / <c>&lt;&gt;1__state</c> 及其子字段）读进局部：只给挂起 / resume / 完成用，源码里没有。</summary>
    private static bool IsProtocolFieldCopy(SemanticStatement statement) =>
        statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Local,
            Value: SemanticExpression.Field value
        }
        && AsyncStateMachineFolding.IsProtocolStorageRead(value);

    /// <summary>
    /// 挂起区：从完成测试为假的那条边起，每条路径都只做「状态机协议存储的写入 / 写进局部（含值类型局部的字段）的
    /// 无副作用取值 / 运行期写屏障 / 跳转」，恰好经过一次 <c>Await[Unsafe]OnCompleted(ref awaiter, ref this)</c>，然后
    /// <c>return</c>。判据是效果而不是语句形状：局部在 return 之后就死了，写它们不可观察；协议存储
    /// （<c>&lt;&gt;1__state</c> / <c>&lt;&gt;u__N</c> / <c>&lt;&gt;t__builder</c> 及其子字段）只有状态机自己读；以状态机自身为实参调
    /// <c>Await*OnCompleted</c> 是 builder 协议，只有编译器生成。用户手写的 <c>task.IsCompleted</c> 判断，分支里总有用户
    /// 可见的效果（调用、写堆上的字段、以 SetResult 收尾的 return），过不了这条。
    /// </summary>
    internal static bool IsProvenSuspendChain(
        IReadOnlyDictionary<int, SemanticBlock> blocks, int start, int startIndex = 0, int? suspendedState = null)
    {
        var initialStateLocals = new HashSet<int>();
        var initialConstants = new Dictionary<int, long>();
        // 收集所有块里的帧地址局部（sp / alloca 衍生），供挂起链上的 `call.memcpy(frameSlot, awaiter, size)`（FGS 状态机）判定无外部副作用。
        var frameAddresses = CollectFrameAddressLocals(blocks);

        // 先沿唯一无条件前驱往上回溯（最多 4 跳，例如 `B159: t = 0; state = 0; goto B160 -> B162: AwaitUnsafeOnCompleted`），
        // 再扫描 start 块里位于 `state = k` 之前的纯局部常量赋值，把它们按顺序带入常量传播表。
        var setupChain = new List<(SemanticBlock Block, int Limit)>();
        if (blocks.TryGetValue(start, out var startBlock))
        {
            if (startIndex > 0)
            {
                setupChain.Add((startBlock, Math.Min(startIndex, startBlock.Statements.Length)));
            }

            var currentPredTarget = start;
            var walkedPreds = new HashSet<int> { start };
            for (var hop = 0; hop < 4; hop++)
            {
                SemanticBlock? solePred = null;
                var predCount = 0;
                foreach (var candidate in blocks.Values)
                {
                    if (SemanticReachability.StatementSuccessors(candidate).Contains(currentPredTarget))
                    {
                        predCount++;
                        solePred = candidate;
                        if (predCount > 1)
                        {
                            break;
                        }
                    }
                }

                if (predCount != 1
                    || solePred is null
                    || !walkedPreds.Add(solePred.Id)
                    || solePred.Statements.LastOrDefault() is not SemanticStatement.Branch)
                {
                    break;
                }

                setupChain.Add((solePred, solePred.Statements.Length));
                currentPredTarget = solePred.Id;
            }

            setupChain.Reverse();
            foreach (var (setupBlock, limit) in setupChain)
            {
                for (var i = 0; i < limit; i++)
                {
                    TrackSuspendConstants(setupBlock.Statements[i], suspendedState, initialStateLocals, initialConstants);
                }
            }
        }

        // 块 → 进入时是否已挂起。同一块以两种状态进入就不认（编译器输出里不会出现）。
        var entered = new Dictionary<int, bool>();
        var pending = new Stack<(int Block, bool Suspended, HashSet<int> StateLocals, Dictionary<int, long> Constants)>();
        pending.Push((start, false, initialStateLocals, initialConstants));
        while (pending.TryPop(out var item))
        {
            if (entered.TryGetValue(item.Block, out var before))
            {
                if (before != item.Suspended) return false;
                continue;
            }

            // 异常边不看：await 写在用户 try 里时，挂起链也在那段受保护区里（Roslyn 把挂起与 leave 都放在 try 内），
            // 异常边指向用户的落地点。链上每一句都要是协议簿记，这才是判据。
            if (entered.Count >= 16
                || !blocks.TryGetValue(item.Block, out var block))
            {
                return false;
            }

            entered[item.Block] = item.Suspended;
            var suspended = item.Suspended;
            var stateLocals = new HashSet<int>(item.StateLocals);
            var constants = new Dictionary<int, long>(item.Constants);
            var terminated = false;
            foreach (var statement in item.Block == start ? block.Statements.Skip(startIndex) : block.Statements)
            {
                if (IsBuilderAwait(statement))
                {
                    if (suspended) return false;
                    suspended = true;
                    continue;
                }

                TrackSuspendConstants(statement, suspendedState, stateLocals, constants);

                switch (statement)
                {
                    case SemanticStatement.Return { Value: null } when suspended:
                        break;
                    case SemanticStatement.Branch jump:
                        pending.Push((jump.TargetBlock, suspended, stateLocals, constants));
                        break;
                    case SemanticStatement.ConditionalBranch branch when IsSideEffectFree(branch.Condition):
                        // Roslyn/Clang 在 try/finally 或 using 包裹 await 时，挂起尾块经 `if (localState >= 0)` 或
                        // `if (((1 << exitCode) & mask) == 0)` 跳过 finally / SetResult 直接 return：按挂起链已知状态与局部常量求值可精确剪掉不可达臂。
                        if (EvaluateWithConstants(branch.Condition, stateLocals, suspendedState, constants) is { } taken)
                        {
                            pending.Push((taken ? branch.TrueBlock : branch.FalseBlock, suspended, stateLocals, constants));
                        }
                        else
                        {
                            pending.Push((branch.TrueBlock, suspended, stateLocals, constants));
                            pending.Push((branch.FalseBlock, suspended, stateLocals, constants));
                        }

                        break;
                    default:
                        if (!IsUnobservableAfterReturn(statement, frameAddresses)) return false;
                        continue;
                }

                terminated = true;
                break;
            }

            if (!terminated) return false;
        }

        return true;
    }

    private static HashSet<int> CollectFrameAddressLocals(IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var frameLocals = new HashSet<int>();
        var assigns = new List<(int Target, SemanticExpression Value)>();
        foreach (var block in blocks.Values)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    assigns.Add((target.Id, value));
                    if (target.PreferredName is "sp" or "fp"
                        || (target.PreferredName is { Length: > 2 } name && name.StartsWith("sp#", StringComparison.Ordinal)))
                    {
                        frameLocals.Add(target.Id);
                    }
                }
            }
        }

        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (target, value) in assigns)
            {
                if (frameLocals.Contains(target))
                {
                    continue;
                }

                var derivesFromFrame = value switch
                {
                    SemanticExpression.Local local => frameLocals.Contains(local.Id),
                    SemanticExpression.Binary { Operator: "+" or "-", Left: var l, Right: var r } =>
                        (l is SemanticExpression.Local ll && frameLocals.Contains(ll.Id))
                        || (r is SemanticExpression.Local rl && frameLocals.Contains(rl.Id)),
                    SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.subtract" or "arm64.add", Arguments: [var first, ..] } =>
                        first is SemanticExpression.Local fl && frameLocals.Contains(fl.Id),
                    _ => false
                };
                if (derivesFromFrame)
                {
                    changed |= frameLocals.Add(target);
                }
            }
        }

        return frameLocals;
    }

    private static void TrackSuspendConstants(
        SemanticStatement statement,
        int? suspendedState,
        HashSet<int> stateLocals,
        Dictionary<int, long> constants)
    {
        if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local assignedLocal, Value: var assignedValue })
        {
            return;
        }

        if (suspendedState is { } known)
        {
            if (ReadsState(assignedValue, stateLocals)
                || (SemanticConstants.TryInt64(assignedValue, out var constBits) && (int)constBits == known))
            {
                stateLocals.Add(assignedLocal.Id);
            }
            else
            {
                stateLocals.Remove(assignedLocal.Id);
            }
        }

        if (AtKnownValue(assignedValue, stateLocals, suspendedState, constants) is { } evaluated)
        {
            constants[assignedLocal.Id] = evaluated;
        }
        else
        {
            constants.Remove(assignedLocal.Id);
        }
    }

    private static bool? EvaluateWithConstants(
        SemanticExpression condition,
        IReadOnlySet<int> stateLocals,
        int? suspendedState,
        IReadOnlyDictionary<int, long> constants)
    {
        if (condition is SemanticExpression.Unary { Operator: "!" } negated)
        {
            return EvaluateWithConstants(negated.Operand, stateLocals, suspendedState, constants) is { } inner ? !inner : null;
        }

        if (condition is not SemanticExpression.Binary binary
            || AtKnownValue(binary.Left, stateLocals, suspendedState, constants) is not { } left
            || AtKnownValue(binary.Right, stateLocals, suspendedState, constants) is not { } right)
        {
            return null;
        }

        var width = Width(binary.Left.Type) ?? Width(binary.Right.Type) ?? 32;
        var unsigned = binary.Operator.EndsWith('u') || IsUnsigned(binary.Left.Type) || IsUnsigned(binary.Right.Type);
        var mask = width >= 64 ? ulong.MaxValue : (1UL << width) - 1;
        var (a, b) = ((ulong)left & mask, (ulong)right & mask);
        var shift = 64 - Math.Min(width, 64);
        var (x, y) = ((long)(a << shift) >> shift, (long)(b << shift) >> shift);
        return binary.Operator.TrimEnd('u') switch
        {
            "==" or "eq" => a == b,
            "!=" or "ne" => a != b,
            "<" => unsigned ? a < b : x < y,
            "<=" => unsigned ? a <= b : x <= y,
            ">" => unsigned ? a > b : x > y,
            ">=" => unsigned ? a >= b : x >= y,
            _ => null
        };
    }

    private static long? AtKnownValue(
        SemanticExpression expression,
        IReadOnlySet<int> stateLocals,
        int? suspendedState,
        IReadOnlyDictionary<int, long> constants)
    {
        var peeled = Peel(expression);
        if (suspendedState is { } known && IsState(peeled, stateLocals))
        {
            return known;
        }

        if (SemanticConstants.TryInt64(peeled, out var constant))
        {
            return constant;
        }

        if (peeled is SemanticExpression.Local local && constants.TryGetValue(local.Id, out var localValue))
        {
            return localValue;
        }

        if (peeled is SemanticExpression.Binary { Operator: "+" or "-" or "|" or "&" or "^" or "<<" or ">>" or ">>u" or ">>>" } binary
            && AtKnownValue(binary.Left, stateLocals, suspendedState, constants) is { } left
            && AtKnownValue(binary.Right, stateLocals, suspendedState, constants) is { } right)
        {
            var width = Width(binary.Type) ?? Width(binary.Left.Type) ?? 64;
            var mask = width >= 64 ? ulong.MaxValue : (1UL << width) - 1UL;
            var shiftAmount = (int)right & (width <= 32 ? 31 : 63);
            var uLeft = (ulong)left & mask;
            var uRight = (ulong)right & mask;
            long? raw = binary.Operator switch
            {
                "+" => unchecked((long)(uLeft + uRight)),
                "-" => unchecked((long)(uLeft - uRight)),
                "|" => unchecked((long)(uLeft | uRight)),
                "&" => unchecked((long)(uLeft & uRight)),
                "^" => unchecked((long)(uLeft ^ uRight)),
                "<<" => unchecked((long)(uLeft << shiftAmount)),
                ">>" => width < 64
                    ? ((long)(uLeft << (64 - width)) >> (64 - width)) >> shiftAmount
                    : left >> shiftAmount,
                ">>u" or ">>>" => unchecked((long)(uLeft >> shiftAmount)),
                _ => null
            };
            if (raw is not { } value)
            {
                return null;
            }

            if (width < 64)
            {
                var uValue = (ulong)value & mask;
                return IsUnsigned(binary.Type)
                    ? unchecked((long)uValue)
                    : (long)(uValue << (64 - width)) >> (64 - width);
            }

            return value;
        }

        return null;
    }

    /// <summary><c>builder.Await[Unsafe]OnCompleted(ref awaiter, ref this)</c>：最后一个实参是状态机自身（形参 this 或同类型结构体状态机局部）。</summary>
    internal static bool IsBuilderAwait(SemanticStatement statement) =>
        statement is SemanticStatement.Expression
        {
            Value: SemanticExpression.Call { Arguments: [.., var machineArg] } call
        }
        && IsBuilderAwaitMachineArg(machineArg)
        && SemanticCallNames.IsMethod(call, "AwaitUnsafeOnCompleted", "AwaitOnCompleted")
        && call.Arguments.All(IsSideEffectFree)
        && (call.Receiver is null || IsSideEffectFree(call.Receiver));

    private static bool IsBuilderAwaitMachineArg(SemanticExpression arg) =>
        arg is SemanticExpression.Parameter { Index: -1 }
        || (arg is SemanticExpression.Local local
            && TypeOf(local.Type) is { } type
            && (DisplayClassLambdaFolding.IsStateMachineName(type.Name)
                || DisplayClassLambdaFolding.IsStateMachineName(type.FullName)));

    /// <summary>return 之前做了、return 之后也观察不到的语句：协议存储写（含纯值类型构造拷贝）、帧内存储写、帧内 memcpy（FGS alloca）、写屏障、无副作用求值。</summary>
    private static bool IsUnobservableAfterReturn(SemanticStatement statement, IReadOnlySet<int>? frameAddresses = null) =>
        statement switch
        {
            SemanticStatement.Assign assign when IsSideEffectFreeOrValueCopy(assign.Value) =>
                AsyncStateMachineFolding.IsProtocolStorageWrite(assign) || IsFrameStorage(assign.Target),
            SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "il2cpp.write_barrier" or "il2cpp.memory_barrier" } } => true,
            SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy", Arguments: [var dest, var src, var len] }
            } when (IsFrameStorage(dest) || (frameAddresses is not null && dest is SemanticExpression.Local dl && frameAddresses.Contains(dl.Id)))
                && IsSideEffectFree(src)
                && IsSideEffectFree(len) => true,
            SemanticStatement.Expression { Value: var value } => IsSideEffectFree(value),
            _ => false
        };

    private static bool IsSideEffectFreeOrValueCopy(SemanticExpression expression) =>
        IsSideEffectFree(expression)
        || (expression is SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue } created
            && created.Arguments.All(IsSideEffectFreeOrValueCopy));

    /// <summary>局部本身，或值类型局部里的字段：存储在本帧里，return 后就没了。经引用型局部写的字段在堆上，不算。</summary>
    private static bool IsFrameStorage(SemanticExpression target) =>
        target switch
        {
            SemanticExpression.Local => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } receiver } => IsFrameStorage(receiver),
            _ => false
        };

    internal static TypeKey? TypeOf(SemanticExpression expression) => TypeOf(expression.Type);

    internal static TypeKey? TypeOf(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedValue value => value.Type,
        TypeConstraint.ManagedReference reference => reference.Type,
        TypeConstraint.ManagedByRef byRef => byRef.Type,
        _ => null
    };

    /// <summary>挂起链里允许出现的无副作用取值：局部 / 常量 / 占位 / 字段读 / 裸访存读（awaiter 结构体的字节搬运）。</summary>
    internal static bool IsSideEffectFree(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Constant or SemanticExpression.Unknown or SemanticExpression.Parameter => true,
            SemanticExpression.Field { Receiver: null } => true,
            SemanticExpression.Field { Receiver: { } receiver } => IsSideEffectFree(receiver),
            SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic
                when name.StartsWith("load.", StringComparison.Ordinal) || name is "Default" or "Uninitialized" =>
                intrinsic.Arguments.All(IsSideEffectFree),
            SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments.Length: 0 }
                when name.StartsWith("metadata.", StringComparison.Ordinal) => true,
            // 共享泛型内联 GetResult 里的只读 RGCTX 查表：`((RGCTXData*)(metadata.method + 32))[k]`。
            SemanticExpression.ArrayElement element
                when IsMetadataAddress(element.Array)
                    && IsSideEffectFree(element.Index)
                    && (element.Second is null || IsSideEffectFree(element.Second)) => true,
            SemanticExpression.Binary binary => IsSideEffectFree(binary.Left) && IsSideEffectFree(binary.Right),
            SemanticExpression.Unary unary => IsSideEffectFree(unary.Operand),
            // 值类型的对象初始化器（字节像、逐字段写解成的 `new T { f = v }`）不调构造器，从零开始写这几个字段，求值没有副作用
            // （挂起链上存进 `<>u__N` 的 awaiter 常被重新拼成这样：UniTask.Yield() 的 Awaiter 就是常数 8 的字节像）。
            // 按位置的构造（`new T(a, b)`）调的是构造器，它的体不在这里看，不算。
            SemanticExpression.NewObject
            {
                Type: TypeConstraint.ManagedValue,
                Members.IsDefaultOrEmpty: false,
                CollectionItems.IsDefaultOrEmpty: true,
                Arguments.IsDefault: false
            } initializer when initializer.Members.Length == initializer.Arguments.Length =>
                initializer.Arguments.All(IsSideEffectFree),
            _ => false
        };

    private static bool IsMetadataAddress(SemanticExpression expression) => expression switch
    {
        SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments.Length: 0 }
            when name.StartsWith("metadata.", StringComparison.Ordinal) => true,
        SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate", Operand: var inner } =>
            IsMetadataAddress(inner),
        SemanticExpression.Binary { Operator: "+" or "-", Left: var left, Right: SemanticExpression.Constant } =>
            IsMetadataAddress(left),
        SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Constant, Right: var right } =>
            IsMetadataAddress(right),
        _ => false
    };

    /// <summary>
    /// await 的结果类型按 await 模式从元数据推：awaitable 的类型实参代进它声明的 <c>GetAwaiter()</c> 的返回类型，
    /// 再代进该 awaiter 的 <c>GetResult()</c> 的返回类型。共享泛型里 GetResult 调用本身的类型被擦成 object，
    /// 不还原的话 <c>var x = await t</c> 的 x 会被后面的定型拉成 awaitable 自己的类型。推不出（非泛型实例、void、未解析）时为空。
    /// </summary>
    private static TypeConstraint? AwaitResultType(SemanticExpression awaited, IInstanceFieldLookup? fields)
    {
        if (fields is not IMethodReturnTypeLookup returns
            || TypeOf(awaited) is not { IsConstructed: true } awaitable
            || returns.MethodReturnType(new MethodKey(awaitable, "GetAwaiter")) is not { } awaiter
            || awaiter switch
            {
                TypeConstraint.ManagedValue value => value.Type,
                TypeConstraint.ManagedReference { Type: { } reference } => reference,
                _ => (TypeKey?)null
            } is not { } awaiterType
            || returns.MethodReturnType(new MethodKey(awaiterType, "GetResult")) is not { } result)
        {
            return null;
        }

        return result switch
        {
            TypeConstraint.ManagedReference { Type: null } or TypeConstraint.Unknown => null,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } } => null,
            _ => result
        };
    }

    // ------------------------------------------------------------------ 分发

    internal static bool ReadsState(SemanticExpression expression, IReadOnlySet<int> stateLocals)
    {
        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            if (node is SemanticExpression.Field { Key.Name: { } name } && name.Contains("1__state", StringComparison.Ordinal))
            {
                return true;
            }

            if (node is SemanticExpression.Local local && stateLocals.Contains(local.Id))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>按 state 的值（默认进入时的 -1）求条件的真假；认 <c>state ⋈ 常量</c>（两侧可换）与其上的 <c>!</c>，别的形状不猜。</summary>
    internal static bool? Evaluate(SemanticExpression condition, IReadOnlySet<int> stateLocals, int state = InitialState)
    {
        if (condition is SemanticExpression.Unary { Operator: "!" } negated)
        {
            return Evaluate(negated.Operand, stateLocals, state) is { } inner ? !inner : null;
        }

        if (condition is not SemanticExpression.Binary binary
            || AtState(binary.Left, stateLocals, state) is not { } left
            || AtState(binary.Right, stateLocals, state) is not { } right)
        {
            return null;
        }

        // 比较按两侧的整数宽度与符号做：`(state - 1) <u 2`（clang 把 `state == 1 || state == 2` 收成一次无符号比较）
        // 在 32 位上是 0xFFFFFFFE < 2，为假。操作数标成无符号就是无符号比较（条件码 lo/ls/hi/hs）。
        var width = Width(binary.Left.Type) ?? Width(binary.Right.Type) ?? 32;
        var unsigned = binary.Operator.EndsWith('u') || IsUnsigned(binary.Left.Type) || IsUnsigned(binary.Right.Type);
        var mask = width >= 64 ? ulong.MaxValue : (1UL << width) - 1;
        var (a, b) = ((ulong)left & mask, (ulong)right & mask);
        var shift = 64 - Math.Min(width, 64);
        var (x, y) = ((long)(a << shift) >> shift, (long)(b << shift) >> shift);
        return binary.Operator.TrimEnd('u') switch
        {
            "==" or "eq" => a == b,
            "!=" or "ne" => a != b,
            "<" => unsigned ? a < b : x < y,
            "<=" => unsigned ? a <= b : x <= y,
            ">" => unsigned ? a > b : x > y,
            ">=" => unsigned ? a >= b : x >= y,
            _ => null
        };
    }

    /// <summary>state 取给定值时这个表达式的值：状态本身、常量，以及它们的加减（<c>state - 1</c>）。</summary>
    private static long? AtState(SemanticExpression expression, IReadOnlySet<int> stateLocals, int state)
    {
        var peeled = Peel(expression);
        if (IsState(peeled, stateLocals))
        {
            return state;
        }

        if (SemanticConstants.TryInt64(peeled, out var constant))
        {
            return constant;
        }

        return peeled is SemanticExpression.Binary { Operator: "+" or "-" } arithmetic
            && AtState(arithmetic.Left, stateLocals, state) is { } left
            && AtState(arithmetic.Right, stateLocals, state) is { } right
                ? arithmetic.Operator == "+" ? unchecked(left + right) : unchecked(left - right)
                : null;
    }

    private static int? Width(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: > 1 and var width } ? width : null;

    private static bool IsUnsigned(TypeConstraint type) =>
        type is TypeConstraint.Integer { Signedness: Signedness.Unsigned };

    private static bool IsState(SemanticExpression expression, IReadOnlySet<int> stateLocals) =>
        expression is SemanticExpression.Field { Key.Name: { } name } && name.Contains("1__state", StringComparison.Ordinal)
        || expression is SemanticExpression.Local local && stateLocals.Contains(local.Id);

    private static SemanticExpression Peel(SemanticExpression expression) =>
        expression is SemanticExpression.Unary
        {
            Operator: "sign_extend" or "zero_extend" or "truncate" or "copy" or "int_convert" or "uint_convert" or "cast",
            Operand: var operand
        }
            ? Peel(operand)
            : expression;

    // ------------------------------------------------------------------ async iterator (IAsyncEnumerable<T>)

    private static readonly TypeKey VoidTypeKey = new("mscorlib.dll", "System", "Void");

    private static int InferAsyncIteratorInitialState(SemanticMethod moveNext)
    {
        foreach (var statement in moveNext.Blocks.SelectMany(block => block.Statements))
        {
            if (StateWritten(statement) is <= -3)
            {
                return -3;
            }

            if (statement is SemanticStatement.ConditionalBranch { Condition: SemanticExpression.Binary binary }
                && (SemanticConstants.TryInt64(Peel(binary.Left), out var lv) && lv <= -3
                    || SemanticConstants.TryInt64(Peel(binary.Right), out var rv) && rv <= -3))
            {
                return -3;
            }
        }

        return InitialState;
    }

    private static Dictionary<int, int> BuildAsyncIteratorYieldResumes(
        SemanticMethod moveNext,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        Structuring.ISwitchStructureProvider? switches,
        int initialState,
        HashSet<int> awaitStates)
    {
        var candidateStates = new HashSet<int>();
        foreach (var statement in moveNext.Blocks.SelectMany(block => block.Statements))
        {
            if (StateWritten(statement) is { } state
                && state != InitialState
                && state != CompletedState
                && state != initialState
                && !awaitStates.Contains(state))
            {
                candidateStates.Add(state);
            }
        }

        var resumes = new Dictionary<int, int>();
        foreach (var state in candidateStates)
        {
            if (ResolveStateDispatchTarget(moveNext, blocks, switches, state) is { } target)
            {
                resumes[state] = target;
            }
        }

        return resumes;
    }

    private static int? ResolveStateDispatchTarget(
        SemanticMethod moveNext,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        Structuring.ISwitchStructureProvider? switches,
        int state)
    {
        var stateLocals = new HashSet<int>();
        var visited = new HashSet<int>();
        var current = moveNext.EntryBlockId;
        for (var step = 0; step < 16; step++)
        {
            if (!visited.Add(current) || !blocks.TryGetValue(current, out var block))
            {
                return null;
            }

            var dispatched = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local stateCopy, Value: var copied }
                    && ReadsState(copied, stateLocals))
                {
                    stateLocals.Add(stateCopy.Id);
                    continue;
                }

                if (statement is SemanticStatement.ConditionalBranch conditional && ReadsState(conditional.Condition, stateLocals))
                {
                    if (Evaluate(conditional.Condition, stateLocals, state) is not { } taken)
                    {
                        return null;
                    }

                    current = taken ? conditional.TrueBlock : conditional.FalseBlock;
                    dispatched = true;
                    break;
                }

                if (statement is SemanticStatement.IndirectBranch
                    && switches?.GetSwitch(moveNext, block) is { } table
                    && ReadsState(table.Selector, stateLocals))
                {
                    if (TableTarget(moveNext, block, switches, stateLocals, state) is not { } target)
                    {
                        return null;
                    }

                    current = target;
                    dispatched = true;
                    break;
                }
            }

            if (!dispatched)
            {
                return current == moveNext.EntryBlockId ? null : current;
            }
        }

        return null;
    }

    private static bool TryCurrentWrite(SemanticStatement statement, out SemanticExpression value)
    {
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { IsStatic: false, Key.Name: { } name, Receiver: SemanticExpression.Parameter { Index: -1 } },
                Value: var written
            }
            && name.Contains("2__current", StringComparison.Ordinal))
        {
            value = written;
            return true;
        }

        value = null!;
        return false;
    }

    private static bool IsAsyncIteratorYieldTail(IReadOnlyDictionary<int, SemanticBlock> blocks, int startBlock, int fromIndex)
    {
        var sawTrueSetResult = false;
        var seen = new HashSet<int>();
        var pending = new Stack<(int Block, int From)>();
        pending.Push((startBlock, fromIndex));
        while (pending.TryPop(out var item))
        {
            if (item.From == 0 && !seen.Add(item.Block))
            {
                continue;
            }

            if (seen.Count > 16 || !blocks.TryGetValue(item.Block, out var block))
            {
                return false;
            }

            var terminated = false;
            for (var i = item.From; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                if (AsyncStateMachineFolding.TryCompletion(stmt, out var arg, out _)
                    && arg is not null
                    && SemanticConstants.TryInt64(Peel(arg), out var bits)
                    && bits != 0)
                {
                    sawTrueSetResult = true;
                    continue;
                }

                switch (stmt)
                {
                    case SemanticStatement.Return { Value: null }:
                        terminated = true;
                        break;
                    case SemanticStatement.Branch jump:
                        pending.Push((jump.TargetBlock, 0));
                        terminated = true;
                        break;
                    default:
                        if (!IsUnobservableAfterReturn(stmt) && !AsyncStateMachineFolding.IsBookkeeping(stmt))
                        {
                            return false;
                        }

                        continue;
                }

                break;
            }

            if (!terminated)
            {
                return false;
            }
        }

        return sawTrueSetResult;
    }

    private static SemanticStatement YieldReturnStatement(SemanticExpression value, EvidenceSet evidence) =>
        new SemanticStatement.Expression(
            new SemanticExpression.RuntimeIntrinsic(
                "yield.return",
                [value],
                new TypeConstraint.ManagedValue(VoidTypeKey, evidence),
                evidence),
            evidence);

    private static SemanticStatement YieldBreakStatement(EvidenceSet evidence) =>
        new SemanticStatement.Return(
            new SemanticExpression.RuntimeIntrinsic(
                "yield.break",
                [],
                new TypeConstraint.ManagedValue(VoidTypeKey, evidence),
                evidence),
            evidence);

    private static bool ReadsDisposeMode(SemanticExpression expression, IReadOnlySet<int> disposeLocals) =>
        SemanticExpressionWalk.All(expression).Any(node =>
            (node is SemanticExpression.Field { Key.Name: { } name } && name.Contains("w__disposeMode", StringComparison.Ordinal))
            || (node is SemanticExpression.Local local && disposeLocals.Contains(local.Id)));

    private static bool? EvaluateDisposeMode(SemanticExpression condition, IReadOnlySet<int> disposeLocals)
    {
        var peeled = Peel(condition);
        if (IsDisposeModeExpr(peeled, disposeLocals))
        {
            return false;
        }

        if (peeled is SemanticExpression.Unary { Operator: "!", Operand: var inner })
        {
            return EvaluateDisposeMode(inner, disposeLocals) is { } v ? !v : null;
        }

        if (peeled is SemanticExpression.Binary { Operator: ("==" or "!=") and var op, Left: var left, Right: var right })
        {
            if (IsDisposeModeExpr(Peel(left), disposeLocals) && SemanticConstants.TryInt64(Peel(right), out var rv))
            {
                return op == "==" ? rv == 0 : rv != 0;
            }

            if (IsDisposeModeExpr(Peel(right), disposeLocals) && SemanticConstants.TryInt64(Peel(left), out var lv))
            {
                return op == "==" ? lv == 0 : lv != 0;
            }
        }

        return null;
    }

    private static bool IsDisposeModeExpr(SemanticExpression expression, IReadOnlySet<int> disposeLocals) =>
        (expression is SemanticExpression.Field { Key.Name: { } name } && name.Contains("w__disposeMode", StringComparison.Ordinal))
        || (expression is SemanticExpression.Local local && disposeLocals.Contains(local.Id));

    // ------------------------------------------------------------------ catch-all

    /// <summary>
    /// 编译器包在整个体外面的 catch-all：落地点沿正常边走到 <c>state = -2</c>，之后把异常交给 builder（<c>SetException</c>，或内联成写 builder 的异常字段）。
    /// 用户自己的 catch 沿正常边走到的 <c>state = -2</c> 是正常完成（<c>SetResult</c>），用户在 catch 里调别的对象的 SetException 也在 <c>state = -2</c> 之前，都不算。
    /// </summary>
    internal static HashSet<int> FindCompilerCatchAllPads(IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var pads = new HashSet<int>();
        foreach (var block in blocks.Values)
        {
            foreach (var pad in block.ExceptionSuccessors)
            {
                if (!pads.Contains(pad) && CompletesWithException(pad, blocks))
                {
                    pads.Add(pad);
                }
            }
        }

        return pads;
    }

    private static bool CompletesWithException(int start, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        // 在无异常边的正常控制流上跟踪局部整型常量（如 IL2CPP finally 分派状态字 x25 = 4）：
        // 避免从用户 catch 经共享 finally 的 `if (x25 == 0)` 不可达边误走到外层 `state = -2; SetException`。
        // 同时编译器外层 catch-all 绝不会走到正常完成（`state = -2; SetResult`）：一旦发现正常完成路径即不是 catch-all。
        var states = new Dictionary<int, Dictionary<int, long>>();
        var pending = new Queue<(int Block, Dictionary<int, long> Constants)>();
        var entry = new Dictionary<int, long>();
        states[start] = entry;
        pending.Enqueue((start, entry));
        var sawSetException = false;
        var visitedSteps = 0;

        while (pending.Count > 0 && visitedSteps < 128)
        {
            var (id, incoming) = pending.Dequeue();
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            visitedSteps++;
            var constants = new Dictionary<int, long>(incoming);
            var completes = -1;
            var directSetException = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (completes < 0 && StateWritten(statement) == CompletedState)
                {
                    completes = index;
                }

                // Clang 对无后续状态读取的 catch-all（例如 UniTaskVoid）会死存储消除 `this.<>1__state = -2`，
                // 直接调用 `builder.SetException(e)` 或写 `builder.ex = e` 后返回。
                if (completes < 0
                    && (AsyncStateMachineFolding.IsSetException(statement)
                        || IsInlinedBuilderDispatch(statement, "::SetException")
                        || (statement is SemanticStatement.Assign { Target: SemanticExpression.Field exTarget }
                            && AsyncStateMachineFolding.IsProtocolStorageWrite(statement)
                            && IsDirectBuilderMember(exTarget)
                            && TypeOf(exTarget) is { Namespace: "System", Name: "Exception" })))
                {
                    directSetException = true;
                }

                if (completes < 0
                    && (AsyncStateMachineFolding.TryCompletion(statement, out _, out _)
                        || IsInlinedBuilderDispatch(statement, "::SetResult")))
                {
                    return false;
                }

                // 在到达编译器 `state = -2` / `SetException` 之前若执行了任何用户副作用
                // （如用户 `catch (Exception ex) { LogError(ex); throw; }` 中的调用、堆写、对象分配、await），
                // 则它绝不是编译器的外层 catch-all 壳，必须保留为用户 catch！
                if (completes < 0 && !directSetException && HasUserEffectInCatchAllCandidate(statement))
                {
                    return false;
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    if (TryEvalConstant(value, constants, out var resolved))
                    {
                        constants[target.Id] = resolved;
                    }
                    else
                    {
                        constants.Remove(target.Id);
                    }
                }
            }

            if (completes >= 0)
            {
                if (RegionSetsException(blocks, id, completes))
                {
                    sawSetException = true;
                }
                else
                {
                    // 正常完成（SetResult）：说明这是捕获并处理异常的用户 catch，绝非编译器的外层 catch-all。
                    return false;
                }

                continue;
            }

            if (directSetException)
            {
                sawSetException = true;
                continue;
            }

            // 只沿正常流走：编译器的 catch 体自己落到 SetException；用户 finally / catch 的落地点要先再抛，
            // 经异常边才到那里——那是嵌套的用户区域，不能当成编译器的 catch-all 摘掉。
            // 落地点入口的 personality 选择子（x1 != 1）只走托管异常那臂：另一臂是外来 C++ 异常的清理路。
            if (block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch selector
                && CxxLandingPadFolding.ManagedCatchArm(selector, blocks) is { } managed)
            {
                Enqueue(managed, constants);
                continue;
            }

            if (block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch conditional
                && TryEvalCondition(conditional.Condition, constants, out var taken))
            {
                Enqueue(taken ? conditional.TrueBlock : conditional.FalseBlock, constants);
                continue;
            }

            var successors = SemanticReachability.StatementSuccessors(block).ToArray();
            if (successors.Length == 0)
            {
                // 外来 C++ 异常的 _Unwind_Resume / __clang_call_terminate / rethrow 分支属于继续展开，不表示正常吞并返回；
                // 但若块以正常 return（或无 SetException 的结束）收尾（例如用户 `if (e is SpecificException) return;`），
                // 则绝非编译器的外层 catch-all！
                var terminator = block.Statements.LastOrDefault();
                if (terminator is not null
                    && (SyntheticNoreturn.IsTerminator(terminator)
                        || terminator is SemanticStatement.Throw { RuntimeRaised: true }))
                {
                    continue;
                }

                return false;
            }

            foreach (var successor in successors)
            {
                Enqueue(successor, constants);
            }
        }

        // 若因达到步数上限而仍有未探索路径，保守判为 false，绝不误删可能是用户 catch 的处理器！
        return sawSetException && pending.Count == 0;

        static bool HasUserEffectInCatchAllCandidate(SemanticStatement statement)
        {
            if (AsyncStateMachineFolding.IsBookkeeping(statement)
                || AsyncStateMachineFolding.IsProtocolStorageWrite(statement)
                || IsProtocolFieldCopy(statement)
                || SyntheticNoreturn.IsTerminator(statement))
            {
                return false;
            }

            if (statement is SemanticStatement.StoreIntrinsic)
            {
                // AsyncCatchAllStripping 运行在 UnknownStoreFolding 之前：未折叠的 store.unknown 很可能是用户 catch 里的字段写
                // （如 `this.failed = true;`），保守判为有用户副作用，绝不误删用户 catch 块！
                return true;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field target }
                && !IsDirectBuilderMember(target))
            {
                return true;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.ArrayElement or SemanticExpression.Dereference })
            {
                return true;
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                switch (expr)
                {
                    case SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Await or SemanticExpression.Lambda or SemanticExpression.ArrayElement:
                        return true;
                    case SemanticExpression.Field field:
                        if (!IsCatchAllProtocolFieldRead(field))
                        {
                            return true;
                        }

                        break;
                    case SemanticExpression.Call call:
                        if (!IsPersonalityOrBuilderHelperCall(call))
                        {
                            return true;
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" or "call.indirect" } rawCall:
                        if (!IsPersonalityOrBuilderHelperIntrinsic(rawCall))
                        {
                            return true;
                        }

                        break;
                }
            }

            return false;
        }

        static bool IsCatchAllProtocolFieldRead(SemanticExpression.Field field)
        {
            if (IsDirectBuilderMember(field)
                || AsyncStateMachineFolding.IsProtocolStorageRead(field))
            {
                return true;
            }

            var owner = field.Key.DeclaringType;
            if (AsyncStateMachineFolding.IsCompilerAsyncBuilderType(owner)
                || DisplayClassLambdaFolding.IsStateMachineName(owner.Name)
                || owner.Name.Contains("RunnerPromise", StringComparison.Ordinal)
                || owner.Name.Contains("TaskSource", StringComparison.Ordinal)
                || owner.Name.Contains("Exception", StringComparison.Ordinal))
            {
                return true;
            }

            // 异常包装体 `Il2CppExceptionWrapper.ex`（或 `<>t__builder` / `<>1__state` / `<>w__disposeMode` / `<>u__N` 字段）。
            return !field.IsStatic
                && (field.Key.Name is "ex" or "m_exception" or "runnerPromise" or "core" or "promise"
                    || CompilerGeneratedNames.IsStateMachineField(field.Key.Name));
        }

        static bool IsPersonalityOrBuilderHelperIntrinsic(SemanticExpression.RuntimeIntrinsic rawCall)
        {
            if (rawCall.Operation is RuntimeOperation.WriteBarrier
                or RuntimeOperation.MetadataInit
                or RuntimeOperation.ClassInit
                or RuntimeOperation.TypeInit
                or RuntimeOperation.NullCheck
                or RuntimeOperation.UnwindResume
                or RuntimeOperation.Terminate)
            {
                return true;
            }

            if (AsyncStateMachineFolding.IsBuilderCall(rawCall))
            {
                return true;
            }

            var targetName = SemanticCallNames.MethodName(rawCall) ?? string.Empty;
            return targetName.Contains("__cxa_", StringComparison.Ordinal)
                || targetName.Contains("_Unwind_", StringComparison.Ordinal)
                || targetName.Contains("il2cpp_codegen_", StringComparison.Ordinal);
        }

        static bool IsPersonalityOrBuilderHelperCall(SemanticExpression.Call call)
        {
            var name = call.Method?.Name ?? call.DisplayName;
            if (name.Contains("__cxa_", StringComparison.Ordinal)
                || name.Contains("_Unwind_", StringComparison.Ordinal)
                || name.Contains("il2cpp_codegen_", StringComparison.Ordinal))
            {
                return true;
            }

            if (AsyncStateMachineFolding.IsBuilderCall(call))
            {
                return true;
            }

            var owner = call.Method?.DeclaringType.Name ?? string.Empty;
            return owner.Contains("ExceptionDispatchInfo", StringComparison.Ordinal);
        }

        void Enqueue(int target, Dictionary<int, long> outgoing)
        {
            if (!states.TryGetValue(target, out var existing))
            {
                var copy = new Dictionary<int, long>(outgoing);
                states[target] = copy;
                pending.Enqueue((target, copy));
                return;
            }

            // 汇合点按交集合并常量表：只有在所有已到路径上值都相同的局部才保留。
            var changed = false;
            foreach (var key in existing.Keys.ToList())
            {
                if (!outgoing.TryGetValue(key, out var other) || other != existing[key])
                {
                    existing.Remove(key);
                    changed = true;
                }
            }

            if (changed)
            {
                pending.Enqueue((target, existing));
            }
        }
    }

    private static bool TryEvalConstant(SemanticExpression expression, IReadOnlyDictionary<int, long> constants, out long value)
    {
        switch (expression)
        {
            case SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out value):
                return true;
            case SemanticExpression.Local local when constants.TryGetValue(local.Id, out value):
                return true;
            case SemanticExpression.Unary { Operator: "copy" or "cast" or "zero_extend" or "sign_extend" or "truncate", Operand: var inner }:
                return TryEvalConstant(inner, constants, out value);
            default:
                value = 0;
                return false;
        }
    }

    private static bool TryEvalCondition(SemanticExpression condition, IReadOnlyDictionary<int, long> constants, out bool result)
    {
        if (condition is SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=", Left: var left, Right: var right }
            && TryEvalConstant(left, constants, out var lv)
            && TryEvalConstant(right, constants, out var rv))
        {
            result = condition is SemanticExpression.Binary { Operator: var op } && op switch
            {
                "==" => lv == rv,
                "!=" => lv != rv,
                "<" => lv < rv,
                "<=" => lv <= rv,
                ">" => lv > rv,
                ">=" => lv >= rv,
                _ => false
            };
            return true;
        }

        result = false;
        return false;
    }

    private static bool RegionSetsException(IReadOnlyDictionary<int, SemanticBlock> blocks, int start, int index)
    {
        var seen = new HashSet<int>();
        var pending = new Stack<(int Block, int From)>();
        pending.Push((start, index + 1));
        while (pending.TryPop(out var item))
        {
            if (!seen.Add(item.Block) || !blocks.TryGetValue(item.Block, out var block))
            {
                continue;
            }

            foreach (var statement in block.Statements.Skip(item.From))
            {
                if (AsyncStateMachineFolding.IsSetException(statement)
                    || IsInlinedBuilderDispatch(statement, "::SetException")
                    || statement is SemanticStatement.Assign { Target: SemanticExpression.Field target }
                        && AsyncStateMachineFolding.IsProtocolStorageWrite(statement)
                        && TypeOf(target) is { Namespace: "System", Name: "Exception" })
                {
                    return true;
                }
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                pending.Push((successor, 0));
            }
        }

        return false;
    }

    // ------------------------------------------------------------------ 字段 → 局部

    /// <summary>
    /// 状态机上的非协议字段：形参在 <paramref name="captures"/> 里（启动方法写进去的值）；其余是编译器提升的局部
    /// （<c>&lt;name&gt;5__k</c> / <c>&lt;&gt;s__k</c>），每个字段对应一个新局部，名字取用户名。
    /// </summary>
    private sealed class HoistedLocals
    {
        private readonly TypeKey _stateMachine;
        private readonly IReadOnlyDictionary<string, SemanticExpression> _captures;
        private readonly Dictionary<string, SemanticExpression.Local> _locals = new(StringComparer.Ordinal);
        private readonly HashSet<int> _selfAliases;
        private readonly HashSet<int> _pureSelfAliases;
        private int _nextId;

        public SemanticExpression.Local AllocateSynthetic(string name, TypeConstraint type, EvidenceSet evidence) =>
            new(_nextId++, name, type, evidence);

        public HoistedLocals(SemanticMethod moveNext, IReadOnlyDictionary<string, SemanticExpression> captures, int minExcludedId = -1)
        {
            _captures = captures;
            _stateMachine = moveNext.Method.DeclaringType;
            var max = minExcludedId;
            foreach (var expression in moveNext.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
            {
                if (expression is SemanticExpression.Local local)
                {
                    max = Math.Max(max, local.Id);
                }
            }

            foreach (var capture in captures.Values)
            {
                if (capture is SemanticExpression.Local local)
                {
                    max = Math.Max(max, local.Id);
                }
            }

            _nextId = max + 1;
            (_selfAliases, _pureSelfAliases) = CollectSelfAliases(moveNext, _stateMachine);
        }

        /// <summary>这个局部是某个提升字段（<c>&lt;x&gt;5__N</c> / <c>&lt;&gt;7__wrapN</c>）抬出来的。</summary>
        public bool IsHoisted(int id) => _locals.Values.Any(local => local.Id == id);

        /// <summary>这个局部仅作为状态机 <c>this</c> 的别名（如 Clang 用 <c>csel</c> 传递的 <c>cond ? this : null</c>），所有读都只做本状态机字段的接收者。</summary>
        public bool IsPureSelfAlias(int id) => _pureSelfAliases.Contains(id);

        /// <summary>已提升的所有状态机字段名 → 对应局部。</summary>
        public IReadOnlyDictionary<string, SemanticExpression.Local> Locals => _locals;

        private static (HashSet<int> Aliases, HashSet<int> Pure) CollectSelfAliases(SemanticMethod moveNext, TypeKey stateMachine)
        {
            var definitions = new Dictionary<int, List<SemanticExpression>>();
            foreach (var statement in moveNext.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    if (value is SemanticExpression.Local same && same.Id == target.Id)
                    {
                        continue;
                    }

                    (definitions.TryGetValue(target.Id, out var list) ? list : definitions[target.Id] = []).Add(value);
                }
            }

            // 一个局部若每次定义都只能是 `this`、`null/0`、其他 `selfAlias` 或对它们做 `ssa.select`/`arm64.csel`，
            // 且至少有一条定义可达 `this`（排除恒为 null 的局部），则它在每次字段解引用时必然就是状态机 `this`。
            // 此外，若 struct MoveNext 经值槽折叠生成了与本状态机同类型的零定义局部（作为 state/builder/awaiter 字段接收者），
            // 同样视为状态机 self 别名。
            var aliases = new HashSet<int>();
            foreach (var expr in moveNext.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All))
            {
                if (expr is SemanticExpression.Local loc
                    && !definitions.ContainsKey(loc.Id)
                    && TypeOf(loc.Type) is { } locType
                    && (TypeKey.SameDefinition(locType, stateMachine)
                        || CompilerGeneratedNames.SameTypeName(locType.Name, stateMachine.Name)))
                {
                    aliases.Add(loc.Id);
                }
            }

            var changed = true;
            while (changed)
            {
                changed = false;
                foreach (var (id, rhsList) in definitions)
                {
                    if (aliases.Contains(id) || rhsList.Count == 0)
                    {
                        continue;
                    }

                    var allValid = true;
                    var reachesThis = false;
                    foreach (var rhs in rhsList)
                    {
                        if (!IsSelfAliasExpression(rhs, aliases, id, ref reachesThis))
                        {
                            allValid = false;
                            break;
                        }
                    }

                    if (allValid && reachesThis)
                    {
                        aliases.Add(id);
                        changed = true;
                    }
                }
            }

            if (aliases.Count == 0)
            {
                return (aliases, new HashSet<int>());
            }

            // 仅当别名在方法里除了给自身/其他别名赋值以及作本状态机字段的接收者之外没有任何其他读取时，才是可安全消除的纯别名。
            var escaped = new HashSet<int>();
            foreach (var statement in moveNext.Blocks.SelectMany(block => block.Statements))
            {
                var isAliasAssign = statement is SemanticStatement.Assign { Target: SemanticExpression.Local assignTarget }
                    && aliases.Contains(assignTarget.Id);
                if (isAliasAssign)
                {
                    // 别名赋值语句的 RHS 允许条件表达式里含别的用户局部，但别名的读取只应出现在受控的 selfAlias 位置上。
                    var assign = (SemanticStatement.Assign)statement;
                    ScanEscapes(assign.Value, aliases, stateMachine, escaped, allowSelfAliasOperand: true);
                    continue;
                }

                foreach (var root in SemanticExpressionWalk.Roots(statement))
                {
                    ScanEscapes(root, aliases, stateMachine, escaped, allowSelfAliasOperand: false);
                }
            }

            var pure = new HashSet<int>(aliases);
            pure.ExceptWith(escaped);
            return (aliases, pure);
        }

        private static bool IsSelfAliasExpression(
            SemanticExpression expression,
            HashSet<int> aliases,
            int selfId,
            ref bool reachesThis)
        {
            switch (expression)
            {
                case SemanticExpression.Parameter { Index: -1 }:
                    reachesThis = true;
                    return true;
                case SemanticExpression.Local local when local.Id == selfId || aliases.Contains(local.Id):
                    if (aliases.Contains(local.Id))
                    {
                        reachesThis = true;
                    }

                    return true;
                case SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out var bits) && bits == 0:
                    return true;
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "arm64.csel" or "cselect", Arguments: [var cond, var whenTrue, var whenFalse] }
                    when IsSideEffectFree(cond):
                    return IsSelfAliasExpression(whenTrue, aliases, selfId, ref reachesThis)
                        && IsSelfAliasExpression(whenFalse, aliases, selfId, ref reachesThis);
                default:
                    return false;
            }
        }

        private static void ScanEscapes(
            SemanticExpression expression,
            HashSet<int> aliases,
            TypeKey stateMachine,
            HashSet<int> escaped,
            bool allowSelfAliasOperand)
        {
            switch (expression)
            {
                case SemanticExpression.Local local when aliases.Contains(local.Id):
                    if (!allowSelfAliasOperand)
                    {
                        escaped.Add(local.Id);
                    }

                    return;
                case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local recv } field
                    when aliases.Contains(recv.Id) && AsyncStateMachineFolding.IsOwnMachineField(field, stateMachine):
                    return;
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "arm64.csel" or "cselect", Arguments: [var cond, var whenTrue, var whenFalse] }
                    when allowSelfAliasOperand:
                    ScanEscapes(cond, aliases, stateMachine, escaped, allowSelfAliasOperand: false);
                    ScanEscapes(whenTrue, aliases, stateMachine, escaped, allowSelfAliasOperand: true);
                    ScanEscapes(whenFalse, aliases, stateMachine, escaped, allowSelfAliasOperand: true);
                    return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                ScanEscapes(child, aliases, stateMachine, escaped, allowSelfAliasOperand: false);
            }
        }

        public SemanticStatement Substitute(SemanticStatement statement, SemanticExpression.Parameter? enclosingThis)
        {
            var captured = AsyncStateMachineFolding.SubstituteCaptures(statement, _captures, enclosingThis, _stateMachine, _selfAliases);
            return captured switch
            {
                SemanticStatement.Assign assign => assign with
                {
                    Target = Substitute(assign.Target, enclosingThis),
                    Value = Substitute(assign.Value, enclosingThis)
                },
                SemanticStatement.Expression expression => expression with { Value = Substitute(expression.Value, enclosingThis) },
                SemanticStatement.Return { Value: { } value } returned => returned with { Value = Substitute(value, enclosingThis) },
                SemanticStatement.Throw thrown => thrown with { Value = Substitute(thrown.Value, enclosingThis) },
                SemanticStatement.ConditionalBranch branch => branch with { Condition = Substitute(branch.Condition, enclosingThis) },
                SemanticStatement.StoreIntrinsic store => store with
                {
                    Arguments = store.Arguments.Select(argument => Substitute(argument, enclosingThis)).ToImmutableArray()
                },
                _ => captured
            };
        }

        public SemanticExpression Substitute(SemanticExpression expression, SemanticExpression.Parameter? enclosingThis)
        {
            expression = AsyncStateMachineFolding.SubstituteCaptures(expression, _captures, enclosingThis, _stateMachine, _selfAliases);
            return Rewrite(expression);
        }

        private SemanticExpression Rewrite(SemanticExpression expression)
        {
            if (TraceRejects
                && expression is SemanticExpression.Field { Key: { Name: { } tracedName, DeclaringType: var tracedOwner }, Receiver: var tracedReceiver }
                && CompilerGeneratedNames.IsWrapField(tracedName))
            {
                Console.Error.WriteLine(
                    $"[async-hoist] {tracedOwner}.{tracedName} 接收者={tracedReceiver?.GetType().Name}/{(tracedReceiver as SemanticExpression.Parameter)?.Index} "
                    + $"状态机名={DisplayClassLambdaFolding.IsStateMachineName(tracedOwner.Name) || DisplayClassLambdaFolding.IsStateMachineName(tracedOwner.FullName)} "
                    + $"本机={(expression is SemanticExpression.Field tracedField && AsyncStateMachineFolding.IsOwnMachineField(tracedField, _stateMachine))} 状态机={_stateMachine} "
                    + $"[ns '{tracedOwner.Namespace}' name '{tracedOwner.Name}' | ns '{_stateMachine.Namespace}' name '{_stateMachine.Name}']");
            }

            // 只认状态机自己声明的字段：`this.<>4__this.X` 换成外层 this 之后也是 `this.X`，但 X 是外层类型的字段，不是提升的局部。
            if (expression is SemanticExpression.Field
                {
                    Key: { Name: { } name, DeclaringType: var declaring },
                    Receiver: { } fieldReceiver,
                    IsStatic: false
                } field
                && (fieldReceiver is SemanticExpression.Parameter { Index: -1 }
                    || (fieldReceiver is SemanticExpression.Local aliasReceiver && _selfAliases.Contains(aliasReceiver.Id)))
                && (DisplayClassLambdaFolding.IsStateMachineName(declaring.Name)
                    || DisplayClassLambdaFolding.IsStateMachineName(declaring.FullName))
                && AsyncStateMachineFolding.IsOwnMachineField(field, _stateMachine)
                && !CompilerGeneratedNames.IsStateMachineField(name)
                && (CompilerGeneratedNames.UserCaptureName(name) ?? (CompilerGeneratedNames.IsWrapField(name) ? string.Empty : null)) is { } userName)
            {
                // <>7__wrapN 没有用户名：留空，发射时按类型起名。
                if (!_locals.TryGetValue(name, out var local))
                {
                    local = new SemanticExpression.Local(_nextId++, userName.Length == 0 ? null : userName, field.Type, field.Evidence);
                    _locals[name] = local;
                }

                return local;
            }

            return expression switch
            {
                SemanticExpression.Call call => call with
                {
                    Receiver = call.Receiver is { } receiver ? Rewrite(receiver) : null,
                    Arguments = call.Arguments.Select(Rewrite).ToImmutableArray()
                },
                SemanticExpression.Field nested => nested with
                {
                    Receiver = nested.Receiver is { } receiver ? Rewrite(receiver) : null
                },
                SemanticExpression.Binary binary => binary with { Left = Rewrite(binary.Left), Right = Rewrite(binary.Right) },
                SemanticExpression.Unary unary => unary with { Operand = Rewrite(unary.Operand) },
                SemanticExpression.NewObject created => created with { Arguments = created.Arguments.Select(Rewrite).ToImmutableArray() },
                SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
                {
                    Arguments = intrinsic.Arguments.Select(Rewrite).ToImmutableArray()
                },
                SemanticExpression.ArrayElement element => element with
                {
                    Array = Rewrite(element.Array),
                    Index = Rewrite(element.Index),
                    Second = element.Second is { } trailing ? Rewrite(trailing) : null
                },
                SemanticExpression.Await awaitExpression => awaitExpression with { Expression = Rewrite(awaitExpression.Expression) },
                _ => expression
            };
        }
    }
}
