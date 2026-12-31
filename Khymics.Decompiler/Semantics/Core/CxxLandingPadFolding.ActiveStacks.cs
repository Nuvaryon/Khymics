using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Semantics;

public static partial class CxxLandingPadFolding
{
    /// <summary>
    /// IL2CPP 的嵌套 catch 活动异常栈（<c>ExceptionSupportStack&lt;Exception*, N&gt; __active_exceptions</c>，
    /// 见 <c>libil2cpp/utils/ExceptionSupportStack.h</c>）：
    /// <list type="bullet">
    /// <item>栈上连续数组 <c>m_Storage[N]</c>（8 字节指针元素，起始帧槽 <c>S</c>）与计数变量 <c>m_count</c>（局部 <c>C</c>）；</item>
    /// <item>进入 catch 时 <c>IL2CPP_PUSH_ACTIVE_EXCEPTION(ex)</c>：<c>store.unknown(ex, S, C &lt;&lt; 3); C = C + 1;</c>；</item>
    /// <item>catch 内 <c>IL2CPP_GET_ACTIVE_EXCEPTION</c>：<c>load.unknown(S, (C - 1) &lt;&lt; 3)</c>；</item>
    /// <item>离开 catch 时 <c>IL2CPP_POP_ACTIVE_EXCEPTION()</c>：<c>C = C - 1</c>。</item>
    /// </list>
    /// 按控制流（含异常边）做相对 <c>C</c> 的符号栈前向数据流：跟踪栈顶若干个压入的异常值（多处赋值的局部在压栈处落一次快照局部）。
    /// 当 <c>S</c> 从未逃逸且每一次 <c>load.unknown(S, idx &lt;&lt; 3)</c> 都唯一解到确定的异常值时，全部读换成该值、删除压栈写，
    /// 计数变量 <c>C</c> 随之由死局部消除自动清空。支持任意嵌套层数与循环内 catch。
    /// </summary>
    internal static CxxLandingPadFoldingResult FoldActiveExceptionStacks(SemanticMethod method)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var assignCounts = new Dictionary<int, int>();
        var maxLocal = -1;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
            {
                assignCounts[target.Id] = assignCounts.GetValueOrDefault(target.Id) + 1;
            }

            foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
            {
                if (local.Id > maxLocal)
                {
                    maxLocal = local.Id;
                }
            }
        }

        // 0. 收集只读栈指针表（同一帧槽仅写入唯一帧地址且未逃逸：如 CustomConsentClient 把异常栈基址存到 sp+24/40/56）。
        var pointerTable = CollectReadOnlyFramePointerTable(method, definitions);

        // 1. 收集所有按 `idx << 3`（8 字节 __active_exceptions）或 `idx << 2`（4 字节 __leave_targets）索引的帧写。
        var storesBySlot = new Dictionary<(FrameSlot Slot, int Stride), List<(int BlockId, int Index, SemanticStatement.StoreIntrinsic Store, SemanticExpression Value, SemanticExpression IndexExpr)>>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
                    && TryIndexedFrameStore(store, definitions, out var slot, out var stride, out var value, out var indexExpr, pointerTable))
                {
                    var key = (slot, stride);
                    if (!storesBySlot.TryGetValue(key, out var list))
                    {
                        storesBySlot[key] = list = [];
                    }

                    list.Add((block.Id, index, store, value, indexExpr));
                }
            }
        }

        // 若所有压栈均被 clang 常量折叠为下标 0（如单层 try/finally 的 __leave_targets），从变址弹栈读 `load.unknown(S, idx << 2|3)` 发现栈基址槽位。
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                foreach (var load in SemanticExpressionWalk.All(stmt).OfType<SemanticExpression.RuntimeIntrinsic>())
                {
                    if (TryIndexedFrameLoad(load, definitions, out var loadSlot, out var loadStride, out _, pointerTable)
                        && loadStride is 4 or 8
                        && !storesBySlot.ContainsKey((loadSlot, loadStride)))
                    {
                        storesBySlot[(loadSlot, loadStride)] = [];
                    }
                }
            }
        }

        // 同时补收被 clang 常量折叠掉下标 0 的压栈写（`store.unknown(caught, S, 0)`），只要同槽存在读栈或常量异常写。
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
                    && !TryIndexedFrameStore(store, definitions, out _, out _, out _, out _, pointerTable)
                    && TryDirectFrameStore(store, definitions, out var directSlot, out var directVal, pointerTable))
                {
                    if (storesBySlot.TryGetValue((directSlot, 8), out var excList)
                        && (IsCaughtValue(directVal, definitions) || IsExceptionTyped(directVal)))
                    {
                        excList.Add((block.Id, index, store, directVal, new SemanticExpression.Constant(0L, new TypeConstraint.Integer(32, Signedness.Signed, store.Evidence), store.Evidence)));
                    }
                    else if (storesBySlot.TryGetValue((directSlot, 4), out var leaveList)
                        && SemanticConstants.TryInt64(directVal, out _))
                    {
                        leaveList.Add((block.Id, index, store, directVal, new SemanticExpression.Constant(0L, new TypeConstraint.Integer(32, Signedness.Signed, store.Evidence), store.Evidence)));
                    }
                }
            }
        }

        if (storesBySlot.Count == 0)
        {
            return new CxxLandingPadFoldingResult(method, 0);
        }

        var currentMethod = method;
        var nextLocal = maxLocal + 1;
        var folded = 0;

        foreach (var ((slot, stride), initialPushes) in storesBySlot)
        {
            var currentDefinitions = ReferenceEquals(currentMethod, method)
                ? definitions
                : SemanticDefinitions.Collect(currentMethod);
            var currentBlocks = currentMethod.Blocks.ToDictionary(block => block.Id);
            var currentPointerTable = ReferenceEquals(currentMethod, method)
                ? pointerTable
                : CollectReadOnlyFramePointerTable(currentMethod, currentDefinitions);
            var pushes = ReferenceEquals(currentMethod, method)
                ? initialPushes
                : CollectPushesOnSlot(currentMethod, slot, stride, currentDefinitions, currentPointerTable);
            if (pushes.Count == 0)
            {
                continue;
            }

            if (stride == 8)
            {
                // 8 字节栈：至少有一次压入的是捕到的异常值（排除普通帧数组）。
                if (!pushes.Any(item => IsCaughtValue(item.Value, currentDefinitions) || IsExceptionTyped(item.Value)))
                {
                    continue;
                }
            }
            else if (stride == 4)
            {
                // 4 字节栈（IL2CPP __leave_targets）：所有压入值均为整型常量目标编号（排除普通 int 帧数组）。
                if (!pushes.All(item => SemanticConstants.TryInt64(item.Value, out _)))
                {
                    continue;
                }
            }
            else
            {
                continue;
            }

            // 先收集该槽位上的读栈，再识别计数器（含栈上 m_count 槽位）以便确定精确的 m_Storage 字节范围，
            // 避免按经验上限误把紧随 m_Storage 之后的 m_count 或相邻局部槽判成重叠别名。
            var loadsWithBlocks = CollectLoadsWithBlocksOnSlot(currentMethod, slot, stride, currentDefinitions, currentPointerTable);
            var loadsOnSlot = loadsWithBlocks.Select(item => item.Load).ToList();

            var indexedPushes = pushes.Where(p => p.IndexExpr is not SemanticExpression.Constant).ToList();
            var counterLocal = FindCounterLocal(indexedPushes.Count > 0 ? indexedPushes : pushes, currentBlocks, loadsOnSlot, currentDefinitions, stride, currentPointerTable);
            FrameSlot? promotedCounterSlot = null;
            var workingMethod = currentMethod;
            var workingBlocks = currentBlocks;
            var workingDefinitions = currentDefinitions;
            var workingPushes = pushes;
            var workingLoadsWithBlocks = loadsWithBlocks;
            if (counterLocal is null)
            {
                if (FindCounterFrameSlot(indexedPushes.Count > 0 ? indexedPushes : pushes, currentMethod, currentBlocks, currentDefinitions) is not { } counterSlot
                    || !VerifyCounterSlotUnescaped(currentMethod, counterSlot, currentDefinitions))
                {
                    continue;
                }

                promotedCounterSlot = counterSlot;
                var syntheticCounter = new SemanticExpression.Local(
                    nextLocal++,
                    null,
                    new TypeConstraint.Integer(32, Signedness.Signed, pushes[0].Store.Evidence),
                    pushes[0].Store.Evidence);
                counterLocal = syntheticCounter.Id;
                workingMethod = PromoteCounterSlot(currentMethod, counterSlot, syntheticCounter, currentDefinitions);
                workingBlocks = workingMethod.Blocks.ToDictionary(block => block.Id);
                workingDefinitions = SemanticDefinitions.Collect(workingMethod);
                workingPushes = CollectPushesOnSlot(workingMethod, slot, stride, workingDefinitions, currentPointerTable);
                workingLoadsWithBlocks = CollectLoadsWithBlocksOnSlot(workingMethod, slot, stride, workingDefinitions, currentPointerTable);
                if (workingPushes.Count != pushes.Count)
                {
                    continue;
                }
            }

            // 精确计算 m_Storage 区间：在 IL2CPP ExceptionSupportStack<T, N> 中 m_count 紧跟 m_Storage[N] 之后，
            // 故若计数槽已知且位于 slot 之后，区间恰好为 [slot, counterSlot)；否则先核验槽 0（并结合实际压栈深度复核）。
            var stackSpanBytes = promotedCounterSlot is { } cs
                && cs.FrameId == slot.FrameId
                && cs.Offset > slot.Offset
                && cs.Offset - slot.Offset <= stride * 32L
                    ? cs.Offset - slot.Offset
                    : Math.Max(1, Math.Min(workingPushes.Count, 8)) * (long)stride;
            var workingLoadsOnly = workingLoadsWithBlocks.Select(item => item.Load).ToList();
            if (!VerifySlotUnescaped(workingMethod, slot, stride, stackSpanBytes, workingDefinitions, currentPointerTable, workingLoadsOnly))
            {
                continue;
            }

            // 4 字节 __leave_targets 若读栈已被前序 finally 折叠消掉（workingLoadsWithBlocks.Count == 0），必须至少具备变址压栈与已证实不逃逸的 +1 计数器配对。
            if (stride == 4 && workingLoadsWithBlocks.Count == 0 && indexedPushes.Count == 0)
            {
                continue;
            }

            var expressionReplacements = new Dictionary<SemanticExpression, SemanticExpression>(ReferenceEqualityComparer.Instance);
            var statementReplacements = new Dictionary<SemanticStatement, SemanticStatement?>(ReferenceEqualityComparer.Instance);
            var preStatements = new Dictionary<SemanticStatement, SemanticStatement>(ReferenceEqualityComparer.Instance);
            var slotFolded = 0;

            // 仅写不读（catch 内没有 rethrow，或 __leave_targets 离开分发已被折叠）：整张异常栈纯属死记账，直接基于 workingMethod 删压栈写即可。
            if (workingLoadsWithBlocks.Count == 0)
            {
                foreach (var push in workingPushes)
                {
                    statementReplacements[push.Store] = null;
                    slotFolded++;
                }

                currentMethod = ApplyActiveStackRewrites(workingMethod, expressionReplacements, statementReplacements, preStatements);
                folded += slotFolded + (promotedCounterSlot.HasValue ? 1 : 0);
                continue;
            }

            var workingAssignCounts = new Dictionary<int, int>();
            foreach (var stmt in workingMethod.Blocks.SelectMany(b => b.Statements))
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local tgt })
                {
                    workingAssignCounts[tgt.Id] = workingAssignCounts.GetValueOrDefault(tgt.Id) + 1;
                }
            }

            // 如果某些压入的值不是单赋值局部（或是非局部表达式），在压栈处创建只赋值一次的快照局部（整数常量直接透传，无需快照）。
            var pushValues = new Dictionary<SemanticStatement, (SemanticExpression Value, SemanticStatement? Replacement)>(ReferenceEqualityComparer.Instance);
            foreach (var push in workingPushes)
            {
                if (push.Value is SemanticExpression.Constant
                    || (push.Value is SemanticExpression.Local local && workingAssignCounts.GetValueOrDefault(local.Id) == 1))
                {
                    pushValues[push.Store] = (push.Value, null);
                }
                else
                {
                    var snap = new SemanticExpression.Local(nextLocal++, null, push.Value.Type, push.Store.Evidence);
                    pushValues[push.Store] = (snap, new SemanticStatement.Assign(snap, push.Value, push.Store.Evidence));
                }
            }

            var allResolved = SolveActiveExceptionStack(
                workingMethod,
                workingBlocks,
                slot,
                stride,
                stackSpanBytes,
                counterLocal.Value,
                workingDefinitions,
                currentPointerTable,
                pushValues,
                workingLoadsWithBlocks,
                out var resolvedLoads,
                out var constantBranches);
            if (resolvedLoads.Count == 0)
            {
                continue;
            }

            if (allResolved)
            {
                foreach (var (load, replacement) in resolvedLoads)
                {
                    expressionReplacements[load] = replacement;
                    slotFolded++;
                }

                foreach (var push in workingPushes)
                {
                    statementReplacements[push.Store] = pushValues[push.Store].Replacement;
                    slotFolded++;
                }

                foreach (var (bId, targetBlock) in constantBranches)
                {
                    if (workingBlocks.TryGetValue(bId, out var origBlk)
                        && origBlk.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch origCond)
                    {
                        statementReplacements[origCond] = new SemanticStatement.Branch(targetBlock, origCond.Evidence);
                        slotFolded++;
                    }
                }

                currentMethod = ApplyActiveStackRewrites(workingMethod, expressionReplacements, statementReplacements, preStatements);
                folded += slotFolded + (promotedCounterSlot.HasValue ? 1 : 0);
            }
            else if (stride == 8 && promotedCounterSlot is null)
            {
                // 部分替换仅限计数局部已提升的 8 字节 __active_exceptions（例如外层异步状态机 SetException 支路暂未解出，而内层 catch 的 rethrow 已唯一确定）。
                var neededSnaps = resolvedLoads.Values
                    .OfType<SemanticExpression.Local>()
                    .Select(local => local.Id)
                    .ToHashSet();
                foreach (var push in workingPushes)
                {
                    var (val, snapAssign) = pushValues[push.Store];
                    if (snapAssign is not null
                        && val is SemanticExpression.Local snapLocal
                        && neededSnaps.Contains(snapLocal.Id))
                    {
                        preStatements[push.Store] = snapAssign;
                        statementReplacements[push.Store] = push.Store with { Arguments = push.Store.Arguments.SetItem(0, snapLocal) };
                    }
                }

                foreach (var (load, replacement) in resolvedLoads)
                {
                    expressionReplacements[load] = replacement;
                    slotFolded++;
                }

                currentMethod = ApplyActiveStackRewrites(workingMethod, expressionReplacements, statementReplacements, preStatements);
                folded += slotFolded;
            }
        }

        return folded == 0
            ? new CxxLandingPadFoldingResult(method, 0)
            : new CxxLandingPadFoldingResult(currentMethod, folded);
    }

    private static SemanticMethod ApplyActiveStackRewrites(
        SemanticMethod method,
        IReadOnlyDictionary<SemanticExpression, SemanticExpression> expressionReplacements,
        IReadOnlyDictionary<SemanticStatement, SemanticStatement?> statementReplacements,
        IReadOnlyDictionary<SemanticStatement, SemanticStatement> preStatements)
    {
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (preStatements.TryGetValue(statement, out var preStmt))
                {
                    changed = true;
                    statements.Add(preStmt);
                }

                if (statementReplacements.TryGetValue(statement, out var replacement))
                {
                    changed = true;
                    if (replacement is not null)
                    {
                        statements.Add(replacement);
                    }

                    continue;
                }

                var mapped = SemanticExpressionRewrite.Statement(statement, expression =>
                    expressionReplacements.TryGetValue(expression, out var target) ? target : expression);
                changed |= !ReferenceEquals(mapped, statement);
                statements.Add(mapped);
            }

            if (changed)
            {
                rewrittenBlocks[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return rewrittenBlocks.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewrittenBlocks);
    }

    private static List<(int BlockId, int Index, SemanticStatement.StoreIntrinsic Store, SemanticExpression Value, SemanticExpression IndexExpr)> CollectPushesOnSlot(
        SemanticMethod method,
        FrameSlot slot,
        int stride,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<FrameSlot, FrameSlot> pointerTable)
    {
        var result = new List<(int BlockId, int Index, SemanticStatement.StoreIntrinsic Store, SemanticExpression Value, SemanticExpression IndexExpr)>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
                    && TryIndexedFrameStore(store, definitions, out var storeSlot, out var storeStride, out var value, out var indexExpr, pointerTable)
                    && storeSlot == slot
                    && storeStride == stride)
                {
                    result.Add((block.Id, index, store, value, indexExpr));
                }
            }
        }

        var hasIndexedLoad = result.Count > 0 || method.Blocks
            .SelectMany(b => b.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.RuntimeIntrinsic>()
            .Any(l => TryIndexedFrameLoad(l, definitions, out var ls, out var lStride, out _, pointerTable) && ls == slot && lStride == stride);
        if (!hasIndexedLoad)
        {
            return result;
        }

        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
                    && !TryIndexedFrameStore(store, definitions, out _, out _, out _, out _, pointerTable)
                    && TryDirectFrameStore(store, definitions, out var directSlot, out var directVal, pointerTable)
                    && directSlot == slot)
                {
                    if (stride == 8 && (IsCaughtValue(directVal, definitions) || IsExceptionTyped(directVal)))
                    {
                        result.Add((block.Id, index, store, directVal, new SemanticExpression.Constant(0L, new TypeConstraint.Integer(32, Signedness.Signed, store.Evidence), store.Evidence)));
                    }
                    else if (stride == 4 && SemanticConstants.TryInt64(directVal, out _))
                    {
                        result.Add((block.Id, index, store, directVal, new SemanticExpression.Constant(0L, new TypeConstraint.Integer(32, Signedness.Signed, store.Evidence), store.Evidence)));
                    }
                }
            }
        }

        return result;
    }

    private static bool IsExceptionTyped(SemanticExpression expression) =>
        expression.Type is TypeConstraint.ManagedReference { Type: { } key }
        && (key.Name.EndsWith("Exception", StringComparison.Ordinal) || key.Name == "Exception");

    /// <summary>收集只读栈指针表：同一帧槽仅写入唯一帧地址且自身从未被取地址交出给调用或间接写。</summary>
    private static Dictionary<FrameSlot, FrameSlot> CollectReadOnlyFramePointerTable(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var table = new Dictionary<FrameSlot, FrameSlot?>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store
                && TryDirectFrameStore(store, definitions, out var ptrSlot, out var storedVal))
            {
                if (TryFrameAddress(storedVal, definitions, out var targetSlot))
                {
                    if (!table.TryGetValue(ptrSlot, out var existing))
                    {
                        table[ptrSlot] = targetSlot;
                    }
                    else if (existing != targetSlot)
                    {
                        table[ptrSlot] = null;
                    }
                }
                else if (table.ContainsKey(ptrSlot))
                {
                    table[ptrSlot] = null;
                }
            }
        }

        if (table.Count == 0)
        {
            return [];
        }

        // 若某指针槽本身被传给调用或写入其它地方，不作为只读指针表。
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (node is SemanticExpression.Call call)
                {
                    foreach (var arg in call.Receiver is { } r ? call.Arguments.Prepend(r) : call.Arguments)
                    {
                        if (TryFrameAddress(arg, definitions, out var passed) && table.ContainsKey(passed))
                        {
                            table[passed] = null;
                        }
                    }
                }
                else if (node is SemanticExpression.RuntimeIntrinsic { Name: var name } callIntrinsic
                    && name.StartsWith("call.", StringComparison.Ordinal))
                {
                    foreach (var arg in callIntrinsic.Arguments)
                    {
                        if (TryFrameAddress(arg, definitions, out var passed) && table.ContainsKey(passed))
                        {
                            table[passed] = null;
                        }
                    }
                }
            }
        }

        var result = new Dictionary<FrameSlot, FrameSlot>();
        foreach (var (k, v) in table)
        {
            if (v is { } target)
            {
                result[k] = target;
            }
        }

        return result;
    }

    /// <summary>识别 <c>store.unknown(val, frameBase, idx &lt;&lt; 2|3)</c> 或 <c>store.unknown(val, frameBase + (idx &lt;&lt; 2|3))</c>。</summary>
    private static bool TryIndexedFrameStore(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out FrameSlot slot,
        out int stride,
        out SemanticExpression value,
        out SemanticExpression indexExpr,
        IReadOnlyDictionary<FrameSlot, FrameSlot>? pointerTable = null)
    {
        slot = default;
        stride = 0;
        value = null!;
        indexExpr = null!;
        if (store.Arguments.Length == 3
            && TryFrameAddress(store.Arguments[1], definitions, out slot, pointerTable)
            && TryScaledIndex(store.Arguments[2], definitions, out indexExpr, out stride))
        {
            value = store.Arguments[0];
            return true;
        }

        if (store.Arguments.Length == 2
            && TryFramePlusScaledIndex(store.Arguments[1], definitions, out slot, out indexExpr, out stride, pointerTable))
        {
            value = store.Arguments[0];
            return true;
        }

        return false;
    }

    private static bool TryIndexedFrameLoad(
        SemanticExpression.RuntimeIntrinsic load,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out FrameSlot slot,
        out int stride,
        out SemanticExpression indexExpr,
        IReadOnlyDictionary<FrameSlot, FrameSlot>? pointerTable = null)
    {
        slot = default;
        stride = 0;
        indexExpr = null!;
        if (load.Name != "load.unknown")
        {
            return false;
        }

        if (load.Arguments.Length == 2
            && TryFrameAddress(load.Arguments[0], definitions, out slot, pointerTable)
            && TryScaledIndex(load.Arguments[1], definitions, out indexExpr, out stride))
        {
            return true;
        }

        if (load.Arguments.Length == 1
            && TryFramePlusScaledIndex(load.Arguments[0], definitions, out slot, out indexExpr, out stride, pointerTable))
        {
            return true;
        }

        return false;
    }

    private static bool TryFramePlusScaledIndex(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out FrameSlot slot,
        out SemanticExpression indexExpr,
        out int stride,
        IReadOnlyDictionary<FrameSlot, FrameSlot>? pointerTable = null)
    {
        slot = default;
        indexExpr = null!;
        stride = 0;
        var current = PeelSingleDef(expression, definitions);
        if ((current is SemanticExpression.Binary { Operator: "+" or "add", Left: var addLeft, Right: var addRight }
                ? (addLeft, addRight)
                : current is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var ptrLeft, var ptrRight] }
                    ? (ptrLeft, ptrRight)
                    : ((SemanticExpression?)null, (SemanticExpression?)null)) is ({ } left, { } right))
        {
            if (TryFrameAddress(left, definitions, out slot, pointerTable) && TryScaledIndex(right, definitions, out indexExpr, out stride))
            {
                return true;
            }

            if (TryFrameAddress(right, definitions, out slot, pointerTable) && TryScaledIndex(left, definitions, out indexExpr, out stride))
            {
                return true;
            }
        }

        return false;
    }

    private static bool TryScaledIndex(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression indexExpr,
        out int stride)
    {
        indexExpr = null!;
        stride = 0;
        var current = PeelSingleDef(expression, definitions);
        while (current is SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" or "cast" or "truncate" or "copy" } cast)
        {
            current = PeelSingleDef(cast.Operand, definitions);
        }

        if (current is SemanticExpression.Binary { Operator: "<<", Left: var shifted, Right: var amount }
            && SemanticConstants.TryInt64(amount, out var shift)
            && shift is 1 or 2 or 3)
        {
            indexExpr = StripIndexCast(shifted);
            stride = 1 << (int)shift;
            return true;
        }

        if (current is SemanticExpression.Binary { Operator: "*", Left: var mulLeft, Right: var mulRight })
        {
            if (SemanticConstants.TryInt64(mulRight, out var rightScale) && rightScale is 2 or 4 or 8)
            {
                indexExpr = StripIndexCast(mulLeft);
                stride = (int)rightScale;
                return true;
            }

            if (SemanticConstants.TryInt64(mulLeft, out var leftScale) && leftScale is 2 or 4 or 8)
            {
                indexExpr = StripIndexCast(mulRight);
                stride = (int)leftScale;
                return true;
            }
        }

        if (current is SemanticExpression.RuntimeIntrinsic { Name: "arm64.sbfiz" or "arm64.ubfiz", Arguments: [var inner, var lsbArg, var widthArg] }
            && SemanticConstants.TryInt64(lsbArg, out var lsb) && lsb is 1 or 2 or 3
            && SemanticConstants.TryInt64(widthArg, out var width) && width == 32)
        {
            indexExpr = StripIndexCast(inner);
            stride = 1 << (int)lsb;
            return true;
        }

        return false;
    }

    private static SemanticExpression StripIndexCast(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" or "cast" or "truncate" or "copy" } cast)
        {
            current = cast.Operand;
        }

        return current;
    }

    private static SemanticExpression PeelSingleDef(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        for (var depth = 0; depth < 6 && current is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var defined); depth++)
        {
            current = defined;
        }

        return current;
    }

    private static int? FindCounterLocal(
        List<(int BlockId, int Index, SemanticStatement.StoreIntrinsic Store, SemanticExpression Value, SemanticExpression IndexExpr)> pushes,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyList<SemanticExpression.RuntimeIntrinsic> loadsOnSlot,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int stride,
        IReadOnlyDictionary<FrameSlot, FrameSlot>? pointerTable)
    {
        int? common = null;
        int? commonIndexSource = null;
        var allSameIndexSource = true;
        foreach (var push in pushes)
        {
            if (!blocks.TryGetValue(push.BlockId, out var block))
            {
                return null;
            }

            int? counter = null;
            if (push.IndexExpr is SemanticExpression.Local indexLocal)
            {
                // 回溯同块里 `indexLocal = (long)C` 的定义（剥离整型宽度转换）。
                var sourceId = indexLocal.Id;
                for (var i = push.Index - 1; i >= 0; i--)
                {
                    if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: var copyRhs }
                        && assigned.Id == sourceId
                        && StripIndexCast(copyRhs) is SemanticExpression.Local rhs)
                    {
                        sourceId = rhs.Id;
                        break;
                    }
                }

                if (commonIndexSource is null)
                {
                    commonIndexSource = sourceId;
                }
                else if (commonIndexSource.Value != sourceId)
                {
                    allSameIndexSource = false;
                }

                // 在整块内查找 `C = indexLocal + 1` 或 `tmp = indexLocal + 1; C = tmp`（不限于硬编码的 ±6 行窗口；遇到 C 的无关覆写停止）。
                var plusOneLocals = new HashSet<int>();
                for (var i = 0; i < block.Statements.Length; i++)
                {
                    if (block.Statements[i] is not SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: var rhs })
                    {
                        continue;
                    }

                    if (TryAddConstant(rhs, indexLocal.Id, out var delta) && delta == 1
                        || TryAddConstant(rhs, sourceId, out delta) && delta == 1)
                    {
                        if (assigned.Id == sourceId)
                        {
                            counter = sourceId;
                            break;
                        }

                        plusOneLocals.Add(assigned.Id);
                    }
                    else if (rhs is SemanticExpression.Local rhsLocal && plusOneLocals.Contains(rhsLocal.Id) && assigned.Id == sourceId)
                    {
                        counter = sourceId;
                        break;
                    }
                }
            }
            else
            {
                allSameIndexSource = false;
            }

            if (counter is not null)
            {
                if (common is null)
                {
                    common = counter;
                }
                else if (common.Value != counter.Value)
                {
                    common = -1;
                }
            }
            else
            {
                common = -1;
            }
        }

        // localId == 0 是完全合法的局部编号（旧版 `common is > 0` 漏掉 0 号局部）。
        if (common is >= 0)
        {
            return common;
        }

        // 叶子 catch 无嵌套 try 时，clang 把 `c_next = c + 1; load(S, (c_next - 1) << k); c = c_next - 1`
        // 代数化简为 `store(ex, S, c << k); ...; load(S, c << k)`（消掉 `c = c`）：
        // 若所有压栈与读栈均以同一局部 C（或 C ± 常数）作下标，仍交由 SolveActiveExceptionStack 做精确符号数据流验证。
        if (commonIndexSource is { } candidate
            && loadsOnSlot.Count > 0)
        {
            var allAssigns = new Dictionary<int, List<SemanticExpression>>();
            foreach (var stmt in blocks.Values.SelectMany(b => b.Statements))
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var rhs })
                {
                    if (!allAssigns.TryGetValue(tgt.Id, out var list))
                    {
                        allAssigns[tgt.Id] = list = [];
                    }

                    list.Add(rhs);
                }
            }

            if ((allSameIndexSource
                    || pushes.All(push =>
                        push.IndexExpr is SemanticExpression.Constant
                        || IsLocalPlusConst(push.IndexExpr, candidate, definitions, 0, allAssigns, [])))
                && loadsOnSlot.All(load =>
                    (TryIndexedFrameLoad(load, definitions, out _, out var loadStride, out var loadIdx, pointerTable)
                        && loadStride == stride
                        && IsLocalPlusConst(loadIdx, candidate, definitions, 0, allAssigns, []))
                    || TryDirectFrameLoad(load, definitions, out _, pointerTable)))
            {
                return candidate;
            }
        }

        return null;
    }

    private static bool IsLocalPlusConst(
        SemanticExpression expression,
        int localId,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth,
        IReadOnlyDictionary<int, List<SemanticExpression>>? allAssigns = null,
        HashSet<int>? visited = null)
    {
        if (depth > 8)
        {
            return false;
        }

        var current = StripIndexCast(expression);
        switch (current)
        {
            case SemanticExpression.Local local:
                if (local.Id == localId)
                {
                    return true;
                }

                if (definitions.TryGetValue(local.Id, out var defined))
                {
                    return IsLocalPlusConst(defined, localId, definitions, depth + 1, allAssigns, visited);
                }

                if (allAssigns is not null
                    && allAssigns.TryGetValue(local.Id, out var rhss)
                    && rhss.Count > 0
                    && (visited ??= []).Add(local.Id))
                {
                    static bool IsZeroCounterInit(SemanticExpression candidateExpr)
                    {
                        var stripped = StripIndexCast(candidateExpr);
                        return (SemanticConstants.TryInt64(stripped, out var c) && c == 0)
                            || stripped is SemanticExpression.RuntimeIntrinsic { Name: "Default" };
                    }

                    var hasRelativeArm = false;
                    foreach (var rhs in rhss)
                    {
                        if (local.Id != localId && IsZeroCounterInit(rhs))
                        {
                            continue;
                        }

                        if (!IsLocalPlusConst(rhs, localId, definitions, depth + 1, allAssigns, [.. visited]))
                        {
                            return false;
                        }

                        hasRelativeArm = true;
                    }

                    return hasRelativeArm;
                }

                return false;
            case SemanticExpression.Binary { Operator: "+" or "add", Left: var l, Right: var r }:
                return (IsLocalPlusConst(l, localId, definitions, depth + 1, allAssigns, visited) && SemanticConstants.TryInt64(r, out _))
                    || (IsLocalPlusConst(r, localId, definitions, depth + 1, allAssigns, visited) && SemanticConstants.TryInt64(l, out _));
            case SemanticExpression.Binary { Operator: "-" or "sub", Left: var l, Right: var r }:
                return IsLocalPlusConst(l, localId, definitions, depth + 1, allAssigns, visited) && SemanticConstants.TryInt64(r, out _);
            default:
                return false;
        }
    }

    private static bool TryDirectFrameLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out FrameSlot slot,
        IReadOnlyDictionary<FrameSlot, FrameSlot>? pointerTable = null)
    {
        slot = default;
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: var args }
            || args.Length is < 1 or > 2)
        {
            return false;
        }

        if (args.Length == 1)
        {
            return TryFrameAddress(args[0], definitions, out slot, pointerTable);
        }

        if (TryFrameAddress(args[0], definitions, out var basis, pointerTable)
            && SemanticConstants.TryInt64(args[1], out var offset))
        {
            slot = new FrameSlot(basis.FrameId, basis.Offset + offset);
            return true;
        }

        return false;
    }

    private static bool TryDirectFrameStore(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out FrameSlot slot,
        out SemanticExpression value,
        IReadOnlyDictionary<FrameSlot, FrameSlot>? pointerTable = null)
    {
        slot = default;
        value = null!;
        if (store.Name is not ("store.unknown" or "store.compound") || store.Arguments.Length is < 2 or > 3)
        {
            return false;
        }

        value = store.Arguments[0];
        if (store.Arguments.Length == 2)
        {
            return TryFrameAddress(store.Arguments[1], definitions, out slot, pointerTable);
        }

        if (TryFrameAddress(store.Arguments[1], definitions, out var basis, pointerTable)
            && SemanticConstants.TryInt64(store.Arguments[2], out var offset))
        {
            slot = new FrameSlot(basis.FrameId, basis.Offset + offset);
            return true;
        }

        return false;
    }

    /// <summary>识别仍留在帧槽上的 <c>m_count</c>：所有压栈下标均可溯源至同一帧槽 <c>C</c> 的读，且方法内存在对应的 <c>C = c + 1</c> 写回。</summary>
    private static FrameSlot? FindCounterFrameSlot(
        List<(int BlockId, int Index, SemanticStatement.StoreIntrinsic Store, SemanticExpression Value, SemanticExpression IndexExpr)> pushes,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var allAssigns = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(b => b.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs })
            {
                if (!allAssigns.TryGetValue(target.Id, out var list))
                {
                    allAssigns[target.Id] = list = [];
                }

                list.Add(rhs);
            }
        }

        FrameSlot? common = null;
        var hasDirectSlotRead = false;
        foreach (var push in pushes)
        {
            if (!blocks.TryGetValue(push.BlockId, out var block))
            {
                return null;
            }

            if (!TryResolveCounterSlot(push.IndexExpr, block, push.Index, allAssigns, definitions, [], out var candidate, out var directSlot))
            {
                return null;
            }

            hasDirectSlotRead |= directSlot;
            if (candidate is { } actualSlot)
            {
                if (common is null)
                {
                    common = actualSlot;
                }
                else if (common.Value != actualSlot)
                {
                    return null;
                }
            }
        }

        if (!hasDirectSlotRead)
        {
            return null;
        }

        if (common is not { } counterSlot)
        {
            return null;
        }

        // 验证方法内确实存在将 counterSlot 加 1 写回的压栈计数更新（排除只读帧槽的巧合）。
        foreach (var block in method.Blocks)
        {
            for (var i = 0; i < block.Statements.Length; i++)
            {
                if (block.Statements[i] is SemanticStatement.StoreIntrinsic store
                    && TryDirectFrameStore(store, definitions, out var storeSlot, out var storedValue)
                    && storeSlot == counterSlot
                    && IsCounterIncrement(storedValue, counterSlot, block, i, allAssigns, definitions, []))
                {
                    return counterSlot;
                }
            }
        }

        return null;
    }

    private static SemanticExpression PeelCounterCast(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Unary
               {
                   Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" or "cast" or "truncate",
                   Operand: var inner
               })
        {
            current = inner;
        }

        return current;
    }

    private static bool TryResolveCounterSlot(
        SemanticExpression expression,
        SemanticBlock? block,
        int beforeIndex,
        IReadOnlyDictionary<int, List<SemanticExpression>> allAssigns,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> visited,
        out FrameSlot slot)
    {
        slot = default;
        if (TryResolveCounterSlot(expression, block, beforeIndex, allAssigns, definitions, visited, out var nullableSlot, out _)
            && nullableSlot is { } concrete)
        {
            slot = concrete;
            return true;
        }

        return false;
    }

    private static bool TryResolveCounterSlot(
        SemanticExpression expression,
        SemanticBlock? block,
        int beforeIndex,
        IReadOnlyDictionary<int, List<SemanticExpression>> allAssigns,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> visited,
        out FrameSlot? slot,
        out bool sawDirectSlot)
    {
        slot = null;
        sawDirectSlot = false;
        var current = PeelCounterCast(expression);
        if (TryDirectFrameLoad(current, definitions, out var loadedSlot))
        {
            slot = loadedSlot;
            sawDirectSlot = true;
            return true;
        }

        if ((SemanticConstants.TryInt64(current, out var zeroConst) && zeroConst == 0)
            || current is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 })
        {
            return true;
        }

        if (current is SemanticExpression.Binary { Operator: ("+" or "add" or "-" or "sub") and var op, Left: var bLeft, Right: var bRight })
        {
            if (SemanticConstants.TryInt64(bRight, out _))
            {
                return TryResolveCounterSlot(bLeft, block, beforeIndex, allAssigns, definitions, visited, out slot, out sawDirectSlot);
            }

            if (op is "+" or "add" && SemanticConstants.TryInt64(bLeft, out _))
            {
                return TryResolveCounterSlot(bRight, block, beforeIndex, allAssigns, definitions, visited, out slot, out sawDirectSlot);
            }

            return false;
        }

        if (current is not SemanticExpression.Local local)
        {
            return false;
        }

        // 多臂 φ 自环（如 `num2 = num7; num7 = num2 - 1`）作为归纳假设放行，外层要求至少一条非环支路锚定真实帧槽。
        if (!visited.Add(local.Id))
        {
            return true;
        }

        if (block is not null)
        {
            for (var i = beforeIndex - 1; i >= 0; i--)
            {
                if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: var rhs }
                    && assigned.Id == local.Id)
                {
                    return TryResolveCounterSlot(rhs, block, i, allAssigns, definitions, visited, out slot, out sawDirectSlot);
                }
            }
        }

        if (!allAssigns.TryGetValue(local.Id, out var assigns) || assigns.Count == 0)
        {
            return false;
        }

        FrameSlot? found = null;
        var anyDirect = false;
        foreach (var rhs in assigns)
        {
            if (!TryResolveCounterSlot(rhs, null, 0, allAssigns, definitions, [.. visited], out var branchSlot, out var branchDirect))
            {
                return false;
            }

            anyDirect |= branchDirect;
            if (branchSlot is { } bs)
            {
                if (found is null)
                {
                    found = bs;
                }
                else if (found.Value != bs)
                {
                    return false;
                }
            }
        }

        slot = found;
        sawDirectSlot = anyDirect;
        return found is not null;
    }

    private static bool IsCounterIncrement(
        SemanticExpression expression,
        FrameSlot counterSlot,
        SemanticBlock? block,
        int beforeIndex,
        IReadOnlyDictionary<int, List<SemanticExpression>> allAssigns,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> visited)
    {
        var current = PeelCounterCast(expression);
        if (current is SemanticExpression.Binary { Operator: "+" or "add", Left: var left, Right: var right })
        {
            if (SemanticConstants.TryInt64(right, out var rd) && rd == 1
                && TryResolveCounterSlot(left, block, beforeIndex, allAssigns, definitions, [], out var ls)
                && ls == counterSlot)
            {
                return true;
            }

            if (SemanticConstants.TryInt64(left, out var ld) && ld == 1
                && TryResolveCounterSlot(right, block, beforeIndex, allAssigns, definitions, [], out var rs)
                && rs == counterSlot)
            {
                return true;
            }
        }

        if (current is SemanticExpression.Local local && visited.Add(local.Id))
        {
            if (block is not null)
            {
                for (var i = beforeIndex - 1; i >= 0; i--)
                {
                    if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: var rhs }
                        && assigned.Id == local.Id)
                    {
                        return IsCounterIncrement(rhs, counterSlot, block, i, allAssigns, definitions, visited);
                    }
                }
            }

            if (allAssigns.TryGetValue(local.Id, out var assigns))
            {
                foreach (var rhs in assigns)
                {
                    if (IsCounterIncrement(rhs, counterSlot, null, 0, allAssigns, definitions, [.. visited]))
                    {
                        return true;
                    }
                }
            }
        }

        return false;
    }

    private static bool VerifyCounterSlotUnescaped(
        SemanticMethod method,
        FrameSlot counterSlot,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store)
            {
                if (TryDirectFrameStore(store, definitions, out var storeSlot, out _) && storeSlot == counterSlot)
                {
                    continue;
                }

                foreach (var arg in store.Arguments)
                {
                    if (TryFrameAddress(arg, definitions, out var other) && other == counterSlot)
                    {
                        return false;
                    }
                }
            }

            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                switch (node)
                {
                    case SemanticExpression.Call call:
                        foreach (var arg in call.Receiver is { } r ? call.Arguments.Prepend(r) : call.Arguments)
                        {
                            if (TryFrameAddress(arg, definitions, out var passed) && passed == counterSlot)
                            {
                                return false;
                            }
                        }

                        if (call.StructureReturn is { } sret && TryFrameAddress(sret, definitions, out var sretSlot) && sretSlot == counterSlot)
                        {
                            return false;
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: var name } callIntrinsic
                        when name.StartsWith("call.", StringComparison.Ordinal):
                        foreach (var arg in callIntrinsic.Arguments)
                        {
                            if (TryFrameAddress(arg, definitions, out var passed) && passed == counterSlot)
                            {
                                return false;
                            }
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } compoundLoad:
                        if (compoundLoad.Arguments.Length >= 1
                            && TryFrameAddress(compoundLoad.Arguments[0], definitions, out var cBase)
                            && cBase == counterSlot)
                        {
                            return false;
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
                        when !TryDirectFrameLoad(load, definitions, out var ls) || ls != counterSlot:
                        if (load.Arguments.Length >= 1
                            && TryFrameAddress(load.Arguments[0], definitions, out var otherBase)
                            && otherBase == counterSlot)
                        {
                            return false;
                        }

                        break;
                }
            }
        }

        return true;
    }

    private static SemanticMethod PromoteCounterSlot(
        SemanticMethod method,
        FrameSlot counterSlot,
        SemanticExpression.Local counterLocal,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.StoreIntrinsic store
                    && TryDirectFrameStore(store, definitions, out var storeSlot, out var value)
                    && storeSlot == counterSlot)
                {
                    var mappedValue = SemanticExpressionRewrite.Expression(value, expr =>
                        TryDirectFrameLoad(expr, definitions, out var ls) && ls == counterSlot ? counterLocal : expr);
                    statements.Add(new SemanticStatement.Assign(counterLocal, mappedValue, store.Evidence));
                    changed = true;
                    continue;
                }

                var mapped = SemanticExpressionRewrite.Statement(statement, expr =>
                    TryDirectFrameLoad(expr, definitions, out var ls) && ls == counterSlot ? counterLocal : expr);
                changed |= !ReferenceEquals(mapped, statement);
                statements.Add(mapped);
            }

            if (changed)
            {
                rewrittenBlocks[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return rewrittenBlocks.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewrittenBlocks);
    }

    private static void RecordCounterSlotPromotion(
        SemanticMethod method,
        FrameSlot counterSlot,
        SemanticExpression.Local counterLocal,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<SemanticStatement, SemanticStatement?> statementReplacements,
        Dictionary<SemanticExpression, SemanticExpression> expressionReplacements,
        ref int folded)
    {
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store
                && TryDirectFrameStore(store, definitions, out var storeSlot, out var value)
                && storeSlot == counterSlot)
            {
                var mappedValue = SemanticExpressionRewrite.Expression(value, expr =>
                    TryDirectFrameLoad(expr, definitions, out var ls) && ls == counterSlot ? counterLocal : expr);
                statementReplacements[store] = new SemanticStatement.Assign(counterLocal, mappedValue, store.Evidence);
                folded++;
                continue;
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (TryDirectFrameLoad(expr, definitions, out var ls) && ls == counterSlot)
                {
                    expressionReplacements[expr] = counterLocal;
                    folded++;
                }
            }
        }
    }

    private static bool TryAddConstant(SemanticExpression expression, int localId, out long delta)
    {
        delta = 0;
        expression = StripIndexCast(expression);
        if (expression is SemanticExpression.Binary { Operator: "+" or "add", Left: var left, Right: var right })
        {
            if (StripIndexCast(left) is SemanticExpression.Local l && l.Id == localId && SemanticConstants.TryInt64(right, out delta))
            {
                return true;
            }

            if (StripIndexCast(right) is SemanticExpression.Local r && r.Id == localId && SemanticConstants.TryInt64(left, out delta))
            {
                return true;
            }
        }
        else if (expression is SemanticExpression.Binary { Operator: "-" or "sub", Left: var subLeft, Right: var subRight }
            && StripIndexCast(subLeft) is SemanticExpression.Local sl && sl.Id == localId
            && SemanticConstants.TryInt64(subRight, out var sub))
        {
            delta = -sub;
            return true;
        }

        return false;
    }

    private static bool OverlapsStackRange(FrameSlot candidate, FrameSlot stackBase, long spanBytes, int stride, int accessBytes = 8)
    {
        if (candidate.FrameId != stackBase.FrameId)
        {
            return false;
        }

        var width = accessBytes > 0 ? accessBytes : stride;
        return candidate.Offset < stackBase.Offset + spanBytes
            && candidate.Offset + width > stackBase.Offset;
    }

    private static bool IsValidStackValue(SemanticExpression value, int stride, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        stride == 8
            ? IsCaughtValue(value, definitions) || IsExceptionTyped(value)
            : SemanticConstants.TryInt64(value, out _);

    private static List<(int BlockId, SemanticExpression.RuntimeIntrinsic Load)> CollectLoadsWithBlocksOnSlot(
        SemanticMethod method,
        FrameSlot slot,
        int stride,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<FrameSlot, FrameSlot> pointerTable)
    {
        var loads = new List<(int BlockId, SemanticExpression.RuntimeIntrinsic Load)>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                foreach (var expr in SemanticExpressionWalk.All(statement))
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load)
                    {
                        if (TryIndexedFrameLoad(load, definitions, out var loadSlot, out var loadStride, out _, pointerTable)
                            && loadSlot == slot
                            && loadStride == stride)
                        {
                            loads.Add((block.Id, load));
                        }
                        else if (TryDirectFrameLoad(load, definitions, out var directLoadSlot, pointerTable)
                            && directLoadSlot == slot)
                        {
                            loads.Add((block.Id, load));
                        }
                    }
                }
            }
        }

        return loads;
    }

    private static bool VerifySlotUnescaped(
        SemanticMethod method,
        FrameSlot slot,
        int stride,
        long spanBytes,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<FrameSlot, FrameSlot> pointerTable,
        IReadOnlyList<SemanticExpression.RuntimeIntrinsic> loads)
    {
        var trackedLoads = new HashSet<SemanticExpression>(loads, ReferenceEqualityComparer.Instance);

        // 检查是否有任何调用、存储或非索引/重叠偏移访存把槽区间 [S, S + spanBytes) 交了出去或与常量偏移槽别名。
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store)
            {
                if (TryIndexedFrameStore(store, definitions, out var storeSlot, out var storeStride, out _, out _, pointerTable)
                    && storeSlot == slot
                    && storeStride == stride)
                {
                    continue;
                }

                // clang 把 0 号下标 `0 << k` 常量折叠成 `store.unknown(val, S, 0)`：这是本栈的 0 号压栈，不是逃逸。
                if (TryDirectFrameStore(store, definitions, out var directSlot, out var directVal, pointerTable)
                    && directSlot == slot
                    && IsValidStackValue(directVal, stride, definitions))
                {
                    continue;
                }

                // 只读帧指针表把 S 写入 ptrSlot（ptrSlot 自身未逃逸且只用于间接定位 S）：允许。
                if (TryDirectFrameStore(store, definitions, out var ptrDest, out var ptrVal)
                    && pointerTable.TryGetValue(ptrDest, out var mappedTarget)
                    && mappedTarget == slot
                    && TryFrameAddress(ptrVal, definitions, out var srcSlot)
                    && srcSlot == slot)
                {
                    continue;
                }

                // 任意其它写到槽区间 [S, S + span)（或把 S 区间内地址当值存走）均视作逃逸/重叠别名。
                if (TryDirectFrameStore(store, definitions, out var otherDest, out _, pointerTable)
                    && OverlapsStackRange(otherDest, slot, spanBytes, stride, store.AccessWidth))
                {
                    return false;
                }

                foreach (var arg in store.Arguments)
                {
                    if (TryFrameAddress(arg, definitions, out var other, pointerTable)
                        && OverlapsStackRange(other, slot, spanBytes, stride, stride))
                    {
                        return false;
                    }
                }
            }

            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                switch (node)
                {
                    case SemanticExpression.Call call:
                        foreach (var arg in call.Receiver is { } r ? call.Arguments.Prepend(r) : call.Arguments)
                        {
                            if (TryFrameAddress(arg, definitions, out var passed, pointerTable)
                                && OverlapsStackRange(passed, slot, spanBytes, stride, stride))
                            {
                                return false;
                            }
                        }

                        if (call.StructureReturn is { } sret
                            && TryFrameAddress(sret, definitions, out var sretSlot, pointerTable)
                            && OverlapsStackRange(sretSlot, slot, spanBytes, stride, stride))
                        {
                            return false;
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: var name } callIntrinsic
                        when name.StartsWith("call.", StringComparison.Ordinal):
                        foreach (var arg in callIntrinsic.Arguments)
                        {
                            if (TryFrameAddress(arg, definitions, out var passed, pointerTable)
                                && OverlapsStackRange(passed, slot, spanBytes, stride, stride))
                            {
                                return false;
                            }
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } otherLoad
                        when !trackedLoads.Contains(otherLoad):
                        if (TryDirectFrameLoad(otherLoad, definitions, out var otherLoadSlot, pointerTable)
                            && OverlapsStackRange(otherLoadSlot, slot, spanBytes, stride, otherLoad.AccessWidth))
                        {
                            return false;
                        }

                        if (otherLoad.Arguments.Length >= 1
                            && TryFrameAddress(otherLoad.Arguments[0], definitions, out var loadBase, pointerTable)
                            && OverlapsStackRange(loadBase, slot, spanBytes, stride, otherLoad.AccessWidth))
                        {
                            return false;
                        }

                        break;
                }
            }
        }

        return true;
    }

    /// <summary>
    /// 符号异常栈状态：
    /// <c>Slots[rel]</c> 表示相对于当前 <c>counterLocal</c> 偏移 <c>rel</c> 的槽位里存的值（<c>rel = -1</c> 即栈顶 <c>m_Storage[m_count - 1]</c>，<c>null</c> 表示冲突）；
    /// <c>LocalRel[id]</c> 表示局部 <c>id</c> 当前等于 <c>counterLocal + rel</c>；
    /// <c>CounterValue</c> 在计数为精确常量（如入口 0）时跟踪绝对深度，使常量折叠的下标 0 压栈/读栈能精确换算成 <c>rel = 0 - CounterValue</c>。
    /// </summary>
    private sealed class ActiveStackState
    {
        public Dictionary<int, SemanticExpression?> Slots { get; } = [];
        public Dictionary<int, int> LocalRel { get; } = [];
        public int? CounterValue { get; set; }

        public ActiveStackState Clone()
        {
            var copy = new ActiveStackState { CounterValue = CounterValue };
            foreach (var (k, v) in Slots)
            {
                copy.Slots[k] = v;
            }

            foreach (var (k, v) in LocalRel)
            {
                copy.LocalRel[k] = v;
            }

            return copy;
        }

        public bool MergeFrom(ActiveStackState incoming)
        {
            var changed = false;
            if (CounterValue != incoming.CounterValue && CounterValue is not null)
            {
                CounterValue = null;
                changed = true;
            }

            foreach (var key in Slots.Keys.ToList())
            {
                if (!incoming.Slots.TryGetValue(key, out var other))
                {
                    Slots.Remove(key);
                    changed = true;
                }
                else if (Slots[key] is { } current && (other is null || !SemanticDefinitions.StructurallyEqual(current, other)))
                {
                    Slots[key] = null;
                    changed = true;
                }
            }

            foreach (var key in LocalRel.Keys.ToList())
            {
                if (!incoming.LocalRel.TryGetValue(key, out var other) || other != LocalRel[key])
                {
                    LocalRel.Remove(key);
                    changed = true;
                }
            }

            return changed;
        }

        public void ShiftCounter(int delta)
        {
            if (delta == 0)
            {
                return;
            }

            if (CounterValue is { } cv)
            {
                CounterValue = cv + delta;
            }

            var nextSlots = new Dictionary<int, SemanticExpression?>(Slots.Count);
            foreach (var (k, v) in Slots)
            {
                var shifted = k - delta;
                if (shifted is >= -32 and <= 16)
                {
                    nextSlots[shifted] = v;
                }
            }

            Slots.Clear();
            foreach (var (k, v) in nextSlots)
            {
                Slots[k] = v;
            }

            var nextLocals = new Dictionary<int, int>(LocalRel.Count);
            foreach (var (k, v) in LocalRel)
            {
                nextLocals[k] = v - delta;
            }

            LocalRel.Clear();
            foreach (var (k, v) in nextLocals)
            {
                LocalRel[k] = v;
            }
        }
    }

    private static bool SolveActiveExceptionStack(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        FrameSlot slot,
        int stride,
        long stackSpanBytes,
        int counterLocal,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<FrameSlot, FrameSlot> pointerTable,
        Dictionary<SemanticStatement, (SemanticExpression Value, SemanticStatement? Replacement)> pushValues,
        List<(int BlockId, SemanticExpression.RuntimeIntrinsic Load)> loadsOnSlot,
        out Dictionary<SemanticExpression, SemanticExpression> resolvedLoads,
        out Dictionary<int, int> constantBranches)
    {
        resolvedLoads = new Dictionary<SemanticExpression, SemanticExpression>(ReferenceEqualityComparer.Instance);
        constantBranches = [];
        var branchOutcomes = new Dictionary<int, int>();
        var entryStates = new Dictionary<int, ActiveStackState>();
        var entry = new ActiveStackState { CounterValue = 0 };
        entry.LocalRel[counterLocal] = 0;
        entryStates[method.EntryBlockId] = entry;

        var worklist = new Queue<int>();
        var queued = new HashSet<int> { method.EntryBlockId };
        worklist.Enqueue(method.EntryBlockId);

        var loadResults = new Dictionary<SemanticExpression, (bool Conflict, SemanticExpression? Value)>(ReferenceEqualityComparer.Instance);
        var iterations = 0;
        var limit = Math.Max(256, method.Blocks.Count * 16);

        while (worklist.Count > 0 && iterations++ < limit)
        {
            var blockId = worklist.Dequeue();
            queued.Remove(blockId);
            if (!blocks.TryGetValue(blockId, out var block))
            {
                continue;
            }

            var state = entryStates[blockId].Clone();
            state.LocalRel[counterLocal] = 0;
            var blockLoadConsts = new Dictionary<SemanticExpression, long>(ReferenceEqualityComparer.Instance);
            var blockLocalStackConsts = new Dictionary<int, long>();

            foreach (var statement in block.Statements)
            {
                // 异常边可能在语句执行过程中触发：将当前状态传播给异常后继。
                if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
                {
                    foreach (var exc in block.ExceptionSuccessors)
                    {
                        Propagate(exc, state);
                    }
                }

                // 先求值语句里的读（包括变址栈顶读与常量折叠的下标 0 读）。
                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load)
                    {
                        if (TryIndexedFrameLoad(load, definitions, out var loadSlot, out var loadStride, out var loadIndex, pointerTable)
                            && loadSlot == slot
                            && loadStride == stride)
                        {
                            var relOpt = TryEvalRelative(loadIndex, state, out var rel) ? rel : (int?)null;
                            RecordLoad(load, relOpt);
                            if (relOpt is { } rIdx
                                && state.Slots.TryGetValue(rIdx, out var heldVal)
                                && heldVal is not null
                                && SemanticConstants.TryInt64(heldVal, out var heldConst))
                            {
                                blockLoadConsts[load] = heldConst;
                            }
                        }
                        else if (TryDirectFrameLoad(load, definitions, out var directLoadSlot, pointerTable)
                            && directLoadSlot == slot)
                        {
                            var relOpt = state.CounterValue is { } cv ? -cv : (int?)null;
                            RecordLoad(load, relOpt);
                            if (relOpt is { } rDir
                                && state.Slots.TryGetValue(rDir, out var heldDir)
                                && heldDir is not null
                                && SemanticConstants.TryInt64(heldDir, out var heldDirConst))
                            {
                                blockLoadConsts[load] = heldDirConst;
                            }
                        }
                    }
                }

                // 再应用语句对栈或计数器的更新。
                if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
                    && pushValues.TryGetValue(store, out var pushed))
                {
                    if (TryIndexedFrameStore(store, definitions, out var storeSlot, out var storeStride, out _, out var storeIndex, pointerTable)
                        && storeSlot == slot
                        && storeStride == stride)
                    {
                        if (TryEvalRelative(storeIndex, state, out var rel))
                        {
                            state.Slots[rel] = pushed.Value;
                        }
                        else
                        {
                            state.Slots.Clear();
                        }
                    }
                    else if (TryDirectFrameStore(store, definitions, out var directSlot, out _, pointerTable)
                        && directSlot == slot)
                    {
                        // 常量折叠的下标 0 压栈：计数已知时精确写入 rel = 0 - CounterValue，否则保守清空。
                        if (state.CounterValue is { } cv)
                        {
                            state.Slots[-cv] = pushed.Value;
                        }
                        else
                        {
                            state.Slots.Clear();
                        }
                    }
                }
                else if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } directStore
                    && TryDirectFrameStore(directStore, definitions, out var otherDirectSlot, out _, pointerTable)
                    && OverlapsStackRange(otherDirectSlot, slot, stackSpanBytes, stride, directStore.AccessWidth))
                {
                    state.Slots.Clear();
                }
                else if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    if (target.Id == counterLocal)
                    {
                        if (TryEvalRelative(value, state, out var delta))
                        {
                            state.ShiftCounter(delta);
                            state.LocalRel[counterLocal] = 0;
                        }
                        else if (SemanticConstants.TryInt64(value, out var constCounter)
                            && constCounter is >= int.MinValue and <= int.MaxValue)
                        {
                            var nextCv = (int)constCounter;
                            if (state.CounterValue is { } prevCv && SafeNumerics.TrySubInt32(nextCv, prevCv, out var shiftDelta))
                            {
                                state.ShiftCounter(shiftDelta);
                            }
                            else
                            {
                                state.Slots.Clear();
                                state.LocalRel.Clear();
                            }

                            state.CounterValue = nextCv;
                            state.LocalRel[counterLocal] = 0;
                        }
                        else
                        {
                            state.Slots.Clear();
                            state.LocalRel.Clear();
                            state.CounterValue = null;
                            state.LocalRel[counterLocal] = 0;
                        }
                    }
                    else
                    {
                        if (TryEvalRelative(value, state, out var rel))
                        {
                            state.LocalRel[target.Id] = rel;
                        }
                        else
                        {
                            state.LocalRel.Remove(target.Id);
                        }

                        if (TryEvalStackExactInt64(value, state, blockLoadConsts, blockLocalStackConsts, out var exactLocalConst, out var fromStack)
                            && fromStack)
                        {
                            blockLocalStackConsts[target.Id] = exactLocalConst;
                        }
                        else
                        {
                            blockLocalStackConsts.Remove(target.Id);
                        }
                    }
                }

                void RecordLoad(SemanticExpression loadExpr, int? rel)
                {
                    SemanticExpression? found = null;
                    if (rel is { } r && state.Slots.TryGetValue(r, out var held) && held is not null)
                    {
                        found = held;
                    }

                    if (!loadResults.TryGetValue(loadExpr, out var previous))
                    {
                        loadResults[loadExpr] = (found is null, found);
                    }
                    else if (found is null || previous.Conflict || previous.Value is null || !SemanticDefinitions.StructurallyEqual(previous.Value, found))
                    {
                        loadResults[loadExpr] = (true, null);
                    }
                }
            }

            if (block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch condBranch
                && TryEvaluateStackCondition(condBranch.Condition, state, blockLoadConsts, blockLocalStackConsts, out var condTaken))
            {
                var bit = condTaken ? 1 : 2;
                branchOutcomes[blockId] = branchOutcomes.GetValueOrDefault(blockId) | bit;
                Propagate(condTaken ? condBranch.TrueBlock : condBranch.FalseBlock, state);
            }
            else
            {
                if (block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch)
                {
                    branchOutcomes[blockId] = 3;
                }

                foreach (var succ in SemanticReachability.StatementSuccessors(block))
                {
                    Propagate(succ, state);
                }
            }
        }

        if (iterations >= limit)
        {
            return false;
        }

        foreach (var (loadBlockId, load) in loadsOnSlot)
        {
            if (entryStates.ContainsKey(loadBlockId)
                && loadResults.TryGetValue(load, out var result)
                && !result.Conflict
                && result.Value is not null)
            {
                resolvedLoads[load] = result.Value;
            }
        }

        // 仅当块自身从未到达（!entryStates.ContainsKey）时才算死分支；任何可达块上的读栈必须实际求值且无冲突：
        var allReachableLoadsResolved = loadsOnSlot.All(item =>
            !entryStates.ContainsKey(item.BlockId)
            || (loadResults.TryGetValue(item.Load, out var res) && !res.Conflict && res.Value is not null));
        if (allReachableLoadsResolved && resolvedLoads.Count > 0)
        {
            foreach (var (bId, mask) in branchOutcomes)
            {
                if (mask is 1 or 2
                    && blocks.TryGetValue(bId, out var b)
                    && b.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch cb)
                {
                    constantBranches[bId] = mask == 1 ? cb.TrueBlock : cb.FalseBlock;
                }
            }
        }

        return allReachableLoadsResolved && resolvedLoads.Count > 0;

        void Propagate(int targetBlock, ActiveStackState outgoing)
        {
            if (!entryStates.TryGetValue(targetBlock, out var existing))
            {
                entryStates[targetBlock] = outgoing.Clone();
                if (queued.Add(targetBlock))
                {
                    worklist.Enqueue(targetBlock);
                }
            }
            else if (existing.MergeFrom(outgoing) && queued.Add(targetBlock))
            {
                worklist.Enqueue(targetBlock);
            }
        }
    }


    private static bool TryEvaluateStackCondition(
        SemanticExpression condition,
        ActiveStackState state,
        IReadOnlyDictionary<SemanticExpression, long> blockLoadConsts,
        IReadOnlyDictionary<int, long> blockLocalStackConsts,
        out bool result)
    {
        result = false;
        var current = StripIndexCast(condition);
        if (current is SemanticExpression.Unary { Operator: "!" or "not", Operand: var inner })
        {
            if (TryEvaluateStackCondition(inner, state, blockLoadConsts, blockLocalStackConsts, out var innerRes))
            {
                result = !innerRes;
                return true;
            }

            return false;
        }

        if (current is not SemanticExpression.Binary { Operator: var op, Left: var left, Right: var right }
            || op is not ("==" or "!=" or "<" or "<=" or ">" or ">="))
        {
            return false;
        }

        if (!TryEvalStackExactInt64(left, state, blockLoadConsts, blockLocalStackConsts, out var lVal, out var lStack)
            || !TryEvalStackExactInt64(right, state, blockLoadConsts, blockLocalStackConsts, out var rVal, out var rStack)
            || (!lStack && !rStack))
        {
            return false;
        }

        result = op switch
        {
            "==" => lVal == rVal,
            "!=" => lVal != rVal,
            "<" => lVal < rVal,
            "<=" => lVal <= rVal,
            ">" => lVal > rVal,
            ">=" => lVal >= rVal,
            _ => false
        };
        return true;
    }

    private static bool TryEvalStackExactInt64(
        SemanticExpression expression,
        ActiveStackState state,
        IReadOnlyDictionary<SemanticExpression, long> blockLoadConsts,
        IReadOnlyDictionary<int, long> blockLocalStackConsts,
        out long value,
        out bool usesStackOrCounter,
        int depth = 0)
    {
        value = 0;
        usesStackOrCounter = false;
        if (depth >= 16)
        {
            return false;
        }

        if (blockLoadConsts.TryGetValue(expression, out value))
        {
            usesStackOrCounter = true;
            return true;
        }

        var current = StripIndexCast(expression);
        if (blockLoadConsts.TryGetValue(current, out value))
        {
            usesStackOrCounter = true;
            return true;
        }

        if (SemanticConstants.TryInt64(current, out value))
        {
            return true;
        }

        if (current is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 })
        {
            value = 0;
            return true;
        }

        if (current is SemanticExpression.Local local)
        {
            if (blockLocalStackConsts.TryGetValue(local.Id, out value))
            {
                usesStackOrCounter = true;
                return true;
            }

            if (state.CounterValue is { } cv && state.LocalRel.TryGetValue(local.Id, out var rel))
            {
                value = (long)cv + rel;
                usesStackOrCounter = true;
                return true;
            }

            return false;
        }

        if (current is SemanticExpression.Binary { Operator: ("+" or "add" or "-" or "sub") and var op, Left: var l, Right: var r }
            && TryEvalStackExactInt64(l, state, blockLoadConsts, blockLocalStackConsts, out var lv, out var ls, depth + 1)
            && TryEvalStackExactInt64(r, state, blockLoadConsts, blockLocalStackConsts, out var rv, out var rs, depth + 1))
        {
            value = op is "-" or "sub" ? unchecked(lv - rv) : unchecked(lv + rv);
            usesStackOrCounter = ls || rs;
            return true;
        }

        return false;
    }

    private static bool TryEvalRelative(SemanticExpression expression, ActiveStackState state, out int rel, int depth = 0)
    {
        rel = 0;
        if (depth >= 32)
        {
            return false;
        }

        var current = StripIndexCast(expression);
        switch (current)
        {
            case SemanticExpression.Local local:
                return state.LocalRel.TryGetValue(local.Id, out rel);
            case SemanticExpression.Constant when state.CounterValue is { } cv
                && SemanticConstants.TryInt64(current, out var constVal)
                && constVal is >= int.MinValue and <= int.MaxValue
                && SafeNumerics.TrySubInt32((int)constVal, cv, out rel):
                return true;
            case SemanticExpression.RuntimeIntrinsic { Name: "Default" } when state.CounterValue is { } cv
                && SafeNumerics.TrySubInt32(0, cv, out rel):
                return true;
            case SemanticExpression.Binary { Operator: "+" or "add", Left: var left, Right: var right }:
                if (TryEvalRelative(left, state, out var leftRel, depth + 1)
                    && SemanticConstants.TryInt64(right, out var rightConst)
                    && rightConst is >= int.MinValue and <= int.MaxValue
                    && SafeNumerics.TryAddInt32(leftRel, (int)rightConst, out rel))
                {
                    return true;
                }

                if (TryEvalRelative(right, state, out var rightRel, depth + 1)
                    && SemanticConstants.TryInt64(left, out var leftConst)
                    && leftConst is >= int.MinValue and <= int.MaxValue
                    && SafeNumerics.TryAddInt32(rightRel, (int)leftConst, out rel))
                {
                    return true;
                }

                return false;
            case SemanticExpression.Binary { Operator: "-" or "sub", Left: var subLeft, Right: var subRight }
                when TryEvalRelative(subLeft, state, out var subRel, depth + 1)
                    && SemanticConstants.TryInt64(subRight, out var subConst)
                    && subConst is >= int.MinValue and <= int.MaxValue
                    && SafeNumerics.TrySubInt32(subRel, (int)subConst, out rel):
                return true;
            default:
                return false;
        }
    }
}
