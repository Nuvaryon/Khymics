using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public readonly record struct FullySharedCallerFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 双向完整泛型共享（Full Generic Sharing，Unity 2021.2+ / 6000.4 md39 默认开启）调用方侧 ABI 解包引擎。
/// <para>
/// 与仅针对“调用方本身是 FGS 方法体”的 <see cref="FullySharedValueFolding"/> 不同，本趟按<strong>每次调用的被调方</strong>是否为 FGS
/// （含直接调用 <c>List&lt;int&gt;.Add</c> / <c>Dictionary&lt;K,V&gt;.Add</c> / <c>ValueTuple&lt;T1,T2&gt;..ctor</c>、
/// 泛型委托 <c>Func&lt;int,int&gt;.Invoke</c> / <c>Action&lt;T&gt;.Invoke</c>、以及 <c>MethodInfo*</c> 间接调用）自动完成两类解包：
/// <list type="number">
/// <item><b>FGS 值参数栈槽解包</b>：被调方原生 ABI 将开放 <c>T</c>（或随 <c>T</c> 变值类型）形参按 <c>void*</c> 指针接收；
/// 调用方将具体值类型/基元/枚举实参先存入临时栈槽 <c>sp + off</c> 再传指针。本趟回溯该栈槽的最近覆盖写，
/// 将指针实参解包为原值（含 1–8B / 9–16B 打包结构体经 <see cref="IntegerAggregateArgumentPacking"/> 还原 <c>new T(...)</c>），
/// 并在确认该临时槽后续无任何读/逃逸时安全删除死写。</item>
/// <item><b>FGS 隐藏返回缓冲（<c>il2cppRetVal</c>）解包</b>：被调方将标量/枚举/引用/单槽值类型返回值写入调用方传入的
/// <c>StructureReturn = sp + retOff</c>，调用方紧接着经 <c>load.unknown(sp, retOff)</c> 读回。
/// 本趟在严格支配且无重叠写/逃逸的前提下，将调用直接写成 <c>retLocal = Call(...)</c>（清空 <c>StructureReturn</c>）
/// 并把所有受支配的 <c>load.unknown(sp, retOff)</c> 替换为 <c>retLocal</c>。</item>
/// </list>
/// </para>
/// </summary>
public static class FullySharedCallerFolding
{
    public static FullySharedCallerFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (!HasCandidateCalls(method))
        {
            return new FullySharedCallerFoldingResult(method, 0);
        }

        var folded = 0;
        var current = method;

        // 先解包 FGS 值参数栈槽（可能释放原本被传址占用的临时槽），再解包 FGS 隐藏返回缓冲。
        current = UnwrapPointerValueArguments(current, lookup, ref folded);
        current = UnwrapSharedReturnBuffers(current, lookup, ref folded);

        return folded == 0
            ? new FullySharedCallerFoldingResult(method, 0)
            : new FullySharedCallerFoldingResult(current, folded);
    }

    private static bool HasCandidateCalls(SemanticMethod method)
    {
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                foreach (var node in SemanticExpressionWalk.All(stmt))
                {
                    if (node is SemanticExpression.Call call
                        && (call.IsFullySharedCallee
                            || call.SharedGenericPointerParamMask != 0
                            || (call.StructureReturn is not null && IsScalarOrRefType(call.Type))))
                    {
                        return true;
                    }
                }
            }
        }

        return false;
    }

    private static SemanticMethod UnwrapPointerValueArguments(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        ref int folded)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var preds = BuildPredecessors(method);
        var blockMap = new Dictionary<int, List<SemanticStatement>>();
        var deadStoreCandidates = new List<(int StoreBlock, int StoreIndex, int CallBlock, int CallIndex, SemanticExpression Root, long Offset, int Size)>();
        var changed = false;

        foreach (var block in method.Blocks)
        {
            var blockDefs = new Dictionary<int, SemanticExpression>();
            for (var stmtIndex = 0; stmtIndex < block.Statements.Length; stmtIndex++)
            {
                var stmt = block.Statements[stmtIndex];
                if (TryExtractCall(stmt, out var call)
                    && call.SharedGenericPointerParamMask != 0
                    && !call.ParameterTypes.IsDefaultOrEmpty)
                {
                    var args = call.Arguments;
                    var mask = call.SharedGenericPointerParamMask;
                    var callChanged = false;
                    for (var i = 0; i < args.Length && i < call.ParameterTypes.Length && i < 64; i++)
                    {
                        if ((mask & (1UL << i)) == 0)
                        {
                            continue;
                        }

                        var paramType = call.ParameterTypes[i];
                        if (!TryUnwrappableValueType(paramType, lookup, method.Method.DeclaringType, out var expectedSize))
                        {
                            continue;
                        }

                        if (!TryFlattenFrameSlot(args[i], definitions, blockDefs, out var root, out var argOff))
                        {
                            continue;
                        }

                        if (expectedSize is > 8 and <= 16
                            && paramType is TypeConstraint.ManagedValue wideManaged
                            && lookup is not null)
                        {
                            if (TryFindPrecedingTwoWordSlotStores(
                                    blocks,
                                    preds,
                                    block.Id,
                                    stmtIndex,
                                    root,
                                    argOff,
                                    expectedSize,
                                    definitions,
                                    out var lowBlock,
                                    out var lowIdx,
                                    out var lowVal,
                                    out var lowWidth,
                                    out var highBlock,
                                    out var highIdx,
                                    out var highVal,
                                    out var highWidth)
                                && IntegerAggregateArgumentPacking.TryPack(
                                    wideManaged,
                                    expectedSize,
                                    lowVal,
                                    highVal,
                                    lookup,
                                    call.Evidence) is { } packedWide)
                            {
                                args = args.SetItem(i, packedWide);
                                mask &= ~(1UL << i);
                                callChanged = true;
                                deadStoreCandidates.Add((lowBlock, lowIdx, block.Id, stmtIndex, root, argOff, lowWidth));
                                if (highBlock != lowBlock || highIdx != lowIdx)
                                {
                                    deadStoreCandidates.Add((highBlock, highIdx, block.Id, stmtIndex, root, argOff + 8, highWidth));
                                }
                            }

                            continue;
                        }

                        if (!TryFindPrecedingSlotStore(
                                blocks,
                                preds,
                                block.Id,
                                stmtIndex,
                                root,
                                argOff,
                                expectedSize,
                                definitions,
                                out var storeBlockId,
                                out var storeIndex,
                                out var storedValue,
                                out var storeWidth))
                        {
                            continue;
                        }

                        var materialized = MaterializeValue(
                            storedValue,
                            storeWidth,
                            paramType,
                            expectedSize,
                            lookup,
                            call.Evidence);
                        if (materialized is null)
                        {
                            continue;
                        }

                        args = args.SetItem(i, materialized);
                        mask &= ~(1UL << i);
                        callChanged = true;
                        deadStoreCandidates.Add((storeBlockId, storeIndex, block.Id, stmtIndex, root, argOff, Math.Max(expectedSize, storeWidth)));
                    }

                    if (callChanged)
                    {
                        var updatedCall = call with
                        {
                            Arguments = args,
                            SharedGenericPointerParamMask = mask
                        };
                        var list = GetMutableStatements(blockMap, block);
                        list[stmtIndex] = ReplaceCallInStatement(stmt, updatedCall);
                        changed = true;
                        folded++;
                    }
                }

                UpdateBlockDefs(blockDefs, stmt);
            }
        }

        if (!changed)
        {
            return method;
        }

        // 先构造已解包调用后的视图，再判断临时栈槽的 store 在调用后是否死写（避免把刚才已经替换掉的调用实参算成槽读取）。
        var updatedMethod = ApplyBlockEdits(method, blockMap);
        if (deadStoreCandidates.Count == 0)
        {
            return updatedMethod;
        }

        var updatedBlocks = updatedMethod.Blocks.ToDictionary(b => b.Id);
        var updatedDefs = SemanticDefinitions.Collect(updatedMethod);
        var toDelete = new HashSet<(int BlockId, int StmtIndex)>();
        foreach (var cand in deadStoreCandidates)
        {
            if (IsSlotDeadAfterCall(
                    updatedMethod,
                    updatedBlocks,
                    cand.CallBlock,
                    cand.CallIndex,
                    cand.Root,
                    cand.Offset,
                    cand.Size,
                    updatedDefs))
            {
                toDelete.Add((cand.StoreBlock, cand.StoreIndex));
            }
        }

        if (toDelete.Count == 0)
        {
            return updatedMethod;
        }

        var cleaned = new Dictionary<int, SemanticBlock>();
        foreach (var block in updatedMethod.Blocks)
        {
            if (!toDelete.Any(d => d.BlockId == block.Id))
            {
                continue;
            }

            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var i = 0; i < block.Statements.Length; i++)
            {
                if (!toDelete.Contains((block.Id, i)))
                {
                    builder.Add(block.Statements[i]);
                }
            }

            cleaned[block.Id] = block with { Statements = builder.ToImmutable() };
        }

        return cleaned.Count == 0 ? updatedMethod : SemanticReachability.KeepReachable(updatedMethod, cleaned);
    }

    private static SemanticMethod UnwrapSharedReturnBuffers(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        ref int folded)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var dominators = SemanticDominators.Compute(method);
        var readLocals = CollectReadLocals(method);
        var nextLocalId = NextLocalId(method);

        var blockMap = new Dictionary<int, List<SemanticStatement>>();
        var changed = false;

        foreach (var block in method.Blocks)
        {
            var blockDefs = new Dictionary<int, SemanticExpression>();
            for (var stmtIndex = 0; stmtIndex < block.Statements.Length; stmtIndex++)
            {
                var stmt = blockMap.TryGetValue(block.Id, out var currentList)
                    ? currentList[stmtIndex]
                    : block.Statements[stmtIndex];
                if (!TryExtractReturnBufferCall(stmt, readLocals, out var call, out var existingDeadLocal)
                    || call.StructureReturn is not { } retBuf)
                {
                    UpdateBlockDefs(blockDefs, stmt);
                    continue;
                }

                // 只对 FGS 被调方，或明确非 AAPCS64 sret 的标量/枚举/引用/单槽值类型（≤8B）解包；
                // 大结构体（>8B，按字段读 retOff+4 / retOff+8）继续交给 FrameVariableRecovery / StructureReturnBufferFolding。
                var isFgsReturn = call.IsFullySharedCallee
                    || (call.Method is { } m && FullySharedGenericAbi.IsFullySharedGenericMethod(m))
                    || IsScalarOrRefType(call.Type);
                if (!isFgsReturn
                    || !TryReturnSlotWidth(call.Type, lookup, method.Method.DeclaringType, out var retWidth)
                    || retWidth is < 1 or > 8
                    || !TryFlattenFrameSlot(retBuf, definitions, blockDefs, out var root, out var retOff))
                {
                    UpdateBlockDefs(blockDefs, stmt);
                    continue;
                }

                // 收集受当前调用严格支配、且在 [retOff, retOff + retWidth) 未被覆盖/逃逸之前出现的全部精确 load.unknown。
                if (!TryCollectDominatedReturnLoads(
                        method,
                        blocks,
                        blockMap,
                        dominators,
                        block.Id,
                        stmtIndex,
                        root,
                        retOff,
                        retWidth,
                        IsScalarOrRefType(call.Type),
                        definitions,
                        out var matchedLoads))
                {
                    UpdateBlockDefs(blockDefs, stmt);
                    continue;
                }

                var retLocal = existingDeadLocal is not null
                    ? existingDeadLocal with { Type = call.Type }
                    : new SemanticExpression.Local(nextLocalId++, null, call.Type, call.Evidence);
                var cleanedCall = call with { StructureReturn = null };
                var callBlockList = GetMutableStatements(blockMap, block);
                callBlockList[stmtIndex] = new SemanticStatement.Assign(retLocal, cleanedCall, stmt.Evidence);

                // 按 (BlockId, StmtIndex) 替换对应语句内的精确 load.unknown 表达式为 retLocal。
                var byStmt = matchedLoads.GroupBy(item => (item.BlockId, item.StmtIndex));
                foreach (var group in byStmt)
                {
                    var targetBlock = blocks[group.Key.BlockId];
                    var targetList = GetMutableStatements(blockMap, targetBlock);
                    var targets = group.Select(g => g.Load).ToHashSet(ReferenceEqualityComparer.Instance);
                    targetList[group.Key.StmtIndex] = SemanticExpressionRewrite.Statement(
                        targetList[group.Key.StmtIndex],
                        expr => targets.Contains(expr) ? retLocal : expr);
                }

                changed = true;
                folded++;
                UpdateBlockDefs(blockDefs, callBlockList[stmtIndex]);
            }
        }

        return changed ? ApplyBlockEdits(method, blockMap) : method;
    }

    private static bool TryCollectDominatedReturnLoads(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<SemanticStatement>> edits,
        SemanticDominators dominators,
        int callBlockId,
        int callStmtIndex,
        SemanticExpression root,
        long retOff,
        int retWidth,
        bool isIndivisibleScalarOrRef,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out List<(int BlockId, int StmtIndex, SemanticExpression.RuntimeIntrinsic Load)> loads)
    {
        loads = [];
        var endOff = retOff + retWidth;
        var visited = new HashSet<int>();
        var queue = new Queue<(int BlockId, int StartIndex)>();
        queue.Enqueue((callBlockId, callStmtIndex + 1));

        while (queue.Count > 0)
        {
            var (bid, startIdx) = queue.Dequeue();
            if (startIdx == 0 && !visited.Add(bid))
            {
                continue;
            }

            if (!blocks.TryGetValue(bid, out var block))
            {
                continue;
            }

            var stmts = edits.TryGetValue(bid, out var edited) ? (IReadOnlyList<SemanticStatement>)edited : block.Statements;
            var blockDefs = new Dictionary<int, SemanticExpression>();
            for (var pre = 0; pre < startIdx && pre < stmts.Count; pre++)
            {
                UpdateBlockDefs(blockDefs, stmts[pre]);
            }

            var killed = false;
            for (var i = startIdx; i < stmts.Count; i++)
            {
                var s = stmts[i];

                // 先检查语句内部是否读到了该槽（包括精确读、不对齐/部分重叠读，以及把该槽地址交给其他调用）。
                foreach (var node in SemanticExpressionWalk.All(s))
                {
                    if (node is SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments.Length: >= 1 } intrinsic
                        && name.StartsWith("load.", StringComparison.Ordinal))
                    {
                        if (TryLoadFrameRange(intrinsic, definitions, blockDefs, out var lRoot, out var lOff, out var lWidth)
                            && FrameAddresses.SameRoot(lRoot, root)
                            && RangesOverlap(lOff, lOff + lWidth, retOff, endOff))
                        {
                            if (name == "load.unknown" && lOff == retOff && (intrinsic.AccessWidth == 0 || lWidth == retWidth))
                            {
                                loads.Add((bid, i, intrinsic));
                            }
                            else
                            {
                                // 部分字段读或 compound 宽读：交给 FrameVariableRecovery 处理整颗结构体，不硬拆。
                                return false;
                            }
                        }

                        continue;
                    }

                    // 任何逃逸到调用/内建的该区间地址均中止，避免丢掉真实的 sret/byref 语义。
                    if (node is SemanticExpression.Call nestedCall)
                    {
                        if (nestedCall.StructureReturn is { } nestedSret
                            && TryFlattenFrameSlot(nestedSret, definitions, blockDefs, out var srRoot, out var srOff)
                            && FrameAddresses.SameRoot(srRoot, root)
                            && RangesOverlap(srOff, srOff + 8, retOff, endOff))
                        {
                            // 下一次调用复用同一个栈槽作为 sret，视为覆盖终止。
                            killed = true;
                            break;
                        }

                        foreach (var arg in nestedCall.Arguments)
                        {
                            if (TryFlattenFrameSlot(arg, definitions, blockDefs, out var aRoot, out var aOff)
                                && FrameAddresses.SameRoot(aRoot, root)
                                && RangesOverlap(aOff, aOff + 8, retOff, endOff))
                            {
                                return false;
                            }
                        }
                    }
                    else if (node is SemanticExpression.RuntimeIntrinsic { Name: var cName } callInt
                        && cName.StartsWith("call.", StringComparison.Ordinal))
                    {
                        foreach (var arg in callInt.Arguments)
                        {
                            if (TryFlattenFrameSlot(arg, definitions, blockDefs, out var aRoot, out var aOff)
                                && FrameAddresses.SameRoot(aRoot, root)
                                && RangesOverlap(aOff, aOff + 8, retOff, endOff))
                            {
                                return false;
                            }
                        }
                    }
                }

                if (killed)
                {
                    break;
                }

                // 若当前语句覆盖了 [retOff, endOff)，沿本路停止传播；
                // 对于不可分割的标量/托管引用（如 8B String* 槽被后续 box(int) 的 4B 写复用），任意重叠写均彻底破坏旧值，直接视为覆盖终止；
                // 仅多字段值类型部分覆盖时保守中止（交由 FrameVariableRecovery 处理部分字段更新）。
                if (s is SemanticStatement.StoreIntrinsic store)
                {
                    if (TryStoreFrameRange(store, definitions, blockDefs, out var sRoot, out var sOff, out var sWidth, out _)
                        && FrameAddresses.SameRoot(sRoot, root)
                        && RangesOverlap(sOff, sOff + sWidth, retOff, endOff))
                    {
                        if (isIndivisibleScalarOrRef || (sOff <= retOff && sOff + sWidth >= endOff))
                        {
                            killed = true;
                            break;
                        }

                        return false;
                    }
                }

                UpdateBlockDefs(blockDefs, s);
            }

            if (killed)
            {
                continue;
            }

            foreach (var succ in SuccessorsOf(block, stmts))
            {
                if (!dominators.Dominates(callBlockId, succ))
                {
                    // 离开支配区前槽仍未覆盖：若任意非支配块读了该槽，不能清空 StructureReturn。
                    if (AnyNonDominatedBlockReadsSlot(method, blocks, edits, dominators, callBlockId, root, retOff, endOff, definitions))
                    {
                        return false;
                    }

                    continue;
                }

                if (!visited.Contains(succ))
                {
                    queue.Enqueue((succ, 0));
                }
            }
        }

        return loads.Count > 0;
    }

    private static bool AnyNonDominatedBlockReadsSlot(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<SemanticStatement>> edits,
        SemanticDominators dominators,
        int callBlockId,
        SemanticExpression root,
        long retOff,
        long endOff,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        foreach (var block in method.Blocks)
        {
            if (dominators.Dominates(callBlockId, block.Id))
            {
                continue;
            }

            var stmts = edits.TryGetValue(block.Id, out var edited) ? (IReadOnlyList<SemanticStatement>)edited : block.Statements;
            var blockDefs = new Dictionary<int, SemanticExpression>();
            foreach (var stmt in stmts)
            {
                foreach (var node in SemanticExpressionWalk.All(stmt))
                {
                    if (node is SemanticExpression.RuntimeIntrinsic { Name: var name } load
                        && name.StartsWith("load.", StringComparison.Ordinal)
                        && TryLoadFrameRange(load, definitions, blockDefs, out var lRoot, out var lOff, out var lWidth)
                        && FrameAddresses.SameRoot(lRoot, root)
                        && RangesOverlap(lOff, lOff + lWidth, retOff, endOff))
                    {
                        return true;
                    }
                }

                UpdateBlockDefs(blockDefs, stmt);
            }
        }

        return false;
    }

    private static bool TryFindPrecedingSlotStore(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> preds,
        int callBlockId,
        int callStmtIndex,
        SemanticExpression root,
        long argOff,
        int expectedSize,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int storeBlockId,
        out int storeIndex,
        out SemanticExpression storedValue,
        out int storeWidth)
    {
        storeBlockId = -1;
        storeIndex = -1;
        storedValue = null!;
        storeWidth = 0;

        var endOff = argOff + expectedSize;
        var currentBlockId = callBlockId;
        var startIdx = callStmtIndex - 1;
        var visited = new HashSet<int>();
        var overwrittenLocals = new HashSet<int>();

        for (var hops = 0; hops < 4; hops++)
        {
            if (!blocks.TryGetValue(currentBlockId, out var block))
            {
                return false;
            }

            // 预建当前块内每个语句之前的 blockDefs 快照（仅需到 startIdx）。
            var blockDefsAt = new Dictionary<int, SemanticExpression>[Math.Max(0, startIdx + 1)];
            var runningDefs = new Dictionary<int, SemanticExpression>();
            for (var k = 0; k <= startIdx && k < block.Statements.Length; k++)
            {
                blockDefsAt[k] = new Dictionary<int, SemanticExpression>(runningDefs);
                UpdateBlockDefs(runningDefs, block.Statements[k]);
            }

            for (var i = startIdx; i >= 0; i--)
            {
                var s = block.Statements[i];
                if (s is SemanticStatement.StoreIntrinsic store)
                {
                    if (!TryStoreFrameRange(store, definitions, blockDefsAt[i], out var sRoot, out var sOff, out var sWidth, out var sVal))
                    {
                        // 未知地址写：可能别名同一栈槽，保守中止。
                        return false;
                    }

                    if (FrameAddresses.SameRoot(sRoot, root) && RangesOverlap(sOff, sOff + sWidth, argOff, endOff))
                    {
                        if (sVal is null || sOff != argOff || (sWidth < expectedSize && !(sVal is SemanticExpression.Constant && SemanticConstants.TryInt64(sVal, out var z) && z == 0)))
                        {
                            return false;
                        }

                        // 被存的值若依赖了在 store 和 call 之间被改写的局部，不可直接挪到 call 处求值。
                        if (ReferencesAnyLocal(sVal, overwrittenLocals))
                        {
                            return false;
                        }

                        storeBlockId = currentBlockId;
                        storeIndex = i;
                        storedValue = sVal;
                        storeWidth = sWidth;
                        return true;
                    }

                    continue;
                }

                if (s is SemanticStatement.MemoryFence or SemanticStatement.Throw)
                {
                    return false;
                }

                // 跨过普通纯赋值或元数据初始化；遇到其他托管/未知调用则中止（可能修改槽或有副作用顺序问题）。
                if (ContainsPotentialClobberCall(s))
                {
                    return false;
                }

                if (s is SemanticStatement.Assign { Target: SemanticExpression.Local assignedLocal })
                {
                    overwrittenLocals.Add(assignedLocal.Id);
                }
            }

            if (!preds.TryGetValue(currentBlockId, out var blockPreds)
                || blockPreds.Count != 1
                || !visited.Add(blockPreds[0]))
            {
                return false;
            }

            currentBlockId = blockPreds[0];
            startIdx = blocks[currentBlockId].Statements.Length - 1;
        }

        return false;
    }

    /// <summary>
    /// 面向 9–16 字节托管值类型（如 <c>Vector3Int</c>、<c>Vector3</c>、<c>Quaternion</c>、<c>Color</c>、<c>Nullable&lt;long&gt;</c>）的
    /// FGS 栈槽双字覆盖写采集：回溯覆盖 <c>[argOff, argOff + 8)</c> 与 <c>[argOff + 8, argOff + expectedSize)</c> 的
    /// 一对 <c>store.unknown</c>（或一条 16B <c>store.compound</c>），交由 <see cref="IntegerAggregateArgumentPacking.TryPack"/> 重建值构造。
    /// </summary>
    private static bool TryFindPrecedingTwoWordSlotStores(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> preds,
        int callBlockId,
        int callStmtIndex,
        SemanticExpression root,
        long argOff,
        int expectedSize,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int lowBlockId,
        out int lowIndex,
        out SemanticExpression lowVal,
        out int lowWidth,
        out int highBlockId,
        out int highIndex,
        out SemanticExpression highVal,
        out int highWidth)
    {
        lowBlockId = -1;
        lowIndex = -1;
        lowVal = null!;
        lowWidth = 0;
        highBlockId = -1;
        highIndex = -1;
        highVal = null!;
        highWidth = 0;

        var endOff = argOff + expectedSize;
        var highNeed = expectedSize - 8;
        var currentBlockId = callBlockId;
        var startIdx = callStmtIndex - 1;
        var visited = new HashSet<int>();
        var overwrittenLocals = new HashSet<int>();

        for (var hops = 0; hops < 4; hops++)
        {
            if (!blocks.TryGetValue(currentBlockId, out var block))
            {
                return false;
            }

            var blockDefsAt = new Dictionary<int, SemanticExpression>[Math.Max(0, startIdx + 1)];
            var runningDefs = new Dictionary<int, SemanticExpression>();
            for (var k = 0; k <= startIdx && k < block.Statements.Length; k++)
            {
                blockDefsAt[k] = new Dictionary<int, SemanticExpression>(runningDefs);
                UpdateBlockDefs(runningDefs, block.Statements[k]);
            }

            for (var i = startIdx; i >= 0; i--)
            {
                var s = block.Statements[i];
                if (s is SemanticStatement.StoreIntrinsic store)
                {
                    // 优先支持单条 16B store.compound(lo, hi, base, off)
                    if (store.Name == "store.compound"
                        && store.Arguments.Length is 3 or 4
                        && TryCompoundPairStoreRange(store, definitions, blockDefsAt[i], out var cRoot, out var cOff, out var cLo, out var cHi))
                    {
                        if (FrameAddresses.SameRoot(cRoot, root) && RangesOverlap(cOff, cOff + 16, argOff, endOff))
                        {
                            if (cOff != argOff || ReferencesAnyLocal(cLo, overwrittenLocals) || ReferencesAnyLocal(cHi, overwrittenLocals))
                            {
                                return false;
                            }

                            if (lowBlockId < 0)
                            {
                                lowBlockId = currentBlockId;
                                lowIndex = i;
                                lowVal = cLo;
                                lowWidth = 8;
                            }

                            if (highBlockId < 0)
                            {
                                highBlockId = currentBlockId;
                                highIndex = i;
                                highVal = cHi;
                                highWidth = 8;
                            }

                            return true;
                        }

                        continue;
                    }

                    if (!TryStoreFrameRange(store, definitions, blockDefsAt[i], out var sRoot, out var sOff, out var sWidth, out var sVal))
                    {
                        return false;
                    }

                    if (FrameAddresses.SameRoot(sRoot, root) && RangesOverlap(sOff, sOff + sWidth, argOff, endOff))
                    {
                        if (sVal is null || ReferencesAnyLocal(sVal, overwrittenLocals))
                        {
                            return false;
                        }

                        if (sOff == argOff && sWidth == 8 && lowBlockId < 0)
                        {
                            lowBlockId = currentBlockId;
                            lowIndex = i;
                            lowVal = sVal;
                            lowWidth = sWidth;
                        }
                        else if (sOff == argOff + 8 && sWidth >= highNeed && highBlockId < 0)
                        {
                            highBlockId = currentBlockId;
                            highIndex = i;
                            highVal = sVal;
                            highWidth = sWidth;
                        }
                        else if (!(sOff == argOff && lowBlockId >= 0) && !(sOff == argOff + 8 && highBlockId >= 0))
                        {
                            // 部分/交错重叠写，保守中止
                            return false;
                        }

                        if (lowBlockId >= 0 && highBlockId >= 0)
                        {
                            return true;
                        }
                    }

                    continue;
                }

                if (s is SemanticStatement.MemoryFence or SemanticStatement.Throw || ContainsPotentialClobberCall(s))
                {
                    return false;
                }

                if (s is SemanticStatement.Assign { Target: SemanticExpression.Local assignedLocal })
                {
                    overwrittenLocals.Add(assignedLocal.Id);
                }
            }

            if (!preds.TryGetValue(currentBlockId, out var blockPreds)
                || blockPreds.Count != 1
                || !visited.Add(blockPreds[0]))
            {
                return false;
            }

            currentBlockId = blockPreds[0];
            startIdx = blocks[currentBlockId].Statements.Length - 1;
        }

        return false;
    }

    private static bool TryCompoundPairStoreRange(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression> blockDefs,
        out SemanticExpression root,
        out long offset,
        out SemanticExpression lo,
        out SemanticExpression hi)
    {
        root = null!;
        offset = 0;
        lo = null!;
        hi = null!;
        if (store.ValueCount != 2 && store.Arguments.Length != 4)
        {
            return false;
        }

        lo = store.Arguments[0];
        hi = store.Arguments[1];
        if (store.Arguments.Length == 3)
        {
            return TryFlattenFrameSlot(store.Arguments[2], definitions, blockDefs, out root, out offset);
        }

        if (store.Arguments.Length == 4
            && SemanticConstants.TryInt64(store.Arguments[3], out var disp)
            && TryFlattenFrameSlot(store.Arguments[2], definitions, blockDefs, out root, out var baseOff))
        {
            offset = baseOff + disp;
            return true;
        }

        return false;
    }

    private static bool IsSlotDeadAfterCall(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int callBlockId,
        int callStmtIndex,
        SemanticExpression root,
        long slotOff,
        int slotSize,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var endOff = slotOff + slotSize;
        var visited = new HashSet<int>();
        var queue = new Queue<(int BlockId, int StartIndex)>();
        queue.Enqueue((callBlockId, callStmtIndex + 1));

        while (queue.Count > 0)
        {
            var (bid, startIdx) = queue.Dequeue();
            if (startIdx == 0 && !visited.Add(bid))
            {
                continue;
            }

            if (!blocks.TryGetValue(bid, out var block))
            {
                continue;
            }

            var blockDefs = new Dictionary<int, SemanticExpression>();
            for (var pre = 0; pre < startIdx && pre < block.Statements.Length; pre++)
            {
                UpdateBlockDefs(blockDefs, block.Statements[pre]);
            }

            var killed = false;
            for (var i = startIdx; i < block.Statements.Length; i++)
            {
                var s = block.Statements[i];
                foreach (var node in SemanticExpressionWalk.All(s))
                {
                    if (node is SemanticExpression.RuntimeIntrinsic { Name: var name } load
                        && name.StartsWith("load.", StringComparison.Ordinal)
                        && TryLoadFrameRange(load, definitions, blockDefs, out var lRoot, out var lOff, out var lWidth)
                        && FrameAddresses.SameRoot(lRoot, root)
                        && RangesOverlap(lOff, lOff + lWidth, slotOff, endOff))
                    {
                        return false;
                    }

                    if (node is SemanticExpression.Call nextCall)
                    {
                        foreach (var arg in nextCall.Arguments)
                        {
                            if (TryFlattenFrameSlot(arg, definitions, blockDefs, out var aRoot, out var aOff)
                                && FrameAddresses.SameRoot(aRoot, root)
                                && RangesOverlap(aOff, aOff + 8, slotOff, endOff))
                            {
                                return false;
                            }
                        }

                        if (nextCall.StructureReturn is { } sret
                            && TryFlattenFrameSlot(sret, definitions, blockDefs, out var srRoot, out var srOff)
                            && FrameAddresses.SameRoot(srRoot, root)
                            && srOff <= slotOff
                            && srOff + 8 >= endOff)
                        {
                            killed = true;
                        }
                    }
                    else if (node is SemanticExpression.RuntimeIntrinsic { Name: var cName } callInt
                        && cName.StartsWith("call.", StringComparison.Ordinal))
                    {
                        foreach (var arg in callInt.Arguments)
                        {
                            if (TryFlattenFrameSlot(arg, definitions, blockDefs, out var aRoot, out var aOff)
                                && FrameAddresses.SameRoot(aRoot, root)
                                && RangesOverlap(aOff, aOff + 8, slotOff, endOff))
                            {
                                return false;
                            }
                        }
                    }
                }

                if (killed)
                {
                    break;
                }

                if (s is SemanticStatement.StoreIntrinsic store
                    && TryStoreFrameRange(store, definitions, blockDefs, out var sRoot, out var sOff, out var sWidth, out _)
                    && FrameAddresses.SameRoot(sRoot, root)
                    && sOff <= slotOff
                    && sOff + sWidth >= endOff)
                {
                    killed = true;
                    break;
                }

                UpdateBlockDefs(blockDefs, s);
            }

            if (killed)
            {
                continue;
            }

            foreach (var succ in SuccessorsOf(block, block.Statements))
            {
                if (!visited.Contains(succ))
                {
                    queue.Enqueue((succ, 0));
                }
            }
        }

        return true;
    }

    private static SemanticExpression? MaterializeValue(
        SemanticExpression storedValue,
        int storeWidth,
        TypeConstraint paramType,
        int expectedSize,
        IInstanceFieldLookup? lookup,
        EvidenceSet evidence)
    {
        switch (paramType)
        {
            case TypeConstraint.Integer intType:
                if (storedValue is SemanticExpression.Constant c && SemanticConstants.TryInt64(c, out var iv))
                {
                    return intType.Width == 1
                        ? new SemanticExpression.Constant(iv != 0 ? 1L : 0L, intType, storedValue.Evidence)
                        : new SemanticExpression.Constant(iv, intType, storedValue.Evidence);
                }

                return storedValue;

            case TypeConstraint.Enum:
                return storedValue;

            case TypeConstraint.Float { Width: (32 or 64) and var fBits } floatType:
                if (storedValue.Type is TypeConstraint.Float { Width: var existingBits } && existingBits == fBits)
                {
                    return storedValue;
                }

                if (storedValue is SemanticExpression.Constant fc && SemanticConstants.TryInt64(fc, out var rawBits))
                {
                    if (fBits == 32)
                    {
                        var f = BitConverter.Int32BitsToSingle(unchecked((int)rawBits));
                        if (!float.IsNaN(f))
                        {
                            return new SemanticExpression.Constant(f, floatType, storedValue.Evidence);
                        }
                    }
                    else
                    {
                        var d = BitConverter.Int64BitsToDouble(rawBits);
                        if (!double.IsNaN(d))
                        {
                            return new SemanticExpression.Constant(d, floatType, storedValue.Evidence);
                        }
                    }
                }

                var bitConverter = new TypeKey("mscorlib.dll", "System", "BitConverter");
                var convName = fBits == 64 ? "Int64BitsToDouble" : "Int32BitsToSingle";
                var intParam = new TypeConstraint.Integer(fBits, Signedness.Signed, evidence);
                var intVal = storedValue.Type is TypeConstraint.Integer { Width: var vw } && vw == fBits
                    ? storedValue
                    : new SemanticExpression.Unary("truncate", storedValue, intParam, evidence);
                return new SemanticExpression.Call(
                    new MethodKey(bitConverter, convName),
                    convName,
                    null,
                    [intVal],
                    CallDispatch.Direct,
                    floatType,
                    evidence,
                    [intParam]);

            case TypeConstraint.ManagedValue managedValue:
                if (storedValue.Type is TypeConstraint.ManagedValue { Type: var stKey }
                    && TypeKey.SameDefinition(stKey, managedValue.Type))
                {
                    return storedValue;
                }

                if (expectedSize is >= 1 and <= 8 && lookup is not null)
                {
                    if (storedValue is SemanticExpression.Constant zc
                        && SemanticConstants.TryInt64(zc, out var zeroBits)
                        && zeroBits == 0)
                    {
                        return new SemanticExpression.RuntimeIntrinsic("Default", [], managedValue, evidence);
                    }

                    return IntegerAggregateArgumentPacking.TryPackSingleRegister(
                        managedValue,
                        expectedSize,
                        storedValue,
                        lookup,
                        evidence);
                }

                return null;

            default:
                return null;
        }
    }

    private static bool TryUnwrappableValueType(
        TypeConstraint type,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        out int size)
    {
        size = 0;
        if (SharedGenericUseFolding.MayHoldSharedArgument(type))
        {
            return false;
        }

        switch (type)
        {
            case TypeConstraint.Integer { Width: var bits }:
                size = Math.Max(1, bits / 8);
                return size is 1 or 2 or 4 or 8;
            case TypeConstraint.Float { Width: var bits }:
                size = bits / 8;
                return size is 4 or 8;
            case TypeConstraint.Enum { Underlying: { } u }:
                return TryUnwrappableValueType(u, lookup, context, out size);
            case TypeConstraint.Enum:
                size = 4;
                return true;
            case TypeConstraint.ManagedValue { Type: var vt } when lookup?.IsValueType(vt, context) == true:
                if (lookup.UnboxedInstanceSize(vt, context) is >= 1 and <= 16 and var unboxed)
                {
                    size = unboxed;
                    return true;
                }

                return false;
            default:
                return false;
        }
    }

    private static bool TryReturnSlotWidth(
        TypeConstraint type,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        out int width)
    {
        width = 0;
        if (type is TypeConstraint.Unknown or TypeConstraint.Conflict
            || type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } }
            || SharedGenericUseFolding.IsErasedResult(type))
        {
            return false;
        }

        switch (type)
        {
            case TypeConstraint.ManagedReference:
            case TypeConstraint.NativePointer:
            case TypeConstraint.ManagedByRef:
                width = 8;
                return true;
            case TypeConstraint.Integer { Width: var bits }:
                width = Math.Max(1, bits / 8);
                return width is 1 or 2 or 4 or 8;
            case TypeConstraint.Float { Width: var bits }:
                width = bits / 8;
                return width is 4 or 8;
            case TypeConstraint.Enum { Underlying: { } u }:
                return TryReturnSlotWidth(u, lookup, context, out width);
            case TypeConstraint.Enum:
                width = 4;
                return true;
            case TypeConstraint.ManagedValue { Type: var vt }:
                if (lookup?.UnboxedInstanceSize(vt, context) is >= 1 and <= 8 and var unboxed)
                {
                    width = unboxed;
                    return true;
                }

                return false;
            default:
                return false;
        }
    }

    private static bool IsScalarOrRefType(TypeConstraint type) =>
        type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum or TypeConstraint.ManagedReference;

    private static bool TryExtractCall(SemanticStatement stmt, out SemanticExpression.Call call)
    {
        switch (stmt)
        {
            case SemanticStatement.Expression { Value: SemanticExpression.Call c }:
                call = c;
                return true;
            case SemanticStatement.Assign { Value: SemanticExpression.Call c }:
                call = c;
                return true;
            case SemanticStatement.Return { Value: SemanticExpression.Call c }:
                call = c;
                return true;
            default:
                call = null!;
                return false;
        }
    }

    private static bool TryExtractReturnBufferCall(
        SemanticStatement stmt,
        HashSet<int> readLocals,
        out SemanticExpression.Call call,
        out SemanticExpression.Local? deadLocal)
    {
        deadLocal = null;
        switch (stmt)
        {
            case SemanticStatement.Expression { Value: SemanticExpression.Call { StructureReturn: not null } c }:
                call = c;
                return true;
            case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Call { StructureReturn: not null } c }
                when !readLocals.Contains(target.Id):
                call = c;
                deadLocal = target;
                return true;
            default:
                call = null!;
                return false;
        }
    }

    private static SemanticStatement ReplaceCallInStatement(SemanticStatement stmt, SemanticExpression.Call updated) => stmt switch
    {
        SemanticStatement.Expression e => e with { Value = updated },
        SemanticStatement.Assign a => a with { Value = updated },
        SemanticStatement.Return r => r with { Value = updated },
        _ => stmt
    };

    private static bool TryFlattenFrameSlot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression>? blockDefs,
        out SemanticExpression root,
        out long offset)
    {
        if (!FrameAddresses.TryFlatten(expression, definitions, blockDefs, chaseLoads: false, out root, out offset))
        {
            return false;
        }

        return IsFrameRoot(root);
    }

    private static bool IsFrameRoot(SemanticExpression root) => root switch
    {
        SemanticExpression.Local { PreferredName: var name } => name is "sp" or "fp" or "x29"
            || (name is not null && (name.StartsWith("sp#", StringComparison.Ordinal) || name.StartsWith("fp#", StringComparison.Ordinal))),
        SemanticExpression.Unknown { Reason: var reason } =>
            reason.Contains("sp#0", StringComparison.Ordinal) || reason.Contains("x29#0", StringComparison.Ordinal),
        _ => false
    };

    private static bool TryStoreFrameRange(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression>? blockDefs,
        out SemanticExpression root,
        out long offset,
        out int width,
        out SemanticExpression? value)
    {
        root = null!;
        offset = 0;
        width = 0;
        value = null;

        if (store.Name is not ("store.unknown" or "store.compound") || store.Arguments.Length < 2)
        {
            return false;
        }

        SemanticExpression addrExpr;
        long extraOffset = 0;
        if (store.Name == "store.unknown")
        {
            value = store.Arguments[0];
            addrExpr = store.Arguments[1];
            if (store.Arguments.Length >= 3)
            {
                if (!SemanticConstants.TryInt64(store.Arguments[2], out extraOffset))
                {
                    return false;
                }
            }

            width = store.AccessWidth > 0 ? store.AccessWidth : InferExpressionWidth(value);
        }
        else
        {
            // store.compound(v0, v1, base [, off])
            if (store.Arguments.Length < 3)
            {
                return false;
            }

            if (store.Arguments.Length >= 4 && SemanticConstants.TryInt64(store.Arguments[3], out var compoundOff))
            {
                addrExpr = store.Arguments[2];
                extraOffset = compoundOff;
            }
            else if (store.Arguments.Length == 3)
            {
                addrExpr = store.Arguments[2];
            }
            else
            {
                return false;
            }

            width = store.AccessWidth > 0 ? store.AccessWidth : 16;
        }

        if (!TryFlattenFrameSlot(addrExpr, definitions, blockDefs, out root, out var baseOff))
        {
            return false;
        }

        offset = baseOff + extraOffset;
        return width > 0;
    }

    private static bool TryLoadFrameRange(
        SemanticExpression.RuntimeIntrinsic load,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression>? blockDefs,
        out SemanticExpression root,
        out long offset,
        out int width)
    {
        root = null!;
        offset = 0;
        width = 0;

        if (load.Arguments.Length < 1)
        {
            return false;
        }

        long extra = 0;
        if (load.Arguments.Length >= 2)
        {
            if (!SemanticConstants.TryInt64(load.Arguments[1], out extra))
            {
                return false;
            }
        }

        if (!TryFlattenFrameSlot(load.Arguments[0], definitions, blockDefs, out root, out var baseOff))
        {
            return false;
        }

        offset = baseOff + extra;
        width = load.AccessWidth > 0
            ? load.AccessWidth
            : load.Name == "load.compound"
                ? 16
                : InferExpressionWidth(load);
        return width > 0;
    }

    private static int InferExpressionWidth(SemanticExpression expr) => expr.Type switch
    {
        TypeConstraint.Integer { Width: var b } => Math.Max(1, b / 8),
        TypeConstraint.Float { Width: var b } => Math.Max(4, b / 8),
        TypeConstraint.Enum { Underlying: { } u } => u switch
        {
            TypeConstraint.Integer { Width: var eb } => Math.Max(1, eb / 8),
            _ => 4
        },
        TypeConstraint.Enum => 4,
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => 8,
        _ => 8
    };

    private static bool RangesOverlap(long aStart, long aEnd, long bStart, long bEnd) =>
        aStart < bEnd && bStart < aEnd;

    private static bool ContainsPotentialClobberCall(SemanticStatement stmt)
    {
        foreach (var node in SemanticExpressionWalk.All(stmt))
        {
            if (node is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray)
            {
                return true;
            }

            if (node is SemanticExpression.RuntimeIntrinsic { Name: var name, Operation: var op }
                && name.StartsWith("call.", StringComparison.Ordinal)
                && op != RuntimeOperation.MetadataInit)
            {
                return true;
            }
        }

        return false;
    }

    private static bool ReferencesAnyLocal(SemanticExpression expr, HashSet<int> locals)
    {
        if (locals.Count == 0)
        {
            return false;
        }

        foreach (var node in SemanticExpressionWalk.All(expr))
        {
            if (node is SemanticExpression.Local local && locals.Contains(local.Id))
            {
                return true;
            }
        }

        return false;
    }

    private static void UpdateBlockDefs(Dictionary<int, SemanticExpression> blockDefs, SemanticStatement stmt)
    {
        if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
        {
            blockDefs[target.Id] = assign.Value;
        }
    }

    private static IEnumerable<int> SuccessorsOf(SemanticBlock block, IReadOnlyList<SemanticStatement> stmts)
    {
        if (stmts.Count > 0)
        {
            switch (stmts[^1])
            {
                case SemanticStatement.Branch b:
                    yield return b.TargetBlock;
                    break;
                case SemanticStatement.ConditionalBranch cb:
                    yield return cb.TrueBlock;
                    yield return cb.FalseBlock;
                    break;
            }
        }

        foreach (var eh in block.ExceptionSuccessors)
        {
            yield return eh;
        }
    }

    private static Dictionary<int, List<int>> BuildPredecessors(SemanticMethod method)
    {
        var preds = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var succ in SuccessorsOf(block, block.Statements))
            {
                if (!preds.TryGetValue(succ, out var list))
                {
                    preds[succ] = list = [];
                }

                if (!list.Contains(block.Id))
                {
                    list.Add(block.Id);
                }
            }
        }

        return preds;
    }

    private static HashSet<int> CollectReadLocals(SemanticMethod method)
    {
        var reads = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                var roots = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                    ? [assign.Value]
                    : SemanticExpressionWalk.Roots(stmt);
                foreach (var root in roots)
                {
                    foreach (var node in SemanticExpressionWalk.All(root))
                    {
                        if (node is SemanticExpression.Local local)
                        {
                            reads.Add(local.Id);
                        }
                    }
                }
            }
        }

        return reads;
    }

    private static int NextLocalId(SemanticMethod method)
    {
        var max = 0;
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                foreach (var node in SemanticExpressionWalk.All(stmt))
                {
                    if (node is SemanticExpression.Local local && local.Id > max)
                    {
                        max = local.Id;
                    }
                }
            }
        }

        return max + 1;
    }

    private static List<SemanticStatement> GetMutableStatements(
        Dictionary<int, List<SemanticStatement>> blockMap,
        SemanticBlock block)
    {
        if (!blockMap.TryGetValue(block.Id, out var list))
        {
            list = [.. block.Statements];
            blockMap[block.Id] = list;
        }

        return list;
    }

    private static SemanticMethod ApplyBlockEdits(
        SemanticMethod method,
        Dictionary<int, List<SemanticStatement>> blockMap)
    {
        if (blockMap.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>(blockMap.Count);
        foreach (var block in method.Blocks)
        {
            if (blockMap.TryGetValue(block.Id, out var list))
            {
                rewritten[block.Id] = block with { Statements = [.. list] };
            }
        }

        return SemanticReachability.KeepReachable(method, rewritten);
    }
}
