using System.Collections.Immutable;
using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

public static partial class ByteExactFrameAndAllocaForwarder
{
    /// <summary>
    /// 固定栈帧结构体子字段读回（跨块数据流）：若 <c>StaticFrame</c> 上已存有某值类型局部 <c>L</c>（例如通过
    /// <c>store.unknown(L, frame, start)</c> 或 <c>L = Call(...)</c> 的 sret 槽 <c>frame + start</c>），
    /// 且在未经过覆写/调用/memcpy/局部重赋值的所有路径上存在对该槽内子位移 <c>off ∈ [start, start + size)</c>
    /// 的同宽兼容 <c>load.unknown(frame, off)</c>，则按元数据字段表精确解出 <c>L.Field</c>。
    /// </summary>
    private static (SemanticMethod Method, int Folded) FoldFrameStructSubFieldReads(JointAnalysisState state)
    {
        if (state.Fields is not { } fields)
        {
            return (state.Method, 0);
        }

        var method = state.Method;
        var context = method.Method.DeclaringType;
        var pointerSize = state.AbiDescriptor.PointerSize;

        var hasAnyProducer = false;
        var hasAnyConsumer = false;
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (!hasAnyProducer && MayProduceActiveFrameStruct(stmt))
                {
                    hasAnyProducer = true;
                }

                if (!hasAnyConsumer && MayConsumeActiveFrameStruct(stmt))
                {
                    hasAnyConsumer = true;
                }

                if (hasAnyProducer && hasAnyConsumer)
                {
                    break;
                }
            }

            if (hasAnyProducer && hasAnyConsumer)
            {
                break;
            }
        }

        if (!hasAnyProducer || !hasAnyConsumer)
        {
            return (method, 0);
        }

        var cfg = SemanticCfg.Build(method);
        var order = cfg.ReversePostOrder(includeExceptions: false);
        var exceptionTargets = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var ex in block.ExceptionSuccessors)
            {
                exceptionTargets.Add(ex);
            }
        }

        // 1. RPO 脏块工作表前向数据流收敛每块入口的活跃栈帧结构体（全正常前驱交集；异常入口清空）
        var incomingByBlock = new Dictionary<int, List<ActiveFrameStruct>>();
        var outgoingByBlock = new Dictionary<int, List<ActiveFrameStruct>>();
        var visited = new HashSet<int>();
        var workQueue = new Queue<int>(order.Count);
        var inQueue = new HashSet<int>();
        foreach (var blockId in order)
        {
            if (inQueue.Add(blockId))
            {
                workQueue.Enqueue(blockId);
            }
        }

        var maxVisits = Math.Max(order.Count * 16 + 16, 128);
        var visits = 0;
        while (workQueue.Count > 0 && visits < maxVisits)
        {
            var blockId = workQueue.Dequeue();
            inQueue.Remove(blockId);
            visits++;
            if (!cfg.Blocks.TryGetValue(blockId, out var block))
            {
                continue;
            }

            List<ActiveFrameStruct> entry;
            if (blockId == method.EntryBlockId || exceptionTargets.Contains(blockId))
            {
                entry = [];
            }
            else
            {
                var preds = cfg.PredecessorsOf(blockId, includeExceptions: false);
                entry = IntersectPredecessorStructs(preds, outgoingByBlock, visited);
            }

            var firstVisit = visited.Add(blockId);
            incomingByBlock[blockId] = entry;

            var active = new List<ActiveFrameStruct>(entry);
            foreach (var stmt in block.Statements)
            {
                UpdateActiveFrameStructs(stmt, state, fields, context, pointerSize, active);
            }

            if (firstVisit || !outgoingByBlock.TryGetValue(blockId, out var prevOut) || !SameStructList(prevOut, active))
            {
                outgoingByBlock[blockId] = active;
                foreach (var succ in cfg.SuccessorsOf(blockId, includeExceptions: false))
                {
                    if (!exceptionTargets.Contains(succ) && inQueue.Add(succ))
                    {
                        workQueue.Enqueue(succ);
                    }
                }
            }
        }

        // 若数据流未在安全上限内收敛，退回保守：不跨块携带，仅清为空
        if (workQueue.Count > 0)
        {
            incomingByBlock.Clear();
        }

        // 2. 用收敛后的各块入口状态逐块折叠 load.unknown(frame, off)
        var folded = 0;
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            var activeStructs = incomingByBlock.TryGetValue(block.Id, out var entry)
                ? new List<ActiveFrameStruct>(entry)
                : [];
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var blockChanged = false;

            SemanticExpression RewriteActiveStructExpr(SemanticExpression expr)
            {
                if (expr is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadUnknown } load
                    && TryExtractLoadOrStoreAddress(load.Arguments, isStore: false, state, out var loadAddr)
                    && loadAddr.IsFrame)
                {
                    for (var i = activeStructs.Count - 1; i >= 0; i--)
                    {
                        var slot = activeStructs[i];
                        if (loadAddr.RootId == slot.RootId
                            && loadAddr.Offset >= slot.Start
                            && loadAddr.Offset < slot.End
                            && (slot.RootId != 0 || !state.HasEscapedFrameOverlap(slot.Start, (int)Math.Max(1, slot.End - slot.Start))))
                        {
                            var fieldOffset = loadAddr.Offset - slot.Start;
                            if (ResolveNestedField(slot.Value, slot.Type, fieldOffset, fields, context, load.Evidence) is { } resolved
                                && IsCompatibleFrameSubFieldLoad(load, resolved, fields, context, pointerSize))
                            {
                                folded++;
                                return resolved;
                            }
                        }
                    }
                }

                if (expr is SemanticExpression.Field { IsStatic: false, Receiver: { } fieldRecv } field
                    && state.TryResolveAddress(fieldRecv, out var recvAddr)
                    && recvAddr.IsFrame)
                {
                    for (var i = activeStructs.Count - 1; i >= 0; i--)
                    {
                        var slot = activeStructs[i];
                        if (recvAddr.RootId == slot.RootId
                            && recvAddr.Offset == slot.Start
                            && TypeKey.SameDefinition(field.Key.DeclaringType, slot.Type)
                            && (slot.RootId != 0 || !state.HasEscapedFrameOverlap(slot.Start, (int)Math.Max(1, slot.End - slot.Start))))
                        {
                            folded++;
                            return field with { Receiver = slot.Value };
                        }
                    }
                }

                return expr;
            }

            foreach (var stmt in block.Statements)
            {
                var before = folded;
                SemanticStatement rewrittenStmt;
                if (activeStructs.Count == 0)
                {
                    rewrittenStmt = stmt;
                }
                else if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } storeStmt
                    && TryExtractStoreAddress(storeStmt, state, out _, out var storeValueCount)
                    && storeValueCount > 0)
                {
                    // StoreIntrinsic 的右值在写入生效前求值，因此仅安全改写值操作数，不改写目标地址。
                    ImmutableArray<SemanticExpression>.Builder? argBuilder = null;
                    for (var argIdx = 0; argIdx < storeValueCount && argIdx < storeStmt.Arguments.Length; argIdx++)
                    {
                        var origArg = storeStmt.Arguments[argIdx];
                        var mappedArg = SemanticExpressionRewrite.Expression(origArg, RewriteActiveStructExpr);
                        if (!ReferenceEquals(mappedArg, origArg))
                        {
                            argBuilder ??= storeStmt.Arguments.ToBuilder();
                            argBuilder[argIdx] = mappedArg;
                        }
                    }

                    rewrittenStmt = argBuilder is null
                        ? storeStmt
                        : storeStmt with { Arguments = argBuilder.MoveToImmutable() };
                }
                else if (StatementMayMutateOrClobberFrame(stmt))
                {
                    rewrittenStmt = stmt;
                }
                else
                {
                    rewrittenStmt = SemanticExpressionRewrite.Statement(stmt, RewriteActiveStructExpr);
                }

                if (folded != before || !ReferenceEquals(rewrittenStmt, stmt))
                {
                    blockChanged = true;
                }

                builder.Add(rewrittenStmt);
                UpdateActiveFrameStructs(rewrittenStmt, state, fields, context, pointerSize, activeStructs);
            }

            if (blockChanged)
            {
                rewrittenBlocks[block.Id] = block with { Statements = builder.MoveToImmutable() };
            }
        }

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewrittenBlocks), folded);
    }

    private readonly record struct ActiveFrameStruct(int RootId, long Start, long End, int LocalId, SemanticExpression Value, TypeKey Type);

    private static List<ActiveFrameStruct> IntersectPredecessorStructs(
        ImmutableArray<int> preds,
        Dictionary<int, List<ActiveFrameStruct>> outgoingByBlock,
        HashSet<int> visited)
    {
        if (preds.IsDefaultOrEmpty)
        {
            return [];
        }

        List<ActiveFrameStruct>? common = null;
        foreach (var pred in preds)
        {
            if (!visited.Contains(pred) || !outgoingByBlock.TryGetValue(pred, out var predOut))
            {
                // 未访问的回边在前向格交集中暂跳过；若没有任何已访问前驱，返回空
                continue;
            }

            if (common is null)
            {
                common = new List<ActiveFrameStruct>(predOut);
            }
            else
            {
                common.RemoveAll(item => !predOut.Any(other => SameActiveStruct(item, other)));
                if (common.Count == 0)
                {
                    return common;
                }
            }
        }

        return common ?? [];
    }

    private static bool SameActiveStruct(ActiveFrameStruct left, ActiveFrameStruct right) =>
        left.RootId == right.RootId
        && left.Start == right.Start
        && left.End == right.End
        && left.LocalId == right.LocalId
        && left.Type.Equals(right.Type);

    private static bool SameStructList(List<ActiveFrameStruct> left, List<ActiveFrameStruct> right)
    {
        if (left.Count != right.Count)
        {
            return false;
        }

        for (var i = 0; i < left.Count; i++)
        {
            if (!SameActiveStruct(left[i], right[i]))
            {
                return false;
            }
        }

        return true;
    }

    private static bool IsCompatibleFrameSubFieldLoad(
        SemanticExpression.RuntimeIntrinsic load,
        SemanticExpression resolved,
        IInstanceFieldLookup fields,
        TypeKey context,
        int pointerSize)
    {
        if (resolved.Type is TypeConstraint.Enum { Underlying.Width: <= 0 }
            || load.Type is TypeConstraint.Enum { Underlying.Width: <= 0 })
        {
            return false;
        }

        var fieldWidth = InferStructureReturnByteWidth(resolved.Type, fields, context, pointerSize) ?? 0;
        if (fieldWidth <= 0)
        {
            return false;
        }

        if (load.AccessWidth > 0 && fieldWidth != load.AccessWidth)
        {
            return false;
        }

        if (load.Type is TypeConstraint.Unknown)
        {
            return load.AccessWidth == fieldWidth;
        }

        var resultWidth = InferStructureReturnByteWidth(load.Type, fields, context, pointerSize) ?? 0;
        if (resultWidth <= 0 || fieldWidth != resultWidth)
        {
            return false;
        }

        if ((NormalizeSlotScalarType(resolved.Type, pointerSize) is TypeConstraint.Integer { Width: 1 })
            != (NormalizeSlotScalarType(load.Type, pointerSize) is TypeConstraint.Integer { Width: 1 }))
        {
            return false;
        }

        if (resolved.Type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer
            && load.Type is TypeConstraint.Integer { Width: var ptrIntBits }
            && ptrIntBits != pointerSize * 8)
        {
            return false;
        }

        return AccessPathTyping.Fits(resolved.Type, load.Type);
    }

    private static bool MayProduceActiveFrameStruct(SemanticStatement stmt)
    {
        if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store)
        {
            foreach (var arg in store.Arguments)
            {
                if (arg is SemanticExpression.Local { Type: TypeConstraint.ManagedValue })
                {
                    return true;
                }
            }

            return false;
        }

        return stmt is SemanticStatement.Assign
        {
            Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue },
            Value: SemanticExpression.Call { StructureReturn: not null }
        };
    }

    private static bool MayConsumeActiveFrameStruct(SemanticStatement stmt)
    {
        foreach (var expr in SemanticExpressionWalk.All(stmt))
        {
            if (expr is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadUnknown }
                or SemanticExpression.Field { IsStatic: false, Receiver: not null })
            {
                return true;
            }
        }

        return false;
    }

    private static void UpdateActiveFrameStructs(
        SemanticStatement stmt,
        JointAnalysisState state,
        IInstanceFieldLookup fields,
        TypeKey context,
        int pointerSize,
        List<ActiveFrameStruct> active)
    {
        if (active.Count == 0 && !MayProduceActiveFrameStruct(stmt))
        {
            return;
        }

        // 1. 局部重赋值、字段原位修改、取地址逃逸或按 ref/out/未知签名传参均使对应活跃帧结构体失效
        InvalidateMutatedFrameStructs(stmt, state, active);

        // 2. 内存屏障清空全部活跃结构体
        if (stmt is SemanticStatement.MemoryFence)
        {
            active.Clear();
            return;
        }

        // 3. 语句内的调用 / 非纯构造 / memcpy / memset / CopyBlock / InitBlock / call.unknown / StructureReturn 均使可能受影响区间失效
        var hasUnescapedOnly = state.MemorySsa?.StackAnalysis is { HasUnknownStackAccess: false };
        if (active.Count > 0)
        {
            foreach (var node in SemanticExpressionWalk.All(stmt))
        {
            switch (node)
            {
                case SemanticExpression.RuntimeIntrinsic
                {
                    Kind: SemanticIntrinsicKind.CallMemcpy or SemanticIntrinsicKind.CallMemmove or SemanticIntrinsicKind.CallMemset,
                    Arguments: [var memDest, _, var memSize, ..]
                }:
                    InvalidateMemoryTarget(memDest, memSize, state, active);
                    break;
                case SemanticExpression.Call
                {
                    Method.Name: "CopyBlockUnaligned" or "CopyBlock" or "InitBlockUnaligned" or "InitBlock",
                    Arguments: [var blkDest, _, var blkSize, ..]
                }:
                    InvalidateMemoryTarget(blkDest, blkSize, state, active);
                    break;
                case SemanticExpression.Call call when !KnownPureCalls.IsPure(call):
                    active.RemoveAll(s => s.RootId != 0
                        || !hasUnescapedOnly
                        || state.HasEscapedFrameOverlap(s.Start, (int)Math.Max(1, s.End - s.Start)));
                    break;
                case SemanticExpression.NewObject created when !KnownPureCalls.IsPure(created):
                    active.RemoveAll(s => s.RootId != 0
                        || !hasUnescapedOnly
                        || state.HasEscapedFrameOverlap(s.Start, (int)Math.Max(1, s.End - s.Start)));
                    break;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Kind: SemanticIntrinsicKind.CallUnknown or SemanticIntrinsicKind.CallIndirect
                }:
                    active.RemoveAll(s => s.RootId != 0
                        || !hasUnescapedOnly
                        || state.HasEscapedFrameOverlap(s.Start, (int)Math.Max(1, s.End - s.Start)));
                    break;
            }

            if (node is SemanticExpression.Call { StructureReturn: { } callSret } sretCallNode)
            {
                InvalidateStructureReturnTarget(callSret, sretCallNode.Type, state, fields, context, pointerSize, active);
            }
                else if (node is SemanticExpression.RuntimeIntrinsic { StructureReturn: { } intrSret } sretIntrNode)
                {
                    InvalidateStructureReturnTarget(intrSret, sretIntrNode.Type, state, fields, context, pointerSize, active);
                }
            }
        }

        // 4. StoreIntrinsic：按 (RootId, 区间) 精确失效，并识别单值 / stp 成对值类型写入
        if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store)
        {
            if (TryExtractStoreAddress(store, state, out var addr, out var valueCount) && addr.IsFrame)
            {
                var count = Math.Clamp(valueCount, 1, store.Arguments.Length);
                var exactLaneWidths = count <= 16 ? stackalloc int?[count] : new int?[count];
                var allExactKnown = true;
                var exactSum = 0;
                var fallbackSum = 0;
                for (var i = 0; i < count; i++)
                {
                    var exact = TryComputeExactLaneByteWidth(store.Arguments[i], fields, context, pointerSize);
                    exactLaneWidths[i] = exact;
                    if (exact is > 0 and var knownWidth)
                    {
                        exactSum += knownWidth;
                        fallbackSum += knownWidth;
                    }
                    else
                    {
                        allExactKnown = false;
                        fallbackSum += ComputeLaneByteWidth(store.Arguments[i], fields, context, pointerSize);
                    }
                }

                if (store.AccessWidth <= 0 && !allExactKnown)
                {
                    active.RemoveAll(s =>
                        (s.RootId == addr.RootId && s.End > addr.Offset)
                        || (s.RootId != addr.RootId && (s.RootId < 0 || addr.RootId < 0)));
                }
                else
                {
                    var invalidationWidth = Math.Max(1, Math.Max(store.AccessWidth, fallbackSum));
                    var writeInterval = new ByteInterval(addr.Offset, invalidationWidth);
                    active.RemoveAll(s =>
                        (s.RootId == addr.RootId
                            && new ByteInterval(s.Start, (int)Math.Max(1, s.End - s.Start)).Overlaps(writeInterval))
                        || (s.RootId != addr.RootId && (s.RootId < 0 || addr.RootId < 0)));
                }

                // ARM64 双寄存器 9–16B 结构体成对存储（stp xLo, xHi, [frame]）：首操作数已被重定型为整颗 9–16B ManagedValue，
                // 第二操作数仍保留高 8B 字段（如 KeyValuePair<T,T1> + value）。开放泛型值类型（如 KeyValuePair<T,T1>）的
                // UnboxedInstanceSize 为 null，此时按 store.AccessWidth 或双字宽登记其帧槽区间。
                if (store.Name == "store.compound"
                    && count == 2
                    && store.Arguments[0] is SemanticExpression.Local storedWhole
                    && storedWhole.Type is TypeConstraint.ManagedValue { Type: var wholeType }
                    && ((fields.UnboxedInstanceSize(wholeType, context) is > 0 and var knownWholeSize
                            && knownWholeSize > pointerSize
                            && knownWholeSize <= pointerSize * 2
                            && (store.AccessWidth <= 0 || store.AccessWidth == pointerSize * 2 || store.AccessWidth == knownWholeSize))
                        || (fields.UnboxedInstanceSize(wholeType, context) is null
                            && (wholeType.IsConstructed || fields.IsValueType(wholeType, context) == true)
                            && (store.AccessWidth <= 0 || store.AccessWidth == pointerSize * 2))))
                {
                    var recordedWholeSize = fields.UnboxedInstanceSize(wholeType, context) is > 0 and var exactSize
                        ? exactSize
                        : store.AccessWidth > 0 ? store.AccessWidth : pointerSize * 2;
                    active.Add(new ActiveFrameStruct(addr.RootId, addr.Offset, addr.Offset + recordedWholeSize, storedWhole.Id, storedWhole, wholeType));
                }
                else if (store.AccessWidth <= 0 || (allExactKnown && exactSum == store.AccessWidth))
                {
                    long runningOffset = 0;
                    for (var i = 0; i < count; i++)
                    {
                        if (exactLaneWidths[i] is not (> 0 and var laneBytes))
                        {
                            break;
                        }

                        if (store.Arguments[i] is SemanticExpression.Local storedLocal
                            && storedLocal.Type is TypeConstraint.ManagedValue { Type: var structType }
                            && fields.UnboxedInstanceSize(structType, context) is > 0 and var size
                            && laneBytes == size)
                        {
                            var slotStart = addr.Offset + runningOffset;
                            active.Add(new ActiveFrameStruct(addr.RootId, slotStart, slotStart + size, storedLocal.Id, storedLocal, structType));
                        }

                        runningOffset += laneBytes;
                    }
                }
            }
            else
            {
                // 未知非帧地址写可能别名已逃逸栈槽；StackAnalysis 仅证明 sp (RootId == 0) 未逃逸
                active.RemoveAll(s => s.RootId != 0
                    || !hasUnescapedOnly
                    || state.HasEscapedFrameOverlap(s.Start, (int)Math.Max(1, s.End - s.Start)));
            }

            return;
        }
        else if (stmt is SemanticStatement.StoreIntrinsic)
        {
            active.RemoveAll(s => s.RootId != 0
                || !hasUnescapedOnly
                || state.HasEscapedFrameOverlap(s.Start, (int)Math.Max(1, s.End - s.Start)));
            return;
        }

        // 5. Assign(ManagedValue local, Call(..., sret = frame + off)) 记录新落位结构体
        if (stmt is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local sretTarget,
                Value: SemanticExpression.Call { StructureReturn: { } sret }
            }
            && sretTarget.Type is TypeConstraint.ManagedValue { Type: var sretType }
            && state.TryResolveAddress(sret, out var sretAddr)
            && sretAddr.IsFrame
            && fields.UnboxedInstanceSize(sretType, context) is > 0 and var sretSize)
        {
            var writeInterval = new ByteInterval(sretAddr.Offset, sretSize);
            active.RemoveAll(s =>
                (s.RootId == sretAddr.RootId
                    && new ByteInterval(s.Start, (int)Math.Max(1, s.End - s.Start)).Overlaps(writeInterval))
                || (s.RootId != sretAddr.RootId && (s.RootId < 0 || sretAddr.RootId < 0)));
            active.Add(new ActiveFrameStruct(sretAddr.RootId, sretAddr.Offset, sretAddr.Offset + sretSize, sretTarget.Id, sretTarget, sretType));
        }
    }

    private static void InvalidateMutatedFrameStructs(
        SemanticStatement stmt,
        JointAnalysisState state,
        List<ActiveFrameStruct> active)
    {
        if (active.Count == 0)
        {
            return;
        }

        if (stmt is SemanticStatement.Assign assign)
        {
            switch (assign.Target)
            {
                case SemanticExpression.Local reassigned:
                    if (reassigned.Type is TypeConstraint.ManagedByRef)
                    {
                        active.Clear();
                        return;
                    }

                    active.RemoveAll(s => s.LocalId == reassigned.Id);
                    break;

                case SemanticExpression.Field { IsStatic: false }:
                case SemanticExpression.ArrayElement:
                    if (!TryInvalidateAggregateOrElementTarget(assign.Target, active))
                    {
                        return;
                    }

                    break;

                case SemanticExpression.Dereference:
                    if (!TryExtractDirectAddressOfLocalTarget(assign.Target, out var derefOwner))
                    {
                        active.Clear();
                        return;
                    }

                    active.RemoveAll(s => s.LocalId == derefOwner.Id);
                    break;

                case SemanticExpression.AddressOf:
                    if (TryExtractMutatedBaseLocal(assign.Target, out var addrOwner, out _)
                        && addrOwner.Type is TypeConstraint.ManagedValue
                        && !IsPointerLikeManagedValue(addrOwner.Type))
                    {
                        active.RemoveAll(s => s.LocalId == addrOwner.Id);
                    }
                    else
                    {
                        active.Clear();
                        return;
                    }

                    break;
            }
        }

        foreach (var node in SemanticExpressionWalk.All(stmt))
        {
            switch (node)
            {
                case SemanticExpression.AddressOf { Target: var addrTarget }:
                    if (TryExtractMutatedBaseLocal(addrTarget, out var addrLocal, out var addrCrossesManagedRefArray))
                    {
                        if (addrLocal.Type is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer or TypeConstraint.Unknown
                            || IsPointerLikeManagedValue(addrLocal.Type))
                        {
                            active.Clear();
                            return;
                        }

                        active.RemoveAll(s => s.LocalId == addrLocal.Id);
                    }
                    else if (!addrCrossesManagedRefArray)
                    {
                        active.Clear();
                        return;
                    }

                    break;

                case SemanticExpression.Call call:
                    if (call.StructureReturn is { } sret
                        && TryExtractMutatedBaseLocal(sret, out var sretLocal, out _)
                        && sretLocal.Type is TypeConstraint.ManagedValue
                        && !IsPointerLikeManagedValue(sretLocal.Type))
                    {
                        active.RemoveAll(s => s.LocalId == sretLocal.Id);
                    }

                    if (!KnownPureCalls.IsPure(call))
                    {
                        if (call.Receiver is { } recv
                            && InvalidatesAllFromMutatingCallExpr(recv, mayMutateArg: true, state, active, isReceiver: true))
                        {
                            return;
                        }

                        for (var i = 0; i < call.Arguments.Length; i++)
                        {
                            var mayMutateArg = call.ParameterTypes.IsDefaultOrEmpty
                                || i >= call.ParameterTypes.Length
                                || IsPointerByRefOrUnknownType(call.ParameterTypes[i])
                                || call.IsSharedGenericPointerParam(i);
                            if (InvalidatesAllFromMutatingCallExpr(call.Arguments[i], mayMutateArg, state, active))
                            {
                                return;
                            }
                        }
                    }

                    break;

                case SemanticExpression.NewObject created when !KnownPureCalls.IsPure(created):
                    for (var i = 0; i < created.Arguments.Length; i++)
                    {
                        var mayMutateArg = created.ParameterTypes.IsDefaultOrEmpty
                            || i >= created.ParameterTypes.Length
                            || IsPointerByRefOrUnknownType(created.ParameterTypes[i]);
                        if (InvalidatesAllFromMutatingCallExpr(created.Arguments[i], mayMutateArg, state, active))
                        {
                            return;
                        }
                    }

                    break;

                case SemanticExpression.RuntimeIntrinsic intrinsic when !IsPureReadOrQueryIntrinsic(intrinsic.Kind):
                    if (intrinsic.StructureReturn is { } intrinsicSret
                        && TryExtractMutatedBaseLocal(intrinsicSret, out var intrinsicSretLocal, out _)
                        && intrinsicSretLocal.Type is TypeConstraint.ManagedValue
                        && !IsPointerLikeManagedValue(intrinsicSretLocal.Type))
                    {
                        active.RemoveAll(s => s.LocalId == intrinsicSretLocal.Id);
                    }

                    if (intrinsic.Kind is SemanticIntrinsicKind.CallMemcpy or SemanticIntrinsicKind.CallMemmove or SemanticIntrinsicKind.CallMemset)
                    {
                        if (intrinsic.Arguments.Length > 0
                            && TryExtractMutatedBaseLocal(intrinsic.Arguments[0], out var destLocal, out _)
                            && destLocal.Type is TypeConstraint.ManagedValue
                            && !IsPointerLikeManagedValue(destLocal.Type))
                        {
                            active.RemoveAll(s => s.LocalId == destLocal.Id);
                        }

                        break;
                    }

                    foreach (var arg in intrinsic.Arguments)
                    {
                        if (InvalidatesAllFromMutatingCallExpr(arg, mayMutateArg: true, state, active))
                        {
                            return;
                        }
                    }

                    break;
            }
        }
    }

    private static bool InvalidatesAllFromMutatingCallExpr(
        SemanticExpression expr,
        bool mayMutateArg,
        JointAnalysisState state,
        List<ActiveFrameStruct> active,
        bool isReceiver = false)
    {
        if (state.TryResolveAddress(expr, out var frameAddr) && frameAddr.IsFrame)
        {
            active.Clear();
            return true;
        }

        var peeled = JointAnalysisState.PeelAddressCasts(expr);
        if (peeled is not SemanticExpression.AddressOf)
        {
            if (IsPointerByRefOrUnknownType(expr.Type)
                || IsPointerByRefOrUnknownType(peeled.Type)
                || ContainsPointerOrByRefOrUnknownAccess(expr))
            {
                active.Clear();
                return true;
            }
        }
        else if (peeled is SemanticExpression.AddressOf { Target: var peeledTarget }
            && ContainsPointerOrByRefOrUnknownAccess(peeledTarget))
        {
            active.Clear();
            return true;
        }

        if (!mayMutateArg)
        {
            return false;
        }

        if (TryExtractMutatedBaseLocal(expr, out var argLocal, out var argCrossesManagedRefArray))
        {
            if (IsPointerByRefOrUnknownType(argLocal.Type)
                || (peeled is not SemanticExpression.AddressOf
                    && argLocal.Type is not (TypeConstraint.ManagedValue or TypeConstraint.ManagedReference)))
            {
                active.Clear();
                return true;
            }

            if (!isReceiver || argLocal.Type is TypeConstraint.ManagedValue)
            {
                active.RemoveAll(s => s.LocalId == argLocal.Id);
            }
        }
        else if (!argCrossesManagedRefArray && ContainsPointerOrByRefOrUnknownAccess(expr))
        {
            active.Clear();
            return true;
        }

        return false;
    }

    private static bool IsIndirectOrByRefWriteTarget(SemanticExpression target) =>
        target switch
        {
            SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Dereference or SemanticExpression.AddressOf => true,
            SemanticExpression.Field { IsStatic: false } fieldTarget =>
                !TryExtractMutatedBaseLocal(fieldTarget, out var fieldOwner, out _)
                || fieldOwner.Type is not TypeConstraint.ManagedValue
                || IsPointerLikeManagedValue(fieldOwner.Type)
                || ContainsDereference(fieldTarget),
            SemanticExpression.Field { IsStatic: true } => false,
            SemanticExpression.Local => false,
            _ => true
        };

    private static int? InferStructureReturnByteWidth(
        TypeConstraint returnType,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize) =>
        returnType switch
        {
            TypeConstraint.ManagedValue { Type: var vt } =>
                fields?.UnboxedInstanceSize(vt, context) is > 0 and var size
                    ? size
                    : vt switch
                    {
                        { Namespace: "System", Name: "Boolean" or "Byte" or "SByte" } => 1,
                        { Namespace: "System", Name: "Int16" or "UInt16" or "Char" } => 2,
                        { Namespace: "System", Name: "Int32" or "UInt32" or "Single" } => 4,
                        { Namespace: "System", Name: "Int64" or "UInt64" or "Double" } => 8,
                        { Namespace: "System", Name: "IntPtr" or "UIntPtr" } => pointerSize,
                        _ => null
                    },
            TypeConstraint.Integer { Width: > 0 and var bits } => Math.Max(1, (bits + 7) / 8),
            TypeConstraint.Float { Width: > 0 and var bits } => Math.Max(4, bits / 8),
            TypeConstraint.Enum { Underlying.Width: > 0 and var bits } => Math.Max(1, (bits + 7) / 8),
            TypeConstraint.Enum { Type: var enumType } => fields?.UnboxedInstanceSize(enumType, context) is > 0 and var enumSize
                ? enumSize
                : null,
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef or TypeConstraint.FunctionPointer => pointerSize,
            _ => null
        };

    private static void InvalidateStructureReturnTarget(
        SemanticExpression sretDest,
        TypeConstraint returnType,
        JointAnalysisState state,
        IInstanceFieldLookup fields,
        TypeKey context,
        int pointerSize,
        List<ActiveFrameStruct> active)
    {
        var width = InferStructureReturnByteWidth(returnType, fields, context, pointerSize);
        if (width is > 0 and var knownWidth)
        {
            var sizeExpr = new SemanticExpression.Constant(
                knownWidth,
                new TypeConstraint.Integer(32, Signedness.Signed, EvidenceSet.Empty),
                EvidenceSet.Empty);
            InvalidateMemoryTarget(sretDest, sizeExpr, state, active);
        }
        else
        {
            active.Clear();
        }
    }

    private static bool IsPointerLikeManagedValue(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "IntPtr" or "UIntPtr" } };

    private static bool IsPointerByRefOrUnknownType(TypeConstraint type) =>
        type is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer or TypeConstraint.Unknown
        || IsPointerLikeManagedValue(type);

    private static bool TryExtractDirectAddressOfLocalTarget(
        SemanticExpression expr,
        out SemanticExpression.Local baseLocal)
    {
        baseLocal = null!;
        var current = expr is SemanticExpression.Dereference deref ? deref.Pointer : expr;
        while (current is SemanticExpression.Unary
        {
            Operator: "cast" or "bit_cast" or "int_convert" or "uint_convert" or "zero_extend" or "sign_extend",
            Operand: var inner
        })
        {
            current = inner;
        }

        if (current is not SemanticExpression.AddressOf { Target: var addrTarget })
        {
            return false;
        }

        return TryExtractMutatedBaseLocal(addrTarget, out baseLocal, out _)
            && baseLocal.Type is TypeConstraint.ManagedValue
            && !IsPointerLikeManagedValue(baseLocal.Type);
    }

    private static bool ContainsPointerOrByRefOrUnknownAccess(SemanticExpression expr)
    {
        foreach (var node in SemanticExpressionWalk.All(expr))
        {
            switch (node)
            {
                case SemanticExpression.Local local
                    when IsPointerByRefOrUnknownType(local.Type):
                case SemanticExpression.Parameter param
                    when IsPointerByRefOrUnknownType(param.Type):
                case SemanticExpression.Field field
                    when IsPointerByRefOrUnknownType(field.Type):
                case SemanticExpression.Unknown unknown
                    when IsPointerByRefOrUnknownType(unknown.Type):
                case SemanticExpression.ArrayElement elem
                    when IsPointerByRefOrUnknownType(elem.Type):
                case SemanticExpression.Call call
                    when IsPointerByRefOrUnknownType(call.Type):
                case SemanticExpression.NewObject created
                    when IsPointerByRefOrUnknownType(created.Type):
                case SemanticExpression.RuntimeIntrinsic intrinsic
                    when IsPointerByRefOrUnknownType(intrinsic.Type):
                case SemanticExpression.Dereference:
                    return true;
            }
        }

        return false;
    }

    private static bool IsPureReadOrQueryIntrinsic(SemanticIntrinsicKind kind) =>
        kind is SemanticIntrinsicKind.LoadUnknown
            or SemanticIntrinsicKind.LoadCompound
            or SemanticIntrinsicKind.LoadCompoundPart
            or SemanticIntrinsicKind.LoadRegisterLane
            or SemanticIntrinsicKind.SizeOf
            or SemanticIntrinsicKind.MetadataType
            or SemanticIntrinsicKind.MetadataMethod
            or SemanticIntrinsicKind.MetadataString
            or SemanticIntrinsicKind.MetadataFieldRva
            or SemanticIntrinsicKind.MetadataFieldOffset
            or SemanticIntrinsicKind.FloatConvert
            or SemanticIntrinsicKind.BitCast
            or SemanticIntrinsicKind.SsaSelect
            or SemanticIntrinsicKind.CSelect
            or SemanticIntrinsicKind.DefaultValue
            or SemanticIntrinsicKind.Uninitialized;

    private static bool ContainsDereference(SemanticExpression expr)
    {
        foreach (var node in SemanticExpressionWalk.All(expr))
        {
            if (node is SemanticExpression.Dereference)
            {
                return true;
            }
        }

        return false;
    }

    private static bool TryExtractMutatedBaseLocal(
        SemanticExpression expr,
        out SemanticExpression.Local local,
        out bool crossesManagedReferenceArray)
    {
        local = null!;
        crossesManagedReferenceArray = false;
        var current = expr;
        var sawManagedRefArray = false;

        while (true)
        {
            switch (current)
            {
                case SemanticExpression.Local loc:
                    if (sawManagedRefArray)
                    {
                        if (loc.Type is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer or TypeConstraint.Unknown
                            || IsPointerLikeManagedValue(loc.Type))
                        {
                            return false;
                        }

                        crossesManagedReferenceArray = true;
                        return false;
                    }

                    local = loc;
                    return true;

                case SemanticExpression.Parameter param:
                    if (sawManagedRefArray
                        && param.Type is not (TypeConstraint.ManagedByRef or TypeConstraint.NativePointer or TypeConstraint.Unknown)
                        && !IsPointerLikeManagedValue(param.Type))
                    {
                        crossesManagedReferenceArray = true;
                    }

                    return false;

                case SemanticExpression.Field { IsStatic: true }:
                    if (sawManagedRefArray)
                    {
                        crossesManagedReferenceArray = true;
                    }

                    return false;

                case SemanticExpression.Field { IsStatic: false, Receiver: var recv } field:
                    if (recv is null
                        || IsPointerByRefOrUnknownType(field.Type)
                        || recv.Type is not TypeConstraint.ManagedValue
                        || IsPointerLikeManagedValue(recv.Type))
                    {
                        return false;
                    }

                    current = recv;
                    continue;

                case SemanticExpression.ArrayElement element:
                    var arr = element.Array;
                    while (arr is SemanticExpression.Unary
                    {
                        Operator: "cast" or "address_of" or "&" or "bit_cast" or "int_convert" or "uint_convert" or "zero_extend" or "sign_extend",
                        Operand: var arrInner
                    })
                    {
                        arr = arrInner;
                    }

                    if (arr.Type is not (TypeConstraint.ManagedValue or TypeConstraint.ManagedReference)
                        || IsPointerLikeManagedValue(arr.Type)
                        || element.Array.Type is not (TypeConstraint.ManagedValue or TypeConstraint.ManagedReference)
                        || IsPointerLikeManagedValue(element.Array.Type))
                    {
                        return false;
                    }

                    if (arr.Type is TypeConstraint.ManagedReference)
                    {
                        sawManagedRefArray = true;
                    }

                    current = arr;
                    continue;

                case SemanticExpression.AddressOf { Target: var target }:
                    current = target;
                    continue;

                case SemanticExpression.Unary
                {
                    Operator: "cast" or "address_of" or "&" or "bit_cast" or "int_convert" or "uint_convert" or "zero_extend" or "sign_extend",
                    Operand: var inner
                }:
                    current = inner;
                    continue;

                default:
                    return false;
            }
        }
    }

    private static void InvalidateMemoryTarget(
        SemanticExpression dest,
        SemanticExpression sizeExpr,
        JointAnalysisState state,
        List<ActiveFrameStruct> active)
    {
        if (state.TryResolveAddress(dest, out var addr) && addr.IsFrame)
        {
            var len = SemanticConstants.TryInt64(sizeExpr, out var bytes) && bytes is > 0 and <= 4096
                ? (int)bytes
                : 4096;
            var interval = new ByteInterval(addr.Offset, len);
            active.RemoveAll(s =>
                (s.RootId == addr.RootId
                    && new ByteInterval(s.Start, (int)Math.Max(1, s.End - s.Start)).Overlaps(interval))
                || (s.RootId != addr.RootId && (s.RootId < 0 || addr.RootId < 0)));
        }
        else
        {
            active.Clear();
        }
    }

    private static SemanticExpression? ResolveNestedField(
        SemanticExpression receiver,
        TypeKey ownerType,
        long offset,
        IInstanceFieldLookup fields,
        TypeKey context,
        EvidenceSet evidence,
        int depth = 0)
    {
        if (depth > 4 || offset < 0)
        {
            return null;
        }

        if (fields.FindInstanceField(ownerType, offset, context) is { } exact)
        {
            return new SemanticExpression.Field(exact.Key, receiver, IsStatic: false, exact.Type, evidence);
        }

        if (fields.ValueTypeInstanceFields(ownerType, context) is { IsDefaultOrEmpty: false } members)
        {
            foreach (var member in members)
            {
                if (member.Type is TypeConstraint.ManagedValue { Type: var nestedType }
                    && fields.UnboxedInstanceSize(nestedType, context) is > 0 and var nestedSize
                    && offset >= member.Offset
                    && offset < member.Offset + nestedSize)
                {
                    var nestedReceiver = new SemanticExpression.Field(member.Key, receiver, IsStatic: false, member.Type, evidence);
                    return ResolveNestedField(nestedReceiver, nestedType, offset - member.Offset, fields, context, evidence, depth + 1);
                }
            }
        }

        return null;
    }

    private static ImmutableArray<SemanticExpression> RewriteFgsArgs(
        ImmutableArray<SemanticExpression> args,
        ImmutableArray<TypeConstraint> paramTypes,
        JointAnalysisState state,
        Dictionary<(int RootId, long Offset), SemanticExpression.Local> confirmed,
        ref int folded)
    {
        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var i = 0; i < args.Length; i++)
        {
            if (TryExtractFgsFrameArgOffset(args[i], paramTypes[i], state, out var frameSlot)
                && confirmed.TryGetValue(frameSlot, out var slotLocal))
            {
                builder ??= args.ToBuilder();
                builder[i] = slotLocal with { Evidence = args[i].Evidence };
                folded++;
            }
        }

        return builder is null ? default : builder.MoveToImmutable();
    }

    private static bool TryExtractFgsFrameArgOffset(
        SemanticExpression arg,
        TypeConstraint paramType,
        JointAnalysisState state,
        out (int RootId, long Offset) frameSlot)
    {
        frameSlot = default;
        if (!IsDirectByValueScalarOrSmallStruct(paramType))
        {
            return false;
        }

        // 形态 A：直接传入固定栈帧地址 `sp#0 - 84` 或 `num + 220`
        if (state.TryResolveAddress(arg, out var directAddr) && directAddr.IsFrame)
        {
            frameSlot = (directAddr.RootId, directAddr.Offset);
            return true;
        }

        // 形态 B：布尔形参位置已被前置趟错包成 `(num + 220) != 0` 或 `(num + 220) == 0`
        if (IsBoolType(paramType)
            && arg is SemanticExpression.Binary { Operator: "!=", Left: var lhs, Right: var rhs })
        {
            if (SemanticConstants.TryInt64(rhs, out var rv) && rv == 0
                && state.TryResolveAddress(lhs, out var lhsAddr) && lhsAddr.IsFrame)
            {
                frameSlot = (lhsAddr.RootId, lhsAddr.Offset);
                return true;
            }

            if (SemanticConstants.TryInt64(lhs, out var lv) && lv == 0
                && state.TryResolveAddress(rhs, out var rhsAddr) && rhsAddr.IsFrame)
            {
                frameSlot = (rhsAddr.RootId, rhsAddr.Offset);
                return true;
            }
        }

        return false;
    }

    private static bool StatementMayMutateOrClobberFrame(SemanticStatement stmt)
    {
        if (stmt is SemanticStatement.MemoryFence or SemanticStatement.StoreIntrinsic)
        {
            return true;
        }

        if (stmt is SemanticStatement.Assign assign && IsByRefOrIndirectTargetInSameStmt(assign.Target))
        {
            return true;
        }

        foreach (var node in SemanticExpressionWalk.All(stmt))
        {
            switch (node)
            {
                case SemanticExpression.Call call when call.StructureReturn is not null || !KnownPureCalls.IsPure(call):
                    return true;
                case SemanticExpression.NewObject created when !KnownPureCalls.IsPure(created):
                    return true;
                case SemanticExpression.RuntimeIntrinsic intrinsic when intrinsic.StructureReturn is not null
                    || intrinsic.Kind is SemanticIntrinsicKind.CallUnknown
                        or SemanticIntrinsicKind.CallIndirect
                        or SemanticIntrinsicKind.CallMemcpy
                        or SemanticIntrinsicKind.CallMemmove
                        or SemanticIntrinsicKind.CallMemset:
                    return true;
                case SemanticExpression.AddressOf:
                    return true;
            }
        }

        return false;
    }

    private static bool IsByRefOrIndirectTargetInSameStmt(SemanticExpression target) =>
        target switch
        {
            SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Dereference or SemanticExpression.AddressOf => true,
            SemanticExpression.Field { IsStatic: false } or SemanticExpression.ArrayElement => IsIndirectOrUnresolvedTarget(target),
            _ => false
        };

    private static bool IsIndirectOrUnresolvedTarget(SemanticExpression target)
    {
        var current = target;
        var sawArrayElement = false;
        TypeConstraint? arrayType = null;

        while (true)
        {
            while (current is SemanticExpression.Unary
            {
                Operator: "cast" or "bit_cast" or "int_convert" or "uint_convert" or "zero_extend" or "sign_extend",
                Operand: var inner
            })
            {
                current = inner;
            }

            switch (current)
            {
                case SemanticExpression.Field { IsStatic: false, Receiver: var recv }:
                    if (recv is null
                        || recv.Type is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer or TypeConstraint.Unknown
                        || IsPointerLikeManagedValue(recv.Type))
                    {
                        return true;
                    }

                    current = recv;
                    continue;

                case SemanticExpression.ArrayElement element:
                    sawArrayElement = true;
                    var arr = element.Array;
                    while (arr is SemanticExpression.Unary
                    {
                        Operator: "cast" or "bit_cast" or "int_convert" or "uint_convert" or "zero_extend" or "sign_extend",
                        Operand: var arrInner
                    })
                    {
                        arr = arrInner;
                    }

                    if (arr.Type is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer or TypeConstraint.Unknown
                        || IsPointerLikeManagedValue(arr.Type)
                        || element.Array.Type is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer or TypeConstraint.Unknown
                        || IsPointerLikeManagedValue(element.Array.Type))
                    {
                        return true;
                    }

                    arrayType ??= arr.Type;
                    current = arr;
                    continue;

                case SemanticExpression.Local loc:
                    if (loc.Type is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer or TypeConstraint.Unknown
                        || IsPointerLikeManagedValue(loc.Type))
                    {
                        return true;
                    }

                    if (sawArrayElement && arrayType is TypeConstraint.ManagedReference)
                    {
                        return false;
                    }

                    return loc.Type is not TypeConstraint.ManagedValue;

                case SemanticExpression.Parameter param:
                    if (sawArrayElement
                        && arrayType is TypeConstraint.ManagedReference
                        && param.Type is not (TypeConstraint.ManagedByRef or TypeConstraint.NativePointer or TypeConstraint.Unknown)
                        && !IsPointerLikeManagedValue(param.Type))
                    {
                        return false;
                    }

                    return true;

                case SemanticExpression.Field { IsStatic: true }:
                    return !(sawArrayElement && arrayType is TypeConstraint.ManagedReference);

                default:
                    return true;
            }
        }
    }

    private static bool TryInvalidateAggregateOrElementTarget(SemanticExpression target, List<ActiveFrameStruct> active)
    {
        var current = target;
        var sawArrayElement = false;
        TypeConstraint? arrayType = null;

        while (true)
        {
            while (current is SemanticExpression.Unary
            {
                Operator: "cast" or "bit_cast" or "int_convert" or "uint_convert" or "zero_extend" or "sign_extend",
                Operand: var inner
            })
            {
                current = inner;
            }

            switch (current)
            {
                case SemanticExpression.Field { IsStatic: false, Receiver: var recv }:
                    if (recv is null
                        || recv.Type is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer or TypeConstraint.Unknown
                        || IsPointerLikeManagedValue(recv.Type))
                    {
                        active.Clear();
                        return false;
                    }

                    current = recv;
                    continue;

                case SemanticExpression.ArrayElement element:
                    sawArrayElement = true;
                    var arr = element.Array;
                    while (arr is SemanticExpression.Unary
                    {
                        Operator: "cast" or "bit_cast" or "int_convert" or "uint_convert" or "zero_extend" or "sign_extend",
                        Operand: var arrInner
                    })
                    {
                        arr = arrInner;
                    }

                    if (arr.Type is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer or TypeConstraint.Unknown
                        || IsPointerLikeManagedValue(arr.Type)
                        || element.Array.Type is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer or TypeConstraint.Unknown
                        || IsPointerLikeManagedValue(element.Array.Type))
                    {
                        active.Clear();
                        return false;
                    }

                    arrayType ??= arr.Type;
                    current = arr;
                    continue;

                case SemanticExpression.Local loc:
                    if (loc.Type is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer or TypeConstraint.Unknown
                        || IsPointerLikeManagedValue(loc.Type))
                    {
                        active.Clear();
                        return false;
                    }

                    if (sawArrayElement && arrayType is TypeConstraint.ManagedReference)
                    {
                        return true;
                    }

                    if (loc.Type is TypeConstraint.ManagedValue)
                    {
                        active.RemoveAll(s => s.LocalId == loc.Id);
                        return true;
                    }

                    active.Clear();
                    return false;

                case SemanticExpression.Parameter param:
                    if (sawArrayElement
                        && arrayType is TypeConstraint.ManagedReference
                        && param.Type is not (TypeConstraint.ManagedByRef or TypeConstraint.NativePointer or TypeConstraint.Unknown)
                        && !IsPointerLikeManagedValue(param.Type))
                    {
                        return true;
                    }

                    active.Clear();
                    return false;

                case SemanticExpression.Field { IsStatic: true }:
                    if (sawArrayElement && arrayType is TypeConstraint.ManagedReference)
                    {
                        return true;
                    }

                    active.Clear();
                    return false;

                default:
                    active.Clear();
                    return false;
            }
        }
    }

    private static int? TryComputeExactLaneByteWidth(
        SemanticExpression value,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize) =>
        InferStructureReturnByteWidth(value.Type, fields, context, pointerSize);

    private static int ComputeLaneByteWidth(
        SemanticExpression value,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize)
    {
        var valType = value.Type;
        var laneWidth = TryComputeExactLaneByteWidth(value, fields, context, pointerSize)
            ?? InferValueByteWidth(valType);
        return Math.Max(1, laneWidth);
    }

    private static int ComputeStoreByteWidth(
        SemanticStatement.StoreIntrinsic store,
        int valueCount,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize)
    {
        var count = Math.Clamp(valueCount, 1, store.Arguments.Length);
        var total = 0;
        for (var i = 0; i < count; i++)
        {
            total += ComputeLaneByteWidth(store.Arguments[i], fields, context, pointerSize);
        }

        return Math.Max(1, total);
    }

    private static bool TryExtractStoreAddress(
        SemanticStatement.StoreIntrinsic store,
        JointAnalysisState state,
        out LinearAddress address,
        out int valueCount)
    {
        address = default;
        if (store.ValueCount > 0)
        {
            if (store.ValueCount >= store.Arguments.Length)
            {
                valueCount = 0;
                return false;
            }

            valueCount = store.ValueCount;
            var addrCount = store.Arguments.Length - store.ValueCount;
            if (addrCount > 2)
            {
                return false;
            }

            if (!state.TryResolveAddress(store.Arguments[store.ValueCount], out var baseAddr))
            {
                return false;
            }

            var disp = 0L;
            if (addrCount == 2 && !SemanticConstants.TryInt64(store.Arguments[store.ValueCount + 1], out disp))
            {
                return false;
            }

            address = baseAddr with { Offset = baseAddr.Offset + disp };
            return true;
        }

        if (store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out var trailingDisp))
        {
            valueCount = store.Arguments.Length - 2;
            if (!state.TryResolveAddress(store.Arguments[^2], out var baseAddr))
            {
                return false;
            }

            address = baseAddr with { Offset = baseAddr.Offset + trailingDisp };
            return true;
        }

        if (store.Arguments.Length >= 2)
        {
            valueCount = store.Arguments.Length - 1;
            if (!state.TryResolveAddress(store.Arguments[^1], out var baseAddr))
            {
                return false;
            }

            address = baseAddr;
            return true;
        }

        valueCount = 0;
        return false;
    }

    private static bool TryExtractLoadOrStoreAddress(
        ImmutableArray<SemanticExpression> args,
        bool isStore,
        JointAnalysisState state,
        out LinearAddress address)
    {
        address = default;
        var baseIdx = isStore ? 1 : 0;
        if (args.Length <= baseIdx)
        {
            return false;
        }

        if (!state.TryResolveAddress(args[baseIdx], out var baseAddr))
        {
            return false;
        }

        var disp = 0L;
        if (args.Length > baseIdx + 1)
        {
            if (!SemanticConstants.TryInt64(args[baseIdx + 1], out disp))
            {
                return false;
            }
        }

        address = baseAddr with { Offset = baseAddr.Offset + disp };
        return true;
    }

    private static SemanticExpression CoerceStoredValueToSlotType(
        SemanticExpression value,
        TypeConstraint slotType,
        EvidenceSet evidence)
    {
        if (IsBoolType(slotType) && SemanticConstants.TryInt64(value, out var intConst))
        {
            return new SemanticExpression.Constant(intConst != 0, slotType, evidence);
        }

        return value;
    }

    private static bool IsDirectByValueScalarOrSmallStruct(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Integer { Width: 1 or 8 or 16 or 32 or 64 } => true,
            TypeConstraint.Float => true,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "IntPtr" or "UIntPtr" } } => false,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" or "Byte" or "SByte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64" or "Single" or "Double" or "Char" } } => true,
            _ => false
        };

    private static bool IsBoolType(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: 1 }
            or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } };

    private static bool SameScalarKind(TypeConstraint left, TypeConstraint right) =>
        (IsBoolType(left) && IsBoolType(right))
        || (left is TypeConstraint.Float lf && right is TypeConstraint.Float rf && lf.Width == rf.Width)
        || (left is TypeConstraint.Integer li && right is TypeConstraint.Integer ri && li.Width == ri.Width);

    private static int InferValueByteWidth(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Integer { Width: var bits } => Math.Max(1, (bits + 7) / 8),
            TypeConstraint.Float { Width: var bits } => Math.Max(4, bits / 8),
            TypeConstraint.Enum { Underlying.Width: > 0 and var bits } => Math.Max(1, (bits + 7) / 8),
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" or "Byte" or "SByte" } } => 1,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int16" or "UInt16" or "Char" } } => 2,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int32" or "UInt32" or "Single" } } => 4,
            _ => 8
        };

    private static TypeConstraint BuildTypeConstraint(
        TypeKey type,
        IInstanceFieldLookup? fields,
        TypeKey context,
        EvidenceSet evidence) =>
        fields?.IsValueType(type, context) == false
            ? new TypeConstraint.ManagedReference(type, evidence)
            : new TypeConstraint.ManagedValue(type, evidence);

    private static int NextFreshLocalId(SemanticMethod method)
    {
        var max = 10000;
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                foreach (var node in SemanticExpressionWalk.All(stmt))
                {
                    if (node is SemanticExpression.Local local && local.Id >= max)
                    {
                        max = local.Id + 1;
                    }
                }
            }
        }

        return max;
    }

    private readonly record struct AffineFrameStoreEntry(
        SymAddr Address,
        int Width,
        SemanticExpression StoredValue,
        bool MayBeEscaped,
        HashSet<int> ReferencedLocals,
        HashSet<int> ReferencedParams);

    private static (SemanticMethod Method, int Folded) ForwardSymbolicAffineFrameLoads(JointAnalysisState state)
    {
        var method = state.Method;
        var pointerSize = state.AbiDescriptor.PointerSize;
        var singleDefs = state.SingleDefinitions;
        var context = method.Method.DeclaringType;

        bool IsEligibleSymbolicOrParamAddress(SymAddr addr, int accessBytes)
        {
            if (addr.Root is null)
            {
                return false;
            }

            switch (addr.Root.Kind)
            {
                case SymRootKind.FrameCanonical:
                case SymRootKind.AllocaBlock:
                    // 常量偏移栈帧与动态 alloca 已由上方字节级跨块转发处理；此处专门转发带符号线性项（如 `frame + 16 + (top << 2)`）的动态槽。
                    return !addr.Terms.IsDefaultOrEmpty;

                case SymRootKind.Param:
                {
                    if (addr.Root.Anchor is SemanticExpression.Parameter p)
                    {
                        // 原始指针/整型形参（如 `ehStackPtr : i64` / `void*`）或无法匹配任何实例字段的动态/原始偏移均可做精确转发。
                        if (p.Type is TypeConstraint.Integer or TypeConstraint.NativePointer or TypeConstraint.Unknown
                            || p.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "IntPtr" or "UIntPtr" } })
                        {
                            return true;
                        }

                        if (!addr.Terms.IsDefaultOrEmpty && !ManagedArrayType.IsArray(p.Type))
                        {
                            return true;
                        }

                        if (addr.Terms.IsDefaultOrEmpty
                            && addr.Root.Type is { } ownerType
                            && state.Fields is not null
                            && state.Fields.FindInstanceField(ownerType, addr.Displacement, context) is null
                            && !ManagedArrayType.IsArray(p.Type))
                        {
                            return true;
                        }

                        return false;
                    }

                    return true;
                }

                default:
                    _ = accessBytes;
                    return false;
            }
        }

        bool TryResolveMemorySymAddr(ImmutableArray<SemanticExpression> args, int addrStart, out SymAddr addr)
        {
            addr = default!;
            if (addrStart < 0 || addrStart >= args.Length || args.Length - addrStart > 2)
            {
                return false;
            }

            for (var i = addrStart; i < args.Length; i++)
            {
                if (EvaluationEffects.AnyObservable(args[i]))
                {
                    return false;
                }
            }

            if (!SymbolicAddressLattice.TryEvaluate(args[addrStart], state, out var baseAddr))
            {
                return false;
            }

            if (args.Length - addrStart == 1)
            {
                addr = baseAddr;
                return addr.Root is not null;
            }

            if (SymbolicAddressLattice.TryEvaluate(args[addrStart + 1], state, out var dispAddr)
                && SymbolicAddressLattice.Add(baseAddr, dispAddr) is { } combined
                && combined.Root is not null)
            {
                addr = combined;
                return true;
            }

            if (!EvaluationEffects.AnyObservable(args[addrStart + 1])
                && args[addrStart + 1].Type is TypeConstraint.Integer or TypeConstraint.Enum)
            {
                var canonIdx = SymbolicAddressLattice.CanonicalizeIndexScalar(args[addrStart + 1], pointerSize);
                var idxAddr = new SymAddr(null, 0, [new SymScaledTerm(1, new SymIndexVar(canonIdx))], KnownAlignment: 1);
                if (SymbolicAddressLattice.Add(baseAddr, idxAddr) is { } withIdx && withIdx.Root is not null)
                {
                    addr = withIdx;
                    return true;
                }
            }

            return false;
        }

        int? ExactStoreBytes(SemanticStatement.StoreIntrinsic s, SemanticExpression val)
        {
            if (s.AccessWidth is 1 or 2 or 4 or 8)
            {
                return s.AccessWidth;
            }

            return InferStructureReturnByteWidth(val.Type, state.Fields, context, pointerSize) is (1 or 2 or 4 or 8) and var b
                ? b
                : null;
        }

        int? ExactLoadBytes(SemanticExpression.RuntimeIntrinsic load)
        {
            if (load.AccessWidth is 1 or 2 or 4 or 8)
            {
                return load.AccessWidth;
            }

            return load.Type is not TypeConstraint.Unknown
                && InferStructureReturnByteWidth(load.Type, state.Fields, context, pointerSize) is (1 or 2 or 4 or 8) and var b
                    ? b
                    : null;
        }

        void CollectDependencies(SymAddr addr, SemanticExpression val, HashSet<int> locals, HashSet<int> parameters)
        {
            void ScanExpr(SemanticExpression expr)
            {
                foreach (var n in SemanticExpressionWalk.All(expr))
                {
                    if (n is SemanticExpression.Local loc)
                    {
                        if (locals.Add(loc.Id) && singleDefs.TryGetValue(loc.Id, out var def))
                        {
                            ScanExpr(def);
                        }
                    }
                    else if (n is SemanticExpression.Parameter p)
                    {
                        parameters.Add(p.Index);
                    }
                }
            }

            if (addr.Root?.Anchor is { } anchor)
            {
                ScanExpr(anchor);
            }

            foreach (var term in addr.Terms)
            {
                ScanExpr(term.Variable.CanonicalExpr);
            }

            ScanExpr(val);
        }

        static bool NonOverlappingInSamePartition(in AffineFrameStoreEntry entry, SymAddr otherAddr, int otherBytes)
        {
            if (entry.Address.Root is null || otherAddr.Root is null)
            {
                return false;
            }

            var eKind = entry.Address.Root.Kind;
            var oKind = otherAddr.Root.Kind;

            // 固定栈帧与动态 alloca 根彼此以及与非逃逸情况下的调用方形参缓冲天然不相交
            if ((eKind is SymRootKind.FrameCanonical or SymRootKind.AllocaBlock)
                && (oKind is SymRootKind.FrameCanonical or SymRootKind.AllocaBlock))
            {
                if (!entry.Address.Root.SameRoot(otherAddr.Root))
                {
                    return true;
                }

                return entry.Address.TryConstantDifference(otherAddr, out var dist)
                    && (dist + entry.Width <= 0 || otherBytes <= dist);
            }

            if (eKind is SymRootKind.FrameCanonical or SymRootKind.AllocaBlock && oKind == SymRootKind.Param)
            {
                return !entry.MayBeEscaped;
            }

            if (eKind == SymRootKind.Param && oKind is SymRootKind.FrameCanonical or SymRootKind.AllocaBlock)
            {
                return true;
            }

            if (eKind == SymRootKind.Param && oKind == SymRootKind.Param)
            {
                // 同一指针形参按精确字节差判别；不同指针形参在 C/C++ ABI 下可能指向同一缓冲，保守失效。
                return entry.Address.Root.SameRoot(otherAddr.Root)
                    && entry.Address.TryConstantDifference(otherAddr, out var dist)
                    && (dist + entry.Width <= 0 || otherBytes <= dist);
            }

            return false;
        }

        var folded = 0;
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            DecompilerCancellation.Current.ThrowIfCancellationRequested();
            var hasStore = false;
            var hasLoadUnknown = false;
            for (var si = 0; si < block.Statements.Length; si++)
            {
                var s = block.Statements[si];
                if (s is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" })
                {
                    hasStore = true;
                }

                if (hasStore && !hasLoadUnknown)
                {
                    foreach (var n in SemanticExpressionWalk.All(s))
                    {
                        if (n is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadUnknown })
                        {
                            hasLoadUnknown = true;
                            break;
                        }
                    }
                }
            }

            if (!hasStore || !hasLoadUnknown)
            {
                continue;
            }

            var active = new List<AffineFrameStoreEntry>();
            ImmutableArray<SemanticStatement>.Builder? builder = null;

            SemanticExpression RewriteAffineReads(SemanticExpression expr)
            {
                if (active.Count == 0)
                {
                    return expr;
                }

                if (expr is SemanticExpression.RuntimeIntrinsic
                    {
                        Kind: SemanticIntrinsicKind.LoadUnknown,
                        Arguments.Length: 1 or 2,
                        Operation: null,
                        StructureReturn: null,
                        MarksReference: false
                    } load
                    && !FrameByteIntervals.IsVolatileOrAcquireLoad(load)
                    && ExactLoadBytes(load) is { } loadBytes
                    && TryResolveMemorySymAddr(load.Arguments, 0, out var loadAddr)
                    && IsEligibleSymbolicOrParamAddress(loadAddr, loadBytes))
                {
                    for (var i = active.Count - 1; i >= 0; i--)
                    {
                        var entry = active[i];
                        if (entry.Width == loadBytes
                            && entry.Address.SameAddress(loadAddr)
                            && IsCompatibleSymbolicForwardValue(entry.StoredValue, load.Type, loadBytes, state.Fields, context, pointerSize, load.Evidence, out var forwarded))
                        {
                            folded++;
                            return forwarded;
                        }
                    }
                }

                return expr;
            }

            for (var idx = 0; idx < block.Statements.Length; idx++)
            {
                var stmt = block.Statements[idx];
                var nextStmt = stmt;
                if (active.Count > 0)
                {
                    if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } storeStmt)
                    {
                        var valCount = storeStmt.KnownAddressStart ?? (storeStmt.Name == "store.unknown" ? 1 : FrameByteIntervals.ValueOperandCount(storeStmt));
                        valCount = Math.Clamp(valCount, 0, storeStmt.Arguments.Length);
                        ImmutableArray<SemanticExpression>.Builder? argBuilder = null;
                        for (var a = 0; a < valCount; a++)
                        {
                            var mapped = SemanticExpressionRewrite.Expression(storeStmt.Arguments[a], RewriteAffineReads);
                            if (!ReferenceEquals(mapped, storeStmt.Arguments[a]))
                            {
                                argBuilder ??= storeStmt.Arguments.ToBuilder();
                                argBuilder[a] = mapped;
                            }
                        }

                        if (argBuilder is not null)
                        {
                            nextStmt = storeStmt with { Arguments = argBuilder.MoveToImmutable() };
                        }
                    }
                    else if (!StatementMayMutateOrClobberFrame(stmt))
                    {
                        nextStmt = SemanticExpressionRewrite.Statement(stmt, RewriteAffineReads);
                    }
                }

                if (!ReferenceEquals(nextStmt, stmt))
                {
                    builder ??= block.Statements.ToBuilder();
                    builder[idx] = nextStmt;
                }

                if (nextStmt is SemanticStatement.MemoryFence)
                {
                    active.Clear();
                    continue;
                }

                var writes = SemanticVariableWrites.Of(nextStmt);
                if (writes.Locals.Count > 0 || writes.Parameters.Count > 0)
                {
                    active.RemoveAll(e =>
                        e.ReferencedLocals.Overlaps(writes.Locals)
                        || e.ReferencedParams.Overlaps(writes.Parameters));
                }

                // 托管字段或数组元素写入可能与指针形参别名，但不影响未逃逸的本地栈帧
                if (nextStmt is SemanticStatement.Assign { Target: not (SemanticExpression.Local or SemanticExpression.Parameter) })
                {
                    active.RemoveAll(e => e.Address.Root?.Kind == SymRootKind.Param || e.MayBeEscaped);
                }

                if (nextStmt is SemanticStatement.StoreIntrinsic store)
                {
                    var valCount = store.KnownAddressStart ?? (UnifiedMemoryFacts.StoreBaseIndex(store) ?? 1);
                    if (store.Name is "store.unknown" or "store.compound"
                        && store.ZeroFrom == 0
                        && valCount == 1
                        && store.Arguments.Length is 2 or 3
                        && TryResolveMemorySymAddr(store.Arguments, 1, out var storeAddr)
                        && ExactStoreBytes(store, store.Arguments[0]) is { } storeBytes
                        && IsEligibleSymbolicOrParamAddress(storeAddr, storeBytes))
                    {
                        active.RemoveAll(e => !NonOverlappingInSamePartition(in e, storeAddr, storeBytes));
                        var unwrappedVal = store.Arguments[0] is SemanticExpression.Local tlLoc && state.SingleDefinitions.TryGetValue(tlLoc.Id, out var tlDef)
                            ? tlDef
                            : store.Arguments[0];
                        var isTlsCanary = storeAddr.Root?.Kind == SymRootKind.FrameCanonical
                            && unwrappedVal is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var tlsB, ..] }
                            && SemanticExpressionWalk.All(tlsB is SemanticExpression.Local tbL && state.SingleDefinitions.TryGetValue(tbL.Id, out var tbD) ? tbD : tlsB)
                                .Any(n => n is SemanticExpression.RuntimeIntrinsic ri && (ri.Name == "arm64.mrs" || ri.Name.StartsWith("arm64.mrs.", StringComparison.Ordinal)));
                        if (!isTlsCanary
                            && store.Arguments[0] is SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter
                            && store.Arguments[0].Type is not TypeConstraint.ManagedByRef)
                        {
                            var depLocals = new HashSet<int>();
                            var depParams = new HashSet<int>();
                            CollectDependencies(storeAddr, store.Arguments[0], depLocals, depParams);
                            var escaped = storeAddr.Root?.Kind == SymRootKind.FrameCanonical
                                && (state.MemorySsa?.StackAnalysis?.EscapeRanges.IsDefaultOrEmpty == false);
                            active.Add(new AffineFrameStoreEntry(storeAddr, storeBytes, store.Arguments[0], escaped, depLocals, depParams));
                        }
                    }
                    else if (valCount >= 1
                        && valCount < store.Arguments.Length
                        && store.Arguments.Length - valCount <= 2
                        && TryResolveMemorySymAddr(store.Arguments, valCount, out var otherAddr))
                    {
                        var otherBytes = Math.Max(1, FrameByteIntervals.ConservativeStoreWidth(store, pointerSize: pointerSize));
                        active.RemoveAll(e => !NonOverlappingInSamePartition(in e, otherAddr, otherBytes));
                    }
                    else
                    {
                        active.Clear();
                    }

                    continue;
                }

                if (StatementMayMutateOrClobberFrame(nextStmt))
                {
                    active.Clear();
                }
            }

            if (builder is not null)
            {
                rewrittenBlocks[block.Id] = block with { Statements = builder.ToImmutable() };
            }
        }

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewrittenBlocks), folded);
    }

    private static bool IsCompatibleSymbolicForwardValue(
        SemanticExpression stored,
        TypeConstraint loadType,
        int byteWidth,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize,
        EvidenceSet evidence,
        out SemanticExpression forwarded)
    {
        forwarded = stored;
        if (loadType is TypeConstraint.Unknown)
        {
            return true;
        }

        var normStored = NormalizeSlotScalarType(stored.Type, pointerSize);
        var normLoad = NormalizeSlotScalarType(loadType, pointerSize);
        if (stored is SemanticExpression.Constant { Value: not (float or double) } c
            && normLoad is TypeConstraint.Integer { Width: var targetBits }
            && SemanticConstants.TryInt64(c, out var intBits))
        {
            forwarded = targetBits == 1
                ? new SemanticExpression.Constant(intBits != 0, loadType, evidence)
                : c with { Type = loadType, Evidence = evidence };
            return true;
        }

        if (normStored is TypeConstraint.Integer sInt && normLoad is TypeConstraint.Integer lInt)
        {
            if (sInt.Width == lInt.Width)
            {
                if (sInt.Signedness != lInt.Signedness && lInt.Signedness != Signedness.Unknown)
                {
                    forwarded = new SemanticExpression.Unary("cast", stored, loadType, evidence);
                }

                return true;
            }

            return false;
        }

        if (normStored is TypeConstraint.Float sFloat && normLoad is TypeConstraint.Float lFloat)
        {
            return sFloat.Width == lFloat.Width;
        }

        if (InferStructureReturnByteWidth(stored.Type, fields, context, pointerSize) == byteWidth
            && InferStructureReturnByteWidth(loadType, fields, context, pointerSize) == byteWidth
            && AccessPathTyping.Fits(stored.Type, loadType))
        {
            return true;
        }

        return false;
    }
}
