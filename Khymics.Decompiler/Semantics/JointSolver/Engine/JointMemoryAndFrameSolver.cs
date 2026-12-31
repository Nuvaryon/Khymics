using System.Collections.Immutable;
using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>
/// 统一四域联立求解器之【内存、栈帧、动态 Alloca 与堆字段字节前递子引擎】：
/// 在 <see cref="JointAnalysisState"/>（<c>Base</c> + <c>ByteSpan</c>）与 <see cref="PartitionByteStoreMap"/>（<c>BitExpr</c> + <c>TypeLattice</c>）上联立完成：
/// <list type="number">
/// <item><see cref="ByteExactFrameAndAllocaForwarder"/>：任意深度 <c>DynamicAlloca</c> 链提升、FGS 指针实参槽提升与实时 <see cref="BytePartitionedMemorySsa"/> 穿透前递；</item>
/// <item>支配链与块内字节精确前递：把对非逃逸 <c>StaticFrame</c> / <c>DynamicAlloca</c> / <c>HeapObject</c> 的
/// <c>store.unknown</c>、<c>Unsafe.CopyBlock*</c>/<c>memcpy</c>、<c>Unsafe.InitBlock*</c>/<c>memset</c> 写入精确前递至后续 <c>load.unknown</c>（含 <c>CoveringSlice</c> 位切片提取），
/// 并自动提升未逃逸的独立 <c>StaticFrame(root, offset)</c> 临时缓冲区（根治 <c>DictionaryUtils</c> 中 <c>CopyBlockUnaligned + load.unknown(num, -12L)</c> 与闭包栈临时槽残留）；</item>
/// <item>有类型及开放泛型 <c>HeapObject</c> 原始偏移读写解析：利用元数据偏移表与 <c>FindClassFieldByIndex</c> + <c>ObjectHeaderSize</c>
/// 将 <c>store.unknown(val, displayObj, 16L)</c> / <c>load.unknown(displayObj, 16L)</c> 直接还原为托管字段读写，
/// 彻底阻断 FGS 闭包显示类因原始偏移存储未能具名化而演化为“未定义局部值”。</item>
/// </list>
/// </summary>
internal static partial class JointMemoryAndFrameSolver
{
    private sealed record NoOpMemoEntry(
        IInstanceFieldLookup? Fields,
        IAbiLayoutClassifier? Abi,
        BytePartitionedMemorySsa? MemorySsa);

    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<SemanticMethod, NoOpMemoEntry> s_noOpMemo = new();

    public static (SemanticMethod Method, int Folded) Apply(
        SemanticMethod method,
        IInstanceFieldLookup? fields,
        IAbiLayoutClassifier? abi,
        BytePartitionedMemorySsa? memorySsa = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (s_noOpMemo.TryGetValue(method, out var cachedNoOp)
            && ReferenceEquals(cachedNoOp.Fields, fields)
            && ReferenceEquals(cachedNoOp.Abi, abi)
            && ReferenceEquals(cachedNoOp.MemorySsa, memorySsa))
        {
            return (method, 0);
        }
        var current = FrameAndByteIntervalLattice.RemoveStackProtector(method);
        var totalFolded = ReferenceEquals(current, method) ? 0 : 1;

        // 0. 提前将 `ModF(x, sp + off)` / `call.modf` 降层为帧写，使其直接进入本趟字节精确前递与死帧写清扫
        var (afterModf, modfFolded) = FrameAndByteIntervalLattice.LowerResidualArm64AndMathIntrinsics(current, fields, lowerBitfieldInserts: false);
        if (modfFolded > 0)
        {
            current = afterModf;
            totalFolded += modfFolded;
        }

        if (fields is not null)
        {
            var (afterCopies, copyFolded) = FrameAndByteIntervalLattice.FoldValueTypeBlockCopies(current, fields);
            if (copyFolded > 0)
            {
                current = afterCopies;
                totalFolded += copyFolded;
            }
        }

        var primFolded = 0;
        var afterPrimRecv = FrameAndByteIntervalLattice.ForwardPrimitiveFrameReceiverCalls(
            current,
            fields,
            SemanticDefinitions.Collect(current),
            SemanticLayoutHelper.ResolvePointerSize(current, fields, abi),
            ref primFolded);
        if (primFolded > 0)
        {
            current = afterPrimRecv;
            totalFolded += primFolded;
        }

        // 1. 先跑动态 Alloca 链提升、FGS 指针实参槽提升与 MemorySSA 到达存储前递
        var state = JointAnalysisState.Build(current, fields, abi, memorySsa);
        var (afterAlloca, allocaFolded) = ByteExactFrameAndAllocaForwarder.Apply(state);
        if (allocaFolded > 0)
        {
            current = IncrementalJointWorklist.PruneDeadPureLocalsIncremental(afterAlloca).Method;
            totalFolded += allocaFolded;
            state = JointAnalysisState.Build(current, fields, abi, memorySsa);
        }

        // 2. 有类型与开放泛型 HeapObject（含 FGS DisplayClass<T>）原始偏移读写具名化
        if (fields is not null)
        {
            var (afterHeapFields, heapFolded) = ResolveHeapObjectRawAccesses(state);
            if (heapFolded > 0)
            {
                current = afterHeapFields;
                totalFolded += heapFolded;
                state = JointAnalysisState.Build(current, fields, abi, memorySsa);
            }
        }

        // 2b. 针对含 stackalloc (DynamicAlloca) 方法中经帧基址偏移 `num - K` 寻址的 16B Span<T>/ReadOnlySpan<T> 复合栈槽
        // （如 `store.compound(ptr, len, num, -40L); (num - 40).CopyTo(dst);`），统一提升为闭合 Span<T> 局部。
        var (afterSpanFrameSlots, promotedSpanSlots) = PromoteSpanCompoundFrameSlots(state);
        if (promotedSpanSlots > 0)
        {
            current = IncrementalJointWorklist.PruneDeadPureLocalsIncremental(afterSpanFrameSlots).Method;
            totalFolded += promotedSpanSlots;
            state = JointAnalysisState.Build(current, fields, abi, memorySsa);
        }

        // 3. 分区字节存储映像（store.unknown / store.compound / CopyBlock* / InitBlock* -> load.unknown）支配前递 + 死临时帧写清理
        var (afterByteForward, byteFolded) = ForwardByteSpanStoresAndCleanScratch(state);
        if (byteFolded > 0)
        {
            current = IncrementalJointWorklist.PruneDeadPureLocalsIncremental(afterByteForward).Method;
            totalFolded += byteFolded;
        }

        // 3b. 分段值类型存储归并（置于原始堆字段具名化与死临时帧写清理之后，避免将已归并的整颗 `store.unknown(src, dst, off)` 二次计数或误作死帧槽清扫）
        if (fields is not null)
        {
            var (afterPiecewise, pwFolded) = CoalescePiecewiseStructStores(current, fields);
            if (pwFolded > 0)
            {
                current = afterPiecewise;
                totalFolded += pwFolded;
            }

            var (afterSubPairSplit, subPairFolded) = DecomposeResidualSubStructPairCopies(current, fields);
            if (subPairFolded > 0)
            {
                current = afterSubPairSplit;
                totalFolded += subPairFolded;
            }

            var (afterSub16Split, sub16Folded) = DecomposeResidualSubStruct16ByteCopies(current, fields);
            if (sub16Folded > 0)
            {
                current = afterSub16Split;
                totalFolded += sub16Folded;
            }
        }

        // 4. Span<T> / ReadOnlySpan<T> 栈槽复合写入（store.compound(ptr, len, spanLocal)）直接收敛为两通道 Span 构造赋值，
        // 并清理已提升为托管值/引用局部上的死栈帧地址初始化（如 `span = sp#0 - 96`）。
        var (afterSpanStores, spanFolded) = FoldSpanCompoundStores(current);
        if (spanFolded > 0)
        {
            current = IncrementalJointWorklist.PruneDeadPureLocalsIncremental(afterSpanStores).Method;
            totalFolded += spanFolded;
        }

        var (afterPromotedScaffolding, scaffoldingCleaned) = DropDeadPromotedFrameAddressScaffolding(current);
        if (scaffoldingCleaned > 0)
        {
            current = afterPromotedScaffolding;
            totalFolded += scaffoldingCleaned;
        }

        if (totalFolded == 0 && ReferenceEquals(current, method))
        {
            s_noOpMemo.AddOrUpdate(method, new NoOpMemoEntry(fields, abi, memorySsa));
        }

        return (current, totalFolded);
    }

    private static (SemanticMethod Method, int Folded) PromoteSpanCompoundFrameSlots(JointAnalysisState state)
    {
        if (state.AbiDescriptor.PointerSize != 8)
        {
            return (state.Method, 0);
        }

        var method = state.Method;
        var compoundWriteSlots = new HashSet<(int RootId, long Offset)>();
        var lane0WriteSlots = new HashSet<(int RootId, long Offset)>();
        var lane1WriteSlots = new HashSet<(int RootId, long Offset)>();
        var spanSlotTypes = new Dictionary<(int RootId, long Offset), TypeKey?>();
        var disqualifiedRoots = new HashSet<int>();
        var allFrameWrites = new List<(int RootId, long WriteOffset, int WriteLength, bool IsTwoValCompound, SemanticExpression? SingleValue)>();
        var allowedAddressExprs = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);

        static bool IsClosedConcreteSpanKey(TypeKey key) =>
            ArrayAddressing.IsSpanType(key)
            && key.Arguments.Length == 1
            && AbiTypeKeys.IsFullyBound(key.Arguments[0])
            && !(key.Arguments[0].Namespace == "System" && key.Arguments[0].Name == "Object");

        static bool IsValidSpanPointerLaneValue(SemanticExpression val) =>
            val.Type is not (TypeConstraint.Float
                or TypeConstraint.Enum
                or TypeConstraint.Integer { Width: > 0 and < 64 });

        static bool IsValidSpanLengthLaneValue(SemanticExpression val) =>
            val.Type is TypeConstraint.Integer { Width: 32 or 64 } or TypeConstraint.Unknown;

        void RecordSpanSlotUse(SemanticExpression addrExpr, TypeKey spanKey)
        {
            if (!IsClosedConcreteSpanKey(spanKey)
                || !state.TryResolveAddress(addrExpr, out var linear)
                || linear.Kind != LinearAddressKind.StaticFrame)
            {
                return;
            }

            var key = (linear.RootId, linear.Offset);
            allowedAddressExprs.Add(addrExpr);
            RecordSpanSlotType(key, spanKey);
        }

        void RecordSpanSlotType((int RootId, long Offset) key, TypeKey spanKey)
        {
            if (!IsClosedConcreteSpanKey(spanKey))
            {
                return;
            }

            if (!spanSlotTypes.TryGetValue(key, out var existing))
            {
                spanSlotTypes[key] = spanKey;
            }
            else if (existing is not null && !existing.Value.Equals(spanKey))
            {
                if (TypeKey.SameDefinition(existing.Value, spanKey))
                {
                    spanSlotTypes[key] = null;
                }
                else if (existing.Value.Arguments.Length == 1
                    && spanKey.Arguments.Length == 1
                    && existing.Value.Arguments[0].Equals(spanKey.Arguments[0]))
                {
                    // Span<T> 与 ReadOnlySpan<T> 同元素类型复用槽位时优先保留可写 Span<T>
                    if (spanKey.Name == "Span`1")
                    {
                        spanSlotTypes[key] = spanKey;
                    }
                }
                else
                {
                    spanSlotTypes[key] = null;
                }
            }
        }

        var fields = state.Fields;
        var context = method.Method.DeclaringType;

        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.StoreIntrinsic store)
                {
                    if (TrySplitTwoValueCompoundStoreOperands(store, out var cVal0, out var cVal1, out var cBase, out var cDisp)
                        && state.TryResolveAddress(cBase, out var cLinear)
                        && cLinear.Kind == LinearAddressKind.StaticFrame)
                    {
                        var off = cLinear.Offset + cDisp;
                        compoundWriteSlots.Add((cLinear.RootId, off));
                        allFrameWrites.Add((cLinear.RootId, off, 16, true, null));
                        allowedAddressExprs.Add(cBase);
                        if (TryInferSpanKeyFromCompoundLanes(cVal0, cVal1, state, out var inferredSpanKey))
                        {
                            RecordSpanSlotType((cLinear.RootId, off), inferredSpanKey);
                        }
                    }
                    else if (store.Name == "store.unknown"
                        && TrySplitSingleValueStoreOperands(store, out var sVal, out var sBase, out var sDisp)
                        && state.TryResolveAddress(sBase, out var sLinear)
                        && sLinear.Kind == LinearAddressKind.StaticFrame)
                    {
                        var w = store.AccessWidth > 0
                            ? store.AccessWidth
                            : ArrayAddressing.IsSpanValue(sVal.Type)
                                ? 8
                                : BitSliceAlgebra.EstimateByteWidth(sVal.Type, fields, context, 8) ?? 8;
                        var writeOff = sLinear.Offset + sDisp;
                        allFrameWrites.Add((sLinear.RootId, writeOff, Math.Max(w, 1), false, sVal));
                        if (w == 8 && IsValidSpanPointerLaneValue(sVal))
                        {
                            lane0WriteSlots.Add((sLinear.RootId, writeOff));
                        }

                        if (w is 4 or 8 && IsValidSpanLengthLaneValue(sVal))
                        {
                            lane1WriteSlots.Add((sLinear.RootId, writeOff - 8));
                        }
                    }
                    else
                    {
                        var valCount = FrameByteIntervals.ValueOperandCount(store);
                        var addrIdx = valCount > 0 && valCount < store.Arguments.Length ? valCount : 1;
                        if (addrIdx < store.Arguments.Length
                            && state.TryResolveAddress(store.Arguments[addrIdx], out var unkLinear)
                            && unkLinear.Kind == LinearAddressKind.StaticFrame)
                        {
                            disqualifiedRoots.Add(unkLinear.RootId);
                        }
                    }
                }
                else if (TryMatchBlockMemoryWrite(stmt, state, fields, context, 8, out var bDst, out var bBytes, out _, out _)
                    && bDst.Kind == LinearAddressKind.StaticFrame)
                {
                    if (bBytes <= 0)
                    {
                        disqualifiedRoots.Add(bDst.RootId);
                    }
                    else
                    {
                        allFrameWrites.Add((bDst.RootId, bDst.Offset, bBytes, false, null));
                    }
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.Call call)
                    {
                        if (call.Receiver is { } recv
                            && call.Method is { DeclaringType: var decl })
                        {
                            if (IsClosedConcreteSpanKey(decl))
                            {
                                RecordSpanSlotUse(recv, decl);
                            }
                            else if (ArrayAddressing.IsSpanType(decl))
                            {
                                if (TryInferClosedSpanFromPeerCallArguments(call, decl, out var closedDecl))
                                {
                                    RecordSpanSlotUse(recv, closedDecl);
                                }
                                else if (state.TryResolveAddress(recv, out var openRecvLin)
                                    && openRecvLin.Kind == LinearAddressKind.StaticFrame)
                                {
                                    // 开放 Span`1 / ReadOnlySpan`1 实例方法调用（如 get_IsEmpty / get_Length / Clear）：
                                    // 虽不单独决定元素类型 T，但合法访问该 16B Span 栈槽，不应在别名检查中自我淘汰。
                                    allowedAddressExprs.Add(recv);
                                }
                            }
                        }

                        if (!call.ParameterTypes.IsDefaultOrEmpty)
                        {
                            var limit = Math.Min(call.Arguments.Length, call.ParameterTypes.Length);
                            for (var i = 0; i < limit; i++)
                            {
                                if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef { Type: { } pKey }
                                    && IsClosedConcreteSpanKey(pKey))
                                {
                                    RecordSpanSlotUse(call.Arguments[i], pKey);
                                }
                            }
                        }
                    }
                }
            }
        }

        if (spanSlotTypes.Count == 0
            || (compoundWriteSlots.Count == 0 && (lane0WriteSlots.Count == 0 || lane1WriteSlots.Count == 0)))
        {
            return (method, 0);
        }

        var candidates = new Dictionary<(int RootId, long Offset), TypeKey>();
        foreach (var (slot, maybeKey) in spanSlotTypes)
        {
            if (maybeKey is not { } spanKey
                || disqualifiedRoots.Contains(slot.RootId)
                || !(compoundWriteSlots.Contains(slot)
                    || (lane0WriteSlots.Contains(slot) && lane1WriteSlots.Contains(slot))))
            {
                continue;
            }

            var targetSpan = new ByteInterval(slot.Offset, 16);
            var writeConflict = false;
            foreach (var (wRoot, wOffset, wLength, isCompound, singleVal) in allFrameWrites)
            {
                if (wRoot != slot.RootId || !new ByteInterval(wOffset, wLength).Overlaps(targetSpan))
                {
                    continue;
                }

                var validCompound = isCompound && wOffset == slot.Offset && wLength == 16;
                var validLane0 = !isCompound && singleVal is not null && wOffset == slot.Offset && wLength == 8 && IsValidSpanPointerLaneValue(singleVal);
                var validLane1 = !isCompound && singleVal is not null && wOffset == slot.Offset + 8 && wLength is 4 or 8 && IsValidSpanLengthLaneValue(singleVal);
                if (!validCompound && !validLane0 && !validLane1)
                {
                    writeConflict = true;
                    break;
                }
            }

            if (!writeConflict)
            {
                candidates[slot] = spanKey;
            }
        }

        if (candidates.Count == 0)
        {
            return (method, 0);
        }

        // 检查是否存在任何未授权重叠地址引用，并同步登记所有落在该 16B Span 栈槽 +0 / +8 通道上的 load.unknown 与整槽 load.compound。
        var allowedSlotLaneLoads = new Dictionary<SemanticExpression.RuntimeIntrinsic, ((int RootId, long Offset) Slot, int Lane)>(ReferenceEqualityComparer.Instance);
        var allowedSlotWholeLoads = new Dictionary<SemanticExpression.RuntimeIntrinsic, (int RootId, long Offset)>(ReferenceEqualityComparer.Instance);

        void DisqualifyRoot(int rootId)
        {
            foreach (var slot in candidates.Keys.ToArray())
            {
                if (slot.RootId == rootId)
                {
                    candidates.Remove(slot);
                }
            }
        }

        void DisqualifyOverlapping(int rootId, long offset, int width)
        {
            var probe = new ByteInterval(offset, Math.Max(width, 1));
            foreach (var slot in candidates.Keys.ToArray())
            {
                if (slot.RootId == rootId && new ByteInterval(slot.Offset, 16).Overlaps(probe))
                {
                    candidates.Remove(slot);
                }
            }
        }

        void ValidateExprTree(SemanticExpression expr)
        {
            if (allowedAddressExprs.Contains(expr))
            {
                return;
            }

            if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: var loadArgs } load)
            {
                if (!FrameByteIntervals.IsVolatileOrAcquireLoad(load)
                    && TrySplitLoadAddressOperands(loadArgs, out var lBase, out var lDisp)
                    && state.TryResolveAddress(lBase, out var lLin)
                    && lLin.Kind == LinearAddressKind.StaticFrame)
                {
                    var loadOff = lLin.Offset + lDisp;
                    var readW = InferReadWidth(load, fields, context, 8);
                    var probe = new ByteInterval(loadOff, Math.Max(readW, 1));
                    foreach (var slot in candidates.Keys.ToArray())
                    {
                        if (slot.RootId != lLin.RootId || !new ByteInterval(slot.Offset, 16).Overlaps(probe))
                        {
                            continue;
                        }

                        if (loadOff == slot.Offset && readW is 0 or 8)
                        {
                            allowedSlotLaneLoads[load] = (slot, 0);
                        }
                        else if (loadOff == slot.Offset + 8 && readW is 0 or 4 or 8)
                        {
                            allowedSlotLaneLoads[load] = (slot, 1);
                        }
                        else
                        {
                            candidates.Remove(slot);
                        }
                    }

                    return;
                }

                if (loadArgs.Length > 0
                    && state.TryResolveAddress(loadArgs[0], out var dynLin)
                    && dynLin.Kind == LinearAddressKind.StaticFrame)
                {
                    DisqualifyRoot(dynLin.RootId);
                }
            }
            else if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: var cLoadArgs } cLoad)
            {
                if (!FrameByteIntervals.IsVolatileOrAcquireLoad(cLoad)
                    && TrySplitLoadAddressOperands(cLoadArgs, out var clBase, out var clDisp)
                    && state.TryResolveAddress(clBase, out var clLin)
                    && clLin.Kind == LinearAddressKind.StaticFrame)
                {
                    var loadOff = clLin.Offset + clDisp;
                    var readW = cLoad.AccessWidth > 0 ? cLoad.AccessWidth : 16;
                    var probe = new ByteInterval(loadOff, Math.Max(readW, 1));
                    foreach (var slot in candidates.Keys.ToArray())
                    {
                        if (slot.RootId != clLin.RootId || !new ByteInterval(slot.Offset, 16).Overlaps(probe))
                        {
                            continue;
                        }

                        if (loadOff == slot.Offset && readW == 16)
                        {
                            allowedSlotWholeLoads[cLoad] = slot;
                        }
                        else
                        {
                            candidates.Remove(slot);
                        }
                    }

                    return;
                }

                if (cLoadArgs.Length > 0
                    && state.TryResolveAddress(cLoadArgs[0], out var dynCLin)
                    && dynCLin.Kind == LinearAddressKind.StaticFrame)
                {
                    DisqualifyRoot(dynCLin.RootId);
                }
            }

            if (expr is SemanticExpression.Call callExpr)
            {
                if (callExpr.Receiver is { } cRecv && !allowedAddressExprs.Contains(cRecv))
                {
                    if (state.TryResolveAddress(cRecv, out var rAddr) && rAddr.Kind == LinearAddressKind.StaticFrame)
                    {
                        if (TryKnownStructReceiverBytes(callExpr.Method?.DeclaringType, fields, context) is > 0 and var rBytes)
                        {
                            DisqualifyOverlapping(rAddr.RootId, rAddr.Offset, rBytes);
                        }
                        else
                        {
                            DisqualifyRoot(rAddr.RootId);
                        }
                    }
                    else
                    {
                        ValidateExprTree(cRecv);
                    }
                }

                if (callExpr.StructureReturn is { } cSret)
                {
                    if (state.TryResolveAddress(cSret, out var sAddr) && sAddr.Kind == LinearAddressKind.StaticFrame)
                    {
                        if (BitSliceAlgebra.EstimateByteWidth(callExpr.Type, fields, context, 8) is > 0 and var sBytes)
                        {
                            DisqualifyOverlapping(sAddr.RootId, sAddr.Offset, sBytes);
                        }
                        else
                        {
                            DisqualifyRoot(sAddr.RootId);
                        }
                    }
                    else
                    {
                        ValidateExprTree(cSret);
                    }
                }

                for (var idx = 0; idx < callExpr.Arguments.Length; idx++)
                {
                    var cArg = callExpr.Arguments[idx];
                    if (allowedAddressExprs.Contains(cArg))
                    {
                        continue;
                    }

                    if (state.TryResolveAddress(cArg, out var aAddr) && aAddr.Kind == LinearAddressKind.StaticFrame)
                    {
                        var pType = !callExpr.ParameterTypes.IsDefaultOrEmpty && idx < callExpr.ParameterTypes.Length
                            ? callExpr.ParameterTypes[idx]
                            : null;
                        if (TryKnownByRefParameterBytes(pType, fields, context) is > 0 and var aBytes)
                        {
                            DisqualifyOverlapping(aAddr.RootId, aAddr.Offset, aBytes);
                        }
                        else
                        {
                            DisqualifyRoot(aAddr.RootId);
                        }
                    }
                    else
                    {
                        ValidateExprTree(cArg);
                    }
                }

                if (callExpr.HiddenMethodInfo is { } cHidden)
                {
                    ValidateExprTree(cHidden);
                }

                return;
            }

            if (state.TryResolveAddress(expr, out var addr) && addr.Kind == LinearAddressKind.StaticFrame)
            {
                // 未授权的帧地址逃逸（例如传给未知调用、作为普通指针运算或写入内存）直接淘汰整个帧根，确保 100% 别名安全。
                DisqualifyRoot(addr.RootId);
                return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expr))
            {
                ValidateExprTree(child);
            }
        }

        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local targetLoc }
                    && state.LocalAddresses.TryGetValue(targetLoc.Id, out var defLinear)
                    && defLinear.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca)
                {
                    continue;
                }

                if (stmt is SemanticStatement.StoreIntrinsic st)
                {
                    if (TrySplitTwoValueCompoundStoreOperands(st, out var sv0, out var sv1, out var sBase, out _)
                        && state.TryResolveAddress(sBase, out var stLin)
                        && stLin.Kind == LinearAddressKind.StaticFrame)
                    {
                        ValidateExprTree(sv0);
                        ValidateExprTree(sv1);
                        continue;
                    }

                    if (st.Name == "store.unknown"
                        && TrySplitSingleValueStoreOperands(st, out var sVal, out var suBase, out var suDisp)
                        && state.TryResolveAddress(suBase, out var suLin)
                        && suLin.Kind == LinearAddressKind.StaticFrame)
                    {
                        var w = st.AccessWidth > 0
                            ? st.AccessWidth
                            : ArrayAddressing.IsSpanValue(sVal.Type)
                                ? 8
                                : BitSliceAlgebra.EstimateByteWidth(sVal.Type, fields, context, 8) ?? 8;
                        var writeOff = suLin.Offset + suDisp;
                        var probe = new ByteInterval(writeOff, Math.Max(w, 1));
                        foreach (var slot in candidates.Keys.ToArray())
                        {
                            if (slot.RootId != suLin.RootId || !new ByteInterval(slot.Offset, 16).Overlaps(probe))
                            {
                                continue;
                            }

                            var okLane0 = writeOff == slot.Offset && w == 8 && IsValidSpanPointerLaneValue(sVal);
                            var okLane1 = writeOff == slot.Offset + 8 && w is 4 or 8 && IsValidSpanLengthLaneValue(sVal);
                            if (!okLane0 && !okLane1)
                            {
                                candidates.Remove(slot);
                            }
                        }

                        ValidateExprTree(sVal);
                        continue;
                    }
                }

                if (TryMatchBlockMemoryWrite(stmt, state, fields, context, 8, out var blkDst, out var blkBytes, out var blkSrc, out _)
                    && blkDst.Kind == LinearAddressKind.StaticFrame
                    && blkBytes > 0)
                {
                    DisqualifyOverlapping(blkDst.RootId, blkDst.Offset, blkBytes);
                    if (blkSrc is not null)
                    {
                        ValidateExprTree(blkSrc);
                    }

                    continue;
                }

                foreach (var root in SemanticExpressionWalk.Roots(stmt))
                {
                    ValidateExprTree(root);
                }
            }
        }

        if (candidates.Count == 0)
        {
            return (method, 0);
        }

        var nextLocalId = method.Blocks
            .SelectMany(b => b.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(l => l.Id)
            .Concat(method.Locals.Symbols.Select(s => s.Key))
            .DefaultIfEmpty(-1)
            .Max() + 1;

        var promotedLocals = new Dictionary<(int RootId, long Offset), SemanticExpression.Local>();
        foreach (var (slot, spanKey) in candidates.OrderBy(kv => kv.Key.RootId).ThenBy(kv => kv.Key.Offset))
        {
            promotedLocals[slot] = new SemanticExpression.Local(
                nextLocalId++,
                "spanSlot",
                new TypeConstraint.ManagedValue(spanKey, EvidenceSet.Empty),
                EvidenceSet.Empty);
        }

        var folded = 0;
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        var slotsNeedingEntryDefault = new HashSet<(int RootId, long Offset)>();

        SemanticExpression RewritePromotedCalls(SemanticExpression expr)
        {
            if (expr is SemanticExpression.RuntimeIntrinsic ri)
            {
                if (allowedSlotLaneLoads.TryGetValue(ri, out var laneInfo)
                    && promotedLocals.TryGetValue(laneInfo.Slot, out var laneLocal))
                {
                    var ev = ri.Evidence;
                    var i64 = new TypeConstraint.Integer(64, Signedness.Signed, ev);
                    var laneResultType = laneInfo.Lane == 1
                        ? new TypeConstraint.Integer(32, Signedness.Signed, ev)
                        : laneLocal.Type is TypeConstraint.ManagedValue { Type: { Arguments: [var elemKey] } }
                            ? new TypeConstraint.ManagedValue(new TypeKey("mscorlib.dll", "System", "ByReference`1", [elemKey]), ev)
                            : ri.Type;
                    folded++;
                    return new SemanticExpression.RuntimeIntrinsic(
                        "load.compound_part",
                        [laneLocal with { Evidence = ev }, new SemanticExpression.Constant((long)laneInfo.Lane, i64, ev)],
                        laneResultType,
                        ev);
                }

                if (allowedSlotWholeLoads.TryGetValue(ri, out var wholeSlot)
                    && promotedLocals.TryGetValue(wholeSlot, out var wholeLocal))
                {
                    folded++;
                    return wholeLocal with { Evidence = ri.Evidence };
                }
            }

            if (expr is SemanticExpression.Call call)
            {
                var nextRecv = call.Receiver;
                if (nextRecv is not null
                    && allowedAddressExprs.Contains(nextRecv)
                    && state.TryResolveAddress(nextRecv, out var rLin)
                    && promotedLocals.TryGetValue((rLin.RootId, rLin.Offset), out var recvLocal))
                {
                    nextRecv = recvLocal with { Evidence = nextRecv.Evidence };
                    folded++;
                }

                ImmutableArray<SemanticExpression>.Builder? nextArgs = null;
                if (!call.ParameterTypes.IsDefaultOrEmpty)
                {
                    var limit = Math.Min(call.Arguments.Length, call.ParameterTypes.Length);
                    for (var i = 0; i < limit; i++)
                    {
                        if (allowedAddressExprs.Contains(call.Arguments[i])
                            && state.TryResolveAddress(call.Arguments[i], out var aLin)
                            && promotedLocals.TryGetValue((aLin.RootId, aLin.Offset), out var argLocal))
                        {
                            nextArgs ??= call.Arguments.ToBuilder();
                            nextArgs[i] = argLocal with { Evidence = call.Arguments[i].Evidence };
                            folded++;
                        }
                    }
                }

                if (!ReferenceEquals(nextRecv, call.Receiver) || nextArgs is not null)
                {
                    var nextMethod = call.Method;
                    if (!ReferenceEquals(nextRecv, call.Receiver)
                        && nextRecv?.Type is TypeConstraint.ManagedValue { Type: var closedRecvType }
                        && nextMethod is { DeclaringType: var oldDecl } m
                        && TypeKey.SameDefinition(oldDecl, closedRecvType)
                        && !oldDecl.IsConstructed
                        && closedRecvType.IsConstructed)
                    {
                        nextMethod = m with { DeclaringType = closedRecvType };
                    }

                    return call with
                    {
                        Method = nextMethod,
                        Receiver = nextRecv,
                        Arguments = nextArgs is not null ? nextArgs.ToImmutable() : call.Arguments
                    };
                }
            }

            return expr;
        }

        SemanticExpression RewriteOperand(SemanticExpression operand, EvidenceSet ev) =>
            ((SemanticStatement.Expression)SemanticExpressionRewrite.Statement(
                new SemanticStatement.Expression(operand, ev),
                RewritePromotedCalls,
                descendIntoLambdas: false)).Value;

        static SemanticExpression NormalizePointerLaneOperand(SemanticExpression ptrOperand, TypeConstraint targetSpanType, EvidenceSet ev)
        {
            if (ArrayAddressing.IsSpanValue(ptrOperand.Type))
            {
                var i64 = new TypeConstraint.Integer(64, Signedness.Signed, ev);
                var byRefType = targetSpanType is TypeConstraint.ManagedValue { Type: { Arguments: [var elemKey] } }
                    ? (TypeConstraint)new TypeConstraint.ManagedValue(new TypeKey("mscorlib.dll", "System", "ByReference`1", [elemKey]), ev)
                    : new TypeConstraint.Integer(64, Signedness.Signed, ev);
                return new SemanticExpression.RuntimeIntrinsic(
                    "load.compound_part",
                    [ptrOperand, new SemanticExpression.Constant(0L, i64, ev)],
                    byRefType,
                    ev);
            }

            return ptrOperand;
        }

        static SemanticStatement.Assign BuildSpanAssign(
            SemanticExpression.Local targetLocal,
            SemanticExpression ptrExpr,
            SemanticExpression lenExpr,
            EvidenceSet ev)
        {
            var i64 = new TypeConstraint.Integer(64, Signedness.Signed, ev);
            var normPtr = NormalizePointerLaneOperand(ptrExpr, targetLocal.Type, ev);
            var zeroSpan = new SemanticExpression.RuntimeIntrinsic("Default", [], targetLocal.Type, ev);
            var withPtr = new SemanticExpression.RuntimeIntrinsic(
                RegisterLanes.Insert,
                [zeroSpan, new SemanticExpression.Constant(0L, i64, ev), normPtr],
                targetLocal.Type,
                ev);
            var withLen = new SemanticExpression.RuntimeIntrinsic(
                RegisterLanes.Insert,
                [withPtr, new SemanticExpression.Constant(1L, i64, ev), lenExpr],
                targetLocal.Type,
                ev);
            return new SemanticStatement.Assign(targetLocal with { Evidence = ev }, withLen, ev);
        }

        bool TryMatchSingleLaneStore(
            SemanticStatement candidateStmt,
            out (int RootId, long Offset) matchedSlot,
            out int matchedLane,
            out SemanticExpression laneValue,
            out EvidenceSet storeEv)
        {
            matchedSlot = default;
            matchedLane = -1;
            laneValue = default!;
            storeEv = EvidenceSet.Empty;

            if (candidateStmt is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" } sStore
                || !TrySplitSingleValueStoreOperands(sStore, out var sVal, out var sBase, out var sDisp)
                || !state.TryResolveAddress(sBase, out var sLin)
                || sLin.Kind != LinearAddressKind.StaticFrame)
            {
                return false;
            }

            var w = sStore.AccessWidth > 0
                ? sStore.AccessWidth
                : ArrayAddressing.IsSpanValue(sVal.Type)
                    ? 8
                    : BitSliceAlgebra.EstimateByteWidth(sVal.Type, fields, context, 8) ?? 8;
            var writeOff = sLin.Offset + sDisp;
            if (w == 8 && promotedLocals.ContainsKey((sLin.RootId, writeOff)) && IsValidSpanPointerLaneValue(sVal))
            {
                matchedSlot = (sLin.RootId, writeOff);
                matchedLane = 0;
                laneValue = sVal;
                storeEv = sStore.Evidence;
                return true;
            }

            if (w is 4 or 8 && promotedLocals.ContainsKey((sLin.RootId, writeOff - 8)) && IsValidSpanLengthLaneValue(sVal))
            {
                matchedSlot = (sLin.RootId, writeOff - 8);
                matchedLane = 1;
                laneValue = sVal;
                storeEv = sStore.Evidence;
                return true;
            }

            return false;
        }

        bool ExpressionTouchesSlot(SemanticExpression expr, (int RootId, long Offset) slot)
        {
            foreach (var node in SemanticExpressionWalk.All(expr))
            {
                if (node is SemanticExpression.RuntimeIntrinsic ri
                    && ((allowedSlotLaneLoads.TryGetValue(ri, out var li) && li.Slot == slot)
                        || (allowedSlotWholeLoads.TryGetValue(ri, out var ws) && ws == slot)))
                {
                    return true;
                }
            }

            return false;
        }

        foreach (var block in method.Blocks)
        {
            List<SemanticStatement>? updated = null;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                if (stmt is SemanticStatement.StoreIntrinsic store
                    && TrySplitTwoValueCompoundStoreOperands(store, out var v0, out var v1, out var cBase, out var cDisp)
                    && state.TryResolveAddress(cBase, out var cLin)
                    && promotedLocals.TryGetValue((cLin.RootId, cLin.Offset + cDisp), out var targetLocal))
                {
                    var ev = store.Evidence;
                    var nextV0 = RewriteOperand(v0, ev);
                    var nextV1 = RewriteOperand(v1, ev);
                    if (updated is null)
                    {
                        updated = new List<SemanticStatement>(block.Statements.Length);
                        for (var k = 0; k < i; k++)
                        {
                            updated.Add(block.Statements[k]);
                        }
                    }

                    updated.Add(BuildSpanAssign(targetLocal, nextV0, nextV1, ev));
                    folded++;
                    continue;
                }

                if (TryMatchSingleLaneStore(stmt, out var singleSlot, out var singleLane, out var singleVal, out var singleEv)
                    && promotedLocals.TryGetValue(singleSlot, out var singleLocal))
                {
                    if (updated is null)
                    {
                        updated = new List<SemanticStatement>(block.Statements.Length);
                        for (var k = 0; k < i; k++)
                        {
                            updated.Add(block.Statements[k]);
                        }
                    }

                    if (i + 1 < block.Statements.Length
                        && TryMatchSingleLaneStore(block.Statements[i + 1], out var pairSlot, out var pairLane, out var pairVal, out var pairEv)
                        && pairSlot == singleSlot
                        && pairLane == (1 - singleLane)
                        && !ExpressionTouchesSlot(pairVal, singleSlot))
                    {
                        var mergedEv = singleEv.Union(pairEv);
                        var rawPtr = singleLane == 0 ? singleVal : pairVal;
                        var rawLen = singleLane == 1 ? singleVal : pairVal;
                        updated.Add(BuildSpanAssign(singleLocal, RewriteOperand(rawPtr, mergedEv), RewriteOperand(rawLen, mergedEv), mergedEv));
                        folded += 2;
                        i++;
                        continue;
                    }

                    slotsNeedingEntryDefault.Add(singleSlot);
                    var i64 = new TypeConstraint.Integer(64, Signedness.Signed, singleEv);
                    var rewrittenLaneVal = RewriteOperand(singleVal, singleEv);
                    SemanticExpression ptrPart;
                    SemanticExpression lenPart;
                    if (singleLane == 0)
                    {
                        ptrPart = rewrittenLaneVal;
                        lenPart = new SemanticExpression.RuntimeIntrinsic(
                            "load.compound_part",
                            [singleLocal with { Evidence = singleEv }, new SemanticExpression.Constant(1L, i64, singleEv)],
                            new TypeConstraint.Integer(32, Signedness.Signed, singleEv),
                            singleEv);
                    }
                    else
                    {
                        var byRefType = singleLocal.Type is TypeConstraint.ManagedValue { Type: { Arguments: [var elemKey] } }
                            ? (TypeConstraint)new TypeConstraint.ManagedValue(new TypeKey("mscorlib.dll", "System", "ByReference`1", [elemKey]), singleEv)
                            : new TypeConstraint.Integer(64, Signedness.Signed, singleEv);
                        ptrPart = new SemanticExpression.RuntimeIntrinsic(
                            "load.compound_part",
                            [singleLocal with { Evidence = singleEv }, new SemanticExpression.Constant(0L, i64, singleEv)],
                            byRefType,
                            singleEv);
                        lenPart = rewrittenLaneVal;
                    }

                    updated.Add(BuildSpanAssign(singleLocal, ptrPart, lenPart, singleEv));
                    folded++;
                    continue;
                }

                var before = folded;
                var nextStmt = SemanticExpressionRewrite.Statement(stmt, RewritePromotedCalls, descendIntoLambdas: false);
                if (folded != before || !ReferenceEquals(nextStmt, stmt))
                {
                    if (updated is null)
                    {
                        updated = new List<SemanticStatement>(block.Statements.Length);
                        for (var k = 0; k < i; k++)
                        {
                            updated.Add(block.Statements[k]);
                        }
                    }

                    updated.Add(nextStmt);
                }
                else
                {
                    updated?.Add(stmt);
                }
            }

            if (updated is not null)
            {
                rewrittenBlocks[block.Id] = block with { Statements = [.. updated] };
            }
        }

        if (folded > 0 && slotsNeedingEntryDefault.Count > 0)
        {
            var entryBlock = rewrittenBlocks.TryGetValue(method.EntryBlockId, out var existingEntry)
                ? existingEntry
                : method.Blocks.FirstOrDefault(b => b.Id == method.EntryBlockId);
            if (entryBlock is not null)
            {
                var initStmts = new List<SemanticStatement>(slotsNeedingEntryDefault.Count + entryBlock.Statements.Length);
                foreach (var slot in slotsNeedingEntryDefault.OrderBy(s => s.RootId).ThenBy(s => s.Offset))
                {
                    var loc = promotedLocals[slot];
                    initStmts.Add(new SemanticStatement.Assign(
                        loc,
                        new SemanticExpression.RuntimeIntrinsic("Default", [], loc.Type, EvidenceSet.Empty),
                        EvidenceSet.Empty));
                }

                initStmts.AddRange(entryBlock.Statements);
                rewrittenBlocks[entryBlock.Id] = entryBlock with { Statements = [.. initStmts] };
            }
        }

        return folded == 0
            ? (method, 0)
            : (IncrementalJointWorklist.ReplaceBlocksPreservingMetadata(method, rewrittenBlocks), folded);
    }

    private static (SemanticMethod Method, int Folded) FoldSpanCompoundStores(SemanticMethod method)
    {
        Dictionary<int, TypeConstraint>? lazyInferredSpanLocals = null;
        var folded = 0;
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            List<SemanticStatement>? updated = null;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                if (stmt is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.compound",
                        Arguments: var args
                    } store
                    && args.Length is 3 or 4
                    && args[2] is SemanticExpression.Local dest
                    && (args.Length == 3 || SemanticConstants.TryInt64(args[3], out var off) && off == 0))
                {
                    TypeConstraint? spanType = ArrayAddressing.IsSpanValue(dest.Type)
                        ? dest.Type
                        : method.Locals.TryGet(dest.Id, out var sym) && ArrayAddressing.IsSpanValue(sym.DeclaredType)
                            ? sym.DeclaredType
                            : (lazyInferredSpanLocals ??= InferSpanTypedLocalsFromUses(method)).GetValueOrDefault(dest.Id);
                    if (spanType is null)
                    {
                        continue;
                    }

                    updated ??= [.. block.Statements];
                    var ev = store.Evidence;
                    var i64 = new TypeConstraint.Integer(64, Signedness.Signed, ev);
                    var zeroSpan = new SemanticExpression.RuntimeIntrinsic("Default", [], spanType, ev);
                    var withPtr = new SemanticExpression.RuntimeIntrinsic(
                        RegisterLanes.Insert,
                        [zeroSpan, new SemanticExpression.Constant(0L, i64, ev), args[0]],
                        spanType,
                        ev);
                    var withLen = new SemanticExpression.RuntimeIntrinsic(
                        RegisterLanes.Insert,
                        [withPtr, new SemanticExpression.Constant(1L, i64, ev), args[1]],
                        spanType,
                        ev);
                    updated[i] = new SemanticStatement.Assign(dest with { Type = spanType }, withLen, ev);
                    folded++;
                }
            }

            if (updated is not null)
            {
                rewrittenBlocks[block.Id] = block with { Statements = [.. updated] };
            }
        }

        return folded == 0
            ? (method, 0)
            : (IncrementalJointWorklist.ReplaceBlocksPreservingMetadata(method, rewrittenBlocks), folded);
    }

    private static Dictionary<int, TypeConstraint> InferSpanTypedLocalsFromUses(SemanticMethod method)
    {
        var candidates = new Dictionary<int, TypeConstraint?>();
        void Record(int localId, TypeConstraint spanConstraint)
        {
            var normalized = spanConstraint is TypeConstraint.ManagedByRef { Type: { } byRefKey }
                ? new TypeConstraint.ManagedValue(byRefKey, spanConstraint.Evidence)
                : spanConstraint;
            if (!ArrayAddressing.IsSpanValue(normalized))
            {
                return;
            }

            if (!candidates.TryGetValue(localId, out var existing))
            {
                candidates[localId] = normalized;
            }
            else if (existing is not null && !TypeConstraintShape.Same(existing, normalized))
            {
                candidates[localId] = null;
            }
        }

        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    switch (expr)
                    {
                        case SemanticExpression.Local loc when ArrayAddressing.IsSpanValue(loc.Type):
                            Record(loc.Id, loc.Type);
                            break;
                        case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local recvLoc, Key.DeclaringType: var decl }
                            when ArrayAddressing.IsSpanType(decl):
                            Record(recvLoc.Id, new TypeConstraint.ManagedValue(decl, expr.Evidence));
                            break;
                        case SemanticExpression.Call call:
                            if (call.Receiver is SemanticExpression.Local callRecv
                                && call.Method is { DeclaringType: var callDecl }
                                && ArrayAddressing.IsSpanType(callDecl))
                            {
                                Record(callRecv.Id, new TypeConstraint.ManagedValue(callDecl, call.Evidence));
                            }

                            if (!call.ParameterTypes.IsDefaultOrEmpty)
                            {
                                for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                                {
                                    if (call.Arguments[i] is SemanticExpression.Local argLoc
                                        && ArrayAddressing.IsSpanValue(call.ParameterTypes[i]))
                                    {
                                        Record(argLoc.Id, call.ParameterTypes[i]);
                                    }
                                }
                            }

                            break;
                    }
                }
            }
        }

        var resolved = new Dictionary<int, TypeConstraint>();
        foreach (var (id, constraint) in candidates)
        {
            if (constraint is not null)
            {
                resolved[id] = constraint;
            }
        }

        return resolved;
    }

    /// <summary>
    /// 当栈帧槽局部已被提升为非指针托管值类型（如 <c>Span&lt;T&gt;</c> / 结构体）或托管引用类型，且不再作为任何原始访存（<c>load.*</c> / <c>store.*</c>）
    /// 的指针基址时，序言遗留的机器栈指针算术赋值（<c>assign local = sp#0 - N</c>）仅是旧帧槽地址脚手架而非真实值写入；
    /// 只要删除该序言脚手架不引入任何未定义读取（所有可达读取均已被真实值写入覆盖），即可安全消除，根治 <c>FromPointer&lt;Span&lt;T&gt;&gt;(sp#0 - N)</c> 残留。
    /// </summary>
    internal static (SemanticMethod Method, int Cleaned) DropDeadPromotedFrameAddressScaffolding(SemanticMethod method)
    {
        var candidateSites = new List<(int BlockId, int StmtIndex, int LocalId)>();
        var valueDefCounts = new Dictionary<int, int>();
        var rawMemoryLocals = new HashSet<int>();

        static bool IsNonPointerPromotedType(TypeConstraint type) =>
            type switch
            {
                TypeConstraint.ManagedReference => true,
                TypeConstraint.ManagedValue { Type: var key } =>
                    !(key.Namespace == "System" && key.Name is "IntPtr" or "UIntPtr"),
                _ => false
            };

        foreach (var block in method.Blocks)
        {
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                if (stmt is SemanticStatement.StoreIntrinsic store)
                {
                    foreach (var loc in store.Arguments.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                    {
                        rawMemoryLocals.Add(loc.Id);
                    }
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: var args }
                        && (name.StartsWith("load.", StringComparison.Ordinal) && name != "load.compound_part" && name != RegisterLanes.Load
                            || name is "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub"))
                    {
                        foreach (var loc in args.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                        {
                            rawMemoryLocals.Add(loc.Id);
                        }
                    }
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs })
                {
                    var effectiveType = IsNonPointerPromotedType(target.Type)
                        ? target.Type
                        : method.Locals.TryGet(target.Id, out var sym) && IsNonPointerPromotedType(sym.DeclaredType)
                            ? sym.DeclaredType
                            : null;
                    if (effectiveType is not null
                        && (FramePointerAddressFolding.IsLostStackAllocation(rhs) || FramePointerAddressFolding.IsFrameAddress(rhs)))
                    {
                        candidateSites.Add((block.Id, i, target.Id));
                    }
                    else
                    {
                        valueDefCounts[target.Id] = valueDefCounts.GetValueOrDefault(target.Id) + 1;
                    }
                }
            }
        }

        if (candidateSites.Count == 0)
        {
            return (method, 0);
        }

        candidateSites.RemoveAll(site => rawMemoryLocals.Contains(site.LocalId) || valueDefCounts.GetValueOrDefault(site.LocalId) == 0);
        if (candidateSites.Count == 0)
        {
            return (method, 0);
        }

        var baselineUndefined = SemanticDefUse.UndefinedReads(method);
        var byBlock = candidateSites.GroupBy(s => s.BlockId).ToDictionary(g => g.Key, g => g.Select(x => x.StmtIndex).ToHashSet());
        var rewritten = new Dictionary<int, SemanticBlock>(byBlock.Count);
        foreach (var block in method.Blocks)
        {
            if (!byBlock.TryGetValue(block.Id, out var dropIndices))
            {
                continue;
            }

            var kept = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length - dropIndices.Count);
            for (var i = 0; i < block.Statements.Length; i++)
            {
                if (!dropIndices.Contains(i))
                {
                    kept.Add(block.Statements[i]);
                }
            }

            rewritten[block.Id] = block with { Statements = kept.ToImmutable() };
        }

        var trial = IncrementalJointWorklist.ReplaceBlocksPreservingMetadata(method, rewritten);
        var afterUndefined = SemanticDefUse.UndefinedReads(trial);
        if (afterUndefined.IsSubsetOf(baselineUndefined))
        {
            return (trial, candidateSites.Count);
        }

        // 若批量删除导致其中某个局部在某条路径缺定义，逐局部安全过滤，仅删除严格不增加 UndefinedReads 的脚手架。
        var current = method;
        var cleaned = 0;
        foreach (var group in candidateSites.GroupBy(s => s.LocalId))
        {
            var singleByBlock = group.GroupBy(s => s.BlockId).ToDictionary(g => g.Key, g => g.Select(x => x.StmtIndex).ToHashSet());
            var singleRewritten = new Dictionary<int, SemanticBlock>(singleByBlock.Count);
            foreach (var block in current.Blocks)
            {
                if (!singleByBlock.TryGetValue(block.Id, out var dropIndices))
                {
                    continue;
                }

                var kept = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length - dropIndices.Count);
                for (var i = 0; i < block.Statements.Length; i++)
                {
                    if (!dropIndices.Contains(i))
                    {
                        kept.Add(block.Statements[i]);
                    }
                }

                singleRewritten[block.Id] = block with { Statements = kept.ToImmutable() };
            }

            var nextTrial = IncrementalJointWorklist.ReplaceBlocksPreservingMetadata(current, singleRewritten);
            if (SemanticDefUse.UndefinedReads(nextTrial).IsSubsetOf(baselineUndefined))
            {
                current = nextTrial;
                cleaned += group.Count();
            }
        }

        return cleaned == 0 ? (method, 0) : (current, cleaned);
    }

    /// <summary>
    /// 解析目标基址已被 <see cref="JointAnalysisState"/> 证明为 <see cref="LinearAddressKind.HeapObject"/>（带具体或开放泛型 <see cref="TypeKey"/>）
    /// 的 <c>store.unknown</c> / <c>load.unknown</c>。
    /// </summary>
    private static (SemanticMethod Method, int Folded) ResolveHeapObjectRawAccesses(JointAnalysisState state)
    {
        var fields = state.Fields;
        if (fields is null)
        {
            return (state.Method, 0);
        }

        var method = state.Method;
        var context = method.Method.DeclaringType;
        var pointerSize = state.AbiDescriptor.PointerSize;
        var objectHeaderSize = (fields as IStaticFieldLookup)?.ObjectHeaderSize ?? (pointerSize * 2);
        var folded = 0;
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();

        // 补充收集由 NewObject 直接分配的局部具体类型（防止 Local.Type 尚处于 Unknown 或未同步）
        var allocatedTypes = new Dictionary<int, TypeKey>();
        foreach (var (localId, def) in state.SingleDefinitions)
        {
            if (def is SemanticExpression.NewObject created && !string.IsNullOrEmpty(created.ObjectType.Name))
            {
                allocatedTypes[localId] = created.ObjectType;
            }
        }

        bool TryResolveHeapTarget(
            SemanticExpression addrExpr,
            long extraOffset,
            int accessWidth,
            TypeConstraint accessType,
            out SemanticExpression receiverExpr,
            out InstanceFieldBinding fieldBinding)
        {
            receiverExpr = default!;
            fieldBinding = default!;

            if (!state.TryResolveAddress(addrExpr, out var linear)
                || linear.Kind != LinearAddressKind.HeapObject)
            {
                return false;
            }

            var totalOffset = linear.Offset + extraOffset;
            if (totalOffset < objectHeaderSize)
            {
                return false;
            }

            var ownerType = linear.ElementType;
            if ((ownerType is null || string.IsNullOrEmpty(ownerType.Value.Name)
                    || ownerType.Value is { Namespace: "System", Name: "Object" })
                && linear.RootId >= 0
                && allocatedTypes.TryGetValue(linear.RootId, out var allocType))
            {
                ownerType = allocType;
            }

            if (ownerType is not { } owner || string.IsNullOrEmpty(owner.Name)
                || owner is { Namespace: "System", Name: "Object" or "String" or "Array" })
            {
                return false;
            }

            if (!TryMaterializeHeapRootExpression(state, addrExpr, linear.RootId, owner, out receiverExpr))
            {
                return false;
            }

            // 1) 标准元数据偏移表查找
            if (fields.FindInstanceField(owner, totalOffset, context) is { } direct)
            {
                fieldBinding = direct;
                return CoversField(direct.Type, accessWidth, accessType);
            }

            // 2) FGS / 开放泛型类（如 <>c__DisplayClass5_1<T>）首字段紧跟对象头（offset == ObjectHeaderSize）：
            // 当开放类型形参导致开放定义偏移表未命中时，若类型无继承实例字段且第 0 号类字段为实例字段，则首实例字段严格位于 +ObjectHeaderSize。
            if (totalOffset == objectHeaderSize
                && HasNoBaseInstanceFields(owner, fields, context)
                && fields.FindClassFieldByIndex(owner, 0, context) is { } firstField)
            {
                var adaptedType = SubstituteSingleClassGenericArgument(owner, firstField.Type);
                fieldBinding = new InstanceFieldBinding(firstField.Key with { DeclaringType = owner }, adaptedType);
                return CoversField(adaptedType, accessWidth, accessType);
            }

            return false;
        }

        // 值类型和它的首字段共用起始地址。部分访问或跨字段访问必须交给字节区间和嵌套路径求解。
        bool CoversField(TypeConstraint fieldType, int accessWidth, TypeConstraint accessType)
        {
            var width = BitSliceAlgebra.EstimateByteWidth(fieldType, fields, context, pointerSize);
            if (width is not > 0)
            {
                return true;
            }

            if (accessWidth > 0)
            {
                return width == accessWidth;
            }

            // 寄存器可能已对窄标量做扩展，只有复合值才需要由访问类型额外证明覆盖。
            return fieldType is not TypeConstraint.ManagedValue { Type: var type }
                || BitSliceAlgebra.IsPrimitiveSystemValueType(type)
                || BitSliceAlgebra.EstimateByteWidth(accessType, fields, context, pointerSize) == width;
        }

        // 收集仅被宽存储（`store.compound` / `store.unknown`）或 `arm64.ext` 作为值操作数消费的单定义局部，供静态多字段 `load.compound` 按通道具名化
        var wideStoreConsumedLocals = CollectWideStoreOnlyConsumedLocals(method, state.SingleDefinitions);
        var staticLookup = fields as IStaticFieldLookup;

        foreach (var block in method.Blocks)
        {
            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var blockChanged = false;

            foreach (var stmt in block.Statements)
            {
                var currentStmt = stmt;

                // 1) 原始堆字段存储：store.unknown / 单值 store.compound(val, obj, off) -> obj.field = val
                if (currentStmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                    && TrySplitSingleValueStoreOperands(store, out var valExpr, out var baseExpr, out var disp))
                {
                    var effectiveStoreWidth = store.Name == "store.compound" && store.AccessWidth <= 0
                        ? (valExpr.Type is TypeConstraint.ManagedValue { Type: var smv }
                            && !BitSliceAlgebra.IsPrimitiveSystemValueType(smv)
                            && BitSliceAlgebra.EstimateByteWidth(valExpr.Type, fields, context, pointerSize) is > 0 and var smvW
                            ? smvW
                            : pointerSize * 2)
                        : store.AccessWidth;
                    if (TryExpandCollapsedNarrowFieldForWideStore(store, valExpr, baseExpr, disp, state, fields, staticLookup, context, pointerSize, out var expandedVec))
                    {
                        currentStmt = store with { Arguments = store.Arguments.SetItem(0, expandedVec), AccessWidth = pointerSize * 2 };
                        folded++;
                        blockChanged = true;
                    }
                    else if (TryResolveHeapNestedLeafOrDirectField(baseExpr, disp, effectiveStoreWidth, valExpr.Type, state, fields, allocatedTypes, objectHeaderSize, context, pointerSize, store.Evidence, out var fieldLValue))
                    {
                        var valForStore = UnifiedMemoryFacts.IsZeroOrDefaultExpression(valExpr)
                            ? UnifiedMemoryFacts.BuildZeroOrDefaultForType(fieldLValue.Type, fields, context, store.Evidence)
                            : valExpr;
                        if (BitSliceAlgebra.IsTypeCompatibleOrAdaptable(valForStore, fieldLValue.Type, store.Evidence, pointerSize, out var adaptedVal))
                        {
                            currentStmt = new SemanticStatement.Assign(fieldLValue, adaptedVal, store.Evidence);
                            folded++;
                            blockChanged = true;
                        }
                    }
                }
                else if (currentStmt is SemanticStatement.StoreIntrinsic { Name: "store.compound" } pairStore
                    && TryResolveHeapTwoValueCompoundStore(pairStore, state, fields, allocatedTypes, objectHeaderSize, context, pointerSize, out var pairStmts))
                {
                    folded++;
                    blockChanged = true;
                    foreach (var ps in pairStmts)
                    {
                        stmts.Add(ps);
                    }

                    continue;
                }

                // 2) 表达式树中的原始堆字段读取与宽向量错位 `arm64.ext` 展开
                var beforeExprFolded = folded;
                var topAssignLocalId = currentStmt is SemanticStatement.Assign { Target: SemanticExpression.Local aTgt } ? aTgt.Id : -1;
                var topAssignRhs = currentStmt is SemanticStatement.Assign aStmt ? aStmt.Value : null;
                var stmtIsWideSink = currentStmt is SemanticStatement.StoreIntrinsic { Name: "store.compound" or "store.unknown" }
                    || topAssignRhs is SemanticExpression.RuntimeIntrinsic { Name: "arm64.ext" };
                var rewrittenStmt = SemanticExpressionRewrite.Statement(currentStmt, expr =>
                {
                    if (TryFoldArm64ExtOverAdjacentFields(expr, state, fields, staticLookup, context, pointerSize, out var foldedExt))
                    {
                        folded++;
                        return foldedExt;
                    }

                    if (expr is SemanticExpression.Unary
                        {
                            Operator: "float_convert" or "cast" or "bit_cast" or "truncate",
                            Type: TypeConstraint.Float { Width: 32 } f32T,
                            Operand: SemanticExpression.RuntimeIntrinsic
                            {
                                Kind: SemanticIntrinsicKind.LoadUnknown or SemanticIntrinsicKind.LoadCompound,
                                Type: TypeConstraint.Float { Width: 64 } or TypeConstraint.Unknown,
                                Arguments: var narrArgs
                            } narrLoad
                        }
                        && !FrameByteIntervals.IsVolatileOrAcquireLoad(narrLoad)
                        && TrySplitLoadAddressOperands(narrArgs, state.SingleDefinitions, out var narrBase, out var narrDisp)
                        && TryResolveHeapNestedLeafOrDirectField(narrBase, narrDisp, 4, f32T, state, fields, allocatedTypes, objectHeaderSize, context, pointerSize, expr.Evidence, out var narrField)
                        && narrField.Type is TypeConstraint.Float { Width: 32 })
                    {
                        folded++;
                        return narrField;
                    }

                    if (expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Kind: SemanticIntrinsicKind.LoadUnknown or SemanticIntrinsicKind.LoadCompound,
                            Arguments: var loadArgs
                        } load
                        && TrySplitLoadAddressOperands(loadArgs, state.SingleDefinitions, out var loadBase, out var loadDisp))
                    {
                        var effectiveLoadWidth = load.Kind == SemanticIntrinsicKind.LoadCompound && load.AccessWidth <= 0
                            ? (load.Type is TypeConstraint.ManagedValue { Type: var lmv }
                                && !BitSliceAlgebra.IsPrimitiveSystemValueType(lmv)
                                && BitSliceAlgebra.EstimateByteWidth(load.Type, fields, context, pointerSize) is > 0 and var lmvW
                                ? lmvW
                                : pointerSize * 2)
                            : load.AccessWidth;
                        if (TryResolveHeapNestedLeafOrDirectField(loadBase, loadDisp, effectiveLoadWidth, load.Type, state, fields, allocatedTypes, objectHeaderSize, context, pointerSize, load.Evidence, out var fieldRead)
                            && BitSliceAlgebra.IsTypeCompatibleOrAdaptable(fieldRead, load.Type, load.Evidence, pointerSize, out var adaptedRead))
                        {
                            folded++;
                            return adaptedRead;
                        }

                        if (staticLookup is not null
                            && effectiveLoadWidth == pointerSize * 2
                            && (stmtIsWideSink
                                || (topAssignLocalId >= 0 && ReferenceEquals(expr, topAssignRhs) && wideStoreConsumedLocals.Contains(topAssignLocalId)))
                            && TryMaterializeStaticCompoundLoad(loadBase, loadDisp, load.Evidence, state, fields, staticLookup, context, pointerSize, out var staticPacked))
                        {
                            folded++;
                            return staticPacked;
                        }
                    }

                    return expr;
                }, descendIntoLambdas: false);

                if (folded != beforeExprFolded || !ReferenceEquals(rewrittenStmt, currentStmt))
                {
                    currentStmt = rewrittenStmt;
                    blockChanged = true;
                }

                stmts.Add(currentStmt);
            }

            if (blockChanged)
            {
                rewrittenBlocks[block.Id] = block with { Statements = stmts.ToImmutable() };
            }
        }

        return folded == 0
            ? (method, 0)
            : (IncrementalJointWorklist.ReplaceBlocksPreservingMetadata(method, rewrittenBlocks), folded);
    }

    private static bool HasNoBaseInstanceFields(TypeKey owner, IInstanceFieldLookup fields, TypeKey context)
    {
        if (DisplayClassLambdaFolding.IsDisplayClassName(owner.Name))
        {
            return true;
        }

        var baseType = fields.DirectBaseType(owner);
        if (baseType is null)
        {
            return false;
        }

        return baseType.Value is { Namespace: "System", Name: "Object" };
    }

    private static TypeConstraint SubstituteSingleClassGenericArgument(TypeKey owner, TypeConstraint fieldType)
    {
        if (owner.Arguments.Length != 1)
        {
            return fieldType;
        }

        var soleArg = owner.Arguments[0];
        return fieldType switch
        {
            TypeConstraint.ManagedReference { Type: { Assembly.Length: 0, Namespace.Length: 0 } } =>
                new TypeConstraint.ManagedReference(soleArg, fieldType.Evidence),
            TypeConstraint.ManagedValue { Type: { Assembly.Length: 0, Namespace.Length: 0 } } =>
                new TypeConstraint.ManagedValue(soleArg, fieldType.Evidence),
            _ => fieldType
        };
    }

    private static bool TryMaterializeHeapRootExpression(
        JointAnalysisState state,
        SemanticExpression addrExpr,
        int rootId,
        TypeKey ownerType,
        out SemanticExpression receiver)
    {
        receiver = default!;
        var peeled = JointAnalysisState.PeelAddressCasts(addrExpr);
        if (peeled is SemanticExpression.Local directLocal && directLocal.Id == rootId)
        {
            receiver = directLocal.Type is TypeConstraint.ManagedReference
                ? directLocal
                : directLocal with { Type = new TypeConstraint.ManagedReference(ownerType, directLocal.Evidence) };
            return true;
        }

        if (peeled is SemanticExpression.Parameter param)
        {
            var expectedIndex = rootId <= -2 ? -(rootId + 3) : param.Index;
            if (param.Index == expectedIndex)
            {
                receiver = param;
                return true;
            }
        }

        if (rootId >= 0)
        {
            foreach (var block in state.Method.Blocks)
            {
                foreach (var stmt in block.Statements)
                {
                    foreach (var node in SemanticExpressionWalk.All(stmt))
                    {
                        if (node is SemanticExpression.Local loc && loc.Id == rootId)
                        {
                            receiver = loc.Type is TypeConstraint.ManagedReference
                                ? loc
                                : loc with { Type = new TypeConstraint.ManagedReference(ownerType, loc.Evidence) };
                            return true;
                        }
                    }
                }
            }
        }

        if (rootId <= -2)
        {
            var paramIdx = -(rootId + 3);
            if (paramIdx == -1 && !state.Method.IsStatic)
            {
                receiver = new SemanticExpression.Parameter(
                    -1,
                    "this",
                    new TypeConstraint.ManagedReference(ownerType, addrExpr.Evidence),
                    addrExpr.Evidence);
                return true;
            }

            foreach (var p in state.Method.Parameters)
            {
                if (p.Index == paramIdx)
                {
                    receiver = p;
                    return true;
                }
            }
        }

        return false;
    }

    // =========================================================================
    // 分段结构体拷贝归并（`PiecewiseCopyFoldingTests` & `PiecewiseObjectFieldCopyTests`）：
    // 将覆盖 `[0, sizeof(T))` 全部非填充字节的多条 `store.unknown` / `store.compound` / 字段赋值归并为单条整颗 `store.unknown(wholeSrc, dstBase, Const(dstOff))`。
    // =========================================================================

    private sealed record PiecewiseChunk(
        int BlockId,
        int StmtIdx,
        SemanticExpression DstRoot,
        long DstAbsOffset,
        int Width,
        SemanticExpression SrcExpr,
        TypeKey StructType,
        int StructSize,
        long SrcRelOffset,
        SemanticExpression RawBaseArg,
        long RawDisp,
        int PartialLaneKeepIndex = -1,
        SemanticStatement? ResidualPairStmt = null);

    private static (SemanticMethod Method, int Folded) CoalescePiecewiseStructStores(
        SemanticMethod method,
        IInstanceFieldLookup lookup)
    {
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup);
        var context = method.Method.DeclaringType;
        var singleDefs = SemanticDefinitions.Collect(method);
        var cfg = SemanticCfg.Build(method);
        var blocksById = method.Blocks.ToDictionary(b => b.Id);

        // 校验某源值类型局部 `S` 是否在全方法除其唯一定义外存在字段改写（如 `S.hiddenValue = 0`），用于跨块稳定性判定。
        var fieldMutatedLocals = new HashSet<int>();
        foreach (var blk in method.Blocks)
        {
            foreach (var st in blk.Statements)
            {
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Field fld })
                {
                    var cur = fld.Receiver;
                    while (cur is SemanticExpression.Field { Receiver: var inner }) cur = inner;
                    if (cur is SemanticExpression.Local l)
                    {
                        fieldMutatedLocals.Add(l.Id);
                    }
                }
            }
        }

        SemanticExpression PeelTransitiveSingleDef(SemanticExpression e)
        {
            var cur = e;
            for (var d = 0; d < 6 && cur is SemanticExpression.Local l && singleDefs.TryGetValue(l.Id, out var def); d++)
            {
                cur = def;
            }

            return cur;
        }

        // 收集实际作为子段加载基址（`load.unknown(whole, off)`）或字段接收者（`whole.f`）被读取的局部 ID，
        // 避免将仅作为窄前缀写出操作数的 `prefix = arr[k]` 误登记为整值锚点（`PrefixReadAndANestedFieldWrite` vs `AnElementCopiedPieceByPiece`）。
        var holderBaseLocals = new HashSet<int>();
        foreach (var expr in SemanticMethodWalk.AllExpressions(method))
        {
            if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [SemanticExpression.Local lbLoc, ..] })
            {
                holderBaseLocals.Add(lbLoc.Id);
            }
            else if (expr is SemanticExpression.Field { Receiver: SemanticExpression.Local frLoc })
            {
                holderBaseLocals.Add(frLoc.Id);
            }
        }

        // 收集已整颗加载到局部的别名锚点：`wholeLoc = load.unknown(p, 48)` 或 `wholeLoc = arr[i]`，使同源裸偏移段归并到 `wholeLoc`。
        var wholeHolders = new List<(SemanticExpression.Local Holder, int DefBlock, int DefIdx, SemanticExpression Underlying, long BaseOffset)>();
        foreach (var blk in method.Blocks)
        {
            for (var si = 0; si < blk.Statements.Length; si++)
            {
                if (blk.Statements[si] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var hVt } } hLoc,
                        Value: var hRhs
                    }
                    && singleDefs.ContainsKey(hLoc.Id)
                    && !fieldMutatedLocals.Contains(hLoc.Id)
                    && lookup.UnboxedInstanceSize(hVt, context) is > 0)
                {
                    if (hRhs is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: var la }
                        && la.Length is 1 or 2)
                    {
                        var off = 0L;
                        if (la.Length == 1 || SymbolicAddressLattice.TryEvaluateConstantInt64(la[1], singleDefs, out off))
                        {
                            PeelLinearRoot(la[0], singleDefs, out var uRoot, out var uOff);
                            wholeHolders.Add((hLoc, blk.Id, si, uRoot, uOff + off));
                        }
                    }
                    else if (hRhs is SemanticExpression.ArrayElement ae && holderBaseLocals.Contains(hLoc.Id))
                    {
                        wholeHolders.Add((hLoc, blk.Id, si, ae, 0));
                    }
                }
            }
        }

        // 构建直线块链：每个链起点是没有单前驱直通父块的块，沿唯一后继 -> 唯一前驱直通边延伸。
        var visitedBlocks = new HashSet<int>();
        var chains = new List<List<SemanticBlock>>();
        foreach (var blk in method.Blocks)
        {
            var preds = cfg.PredecessorsOf(blk.Id, includeExceptions: true).ToList();
            if (preds is [var onlyPred]
                && blocksById.TryGetValue(onlyPred, out var predBlk)
                && predBlk.ExceptionSuccessors.IsDefaultOrEmpty
                && predBlk.Statements.LastOrDefault() is SemanticStatement.Branch { TargetBlock: var bt }
                && bt == blk.Id)
            {
                continue;
            }

            var chain = new List<SemanticBlock>();
            var cur = blk;
            while (visitedBlocks.Add(cur.Id))
            {
                chain.Add(cur);
                if (!cur.ExceptionSuccessors.IsDefaultOrEmpty
                    || cur.Statements.LastOrDefault() is not SemanticStatement.Branch { TargetBlock: var nextId }
                    || !blocksById.TryGetValue(nextId, out var nextBlk)
                    || cfg.PredecessorsOf(nextId, includeExceptions: true).Count() != 1)
                {
                    break;
                }

                cur = nextBlk;
            }

            if (chain.Count > 0)
            {
                chains.Add(chain);
            }
        }

        var folded = 0;
        var blockEdits = new Dictionary<int, SemanticBlock>();

        var candidateDeadPieceLocals = new HashSet<int>();
        foreach (var chain in chains)
        {
            var flat = new List<(int BlockId, int StmtIdx, SemanticStatement Stmt)>();
            foreach (var b in chain)
            {
                for (var si = 0; si < b.Statements.Length; si++)
                {
                    flat.Add((b.Id, si, b.Statements[si]));
                }
            }

            // 记录局部定义在直线链内的平面下标（跨链定义记为 -1）
            var defFlatIdx = new Dictionary<int, int>();
            for (var fi = 0; fi < flat.Count; fi++)
            {
                if (flat[fi].Stmt is SemanticStatement.Assign { Target: SemanticExpression.Local tl })
                {
                    defFlatIdx[tl.Id] = fi;
                }
            }

            bool HasCallOrMemWriteBetween(int fromFlatExcl, int toFlatExcl, SemanticExpression srcRoot)
            {
                var start = Math.Max(0, fromFlatExcl + 1);
                for (var k = start; k < toFlatExcl && k < flat.Count; k++)
                {
                    var s = flat[k].Stmt;
                    if (StatementHasAnyCall(s) || s is SemanticStatement.MemoryFence)
                    {
                        return true;
                    }

                    if (s is SemanticStatement.Assign { Target: SemanticExpression.Field tf })
                    {
                        var r = tf.Receiver;
                        while (r is SemanticExpression.Field { Receiver: var ir }) r = ir;
                        if (r is not null && SemanticDefinitions.StructurallyEqual(r, srcRoot))
                        {
                            return true;
                        }
                    }
                }

                return false;
            }

            var replacements = new Dictionary<(int BlockId, int StmtIdx), SemanticStatement?>();
            var consumedPositions = new HashSet<int>();

            for (var startFi = 0; startFi < flat.Count; startFi++)
            {
                if (consumedPositions.Contains(startFi))
                {
                    continue;
                }

                if (!TryExtractPiecewiseChunks(flat[startFi], startFi, singleDefs, defFlatIdx, wholeHolders, HasCallOrMemWriteBetween, lookup, context, pointerSize, out var firstPieces)
                    || firstPieces.Count == 0)
                {
                    continue;
                }

                var seed = firstPieces[0];
                if (seed.SrcExpr is SemanticExpression.Local seedSrcLoc
                    && fieldMutatedLocals.Contains(seedSrcLoc.Id)
                    && !defFlatIdx.ContainsKey(seedSrcLoc.Id))
                {
                    continue;
                }

                var dstStructStart = seed.DstAbsOffset - seed.SrcRelOffset;
                var structSize = seed.StructSize;
                var groupPieces = new List<PiecewiseChunk>(firstPieces);
                var groupPositions = new List<int> { startFi };
                var aborted = false;

                // 若首句是双通道对且第二通道落在 [0, structSize) 内部却不属于同源连续段（如 `PairWhoseOtherLaneLandsInsideTheCopyIsLeftAlone`），直接放弃
                if (firstPieces.Any(p => p.PartialLaneKeepIndex >= 0))
                {
                    var partial = firstPieces[0];
                    var otherOff = partial.DstAbsOffset + partial.Width - dstStructStart;
                    if (otherOff >= 0 && otherOff < structSize)
                    {
                        continue;
                    }
                }

                for (var scanFi = startFi + 1; scanFi < flat.Count; scanFi++)
                {
                    if (consumedPositions.Contains(scanFi))
                    {
                        continue;
                    }

                    var curItem = flat[scanFi];
                    if (curItem.Stmt is SemanticStatement.Branch)
                    {
                        continue;
                    }

                    if (TryExtractPiecewiseChunks(curItem, scanFi, singleDefs, defFlatIdx, wholeHolders, HasCallOrMemWriteBetween, lookup, context, pointerSize, out var candPieces)
                        && candPieces.Count > 0
                        && SemanticDefinitions.StructurallyEqual(candPieces[0].DstRoot, seed.DstRoot)
                        && TypeKey.SameDefinition(candPieces[0].StructType, seed.StructType)
                        && SemanticDefinitions.StructurallyEqual(candPieces[0].SrcExpr, seed.SrcExpr)
                        && candPieces.All(cp => cp.DstAbsOffset - cp.SrcRelOffset == dstStructStart))
                    {
                        if (candPieces.Any(p => p.PartialLaneKeepIndex >= 0))
                        {
                            var partial = candPieces[0];
                            var otherOff = partial.DstAbsOffset + partial.Width - dstStructStart;
                            if (otherOff >= 0 && otherOff < structSize)
                            {
                                aborted = true;
                                break;
                            }
                        }

                        groupPieces.AddRange(candPieces);
                        groupPositions.Add(scanFi);
                        continue;
                    }

                    // 检查介入语句是否覆写目标区间 `[dstStructStart, dstStructStart + structSize)` 或改写源 `seed.SrcExpr` 或含不可跨调用
                    if (StatementHasAnyCall(curItem.Stmt) || curItem.Stmt is SemanticStatement.MemoryFence or SemanticStatement.Return or SemanticStatement.ConditionalBranch or SemanticStatement.Throw)
                    {
                        break;
                    }

                    if (curItem.Stmt is SemanticStatement.Assign { Target: SemanticExpression.Field midFld })
                    {
                        var mr = midFld.Receiver;
                        while (mr is SemanticExpression.Field { Receiver: var imr }) mr = imr;
                        if (mr is not null && SemanticDefinitions.StructurallyEqual(mr, seed.SrcExpr))
                        {
                            aborted = true;
                            break;
                        }
                    }

                    if (curItem.Stmt is SemanticStatement.StoreIntrinsic midStore
                        && UnifiedMemoryFacts.StoreBaseIndex(midStore) is { } mbIdx
                        && mbIdx < midStore.Arguments.Length)
                    {
                        long mDisp = 0;
                        if (midStore.Arguments.Length == mbIdx + 2 && !SymbolicAddressLattice.TryEvaluateConstantInt64(midStore.Arguments[mbIdx + 1], singleDefs, out mDisp))
                        {
                            break;
                        }

                        PeelLinearRoot(midStore.Arguments[mbIdx], singleDefs, out var mRoot, out var mBaseOff);
                        if (SemanticDefinitions.StructurallyEqual(mRoot, seed.DstRoot))
                        {
                            var mw = midStore.AccessWidth > 0 ? midStore.AccessWidth : (mbIdx == 2 ? pointerSize * 2 : pointerSize);
                            var mStart = mBaseOff + mDisp;
                            if (mStart < dstStructStart + structSize && dstStructStart < mStart + mw)
                            {
                                aborted = true;
                                break;
                            }
                        }
                        else
                        {
                            // 允许在同批源分段写入第二个独立目的地（`TwoDestinationsFromTheSamePiecesBothFold`）时继续向后看？
                            // 不跨越未知目的写，另一目的地将由后续外层循环独立归并。
                            break;
                        }

                        continue;
                    }

                    if (curItem.Stmt is SemanticStatement.Assign { Target: SemanticExpression.Local })
                    {
                        continue;
                    }

                    break;
                }

                if (aborted || groupPositions.Count < 2)
                {
                    continue;
                }

                // 校验源在最早分段读取与首条分段写入之间未被改写（`SourceRewrittenBetweenPiecesIsLeftAlone`）
                var earliestReadFi = startFi;
                foreach (var gp in groupPositions)
                {
                    foreach (var loc in SemanticExpressionWalk.All(flat[gp].Stmt).OfType<SemanticExpression.Local>())
                    {
                        var curId = loc.Id;
                        for (var d = 0; d < 4; d++)
                        {
                            if (defFlatIdx.TryGetValue(curId, out var dfi) && dfi < earliestReadFi)
                            {
                                // 不把源结构体自身 `whole = ...` 的定义计入子段读取之后，只检查分段读取局部
                                if (!(seed.SrcExpr is SemanticExpression.Local srcSelf && srcSelf.Id == curId))
                                {
                                    earliestReadFi = dfi;
                                }
                            }

                            if (singleDefs.TryGetValue(curId, out var nextD) && nextD is SemanticExpression.Local nl)
                            {
                                curId = nl.Id;
                            }
                            else
                            {
                                break;
                            }
                        }
                    }
                }

                if (HasCallOrMemWriteBetween(earliestReadFi - 1, groupPositions[^1], seed.SrcExpr))
                {
                    continue;
                }

                // 校验字节覆盖：`[0, structSize)` 的每个字节要么被分段精确覆盖，要么属于已知结构体对齐填充！
                if (groupPieces.Any(gp => gp.SrcRelOffset < 0 || gp.SrcRelOffset + gp.Width > structSize))
                {
                    continue;
                }

                var covered = new bool[structSize];
                foreach (var gp in groupPieces)
                {
                    for (var b = 0; b < gp.Width; b++)
                    {
                        covered[(int)gp.SrcRelOffset + b] = true;
                    }
                }

                var allCovered = true;
                for (var b = 0; b < structSize; b++)
                {
                    if (!covered[b] && !UnifiedMemoryFacts.IsPaddingRange(seed.StructType, b, b + 1, lookup, context, pointerSize))
                    {
                        allCovered = false;
                        break;
                    }
                }

                if (!allCovered)
                {
                    continue;
                }

                // 选用 `SrcRelOffset == 0` 那一段的原始基址与位移（保留 `lowAddress, 0L` 等局部基址寄存器！），否则回退到 `DstRoot + dstStructStart`
                var zeroPiece = groupPieces.FirstOrDefault(p => p.SrcRelOffset == 0);
                var chosenBase = zeroPiece?.RawBaseArg ?? seed.DstRoot;
                var chosenDisp = zeroPiece?.RawDisp ?? dstStructStart;
                var firstSite = flat[groupPositions[0]];
                var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, firstSite.Stmt.Evidence);
                var wholeStore = new SemanticStatement.StoreIntrinsic(
                    "store.unknown",
                    [seed.SrcExpr, chosenBase, new SemanticExpression.Constant(chosenDisp, i64, firstSite.Stmt.Evidence)],
                    firstSite.Stmt.Evidence)
                {
                    AccessWidth = structSize,
                    ValueCount = 1
                };

                // 若第一条写本身就携带需要保留的跨尾通道写（极少见），优先放在主写之后；否则按各位置处理
                replacements[(firstSite.BlockId, firstSite.StmtIdx)] = wholeStore;
                for (var k = 1; k < groupPositions.Count; k++)
                {
                    var pos = groupPositions[k];
                    var site = flat[pos];
                    var matchingResidual = groupPieces.FirstOrDefault(p => p.BlockId == site.BlockId && p.StmtIdx == site.StmtIdx && p.ResidualPairStmt is not null)?.ResidualPairStmt;
                    replacements[(site.BlockId, site.StmtIdx)] = matchingResidual;
                }

                foreach (var pos in groupPositions)
                {
                    consumedPositions.Add(pos);
                    foreach (var rLoc in SemanticExpressionWalk.All(flat[pos].Stmt).OfType<SemanticExpression.Local>())
                    {
                        var curCandidate = rLoc.Id;
                        for (var hop = 0; hop < 4; hop++)
                        {
                            if (!(seed.SrcExpr is SemanticExpression.Local srcKeep && srcKeep.Id == curCandidate)
                                && !(seed.DstRoot is SemanticExpression.Local dstKeep && dstKeep.Id == curCandidate))
                            {
                                candidateDeadPieceLocals.Add(curCandidate);
                            }

                            if (singleDefs.TryGetValue(curCandidate, out var cDef) && cDef is SemanticExpression.Local nextCand)
                            {
                                curCandidate = nextCand.Id;
                            }
                            else
                            {
                                break;
                            }
                        }
                    }
                }

                folded++;
            }

            if (replacements.Count > 0)
            {
                foreach (var b in chain)
                {
                    var builder = ImmutableArray.CreateBuilder<SemanticStatement>(b.Statements.Length);
                    var bChanged = false;
                    for (var si = 0; si < b.Statements.Length; si++)
                    {
                        if (replacements.TryGetValue((b.Id, si), out var rep))
                        {
                            bChanged = true;
                            if (rep is not null)
                            {
                                builder.Add(rep);
                            }
                        }
                        else
                        {
                            builder.Add(b.Statements[si]);
                        }
                    }

                    if (bChanged)
                    {
                        blockEdits[b.Id] = b with { Statements = builder.ToImmutable() };
                    }
                }
            }
        }

        if (folded == 0)
        {
            return (method, 0);
        }

        var updated = SemanticReachability.KeepReachable(method, blockEdits);
        if (candidateDeadPieceLocals.Count > 0)
        {
            for (var prunePass = 0; prunePass < 3; prunePass++)
            {
                var usedIds = new HashSet<int>();
                foreach (var blk in updated.Blocks)
                {
                    foreach (var st in blk.Statements)
                    {
                        foreach (var r in SemanticExpressionWalk.Roots(st))
                        {
                            foreach (var n in SemanticExpressionWalk.All(r))
                            {
                                if (n is SemanticExpression.Local ul)
                                {
                                    usedIds.Add(ul.Id);
                                }
                            }
                        }
                    }
                }

                var pruneBlocks = new Dictionary<int, SemanticBlock>();
                foreach (var blk in updated.Blocks)
                {
                    var changedBlk = false;
                    var kept = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
                    foreach (var st in blk.Statements)
                    {
                        if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tl, Value: var tv }
                            && candidateDeadPieceLocals.Contains(tl.Id)
                            && !usedIds.Contains(tl.Id)
                            && !EvaluationEffects.AnyObservable(tv))
                        {
                            foreach (var subLoc in SemanticExpressionWalk.All(tv).OfType<SemanticExpression.Local>())
                            {
                                candidateDeadPieceLocals.Add(subLoc.Id);
                            }

                            changedBlk = true;
                            continue;
                        }

                        kept.Add(st);
                    }

                    if (changedBlk)
                    {
                        pruneBlocks[blk.Id] = blk with { Statements = kept.ToImmutable() };
                    }
                }

                if (pruneBlocks.Count == 0)
                {
                    break;
                }

                updated = SemanticReachability.KeepReachable(updated, pruneBlocks);
            }
        }

        return (updated, folded);
    }

    private static void PeelLinearRoot(
        SemanticExpression addrExpr,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        out SemanticExpression root,
        out long offset)
    {
        var cur = JointAnalysisState.PeelAddressCasts(addrExpr);
        long acc = 0;
        for (var d = 0; d < 8; d++)
        {
            if (cur is SemanticExpression.Local loc && singleDefs.TryGetValue(loc.Id, out var def))
            {
                var peeledDef = JointAnalysisState.PeelAddressCasts(def);
                if (peeledDef is SemanticExpression.Binary { Operator: "+" or "-" }
                    || peeledDef is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub" })
                {
                    cur = peeledDef;
                }
            }

            if (cur is SemanticExpression.Binary { Operator: "+" or "-", Left: var bl, Right: var br } bin)
            {
                if (SymbolicAddressLattice.TryEvaluateConstantInt64(br, singleDefs, out var rc))
                {
                    acc += bin.Operator == "-" ? -rc : rc;
                    cur = JointAnalysisState.PeelAddressCasts(bl);
                    continue;
                }

                if (bin.Operator == "+" && SymbolicAddressLattice.TryEvaluateConstantInt64(bl, singleDefs, out var lc))
                {
                    acc += lc;
                    cur = JointAnalysisState.PeelAddressCasts(br);
                    continue;
                }
            }

            if (cur is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var al, var ar] })
            {
                if (SymbolicAddressLattice.TryEvaluateConstantInt64(ar, singleDefs, out var ac))
                {
                    acc += ac;
                    cur = JointAnalysisState.PeelAddressCasts(al);
                    continue;
                }

                if (SymbolicAddressLattice.TryEvaluateConstantInt64(al, singleDefs, out var alc))
                {
                    acc += alc;
                    cur = JointAnalysisState.PeelAddressCasts(ar);
                    continue;
                }
            }

            if (cur is SemanticExpression.RuntimeIntrinsic { Name: "ptr.subtract" or "arm64.sub", Arguments: [var sl, var sr] }
                && SymbolicAddressLattice.TryEvaluateConstantInt64(sr, singleDefs, out var sc))
            {
                acc -= sc;
                cur = JointAnalysisState.PeelAddressCasts(sl);
                continue;
            }

            break;
        }

        root = cur;
        offset = acc;
    }

    private static bool TryExtractPiecewiseChunks(
        (int BlockId, int StmtIdx, SemanticStatement Stmt) site,
        int flatIdx,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        Dictionary<int, int> defFlatIdx,
        List<(SemanticExpression.Local Holder, int DefBlock, int DefIdx, SemanticExpression Underlying, long BaseOffset)> wholeHolders,
        Func<int, int, SemanticExpression, bool> hasCallOrMemWriteBetween,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize,
        out List<PiecewiseChunk> pieces)
    {
        pieces = [];

        bool TryMatchPieceValue(
            SemanticExpression rawVal,
            int? explicitStoreWidth,
            out SemanticExpression srcExpr,
            out TypeKey structType,
            out int structSize,
            out long srcRelOff,
            out int pieceWidth)
        {
            srcExpr = default!;
            structType = default;
            structSize = 0;
            srcRelOff = 0;
            pieceWidth = 0;

            var val = rawVal;
            var valReadFlatIdx = flatIdx;
            int? narrowCap = null;
            for (var hop = 0; hop < 6; hop++)
            {
                if (val is SemanticExpression.Unary
                    {
                        Operator: "truncate" or "cast" or "int_convert" or "uint_convert",
                        Type: TypeConstraint.Integer { Width: (8 or 16 or 32) and var truncBits },
                        Operand: var truncInner
                    })
                {
                    var capBytes = truncBits / 8;
                    narrowCap = narrowCap is { } prevCap ? Math.Min(prevCap, capBytes) : capBytes;
                    val = truncInner;
                    continue;
                }

                if (val is SemanticExpression.Local l && singleDefs.TryGetValue(l.Id, out var d))
                {
                    // 若局部自身已是整颗值类型（如 `prefix = arr[k]` 或 `whole = ...`），优先检查是否直接作为分段整值前缀写出
                    if (l.Type is TypeConstraint.ManagedValue { Type: var selfVt }
                        && !BitSliceAlgebra.IsPrimitiveSystemValueType(selfVt)
                        && lookup.UnboxedInstanceSize(selfVt, context) is > 0 and var selfSz
                        && explicitStoreWidth is > 0
                        && explicitStoreWidth.Value < selfSz
                        && d is SemanticExpression.ArrayElement)
                    {
                        srcExpr = d;
                        structType = selfVt;
                        structSize = selfSz;
                        srcRelOff = 0;
                        pieceWidth = explicitStoreWidth.Value;
                        return true;
                    }

                    if (defFlatIdx.TryGetValue(l.Id, out var dfi))
                    {
                        valReadFlatIdx = Math.Min(valReadFlatIdx, dfi);
                    }

                    val = d;
                    continue;
                }

                break;
            }

            // 1) `load.unknown` / `load.compound(srcBase [, off])`
            if (val is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: var lArgs } ld
                && lArgs.Length is 1 or 2
                && !FrameByteIntervals.IsVolatileOrAcquireLoad(ld))
            {
                long lOff = 0;
                if (lArgs.Length == 2 && !SymbolicAddressLattice.TryEvaluateConstantInt64(lArgs[1], singleDefs, out lOff))
                {
                    return false;
                }

                var w = ld.AccessWidth > 0
                    ? ld.AccessWidth
                    : (ld.Name == "load.compound"
                        ? (explicitStoreWidth ?? 16)
                        : (explicitStoreWidth ?? UnifiedMemoryFacts.FieldByteWidth(ld.Type, lookup, context, pointerSize) ?? pointerSize));
                if (narrowCap is > 0 and var cap && cap < w)
                {
                    w = cap;
                }

                if (w <= 0)
                {
                    return false;
                }

                var sBase = lArgs[0];
                if (sBase.Type is TypeConstraint.ManagedValue { Type: var sVt }
                    && !BitSliceAlgebra.IsPrimitiveSystemValueType(sVt)
                    && lookup.UnboxedInstanceSize(sVt, context) is > 0 and var sSz
                    && lOff >= 0 && lOff + w <= sSz)
                {
                    srcExpr = sBase;
                    structType = sVt;
                    structSize = sSz;
                    srcRelOff = lOff;
                    pieceWidth = w;
                    return true;
                }

                // 检查是否可归并到已加载同一底层内存的 `wholeHolder`（`PiecesReadFromMemoryAndFromItsWholeCopyAreOneSource` & `ARawElementAddressPieceJoinsTheElementsOtherPieces`）
                PeelLinearRoot(sBase, singleDefs, out var uRoot, out var uOff);
                var totalOff = uOff + lOff;
                foreach (var wh in wholeHolders)
                {
                    var whDefFi = defFlatIdx.GetValueOrDefault(wh.Holder.Id, -1);
                    var whVt = ((TypeConstraint.ManagedValue)wh.Holder.Type).Type;
                    var whSz = lookup.UnboxedInstanceSize(whVt, context) ?? 0;
                    if (whSz <= 0) continue;

                    if (SemanticDefinitions.StructurallyEqual(uRoot, wh.Underlying))
                    {
                        var rel = totalOff - wh.BaseOffset;
                        if (rel >= 0 && rel + w <= whSz
                            && !hasCallOrMemWriteBetween(Math.Min(whDefFi, valReadFlatIdx) - 1, Math.Max(whDefFi, valReadFlatIdx) + 1, uRoot))
                        {
                            srcExpr = wh.Holder;
                            structType = whVt;
                            structSize = whSz;
                            srcRelOff = rel;
                            pieceWidth = w;
                            return true;
                        }
                    }
                    else if (wh.Underlying is SemanticExpression.ArrayElement { Array: var aeArr, Index: var aeIdx }
                        && uRoot is SemanticExpression.Binary { Operator: "+", Left: var bl, Right: var br }
                        && SemanticDefinitions.StructurallyEqual(bl, aeArr)
                        && br is SemanticExpression.Binary { Operator: "*", Left: var ml, Right: var mr }
                        && SemanticDefinitions.StructurallyEqual(JointAnalysisState.PeelIntCasts(ml), JointAnalysisState.PeelIntCasts(aeIdx))
                        && SymbolicAddressLattice.TryEvaluateConstantInt64(mr, singleDefs, out var stride)
                        && stride == whSz)
                    {
                        var vecOff = ManagedArrayType.LayoutFor(pointerSize).VectorOffset;
                        var rel = totalOff - vecOff;
                        if (rel >= 0 && rel + w <= whSz
                            && !hasCallOrMemWriteBetween(Math.Min(whDefFi, valReadFlatIdx) - 1, Math.Max(whDefFi, valReadFlatIdx) + 1, aeArr))
                        {
                            srcExpr = wh.Holder;
                            structType = whVt;
                            structSize = whSz;
                            srcRelOff = rel;
                            pieceWidth = w;
                            return true;
                        }
                    }
                }

                return false;
            }

            // 2) 值类型字段链 `S.f1.f2`（含归并到持有同一裸加载源的 `wholeHolder`）
            if (TryPeelValueFieldChain(val, lookup, context, pointerSize, out var fRoot, out var fRootVt, out var fRootSz, out var fRelOff, out var fW))
            {
                var chosenRoot = fRoot;
                foreach (var wh in wholeHolders)
                {
                    if (SemanticDefinitions.StructurallyEqual(wh.Underlying, fRoot))
                    {
                        var whDefFi = defFlatIdx.GetValueOrDefault(wh.Holder.Id, -1);
                        if (!hasCallOrMemWriteBetween(Math.Min(whDefFi, valReadFlatIdx) - 1, Math.Max(whDefFi, valReadFlatIdx) + 1, fRoot))
                        {
                            chosenRoot = wh.Holder;
                            break;
                        }
                    }
                }

                srcExpr = chosenRoot;
                structType = fRootVt;
                structSize = fRootSz;
                srcRelOff = fRelOff;
                pieceWidth = explicitStoreWidth is > 0 and var expW && expW > fW && fRelOff + expW <= fRootSz
                    ? expW
                    : fW;
                return true;
            }

            return false;
        }

        if (site.Stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments: var args } store
            && UnifiedMemoryFacts.StoreBaseIndex(store) is { } addrIdx
            && addrIdx is 1 or 2
            && args.Length - addrIdx is 1 or 2)
        {
            long rawDisp = 0;
            if (args.Length == addrIdx + 2 && !SymbolicAddressLattice.TryEvaluateConstantInt64(args[addrIdx + 1], singleDefs, out rawDisp))
            {
                return false;
            }

            var rawBase = args[addrIdx];
            PeelLinearRoot(rawBase, singleDefs, out var dstRoot, out var baseOff);
            var dstAbs = baseOff + rawDisp;

            if (addrIdx == 1)
            {
                int? expW = store.AccessWidth > 0 ? store.AccessWidth : (store.Name == "store.compound" ? 16 : null);
                if (!TryMatchPieceValue(args[0], expW, out var sExpr, out var sVt, out var sSz, out var sRel, out var pW))
                {
                    return false;
                }

                pieces.Add(new PiecewiseChunk(site.BlockId, site.StmtIdx, dstRoot, dstAbs, pW, sExpr, sVt, sSz, sRel, rawBase, rawDisp));
                return true;
            }

            // `addrIdx == 2` (`store.compound(v0, v1, base [, disp])`)
            int? pairEachW = store.AccessWidth > 0 ? store.AccessWidth / 2 : null;
            var ok0 = TryMatchPieceValue(args[0], pairEachW, out var s0, out var vt0, out var sz0, out var rel0, out var w0);
            var ok1 = TryMatchPieceValue(args[1], pairEachW, out var s1, out var vt1, out var sz1, out var rel1, out var w1);
            if (ok0 && ok1
                && w0 == w1
                && TypeKey.SameDefinition(vt0, vt1)
                && SemanticDefinitions.StructurallyEqual(s0, s1)
                && rel1 == rel0 + w0)
            {
                var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, store.Evidence);
                pieces.Add(new PiecewiseChunk(site.BlockId, site.StmtIdx, dstRoot, dstAbs, w0, s0, vt0, sz0, rel0, rawBase, rawDisp));
                pieces.Add(new PiecewiseChunk(site.BlockId, site.StmtIdx, dstRoot, dstAbs + w0, w1, s1, vt1, sz1, rel1, rawBase, rawDisp + w0));
                _ = i64;
                return true;
            }

            // 第一通道属于结构体末尾，第二通道是紧随结构体之后的独立标量写（`CopyEndingInTheFirstLaneOfAPairKeepsTheOtherLane`）
            if (ok0 && !ok1)
            {
                var laneW = pairEachW ?? w0;
                if (laneW is 4 or 8 or 16 && w0 == laneW)
                {
                    var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, store.Evidence);
                    var residual = new SemanticStatement.StoreIntrinsic(
                        "store.unknown",
                        [args[1], rawBase, new SemanticExpression.Constant(rawDisp + laneW, i64, store.Evidence)],
                        store.Evidence)
                    {
                        AccessWidth = laneW,
                        ValueCount = 1
                    };
                    pieces.Add(new PiecewiseChunk(site.BlockId, site.StmtIdx, dstRoot, dstAbs, w0, s0, vt0, sz0, rel0, rawBase, rawDisp, PartialLaneKeepIndex: 1, ResidualPairStmt: residual));
                    return true;
                }
            }

            return false;
        }

        // 已降级为字段赋值的尾段：`D.f = S.f` 或 `this.hit.f = S.f`（`PrefixReadAndANestedFieldWrite` & `APairOfQuadsAndATailFieldWriteIntoAnObjectField`）
        if (site.Stmt is SemanticStatement.Assign { Target: SemanticExpression.Field lhsField, Value: var rhsVal }
            && TryMatchPieceValue(rhsVal, UnifiedMemoryFacts.FieldByteWidth(lhsField.Type, lookup, context, pointerSize), out var fSrc, out var fVt, out var fSz, out var fSrcRel, out var fWidth)
            && TryPeelDestinationFieldChain(lhsField, fVt, lookup, context, out var dstObjRoot, out var dstObjBaseOff, out var dstSubRel)
            && dstSubRel == fSrcRel)
        {
            pieces.Add(new PiecewiseChunk(
                site.BlockId,
                site.StmtIdx,
                dstObjRoot,
                dstObjBaseOff + dstSubRel,
                fWidth,
                fSrc,
                fVt,
                fSz,
                fSrcRel,
                dstObjRoot,
                dstObjBaseOff + dstSubRel));
            return true;
        }

        return false;
    }

    private static bool TryPeelValueFieldChain(
        SemanticExpression expr,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize,
        out SemanticExpression rootStruct,
        out TypeKey rootVt,
        out int rootSize,
        out long relOffset,
        out int leafWidth)
    {
        rootStruct = default!;
        rootVt = default;
        rootSize = 0;
        relOffset = 0;
        leafWidth = 0;

        if (expr is not SemanticExpression.Field)
        {
            return false;
        }

        var chain = new List<FieldKey>();
        var cur = expr;
        while (cur is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } r, Key: var fk })
        {
            chain.Add(fk);
            cur = r;
        }

        if (chain.Count == 0
            || cur.Type is not TypeConstraint.ManagedValue { Type: var vt }
            || BitSliceAlgebra.IsPrimitiveSystemValueType(vt)
            || lookup.UnboxedInstanceSize(vt, context) is not (> 0 and var sz))
        {
            return false;
        }

        long accOff = 0;
        var curVt = vt;
        TypeConstraint curType = cur.Type;
        for (var i = chain.Count - 1; i >= 0; i--)
        {
            if (!TryLookupFieldOffset(lookup, curVt, chain[i], context, out var fOff, out var fType))
            {
                return false;
            }

            accOff += fOff;
            curType = fType;
            if (i > 0)
            {
                if (fType is not TypeConstraint.ManagedValue { Type: var nextVt })
                {
                    return false;
                }

                curVt = nextVt;
            }
        }

        var w = UnifiedMemoryFacts.FieldByteWidth(curType, lookup, context, pointerSize)
            ?? UnifiedMemoryFacts.FieldByteWidth(expr.Type, lookup, context, pointerSize)
            ?? 0;
        if (w <= 0 || accOff + w > sz)
        {
            return false;
        }

        rootStruct = cur;
        rootVt = vt;
        rootSize = sz;
        relOffset = accOff;
        leafWidth = w;
        return true;
    }

    private static bool TryPeelDestinationFieldChain(
        SemanticExpression.Field lhsField,
        TypeKey expectedStructType,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out SemanticExpression dstRoot,
        out long dstStructBaseOff,
        out long subFieldRelOff)
    {
        dstRoot = default!;
        dstStructBaseOff = 0;
        subFieldRelOff = 0;

        var subChain = new List<FieldKey>();
        SemanticExpression cur = lhsField;
        while (cur is SemanticExpression.Field { IsStatic: false, Receiver: { } r, Key: var fk })
        {
            subChain.Add(fk);
            cur = r;
            if (cur.Type is TypeConstraint.ManagedValue { Type: var curVt } && TypeKey.SameDefinition(curVt, expectedStructType))
            {
                break;
            }
        }

        if (subChain.Count == 0
            || cur.Type is not TypeConstraint.ManagedValue { Type: var structVt }
            || !TypeKey.SameDefinition(structVt, expectedStructType))
        {
            return false;
        }

        long accSub = 0;
        var ownerVt = structVt;
        for (var i = subChain.Count - 1; i >= 0; i--)
        {
            if (!TryLookupFieldOffset(lookup, ownerVt, subChain[i], context, out var fOff, out var fType))
            {
                return false;
            }

            accSub += fOff;
            if (i > 0)
            {
                if (fType is not TypeConstraint.ManagedValue { Type: var nVt })
                {
                    return false;
                }

                ownerVt = nVt;
            }
        }

        if (cur is SemanticExpression.Local or SemanticExpression.Parameter)
        {
            dstRoot = cur;
            dstStructBaseOff = 0;
            subFieldRelOff = accSub;
            return true;
        }

        if (cur is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedReference } objRecv, Key: var holderFk }
            && lookup.InstanceFieldOffset(holderFk) is { } holderOff)
        {
            dstRoot = objRecv;
            dstStructBaseOff = holderOff;
            subFieldRelOff = accSub;
            return true;
        }

        return false;
    }

    private static bool TryLookupFieldOffset(
        IInstanceFieldLookup lookup,
        TypeKey owner,
        FieldKey field,
        TypeKey context,
        out long offset,
        out TypeConstraint fieldType)
    {
        offset = 0;
        fieldType = default!;
        if (lookup.ValueTypeInstanceFields(owner, context) is { } vtFields)
        {
            var found = vtFields.FirstOrDefault(f => string.Equals(f.Key.Name, field.Name, StringComparison.Ordinal));
            if (found is not null && found.Key.Name is not null)
            {
                offset = found.Offset;
                fieldType = found.Type;
                return true;
            }
        }

        var sz = lookup.UnboxedInstanceSize(owner, context) ?? 0;
        for (var probe = 0; probe < sz; probe += 4)
        {
            if (lookup.FindInstanceField(owner, probe, context) is { } fb
                && string.Equals(fb.Key.Name, field.Name, StringComparison.Ordinal))
            {
                offset = probe;
                fieldType = fb.Type;
                return true;
            }
        }

        return false;
    }
}
