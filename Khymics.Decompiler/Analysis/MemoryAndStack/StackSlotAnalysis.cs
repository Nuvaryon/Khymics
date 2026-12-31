using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public readonly record struct StackSlot(string Base, long Offset, int Size)
{
    public long End => Offset > long.MaxValue - Size ? long.MaxValue : Offset + Size;

    public override string ToString() => $"[{Base}{Offset:+#;-#;+0}, {Size}]";
}

public enum StackAccessKind
{
    Load,
    Store
}

public sealed record StackAccess(
    OperationId Operation,
    BlockId Block,
    StackAccessKind Kind,
    StackSlot Slot,
    int AddressInputIndex,
    int? ValueInputIndex,
    ValueId? AddressValue,
    bool IsVolatileOrAtomic);

public sealed record StackSlotInfo(
    StackSlot Slot,
    ImmutableArray<StackAccess> Accesses,
    bool HasOverlap,
    bool Escapes,
    bool IsPromotable,
    string? RejectionReason)
{
    /// <summary>结构体分段搬运里的一段（与相邻那段是同一颗值的字节，见 AggregateCopyPieces）。</summary>
    public bool IsAggregatePiece { get; init; }
}

public sealed class StackSlotAnalysisResult
{
    internal StackSlotAnalysisResult(
        ImmutableDictionary<StackSlot, StackSlotInfo> slots,
        ImmutableDictionary<OperationId, StackAccess> accesses,
        bool hasUnknownStackAccess,
        ImmutableArray<IndexedStackAccess> assumedIndexedAccesses = default,
        IndexedStackExtents? indexedExtents = null,
        ImmutableArray<(long Start, long End)> escapeRanges = default)
    {
        Slots = slots;
        Accesses = accesses;
        HasUnknownStackAccess = hasUnknownStackAccess;
        AssumedIndexedAccesses = assumedIndexedAccesses.IsDefault ? [] : assumedIndexedAccesses;
        IndexedExtents = indexedExtents;
        EscapeRanges = escapeRanges.IsDefault ? [] : escapeRanges;
        PromotableSlots = slots.Values.Where(info => info.IsPromotable)
            .Select(info => info.Slot)
            .ToImmutableHashSet();
    }

    public ImmutableDictionary<StackSlot, StackSlotInfo> Slots { get; }

    public ImmutableDictionary<OperationId, StackAccess> Accesses { get; }

    public ImmutableHashSet<StackSlot> PromotableSlots { get; }

    public bool HasUnknownStackAccess { get; }

    /// <summary>所在对象没有按保守区间处理的按下标访问：它们只碰哪几格是假设，要在建好的 SSA 上验证（<see cref="StackSlotAnalyzer.CheckIndexedExtents"/>）。</summary>
    public ImmutableArray<IndexedStackAccess> AssumedIndexedAccesses { get; }

    public IndexedStackExtents? IndexedExtents { get; }

    public ImmutableArray<(long Start, long End)> EscapeRanges { get; }

    public bool TryGetPromotableAccess(OperationId operation, out StackAccess access)
    {
        if (Accesses.TryGetValue(operation, out access!)
            && PromotableSlots.Contains(access.Slot))
        {
            return true;
        }

        access = null!;
        return false;
    }

    public static string VariableName(StackSlot slot) =>
        $"stack:{slot.Base}:{slot.Offset}:{slot.Size}";
}

public sealed record Mem2RegResult(
    StackSlotAnalysisResult StackAnalysis,
    ImmutableDictionary<OperationId, string> PromotedOperations,
    ImmutableHashSet<StackSlot> PromotedSlots)
{
    public bool IsPromoted(OperationId operation) => PromotedOperations.ContainsKey(operation);
}

public static class Mem2RegPromoter
{
    /// <summary>产生无副作用的提升计划；真正的 load/store 改写由 SSA rename 同步完成。</summary>
    public static Mem2RegResult Plan(StackSlotAnalysisResult analysis)
    {
        ArgumentNullException.ThrowIfNull(analysis);
        var operations = analysis.Accesses.Values
            .Where(access => analysis.PromotableSlots.Contains(access.Slot))
            .ToImmutableDictionary(
                access => access.Operation,
                access => StackSlotAnalysisResult.VariableName(access.Slot));
        return new Mem2RegResult(analysis, operations, analysis.PromotableSlots);
    }
}

public static partial class StackSlotAnalyzer
{
    /// <summary>A/B 实验：宽槽（≥16B，SIMD compound / 成对访问）不提升，留给语义层折叠。</summary>
    private static readonly bool WideSlotHoldEnabled =
        Environment.GetEnvironmentVariable("IL2CPP_HOLD_WIDE_SLOTS") == "1";

    public static StackSlotAnalysisResult Analyze(MachineMethod method) => Analyze(method, null);

    /// <param name="indexedExtents">按寄存器下标访问的帧对象各盖住哪段（见 <see cref="IndexedStackExtents"/>）；null 时全部按保守区间。</param>
    /// <param name="calleeReads">(直接调用的目标, 传参寄存器名) → 被调方入口读不读它（按被调方机器码）；null 时一律算读。</param>
    /// <param name="calleeExtent">(直接调用的目标, 传参寄存器名) → 被调方经这颗指针碰得到多远（按它的机器码）；null 时交出去的帧对象一律算到下一个边界。</param>
    public static StackSlotAnalysisResult Analyze(
        MachineMethod method,
        IndexedStackExtents? indexedExtents,
        Func<ulong, string, bool>? calleeReads = null,
        Func<ulong, string, PointerExtent?>? calleeExtent = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var inference = InferStackAddresses(method, calleeReads);
        var addresses = inference.Addresses;
        var accesses = new Dictionary<OperationId, StackAccess>();
        var escapedOffsets = new HashSet<long>(inference.MergedOffsets);
        // 交给直接调用、被调方碰到哪儿说得清的帧对象：起点 → 被调方碰到的最远末端（相对起点）。
        var knownEscapes = new Dictionary<long, long>();
        HashSet<ValueId>? usedValues = null;
        var allocations = DynamicAllocationResults(method);
        var indexedObjects = new HashSet<long>();
        var indexedAccesses = new List<IndexedStackAccess>();
        var indescribable = new HashSet<long>();
        var promotionBlockedSlots = new HashSet<StackSlot>();
        var unknownStackAccess = inference.Unresolved;
        var diagnose = Environment.GetEnvironmentVariable("IL2CPP_TRACE_STACKSLOT") == "2";
        var opcodeMap = diagnose ? BuildOpcodeMap(method) : null;
        var reachability = diagnose ? BuildReachability(method) : null;
        var inEdges = diagnose ? BuildInEdges(method) : null;

        foreach (var block in method.Blocks.Values.OrderBy(block => block.Id.Id))
        {
            foreach (var operation in block.Operations)
            {
                if (operation.Opcode is MachineOpcode.Load or MachineOpcode.Store)
                {
                    var access = TryCreateAccess(method, block.Id, operation, addresses);
                    if (access is null && IndexedStackObject(method, operation, addresses) is { } indexedObject)
                    {
                        indexedObjects.Add(indexedObject);
                        if (DescribeIndexedAccess(method, operation, indexedObject) is { } indexed)
                        {
                            indexedAccesses.Add(indexed);
                        }
                        else
                        {
                            indescribable.Add(indexedObject);
                        }
                    }
                    else if (access is null)
                    {
                        var isStack = operation.MemoryRegion == MemoryRegion.Stack
                            || HasStackAttribute(operation);
                        unknownStackAccess |= isStack;
                        if (isStack && diagnose)
                        {
                            DumpUnknownAccess(
                                method,
                                block.Id,
                                operation,
                                inference,
                                opcodeMap!,
                                reachability!,
                                inEdges!);
                        }
                    }
                    else
                    {
                        if (IsPromotionBlocked(method, operation))
                        {
                            promotionBlockedSlots.Add(access.Slot);
                        }

                        accesses[operation.Id] = access;
                    }
                }

                MarkEscapes(method, operation, addresses, escapedOffsets, allocations, calleeReads, calleeExtent, knownEscapes, ref usedValues);
            }
        }

        var aggregatePieces = AggregateCopyPieces(method, accesses);
        var grouped = accesses.Values
            .GroupBy(access => access.Slot)
            .ToDictionary(group => group.Key, group => group.ToImmutableArray());
        var overlapping = new HashSet<StackSlot>();
        var slots = grouped.Keys.ToArray();
        Array.Sort(slots, static (a, b) =>
        {
            var cmp = string.CompareOrdinal(a.Base, b.Base);
            if (cmp != 0)
            {
                return cmp;
            }

            cmp = a.Offset.CompareTo(b.Offset);
            return cmp != 0 ? cmp : a.Size.CompareTo(b.Size);
        });
        for (var i = 0; i < slots.Length;)
        {
            var runBase = slots[i].Base;
            StackSlot? maxSlot = null;
            var maxEnd = long.MinValue;
            while (i < slots.Length && string.Equals(slots[i].Base, runBase, StringComparison.Ordinal))
            {
                var cur = slots[i++];
                if (cur.Size <= 0)
                {
                    continue;
                }

                if (maxSlot is { } prev && cur.Offset < maxEnd)
                {
                    overlapping.Add(prev);
                    overlapping.Add(cur);
                }

                if (cur.End > maxEnd)
                {
                    maxEnd = cur.End;
                    maxSlot = cur;
                }
            }
        }

        var result = new Dictionary<StackSlot, StackSlotInfo>();
        // 说不清下标的那次访问（没有下标输入的编号）没法验证：所在对象只能按保守区间。
        if (indexedExtents is not null && indescribable.Count != 0)
        {
            indexedExtents = indexedExtents with { Conservative = indexedExtents.Conservative.Union(indescribable) };
        }

        foreach (var conservative in escapedOffsets)
        {
            knownEscapes.Remove(conservative);
        }

        var allocationBoundaries = AllocationBoundaries(method, addresses, allocations);
        var escapeRanges = BuildEscapeRanges(escapedOffsets, indexedObjects, indexedExtents, allocationBoundaries, knownEscapes);
        // 被调方碰到哪儿只说明它读写哪几格；交出去的那颗对象（按引用传的值类型实参副本、sret 缓冲）可能比这长——调用方照样逐字段写满，
        // 只是被调方用不到后面几个字段（TrackTerrainLine.RefineEdge 只读 end 的前 28 字节，`hit` 在 +28）。有读的格按精确区间提升（转发才有用），
        // 只写不读的格仍按不知道范围时的区间（到下一个边界）算逃逸：提升了也没有读可转发，只会把这次写当死定义删掉，副本就不再是整颗值的拷贝。
        var unboundedRanges = knownEscapes.Count == 0
            ? escapeRanges
            : BuildEscapeRanges([.. escapedOffsets.Union(knownEscapes.Keys)], indexedObjects, indexedExtents, allocationBoundaries);
        var mergedEscapeRanges = CoalesceSortedRanges(escapeRanges);
        var mergedUnboundedRanges = ReferenceEquals(unboundedRanges, escapeRanges)
            ? mergedEscapeRanges
            : CoalesceSortedRanges(unboundedRanges);
        ControlFlowGraph? cfg = null;
        DominanceInfo? dominance = null;
        Dictionary<BlockId, Dictionary<OperationId, int>>? opOrderByBlock = null;
        // 出参区（AAPCS64 NSAA）：寄存器用完之后的实参写在调用时 sp 起的最低几格，被调方经它自己的入口 sp 读，
        // 本方法从不读。不仅保护「低于方法最低读」的只写槽，也按调用点实际 sp 保护从 `[callSp + 0]` 起连续写出、
        // 且写与调用之间未被读回的出参区间（防止 clang 复用 `[sp+0]` 作溢出错杀 `[sp+8]` 上的出参）。
        var hasCalls = method.Blocks.Values.Any(block => block.Operations.Any(operation => operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall));
        var lowestRead = grouped
            .Where(pair => pair.Value.Any(access => access.Kind == StackAccessKind.Load))
            .Select(pair => pair.Key.Offset)
            .DefaultIfEmpty(long.MaxValue)
            .Min();
        var outgoingCallRanges = hasCalls
            ? CollectContiguousOutgoingArgumentRanges(method, accesses, addresses)
            : [];
        var mergedOutgoingCallRanges = CoalesceSortedRanges(outgoingCallRanges);
        foreach (var (slot, slotAccesses) in grouped)
        {
            // 逃逸地址 A 指向的对象大小未知（外部按整个值类型读写），覆盖区间从 A 算到下一个逃逸地址之前
            // （见 BuildEscapeRanges）。只标「A 落在槽内」会漏掉对象的后续分量（&Vector3 只指向 x/y，z 在对象内更深处）。
            var hasLoad = false;
            var hasStore = false;
            var volatileOrAtomic = false;
            foreach (var acc in slotAccesses)
            {
                if (acc.Kind == StackAccessKind.Load)
                {
                    hasLoad = true;
                }
                else
                {
                    hasStore = true;
                }

                if (acc.IsVolatileOrAtomic)
                {
                    volatileOrAtomic = true;
                }
            }

            var escapes = OverlapsSortedRanges(mergedEscapeRanges, slot.Offset, slot.End)
                || !hasLoad && OverlapsSortedRanges(mergedUnboundedRanges, slot.Offset, slot.End);
            var hasOverlap = overlapping.Contains(slot);
            // 本方法内从未写过的槽：读到的值来自方法外部（入参区 / caller 的帧），
            // 提升成变量会把「从内存读外部值」变成「读未定义变量」。
            var readOnly = !hasStore;
            var holdWide = WideSlotHoldEnabled && slot.Size >= 16;
            // definite assignment 的对应物：读之前必须被某次写支配。否则读的是
            // 「进入方法时内存里的值」/ 循环上一轮的值，提升成变量只会读到 undef
            // （`ldr x8,[sp+#x]` 在「写」之前被展开的循环里反复读的正是这种）。
            var writeCovered = HasDominatingWriteForEveryRead(method, slotAccesses, ref cfg, ref dominance, ref opOrderByBlock);
            var writeOnly = !hasLoad;
            var outgoing = hasCalls
                && writeOnly
                && (slot.Offset < lowestRead
                    || OverlapsSortedRanges(mergedOutgoingCallRanges, slot.Offset, slot.End));
            var aggregatePiece = aggregatePieces.Contains(slot);
            var promotionBlocked = promotionBlockedSlots.Contains(slot) || readOnly || holdWide
                || !writeCovered || outgoing || aggregatePiece;
            var promotable = !unknownStackAccess && !escapes && !hasOverlap && !volatileOrAtomic
                && !promotionBlocked;
            var reason = unknownStackAccess
                ? "存在无法归属到常量 SP 偏移的栈访问。"
                : escapes
                    ? "栈地址逃逸到非局部内存操作。"
                    : hasOverlap
                        ? "栈槽与另一不同范围的栈槽重叠。"
                        : volatileOrAtomic
                            ? "volatile/atomic 访问不得提升。"
                            : readOnly
                                ? "本方法内从未写过该槽（入参区/外部值），提升会读到未定义变量。"
                                : !writeCovered
                                    ? "存在读访问不被任何写支配（读的是进入方法时的内存值）。"
                                    : outgoing
                                        ? "出参区（只写不读、在本方法最低的读之下）：被调方读的栈传实参。"
                                    : aggregatePiece
                                        ? "结构体分段搬运里的一段：与相邻那段是同一颗值的字节。"
                                    : promotionBlocked
                                        ? "带写回（pre/post-index）的访问提升会丢失 sp 更新。"
                                        : null;
            result[slot] = new StackSlotInfo(
                slot,
                slotAccesses,
                hasOverlap,
                escapes,
                promotable,
                reason)
            {
                IsAggregatePiece = aggregatePiece
            };
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STACKSLOT") is { Length: > 0 } traceLevel
            && traceLevel != "0")
        {
            Console.Error.WriteLine(
                $"[stackslot] {method.Method}\tunknown={unknownStackAccess}\tslots={result.Count}\tpromotable={result.Values.Count(info => info.IsPromotable)}"
                + $"\tescape={result.Values.Count(info => info.Escapes)}\toverlap={result.Values.Count(info => info.HasOverlap)}");
            if (traceLevel is "2" or "3" && (escapedOffsets.Count != 0 || indexedObjects.Count != 0 || traceLevel == "3"))
            {
                Console.Error.WriteLine(
                    $"[sse] {method.Method}\tescOffsets=[{string.Join(",", escapedOffsets.OrderBy(value => value))}]"
                    + $"\tmerged=[{string.Join(",", inference.MergedOffsets.OrderBy(value => value))}]"
                    + $"\tindexed=[{string.Join(",", indexedObjects.OrderBy(value => value).Select(value => indexedExtents is null || indexedExtents.Conservative.Contains(value) ? $"{value}:保守" : $"{value}:[{string.Join(" ", indexedExtents.Proven.GetValueOrDefault(value, []).Select(range => $"{range.Start}..{range.End}"))}]"))}]");
                foreach (var (slot, info) in result.Where(pair => pair.Value.Escapes || traceLevel == "3" && !pair.Value.IsPromotable).OrderBy(pair => pair.Key.Offset))
                {
                    Console.Error.WriteLine(
                        $"[sse] {method.Method}\tslot=[{slot.Offset},{slot.End})\tpromotable={info.IsPromotable}\treason={info.RejectionReason}");
                }
            }
        }

        if (diagnose)
        {
            DumpInferenceSummary(method, inference);
        }

        return new StackSlotAnalysisResult(
            result.ToImmutableDictionary(),
            accesses.ToImmutableDictionary(),
            unknownStackAccess,
            [.. indexedAccesses.Where(access => indexedExtents is not null && !indexedExtents.Conservative.Contains(access.Object))],
            indexedExtents,
            [.. escapeRanges]);
    }

    /// <summary>
    /// 结构体被拆成几段搬：同一块里两次读（基址相同、位移首尾相接）读出的值原样写到另一处（基址相同、位移以同样间距首尾相接），
    /// 是 clang 展开的聚合体拷贝（<c>ldr q0, [x8, #0x20]; ldr x8, [x8, #0x30]; str q0, [sp]; str x8, [sp, #0x10]</c>：一颗 24 字节的
    /// CardData 从数组元素搬进帧）。落在栈上的那几段是同一颗值的字节，不是各自独立的溢出槽：后 8 字节按标量提升成变量，
    /// 帧上那颗结构体就只剩前 16 字节，整颗拷贝（<c>return cardData</c>）再也并不回来。
    /// 只看 LDR/STR 立即数寻址的位移与访问宽度，与类型、脚本、Unity 版本无关；成对、写回、寄存器变址、单 lane 的访存不算。
    /// </summary>
    private static HashSet<StackSlot> AggregateCopyPieces(
        MachineMethod method,
        IReadOnlyDictionary<OperationId, StackAccess> accesses)
    {
        var pieces = new HashSet<StackSlot>();
        foreach (var block in method.Blocks.Values)
        {
            // 块内的值编号：同一块里读寄存器拿到的就是这块里最近一次写它的结果。
            var loads = new Dictionary<ValueId, MachineOperation>();
            var copies = new List<(string Source, long SourceOffset, string Destination, long DestinationOffset, int Size, OperationId Load, OperationId Store)>();
            foreach (var operation in block.Operations)
            {
                if (!IsPlainImmediateAccess(operation))
                {
                    continue;
                }

                if (operation.Opcode == MachineOpcode.Load)
                {
                    if (operation.Outputs.Length == 1)
                    {
                        loads[operation.Outputs[0]] = operation;
                    }

                    continue;
                }

                if (operation.Opcode != MachineOpcode.Store
                    || operation.Inputs.Length == 0
                    || !loads.TryGetValue(operation.Inputs[0], out var load)
                    || CopyEndpoint(load, accesses) is not var (source, sourceOffset, sourceSize)
                    || CopyEndpoint(operation, accesses) is not var (destination, destinationOffset, destinationSize)
                    || sourceSize != destinationSize)
                {
                    continue;
                }

                copies.Add((source, sourceOffset, destination, destinationOffset, sourceSize, load.Id, operation.Id));
            }

            if (copies.Count >= 2)
            {
                var byEndpoint = new Dictionary<(string Source, long SourceOffset, string Destination, long DestinationOffset), List<(OperationId Load, OperationId Store)>>(copies.Count);
                foreach (var item in copies)
                {
                    var key = (item.Source, item.SourceOffset, item.Destination, item.DestinationOffset);
                    if (!byEndpoint.TryGetValue(key, out var list))
                    {
                        byEndpoint[key] = list = [];
                    }

                    list.Add((item.Load, item.Store));
                }

                foreach (var first in copies)
                {
                    var nextKey = (first.Source, first.SourceOffset + first.Size, first.Destination, first.DestinationOffset + first.Size);
                    if (!byEndpoint.TryGetValue(nextKey, out var followers))
                    {
                        continue;
                    }

                    if (accesses.TryGetValue(first.Load, out var firstLoadAcc))
                    {
                        pieces.Add(firstLoadAcc.Slot);
                    }

                    if (accesses.TryGetValue(first.Store, out var firstStoreAcc))
                    {
                        pieces.Add(firstStoreAcc.Slot);
                    }

                    foreach (var (secondLoad, secondStore) in followers)
                    {
                        if (accesses.TryGetValue(secondLoad, out var secondLoadAcc))
                        {
                            pieces.Add(secondLoadAcc.Slot);
                        }

                        if (accesses.TryGetValue(secondStore, out var secondStoreAcc))
                        {
                            pieces.Add(secondStoreAcc.Slot);
                        }
                    }
                }
            }
        }

        return pieces;
    }

    private static bool IsPlainImmediateAccess(MachineOperation operation) =>
        operation.Opcode is MachineOpcode.Load or MachineOpcode.Store
        && !IsTrue(operation, "pair")
        && !IsTrue(operation, "writeback")
        && !operation.Attributes.ContainsKey("indexInput")
        && !operation.Attributes.ContainsKey("vector-lane")
        && (operation.Opcode != MachineOpcode.Store || TryInt(operation, out var value, "valueInput") && value == 0);

    /// <summary>访存的「基址 + 位移 + 宽」：栈上按帧偏移（几个不同的 sp 派生值指的是同一帧），别处按地址值本身。</summary>
    private static (string Base, long Offset, int Size)? CopyEndpoint(
        MachineOperation operation,
        IReadOnlyDictionary<OperationId, StackAccess> accesses)
    {
        if (accesses.TryGetValue(operation.Id, out var access))
        {
            return ($"stack:{access.Slot.Base}", access.Slot.Offset, access.Slot.Size);
        }

        if (!TryInt(operation, out var addressIndex, "addressInput")
            || addressIndex < 0
            || addressIndex >= operation.Inputs.Length
            || !TryInt(operation, out var size, "size")
            || size <= 0
            || !TryLong(operation, out var displacement, "displacement"))
        {
            return null;
        }

        return ($"value:{operation.Inputs[addressIndex].Id}", displacement, size);
    }

    /// <summary>每方法的 sp live-in 推断覆盖率（IL2CPP_TRACE_STACKSLOT=2）。定位传播链断点。</summary>
    private static void DumpInferenceSummary(
        MachineMethod method,
        StackAddressInference inference)
    {
        var entry = method.EntryBlock;
        var entryLive = method.Blocks.TryGetValue(entry, out var entryBlock)
            ? StackPointerLiveIns(method, entryBlock).ToArray()
            : [];
        var total = 0;
        var known = 0;
        var ambiguousCount = 0;
        foreach (var block in method.Blocks.Values)
        {
            foreach (var liveIn in StackPointerLiveIns(method, block))
            {
                total++;
                if (inference.Addresses.ContainsKey(liveIn))
                {
                    known++;
                }
                else if (inference.Ambiguous.Contains(liveIn))
                {
                    ambiguousCount++;
                }
            }
        }

        Console.Error.WriteLine(
            $"[ssi] {method.Method}\tentry={entry.Id}"
            + $"\tentryLive={entryLive.Length}"
            + $"\tentrySeeded={entryLive.Count(id => inference.Addresses.ContainsKey(id))}"
            + $"\tliveInTotal={total}\tliveInKnown={known}\tliveInAmb={ambiguousCount}");

        if (known == total)
        {
            return;
        }

        string State(ValueId id) =>
            inference.Addresses.ContainsKey(id) ? "known"
            : inference.Ambiguous.Contains(id) ? "amb"
            : inference.EverKnown.Contains(id) ? "ever"
            : "none";

        string OutState(BlockId id) =>
            !inference.BlockOut.TryGetValue(id, out var value) ? "?"
            : value is null ? "null"
            : "known";

        var detailedPreds = new Dictionary<BlockId, List<string>>();
        foreach (var candidate in method.Blocks.Values)
        {
            foreach (var edge in candidate.Successors)
            {
                if (edge.Target is not { } target)
                {
                    continue;
                }

                if (!detailedPreds.TryGetValue(target, out var list))
                {
                    detailedPreds[target] = list = [];
                }

                list.Add($"{candidate.Id.Id}:{edge.Kind}(out={OutState(candidate.Id)})");
            }
        }

        var abi = TargetAbiDescriptor.For(method.Abi);
        foreach (var block in method.Blocks.Values.OrderBy(item => item.Id.Id))
        {
            var liveIns = StackPointerLiveIns(method, abi, block).ToArray();
            var writes = new List<(OperationId Operation, ValueId Value)>();
            foreach (var operation in block.Operations)
            {
                foreach (var output in operation.Outputs)
                {
                    if (method.Values.TryGetValue(output, out var value)
                        && IsStackPointer(abi, value.Register))
                    {
                        writes.Add((operation.Id, output));
                    }
                }
            }

            // 全量输出：断链追踪需要看到「不碰 sp 的中间块」如何继承状态。
            Console.Error.WriteLine(
                $"[ssl] {method.Method}\tblock={block.Id.Id}\tstart=0x{block.StartAddress:x}"
                + $"\tspIn=[{string.Join(",", liveIns.Select(id => $"{id.Id}:{State(id)}"))}]"
                + $"\tspOut=[{string.Join(",", writes.Select(item => $"{item.Operation.Id}->{item.Value.Id}:{State(item.Value)}"))}]"
                + $"\tout={OutState(block.Id)}"
                + $"\tin={string.Join(",", detailedPreds.GetValueOrDefault(block.Id, []))}");
        }
    }

    /// <summary>每个读都必须被某次写支配（definite assignment 的对应物）。写支配读才允许
    /// 提升；否则读的是「进入方法时的内存值」或「循环上一轮写入的值」——提升成变量后
    /// 会读到 undef（展开循环里先读后写的共享中转槽是典型：读在展开体内、写在循环之后）。</summary>
    private static bool HasDominatingWriteForEveryRead(
        MachineMethod method,
        ImmutableArray<StackAccess> slotAccesses,
        ref ControlFlowGraph? cfg,
        ref DominanceInfo? dominance,
        ref Dictionary<BlockId, Dictionary<OperationId, int>>? opOrderByBlock)
    {
        var hasRead = false;
        foreach (var access in slotAccesses)
        {
            if (access.Kind == StackAccessKind.Load)
            {
                hasRead = true;
                break;
            }
        }

        if (!hasRead)
        {
            // 只写不读的槽：提升无害（写进变量没人读）。
            return true;
        }

        var writes = slotAccesses
            .Where(access => access.Kind == StackAccessKind.Store)
            .ToArray();
        if (writes.Length == 0)
        {
            return false;
        }

        // 按每块内指令顺序建表并跨全方法所有栈槽复用，避免克隆/拆尾后 Operation.Id 与真实块内执行次序不一致且避免 O(Slots * Ops) 重复建表。
        var orderCache = opOrderByBlock ??= new Dictionary<BlockId, Dictionary<OperationId, int>>();
        int OrderOf(BlockId blockId, OperationId opId)
        {
            if (!orderCache.TryGetValue(blockId, out var map))
            {
                if (method.Blocks.TryGetValue(blockId, out var block))
                {
                    map = new Dictionary<OperationId, int>(block.Operations.Count);
                    for (var i = 0; i < block.Operations.Count; i++)
                    {
                        map[block.Operations[i].Id] = i;
                    }
                }
                else
                {
                    map = [];
                }

                orderCache[blockId] = map;
            }

            return map.TryGetValue(opId, out var idx) ? idx : opId.Id;
        }

        foreach (var read in slotAccesses)
        {
            if (read.Kind != StackAccessKind.Load)
            {
                continue;
            }

            var readOrder = OrderOf(read.Block, read.Operation);
            var covered = false;
            foreach (var write in writes)
            {
                if (write.Block == read.Block)
                {
                    if (OrderOf(write.Block, write.Operation) < readOrder)
                    {
                        covered = true;
                        break;
                    }

                    continue;
                }

                dominance ??= DominanceAnalysis.Compute(cfg ??= ControlFlowGraph.FromMachine(method));
                if (dominance.Dominates(write.Block, read.Block))
                {
                    covered = true;
                    break;
                }
            }

            if (covered)
            {
                continue;
            }

            // 严格定值分析（definite assignment）：从方法入口出发，若所有到达 read.Block 的路径都必然先经过至少一次写
            // （例如 if/else 两分支各自写入后在汇合块读取），则安全可提升；
            // 若存在一条不经任何写即可从入口到达 read 的路径（单侧分支写、或入口直接先读后写），禁止提升！
            cfg ??= ControlFlowGraph.FromMachine(method);
            if (!CanReachWithoutWrite(cfg, method.EntryBlock, read.Block, readOrder, writes, OrderOf))
            {
                continue;
            }

            return false;
        }

        return true;
    }

    /// <summary>判断是否存在一条从 <paramref name="entry"/> 出发、中途未经过对本槽的写而直达 <paramref name="targetBlock"/> 读点的路径。</summary>
    private static bool CanReachWithoutWrite(
        ControlFlowGraph graph,
        BlockId entry,
        BlockId targetBlock,
        int targetReadOrder,
        StackAccess[] writes,
        Func<BlockId, OperationId, int> orderOf)
    {
        var writeBlocks = new HashSet<BlockId>();
        var targetHasWriteBeforeRead = false;
        foreach (var write in writes)
        {
            if (write.Block == targetBlock)
            {
                if (orderOf(write.Block, write.Operation) < targetReadOrder)
                {
                    targetHasWriteBeforeRead = true;
                }
            }
            else
            {
                writeBlocks.Add(write.Block);
            }
        }

        if (targetHasWriteBeforeRead)
        {
            return false;
        }

        if (entry == targetBlock)
        {
            return true;
        }

        if (writeBlocks.Contains(entry))
        {
            return false;
        }

        var visited = new HashSet<BlockId> { entry };
        var work = new Stack<BlockId>();
        work.Push(entry);
        while (work.Count != 0)
        {
            var current = work.Pop();
            foreach (var successor in graph.SuccessorsOf(current))
            {
                if (successor == targetBlock)
                {
                    return true;
                }

                if (writeBlocks.Contains(successor))
                {
                    continue;
                }

                if (visited.Add(successor))
                {
                    work.Push(successor);
                }
            }
        }

        return false;
    }

    /// <summary>
    /// 逃逸地址 A 的覆盖区间：A 指向的那颗对象有多大这里不知道（被调方按它自己的类型读写，sret 缓冲、out / ref 实参、memcpy 的两端都是），
    /// 所以从 A 起一直算到下一个逃逸地址（那是另一颗对象）之前，再以 512B 封顶。
    /// 以前只沿本方法访问过的槽首尾相接地往后延伸：TerrainGLBExporter.BuildGlbEntries 里 `add x8, sp, #0x70; bl List.get_Item` 的 sret 结果
    /// 前 0x68 字节 memcpy 走、最后 8 字节（Name）单独 `ldr x22, [sp, #0xd8]`，A 处没有直接访问，区间长度为 0，那一格被当成本方法自己的变量提升，
    /// 被调方经 x8 的写看不见，读成了入口 live-in，后来写成 `null != "terrain"`（静默错码）。
    /// 按寄存器下标访问的对象（<paramref name="indexedObjects"/>）也是一颗对象的起点，照样截断别人的区间；它自己盖住哪段看
    /// <paramref name="indexedExtents"/>：保守的同上，其余只盖已证明（或正待验证）的那几段下标落点。
    /// </summary>
    /// <param name="allocationEnds">动态栈分配之前的 sp（新对象占 [新 sp, 旧 sp)）：分配出来的对象伸不过它，只作边界、不是逃逸的起点。</param>
    /// <param name="knownEscapes">交给直接调用、被调方碰得到哪儿说得清的对象：只盖 [起点, 起点 + 被调方碰到的最远末端)，也是别的对象的边界。</param>
    /// <summary>
    /// 收集每个调用点前从当前 <c>callSp</c> 起连续写出（写后至调用间未被读回）的出参区字节区间：
    /// 即使 <c>[callSp + 0]</c> 在方法别处被复用为溢出槽（导致 <c>lowestRead == callSp</c>），
    /// 紧接其上的 <c>[callSp + 8]</c> 等出参槽仍能被准确保护、绝不误删。
    /// </summary>
    private static List<(long Start, long End)> CollectContiguousOutgoingArgumentRanges(
        MachineMethod method,
        IReadOnlyDictionary<OperationId, StackAccess> accesses,
        IReadOnlyDictionary<ValueId, StackAddress> addresses)
    {
        var abi = TargetAbiDescriptor.For(method.Abi);
        var ranges = new List<(long Start, long End)>();
        foreach (var block in method.Blocks.Values)
        {
            long? currentSp = null;
            var pendingStores = new List<(long Start, long End)>();
            foreach (var op in block.Operations)
            {
                foreach (var output in op.Outputs)
                {
                    if (method.Values.TryGetValue(output, out var val)
                        && abi.IsStackPointerRegister(val.Register)
                        && addresses.TryGetValue(output, out var spAddr))
                    {
                        currentSp = spAddr.Offset;
                    }
                }

                if (accesses.TryGetValue(op.Id, out var access))
                {
                    if (access.Kind == StackAccessKind.Store)
                    {
                        pendingStores.Add((access.Slot.Offset, access.Slot.End));
                    }
                    else
                    {
                        // 被本方法读回的区间不再是本次调用前「只写待传」的出参写。
                        pendingStores.RemoveAll(s => s.Start < access.Slot.End && access.Slot.Offset < s.End);
                    }
                }

                if (op.Opcode is MachineOpcode.Call or MachineOpcode.TailCall)
                {
                    var callSp = currentSp;
                    if (callSp is null && pendingStores.Count > 0)
                    {
                        callSp = pendingStores.Min(s => s.Start);
                    }

                    if (callSp is { } baseSp && pendingStores.Count > 0)
                    {
                        var ordered = pendingStores
                            .Where(s => s.Start >= baseSp)
                            .OrderBy(s => s.Start)
                            .ToList();
                        var cursor = baseSp;
                        foreach (var (sStart, sEnd) in ordered)
                        {
                            // 允许最多 8 字节对齐填充间隙（例如 16B 对齐结构体前空 8B）。
                            if (sStart <= cursor + 8)
                            {
                                if (sEnd > cursor)
                                {
                                    cursor = sEnd;
                                }
                            }
                            else
                            {
                                break;
                            }
                        }

                        if (cursor > baseSp)
                        {
                            ranges.Add((baseSp, cursor));
                        }
                    }

                    pendingStores.Clear();
                }
            }
        }

        return ranges;
    }

    private static List<(long Start, long End)> BuildEscapeRanges(
        HashSet<long> escapedOffsets,
        HashSet<long> indexedObjects,
        IndexedStackExtents? indexedExtents,
        IReadOnlySet<long>? allocationEnds = null,
        IReadOnlyDictionary<long, long>? knownEscapes = null)
    {
        var ranges = new List<(long Start, long End)>();
        foreach (var (start, extent) in knownEscapes ?? new Dictionary<long, long>())
        {
            if (extent > 0)
            {
                ranges.Add((start, start + extent));
            }
        }

        var open = new HashSet<long>(escapedOffsets);
        foreach (var indexed in indexedObjects)
        {
            if (indexedExtents is null || indexedExtents.Conservative.Contains(indexed))
            {
                open.Add(indexed);
            }
            else if (indexedExtents.Proven.TryGetValue(indexed, out var proven))
            {
                ranges.AddRange(proven);
            }
        }

        // knownEscapes 与已证有界的 indexedObjects 均可能是父结构体内部的子字段/定长数组，
        // 绝不可用它们截断外层父结构体的开放逃逸区间！仅开放逃逸起点与动态栈分配边界可作分段边界，且不设 4096B 硬上限。
        var boundaries = open.Union(allocationEnds ?? new HashSet<long>()).OrderBy(value => value).ToArray();
        foreach (var start in open)
        {
            var idx = Array.BinarySearch(boundaries, start);
            var nextIdx = idx >= 0 ? idx + 1 : ~idx;
            var end = nextIdx < boundaries.Length ? boundaries[nextIdx] : long.MaxValue;
            ranges.Add((start, end));
        }

        return ranges;
    }

    private static (long Start, long End)[] CoalesceSortedRanges(List<(long Start, long End)> ranges)
    {
        if (ranges.Count == 0)
        {
            return [];
        }

        var sorted = ranges.Where(r => r.End > r.Start).ToArray();
        if (sorted.Length == 0)
        {
            return [];
        }

        Array.Sort(sorted, static (a, b) =>
        {
            var cmp = a.Start.CompareTo(b.Start);
            return cmp != 0 ? cmp : a.End.CompareTo(b.End);
        });
        var merged = new List<(long Start, long End)>(sorted.Length);
        var current = sorted[0];
        for (var i = 1; i < sorted.Length; i++)
        {
            var next = sorted[i];
            if (next.Start <= current.End)
            {
                if (next.End > current.End)
                {
                    current = (current.Start, next.End);
                }
            }
            else
            {
                merged.Add(current);
                current = next;
            }
        }

        merged.Add(current);
        return merged.ToArray();
    }

    private static bool OverlapsSortedRanges((long Start, long End)[] coalesced, long start, long end)
    {
        if (coalesced.Length == 0 || end <= start)
        {
            return false;
        }

        int lo = 0, hi = coalesced.Length - 1;
        while (lo <= hi)
        {
            var mid = lo + ((hi - lo) >> 1);
            var (rStart, rEnd) = coalesced[mid];
            if (rEnd <= start)
            {
                lo = mid + 1;
            }
            else if (rStart >= end)
            {
                hi = mid - 1;
            }
            else
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>unknown 访存的成因明细（IL2CPP_TRACE_STACKSLOT=2）。用于统计推断链断在哪里。</summary>
    private static void DumpUnknownAccess(
        MachineMethod method,
        BlockId block,
        MachineOperation operation,
        StackAddressInference inference,
        Dictionary<OperationId, MachineOpcode> opcodes,
        HashSet<BlockId> reachable,
        Dictionary<BlockId, string> inEdges)
    {
        var addressIndex = TryInt(operation, out var configured, "addressInput", "address.input")
            ? configured
            : 0;
        var hasValue = addressIndex >= 0 && addressIndex < operation.Inputs.Length;
        var valueText = "none";
        var kind = "none";
        var register = "-";
        var constant = "-";
        var definition = "-";
        var inAddresses = false;
        var wasAmbiguous = false;
        var everKnown = false;
        if (hasValue)
        {
            var valueId = operation.Inputs[addressIndex];
            valueText = valueId.ToString();
            inAddresses = inference.Addresses.ContainsKey(valueId);
            wasAmbiguous = inference.Ambiguous.Contains(valueId);
            everKnown = inference.EverKnown.Contains(valueId);
            if (method.Values.TryGetValue(valueId, out var value))
            {
                kind = value.Kind.ToString();
                register = value.Register ?? "-";
                constant = value.Constant?.ToString("x", CultureInfo.InvariantCulture) ?? "-";
                if (value.Definition is { } definitionId
                    && opcodes.TryGetValue(definitionId, out var opcode))
                {
                    definition = opcode.ToString();
                }
            }
        }

        Console.Error.WriteLine(
            $"[ssu] {method.Method}\tblock={block.Id}\t{operation.Opcode}"
            + (operation.Attributes.GetValueOrDefault("mnemonic") is { } mnemonic ? $"/{mnemonic}" : string.Empty)
            + $"\tregion={operation.MemoryRegion}\tstackAttr={HasStackAttribute(operation)}"
            + $"\taddrIdx={addressIndex}\tinput={valueText}"
            + $"\tkind={kind}\treg={register}\tconst={constant}\tdef={definition}"
            + $"\tsize={AccessSize(method, operation, addressIndex)}"
            + $"\tinAddr={inAddresses}\tamb={wasAmbiguous}\tever={everKnown}"
            + $"\tnInputs={operation.Inputs.Length}"
            + $"\treach={(reachable.Contains(block) ? "Y" : "N")}"
            + $"\tin={inEdges.GetValueOrDefault(block, "-")}");
    }

    private static HashSet<BlockId> BuildReachability(MachineMethod method)
    {
        var reachable = new HashSet<BlockId>();
        var work = new Stack<BlockId>();
        if (method.Blocks.ContainsKey(method.EntryBlock))
        {
            reachable.Add(method.EntryBlock);
            work.Push(method.EntryBlock);
        }

        while (work.Count != 0)
        {
            var id = work.Pop();
            if (!method.Blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var edge in block.Successors)
            {
                if (edge.Target is { } target && reachable.Add(target))
                {
                    work.Push(target);
                }
            }
        }

        return reachable;
    }

    private static Dictionary<BlockId, string> BuildInEdges(MachineMethod method)
    {
        var result = new Dictionary<BlockId, List<string>>();
        foreach (var block in method.Blocks.Values)
        {
            foreach (var edge in block.Successors)
            {
                if (edge.Target is not { } target)
                {
                    continue;
                }

                if (!result.TryGetValue(target, out var list))
                {
                    result[target] = list = [];
                }

                if (list.Count < 8)
                {
                    list.Add($"{block.Id.Id}:{edge.Kind}");
                }
            }
        }

        return result.ToDictionary(pair => pair.Key, pair => string.Join(",", pair.Value));
    }

    private static Dictionary<OperationId, MachineOpcode> BuildOpcodeMap(MachineMethod method)
    {
        var result = new Dictionary<OperationId, MachineOpcode>();
        foreach (var block in method.Blocks.Values)
        {
            foreach (var operation in block.Operations)
            {
                result[operation.Id] = operation.Opcode;
            }
        }

        return result;
    }

}
