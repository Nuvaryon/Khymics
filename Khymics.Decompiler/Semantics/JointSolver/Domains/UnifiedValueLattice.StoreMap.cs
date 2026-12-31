using System.Collections.Immutable;
using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>
/// 分区字节区间存储映像（<c>(LinearAddressKind, RootId) -&gt; ByteInterval -&gt; StoredValue</c>）：
/// 维护严格按字节起点排序且互不重叠的半开区间表（$O(\log K)$ 二分查找与分裂）以及反向变量依赖索引（$O(1)$ 局部失效），
/// 支持任意非对齐/跨边界覆盖分裂（前缀与后缀保留）及支配链交集。
/// </summary>
public sealed class PartitionByteStoreMap
{
    public readonly record struct ByteStoreEntry(
        ByteInterval Span,
        SemanticExpression Value,
        bool IsZeroFill = false,
        int ValueSliceOffset = 0);

    private readonly Dictionary<(LinearAddressKind Kind, int RootId), List<ByteStoreEntry>> _stores = [];
    private readonly Dictionary<int, HashSet<(LinearAddressKind Kind, int RootId, long Start)>> _localDeps = [];
    private readonly Dictionary<int, HashSet<(LinearAddressKind Kind, int RootId, long Start)>> _paramDeps = [];
    private readonly Dictionary<int, (int Width, List<ByteStoreEntry> Entries)> _compoundLocalSlices = [];

    public IReadOnlyDictionary<(LinearAddressKind Kind, int RootId), List<ByteStoreEntry>> Partitions => _stores;

    public PartitionByteStoreMap Clone()
    {
        var copy = new PartitionByteStoreMap();
        foreach (var (key, list) in _stores)
        {
            if (list.Count > 0)
            {
                copy._stores[key] = [.. list];
            }
        }

        foreach (var (id, set) in _localDeps)
        {
            if (set.Count > 0)
            {
                copy._localDeps[id] = [.. set];
            }
        }

        foreach (var (id, set) in _paramDeps)
        {
            if (set.Count > 0)
            {
                copy._paramDeps[id] = [.. set];
            }
        }

        foreach (var (id, snap) in _compoundLocalSlices)
        {
            if (snap.Entries.Count > 0)
            {
                copy._compoundLocalSlices[id] = (snap.Width, [.. snap.Entries]);
            }
        }

        return copy;
    }

    public void Clear()
    {
        _stores.Clear();
        _localDeps.Clear();
        _paramDeps.Clear();
        _compoundLocalSlices.Clear();
    }

    public List<ByteStoreEntry>? CaptureRelativeSlice(LinearAddress srcAddr, int byteWidth)
    {
        if (srcAddr.Kind == LinearAddressKind.Unknown
            || byteWidth <= 0
            || !_stores.TryGetValue((srcAddr.Kind, srcAddr.RootId), out var list)
            || list.Count == 0)
        {
            return null;
        }

        var span = new ByteInterval(srcAddr.Offset, byteWidth);
        var (first, count) = FindOverlapRange(list, span);
        if (count == 0)
        {
            return null;
        }

        var captured = new List<ByteStoreEntry>(count);
        for (var i = first; i < first + count; i++)
        {
            var e = list[i];
            var segStart = Math.Max(e.Span.Start, span.Start);
            var segEnd = Math.Min(e.Span.End, span.End);
            var segLen = (int)(segEnd - segStart);
            if (segLen <= 0)
            {
                continue;
            }

            if (segStart == e.Span.Start && segLen == e.Span.Length)
            {
                if (e.IsZeroFill || IsRepeatableForwardExpression(e.Value))
                {
                    captured.Add(e with { Span = new ByteInterval(segStart - span.Start, segLen) });
                }
            }
            else
            {
                TrySliceSurvivingSubInterval(e, segStart, segLen, out var sub);
                if (sub is { } s)
                {
                    captured.Add(s with { Span = new ByteInterval(segStart - span.Start, segLen) });
                }
            }
        }

        return captured.Count > 0 ? captured : null;
    }

    public void ReplayRelativeSlice(LinearAddress dstAddr, int byteWidth, IReadOnlyList<ByteStoreEntry> relativeEntries)
    {
        if (dstAddr.Kind == LinearAddressKind.Unknown || byteWidth <= 0)
        {
            return;
        }

        ClobberPartition(dstAddr.Kind, dstAddr.RootId, new ByteInterval(dstAddr.Offset, byteWidth));
        var key = (dstAddr.Kind, dstAddr.RootId);
        foreach (var rel in relativeEntries)
        {
            if (rel.Span.Start < 0 || rel.Span.End > byteWidth)
            {
                continue;
            }

            var absTarget = dstAddr with { Offset = dstAddr.Offset + rel.Span.Start };
            RecordStore(absTarget, rel.Span.Length, rel.Value, rel.IsZeroFill);
            if (!rel.IsZeroFill && rel.ValueSliceOffset != 0 && _stores.TryGetValue(key, out var list))
            {
                var idx = LowerBound(list, absTarget.Offset);
                if (idx < list.Count && list[idx].Span.ExactMatch(new ByteInterval(absTarget.Offset, rel.Span.Length)))
                {
                    list[idx] = list[idx] with { ValueSliceOffset = rel.ValueSliceOffset };
                }
            }
        }
    }

    public void RecordCompoundLocalSlice(int localId, int byteWidth, List<ByteStoreEntry>? relativeEntries)
    {
        if (relativeEntries is { Count: > 0 } && byteWidth > 0)
        {
            _compoundLocalSlices[localId] = (byteWidth, relativeEntries);
        }
        else
        {
            _compoundLocalSlices.Remove(localId);
        }
    }

    public bool TryGetCompoundLocalSlice(int localId, out int byteWidth, out List<ByteStoreEntry> relativeEntries)
    {
        if (_compoundLocalSlices.TryGetValue(localId, out var found))
        {
            byteWidth = found.Width;
            relativeEntries = found.Entries;
            return true;
        }

        byteWidth = 0;
        relativeEntries = null!;
        return false;
    }

    public void ClobberOtherHeapObjects(int keepRootId)
    {
        foreach (var key in _stores.Keys.ToArray())
        {
            if (key.Kind == LinearAddressKind.HeapObject && key.RootId != keepRootId)
            {
                var removed = _stores[key];
                for (var i = 0; i < removed.Count; i++)
                {
                    UnindexEntryDependencies(key, removed[i]);
                }

                _stores.Remove(key);
            }
        }
    }

    private void IndexEntryDependencies((LinearAddressKind Kind, int RootId) partKey, in ByteStoreEntry entry)
    {
        if (entry.IsZeroFill)
        {
            return;
        }

        var slotKey = (partKey.Kind, partKey.RootId, entry.Span.Start);
        foreach (var node in SemanticExpressionWalk.All(entry.Value))
        {
            if (node is SemanticExpression.Local loc)
            {
                if (!_localDeps.TryGetValue(loc.Id, out var set))
                {
                    _localDeps[loc.Id] = set = [];
                }

                set.Add(slotKey);
            }
            else if (node is SemanticExpression.Parameter p)
            {
                if (!_paramDeps.TryGetValue(p.Index, out var set))
                {
                    _paramDeps[p.Index] = set = [];
                }

                set.Add(slotKey);
            }
        }
    }

    private void UnindexEntryDependencies((LinearAddressKind Kind, int RootId) partKey, in ByteStoreEntry entry)
    {
        if (entry.IsZeroFill || (_localDeps.Count == 0 && _paramDeps.Count == 0))
        {
            return;
        }

        var slotKey = (partKey.Kind, partKey.RootId, entry.Span.Start);
        foreach (var node in SemanticExpressionWalk.All(entry.Value))
        {
            if (node is SemanticExpression.Local loc && _localDeps.TryGetValue(loc.Id, out var lset))
            {
                lset.Remove(slotKey);
                if (lset.Count == 0) _localDeps.Remove(loc.Id);
            }
            else if (node is SemanticExpression.Parameter p && _paramDeps.TryGetValue(p.Index, out var pset))
            {
                pset.Remove(slotKey);
                if (pset.Count == 0) _paramDeps.Remove(p.Index);
            }
        }
    }

    private static (int First, int Count) FindOverlapRange(List<ByteStoreEntry> list, ByteInterval span)
    {
        if (list.Count == 0 || span.Length <= 0)
        {
            return (0, 0);
        }

        var idx = LowerBound(list, span.Start);
        if (idx > 0 && list[idx - 1].Span.End > span.Start)
        {
            idx--;
        }

        var first = idx;
        while (idx < list.Count && list[idx].Span.Start < span.End)
        {
            idx++;
        }

        return (first, idx - first);
    }

    public void ClobberAllMutableExceptNonEscapingFrames(JointAnalysisState state)
    {
        var keys = _stores.Keys.ToArray();
        foreach (var key in keys)
        {
            if (key.Kind is LinearAddressKind.HeapObject or LinearAddressKind.StaticFields)
            {
                var removed = _stores[key];
                for (var i = 0; i < removed.Count; i++)
                {
                    UnindexEntryDependencies(key, removed[i]);
                }

                _stores.Remove(key);
                continue;
            }

            if (key.Kind == LinearAddressKind.StaticFrame)
            {
                var list = _stores[key];
                for (var i = list.Count - 1; i >= 0; i--)
                {
                    if (state.HasEscapedFrameOverlap(list[i].Span.Start, list[i].Span.Length))
                    {
                        UnindexEntryDependencies(key, list[i]);
                        list.RemoveAt(i);
                    }
                }

                if (list.Count == 0)
                {
                    _stores.Remove(key);
                }
            }
        }
    }

    public void ClobberPartition(LinearAddressKind kind, int rootId, ByteInterval span)
    {
        var key = (kind, rootId);
        if (!_stores.TryGetValue(key, out var list))
        {
            return;
        }

        if (span.IsUnknown)
        {
            for (var i = 0; i < list.Count; i++)
            {
                UnindexEntryDependencies(key, list[i]);
            }

            _stores.Remove(key);
            return;
        }

        var (first, count) = FindOverlapRange(list, span);
        if (count == 0)
        {
            return;
        }

        ByteStoreEntry? survivingPrefix = null;
        ByteStoreEntry? survivingSuffix = null;
        var head = list[first];
        if (head.Span.Start < span.Start)
        {
            TrySliceSurvivingSubInterval(head, head.Span.Start, (int)(span.Start - head.Span.Start), out survivingPrefix);
        }

        var tail = list[first + count - 1];
        if (tail.Span.End > span.End)
        {
            TrySliceSurvivingSubInterval(tail, span.End, (int)(tail.Span.End - span.End), out survivingSuffix);
        }

        for (var i = first; i < first + count; i++)
        {
            UnindexEntryDependencies(key, list[i]);
        }

        list.RemoveRange(first, count);
        var insertAt = first;
        if (survivingPrefix is { } pre)
        {
            list.Insert(insertAt++, pre);
            IndexEntryDependencies(key, pre);
        }

        if (survivingSuffix is { } suf)
        {
            list.Insert(insertAt, suf);
            IndexEntryDependencies(key, suf);
        }

        if (list.Count == 0)
        {
            _stores.Remove(key);
        }
    }

    public void RecordStore(LinearAddress address, int byteWidth, SemanticExpression value, bool isZeroFill = false)
    {
        if (address.Kind == LinearAddressKind.Unknown || byteWidth <= 0)
        {
            return;
        }

        var key = (address.Kind, address.RootId);
        var span = new ByteInterval(address.Offset, byteWidth);
        if (!_stores.TryGetValue(key, out var list))
        {
            list = [];
            _stores[key] = list;
            var added = new ByteStoreEntry(span, value, isZeroFill);
            list.Add(added);
            IndexEntryDependencies(key, added);
            return;
        }

        var (first, count) = FindOverlapRange(list, span);
        ByteStoreEntry? survivingPrefix = null;
        ByteStoreEntry? survivingSuffix = null;
        if (count > 0)
        {
            var head = list[first];
            if (head.Span.Start < span.Start)
            {
                TrySliceSurvivingSubInterval(head, head.Span.Start, (int)(span.Start - head.Span.Start), out survivingPrefix);
            }

            var tail = list[first + count - 1];
            if (tail.Span.End > span.End)
            {
                TrySliceSurvivingSubInterval(tail, span.End, (int)(tail.Span.End - span.End), out survivingSuffix);
            }

            for (var i = first; i < first + count; i++)
            {
                UnindexEntryDependencies(key, list[i]);
            }

            list.RemoveRange(first, count);
        }

        var insertAt = count > 0 ? first : LowerBound(list, span.Start);
        if (survivingPrefix is { } pre)
        {
            list.Insert(insertAt++, pre);
            IndexEntryDependencies(key, pre);
        }

        var newEntry = new ByteStoreEntry(span, value, isZeroFill);
        list.Insert(insertAt++, newEntry);
        IndexEntryDependencies(key, newEntry);

        if (survivingSuffix is { } suf)
        {
            list.Insert(insertAt, suf);
            IndexEntryDependencies(key, suf);
        }

        // 相邻零填充区间合并，使跨多条非对齐零写（如 16B SIMD 清零 + 标量清零）形成单一连续零区间。
        CoalesceAdjacentZeroSpans(list, Math.Max(0, insertAt - 3), Math.Min(list.Count - 1, insertAt + 1));
    }

    private static void CoalesceAdjacentZeroSpans(List<ByteStoreEntry> list, int from, int to)
    {
        for (var i = Math.Min(to, list.Count - 1); i > from; i--)
        {
            if (i - 1 >= 0
                && list[i - 1].IsZeroFill
                && list[i].IsZeroFill
                && list[i - 1].Span.End == list[i].Span.Start)
            {
                var mergedSpan = new ByteInterval(list[i - 1].Span.Start, list[i - 1].Span.Length + list[i].Span.Length);
                list[i - 1] = new ByteStoreEntry(mergedSpan, list[i - 1].Value, IsZeroFill: true);
                list.RemoveAt(i);
            }
        }
    }

    private static void TrySliceSurvivingSubInterval(
        in ByteStoreEntry original,
        long sliceStart,
        int sliceLength,
        out ByteStoreEntry? sliced)
    {
        sliced = null;
        if (sliceLength <= 0)
        {
            return;
        }

        if (original.IsZeroFill)
        {
            sliced = new ByteStoreEntry(new ByteInterval(sliceStart, sliceLength), original.Value, IsZeroFill: true);
            return;
        }

        var relOffset = (int)(sliceStart - original.Span.Start);
        if (relOffset < 0 || relOffset + sliceLength > original.Span.Length)
        {
            return;
        }

        var newValueSliceOff = original.ValueSliceOffset + relOffset;
        if (original.ValueSliceOffset == 0
            && SemanticConstants.TryInt64(original.Value, out var constVal)
            && original.Span.Length <= 8
            && sliceLength is 1 or 2 or 4)
        {
            var subBits = BitSliceAlgebra.MaskBits(unchecked((ulong)constVal) >> (relOffset * 8), sliceLength);
            var subType = new TypeConstraint.Integer(sliceLength * 8, Signedness.Unsigned, original.Value.Evidence, IsZeroLiteral: subBits == 0);
            if (BitSliceAlgebra.TryMaterializeConstantBits(subBits, sliceLength, subType, original.Value.Evidence, out var subConst))
            {
                sliced = new ByteStoreEntry(new ByteInterval(sliceStart, sliceLength), subConst, IsZeroFill: subBits == 0, ValueSliceOffset: 0);
                return;
            }
        }

        if (IsRepeatableForwardExpression(original.Value))
        {
            sliced = new ByteStoreEntry(new ByteInterval(sliceStart, sliceLength), original.Value, IsZeroFill: false, ValueSliceOffset: newValueSliceOff);
        }
    }

    private static int LowerBound(List<ByteStoreEntry> entries, long start)
    {
        var lo = 0;
        var hi = entries.Count;
        while (lo < hi)
        {
            var mid = lo + (hi - lo) / 2;
            if (entries[mid].Span.Start < start) lo = mid + 1;
            else hi = mid;
        }
        return lo;
    }

    /// <summary>在控制流汇合点求多个前驱出口存储映像的严格交集（仅保留所有前驱在相同字节区间写入等价纯表达式的条目）。</summary>
    public static PartitionByteStoreMap Intersect(IReadOnlyList<PartitionByteStoreMap> incoming)
    {
        var result = new PartitionByteStoreMap();
        if (incoming.Count == 0)
        {
            return result;
        }

        if (incoming.Count == 1)
        {
            return incoming[0].Clone();
        }

        var first = incoming[0];
        foreach (var (key, entries) in first._stores)
        {
            List<ByteStoreEntry>? kept = null;
            foreach (var entry in entries)
            {
                if (!IsRepeatableForwardExpression(entry.Value) && !entry.IsZeroFill)
                {
                    continue;
                }

                if (AgreesOnAllPaths(incoming, key, entry))
                {
                    (kept ??= []).Add(entry);
                }
            }

            if (kept is { Count: > 0 })
            {
                result._stores[key] = kept;
                for (var i = 0; i < kept.Count; i++)
                {
                    result.IndexEntryDependencies(key, kept[i]);
                }
            }
        }

        return result;
    }

    private static bool AgreesOnAllPaths(IReadOnlyList<PartitionByteStoreMap> incoming,
        (LinearAddressKind Kind, int RootId) key, ByteStoreEntry first)
    {
        var address = new LinearAddress(key.Kind, key.RootId, first.Span.Start);
        var common = UnifiedValueCell.Unreachable;
        for (var i = 0; i < incoming.Count; i++)
        {
            var entry = first;
            if (i != 0)
            {
                if (!incoming[i]._stores.TryGetValue(key, out var list)) return false;
                var (ovFirst, ovCount) = FindOverlapRange(list, first.Span);
                if (ovCount != 1) return false;
                var candidate = list[ovFirst];
                if (!candidate.Span.Covers(first.Span)) return false;
                if (!candidate.Span.ExactMatch(first.Span) && !candidate.IsZeroFill) return false;
                entry = candidate.IsZeroFill && !candidate.Span.ExactMatch(first.Span)
                    ? new ByteStoreEntry(first.Span, candidate.Value, IsZeroFill: true)
                    : candidate;
            }

            if (entry.IsZeroFill != first.IsZeroFill) return false;
            if (entry.IsZeroFill) continue;
            var value = entry.Value;
            var cell = new UnifiedValueCell(address, entry.Span,
                new BitSliceExpr.Whole(value, entry.Span.Length), value.Type);
            common = UnifiedValueCell.Join(common, cell);
            if (common.BitExpr is BitSliceExpr.Top || common.TypeLattice is TypeConstraint.Conflict) return false;
        }

        return true;
    }

    public bool ContentEquals(PartitionByteStoreMap other)
    {
        if (_stores.Count != other._stores.Count)
        {
            return false;
        }

        foreach (var (key, list) in _stores)
        {
            if (!other._stores.TryGetValue(key, out var otherList) || list.Count != otherList.Count)
            {
                return false;
            }

            for (var i = 0; i < list.Count; i++)
            {
                if (!list[i].Span.ExactMatch(otherList[i].Span)
                    || list[i].IsZeroFill != otherList[i].IsZeroFill
                    || list[i].ValueSliceOffset != otherList[i].ValueSliceOffset
                    || (!list[i].IsZeroFill && !JointBlockEquality.SameOperations(list[i].Value, otherList[i].Value)))
                {
                    return false;
                }
            }
        }

        return true;
    }

    public bool TryQueryLoad(
        LinearAddress address,
        int readBytes,
        TypeConstraint expectedType,
        EvidenceSet evidence,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize,
        out SemanticExpression forwarded)
    {
        forwarded = default!;
        if (address.Kind == LinearAddressKind.Unknown
            || readBytes <= 0
            || !_stores.TryGetValue((address.Kind, address.RootId), out var list)
            || list.Count == 0)
        {
            return false;
        }

        var readSpan = new ByteInterval(address.Offset, readBytes);
        var (first, count) = FindOverlapRange(list, readSpan);
        if (count == 0)
        {
            return false;
        }

        if (count >= 2)
        {
            return TryQueryContiguousMultiSpanLoad(
                list,
                first,
                count,
                readSpan,
                expectedType,
                evidence,
                singleDefs,
                fields,
                context,
                pointerSize,
                out forwarded);
        }

        var entry = list[first];
        if (entry.IsZeroFill && entry.Span.Covers(readSpan))
        {
            forwarded = MakeZeroValue(expectedType, readBytes, evidence);
            return true;
        }

        if (entry.ValueSliceOffset == 0 && entry.Span.ExactMatch(readSpan))
        {
            if (!IsRepeatableForwardExpression(entry.Value))
            {
                return false;
            }

            if (entry.Value is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var selC, var selT, var selF] } selIntr)
            {
                if (expectedType is TypeConstraint.Unknown || TypeConstraintShape.Same(selIntr.Type, expectedType))
                {
                    forwarded = selIntr;
                    return true;
                }

                if (BitSliceAlgebra.IsTypeCompatibleOrAdaptable(selT, expectedType, evidence, pointerSize, out var adT)
                    && BitSliceAlgebra.IsTypeCompatibleOrAdaptable(selF, expectedType, evidence, pointerSize, out var adF))
                {
                    forwarded = selIntr with { Arguments = [selC, adT, adF], Type = expectedType };
                    return true;
                }
            }

            return BitSliceAlgebra.IsTypeCompatibleOrAdaptable(
                entry.Value,
                expectedType,
                evidence,
                pointerSize,
                out forwarded);
        }

        if (entry.Span.Covers(readSpan))
        {
            if (!IsRepeatableForwardExpression(entry.Value))
            {
                return false;
            }

            var sliceOffset = entry.ValueSliceOffset + (int)(readSpan.Start - entry.Span.Start);
            return BitSliceAlgebra.TryExtractExpressionSlice(
                entry.Value,
                sliceOffset,
                readBytes,
                expectedType,
                evidence,
                singleDefs,
                fields,
                context,
                pointerSize,
                out forwarded);
        }

        // 16B SIMD 宽读（如 `ldr q` -> `load.compound` 且 `expectedType == Unknown`）读取 12B `Vector3` 等大于 8B 的结构体值（末尾 4B 为未填充栈对齐空隙）
        if (expectedType is TypeConstraint.Unknown
            && readBytes == pointerSize * 2
            && entry.ValueSliceOffset == 0
            && entry.Span.Start == readSpan.Start
            && entry.Span.Length > pointerSize
            && entry.Span.Length < readBytes
            && entry.Value.Type is TypeConstraint.ManagedValue
            && IsRepeatableForwardExpression(entry.Value))
        {
            forwarded = entry.Value;
            return true;
        }

        return false;
    }

    private static bool TryQueryContiguousMultiSpanLoad(
        List<ByteStoreEntry> list,
        int first,
        int count,
        ByteInterval readSpan,
        TypeConstraint expectedType,
        EvidenceSet evidence,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize,
        out SemanticExpression forwarded)
    {
        forwarded = default!;
        if (count > 32)
        {
            return false;
        }

        // 验证 `[first .. first + count - 1]` 无缝覆盖整个 `readSpan`
        if (list[first].Span.Start > readSpan.Start || list[first + count - 1].Span.End < readSpan.End)
        {
            return false;
        }

        var allZero = true;
        for (var m = first; m < first + count; m++)
        {
            if (m > first && list[m - 1].Span.End != list[m].Span.Start)
            {
                return false;
            }

            if (!list[m].IsZeroFill)
            {
                allZero = false;
            }
        }

        var readBytes = readSpan.Length;
        if (allZero)
        {
            forwarded = MakeZeroValue(expectedType, readBytes, evidence);
            return true;
        }

        // 首段为 >8B 的整颗值类型（如 12B `Vector3`）且后续全为 `str q`/`stp 0` 的零填充尾字节时，16B `load.compound`（Unknown）直接前递该值类型
        if (expectedType is TypeConstraint.Unknown
            && readBytes == pointerSize * 2
            && list[first].ValueSliceOffset == 0
            && list[first].Span.Start == readSpan.Start
            && list[first].Span.Length > pointerSize
            && list[first].Span.Length < readBytes
            && list[first].Value.Type is TypeConstraint.ManagedValue
            && IsRepeatableForwardExpression(list[first].Value))
        {
            var tailAllZero = true;
            for (var m = first + 1; m < first + count; m++)
            {
                if (!list[m].IsZeroFill)
                {
                    tailAllZero = false;
                    break;
                }
            }

            if (tailAllZero)
            {
                forwarded = list[first].Value;
                return true;
            }
        }

        // 同源重叠拷贝缝合（如 44B RaycastHit 尾拷贝：`str q0, [sp, #92]` 写 `[28..44)` 后紧接 `stp q1, q2, [sp, #64]` 覆盖 `[92..96)` 为相同源字节 `[28..32)`）：
        // 若所有分片均源自同一底层基址 `srcBase` 且推算出的 `readSpan` 源起始偏移一致，且某条目持有的局部值本身正是从该源起始偏移读取 `readBytes` 字节的完整值，则直接无损前递该完整值！
        if (TryStitchOverlappedSameSourceLoad(list, first, count, readSpan, expectedType, evidence, singleDefs, fields, context, pointerSize, out forwarded))
        {
            return true;
        }

        // 连续等宽标量栈槽打包前递至 16B `load.compound`（如 `OldGUIExamplesCS.OnGUI`：4 个相邻 4B `float` 写 `[sp + 64..80)` 后 `ldr q` 整段搬入 `Matrix4x4`）：
        if (expectedType is TypeConstraint.Unknown
            && readBytes == pointerSize * 2
            && TryPackContiguousUniformLanesForCompoundLoad(list, first, count, readSpan, evidence, pointerSize, out forwarded))
        {
            return true;
        }

        // 小端窄写接高字节零填充（如 `[off, off + 2) = shortVal` 紧邻 `[off + 2, off + 8) = 0` 被 8B `ldp` 整字读回）：
        // 严禁把对宽槽局部的后继窄写（如 `str x0, [sp, #16]` 后 `str w1, [sp, #20]`）错误合成两个独立非零值的位或（Phase3DataflowAliasTests）！
        if (readBytes is not (2 or 4 or 8)
            || expectedType is not (TypeConstraint.Unknown or TypeConstraint.Integer))
        {
            return false;
        }

        var expectedNext = readSpan.Start;
        ByteStoreEntry? soleNonZero = null;
        for (var m = first; m < first + count; m++)
        {
            var e = list[m];
            var segStart = Math.Max(e.Span.Start, readSpan.Start);
            var segEnd = Math.Min(e.Span.End, readSpan.End);
            if (segStart != expectedNext)
            {
                return false;
            }

            expectedNext = segEnd;
            if (e.IsZeroFill)
            {
                continue;
            }

            // 非零段必须精确从 `readSpan.Start` 开始且未被前后截断（`ValueSliceOffset == 0`），且全区间最多只能有一段非零值（其余高字节全为 0）！
            if (soleNonZero is not null
                || e.Span.Start != readSpan.Start
                || e.Span.End > readSpan.End
                || e.ValueSliceOffset != 0
                || e.Span.Length is not (1 or 2 or 4)
                || e.Span.Length >= readBytes
                || !IsRepeatableForwardExpression(e.Value)
                || e.Value.Type is not (TypeConstraint.Integer or TypeConstraint.Enum))
            {
                return false;
            }

            soleNonZero = e;
        }

        if (expectedNext != readSpan.End || soleNonZero is not { } nz)
        {
            return false;
        }

        var fullBits = readBytes * 8;
        var uFull = new TypeConstraint.Integer(fullBits, Signedness.Unsigned, evidence);
        var pieceBits = nz.Span.Length * 8;
        var uPieceType = new TypeConstraint.Integer(pieceBits, Signedness.Unsigned, evidence);
        var uPiece = nz.Value.Type is TypeConstraint.Integer { Width: var wb, Signedness: Signedness.Unsigned } && wb == pieceBits
            ? nz.Value
            : new SemanticExpression.Unary("cast", nz.Value, uPieceType, evidence);
        SemanticExpression acc = new SemanticExpression.Unary("zero_extend", uPiece, uFull, evidence);

        if (expectedType is TypeConstraint.Unknown)
        {
            forwarded = acc;
            return true;
        }

        return BitSliceAlgebra.IsTypeCompatibleOrAdaptable(acc, expectedType, evidence, pointerSize, out forwarded);
    }

    private static bool TryPackContiguousUniformLanesForCompoundLoad(
        List<ByteStoreEntry> list,
        int first,
        int count,
        ByteInterval readSpan,
        EvidenceSet evidence,
        int pointerSize,
        out SemanticExpression packed)
    {
        packed = default!;
        var totalBytes = readSpan.Length;
        if (count is not (2 or 4) || totalBytes != pointerSize * 2)
        {
            return false;
        }

        var laneBytes = totalBytes / count;
        if (laneBytes is not (4 or 8))
        {
            return false;
        }

        var expectedStart = readSpan.Start;
        var allFloat = true;
        var anyNonZero = false;
        for (var i = 0; i < count; i++)
        {
            var e = list[first + i];
            if (e.Span.Start != expectedStart
                || e.Span.Length != laneBytes
                || e.ValueSliceOffset != 0
                || (!e.IsZeroFill && !IsRepeatableForwardExpression(e.Value)))
            {
                return false;
            }

            if (!e.IsZeroFill)
            {
                var w = UnifiedMemoryFacts.Width(e.Value.Type, pointerSize);
                if (w is not null && w.Value != laneBytes)
                {
                    return false;
                }

                anyNonZero = true;
                if (e.Value.Type is not TypeConstraint.Float)
                {
                    allFloat = false;
                }
            }

            expectedStart += laneBytes;
        }

        if (!anyNonZero)
        {
            return false;
        }

        TypeConstraint vecType = allFloat
            ? new TypeConstraint.Float(totalBytes * 8, evidence)
            : new TypeConstraint.Integer(totalBytes * 8, Signedness.Unsigned, evidence);
        var i32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        var laneZeroType = allFloat
            ? (TypeConstraint)new TypeConstraint.Float(laneBytes * 8, evidence)
            : new TypeConstraint.Integer(laneBytes * 8, Signedness.Unsigned, evidence);
        SemanticExpression acc = new SemanticExpression.Constant(0UL, vecType, evidence);
        for (var i = 0; i < count; i++)
        {
            var e = list[first + i];
            var laneVal = e.IsZeroFill ? MakeZeroValue(laneZeroType, laneBytes, evidence) : e.Value;
            acc = new SemanticExpression.RuntimeIntrinsic(
                "insert.compound_part",
                [acc, new SemanticExpression.Constant((long)i, i32, evidence), laneVal],
                vecType,
                evidence)
            {
                AccessWidth = laneBytes
            };
        }

        packed = acc;
        return true;
    }

    private static bool TryStitchOverlappedSameSourceLoad(
        List<ByteStoreEntry> list,
        int first,
        int count,
        ByteInterval readSpan,
        TypeConstraint expectedType,
        EvidenceSet evidence,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize,
        out SemanticExpression stitched)
    {
        stitched = default!;
        var readBytes = readSpan.Length;
        SemanticExpression? commonBase = null;
        long? commonReadSrcStart = null;
        SemanticExpression? wholeValueCandidate = null;

        for (var m = first; m < first + count; m++)
        {
            var e = list[m];
            if (e.IsZeroFill || !IsRepeatableForwardExpression(e.Value))
            {
                return false;
            }

            var defExpr = e.Value is SemanticExpression.Local loc && singleDefs.TryGetValue(loc.Id, out var d) ? d : e.Value;
            if (defExpr is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound" or "load.unknown",
                    Arguments: var lArgs
                } loadIntr
                || lArgs.Length is not (1 or 2)
                || FrameByteIntervals.IsVolatileOrAcquireLoad(loadIntr))
            {
                return false;
            }

            long extraDisp = 0;
            if (lArgs.Length == 2 && !SymbolicAddressLattice.TryEvaluateConstantInt64(lArgs[1], singleDefs, out extraDisp))
            {
                return false;
            }

            var rawBase = JointAnalysisState.PeelAddressCasts(lArgs[0]);
            if (UnifiedMemoryFacts.TryAddress(rawBase, out var peeledBase, out var bakedOff))
            {
                rawBase = JointAnalysisState.PeelAddressCasts(peeledBase);
                extraDisp += bakedOff;
            }

            var loadWidth = loadIntr.AccessWidth > 0
                ? loadIntr.AccessWidth
                : (loadIntr.Name == "load.compound" ? pointerSize * 2 : UnifiedMemoryFacts.Width(loadIntr.Type, pointerSize) ?? 0);
            if (loadWidth <= 0)
            {
                return false;
            }

            var segStart = Math.Max(e.Span.Start, readSpan.Start);
            var segEnd = Math.Min(e.Span.End, readSpan.End);
            var segLen = (int)(segEnd - segStart);
            var sliceInLoad = e.ValueSliceOffset + (int)(segStart - e.Span.Start);
            if (sliceInLoad < 0 || sliceInLoad + segLen > loadWidth)
            {
                return false;
            }

            var impliedSrcStart = (extraDisp + sliceInLoad) - (segStart - readSpan.Start);
            if (commonBase is null)
            {
                commonBase = rawBase;
                commonReadSrcStart = impliedSrcStart;
            }
            else if (commonReadSrcStart != impliedSrcStart || !SemanticDefinitions.StructurallyEqual(commonBase, rawBase))
            {
                return false;
            }

            if (extraDisp == impliedSrcStart && loadWidth == readBytes)
            {
                wholeValueCandidate = e.Value;
            }
        }

        if (wholeValueCandidate is null
            && commonBase is not null
            && commonReadSrcStart is { } srcStart
            && IsRepeatableForwardExpression(commonBase))
        {
            if (srcStart == 0
                && commonBase.Type is TypeConstraint.ManagedValue
                && BitSliceAlgebra.EstimateByteWidth(commonBase.Type, fields, context, pointerSize) == readBytes)
            {
                wholeValueCandidate = commonBase;
            }
            else if (srcStart == 0
                && commonBase.Type is TypeConstraint.ManagedByRef { Type: { } brKey }
                && fields?.UnboxedInstanceSize(brKey, context) == readBytes)
            {
                wholeValueCandidate = new SemanticExpression.Dereference(
                    commonBase,
                    new TypeConstraint.ManagedValue(brKey, evidence),
                    evidence);
            }
            else if (srcStart >= 0
                && commonBase.Type is TypeConstraint.ManagedValue
                && BitSliceAlgebra.TryExtractExpressionSlice(
                    commonBase,
                    (int)srcStart,
                    readBytes,
                    expectedType,
                    evidence,
                    singleDefs,
                    fields,
                    context,
                    pointerSize,
                    out stitched))
            {
                return true;
            }
        }

        return wholeValueCandidate is not null
            && BitSliceAlgebra.IsTypeCompatibleOrAdaptable(wholeValueCandidate, expectedType, evidence, pointerSize, out stitched);
    }

    public static bool IsRepeatableForwardExpression(SemanticExpression expr) =>
        expr switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized", Arguments.IsDefaultOrEmpty: true } => true,
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var sc, var st, var sf] } =>
                IsRepeatableForwardExpression(sc) && IsRepeatableForwardExpression(st) && IsRepeatableForwardExpression(sf),
            SemanticExpression.Field { IsStatic: false, Receiver: { } recv }
                when (recv.Type is TypeConstraint.ManagedValue || recv is SemanticExpression.Parameter { Index: -1 }) =>
                IsRepeatableForwardExpression(recv),
            SemanticExpression.Call
            {
                Arguments.IsEmpty: true,
                Receiver: { } getterRecv
            } getterCall when (getterCall.InlinedAccessor == InlinedAccessorKind.Getter
                    && (getterRecv.Type is TypeConstraint.ManagedValue
                        || getterRecv.Type is TypeConstraint.ManagedReference { Type.Name: "KeyValuePair`2" or "Nullable`1" }))
                || (getterCall.Method is { DeclaringType.Name: "KeyValuePair`2", Name: "get_Key" or "get_Value" })
                || (getterCall.Method is { DeclaringType.Name: "Nullable`1", Name: "get_HasValue" or "GetValueOrDefault" }) =>
                IsRepeatableForwardExpression(getterRecv),
            SemanticExpression.Unary
            {
                Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "int_convert" or "uint_convert" or "bit_cast" or "-" or "~" or "!",
                Operand: var inner
            } => IsRepeatableForwardExpression(inner),
            SemanticExpression.Binary
            {
                Operator: "+" or "-" or "*" or "&" or "|" or "^" or "<<" or ">>" or ">>u" or "+f" or "-f" or "*f"
                    or "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u",
                Left: var bl,
                Right: var br
            } => IsRepeatableForwardExpression(bl) && IsRepeatableForwardExpression(br),
            _ => false
        };

    public void InvalidateHeapFieldDependentEntries(FieldKey? mutatedField = null)
    {
        static bool ReadsMatchingHeapField(SemanticExpression expr, FieldKey? fk) =>
            SemanticExpressionWalk.All(expr).Any(n =>
                n is SemanticExpression.Field { Receiver: var r, Key: var k }
                && (r is null || r.Type is not TypeConstraint.ManagedValue)
                && (fk is null || string.Equals(k.Name, fk.Value.Name, StringComparison.Ordinal)));

        foreach (var (key, list) in _stores.ToArray())
        {
            for (var i = list.Count - 1; i >= 0; i--)
            {
                if (!list[i].IsZeroFill && ReadsMatchingHeapField(list[i].Value, mutatedField))
                {
                    UnindexEntryDependencies(key, list[i]);
                    list.RemoveAt(i);
                }
            }

            if (list.Count == 0)
            {
                _stores.Remove(key);
            }
        }
    }

    private static bool IsSafeCrossBlockForwardValue(SemanticExpression expr) =>
        expr is SemanticExpression.Parameter or SemanticExpression.Constant
        || (expr is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized", Arguments.IsDefaultOrEmpty: true });

    public void RemoveEntriesMentioningLocal(int mutatedLocalId) =>
        RemoveEntriesMentioningVariable(mutatedLocalId, parameter: false);

    internal void RemoveEntriesMentioningVariable(int id, bool parameter)
    {
        if (!parameter)
        {
            _compoundLocalSlices.Remove(id);
        }

        if (_compoundLocalSlices.Count > 0)
        {
            foreach (var (cid, snap) in _compoundLocalSlices.ToArray())
            {
                if (snap.Entries.Any(e => !e.IsZeroFill && MentionsVariable(e.Value, id, parameter)))
                {
                    _compoundLocalSlices.Remove(cid);
                }
            }
        }

        var depTable = parameter ? _paramDeps : _localDeps;
        if (!depTable.TryGetValue(id, out var slots) || slots.Count == 0)
        {
            return;
        }

        foreach (var (kind, rootId, start) in slots.ToArray())
        {
            var key = (kind, rootId);
            if (!_stores.TryGetValue(key, out var list))
            {
                continue;
            }

            var idx = LowerBound(list, start);
            if (idx < list.Count && list[idx].Span.Start == start && !list[idx].IsZeroFill)
            {
                UnindexEntryDependencies(key, list[idx]);
                list.RemoveAt(idx);
                if (list.Count == 0)
                {
                    _stores.Remove(key);
                }
            }
        }

        depTable.Remove(id);
    }

    private static bool MentionsVariable(SemanticExpression expr, int id, bool parameter)
    {
        foreach (var node in SemanticExpressionWalk.All(expr))
        {
            if (parameter ? node is SemanticExpression.Parameter arg && arg.Index == id
                : node is SemanticExpression.Local local && local.Id == id)
            {
                return true;
            }
        }

        return false;
    }

    private static SemanticExpression MakeZeroValue(TypeConstraint expectedType, int readBytes, EvidenceSet evidence) =>
        expectedType switch
        {
            TypeConstraint.Integer { Width: 1 } => new SemanticExpression.Constant(false, expectedType, evidence),
            TypeConstraint.Integer intType => new SemanticExpression.Constant(
                readBytes <= 4 ? 0 : 0L,
                intType with { IsZeroLiteral = true },
                evidence),
            TypeConstraint.Float { Width: 32 } => new SemanticExpression.Constant(0f, expectedType, evidence),
            TypeConstraint.Float { Width: 64 } => new SemanticExpression.Constant(0d, expectedType, evidence),
            TypeConstraint.ManagedReference => new SemanticExpression.Constant(null, expectedType, evidence),
            TypeConstraint.ManagedValue => new SemanticExpression.RuntimeIntrinsic("Default", [], expectedType, evidence),
            _ => new SemanticExpression.Constant(
                readBytes <= 4 ? 0 : 0L,
                new TypeConstraint.Integer(Math.Max(8, readBytes * 8), Signedness.Signed, evidence, IsZeroLiteral: true),
                evidence)
        };
}
