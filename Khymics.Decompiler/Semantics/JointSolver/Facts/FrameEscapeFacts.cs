using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

// A root can have a known extent (an invoker table or one of its values) or
// an unknown extent (an unsafe pointer). Propagate through stored addresses
// until every reachable byte has been accounted for, including pointer cycles.
internal sealed class FrameEscapeFacts
{
    private readonly List<FrameByteInterval> _ranges = [];
    private readonly List<FrameByteInterval> _tables = [];
    private readonly List<(FrameByteInterval Cell, long Target)> _edges = [];
    private readonly Queue<FrameByteInterval> _pending = new();

    public bool Overlaps(long start, long end) => _ranges.Exists(range => range.Overlaps(start, end))
        || _tables.Exists(table => table.Overlaps(start, end));

    public void StoreAddress(long start, long width, long target) =>
        _edges.Add((Range(start, width), target));

    public void Escape(long start, long? bytes = null)
    {
        var range = Range(start, bytes);
        if (range.IsEmpty || _ranges.Exists(existing => existing.Contains(range)))
            return;
        _ranges.Add(range);
        _pending.Enqueue(range);
    }

    public void UnknownArgument(long start)
    {
        if (_edges.Exists(edge => edge.Cell.End > start))
            Escape(start);
    }

    public void Invoker(long start, MethodKey? method, IInstanceFieldLookup lookup, int pointerSize)
    {
        if (method is not { } key || lookup is not IMethodReturnTypeLookup signatures
            || signatures.MethodParameterTypes(key) is not { IsDefault: false } parameters
            || IndirectResultAbi.MayReturnIndirectly(signatures.MethodReturnType(key)))
        {
            Escape(start);
            return;
        }

        var table = Range(start, (long)parameters.Length * pointerSize);
        if (table.IsEmpty)
            return;
        // Keep this root separate from the work queue. Its first hop has the
        // declared argument width. Any *other* root aliasing it must still
        // propagate with its own, potentially unlimited, extent.
        _tables.Add(table);
        foreach (var (cell, target) in _edges)
        {
            if (!cell.Overlaps(table))
                continue;
            long offset = cell.Start - start;
            int? bytes = null;
            if (cell.Length == pointerSize && offset >= 0 && offset % pointerSize == 0)
            {
                var type = parameters[(int)(offset / pointerSize)];
                if (!FrameByteIntervals.IsPointerOrByRefLikeType(type, lookup)
                    && type is not TypeConstraint.ManagedReference)
                    bytes = FrameByteIntervals.ConservativeTypeBytes(type, lookup, key.DeclaringType, pointerSize);
            }
            Escape(target, bytes);
        }
    }

    public void Solve()
    {
        while (_pending.TryDequeue(out var range))
            foreach (var (cell, target) in _edges)
                if (range.Overlaps(cell))
                    Escape(target);
        _edges.Clear();
    }

    private static FrameByteInterval Range(long start, long? bytes) =>
        new(start, bytes is > 0 && start <= long.MaxValue - bytes.Value ? start + bytes.Value
            : bytes == 0 ? start : long.MaxValue);
}
