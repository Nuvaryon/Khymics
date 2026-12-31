using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>Eliminate a spill only when every overlapping read has the same proven value.</summary>
internal static class FrameSpillForwarding
{
    // Read-only substitution. A later consumer may still need the original store.
    internal static (SemanticMethod Method, int Folded) ForwardIncoming(SemanticMethod method,
        int bytes, long? sizeOffset = null, bool includeReceiver = true, bool capturedOnly = false)
    {
        ArgumentNullException.ThrowIfNull(method);
        bool IsInput(SemanticExpression value) =>
            value is SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo" }
            || includeReceiver && !method.IsStatic && value is SemanticExpression.Parameter
                { Index: -1, Type: TypeConstraint.ManagedReference };

        // Deref follows local copies only. A candidate must therefore occur as a
        // store operand or the right-hand side of an assignment in this revision.
        bool HasInputSpill()
        {
            bool source = false, store = false;
            foreach (var block in method.Blocks)
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } write)
                {
                    store = true;
                    if (!source)
                        foreach (var argument in write.Arguments)
                            if (IsInput(argument)) return true;
                }
                else if (!source && statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign)
                    source = IsInput(assign.Value);
                if (source && store) return true;
            }
            return false;
        }
        if (!HasInputSpill()) return (method, 0);
        var facts = new FrameSlotFacts(method, bytes, sizeOffset);
        var incoming = new Dictionary<long, SemanticExpression>();
        foreach (var word in facts.Words)
        {
            if (capturedOnly && !facts.AddressSaved(word.Offset)) continue;
            var value = SemanticDefinitions.Deref(word.Value, facts.Definitions);
            if (IsInput(value) && (value is SemanticExpression.Parameter ? facts.StableParameter(-1) : facts.Stable(value)))
                incoming[word.Offset] = value;
        }
        if (incoming.Count == 0) return (method, 0);

        // A projection reads the snapshot taken by the pair load, possibly in an
        // earlier block. Availability must hold there, independently of block order.
        var pairs = new Dictionary<int, (long Offset, int Block, int Index)>();
        foreach (var block in method.Blocks.Where(b => facts.Reachable(b.Id)))
        for (int index = 0; index < block.Statements.Length; ++index)
            if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local local,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } load }
                && facts.IsWordPair(load, local) && !FrameByteIntervals.IsVolatileOrAcquireLoad(load)
                && facts.TryInterval(load.Arguments, 0, bytes * 2, out var range))
                pairs[local.Id] = (range.Start, block.Id, index);

        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks.Where(b => facts.Reachable(b.Id)))
        {
            var statements = block.Statements.ToBuilder();
            var before = folded;
            for (int index = 0; index < statements.Count; index++)
                statements[index] = SemanticExpressionRewrite.StatementReads(statements[index], node =>
                {
                    if (node is not SemanticExpression.RuntimeIntrinsic load) return node;
                    FrameSlotFacts.Word word;
                    if (load is { Name: "load.compound_part", Arguments: [SemanticExpression.Local source, var part] }
                        && pairs.TryGetValue(source.Id, out var pair)
                        && SemanticConstants.TryInt64(part, out var lane) && lane is 0 or 1)
                    {
                        if (!facts.Available(pair.Block, pair.Index, block.Id, index)
                            || !facts.TryWord(pair.Offset + lane * bytes, pair.Block, pair.Index, out word)) return node;
                    }
                    else if (!facts.TryRead(load, block.Id, index, out word)) return node;
                    if (!incoming.TryGetValue(word.Offset, out var value)) return node;
                    folded++;
                    return value;
                });
            if (before != folded) rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
        }

        if (folded == 0) return (method, 0);
        var result = SemanticDefUse.Guard(method, SemanticReachability.KeepReachable(method, rewritten), nameof(ForwardIncoming));
        return (result, ReferenceEquals(method, result) ? 0 : folded);
    }

    public static (SemanticMethod Method, int Folded) Apply(SemanticMethod method)
    {
        if (!method.Blocks.Any(b => b.Statements.Any(s => s is SemanticStatement.StoreIntrinsic)))
            return (method, 0);
        int bytes = TargetAbiDescriptor.For(method.Abi).PointerSize;
        var facts = new FrameSlotFacts(method, bytes);
        var candidates = facts.Words.Where(w => w.Single && !facts.AddressSaved(w.Offset) && facts.CanForward(w))
            .ToDictionary(w => w.Offset);
        if (candidates.Count == 0) return (method, 0);

        var offsets = candidates.Keys.Order().ToArray();
        var used = new HashSet<long>();
        var blocked = new HashSet<long>();
        var pairs = new Dictionary<int, long>();
        var adjacent = new Dictionary<long, HashSet<long>>();
        var loads = new Dictionary<SemanticExpression, long>(ReferenceEqualityComparer.Instance);
        foreach (var block in method.Blocks.Where(b => facts.Reachable(b.Id)))
        for (var i = 0; i < block.Statements.Length; ++i)
        {
            var statement = block.Statements[i];
            if (statement is SemanticStatement.Return { Value: { } returned } && facts.MayReferToFrame(returned))
                return (method, 0);
            foreach (var node in SemanticExpressionWalk.Evaluated(statement))
            {
                if (FrameByteIntervals.CallMayUseOutgoingStackArea(node)
                    || node is SemanticExpression.Call call && StackArgumentBinding.HasPendingStackArguments(call)
                    || node is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box } box
                        && box.Arguments.Any(facts.MayReferToFrame)
                    || node is SemanticExpression.Dereference or SemanticExpression.AddressOf
                        or SemanticExpression.Field or SemanticExpression.ArrayElement && facts.MayReferToFrame(node))
                    return (method, 0);
                if (node is not SemanticExpression.RuntimeIntrinsic load) continue;
                if (load.Name == "load.compound_part") continue;
                if (!load.Name.StartsWith("load.", StringComparison.Ordinal)) continue;
                int width = FrameByteIntervals.ConservativeLoadWidth(load, pointerSize: bytes);
                if (!facts.TryInterval(load.Arguments, 0, width, out var range))
                {
                    if (load.Arguments.Any(facts.MayReferToFrame)) return (method, 0);
                    continue;
                }

                if (candidates.TryGetValue(range.Start, out var low) && facts.Available(low, block.Id, i))
                {
                    if (facts.IsWordRead(load) && facts.StableAtRead(low, block.Id))
                    {
                        loads[load] = range.Start;
                        used.Add(range.Start);
                        continue;
                    }
                    // Lane projections are rewritten later than the load, so both
                    // source values must remain stable across the entire method.
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                        && ReferenceEquals(value, load) && facts.IsWordPair(load, target)
                        && candidates.TryGetValue(range.Start + bytes, out var high) && facts.Available(high, block.Id, i)
                        && facts.Stable(low.Value) && facts.Stable(high.Value))
                    {
                        pairs[target.Id] = range.Start;
                        loads[load] = range.Start;
                        Link(low.Offset, high.Offset);
                        Link(high.Offset, low.Offset);
                        continue;
                    }
                }

                // Partial, volatile, unaligned, unresolved pair or non-dominated read.
                var first = Array.BinarySearch(offsets, range.Start);
                if (first < 0) first = Math.Max(0, ~first - 1);
                for (var j = first; j < offsets.Length && offsets[j] < range.End; ++j)
                    if (offsets[j] + bytes > range.Start) blocked.Add(offsets[j]);
            }
        }

        var queue = new Queue<long>(blocked);
        while (queue.TryDequeue(out var offset))
            if (adjacent.TryGetValue(offset, out var siblings))
                foreach (var sibling in siblings)
                    if (blocked.Add(sibling)) queue.Enqueue(sibling);

        used.ExceptWith(blocked);
        if (used.Count == 0) return (method, 0);
        var stores = used.Select(o => (candidates[o].Block, candidates[o].Index)).ToHashSet();
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks.Where(b => facts.Reachable(b.Id)))
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var i = 0; i < block.Statements.Length; ++i)
            {
                if (stores.Contains((block.Id, i)))
                {
                    changed = true;
                    continue;
                }
                var next = SemanticExpressionRewrite.StatementReads(block.Statements[i], Replace);
                changed |= !ReferenceEquals(next, block.Statements[i]);
                statements.Add(next);
            }
            if (changed) rewritten.Add(block.Id, block with { Statements = statements.ToImmutable() });
        }
        var result = SemanticDefUse.Guard(method, SemanticReachability.KeepReachable(method, rewritten), nameof(FrameSpillForwarding));
        return (result, ReferenceEquals(method, result) ? 0 : used.Count);

        void Link(long offset, long other)
        {
            used.Add(offset);
            if (!adjacent.TryGetValue(offset, out var set)) adjacent[offset] = set = [];
            set.Add(other);
        }

        SemanticExpression Replace(SemanticExpression node)
        {
            if (loads.TryGetValue(node, out var start) && used.Contains(start)) return candidates[start].Value;
            if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local pair, var part] }
                && pairs.TryGetValue(pair.Id, out var low) && used.Contains(low)
                && SemanticConstants.TryInt64(part, out var lane))
                return candidates[low + lane * bytes].Value;
            return node;
        }
    }
}
