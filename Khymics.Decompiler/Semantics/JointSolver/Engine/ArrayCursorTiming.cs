using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Structuring;
using E = Khymics.Decompiler.Ir.SemanticExpression;
using S = Khymics.Decompiler.Ir.SemanticStatement;

namespace Khymics.Decompiler.Semantics.JointSolver;

// A byte cursor and an index may be replaced only at points where their
// affine relation holds, including uses through saved addresses.
internal sealed class ArrayCursorTiming(
    SemanticMethod method, IReadOnlyDictionary<int, List<E>>? assignments = null, HashSet<int>? excluded = null)
{
    private SemanticValueStability? _stability;
    private Dictionary<int, List<(int Block, int Index, S Statement)>>? _uses;
    private Dictionary<int, SemanticBlock>? _blocks;
    private Dictionary<int, int[]>? _successors;
    private HashSet<int>? _excluded = excluded;

    internal static HashSet<int> ExcludedLocals(SemanticMethod method)
    {
        var excluded = SemanticMethodWalk.CollectAddressTakenLocals(method);
        foreach (var (statement, scope) in SemanticMethodWalk.StatementsWithScope(method))
        {
            if (!ReferenceEquals(method, scope) && statement is S.Assign { Target: E.Local target })
                excluded.Add(target.Id);
            foreach (var expression in SemanticExpressionWalk.Evaluated(statement))
                if (expression is E.Unary { Operand: E.Local local } unary && SemanticAliasing.IsMutatingUnary(unary))
                    excluded.Add(local.Id);
        }
        return excluded;
    }

    internal bool PreservesSnapshots(int cursor, int? counter = null)
    {
        _excluded ??= ExcludedLocals(method);
        if (_excluded.Contains(cursor) || counter is { } id && _excluded.Contains(id)) return false;
        _uses ??= Uses();
        var seen = new HashSet<int> { cursor };
        var pending = new Queue<int>();
        pending.Enqueue(cursor);
        E.Local? read = null;
        while (pending.TryDequeue(out var local))
        {
            if (!_uses.TryGetValue(local, out var sites)) continue;
            foreach (var (block, index, statement) in sites)
            {
                // Committing a saved next cursor is a definition, not an
                // element access through the address of the previous iteration.
                if (statement is S.Assign { Target: E.Local dest, Value: E.Local source }
                    && dest.Id == cursor && source.Id == local) continue;
                if (local != cursor)
                {
                    read ??= new E.Local(counter ?? cursor, "i", new TypeConstraint.Unknown(statement.Evidence), statement.Evidence);
                    if (!(_stability ??= new SemanticValueStability(method))
                        .IsAddressUnchangedSinceAssigned(local, read, block, index)) return false;
                }
                if (statement is S.Assign { Target: E.Local target, Value: var value }
                    && target.Id != counter && !seen.Contains(target.Id) && CarriesAddress(value, local))
                {
                    seen.Add(target.Id);
                    pending.Enqueue(target.Id);
                }
            }
        }
        return true;
    }

    // Track cursor - (origin + scale * counter) at each program point.
    // A join with conflicting differences stays unknown until reinitialization.
    // Each incoming fact can only weaken to unknown, even on an unbalanced backedge.
    internal bool IsAligned(int cursor, int counter, long scale, bool scaledOrigin = false)
    {
        if (cursor == counter || !PreservesSnapshots(cursor, counter)) return false;
        _blocks ??= method.Blocks.ToDictionary(block => block.Id);
        _successors ??= SemanticReachability.LivenessSuccessors(method.Blocks);
        var reads = new HashSet<(int Block, int Index)>();
        foreach (var (block, index, statement) in _uses!.GetValueOrDefault(cursor) ?? [])
        {
            // Computing the next cursor doesn't advance the live one. The
            // transition takes effect when that temporary is assigned back.
            if (statement is S.Assign { Target: E.Local target }
                && (target.Id == cursor || IsWritebackOnly(target.Id, cursor))) continue;
            reads.Add((block, index));
        }

        var entry = new Dictionary<int, (long? Difference, int? Initialized)>();
        var pending = new Queue<int>();
        Merge(method.EntryBlockId, default);
        while (pending.TryDequeue(out var id))
        {
            var block = _blocks[id];
            var (difference, initialized) = entry[id];
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (difference != 0 && reads.Contains((id, index))) return false;
                if (block.Statements[index] is not S.Assign { Target: E.Local target, Value: var value }
                    || target.Id != cursor && target.Id != counter) continue;

                if (TryStep(value, target.Id, out var step))
                {
                    if (value is E.Local saved && !(_stability ??= new SemanticValueStability(method))
                        .IsAddressUnchangedSinceAssigned(saved.Id, target, id, index)) return false;
                    initialized = null;
                    if (difference is { } d)
                    {
                        var result = (Int128)d + (target.Id == cursor ? step : -(Int128)step * scale);
                        difference = result >= long.MinValue && result <= long.MaxValue ? (long)result : null;
                    }
                }
                else if (scaledOrigin)
                {
                    difference = target.Id == cursor ? 0 : null;
                }
                else
                {
                    difference = initialized is { } previous && previous != target.Id ? 0 : null;
                    initialized = target.Id;
                }
            }
            foreach (var next in _successors[id])
                Merge(next, !block.ExceptionSuccessors.IsDefaultOrEmpty
                    && block.ExceptionSuccessors.Contains(next) ? default : (difference, initialized));
        }
        return true;

        bool TryStep(E value, int local, out long step) =>
            assignments is null
                ? ArrayAddressing.TryAddedConstant(value, local, out step)
                : ArrayAddressing.TryStep(value, local, assignments, out step);

        bool IsWritebackOnly(int temp, int owner) => _uses.TryGetValue(temp, out var sites)
            && sites.All(site => site.Statement is S.Assign { Target: E.Local dest, Value: E.Local source }
                && dest.Id == owner && source.Id == temp);

        void Merge(int block, (long? Difference, int? Initialized) incoming)
        {
            if (!_blocks.ContainsKey(block)) return;
            if (entry.TryGetValue(block, out var current))
            {
                if (current.Difference != incoming.Difference) incoming.Difference = null;
                if (current.Initialized != incoming.Initialized) incoming.Initialized = null;
                if (current == incoming) return;
            }
            entry[block] = incoming;
            pending.Enqueue(block);
        }
    }

    private static bool CarriesAddress(E expression, int local) => expression switch
    {
        E.Local l => l.Id == local,
        E.Binary { Operator: "+" or "-" or "add" or "sub" } b =>
            CarriesAddress(b.Left, local) || CarriesAddress(b.Right, local),
        E.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" } unary =>
            CarriesAddress(unary.Operand, local),
        E.RuntimeIntrinsic op when SemanticMethodWalk.IsPointerAdd(op.Name)
            || SemanticMethodWalk.IsPointerSubtract(op.Name) || SemanticMethodWalk.IsWritebackIntrinsic(op.Name) =>
            op.Arguments.Any(arg => CarriesAddress(arg, local)),
        _ => false
    };

    private Dictionary<int, List<(int Block, int Index, S Statement)>> Uses()
    {
        var uses = new Dictionary<int, List<(int, int, S)>>();
        foreach (var block in method.Blocks)
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = block.Statements[index];
            var nodes = statement is S.Assign { Target: E.Local, Value: var value }
                ? SemanticExpressionWalk.All(value) : SemanticExpressionWalk.All(statement);
            foreach (var local in nodes.OfType<E.Local>())
            {
                if (!uses.TryGetValue(local.Id, out var sites))
                    uses[local.Id] = sites = [];
                sites.Add((block.Id, index, statement));
            }
        }
        return uses;
    }
}
