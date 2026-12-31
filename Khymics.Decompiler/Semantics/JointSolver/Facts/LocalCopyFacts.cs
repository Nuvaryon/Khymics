using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics.Analyst;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>Must facts over copies and joins, scoped to a single immutable method revision.</summary>
internal sealed class LocalCopyFacts
{
    internal sealed class ReferenceWrites
    {
        internal readonly HashSet<int> Escaped;
        internal readonly List<(SemanticExpression.Local Local, SemanticExpression Invocation, int Index)> Direct = [];
        internal readonly IReadOnlySet<int> All;

        internal ReferenceWrites(SemanticMethod method, SharedArgumentFacts? arguments)
        {
            Escaped = SemanticDefinitions.ByRefArguments(method, null,
                (local, invocation, index) => Direct.Add((local, invocation, index)),
                arguments is null ? null : arguments.WriteCandidates);
            All = Direct.Count == 0 ? Escaped : Escaped.Union(Direct.Select(item => item.Local.Id)).ToHashSet();
        }
    }

    private readonly HashSet<int> _blocked;
    internal IReadOnlySet<int> Reachable { get; }
    private readonly ReferenceWrites _references;
    private readonly Dictionary<int, HashSet<int>> _uses = [];
    private readonly List<((int Block, int Index) Site, SemanticExpression.Local Target, SemanticExpression Value)> _assignments = [];

    internal static HashSet<int> Unstable(SemanticMethod method, IEnumerable<int> escaped,
        IReadOnlySet<int>? reachable = null)
    {
        var blocked = new HashSet<int>(escaped);
        foreach (var (statement, scope) in SemanticMethodWalk.StatementsWithScope(method))
        {
            SemanticMethodWalk.CollectAddressTakenInStatement(statement, blocked);
            if (!ReferenceEquals(scope, method) && statement is SemanticStatement.Assign { Target: SemanticExpression.Local captured })
                blocked.Add(captured.Id);
        }
        blocked.UnionWith(SemanticDefinitions.PartiallyWritten(method, reachable));
        return blocked;
    }

    internal LocalCopyFacts(SemanticMethod method, SemanticCfg cfg, ReferenceWrites references,
        IReadOnlyDictionary<int, List<(int Block, int Index, SemanticExpression Value)>> writes)
    {
        _references = references;
        Reachable = cfg.ReachableFrom(method.EntryBlockId);
        _blocked = Unstable(method, references.Escaped, Reachable);
        if (cfg.HasUnresolvedIndirectBranch) return;
        _blocked.UnionWith(SemanticDefUse.ReadBeforeDefinition(method, writes.Keys.ToHashSet()));
        foreach (var (id, entries) in writes)
        foreach (var (block, index, value) in entries)
        {
            if (!Reachable.Contains(block)) continue;
            var assign = (SemanticStatement.Assign)cfg.Blocks[block].Statements[index];
            _assignments.Add(((block, index), (SemanticExpression.Local)assign.Target, value));
            // A local without a reaching assignment is still a copy dependency, never a seed.
            if (value is SemanticExpression.Local source) Link(_uses, source.Id, id);
        }
    }

    internal Dictionary<int, T> Prove<T>(
        Func<SemanticExpression.Local, SemanticExpression, bool> compatible,
        Func<SemanticExpression.Local, SemanticExpression, T?> seed,
        Func<T, T, bool> same,
        Func<SemanticExpression.Local, SemanticExpression, int, T?>? referenceType = null) where T : class =>
        Solve(compatible, seed, same, referenceType, null);

    // Replacing a representation changes the producer as well as its consumers.
    // A rejected use therefore invalidates the entire connected copy component.
    internal sealed record Transfer<T>(
        IReadOnlyDictionary<(int Block, int Index), T> Inputs,
        IReadOnlySet<(int Block, int Index)> Removed,
        IEnumerable<HashSet<int>> Groups,
        Func<SemanticExpression.Local, T, bool> Compatible,
        Func<int, T, bool> ValidUses) where T : class;

    internal Dictionary<int, T> ProveTransfers<T>(Transfer<T> transfer, Func<T, T, bool> same) where T : class =>
        Solve(static (_, _) => true, static (_, _) => null, same, null, transfer);

    private Dictionary<int, T> Solve<T>(
        Func<SemanticExpression.Local, SemanticExpression, bool> compatible,
        Func<SemanticExpression.Local, SemanticExpression, T?> seed,
        Func<T, T, bool> same,
        Func<SemanticExpression.Local, SemanticExpression, int, T?>? referenceType,
        Transfer<T>? transfer) where T : class
    {
        var proven = new Dictionary<int, T>();
        var invalid = new HashSet<int>(_blocked);
        var pending = new Queue<int>();
        var users = transfer is null ? _uses : [];
        var reverse = transfer is null ? null : new Dictionary<int, HashSet<int>>();
        foreach (var (site, target, source) in _assignments)
        {
            if (transfer is not null)
            {
                if (transfer.Removed.Contains(site)) continue;
                if (transfer.Inputs.TryGetValue(site, out var input))
                {
                    Merge(target.Id, input);
                    continue;
                }
                if (source is SemanticExpression.Local copy)
                {
                    Link(users, copy.Id, target.Id);
                    Link(reverse!, target.Id, copy.Id);
                }
            }
            if (!compatible(target, source)) invalid.Add(target.Id);
            else if (source is not SemanticExpression.Local)
            {
                if (seed(target, source) is { } fact) Merge(target.Id, fact);
                else invalid.Add(target.Id);
            }
        }
        while (pending.TryDequeue(out var local))
            if (users.TryGetValue(local, out var uses))
                foreach (var destination in uses) Merge(destination, proven[local]);

        // Copy annotations constrain the propagated value, but cannot seed a cycle.
        foreach (var (site, target, source) in _assignments)
        {
            if (!proven.TryGetValue(target.Id, out var fact)) continue;
            if (transfer is not null)
            {
                if (transfer.Removed.Contains(site)) continue;
                if (!transfer.Compatible(target, fact) || !transfer.Inputs.ContainsKey(site)
                    && source is SemanticExpression.Local input && !transfer.Compatible(input, fact))
                    invalid.Add(target.Id);
            }
            else if (source is SemanticExpression.Local && seed(target, source) is { } annotation && !same(annotation, fact))
                invalid.Add(target.Id);
        }

        // A direct ref argument may change the value. Its type contract can constrain,
        // but never initialize, a fact already proved from reaching assignments.
        foreach (var (local, invocation, index) in _references.Direct)
            if (referenceType is null || !proven.TryGetValue(local.Id, out var known)
                || referenceType(local, invocation, index) is not { } referenced || !same(known, referenced))
                invalid.Add(local.Id);

        // A join may have a valid input and another input from a copy cycle with no seed.
        foreach (var source in users.Keys)
            if (!proven.ContainsKey(source)) invalid.Add(source);
        if (transfer is not null)
        {
            foreach (var (id, type) in proven)
                if (!transfer.ValidUses(id, type)) invalid.Add(id);
            foreach (var group in transfer.Groups)
            {
                var first = group.First();
                foreach (var id in group)
                {
                    if (!proven.ContainsKey(id)) invalid.Add(id);
                    if (id == first) continue;
                    Link(reverse!, first, id);
                    Link(reverse!, id, first);
                }
            }
        }
        foreach (var id in invalid) pending.Enqueue(id);
        while (pending.TryDequeue(out var source))
        {
            Reject(users, source);
            if (reverse is not null) Reject(reverse, source);
        }
        foreach (var local in invalid) proven.Remove(local);
        return proven;

        void Reject(Dictionary<int, HashSet<int>> edges, int source)
        {
            if (edges.TryGetValue(source, out var uses))
                foreach (var destination in uses)
                    if (invalid.Add(destination)) pending.Enqueue(destination);
        }

        void Merge(int id, T fact)
        {
            if (proven.TryAdd(id, fact)) pending.Enqueue(id);
            else if (!same(proven[id], fact)) invalid.Add(id);
        }
    }

    private static void Link(Dictionary<int, HashSet<int>> edges, int source, int target)
    {
        if (!edges.TryGetValue(source, out var uses)) edges.Add(source, uses = []);
        uses.Add(target);
    }
}
