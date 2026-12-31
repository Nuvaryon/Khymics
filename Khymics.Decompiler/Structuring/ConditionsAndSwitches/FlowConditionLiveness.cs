using System.Collections;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// A remembered result can distinguish paths only until its last reachable
/// re-test. Find that region lazily on each side of the flow comparison.
/// </summary>
internal sealed class FlowConditionLiveness(FlowModel model)
{
    private readonly Dictionary<SemanticExpression, Tests> _tests = new(ReferenceEqualityComparer.Instance);
    private Dictionary<(bool Parameter, int? Slot), List<int>>? _sites;
    private List<int>?[]? _incoming;

    private sealed class Tests
    {
        public int Count;
        public int First;
        public List<int>? Other;
        public BitArray? Reachable;
    }

    public int TestCount(SemanticExpression condition) => Index(condition).Count;

    private Tests Index(SemanticExpression condition)
    {
        if (_tests.TryGetValue(condition, out var known)) return known;
        var tests = new Tests();
        _tests.Add(condition, tests);
        var sites = _sites ??= Sites();
        if (!sites.TryGetValue(FirstInput(condition), out var candidates)) return tests;
        foreach (var id in candidates)
        {
            if (FlowEquivalence.Polarity(model.Nodes[id].Condition!, condition) is null) continue;
            if (tests.Count++ == 0) tests.First = id;
            else (tests.Other ??= []).Add(id);
        }

        return tests;
    }

    // Negation can change the operator, but preserves operand order. Index by
    // the first variable and always confirm polarity on the full expression.
    private static (bool Parameter, int? Slot) FirstInput(SemanticExpression condition)
    {
        foreach (var expression in SemanticExpressionWalk.All(condition))
        {
            if (expression is SemanticExpression.Local local) return (false, local.Id);
            if (expression is SemanticExpression.Parameter parameter) return (true, parameter.Index);
        }
        return default;
    }

    private Dictionary<(bool Parameter, int? Slot), List<int>> Sites()
    {
        var sites = new Dictionary<(bool Parameter, int? Slot), List<int>>();
        for (var i = 0; i < model.Nodes.Count; i++)
        {
            if (model.Nodes[i] is not { Kind: FlowKind.Condition, Rememberable: true } node) continue;
            var key = FirstInput(node.Condition!);
            if (!sites.TryGetValue(key, out var indices)) sites.Add(key, indices = []);
            indices.Add(i);
        }
        return sites;
    }

    public bool Live(int id, SemanticExpression condition)
    {
        var tests = Index(condition);
        if (tests.Count == 0) return false;
        return (tests.Reachable ??= Propagate(tests, condition))[id];
    }

    private BitArray Propagate(Tests tests, SemanticExpression condition)
    {
        var incoming = _incoming ??= Incoming();
        var queue = new Queue<int>();
        var live = new BitArray(model.Nodes.Count) { [tests.First] = true };
        queue.Enqueue(tests.First);
        if (tests.Other is not null)
        {
            foreach (var id in tests.Other)
            {
                live[id] = true;
                queue.Enqueue(id);
            }
        }

        var locals = new HashSet<int>();
        var args = new HashSet<int>();
        foreach (var value in SemanticExpressionWalk.All(condition))
        {
            if (value is SemanticExpression.Local local) locals.Add(local.Id);
            if (value is SemanticExpression.Parameter parameter) args.Add(parameter.Index);
        }

        while (queue.TryDequeue(out var current))
        {
            if (incoming[current] is not { } predecessors) continue;
            foreach (var p in predecessors)
            {
                if (live[p]) continue;
                // Other kills, including alias writes, are checked during forward transfer.
                if (model.Nodes[p] is { Kind: FlowKind.Statement, Statement: SemanticStatement.Assign assignment }
                    && (assignment.Target is SemanticExpression.Local local && locals.Contains(local.Id)
                        || assignment.Target is SemanticExpression.Parameter parameter && args.Contains(parameter.Index)))
                    continue;
                live[p] = true;
                queue.Enqueue(p);
            }
        }
        return live;
    }

    private List<int>?[] Incoming()
    {
        var incoming = new List<int>?[model.Nodes.Count];
        for (var i = 0; i < model.Nodes.Count; i++)
        {
            var node = model.Nodes[i];
            Add(node.Next, i);
            Add(node.FalseNext, i);
            Add(node.GuardDispatch, i);
            Add(node.Default, i);
            foreach (var (_, target) in node.Cases) Add(target, i);
        }
        return incoming;

        void Add(int target, int source)
        {
            if ((uint)target < (uint)incoming.Length) (incoming[target] ??= []).Add(source);
        }
    }
}
