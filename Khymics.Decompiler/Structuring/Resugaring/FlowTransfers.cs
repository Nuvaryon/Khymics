using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// Resolve silent paths once per model. A branch can disappear only after both
/// arms reach the same exit. A pending edge can represent nontermination.
/// </summary>
internal sealed class FlowTransfers
{
    public const int Spin = -2;
    private const int Pending = -1;
    private readonly int[] _exit;
    private readonly bool[] _mayDiverge;

    public int this[int node] => _exit[node];
    public bool MayDiverge(int node) => _mayDiverge[node];

    public FlowTransfers(IReadOnlyList<FlowNode> nodes, IReadOnlySet<int> flags)
    {
        _exit = new int[nodes.Count];
        Array.Fill(_exit, Pending);
        _mayDiverge = new bool[nodes.Count];
        var predecessors = new List<int>?[nodes.Count];
        var work = new Queue<int>();
        for (var i = 0; i < nodes.Count; i++)
        {
            var node = nodes[i];
            if (Valid(node.Next) && (node.Kind == FlowKind.Jump || IsFlagWrite(node)))
            {
                Link(node.Next, i);
            }
            else if (node.Kind == FlowKind.Condition && (node.Discardable || node.Rememberable)
                && Valid(node.Next) && Valid(node.FalseNext))
            {
                Link(node.Next, i);
                if (node.Next != node.FalseNext)
                {
                    Link(node.FalseNext, i);
                }
            }
            else
            {
                Resolve(i, i);
            }
        }

        Propagate();
        if (_exit.AsSpan().Contains(Pending))
        {
            // A pending test may only lead into a cycle. Keep the tests on
            // the cycle visible so the pair cache cannot hide divergence.
            // Reversing edges preserves SCCs and reuses the silent graph.
            var pending = Enumerable.Range(0, nodes.Count).Where(id => _exit[id] == Pending);
            foreach (var component in ControlFlowAnalysis.StronglyConnectedComponents(
                pending, id => predecessors[id] ?? []))
            {
                if (component.Count == 1)
                {
                    var id = component.First();
                    if (predecessors[id]?.Contains(id) != true) continue;
                }

                var spin = component.All(id => nodes[id].Kind == FlowKind.Jump);
                foreach (var id in component)
                {
                    if (spin) Resolve(id, Spin);
                    else if (nodes[id].Kind != FlowKind.Jump)
                    {
                        _mayDiverge[id] = true;
                        Resolve(id, id);
                    }
                }
            }

            Propagate();
            System.Diagnostics.Debug.Assert(!_exit.AsSpan().Contains(Pending));
        }

        bool Valid(int id) => (uint)id < (uint)nodes.Count;
        bool IsFlagWrite(FlowNode node) => flags.Count > 0 && node.Kind == FlowKind.Statement
            && node.Statement is SemanticStatement.Assign { Target: SemanticExpression.Local local }
            && flags.Contains(local.Id);
        void Link(int target, int source) => (predecessors[target] ??= []).Add(source);

        void Resolve(int id, int target)
        {
            _exit[id] = target;
            work.Enqueue(id);
        }

        void Propagate()
        {
            while (work.TryDequeue(out var target))
            {
                if (predecessors[target] is not { } incoming)
                {
                    continue;
                }

                foreach (var id in incoming)
                {
                    if (_exit[id] != Pending)
                    {
                        continue;
                    }

                    var node = nodes[id];
                    if (node.Kind != FlowKind.Condition)
                    {
                        // A flag store belongs to the silent path, but the flag
                        // evaluator must still observe the assignment.
                        Resolve(id, node.Kind == FlowKind.Jump ? _exit[target] : id);
                    }
                    else if (_exit[node.Next] != Pending && _exit[node.FalseNext] != Pending)
                    {
                        var converges = _exit[node.Next] == _exit[node.FalseNext];
                        Resolve(id, converges && node.Discardable && node.GuardDispatch < 0 ? _exit[node.Next] : id);
                    }
                }
            }
        }
    }
}
