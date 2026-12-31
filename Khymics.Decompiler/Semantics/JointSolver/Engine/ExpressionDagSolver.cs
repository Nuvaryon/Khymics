using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>
/// Evaluate a graph of unary and binary operations, including local-definition edges.
/// A shared node is reduced once, but its fact is supplied once per incoming edge.
/// Cycles and rejected reductions fail the entire query.
/// </summary>
internal static class ExpressionDagSolver
{
    internal static bool TrySolve<TFact>(
        SemanticExpression root,
        Func<SemanticExpression, (SemanticExpression? Left, SemanticExpression? Right)> operands,
        Func<SemanticExpression, TFact?, TFact?, TFact?> reduce,
        out TFact result) where TFact : struct
    {
        result = default;
        var pending = new Stack<(SemanticExpression Node, SemanticExpression? Left, SemanticExpression? Right)>();
        // null means active on the DFS path. Never use structural record equality on a DAG.
        var facts = new Dictionary<SemanticExpression, TFact?>(ReferenceEqualityComparer.Instance);
        pending.Push((root, null, null));
        while (pending.TryPop(out var frame))
        {
            var (node, left, right) = frame;
            if (left is null && right is null)
            {
                if (facts.TryGetValue(node, out var existing))
                {
                    if (!existing.HasValue) return false;
                    continue;
                }

                (left, right) = operands(node);
                if (left is not null || right is not null)
                {
                    facts.Add(node, null);
                    pending.Push((node, left, right));
                    if (right is not null) pending.Push((right, null, null));
                    if (left is not null) pending.Push((left, null, null));
                    continue;
                }
            }

            var fact = reduce(node, left is null ? null : facts[left], right is null ? null : facts[right]);
            if (!fact.HasValue) return false;
            facts[node] = fact;
        }

        result = facts[root]!.Value;
        return true;
    }
}
