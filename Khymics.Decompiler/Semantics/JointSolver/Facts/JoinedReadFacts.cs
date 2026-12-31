using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>Prove that snapshotting a joined address at its definitions preserves every later read.</summary>
internal static class JoinedReadFacts
{
    internal static bool StableAtAllReads(SemanticCfg graph, int address,
        Func<SemanticExpression.Local, bool> alias)
    {
        if (graph.HasUnresolvedIndirectBranch) return false;
        var pending = new Stack<(int Block, bool Changed)>();
        var visited = new HashSet<(int Block, bool Changed)>();
        pending.Push((graph.EntryBlockId, false));
        while (pending.TryPop(out var entry))
        {
            if (!visited.Add(entry)) continue;
            if (!graph.Blocks.TryGetValue(entry.Block, out var block)) return false;
            var changed = entry.Changed;
            foreach (var statement in block.Statements)
            {
                var target = (statement as SemanticStatement.Assign)?.Target as SemanticExpression.Local;
                // A nested call before a load can invalidate it within the same statement.
                // A call consuming the load takes effect only after evaluating the argument.
                foreach (var node in SemanticExpressionWalk.EvaluatedPostOrder(statement))
                {
                    if (ReferenceEquals(node, target)) continue;
                    if (changed && node is SemanticExpression.Local read && (read.Id == address || alias(read)))
                        return false;
                    changed |= EvaluationEffects.WritesMemory(node);
                }
                if (target?.Id == address) changed = false;
                else if (!changed && (statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter }
                    || SemanticValueStability.WritesMemory(statement))) changed = true;
            }

            foreach (var successor in graph.SuccessorsOf(block.Id, includeExceptions: false))
                pending.Push((successor, changed));
            // Exception edges leave the block before a specific definition may have run.
            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
                foreach (var handler in block.ExceptionSuccessors) pending.Push((handler, true));
        }
        return true;
    }
}
