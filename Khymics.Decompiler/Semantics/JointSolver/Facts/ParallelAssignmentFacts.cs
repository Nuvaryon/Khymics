using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static class ParallelAssignmentFacts
{
    internal readonly record struct Position(int Index, int? Forward = null);

    internal sealed record Arm(ImmutableArray<SemanticStatement> Statements,
        ImmutableArray<(int Block, int Index)> Sites, HashSet<int> Blocks, int Join);

    // Critical-edge splitting can put parallel moves in separate blocks. Keep
    // the real statement locations so no definition is moved across an edge.
    internal static bool TryArm(SemanticCfg graph, int split, int start, out Arm arm)
    {
        arm = default!;
        var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
        var sites = ImmutableArray.CreateBuilder<(int, int)>();
        var blocks = new HashSet<int>();
        var parent = split;
        var id = start;
        while (graph.Blocks.TryGetValue(id, out var block) && id != graph.EntryBlockId && id != split)
        {
            if (graph.PredecessorsOf(id) is not [var from] || from != parent)
            {
                if (statements.Count == 0) return false;
                arm = new(statements.ToImmutable(), sites.ToImmutable(), blocks, id);
                return true;
            }
            if (!blocks.Add(id) || !block.ExceptionSuccessors.IsDefaultOrEmpty
                || block.Statements.LastOrDefault() is not SemanticStatement.Branch exit) return false;
            for (var index = 0; index < block.Statements.Length - 1; index++)
            {
                statements.Add(block.Statements[index]);
                sites.Add((id, index));
            }
            parent = id;
            id = exit.TargetBlock;
        }
        return false;
    }

    // Register moves deliver addresses. They can run before or after the write to
    // that address. Keep memory effects in order, and match the independent moves by
    // their definitions. The caller proves storage exclusivity and use coverage.
    internal static bool TryAlign(Arm moves, Arm expressions,
        Func<SemanticStatement, int?> destination, out Position[] positions)
    {
        positions = [];
        if (moves.Statements.Length < expressions.Statements.Length || expressions.Statements.IsEmpty) return false;
        int count = expressions.Statements.Length;
        var outputs = new HashSet<int>();
        var sources = new HashSet<int>();
        var registers = new Dictionary<int, int>();
        var writes = new Dictionary<int, int>();
        var ordered = new Queue<int>();
        for (int i = 0; i < moves.Statements.Length; i++)
        {
            if (moves.Statements[i] is SemanticStatement.Assign
                { Target: SemanticExpression.Local target, Value: SemanticExpression.Local or SemanticExpression.Parameter } move)
            {
                if (!registers.TryAdd(target.Id, i)) return false;
                if (move.Value is SemanticExpression.Local source) sources.Add(source.Id);
                continue;
            }
            if (destination(moves.Statements[i]) is not { } address || !writes.TryAdd(address, i)) return false;
            ordered.Enqueue(i);
        }
        positions = new Position[count];
        for (int i = 0; i < count; i++)
        {
            if (expressions.Statements[i] is not SemanticStatement.Assign { Target: SemanticExpression.Local output }
                || !outputs.Add(output.Id)) return false;
            if (!registers.Remove(output.Id, out var move))
            {
                // A predecessor may already hold the address. ProveTemporary checks
                // each incoming definition against this particular write.
                if (!ordered.TryDequeue(out var write)) return false;
                positions[i] = new(write);
                continue;
            }
            if (moves.Statements[move] is SemanticStatement.Assign { Value: SemanticExpression.Local source }
                && writes.TryGetValue(source.Id, out var producer))
            {
                if (!ordered.TryDequeue(out var write) || write != producer) return false;
                positions[i] = new(write, move);
            }
            else positions[i] = new(move);
        }
        return registers.Count == 0 && ordered.Count == 0 && !sources.Overlaps(outputs);
    }
}
