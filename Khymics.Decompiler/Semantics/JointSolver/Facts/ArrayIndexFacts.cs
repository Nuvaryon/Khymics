using Khymics.Decompiler.Ir;
using E = Khymics.Decompiler.Ir.SemanticExpression;
using S = Khymics.Decompiler.Ir.SemanticStatement;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal sealed class ArrayIndexFacts(SemanticMethod method)
{
    private Dictionary<int, ArrayInduction>? _relations;
    private SemanticCfg? _graph;
    private readonly record struct Linear(long Scale, long Offset);

    internal static ConditionEffects Effects(E expression)
    {
        // A positive integer divisor excludes both division by zero and MinValue / -1.
        if (expression is E.Binary { Operator: "/" or "div" or "sdiv" or "udiv" or "/u",
            Type: TypeConstraint.Integer { Width: 32 or 64 }, Left: var dividend, Right: var divisor }
            && dividend.Type is TypeConstraint.Integer { Width: 32 or 64 }
            && Positive(divisor, out _))
            return ConditionEvaluation.Analyze(dividend);
        return ConditionEvaluation.Analyze(expression);
    }

    private static bool Positive(E divisor, out long n)
    {
        n = 0;
        return divisor.Type is TypeConstraint.Integer { Width: 32 or 64 }
            && SemanticConstants.TryInt64(divisor, out n) && n is > 0 and <= int.MaxValue;
    }

    internal bool Equivalent(E index, E.Local counter, int guard, int success)
    {
        bool paired = false;
        if (index is not E.Binary || counter.Type is not TypeConstraint.Integer { Width: 64 }
            || !ExpressionDagSolver.TrySolve<Linear>(index, Operands, Reduce, out var value)
            || value is not { Scale: 1, Offset: 0 } || !paired) return false;
        return InRangeAtGuard(counter.Id, guard, success);

        static (E?, E?) Operands(E node) =>
            node is E.Binary binary ? (binary.Left, binary.Right) : default;

        Linear? Reduce(E node, Linear? left, Linear? right)
        {
            if (node.Type is not TypeConstraint.Integer { Width: 32 or 64 } type) return null;
            if (node is E.Local local && type.Width == 64)
            {
                if (local.Id == counter.Id) return new(1, 0);
                if (!(_relations ??= ArrayInduction.Collect(method)).TryGetValue(local.Id, out var pair)
                    || !pair.Wide || pair.Counter is not E.Local other || other.Id != counter.Id) return null;
                paired = true;
                return Fit(pair.Scale, pair.Constant, type.Width);
            }
            if (SemanticConstants.TryInt64(node, out var number)) return Fit(0, number, type.Width);
            if (node is not E.Binary binary || left is not { } a || right is not { } b) return null;
            return binary.Operator switch
            {
                "+" or "add" => Fit((Int128)a.Scale + b.Scale, (Int128)a.Offset + b.Offset, type.Width),
                "-" or "sub" => Fit((Int128)a.Scale - b.Scale, (Int128)a.Offset - b.Offset, type.Width),
                "*" or "mul" when a.Scale == 0 || b.Scale == 0 =>
                    Fit((Int128)a.Scale * b.Offset + (Int128)b.Scale * a.Offset, (Int128)a.Offset * b.Offset, type.Width),
                "/" or "div" or "sdiv" or "udiv" or "/u" when Positive(binary.Right, out var n)
                    && a.Scale % n == 0 && a.Offset % n == 0 => Fit(a.Scale / n, a.Offset / n, type.Width),
                _ => null
            };
        }
    }

    // Fit both endpoints in the common range of signed and unsigned evaluation.
    private static Linear? Fit(Int128 scale, Int128 offset, int bits)
    {
        long max = bits == 64 ? long.MaxValue : int.MaxValue;
        if (offset < 0 || offset > max || scale < long.MinValue || scale > long.MaxValue) return null;
        var last = offset + scale * int.MaxValue;
        return last < 0 || last > max ? null : new((long)scale, (long)offset);
    }

    // Walk back to an initializer or a previous successful strict comparison.
    // By induction, a nonnegative counter < Length can advance by one and
    // still fit an Int32. A loop bypassing the guard cannot keep advancing.
    private bool InRangeAtGuard(int counter, int guard, int success)
    {
        var graph = _graph ??= SemanticCfg.Build(method);
        if (graph.HasUnresolvedIndirectBranch) return false;
        var pending = new Stack<(int Id, bool Advanced)>();
        var seen = new HashSet<(int, bool)>();
        pending.Push((guard, false));
        bool seeded = false;
        while (pending.TryPop(out var item))
        {
            if (!seen.Add(item)) continue;
            var (id, advanced) = item;
            var statements = graph.Blocks[id].Statements;
            bool initialized = false;
            for (var i = statements.Length - 1; i >= 0; --i)
            {
                if (statements[i] is not S.Assign { Target: E.Local target, Value: var rhs }
                    || target.Id != counter) continue;
                if (SemanticConstants.TryInt64(rhs, out var start))
                {
                    if (start < 0 || start > int.MaxValue - (advanced ? 1 : 0)) return false;
                    initialized = seeded = true;
                    break;
                }
                if (advanced || !ArrayAddressing.TryAddedConstant(rhs, counter, out var step) || step != 1) return false;
                advanced = true;
            }
            if (initialized) continue;
            if (id == graph.EntryBlockId || graph.PredecessorsOf(id).IsEmpty) return false;
            foreach (var predecessor in graph.PredecessorsOf(id))
            {
                var exceptional = graph.Blocks[predecessor].ExceptionSuccessors;
                if (!exceptional.IsDefaultOrEmpty && exceptional.Contains(id)) return false;
                if (predecessor == guard && id == success) continue;
                pending.Push((predecessor, advanced));
            }
        }
        return seeded;
    }
}
