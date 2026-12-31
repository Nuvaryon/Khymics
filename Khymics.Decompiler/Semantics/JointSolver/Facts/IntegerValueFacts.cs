using Khymics.Decompiler.Analysis.Origins;
using Khymics.Decompiler.Ir;
using E = Khymics.Decompiler.Ir.SemanticExpression;

namespace Khymics.Decompiler.Semantics.JointSolver;

// Equality in the low bits of two register expressions at one program point.
// Only replay a saved expression when all its inputs still reach that point.
// In particular, two identical field reads are not a shared value.
internal static class IntegerValueFacts
{
    private readonly record struct Fact(LinearForm? Form);

    internal static bool Congruent(E first, E second, int bits, ReachingDefinitions definitions,
        (int Block, int Index) point)
    {
        if (bits is not (32 or 64)) return false;
        // Roots are scoped to this query. Their ids must never escape to SSA lookups.
        var roots = new Dictionary<(bool Parameter, int Id), LinearForm>();
        var sources = new Dictionary<int, E?>();
        return ExpressionDagSolver.TrySolve<Fact>(first, Inputs, Reduce, out var a) && a.Form is { } form
            && ExpressionDagSolver.TrySolve<Fact>(second, Inputs, Reduce, out var b) && form.Equals(b.Form);

        LinearForm Symbol(bool parameter, int id)
        {
            if (!roots.TryGetValue((parameter, id), out var root))
            {
                root = LinearForm.Root(new OriginRoot(OriginRootKind.Computed, new SsaValueId(roots.Count)), bits);
                roots.Add((parameter, id), root);
            }
            return root;
        }

        bool Wide(E node) => node.Type is TypeConstraint.Integer { Width: 32 or 64 } t && t.Width >= bits;

        (E?, E?) Inputs(E node)
        {
            if (!Wide(node)) return default;
            if (node is E.Local local)
            {
                if (!sources.TryGetValue(local.Id, out var source))
                {
                    source = definitions.TryResolve(local.Id, point, out var rhs) && Wide(rhs)
                        && definitions.AssignmentAt(local.Id, point) is { Target: var target } && Wide(target)
                        ? rhs : null;
                    sources.Add(local.Id, source);
                }
                return (source, null);
            }
            return node switch
            {
                E.Unary unary => (unary.Operand, null),
                E.Binary binary => (binary.Left, binary.Right),
                _ => default
            };
        }

        Fact? Reduce(E node, Fact? left, Fact? right)
        {
            if (!Wide(node)) return new Fact(null);
            if (node is E.Local local)
                return new Fact(left?.Form ?? Symbol(false, local.Id));
            if (node is E.Parameter parameter)
                return new Fact(Symbol(true, parameter.Index));
            if (node is E.Constant && SemanticConstants.TryInt64(node, out var c))
                return new Fact(LinearForm.Const(c, bits));
            if (left?.Form is not { } x) return new Fact(null);
            if (node is E.Unary { Operator: "uint_convert" or "int_convert" or "truncate"
                    or "zero_extend" or "sign_extend" or "cast" })
                return new Fact(x);
            if (node is not E.Binary binary || right?.Form is not { } y) return new Fact(null);
            return new Fact(binary.Operator switch
            {
                "+" or "add" => x.Plus(y),
                "-" or "sub" => x.Minus(y),
                "*" or "mul" when x.IsConstant => y.Times(x.Constant),
                "*" or "mul" when y.IsConstant => x.Times(y.Constant),
                "<<" when y.IsConstant && y.Constant >= 0 && y.Constant < bits => x.Times(1L << (int)y.Constant),
                "&" or "and" when x.IsConstant && x.Constant == -1 => y,
                "&" or "and" when y.IsConstant && y.Constant == -1 => x,
                _ => null
            });
        }
    }
}
