using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static class NullTestFacts
{
    internal static bool IsNull(SemanticExpression value) =>
        value is SemanticExpression.Constant { Value: null }
        || SemanticConstants.TryInt64(value, out var number) && number == 0;

    internal static bool TryRead(SemanticExpression condition, out SemanticExpression tested, out bool trueWhenNull)
    {
        tested = condition;
        trueWhenNull = false;
        var negated = false;
        while (condition is SemanticExpression.Unary { Operator: "!" or "not" } negation)
        {
            negated = !negated;
            condition = negation.Operand;
        }

        if (condition is SemanticExpression.Unary { Operator: "is" } isCheck)
        {
            tested = isCheck;
            trueWhenNull = negated;
            return true;
        }

        if (condition is not SemanticExpression.Binary { Operator: "==" or "eq" or "!=" or "ne" } binary)
            return false;
        if (IsNull(binary.Right)) tested = binary.Left;
        else if (IsNull(binary.Left)) tested = binary.Right;
        else return false;

        trueWhenNull = (binary.Operator is "==" or "eq") != negated;
        return true;
    }
}
