using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

internal sealed partial class SummaryBuildSession
{
    private SummaryValue DescribeComputed(SemanticExpression expression)
    {
        var formula = ValueFormula(expression);
        if (formula is null)
        {
            _exact = false;
            return new SummaryValue(SummaryValueKind.Unknown);
        }

        return new SummaryValue(SummaryValueKind.Computed, Literal: formula);
    }

    private string? ValueFormula(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Parameter parameter => $"{{p:{parameter.Index}}}",
        SemanticExpression.Constant constant => $"constant:{Literal(constant.Value)}",
        SemanticExpression.Local local when _localOrigins.TryGetValue(local.Id, out var value) =>
            FormulaFor(value),
        SemanticExpression.Binary binary =>
            CombineFormula(
                $"binary:{SummaryCanonical.Literal(binary.Operator)}",
                binary.Left,
                binary.Right),
        SemanticExpression.Unary unary =>
            ValueFormula(unary.Operand) is { } operand
                ? $"unary:{SummaryCanonical.Literal(unary.Operator)}({operand})"
                : null,
        _ => null
    };

    private string? CombineFormula(
        string operation,
        SemanticExpression leftExpression,
        SemanticExpression rightExpression)
    {
        var left = ValueFormula(leftExpression);
        var right = ValueFormula(rightExpression);
        return left is null || right is null
            ? null
            : $"{operation}({left},{right})";
    }

    private static string? FormulaFor(SummaryValue value) => value.Kind switch
    {
        SummaryValueKind.Parameter when value.ParameterIndex is { } index =>
            $"{{p:{index}}}",
        SummaryValueKind.Constant => $"constant:{value.Literal ?? "null"}",
        SummaryValueKind.Computed => value.Literal,
        _ => null
    };
}
