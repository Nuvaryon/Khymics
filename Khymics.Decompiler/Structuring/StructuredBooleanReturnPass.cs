using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// <c>if (c) { return true; } return false;</c> 就是 <c>return c;</c>，反过来是 <c>return !c;</c>，带 else 的同理：布尔值走分支（条件里有调用、<c>&amp;&amp;</c>）是编译器的做法，
/// 尾部复制又把汇合点上的 <c>return x</c> 抄进了两臂。放在布尔值定型之后。
/// </summary>
public sealed class StructuredBooleanReturnPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return context.Semantic.ReturnType is TypeConstraint.Integer { Width: 1 } or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } }
            ? Block(body)
            : body;
    }

    private static StructuredStatement.Block Block(StructuredStatement.Block block)
    {
        var statements = block.Statements
            .Select(statement => StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => Block(child)))
            .ToList();
        for (var index = 0; index < statements.Count; index++)
        {
            if (statements[index] is not StructuredStatement.If { Then.Statements: [var taken], Condition: var condition } branch)
            {
                continue;
            }

            StructuredStatement? otherwise = branch.Else is { Statements: [var arm] }
                ? arm
                : branch.Else is null or { Statements.IsEmpty: true } && index + 1 < statements.Count ? statements[index + 1] : null;
            if (Constant(taken) is not { } whenTrue || otherwise is null || Constant(otherwise) is not { } whenFalse || whenTrue == whenFalse)
            {
                continue;
            }

            var returned = whenTrue ? condition : StructuredStatementFactory.Negate(condition);
            statements[index] = new StructuredStatement.Semantic(new SemanticStatement.Return(returned, branch.Evidence), branch.Evidence);
            if (branch.Else is null or { Statements.IsEmpty: true })
            {
                statements.RemoveAt(index + 1);
            }
        }

        return statements.Count == block.Statements.Length && statements.Zip(block.Statements).All(pair => ReferenceEquals(pair.First, pair.Second))
            ? block
            : StructuredStatementFactory.Block(statements);
    }

    private static bool? Constant(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: SemanticExpression.Constant value } }
            ? value.Value is bool flag
                ? flag
                : SemanticConstants.TryInt64(value, out var number) && number is 0 or 1 ? number == 1 : null
            : null;
}
