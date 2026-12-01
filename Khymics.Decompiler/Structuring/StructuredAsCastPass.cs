using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 密封类的 <c>isinst</c> 被 il2cpp 内联成比一下类指针：<c>x as string</c> 成了 <c>(x is string) ? x : null</c>，前面还多一道判空（读类指针之前要先判）：
/// <c>if (x != null) y = (x is string) ? x : null; else y = null;</c>（Firebase 的 <c>SdkVersion</c>）。两种写法都是一次 <c>as</c>：
/// 判不成立和 x 为空的结果都是 null。写回之后局部的每个赋值都是这个类型（或 null）时，局部就是这个类型，不再是装它的 object：
/// 读出来当 string 用（<c>return y ?? "unknown"</c>）才编得过。
/// </summary>
public sealed class StructuredAsCastPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (!StructuredExpressionWalk.All(body).Any(expression => expression is SemanticExpression.Unary { Operator: "as" }))
        {
            return body;
        }

        var selects = StructuredExpressionMap.Map(body, Select);
        var guards = Guarded(selects);
        var candidates = Candidates(guards);
        return candidates.Count == 0
            ? guards
            : StructuredExpressionMap.Map(guards, expression =>
                expression is SemanticExpression.Local local && candidates.TryGetValue(local.Id, out var type) ? local with { Type = type } : expression);
    }

    private static SemanticExpression Select(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Arguments: [var condition, var first, var second], Name: var name }
            || !SemanticSubstitution.IsSelect(name))
        {
            return expression;
        }

        // 判型成立才选 x：(x as T) != null ? x : null。
        if (Test(condition, out var positive) is { } operand
            && (positive ? (first, second) : (second, first)) is var (taken, other)
            && IsNull(other)
            && taken is not SemanticExpression.Unary { Operator: "as" }
            && StructuralEquality.Equal(operand.Operand, taken))
        {
            return operand;
        }

        // x 不为空才做 as：x != null ? (x as T) : null。
        if (NullTest(condition, out var nonNull) is { } tested
            && (nonNull ? (first, second) : (second, first)) is var (cast, none)
            && IsNull(none)
            && cast is SemanticExpression.Unary { Operator: "as", Operand: var inner }
            && StructuralEquality.Equal(inner, tested))
        {
            return cast;
        }

        return expression;
    }

    /// <summary><c>(x as T) != null</c>：返回那个 as，<paramref name="positive"/> 说条件成立时是不是判型成立。</summary>
    private static SemanticExpression.Unary? Test(SemanticExpression condition, out bool positive)
    {
        positive = condition is SemanticExpression.Binary { Operator: "!=" };
        return condition is SemanticExpression.Binary { Operator: "==" or "!=", Left: SemanticExpression.Unary { Operator: "as" } cast, Right: var right } && IsNull(right)
            ? cast
            : null;
    }

    private static SemanticExpression? NullTest(SemanticExpression condition, out bool nonNull)
    {
        nonNull = condition is SemanticExpression.Binary { Operator: "!=" };
        return condition is SemanticExpression.Binary { Operator: "==" or "!=", Left: var left, Right: var right } && IsNull(right) ? left : null;
    }

    private static bool IsNull(SemanticExpression expression) =>
        expression is SemanticExpression.Constant constant
        && (constant.Value is null || SemanticConstants.TryInt64(expression, out var bits) && bits == 0);

    /// <summary><c>if (x != null) y = x as T; else y = null;</c>。</summary>
    private static StructuredStatement.Block Guarded(StructuredStatement.Block block)
    {
        var changed = false;
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            var rewritten = Nested(statement);
            if (rewritten is StructuredStatement.If { Then.Statements: [StructuredStatement.Semantic { Statement: SemanticStatement.Assign first }], Else.Statements: [StructuredStatement.Semantic { Statement: SemanticStatement.Assign second }] } conditional
                && NullTest(conditional.Condition, out var nonNull) is { } tested
                && (nonNull ? (first, second) : (second, first)) is var (taken, other)
                && taken.Value is SemanticExpression.Unary { Operator: "as", Operand: var inner }
                && StructuralEquality.Equal(inner, tested)
                && IsNull(other.Value)
                && taken.Target is SemanticExpression.Local target
                && other.Target is SemanticExpression.Local { Id: var id }
                && id == target.Id)
            {
                rewritten = new StructuredStatement.Semantic(taken, conditional.Evidence);
            }

            changed |= !ReferenceEquals(rewritten, statement);
            output.Add(rewritten);
        }

        return changed ? block with { Statements = [.. output] } : block;
    }

    private static StructuredStatement Nested(StructuredStatement statement) =>
        StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => Guarded(child));

    private static IEnumerable<SemanticStatement.Assign> Assignments(StructuredStatement statement)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign }:
                return [assign];
            case StructuredStatement.Block block:
                return block.Statements.SelectMany(Assignments);
            case StructuredStatement.For loop:
                return [loop.Initializer, loop.Iterator, .. Assignments(loop.Body)];
            default:
                var children = new List<StructuredStatement>();
                StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) =>
                {
                    children.Add(child);
                    return child;
                });
                return children.SelectMany(Assignments);
        }
    }

    /// <summary>每个赋值都是同一个类型的 as（或 null）、至少有一个 as、声明得更宽的局部。</summary>
    private static Dictionary<int, TypeConstraint> Candidates(StructuredStatement.Block body)
    {
        var types = new Dictionary<int, TypeConstraint>();
        var rejected = new HashSet<int>();
        foreach (var assign in Assignments(body))
        {
            if (assign.Target is not SemanticExpression.Local target)
            {
                continue;
            }

            if (assign.Value is SemanticExpression.Unary { Operator: "as", Type: TypeConstraint.ManagedReference cast })
            {
                if (types.TryGetValue(target.Id, out var earlier) && earlier != cast)
                {
                    rejected.Add(target.Id);
                }

                types[target.Id] = cast;
            }
            else if (!IsNull(assign.Value))
            {
                rejected.Add(target.Id);
            }
        }

        foreach (var id in rejected)
        {
            types.Remove(id);
        }

        var wider = new HashSet<int>(StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.Local>()
            .Where(local => local.Type is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } })
            .Select(local => local.Id));
        return types.Where(pair => wider.Contains(pair.Key)).ToDictionary(pair => pair.Key, pair => pair.Value);
    }
}
