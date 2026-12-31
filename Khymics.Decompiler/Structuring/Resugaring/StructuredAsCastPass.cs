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
            && operand.Type is TypeConstraint.ManagedReference
            && IsSideEffectFree(operand.Operand)
            && (positive ? (first, second) : (second, first)) is var (taken, other)
            && IsNull(other)
            && taken is not SemanticExpression.Unary { Operator: "as" }
            && StructuralEquality.Equal(operand.Operand, taken))
        {
            return operand;
        }

        // x 不为空才做 as：x != null ? (x as T) : null。
        if (NullTest(condition, out var nonNull) is { } tested
            && IsSideEffectFree(tested)
            && (nonNull ? (first, second) : (second, first)) is var (cast, none)
            && IsNull(none)
            && cast is SemanticExpression.Unary { Operator: "as", Operand: var inner, Type: TypeConstraint.ManagedReference }
            && StructuralEquality.Equal(inner, tested))
        {
            return cast;
        }

        return expression;
    }

    private static bool IsSideEffectFree(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(node => node is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant);

    /// <summary><c>(x as T) != null</c> 或 <c>null != (x as T)</c>：返回那个 as，<paramref name="positive"/> 说条件成立时是不是判型成立。</summary>
    private static SemanticExpression.Unary? Test(SemanticExpression condition, out bool positive)
    {
        positive = condition is SemanticExpression.Binary { Operator: "!=" };
        if (condition is not SemanticExpression.Binary { Operator: "==" or "!=", Left: var left, Right: var right })
        {
            return null;
        }

        if (left is SemanticExpression.Unary { Operator: "as" } leftCast && IsNull(right))
        {
            return leftCast;
        }

        return right is SemanticExpression.Unary { Operator: "as" } rightCast && IsNull(left)
            ? rightCast
            : null;
    }

    private static SemanticExpression? NullTest(SemanticExpression condition, out bool nonNull)
    {
        nonNull = condition is SemanticExpression.Binary { Operator: "!=" };
        if (condition is not SemanticExpression.Binary { Operator: "==" or "!=", Left: var left, Right: var right })
        {
            return null;
        }

        if (IsNull(right))
        {
            return left;
        }

        return IsNull(left) ? right : null;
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
                && IsSideEffectFree(tested)
                && (nonNull ? (first, second) : (second, first)) is var (taken, other)
                && taken.Value is SemanticExpression.Unary { Operator: "as", Operand: var inner, Type: TypeConstraint.ManagedReference }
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
                return [
                    loop.Initializer,
                    .. loop.ExtraInitializers.IsDefaultOrEmpty ? [] : loop.ExtraInitializers,
                    loop.Iterator,
                    .. loop.ExtraIterators.IsDefaultOrEmpty ? [] : loop.ExtraIterators,
                    .. Assignments(loop.Body)
                ];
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
        var aliasedParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(body, AliasPinOptions.ForStructuringAliasPinning, rejected, aliasedParams, excludeLambdaOwnParams: false);
        foreach (var lambda in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Lambda>())
        {
            foreach (var local in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
            {
                rejected.Add(local.Id);
            }
        }

        CollectBoundRejects(body, rejected);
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

        var wider = new HashSet<int>();
        var nonObject = new HashSet<int>();
        foreach (var local in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Local>())
        {
            if (local.Type is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } })
            {
                wider.Add(local.Id);
            }
            else if (local.Type is not TypeConstraint.Unknown)
            {
                nonObject.Add(local.Id);
            }
        }

        wider.ExceptWith(nonObject);
        return types.Where(pair => wider.Contains(pair.Key)).ToDictionary(pair => pair.Key, pair => pair.Value);
    }

    private static void CollectBoundRejects(StructuredStatement statement, HashSet<int> rejected)
    {
        switch (statement)
        {
            case StructuredStatement.Block block:
                foreach (var item in block.Statements)
                {
                    CollectBoundRejects(item, rejected);
                }

                return;
            case StructuredStatement.ForEach loop when loop.Item is not null:
                rejected.Add(loop.Item.Id);
                break;
            case StructuredStatement.Using scope:
                rejected.Add(scope.Resource.Id);
                break;
            case StructuredStatement.Try guarded:
                if (guarded.Exception is not null)
                {
                    rejected.Add(guarded.Exception.Id);
                }

                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        if (clause.Exception is not null)
                        {
                            rejected.Add(clause.Exception.Id);
                        }
                    }
                }

                break;
        }

        foreach (var child in StructuredBlocks.Children(statement))
        {
            CollectBoundRejects(child, rejected);
        }
    }
}
