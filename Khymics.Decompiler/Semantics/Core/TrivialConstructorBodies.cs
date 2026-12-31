using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 平凡构造器的体：除了不带值的 return，只有「第 k 个形参写进 this 的一个字段」，每个形参、每个字段各一次
/// （<c>Vector3(float x, float y, float z) { this.x = x; this.y = y; this.z = z; }</c>）。
/// 窄字段写进 W 寄存器时的宽度转换不算计算。与 <see cref="InlinedAccessorBodies"/> 同样只看可达块、略过 ABI 占位。
/// </summary>
public static class TrivialConstructorBodies
{
    /// <summary>按形参位置给出写进的字段名；体里有别的语句、某个形参没写或写了两次时返回 null。</summary>
    public static ImmutableArray<string>? Fields(SemanticMethod body, int arity)
    {
        ArgumentNullException.ThrowIfNull(body);
        if (body.IsStatic || arity <= 0)
        {
            return null;
        }

        var fields = new string?[arity];
        // 构造体里把别的字段写成零 / 默认值（`UniTask<T>(source, token)` 的 `this.result = default(T)`）：调用方清零之后按字段写也是从全零开始，
        // 这一写对结果没有影响；只要它不是哪个形参写的那个字段。
        var zeroed = new HashSet<string>(StringComparer.Ordinal);
        var reachable = SemanticReachability.StatementReachable(body);
        foreach (var statement in body.Blocks
            .Where(block => reachable.Contains(block.Id))
            .SelectMany(block => block.Statements)
            .Where(statement => statement is not SemanticStatement.Branch && !SemanticAbi.IsPlaceholderStatement(statement)))
        {
            switch (statement)
            {
                case SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: < 0 } } field,
                    Value: var value
                }
                    when Peel(value) is SemanticExpression.Parameter { Index: var index }
                        && index >= 0
                        && index < arity
                        && fields[index] is null
                        && !fields.Contains(field.Key.Name):
                    fields[index] = field.Key.Name;
                    continue;
                case SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: < 0 } } cleared,
                    Value: var zero
                }
                    when IsZeroValue(zero):
                    zeroed.Add(cleared.Key.Name);
                    continue;
                case SemanticStatement.Return { Value: null }:
                    continue;
                default:
                    return null;
            }
        }

        return fields.All(name => name is not null) && !fields.Any(name => zeroed.Contains(name!)) ? [.. fields.Select(name => name!)] : null;
    }

    private static bool IsZeroValue(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 }
        || SemanticConstants.TryInt64(Peel(value), out var bits) && bits == 0
        || Peel(value) is SemanticExpression.Constant { Value: null or false or 0f or 0d };

    private static SemanticExpression Peel(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary { Operator: "truncate" or "zero_extend" or "sign_extend" or "cast" } unary)
        {
            expression = unary.Operand;
        }

        return expression;
    }
}
