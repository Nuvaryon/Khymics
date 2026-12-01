using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 循环不变量外提、LSR 改写上界之后留下的长度局部：<c>int last = arr.Length - 1; for (i = 0; i &lt; last + 1; i++) { … if (i &lt; last) … }</c>，
/// 源码是 <c>i &lt; arr.Length</c>、<c>i &lt; arr.Length - 1</c>。数组引用不变长度就不变，读它不写东西。有一处读正好抵消了偏移（<c>last + 1</c>）才算：
/// 那是 LSR 留下的证据，源码里写的 <c>int last = arr.Length - 1;</c> 不会再加回去。局部的读都写回 <c>arr.Length - 1</c>，偏移由后面的常数合并收掉。
/// </summary>
public sealed class StructuredArrayLengthLocalPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var census = StructuredComponentwiseVectorPass.Count(body);
        var result = body;
        foreach (var (id, value) in census.Values)
        {
            if (census.Writes.GetValueOrDefault(id) != 1
                || LengthWithOffset(value) is not var (length, offset)
                || !Stable(((SemanticExpression.Field)length).Receiver!, census)
                || !StructuredExpressionWalk.All(body).Any(node => Cancels(node, id, offset)))
            {
                continue;
            }

            result = StructuredExpressionMap.Map(
                Without(result, id),
                expression => expression is SemanticExpression.Local read && read.Id == id ? value : expression);
        }

        return result;
    }

    private static (SemanticExpression Length, long Offset)? LengthWithOffset(SemanticExpression value)
    {
        if (value is SemanticExpression.Binary { Operator: "+" or "-", Left: SemanticExpression.Field { Key.Name: "Length", IsStatic: false, Receiver: { } receiver } length, Right: var amount } sum
            && ManagedArrayType.IsArray(receiver.Type)
            && SemanticConstants.TryInt64(amount, out var constant)
            && constant != 0)
        {
            return (length, sum.Operator == "+" ? constant : -constant);
        }

        return null;
    }

    private static bool Stable(SemanticExpression receiver, StructuredComponentwiseVectorPass.Census census) =>
        receiver switch
        {
            SemanticExpression.Local local => census.Writes.GetValueOrDefault(local.Id) <= 1 && census.ReadsFollowDefinition(local.Id),
            SemanticExpression.Parameter parameter => !census.Parameters.Contains(parameter.Index),
            _ => false
        };

    private static bool Cancels(SemanticExpression node, int id, long offset) =>
        node is SemanticExpression.Binary { Operator: "+" or "-", Left: SemanticExpression.Local read, Right: var amount } sum
        && read.Id == id
        && SemanticConstants.TryInt64(amount, out var constant)
        && (sum.Operator == "+" ? constant : -constant) == -offset;

    private static StructuredStatement.Block Without(StructuredStatement.Block block, int id) =>
        block with
        {
            Statements =
            [
                .. block.Statements
                    .Where(statement => !(statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target } } && target.Id == id))
                    .Select(statement => StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => Without(child, id)))
            ]
        };
}
