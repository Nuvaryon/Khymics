using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 一块里某句不能正常落到下一句（<see cref="StructuredContinuation.CanCompleteNormally"/>：return / throw / break / continue / goto，
/// 两臂都离开的 if，每一臂都离开且有 default 的 switch……）之后的语句执行不到，删掉，直到下一个标签（goto 可能从那里进来）。
/// 各臂折出了自己的 return、或汇合尾巴抄进各臂之后，原来那份尾巴还留在后面：actor-controller JSONNode.Deserialize 的 switch
/// 每个 case 都 return / throw，后面剩一句 <c>return x19</c>，局部的定义已经折进各臂的 <c>new JSONData(…)</c>，发射成「未定义局部值」。
/// 判据只用 C# 规范的「终点可达」（拿不准时 CanCompleteNormally 说能，这里就不删）；里面带标签的语句一律留着。
/// </summary>
public sealed class StructuredUnreachableTailPass : IControlFlowRewrite
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return Block(body);
    }

    private static StructuredStatement.Block Block(StructuredStatement.Block block)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        var changed = false;
        var unreachable = false;
        foreach (var statement in block.Statements)
        {
            if (unreachable)
            {
                if (!HasLabel(statement))
                {
                    changed = true;
                    continue;
                }

                unreachable = false;
            }

            var next = StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => Block(child));
            changed |= !ReferenceEquals(next, statement);
            output.Add(next);
            unreachable = !StructuredContinuation.CanCompleteNormally(next);
        }

        return changed ? StructuredStatementFactory.Block(output) : block;
    }

    /// <summary>这一句里（含嵌套的块）有没有标签。</summary>
    private static bool HasLabel(StructuredStatement statement)
    {
        if (statement is StructuredStatement.Label)
        {
            return true;
        }

        var found = false;
        StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) =>
        {
            found |= child.Statements.Any(HasLabel);
            return child;
        });
        return found;
    }
}
