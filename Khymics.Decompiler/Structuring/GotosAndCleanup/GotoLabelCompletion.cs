using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 归约按访问顺序决定哪些块发标签：一个块走过之后才有人 <c>goto</c> 到它，标签就没发。这样的体原来整份被当成「作用域外的 goto」拒掉，
/// 目标块的语句其实都在，只缺一个标签。归约结束时统一补：找到目标块第一条载荷（或它收尾的条件）在树里的位置，前面放上标签。
/// 块被抄成了几份（位置不唯一）或者找不到时不补，照旧按缺标签拒绝。
/// </summary>
internal static class GotoLabelCompletion
{
    public static StructuredStatement.Block Apply(StructuredStatement.Block body, ControlFlowGraph graph)
    {
        var gotos = new Dictionary<string, int>();
        StructuredLabels.CountGotos(body, gotos);
        var labels = new List<string>();
        StructuredLabels.CollectLabels(body, labels);
        var defined = labels.ToHashSet(StringComparer.Ordinal);
        var result = body;
        foreach (var target in gotos.Keys.Where(name => !defined.Contains(name)).Order(StringComparer.Ordinal))
        {
            if (!target.StartsWith('B')
                || !int.TryParse(target.AsSpan(1), out var id)
                || !graph.Nodes.TryGetValue(id, out var node)
                || Anchor(node) is not { } anchor)
            {
                continue;
            }

            var found = 0;
            var labeled = Insert(result, anchor, new StructuredStatement.Label(target, StructuredStatementFactory.NodeEvidence(node)), ref found);
            if (found == 1)
            {
                result = labeled;
            }
        }

        return result;
    }

    /// <summary>目标块在树里能认出来的第一样东西：第一条载荷语句，没有载荷时是它收尾的条件。</summary>
    private static object? Anchor(ControlFlowNode node) =>
        StructuredStatementFactory.Payload(node).FirstOrDefault() is StructuredStatement.Semantic { Statement: var statement }
            ? statement
            : StructuredStatementFactory.Terminator(node.Block) is SemanticStatement.ConditionalBranch branch
                ? branch.Condition
                : null;

    private static StructuredStatement.Block Insert(
        StructuredStatement.Block block,
        object anchor,
        StructuredStatement.Label label,
        ref int found)
    {
        var statements = ImmutableArray.CreateBuilder<StructuredStatement>(block.Statements.Length);
        var changed = false;
        foreach (var statement in block.Statements)
        {
            if (Starts(statement, anchor))
            {
                found++;
                statements.Add(label);
                changed = true;
            }

            var count = found;
            var visited = StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) =>
            {
                var inner = count;
                var rewritten = Insert(child, anchor, label, ref inner);
                count = inner;
                return rewritten;
            });
            found = count;
            changed |= !ReferenceEquals(visited, statement);
            statements.Add(visited);
        }

        return changed ? block with { Statements = statements.ToImmutable() } : block;
    }

    private static bool Starts(StructuredStatement statement, object anchor) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: var semantic } => ReferenceEquals(semantic, anchor),
            StructuredStatement.If { Condition: var condition } => ReferenceEquals(condition, anchor),
            _ => false
        };
}
