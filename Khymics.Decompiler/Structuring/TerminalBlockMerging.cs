using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 语句一模一样、都以 return / throw 收尾的块并成一块。clang 的尾复制把一条出口抄到各条路上（<c>Dispose(); return x;</c> 之后那句 <c>return x;</c>、循环走完和入口守卫各一句 <c>return r;</c>），
/// 块图上就成了几个互不相干的死胡同：两条其实汇到一处的路没有公共后支配点，归约把它们当成多个出口，try 收不成、循环的续流选错。
/// 并回去之后归约看到的是真正的控制流，写源码时要不要把这句 return 抄回各处由后面按形状决定（共享出口的抄写规则不变）。
/// 跳转表目标、入口的块号别处还记着，不能去掉；它们可以留下来当被并的那一块。
/// </summary>
internal static class TerminalBlockMerging
{
    public static SemanticMethod Apply(SemanticMethod method, ControlFlowGraph graph)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(graph);
        var pinned = ForwardingBlockElimination.PinnedBlocks(method, graph);
        // 落地点不并：正常路接进落地点，它就不再只是处理器，try 收不回来（两句一样的 throw 并到 catch 上）。
        var landingPads = method.Blocks.SelectMany(block => block.ExceptionSuccessors.IsDefaultOrEmpty ? [] : block.ExceptionSuccessors).ToHashSet();
        var groups = new Dictionary<string, List<SemanticBlock>>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is SemanticStatement.Return or SemanticStatement.Throw
                && !landingPads.Contains(block.Id))
            {
                var key = StructuredDump.Key(StructuredStatementFactory.Block(
                    block.Statements.Select(statement => (StructuredStatement)new StructuredStatement.Semantic(statement, statement.Evidence))));
                if (!groups.TryGetValue(key, out var group))
                {
                    groups[key] = group = [];
                }

                group.Add(block);
            }
        }

        var merged = new Dictionary<int, int>();
        foreach (var group in groups.Values.Where(item => item.Count > 1))
        {
            var remaining = group.OrderBy(block => pinned.Contains(block.Id) ? 0 : 1).ThenBy(block => block.Id).ToList();
            while (remaining.Count > 1)
            {
                var kept = remaining[0];
                remaining.RemoveAt(0);
                foreach (var other in remaining.ToArray())
                {
                    if (!pinned.Contains(other.Id) && SameBlock(kept, other))
                    {
                        merged[other.Id] = kept.Id;
                        remaining.Remove(other);
                    }
                }
            }
        }

        return merged.Count == 0 ? method : ForwardingBlockElimination.Redirect(method, merged);
    }

    private static bool SameBlock(SemanticBlock left, SemanticBlock right) =>
        left.Statements.Length == right.Statements.Length
        && (left.ExceptionSuccessors.IsDefaultOrEmpty ? [] : left.ExceptionSuccessors).ToHashSet()
            .SetEquals(right.ExceptionSuccessors.IsDefaultOrEmpty ? [] : right.ExceptionSuccessors)
        && left.Statements.Zip(right.Statements, StructuralEquality.Equal).All(same => same);
}
