using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 只剩一句 <c>goto</c> 的块（φ 拷贝折掉、并掉之后留下的边块）在归约之前连上：它们什么也不做，却让两条其实汇到同一处的路看起来去了不同的块。
/// try 之后的续流隔着一个这样的块时，catch 臂认不出自己汇回的就是续流，整段后文被收进 catch，方法因此整份退回显式控制流
/// （g4 ConfMgr.ParseJson：<c>try { x = Parse(s); } catch { x = null; }</c> 之后 1700 行全是标志位）。
/// 不碰入口块、落地点（异常边指向它）和跳转表的目标：那几种块号别处还记着。
/// </summary>
internal static class ForwardingBlockElimination
{
    public static SemanticMethod Apply(SemanticMethod method, ControlFlowGraph graph)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(graph);
        var pinned = PinnedBlocks(method, graph);
        var forwards = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements is [SemanticStatement.Branch branch]
                && branch.TargetBlock != block.Id
                && block.ExceptionSuccessors.IsDefaultOrEmpty
                && !pinned.Contains(block.Id))
            {
                forwards[block.Id] = branch.TargetBlock;
            }
        }

        return forwards.Count == 0 ? method : Redirect(method, forwards);
    }

    /// <summary>块号别处还记着的块：入口、落地点（异常边指向它）、跳转表和间接跳转的目标。</summary>
    internal static HashSet<int> PinnedBlocks(SemanticMethod method, ControlFlowGraph graph)
    {
        var pinned = new HashSet<int> { method.EntryBlockId };
        foreach (var block in method.Blocks)
        {
            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                pinned.UnionWith(block.ExceptionSuccessors);
            }

            if (block.Statements.LastOrDefault() is SemanticStatement.IndirectBranch)
            {
                pinned.UnionWith(graph.Nodes.GetValueOrDefault(block.Id)?.Successors.Select(edge => edge.Target) ?? []);
            }
        }

        foreach (var node in graph.Nodes.Values)
        {
            if (node.Switch is { } selection)
            {
                pinned.Add(selection.DefaultBlock);
                pinned.UnionWith(selection.Cases.Select(item => item.TargetBlock));
            }
        }

        return pinned;
    }

    /// <summary>去掉 <paramref name="forwards"/> 里的块，指向它们的跳转改成指向对应的块（可以连着转）。</summary>
    internal static SemanticMethod Redirect(SemanticMethod method, IReadOnlyDictionary<int, int> forwards)
    {
        var safeForwards = new Dictionary<int, int>(forwards);
        var visited = new HashSet<int>();
        foreach (var start in forwards.Keys.Order())
        {
            if (visited.Contains(start) || !safeForwards.ContainsKey(start))
            {
                continue;
            }

            var path = new List<int>();
            var onPath = new Dictionary<int, int>();
            var current = start;
            while (safeForwards.TryGetValue(current, out var next))
            {
                if (onPath.TryGetValue(current, out var cycleStart))
                {
                    var anchor = path.Skip(cycleStart).Min();
                    safeForwards.Remove(anchor);
                    break;
                }

                if (!visited.Add(current))
                {
                    break;
                }

                onPath[current] = path.Count;
                path.Add(current);
                current = next;
            }
        }

        if (safeForwards.Count == 0)
        {
            return method;
        }

        int Resolve(int target)
        {
            var seen = new HashSet<int>();
            while (safeForwards.TryGetValue(target, out var next) && seen.Add(target))
            {
                target = next;
            }

            return target;
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        result.CopyMetadataFrom(method);
        foreach (var block in method.Blocks)
        {
            if (safeForwards.ContainsKey(block.Id))
            {
                continue;
            }

            var statements = block.Statements;
            if (statements.LastOrDefault() is { } last)
            {
                SemanticStatement? rewritten = last switch
                {
                    SemanticStatement.Branch branch when Resolve(branch.TargetBlock) != branch.TargetBlock =>
                        branch with { TargetBlock = Resolve(branch.TargetBlock) },
                    SemanticStatement.ConditionalBranch conditional
                        when Resolve(conditional.TrueBlock) != conditional.TrueBlock || Resolve(conditional.FalseBlock) != conditional.FalseBlock =>
                        conditional with { TrueBlock = Resolve(conditional.TrueBlock), FalseBlock = Resolve(conditional.FalseBlock) },
                    _ => null
                };
                if (rewritten is not null)
                {
                    statements = statements.SetItem(statements.Length - 1, rewritten);
                }
            }

            result.AddBlock(ReferenceEquals(statements, block.Statements) || statements == block.Statements
                ? block
                : new SemanticBlock(block.Id, statements, block.ExceptionSuccessors));
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return result;
    }
}
