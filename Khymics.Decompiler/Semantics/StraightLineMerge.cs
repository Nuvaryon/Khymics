using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 把「A 只落到 B、B 只有 A 一个前驱」的两块合成一块。
/// 空 <c>goto</c> 收掉之后，<c>PopLast</c> / <c>SerializableClone</c> 这类
/// 直线方法还剩 <c>assign; goto next</c>；不合成，结构化会当成 Dispatcher。
/// 回边、异常边、多前驱都不碰。跳转表的 case / default 目标另有一条看不见的入边（表在
/// <see cref="Disassembly.JumpTableRegistry"/> 里，不在语句里）：它们不并进前驱，否则表指向一块已经没了的块，
/// 整个 switch 退回「间接分支未解析」。
/// </summary>
public static class StraightLineMerge
{
    public static SemanticMethod Apply(SemanticMethod method, Disassembly.JumpTableRegistry? jumpTables = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (method.Blocks.Any(HasExceptionEdges))
        {
            return method;
        }

        var pinned = JumpTableTargets(method, jumpTables);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var changed = true;
        while (changed)
        {
            changed = false;
            var predecessors = Predecessors(blocks);
            foreach (var block in blocks.Values.OrderBy(item => item.Id).ToArray())
            {
                if (!TrySuccessor(block, out var nextId)
                    || nextId == block.Id
                    || !blocks.TryGetValue(nextId, out var next)
                    || next.Id == method.EntryBlockId
                    || pinned.Contains(next.Id)
                    || !predecessors.TryGetValue(next.Id, out var sources)
                    || sources.Count != 1
                    || sources[0] != block.Id
                    || HasExceptionEdges(block)
                    || HasExceptionEdges(next))
                {
                    continue;
                }

                var statements = ImmutableArray.CreateBuilder<SemanticStatement>(
                    block.Statements.Length + next.Statements.Length - 1);
                for (var index = 0; index < block.Statements.Length - 1; index++)
                {
                    statements.Add(block.Statements[index]);
                }

                statements.AddRange(next.Statements);
                blocks[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    next.ExceptionSuccessors);
                blocks.Remove(next.Id);
                changed = true;
                break;
            }
        }

        if (blocks.Count == method.Blocks.Count)
        {
            return method;
        }

        var result = new SemanticMethod(
            method.Method,
            method.IsStatic,
            method.ReturnType,
            method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            if (blocks.TryGetValue(block.Id, out var kept))
            {
                result.AddBlock(kept);
            }
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return result;
    }

    private static bool TrySuccessor(SemanticBlock block, out int target)
    {
        target = -1;
        if (block.Statements.IsDefaultOrEmpty
            || block.Statements[^1] is not SemanticStatement.Branch branch)
        {
            return false;
        }

        target = branch.TargetBlock;
        return true;
    }

    /// <summary>方法里各间接分支（按证据里的分支地址）在跳转表登记的 case / default 目标块。</summary>
    private static HashSet<int> JumpTableTargets(SemanticMethod method, Disassembly.JumpTableRegistry? jumpTables)
    {
        var targets = new HashSet<int>();
        foreach (var indirect in method.Blocks.SelectMany(block => block.Statements).OfType<SemanticStatement.IndirectBranch>())
        {
            if (jumpTables is null)
            {
                // 不知道表在哪：所有块都可能是 case 目标，一块都不并。
                return method.Blocks.Select(block => block.Id).ToHashSet();
            }

            foreach (var address in indirect.Evidence.Items.Select(item => item.AddressStart).OfType<ulong>())
            {
                if (jumpTables.TryGet(address, out var table))
                {
                    targets.UnionWith(table.Cases.Select(item => item.Target.Id));
                    targets.Add(table.Default.Id);
                }
            }
        }

        return targets;
    }

    private static bool HasExceptionEdges(SemanticBlock block) =>
        !block.ExceptionSuccessors.IsDefaultOrEmpty
        || block.Statements.Any(statement => statement is SemanticStatement.Throw);

    private static Dictionary<int, List<int>> Predecessors(
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var incoming = new Dictionary<int, List<int>>();
        foreach (var block in blocks.Values)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (!incoming.TryGetValue(successor, out var list))
                {
                    list = [];
                    incoming[successor] = list;
                }

                list.Add(block.Id);
            }
        }

        return incoming;
    }
}
