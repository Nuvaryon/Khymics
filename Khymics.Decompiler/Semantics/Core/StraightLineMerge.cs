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

        jumpTables ??= SemanticReachability.CurrentRegistry;
        if (!SemanticJumpTables.TryCollect(method, jumpTables, out _, out var pinned)) return method;
        pinned.Add(method.EntryBlockId);
        pinned.UnionWith(method.LandingPads.Keys);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var incoming = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
            foreach (var id in SemanticReachability.StatementSuccessors(block))
                incoming[id] = incoming.GetValueOrDefault(id) + 1;

        // Eligible edges form disjoint chains. A cycle with no head is unreachable
        // from the entry and has no unique merge order.
        var next = new Dictionary<int, int>();
        var tails = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is SemanticStatement.Branch branch
                && branch.TargetBlock != block.Id && blocks.ContainsKey(branch.TargetBlock)
                && !pinned.Contains(branch.TargetBlock) && incoming.GetValueOrDefault(branch.TargetBlock) == 1)
            {
                next.Add(block.Id, branch.TargetBlock);
                tails.Add(branch.TargetBlock);
            }
        }
        foreach (var head in next.Keys)
        {
            if (tails.Contains(head)) continue;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var current = blocks[head];
            while (next.TryGetValue(current.Id, out var successor))
            {
                statements.AddRange(current.Statements, current.Statements.Length - 1);
                blocks.Remove(successor, out current!);
            }
            statements.AddRange(current.Statements);
            blocks[head] = blocks[head] with { Statements = statements.ToImmutable() };
        }
        if (blocks.Count == method.Blocks.Count) return method;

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

        result.CopyMetadataFrom(method, copyDiagnostics: true);
        return result;
    }

    private static bool HasExceptionEdges(SemanticBlock block) =>
        !block.ExceptionSuccessors.IsDefaultOrEmpty
        || block.Statements.Any(statement => statement is SemanticStatement.Throw);
}
