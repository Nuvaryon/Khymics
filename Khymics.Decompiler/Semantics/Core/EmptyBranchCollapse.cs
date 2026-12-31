using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 只含一条 <c>goto</c> 的空块是 lowering / 搜索钻石留下的跳板。
/// 直线方法（<c>PopLast</c>、<c>SerializableClone</c>）若带着二三十个空块
/// 进结构化，会被收成 Dispatcher。把跳转压到真正有语句的块上，
/// 和 Unity / metadata 版本无关。
/// </summary>
public static class EmptyBranchCollapse
{
    public static SemanticMethod Apply(SemanticMethod method, JumpTableRegistry? jumpTables = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        jumpTables ??= SemanticReachability.CurrentRegistry;
        if (!SemanticJumpTables.TryCollect(method, jumpTables, out var addresses, out _))
            return method;

        var empty = new Dictionary<int, int>();
        var sameTarget = false;
        Dictionary<int, SemanticExpression>? definitions = null;
        foreach (var block in method.Blocks)
        {
            if (IsEmptyBranch(block, out var target) && target != block.Id && !method.LandingPads.ContainsKey(block.Id))
                empty[block.Id] = target;
            else if (block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch split
                && split.TrueBlock == split.FalseBlock
                && ConditionEvaluation.CanDiscard(split.Condition, definitions ??= SemanticDefinitions.Collect(method)))
                sameTarget = true;
        }

        if (empty.Count == 0 && !sameTarget) return method;
        var compressed = Compress(empty);
        jumpTables?.RemapBlocks(compressed, addresses);

        var entry = compressed.GetValueOrDefault(method.EntryBlockId, method.EntryBlockId);
        var result = new SemanticMethod(
            method.Method,
            method.IsStatic,
            method.ReturnType,
            method.Parameters)
        {
            EntryBlockId = entry
        };
        foreach (var block in method.Blocks)
        {
            if (compressed.ContainsKey(block.Id))
            {
                continue;
            }

            result.AddBlock(Remap(block, compressed, ref definitions, method));
        }

        result.CopyMetadataFrom(method, copyDiagnostics: true);
        return result;
    }

    private static SemanticBlock Remap(
        SemanticBlock block,
        IReadOnlyDictionary<int, int> compressed,
        ref Dictionary<int, SemanticExpression>? definitions,
        SemanticMethod method)
    {
        var mapped = MapExceptionSuccessors(block.ExceptionSuccessors, compressed);
        var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
        var changed = false;
        foreach (var statement in block.Statements)
        {
            var next = statement switch
            {
                SemanticStatement.Branch branch
                    when compressed.TryGetValue(branch.TargetBlock, out var target)
                        && target != branch.TargetBlock =>
                    branch with { TargetBlock = target },
                SemanticStatement.ConditionalBranch branch =>
                    MapConditional(branch, compressed, ref definitions, method),
                _ => statement
            };
            changed |= !ReferenceEquals(next, statement);
            statements.Add(next);
        }

        changed |= !mapped.SequenceEqual(
            block.ExceptionSuccessors.IsDefault ? ImmutableArray<int>.Empty : block.ExceptionSuccessors);
        return changed
            ? new SemanticBlock(block.Id, statements.ToImmutable(), mapped)
            : block;
    }

    private static SemanticStatement MapConditional(
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, int> compressed,
        ref Dictionary<int, SemanticExpression>? definitions,
        SemanticMethod method)
    {
        var trueBlock = compressed.GetValueOrDefault(branch.TrueBlock, branch.TrueBlock);
        var falseBlock = compressed.GetValueOrDefault(branch.FalseBlock, branch.FalseBlock);
        if (trueBlock == falseBlock
            && ConditionEvaluation.CanDiscard(branch.Condition, definitions ??= SemanticDefinitions.Collect(method)))
        {
            return new SemanticStatement.Branch(trueBlock, branch.Evidence);
        }

        return trueBlock == branch.TrueBlock && falseBlock == branch.FalseBlock
            ? branch
            : branch with { TrueBlock = trueBlock, FalseBlock = falseBlock };
    }

    private static ImmutableArray<int> MapExceptionSuccessors(
        ImmutableArray<int> successors,
        IReadOnlyDictionary<int, int> compressed)
    {
        if (successors.IsDefaultOrEmpty)
        {
            return successors;
        }

        var builder = ImmutableArray.CreateBuilder<int>(successors.Length);
        var changed = false;
        foreach (var successor in successors)
        {
            var mapped = compressed.GetValueOrDefault(successor, successor);
            changed |= mapped != successor;
            builder.Add(mapped);
        }

        return changed ? builder.ToImmutable() : successors;
    }

    private static bool IsEmptyBranch(SemanticBlock block, out int target)
    {
        target = -1;
        if (!block.ExceptionSuccessors.IsDefaultOrEmpty
            || block.Statements.Length != 1
            || block.Statements[0] is not SemanticStatement.Branch branch)
        {
            return false;
        }

        target = branch.TargetBlock;
        return true;
    }

    private static Dictionary<int, int> Compress(Dictionary<int, int> empty)
    {
        var resolved = new Dictionary<int, int>(empty.Count);
        var path = new List<int>();
        var index = new Dictionary<int, int>();
        foreach (var start in empty.Keys)
        {
            if (resolved.ContainsKey(start)) continue;
            path.Clear();
            index.Clear();
            var current = start;
            while (empty.TryGetValue(current, out var next))
            {
                if (resolved.TryGetValue(current, out var known))
                {
                    current = known;
                    break;
                }
                if (!index.TryAdd(current, path.Count))
                {
                    // Select only from the cycle, never from the inbound chain.
                    for (int i = index[current]; i < path.Count; i++) current = Math.Min(current, path[i]);
                    break;
                }
                path.Add(current);
                current = next;
            }
            foreach (var id in path) resolved[id] = current;
        }
        foreach (var id in empty.Keys)
            if (resolved[id] == id) resolved.Remove(id);
        return resolved;
    }

    /// <summary>
    /// 两条边只经空块（只有一条 goto）就汇到同一个块的条件分支，改成直接跳过去。
    /// 穿过的空块上的异常后继必须包含在分支块或汇合块的异常后继里，避免缩短 try 区间边界。
    /// </summary>
    public static (SemanticMethod Method, int Folded) FoldTrivialBranches(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                || !ConditionEvaluation.CanDiscard(branch.Condition))
            {
                continue;
            }

            var handlers = new HashSet<int>();
            var left = FollowEmpty(branch.TrueBlock, blocks, handlers, method);
            var right = FollowEmpty(branch.FalseBlock, blocks, handlers, method);
            if (left != right
                || !handlers.IsSubsetOf(block.ExceptionSuccessors.Concat(blocks.TryGetValue(left, out var join) ? join.ExceptionSuccessors : [])))
            {
                continue;
            }

            rewritten[block.Id] = block with
            {
                Statements = block.Statements.SetItem(block.Statements.Length - 1, new SemanticStatement.Branch(left, branch.Evidence))
            };
        }

        return rewritten.Count == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), rewritten.Count);
    }

    private static int FollowEmpty(int start, IReadOnlyDictionary<int, SemanticBlock> blocks, HashSet<int> handlers, SemanticMethod method)
    {
        var current = start;
        var visited = new HashSet<int>();
        while (!method.LandingPads.ContainsKey(current) && visited.Add(current))
        {
            if (!blocks.TryGetValue(current, out var block)
                || block.Statements is not [SemanticStatement.Branch next])
            {
                return current;
            }

            handlers.UnionWith(block.ExceptionSuccessors);
            current = next.TargetBlock;
        }

        return current;
    }
}
