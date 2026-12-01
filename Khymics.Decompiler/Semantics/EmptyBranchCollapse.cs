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
    /// <summary>方法自己的 <c>br</c>（间接分支语句证据上的指令地址）。</summary>
    private static HashSet<ulong> OwnBranchAddresses(SemanticMethod method)
    {
        var addresses = new HashSet<ulong>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is not SemanticStatement.IndirectBranch indirect)
                {
                    continue;
                }

                foreach (var item in indirect.Evidence.Items)
                {
                    if (item.AddressStart is { } address)
                    {
                        addresses.Add(address);
                    }
                }
            }
        }

        return addresses;
    }

    public static SemanticMethod Apply(SemanticMethod method, JumpTableRegistry? jumpTables = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var empty = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            if (IsEmptyBranch(block, out var target) && target != block.Id)
            {
                empty[block.Id] = target;
            }
        }

        if (empty.Count == 0 && !method.Blocks.Any(block => block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch { TrueBlock: var t, FalseBlock: var f } && t == f))
        {
            return method;
        }

        var compressed = new Dictionary<int, int>();
        foreach (var id in empty.Keys)
        {
            compressed[id] = Compress(id, empty);
        }

        jumpTables?.RemapBlocks(compressed, OwnBranchAddresses(method));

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
            if (empty.ContainsKey(block.Id))
            {
                continue;
            }

            result.AddBlock(Remap(block, compressed));
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return result.Blocks.Count == 0 ? method : result;
    }

    private static SemanticBlock Remap(
        SemanticBlock block,
        IReadOnlyDictionary<int, int> compressed)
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
                    MapConditional(branch, compressed),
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
        IReadOnlyDictionary<int, int> compressed)
    {
        var trueBlock = compressed.GetValueOrDefault(branch.TrueBlock, branch.TrueBlock);
        var falseBlock = compressed.GetValueOrDefault(branch.FalseBlock, branch.FalseBlock);
        // 两路落到同一块、条件又没有效果：这次分支什么也不决定，就是一次跳转。泛型共享方法的元数据初始化守卫
        // （`if (method->rgctx_data != 0) …` 另一臂只有被删掉的 metadata_init）删完簿记之后就是这样（game_10 一组 Popup*.OnOpen<T>）。
        if (trueBlock == falseBlock && IsInert(branch.Condition))
        {
            return new SemanticStatement.Branch(trueBlock, branch.Evidence);
        }

        return trueBlock == branch.TrueBlock && falseBlock == branch.FalseBlock
            ? branch
            : branch with { TrueBlock = trueBlock, FalseBlock = falseBlock };
    }

    /// <summary>
    /// 求值没有效果、也不会出错的条件：常量、局部、形参的运算，以及从运行时结构上读（基址是本方法的 MethodInfo 或 metadata usage：
    /// 运行时自己的数据结构，指针恒有效）。读用户对象 / 数组的不算——那可能是一次判空。
    /// </summary>
    private static bool IsInert(SemanticExpression condition) =>
        SemanticExpressionWalk.All(condition).All(node => node switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter
                or SemanticExpression.Unary or SemanticExpression.Binary => true,
            SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo" } => true,
            SemanticExpression.RuntimeIntrinsic { Name: var name } when name.StartsWith("metadata.", StringComparison.Ordinal) => true,
            SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var address, ..] } =>
                address is SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo" }
                || address is SemanticExpression.RuntimeIntrinsic { Name: var baseName } && baseName.StartsWith("metadata.", StringComparison.Ordinal),
            _ => false
        });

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

    private static int Compress(int id, IReadOnlyDictionary<int, int> empty)
    {
        var seen = new HashSet<int>();
        var current = id;
        while (empty.TryGetValue(current, out var next) && seen.Add(current))
        {
            current = next;
        }

        return current;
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
                || EvaluationEffects.AnyObservable(branch.Condition))
            {
                continue;
            }

            var handlers = new HashSet<int>();
            var left = FollowEmpty(branch.TrueBlock, blocks, handlers);
            var right = FollowEmpty(branch.FalseBlock, blocks, handlers);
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

    private static int FollowEmpty(int start, IReadOnlyDictionary<int, SemanticBlock> blocks, HashSet<int> handlers)
    {
        var current = start;
        for (var hop = 0; hop < 16; hop++)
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
