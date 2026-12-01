using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 局部此刻已经是这个常数，再赋一遍就去掉。φ 拷贝落到边上之后常有这种句子：<c>r = null; try { r = F(); } catch { r = null; …; throw; }</c>，
/// catch 里那句只是 φ 的影子（抛出时 F 还没返回，r 没变），它挡住了处理器和正常路上那份清理对齐（try/finally 认不出来）。
/// 前向数据流：每块入口局部确定是哪个常数（各来路取交）；赋值常数记下，别的赋值、按引用交出就忘掉。异常边按抛出块里每一句开始之前的状态取交。
/// </summary>
internal static class RedundantConstantAssignFolding
{
    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (!method.Blocks.Any(block => block.Statements.Any(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Constant })))
        {
            return method;
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = SemanticFlow.Predecessors(method, includeExceptionEdges: true);
        var order = SemanticFlow.ReversePostOrder(method);
        var entry = new Dictionary<int, Dictionary<int, object?>>();
        var exit = new Dictionary<int, Dictionary<int, object?>>();
        var thrown = new Dictionary<int, Dictionary<int, object?>>();
        var changed = true;
        for (var round = 0; changed && round < 32; round++)
        {
            changed = false;
            foreach (var id in order)
            {
                Dictionary<int, object?>? merged = id == method.EntryBlockId ? [] : null;
                foreach (var predecessor in predecessors[id])
                {
                    var viaException = !SemanticReachability.StatementSuccessors(blocks[predecessor]).Contains(id);
                    if (!(viaException ? thrown : exit).TryGetValue(predecessor, out var facts))
                    {
                        continue;
                    }

                    merged = merged is null
                        ? new Dictionary<int, object?>(facts)
                        : merged.Where(pair => facts.TryGetValue(pair.Key, out var other) && Equals(other, pair.Value)).ToDictionary(pair => pair.Key, pair => pair.Value);
                }

                if (merged is null)
                {
                    continue;
                }

                if (!entry.TryGetValue(id, out var before) || !Same(before, merged))
                {
                    entry[id] = merged;
                    changed = true;
                }

                var state = new Dictionary<int, object?>(merged);
                // 抛出时的状态：任何一句开始之前的状态都可能（`x = F()` 抛的时候 x 还没写）。
                var inner = new Dictionary<int, object?>(merged);
                foreach (var statement in blocks[id].Statements)
                {
                    if (statement is not SemanticStatement.Branch)
                    {
                        foreach (var key in inner.Keys.Where(key => !state.TryGetValue(key, out var value) || !Equals(value, inner[key])).ToArray())
                        {
                            inner.Remove(key);
                        }
                    }

                    Transfer(statement, state);
                }

                if (!exit.TryGetValue(id, out var oldExit) || !Same(oldExit, state))
                {
                    exit[id] = state;
                    changed = true;
                }

                if (!thrown.TryGetValue(id, out var oldThrown) || !Same(oldThrown, inner))
                {
                    thrown[id] = inner;
                    changed = true;
                }
            }
        }

        if (changed)
        {
            return method;
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        result.CopyMetadataFrom(method);
        var removed = false;
        foreach (var block in method.Blocks)
        {
            if (!entry.TryGetValue(block.Id, out var start))
            {
                result.AddBlock(block);
                continue;
            }

            var state = new Dictionary<int, object?>(start);
            var kept = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Constant constant }
                    && state.TryGetValue(target.Id, out var known)
                    && Equals(known, Value(constant)))
                {
                    removed = true;
                    continue;
                }

                if (statement is SemanticStatement.ConditionalBranch branch
                    && TryFoldBranch(branch, state) is { } foldedBranch)
                {
                    removed = true;
                    kept.Add(foldedBranch);
                    continue;
                }

                Transfer(statement, state);
                kept.Add(statement);
            }

            result.AddBlock(kept.Count == block.Statements.Length ? block : block with { Statements = kept.ToImmutable() });
        }

        if (!removed)
        {
            return method;
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return SemanticReachability.KeepReachable(result, new Dictionary<int, SemanticBlock>());
    }

    /// <summary>
    /// 前向数据流已证明条件里读到的局部是常数时，把它们代入条件并做纯常量化简
    /// （如 clang 尾合并后留下的 <c>ssa.select(cond, x27, 1) != 0</c> 在 <c>x27 == 1</c> 的路上恒为真）：
    /// 假边在建 CFG / 区域归约之前就消掉，避免把别的 case 的块拉进当前分支。
    /// </summary>
    private static SemanticStatement.Branch? TryFoldBranch(
        SemanticStatement.ConditionalBranch branch,
        Dictionary<int, object?> state)
    {
        if (state.Count == 0)
        {
            return null;
        }

        var simplified = SimplifyWithKnown(branch.Condition, state);
        if (ReferenceEquals(simplified, branch.Condition))
        {
            return null;
        }

        return StructuredConstantConditionPass.Evaluate(simplified) is { } truth
            ? new SemanticStatement.Branch(truth ? branch.TrueBlock : branch.FalseBlock, branch.Evidence)
            : null;
    }

    private static SemanticExpression SimplifyWithKnown(
        SemanticExpression expression,
        Dictionary<int, object?> state) =>
        SemanticExpressionMap.MapEvaluated(expression, node => node switch
        {
            SemanticExpression.Local local when state.TryGetValue(local.Id, out var known) && known is not null =>
                new SemanticExpression.Constant(known, local.Type, local.Evidence),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select" or "cselect",
                Arguments: [var cond, var whenTrue, var whenFalse]
            } => StructuralEquality.Equal(whenTrue, whenFalse)
                ? whenTrue
                : StructuredConstantConditionPass.Evaluate(cond) is { } truth
                    ? (truth ? whenTrue : whenFalse)
                    : node,
            _ => node
        });

    private static void Transfer(SemanticStatement statement, Dictionary<int, object?> state)
    {
        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            foreach (var id in SemanticFlow.ByRefLocals(root))
            {
                state.Remove(id);
            }
        }

        if (statement is SemanticStatement.Assign { Target: var written, Value: var value })
        {
            // 写字段算写这颗局部。
            var current = written;
            while (current is SemanticExpression.Field { Receiver: { } receiver })
            {
                current = receiver;
            }

            if (current is SemanticExpression.Local target)
            {
                if (written is SemanticExpression.Local && value is SemanticExpression.Constant constant)
                {
                    state[target.Id] = Value(constant);
                }
                else
                {
                    state.Remove(target.Id);
                }
            }
        }
        else if (statement is SemanticStatement.StoreIntrinsic store)
        {
            foreach (var local in store.Arguments.OfType<SemanticExpression.Local>())
            {
                state.Remove(local.Id);
            }
        }
    }

    /// <summary>整数常数按数值比（寄存器里的 0 定成什么宽度都是 0）。</summary>
    private static object? Value(SemanticExpression.Constant constant) =>
        constant.Value is not (float or double or string or null) && SemanticConstants.TryInt64(constant, out var integer)
            ? integer
            : constant.Value is null ? 0L : constant.Value;

    private static bool Same(Dictionary<int, object?> left, Dictionary<int, object?> right) =>
        left.Count == right.Count && left.All(pair => right.TryGetValue(pair.Key, out var other) && Equals(other, pair.Value));
}
