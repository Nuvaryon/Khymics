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
    private enum ConstantKind : byte
    {
        Null,
        Integer,
        Float32,
        Float64,
        Other
    }

    private readonly record struct ConstantFact(ConstantKind Kind, decimal Numeric, int Bits32, long Bits64, object? Raw)
    {
        public static ConstantFact From(SemanticExpression.Constant constant) =>
            constant.Value switch
            {
                null => new(ConstantKind.Null, 0m, 0, 0L, null),
                float f => new(ConstantKind.Float32, 0m, BitConverter.SingleToInt32Bits(f), 0L, f),
                double d => new(ConstantKind.Float64, 0m, 0, BitConverter.DoubleToInt64Bits(d), d),
                ulong u => new(ConstantKind.Integer, u, 0, 0L, u),
                long s => new(ConstantKind.Integer, s, 0, 0L, s),
                uint u => new(ConstantKind.Integer, u, 0, 0L, u),
                int s => new(ConstantKind.Integer, s, 0, 0L, s),
                ushort u => new(ConstantKind.Integer, u, 0, 0L, u),
                short s => new(ConstantKind.Integer, s, 0, 0L, s),
                byte u => new(ConstantKind.Integer, u, 0, 0L, u),
                sbyte s => new(ConstantKind.Integer, s, 0, 0L, s),
                var other => new(ConstantKind.Other, 0m, 0, 0L, other)
            };

        public bool Equals(ConstantFact other) =>
            Kind == other.Kind && Kind switch
            {
                ConstantKind.Null => true,
                ConstantKind.Integer => Numeric == other.Numeric,
                ConstantKind.Float32 => Bits32 == other.Bits32,
                ConstantKind.Float64 => Bits64 == other.Bits64,
                _ => Equals(Raw, other.Raw)
            };

        public override int GetHashCode() =>
            Kind switch
            {
                ConstantKind.Null => 0,
                ConstantKind.Integer => HashCode.Combine(Kind, Numeric),
                ConstantKind.Float32 => HashCode.Combine(Kind, Bits32),
                ConstantKind.Float64 => HashCode.Combine(Kind, Bits64),
                _ => HashCode.Combine(Kind, Raw)
            };

        public object? ValueFor(TypeConstraint type) =>
            Kind switch
            {
                ConstantKind.Null => null,
                ConstantKind.Float32 => BitConverter.Int32BitsToSingle(Bits32),
                ConstantKind.Float64 => BitConverter.Int64BitsToDouble(Bits64),
                ConstantKind.Integer => BoxInteger(Numeric, type, Raw),
                _ => Raw
            };

        private static object? BoxInteger(decimal numeric, TypeConstraint type, object? raw) =>
            type switch
            {
                TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Unsigned }
                    when numeric is >= uint.MinValue and <= uint.MaxValue => (uint)numeric,
                TypeConstraint.Integer { Width: <= 32 }
                    when numeric is >= int.MinValue and <= int.MaxValue => (int)numeric,
                TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned }
                    when numeric is >= ulong.MinValue and <= ulong.MaxValue => (ulong)numeric,
                TypeConstraint.Integer { Width: 64 }
                    when numeric is >= long.MinValue and <= long.MaxValue => (long)numeric,
                _ => numeric is >= long.MinValue and <= long.MaxValue ? (long)numeric : raw
            };
    }

    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (!method.Blocks.Any(block => block.Statements.Any(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Constant })))
        {
            return method;
        }

        var pinnedLocals = CollectPinnedLocals(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = SemanticFlow.Predecessors(method, includeExceptionEdges: true);
        var order = SemanticFlow.ReversePostOrder(method);
        var normalSuccessors = blocks.ToDictionary(
            pair => pair.Key,
            pair => SemanticReachability.StatementSuccessors(pair.Value).ToHashSet());
        var exceptionSuccessors = blocks.ToDictionary(
            pair => pair.Key,
            pair => pair.Value.ExceptionSuccessors.IsDefaultOrEmpty
                ? []
                : pair.Value.ExceptionSuccessors.ToHashSet());

        var entry = new Dictionary<int, Dictionary<int, ConstantFact>>();
        var exit = new Dictionary<int, Dictionary<int, ConstantFact>>();
        var thrown = new Dictionary<int, Dictionary<int, ConstantFact>>();
        var worklist = new Queue<int>(order);
        var inQueue = new HashSet<int>(order);
        var steps = 0;
        var maxSteps = Math.Max(256, method.Blocks.Count * 32);

        while (worklist.Count > 0 && steps < maxSteps)
        {
            steps++;
            var id = worklist.Dequeue();
            inQueue.Remove(id);

            Dictionary<int, ConstantFact>? merged = id == method.EntryBlockId ? [] : null;
            foreach (var predecessor in predecessors[id])
            {
                if (normalSuccessors[predecessor].Contains(id)
                    && exit.TryGetValue(predecessor, out var normalFacts))
                {
                    merged = Intersect(merged, normalFacts);
                }

                if (exceptionSuccessors[predecessor].Contains(id)
                    && thrown.TryGetValue(predecessor, out var exceptionFacts))
                {
                    merged = Intersect(merged, exceptionFacts);
                }
            }

            if (merged is null)
            {
                continue;
            }

            if (!entry.TryGetValue(id, out var before) || !Same(before, merged))
            {
                entry[id] = merged;
            }

            var state = new Dictionary<int, ConstantFact>(merged);
            // 抛出时的状态：任何一句开始之前的状态都可能（`x = F()` 抛的时候 x 还没写）。
            var inner = new Dictionary<int, ConstantFact>(merged);
            foreach (var statement in blocks[id].Statements)
            {
                if (statement is not SemanticStatement.Branch)
                {
                    foreach (var key in inner.Keys.Where(key => !state.TryGetValue(key, out var value) || !value.Equals(inner[key])).ToArray())
                    {
                        inner.Remove(key);
                    }
                }

                Transfer(statement, state, pinnedLocals);
            }

            if (!exit.TryGetValue(id, out var oldExit) || !Same(oldExit, state))
            {
                exit[id] = state;
                foreach (var target in normalSuccessors[id])
                {
                    if (blocks.ContainsKey(target) && inQueue.Add(target))
                    {
                        worklist.Enqueue(target);
                    }
                }
            }

            if (!thrown.TryGetValue(id, out var oldThrown) || !Same(oldThrown, inner))
            {
                thrown[id] = inner;
                foreach (var target in exceptionSuccessors[id])
                {
                    if (blocks.ContainsKey(target) && inQueue.Add(target))
                    {
                        worklist.Enqueue(target);
                    }
                }
            }
        }

        if (worklist.Count > 0)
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

            var state = new Dictionary<int, ConstantFact>(start);
            var kept = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var blockModified = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Constant constant }
                    && !pinnedLocals.Contains(target.Id)
                    && state.TryGetValue(target.Id, out var known)
                    && known.Equals(ConstantFact.From(constant)))
                {
                    removed = true;
                    blockModified = true;
                    continue;
                }

                if (statement is SemanticStatement.ConditionalBranch branch
                    && TryFoldBranch(branch, state) is { } foldedBranch)
                {
                    removed = true;
                    blockModified = true;
                    kept.Add(foldedBranch);
                    continue;
                }

                Transfer(statement, state, pinnedLocals);
                kept.Add(statement);
            }

            result.AddBlock(blockModified ? block with { Statements = kept.ToImmutable() } : block);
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

    private static Dictionary<int, ConstantFact> Intersect(
        Dictionary<int, ConstantFact>? merged,
        Dictionary<int, ConstantFact> incoming) =>
        merged is null
            ? new Dictionary<int, ConstantFact>(incoming)
            : merged.Where(pair => incoming.TryGetValue(pair.Key, out var other) && other.Equals(pair.Value))
                .ToDictionary(pair => pair.Key, pair => pair.Value);

    private static HashSet<int> CollectPinnedLocals(SemanticMethod method)
    {
        var pinned = new HashSet<int>();
        var dummyParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(
            method.Blocks.SelectMany(block => block.Statements),
            AliasPinOptions.ForConstantAssignPinning,
            pinned,
            dummyParams);
        return pinned;
    }

    /// <summary>
    /// 前向数据流已证明条件里读到的局部是常数时，把它们代入条件并做纯常量化简
    /// （如 clang 尾合并后留下的 <c>ssa.select(cond, x27, 1) != 0</c> 在 <c>x27 == 1</c> 的路上恒为真）：
    /// 假边在建 CFG / 区域归约之前就消掉，避免把别的 case 的块拉进当前分支。
    /// </summary>
    private static SemanticStatement.Branch? TryFoldBranch(
        SemanticStatement.ConditionalBranch branch,
        Dictionary<int, ConstantFact> state)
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
        Dictionary<int, ConstantFact> state) =>
        SemanticExpressionMap.MapEvaluated(expression, node => node switch
        {
            SemanticExpression.Local local when state.TryGetValue(local.Id, out var known) =>
                new SemanticExpression.Constant(known.ValueFor(local.Type), local.Type, local.Evidence),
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

    private static void Transfer(SemanticStatement statement, Dictionary<int, ConstantFact> state, HashSet<int> pinnedLocals)
    {
        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            foreach (var id in SemanticFlow.ByRefLocals(root))
            {
                state.Remove(id);
            }

            foreach (var id in SemanticFlow.OutLocals(root))
            {
                state.Remove(id);
            }
        }

        var writes = StructuredLocalWrites.AnalyzeWrites(SemanticExpressionWalk.Roots(statement), statement);
        foreach (var id in writes.Locals)
        {
            state.Remove(id);
        }

        if (statement is not SemanticStatement.StoreIntrinsic && writes.Anything)
        {
            state.Clear();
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
                if (!pinnedLocals.Contains(target.Id)
                    && written is SemanticExpression.Local
                    && value is SemanticExpression.Constant constant)
                {
                    state[target.Id] = ConstantFact.From(constant);
                }
                else
                {
                    state.Remove(target.Id);
                }
            }
        }
    }

    private static bool Same(Dictionary<int, ConstantFact> left, Dictionary<int, ConstantFact> right) =>
        left.Count == right.Count && left.All(pair => right.TryGetValue(pair.Key, out var other) && other.Equals(pair.Value));
}
