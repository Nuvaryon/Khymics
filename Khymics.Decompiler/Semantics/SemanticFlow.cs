using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 语义 IR 上两个小的前向数据流：「局部此刻必非空」与「局部此刻必已定义」。
/// 都是块级迭代到不动点的 must 分析（前驱取交集），异常边按「块内任何位置都成立的事实」传播。
/// </summary>
internal static class SemanticFlow
{
    /// <param name="extra">语句里看不见的额外后继（跳转表的 case 目标）。</param>
    public static Dictionary<int, List<int>> Predecessors(
        SemanticMethod method,
        bool includeExceptionEdges = true,
        Func<SemanticBlock, IEnumerable<int>>? extra = null)
    {
        var predecessors = method.Blocks.ToDictionary(block => block.Id, _ => new List<int>());
        foreach (var block in method.Blocks)
        {
            var successors = includeExceptionEdges
                ? SemanticReachability.Successors(block)
                : SemanticReachability.StatementSuccessors(block);
            if (extra is not null)
            {
                successors = successors.Concat(extra(block));
            }

            foreach (var successor in successors)
            {
                if (predecessors.TryGetValue(successor, out var list) && !list.Contains(block.Id))
                {
                    list.Add(block.Id);
                }
            }
        }

        return predecessors;
    }

    public static List<int> ReversePostOrder(SemanticMethod method, Func<SemanticBlock, IEnumerable<int>>? extra = null)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var seen = new HashSet<int>();
        var post = new List<int>();
        var pending = new Stack<(int Id, int Next)>();
        if (blocks.ContainsKey(method.EntryBlockId))
        {
            pending.Push((method.EntryBlockId, 0));
            seen.Add(method.EntryBlockId);
        }

        var successors = new Dictionary<int, int[]>();
        while (pending.Count > 0)
        {
            var (id, next) = pending.Pop();
            if (!successors.TryGetValue(id, out var targets))
            {
                targets = (extra is null
                        ? SemanticReachability.Successors(blocks[id])
                        : SemanticReachability.Successors(blocks[id]).Concat(extra(blocks[id])))
                    .Where(blocks.ContainsKey)
                    .Distinct()
                    .ToArray();
                successors[id] = targets;
            }

            if (next < targets.Length)
            {
                pending.Push((id, next + 1));
                if (seen.Add(targets[next]))
                {
                    pending.Push((targets[next], 0));
                }

                continue;
            }

            post.Add(id);
        }

        post.Reverse();
        return post;
    }

    /// <summary>语句里被当作「按引用传出」的局部：调用的 ref/out 实参，或签名未知的调用的直接局部实参。</summary>
    public static IEnumerable<int> ByRefLocals(SemanticExpression expression)
    {
        foreach (var item in SemanticExpressionWalk.All(expression))
        {
            switch (item)
            {
                case SemanticExpression.Call call:
                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        if (call.Arguments[index] is SemanticExpression.Local local
                            && (call.ParameterTypes.IsDefaultOrEmpty
                                || index >= call.ParameterTypes.Length
                                || call.ParameterTypes[index] is TypeConstraint.ManagedByRef))
                        {
                            yield return local.Id;
                        }
                    }

                    break;
                case SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] } intrinsic:
                    foreach (var argument in intrinsic.Arguments)
                    {
                        if (argument is SemanticExpression.Local local)
                        {
                            yield return local.Id;
                        }
                    }

                    break;
            }
        }
    }
}

/// <summary>
/// 局部「必非空」前向分析。事实来自赋值：右值是 lambda / 对象创建 / 数组创建 / 字符串常量 /
/// 恒非空的局部（<paramref name="alwaysNonNull"/>，缓存单元换成的那些），或另一个必非空的局部；
/// 要 <c>dereferenced</c> 时还来自解引用：正常路径上走过字段读写 / 实例调用 / 数组元素的局部是非空的（是空那一步就抛了）。
/// 重新赋值成别的值，或作为引用实参交给调用，就丢掉事实。
/// </summary>
internal sealed class NonNullFlow
{
    private readonly Dictionary<int, HashSet<int>> _entry;
    private readonly IReadOnlySet<int> _seeds;
    private readonly bool _dereferenced;

    private NonNullFlow(Dictionary<int, HashSet<int>> entry, IReadOnlySet<int> alwaysNonNull, bool dereferenced)
    {
        _entry = entry;
        _seeds = alwaysNonNull;
        _dereferenced = dereferenced;
    }

    public static NonNullFlow Compute(SemanticMethod method, IReadOnlySet<int> alwaysNonNull, bool dereferenced = false)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = SemanticFlow.Predecessors(method);
        var order = SemanticFlow.ReversePostOrder(method);
        var entry = new Dictionary<int, HashSet<int>>();
        var exit = new Dictionary<int, HashSet<int>>();
        var exceptional = new Dictionary<int, HashSet<int>>();
        var changed = true;
        var rounds = 0;
        while (changed && rounds++ < 64)
        {
            changed = false;
            foreach (var id in order)
            {
                HashSet<int>? merged = null;
                if (id == method.EntryBlockId)
                {
                    merged = [];
                }
                else
                {
                    foreach (var predecessor in predecessors[id])
                    {
                        var viaException = !SemanticReachability.StatementSuccessors(blocks[predecessor]).Contains(id);
                        var source = viaException ? exceptional : exit;
                        if (!source.TryGetValue(predecessor, out var facts))
                        {
                            continue;
                        }

                        if (merged is null)
                        {
                            merged = [.. facts];
                        }
                        else
                        {
                            merged.IntersectWith(facts);
                        }
                    }
                }

                if (merged is null)
                {
                    continue;
                }

                if (!entry.TryGetValue(id, out var before) || !before.SetEquals(merged))
                {
                    entry[id] = merged;
                    changed = true;
                }

                var state = new HashSet<int>(merged);
                var assigned = new HashSet<int>();
                foreach (var statement in blocks[id].Statements)
                {
                    Transfer(statement, state, alwaysNonNull, assigned, dereferenced);
                }

                if (!exit.TryGetValue(id, out var oldExit) || !oldExit.SetEquals(state))
                {
                    exit[id] = state;
                    changed = true;
                }

                var inner = new HashSet<int>(merged);
                inner.ExceptWith(assigned);
                if (!exceptional.TryGetValue(id, out var oldInner) || !oldInner.SetEquals(inner))
                {
                    exceptional[id] = inner;
                    changed = true;
                }
            }
        }

        return new NonNullFlow(entry, alwaysNonNull, dereferenced);
    }

    /// <summary>块里第 <paramref name="index"/> 条语句之前必非空的局部（块不可达时为空）。</summary>
    public IReadOnlySet<int> NonNullBefore(SemanticBlock block, int index)
    {
        if (!_entry.TryGetValue(block.Id, out var facts))
        {
            return new HashSet<int>();
        }

        var state = new HashSet<int>(facts);
        var assigned = new HashSet<int>();
        for (var position = 0; position < index; position++)
        {
            Transfer(block.Statements[position], state, _seeds, assigned, _dereferenced);
        }

        return state;
    }

    /// <summary><paramref name="tested"/> 在块的最后一条语句之前是否必非空。</summary>
    public bool IsNonNullAtEnd(SemanticBlock block, SemanticExpression tested)
    {
        if (!_entry.TryGetValue(block.Id, out var facts))
        {
            return false;
        }

        var state = new HashSet<int>(facts);
        var assigned = new HashSet<int>();
        for (var index = 0; index < block.Statements.Length - 1; index++)
        {
            Transfer(block.Statements[index], state, _seeds, assigned, _dereferenced);
        }

        return IsNonNull(tested, state, _seeds);
    }

    private static void Transfer(
        SemanticStatement statement,
        HashSet<int> state,
        IReadOnlySet<int> alwaysNonNull,
        HashSet<int> assigned,
        bool dereferenced)
    {
        // 先记解引用（求值在前），再按引用实参 / 赋值目标丢事实：`x.M(ref x)`、`x = x.next` 之后 x 未必非空。
        if (dereferenced)
        {
            foreach (var root in statement switch
            {
                SemanticStatement.Assign assign => [assign.Target, assign.Value],
                SemanticStatement.Expression expression => [expression.Value],
                SemanticStatement.ConditionalBranch branch => [branch.Condition],
                _ => System.Collections.Immutable.ImmutableArray<SemanticExpression>.Empty
            })
            {
                Dereference(root, state);
            }
        }

        switch (statement)
        {
            case SemanticStatement.Assign assign:
                foreach (var id in SemanticFlow.ByRefLocals(assign.Value))
                {
                    state.Remove(id);
                    assigned.Add(id);
                }

                if (assign.Target is SemanticExpression.Local target)
                {
                    assigned.Add(target.Id);
                    if (IsNonNull(assign.Value, state, alwaysNonNull))
                    {
                        state.Add(target.Id);
                    }
                    else
                    {
                        state.Remove(target.Id);
                    }
                }

                break;
            case SemanticStatement.Expression expression:
                foreach (var id in SemanticFlow.ByRefLocals(expression.Value))
                {
                    state.Remove(id);
                    assigned.Add(id);
                }

                break;
        }
    }

    /// <summary>
    /// 求值时一定会走到的解引用：字段（含赋值目标）的接收者、实例调用的接收者、数组元素的数组。
    /// 选择的两臂、<c>&amp;&amp;</c> / <c>||</c> 的右边只是可能求值，lambda 体不在这里求值，都不算。
    /// </summary>
    private static void Dereference(SemanticExpression expression, HashSet<int> state)
    {
        switch (expression)
        {
            case SemanticExpression.Field { IsStatic: false, Receiver: { } receiver }:
                Mark(receiver, state);
                Dereference(receiver, state);
                break;
            case SemanticExpression.Call call:
                if (call.Receiver is { } instance)
                {
                    Mark(instance, state);
                    Dereference(instance, state);
                }

                foreach (var argument in call.Arguments)
                {
                    Dereference(argument, state);
                }

                break;
            case SemanticExpression.ArrayElement element:
                Mark(element.Array, state);
                Dereference(element.Array, state);
                Dereference(element.Index, state);
                if (element.Second is { } trailing)
                {
                    Dereference(trailing, state);
                }

                break;
            case SemanticExpression.RuntimeIntrinsic { Arguments: [var condition, ..] } intrinsic when SemanticSubstitution.IsSelect(intrinsic.Name):
                Dereference(condition, state);
                break;
            case SemanticExpression.Binary { Operator: "&&" or "||" } shortCircuit:
                Dereference(shortCircuit.Left, state);
                break;
            case SemanticExpression.Binary binary:
                Dereference(binary.Left, state);
                Dereference(binary.Right, state);
                break;
            case SemanticExpression.Unary unary:
                Dereference(unary.Operand, state);
                break;
        }
    }

    private static void Mark(SemanticExpression receiver, HashSet<int> state)
    {
        if (receiver is SemanticExpression.Local local)
        {
            state.Add(local.Id);
        }
    }

    private static bool IsNonNull(SemanticExpression value, HashSet<int> state, IReadOnlySet<int> alwaysNonNull) =>
        value switch
        {
            SemanticExpression.Lambda or SemanticExpression.NewArray => true,
            SemanticExpression.NewObject { Type: not TypeConstraint.ManagedValue } => true,
            SemanticExpression.Constant { Value: string } => true,
            SemanticExpression.Local local => state.Contains(local.Id) || alwaysNonNull.Contains(local.Id),
            _ => false
        };
}

/// <summary>局部「必已定义」前向分析：返回被读时不是每条路径都已赋过值的局部。</summary>
internal static class DefiniteAssignment
{
    public static HashSet<int> UnassignedReads(
        SemanticMethod method,
        IReadOnlySet<int> tracked,
        Func<SemanticExpression, IReadOnlyList<int>>? virtualReads = null)
    {
        var result = new HashSet<int>();
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = SemanticFlow.Predecessors(method);
        var order = SemanticFlow.ReversePostOrder(method);
        var entry = new Dictionary<int, HashSet<int>>();
        var exit = new Dictionary<int, HashSet<int>>();
        var changed = true;
        var rounds = 0;
        while (changed && rounds++ < 64)
        {
            changed = false;
            foreach (var id in order)
            {
                HashSet<int>? merged = null;
                if (id == method.EntryBlockId)
                {
                    merged = [];
                }
                else
                {
                    foreach (var predecessor in predecessors[id])
                    {
                        // 异常边带走的是块开头的事实：块里的赋值不一定在抛出前发生。
                        var viaException = !SemanticReachability.StatementSuccessors(blocks[predecessor]).Contains(id);
                        var source = viaException ? entry : exit;
                        if (!source.TryGetValue(predecessor, out var facts))
                        {
                            continue;
                        }

                        if (merged is null)
                        {
                            merged = [.. facts];
                        }
                        else
                        {
                            merged.IntersectWith(facts);
                        }
                    }
                }

                if (merged is null)
                {
                    continue;
                }

                entry[id] = merged;
                var state = new HashSet<int>(merged);
                foreach (var statement in blocks[id].Statements)
                {
                    Step(statement, state, tracked, null, virtualReads);
                }

                if (!exit.TryGetValue(id, out var old) || !old.SetEquals(state))
                {
                    exit[id] = state;
                    changed = true;
                }
            }
        }

        foreach (var id in order)
        {
            if (!entry.TryGetValue(id, out var facts))
            {
                continue;
            }

            var state = new HashSet<int>(facts);
            foreach (var statement in blocks[id].Statements)
            {
                Step(statement, state, tracked, result, virtualReads);
            }
        }

        return result;
    }

    private static void Step(
        SemanticStatement statement,
        HashSet<int> state,
        IReadOnlySet<int> tracked,
        HashSet<int>? violations,
        Func<SemanticExpression, IReadOnlyList<int>>? virtualReads)
    {
        void Read(SemanticExpression? expression)
        {
            if (violations is null || expression is null)
            {
                return;
            }

            foreach (var item in SemanticExpressionWalk.All(expression))
            {
                if (item is SemanticExpression.Local local
                    && tracked.Contains(local.Id)
                    && !state.Contains(local.Id))
                {
                    violations.Add(local.Id);
                }

                if (virtualReads is not null)
                {
                    foreach (var id in virtualReads(item))
                    {
                        if (tracked.Contains(id) && !state.Contains(id))
                        {
                            violations.Add(id);
                        }
                    }
                }
            }
        }

        switch (statement)
        {
            case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }:
                Read(value);
                foreach (var id in SemanticFlow.ByRefLocals(value))
                {
                    state.Add(id);
                }

                state.Add(target.Id);
                break;
            case SemanticStatement.Assign assign:
                Read(assign.Target);
                Read(assign.Value);
                break;
            default:
                foreach (var root in SemanticExpressionWalk.Roots(statement))
                {
                    Read(root);
                }

                break;
        }
    }
}

/// <summary>
/// 被追踪局部的到达定义（块级前向 may 分析，语句粒度回放）。入口处每个被追踪局部都带一个「未定义」定义；
/// 赋值是强更新，作为引用实参交给调用的局部算被调用方重新定义（值未知，按未定义之外的不透明定义记）。
/// </summary>
internal sealed class TrackedReachingDefinitions
{
    private readonly List<(int Local, SemanticExpression? Definition, int Block)> _reads = [];

    public static TrackedReachingDefinitions Compute(SemanticMethod method, IReadOnlySet<int> tracked)
    {
        var result = new TrackedReachingDefinitions();
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = SemanticFlow.Predecessors(method);
        var order = SemanticFlow.ReversePostOrder(method);
        // 定义用 (块, 语句下标) 标识；(-1,-1) 是「未定义」，(-2, k) 是不透明定义。
        var entry = new Dictionary<int, Dictionary<int, HashSet<(int, int)>>>();
        var exit = new Dictionary<int, Dictionary<int, HashSet<(int, int)>>>();
        var changed = true;
        var rounds = 0;
        while (changed && rounds++ < 64)
        {
            changed = false;
            foreach (var id in order)
            {
                Dictionary<int, HashSet<(int, int)>>? merged = null;
                if (id == method.EntryBlockId)
                {
                    merged = tracked.ToDictionary(local => local, _ => new HashSet<(int, int)> { (-1, -1) });
                }
                else
                {
                    foreach (var predecessor in predecessors[id])
                    {
                        var viaException = !SemanticReachability.StatementSuccessors(blocks[predecessor]).Contains(id);
                        var source = viaException ? entry : exit;
                        if (!source.TryGetValue(predecessor, out var facts))
                        {
                            continue;
                        }

                        merged ??= tracked.ToDictionary(local => local, _ => new HashSet<(int, int)>());
                        foreach (var (local, defs) in facts)
                        {
                            merged[local].UnionWith(defs);
                        }
                    }
                }

                if (merged is null)
                {
                    continue;
                }

                entry[id] = merged;
                var state = merged.ToDictionary(pair => pair.Key, pair => new HashSet<(int, int)>(pair.Value));
                var statements = blocks[id].Statements;
                for (var index = 0; index < statements.Length; index++)
                {
                    Step(statements[index], id, index, state, tracked, null, blocks);
                }

                if (!exit.TryGetValue(id, out var old) || !Same(old, state))
                {
                    exit[id] = state;
                    changed = true;
                }
            }
        }

        foreach (var id in order)
        {
            if (!entry.TryGetValue(id, out var facts))
            {
                continue;
            }

            var state = facts.ToDictionary(pair => pair.Key, pair => new HashSet<(int, int)>(pair.Value));
            var statements = blocks[id].Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                Step(statements[index], id, index, state, tracked, result, blocks);
            }
        }

        return result;
    }

    /// <summary>每个读点的每条到达定义与它所在的块：<c>Definition</c> 为空表示「未定义 / 不透明」（块为负）。</summary>
    public IEnumerable<(int Local, SemanticExpression? Definition, int Block)> ReadsWithDefinitions() => _reads;

    private static bool Same(Dictionary<int, HashSet<(int, int)>> left, Dictionary<int, HashSet<(int, int)>> right) =>
        left.Count == right.Count
        && left.All(pair => right.TryGetValue(pair.Key, out var other) && pair.Value.SetEquals(other));

    private static void Step(
        SemanticStatement statement,
        int block,
        int index,
        Dictionary<int, HashSet<(int, int)>> state,
        IReadOnlySet<int> tracked,
        TrackedReachingDefinitions? sink,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        void Read(SemanticExpression? expression)
        {
            if (sink is null || expression is null)
            {
                return;
            }

            foreach (var item in SemanticExpressionWalk.All(expression))
            {
                if (item is not SemanticExpression.Local local || !tracked.Contains(local.Id))
                {
                    continue;
                }

                foreach (var (defBlock, defIndex) in state[local.Id])
                {
                    if (defBlock < 0)
                    {
                        sink._reads.Add((local.Id, null, defBlock));
                    }
                    else if (blocks.TryGetValue(defBlock, out var owner)
                        && owner.Statements[defIndex] is SemanticStatement.Assign { Value: var value })
                    {
                        sink._reads.Add((local.Id, value, defBlock));
                    }
                    else
                    {
                        sink._reads.Add((local.Id, null, defBlock));
                    }
                }
            }
        }

        switch (statement)
        {
            case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }:
                Read(value);
                foreach (var id in SemanticFlow.ByRefLocals(value))
                {
                    if (tracked.Contains(id))
                    {
                        state[id] = [(-2, -2)];
                    }
                }

                if (tracked.Contains(target.Id))
                {
                    state[target.Id] = [(block, index)];
                }

                break;
            case SemanticStatement.Assign assign:
                Read(assign.Target);
                Read(assign.Value);
                break;
            default:
                foreach (var root in SemanticExpressionWalk.Roots(statement))
                {
                    Read(root);
                }

                break;
        }
    }
}
