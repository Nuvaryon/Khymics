using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 撤销机器层的尾复制：块 T 只有一个条件测试 <c>if (C) A else B</c>，机器码布局时把这个测试抄到前驱 X 的末尾，X 就不再走 T，而是自己测 C、直接进 A / B。
/// 块图上 T 不再是汇合点，两份测试之后的路各走各的，归约只能一层层嵌套、把尾巴抄进每一臂
/// （Mirror 生成的 <c>SerializeSyncVars</c>：<c>if ((dirty &amp; 1) != 0) { write; result = true; } if ((dirty &amp; 2) != 0) { … }</c> 一串，嵌到十几层）。
///
/// 抄过去的时候 φ 拷贝落在 X 的边上：X → [<c>r = v; goto B</c>] 或 X → [<c>return v</c>] 对 T → [<c>return r</c>]。这些写只差一步就能挪到测试之前：
/// X 的另一条边上 r 是死的（改写之前没人读）、条件不读 r，就把写放在 X 末尾，X 接回 T。值只能是常量、形参或别的局部，测试前后都一样。
///
/// 不改跳转表的边、不造新环、不跨受保护区间。判据只看块图和数据流，和方法、类型无关。
/// </summary>
internal static class DuplicatedTestRejoining
{
    private const int MaximumRounds = 256;

    /// <summary>IL2CPP_TRACE_REJOIN=1：每接回一处打一行。</summary>
    private static readonly bool Trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_REJOIN") == "1";

    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var current = method;
        for (var round = 0; round < MaximumRounds; round++)
        {
            if (RejoinOnce(current) is not { } next)
            {
                break;
            }

            current = next;
        }

        return current;
    }

    private static SemanticMethod? RejoinOnce(SemanticMethod method)
    {
        var tests = new Dictionary<string, List<SemanticBlock>>();
        var exceptionTargets = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements is [SemanticStatement.ConditionalBranch only] && only.TrueBlock != only.FalseBlock)
            {
                var key = Key(only.Condition);
                if (!tests.TryGetValue(key, out var group))
                {
                    tests[key] = group = [];
                }

                group.Add(block);
            }

            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                exceptionTargets.UnionWith(block.ExceptionSuccessors);
            }
        }

        if (tests.Count == 0)
        {
            return null;
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        (Dictionary<int, int> Of, HashSet<int> Cyclic)? components = null;
        HashSet<int>? captured = null;
        foreach (var source in method.Blocks)
        {
            if (source.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                || branch.TrueBlock == branch.FalseBlock
                || !tests.TryGetValue(Key(branch.Condition), out var candidates))
            {
                continue;
            }

            foreach (var test in candidates)
            {
                if (test.Id == source.Id
                    || exceptionTargets.Contains(test.Id)
                    || !ThreadedEdgeRejoining.SameRegion(source, test)
                    || (SemanticStatement.ConditionalBranch)test.Statements[0] is not { } tested
                    || FlowEquivalence.Polarity(branch.Condition, tested.Condition) is not { } positive)
                {
                    continue;
                }

                var whenTrue = positive ? branch.TrueBlock : branch.FalseBlock;
                var whenFalse = positive ? branch.FalseBlock : branch.TrueBlock;
                var trueWrites = new List<SemanticStatement.Assign>();
                var falseWrites = new List<SemanticStatement.Assign>();
                if (!SameEdge(whenTrue, tested.TrueBlock, blocks, trueWrites)
                    || !SameEdge(whenFalse, tested.FalseBlock, blocks, falseWrites))
                {
                    continue;
                }

                captured ??= CapturedLocals(method);
                if (Hoistable(trueWrites, falseWrites, tested, blocks, captured) is not { } writes
                    // 受保护区间里测试本身可能抛（读字段判空）：处理器不能看见提前的写。
                    || writes.Count > 0 && !test.ExceptionSuccessors.IsDefaultOrEmpty)
                {
                    continue;
                }

                components ??= ThreadedEdgeRejoining.Components(method, blocks);
                if (components.Value.Cyclic.Contains(components.Value.Of[test.Id]) && components.Value.Of[source.Id] != components.Value.Of[test.Id]
                    || ThreadedEdgeRejoining.Reaches(blocks, [test.Id], [source.Id]))
                {
                    continue;
                }

                if (Trace)
                {
                    Console.Error.WriteLine($"[rejoin-test] {method.Method} B{source.Id} → B{test.Id}（前面补 {writes.Count} 句写）");
                }

                SemanticBlock rejoined = source with
                {
                    Statements =
                    [
                        .. source.Statements.Take(source.Statements.Length - 1),
                        .. writes,
                        new SemanticStatement.Branch(test.Id, branch.Evidence)
                    ]
                };
                return SemanticReachability.KeepReachable(method, new Dictionary<int, SemanticBlock> { [source.Id] = rejoined });
            }
        }

        return null;
    }

    /// <summary>条件按自己和反面里较小的写法归一：同一个测试、极性相反的两份落到同一个键。</summary>
    private static string Key(SemanticExpression condition)
    {
        var plain = SemanticDump.Expression(condition);
        var negated = SemanticDump.Expression(StructuredStatementFactory.Negate(condition));
        return string.CompareOrdinal(plain, negated) <= 0 ? plain : negated;
    }

    /// <summary>
    /// X 的这条边和 T 的这条边除了 <paramref name="writes"/> 里的几句写之外走的是不是同一条路：
    /// 同一块（中间可隔空转发块）、X 这边是「几句简单的写 + 跳过去」、都是 return 且只差一个局部（<c>return v</c> 对 <c>return r</c> 就是 <c>r = v</c>）。
    /// </summary>
    private static bool SameEdge(
        int fromSource,
        int fromTest,
        Dictionary<int, SemanticBlock> blocks,
        List<SemanticStatement.Assign> writes)
    {
        var target = Forwarded(fromTest, blocks);
        if (Forwarded(fromSource, blocks) == target)
        {
            return true;
        }

        if (!blocks.TryGetValue(fromSource, out var hop) || !blocks.TryGetValue(target, out var destination))
        {
            return false;
        }

        if (hop.Statements is [.. var copies, SemanticStatement.Branch { TargetBlock: var next }]
            && Forwarded(next, blocks) == target
            && copies.All(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } && IsSimple(value)))
        {
            writes.AddRange(copies.Cast<SemanticStatement.Assign>());
            return true;
        }

        if (hop.Statements is [SemanticStatement.Return { Value: var returned } ret]
            && destination.Statements is [SemanticStatement.Return { Value: var expected }])
        {
            if (returned is null || expected is null)
            {
                return returned is null && expected is null;
            }

            if (StructuralEquality.Equal(returned, expected))
            {
                return true;
            }

            if (expected is SemanticExpression.Local result && IsSimple(returned))
            {
                writes.Add(new SemanticStatement.Assign(result, returned, ret.Evidence));
                return true;
            }
        }

        return false;
    }

    private static int Forwarded(int id, Dictionary<int, SemanticBlock> blocks)
    {
        var seen = new HashSet<int>();
        while (seen.Add(id) && blocks.TryGetValue(id, out var block) && block.Statements is [SemanticStatement.Branch { TargetBlock: var next }])
        {
            id = next;
        }

        return id;
    }

    private static bool IsSimple(SemanticExpression value) =>
        value is SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Local;

    /// <summary>
    /// 两条边上的写放到测试之前的写法；放不了为 null。每个局部只能有一个值；条件不能读被写的局部、值也不能读别的被写的局部；
    /// 只有一条边写的局部，在另一条边上必须是死的；条件得是纯的（测试在写之后才求值，有调用的话被调方看得到闭包里的局部）。
    /// </summary>
    private static List<SemanticStatement.Assign>? Hoistable(
        List<SemanticStatement.Assign> trueWrites,
        List<SemanticStatement.Assign> falseWrites,
        SemanticStatement.ConditionalBranch tested,
        Dictionary<int, SemanticBlock> blocks,
        HashSet<int> captured)
    {
        if (trueWrites.Count == 0 && falseWrites.Count == 0)
        {
            return [];
        }

        if (!FlowEquivalence.IsPure(tested.Condition))
        {
            return null;
        }

        var writes = new List<SemanticStatement.Assign>();
        foreach (var write in trueWrites.Concat(falseWrites))
        {
            var known = writes.FirstOrDefault(item => SameLocal(item.Target, write.Target));
            if (known is null)
            {
                writes.Add(write);
            }
            else if (!StructuralEquality.Equal(known.Value, write.Value))
            {
                return null;
            }
        }

        var written = writes.Select(write => ((SemanticExpression.Local)write.Target).Id).ToHashSet();
        var read = SemanticExpressionWalk.All(tested.Condition).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
        if (written.Overlaps(read)
            || written.Overlaps(captured)
            || writes.Any(write => write.Value is SemanticExpression.Local { Id: var from } && written.Contains(from)))
        {
            return null;
        }

        foreach (var write in writes)
        {
            var id = ((SemanticExpression.Local)write.Target).Id;
            if (!trueWrites.Any(item => SameLocal(item.Target, write.Target)) && ReadBeforeWrite(blocks, tested.TrueBlock, id)
                || !falseWrites.Any(item => SameLocal(item.Target, write.Target)) && ReadBeforeWrite(blocks, tested.FalseBlock, id))
            {
                return null;
            }
        }

        return writes;
    }

    private static bool SameLocal(SemanticExpression left, SemanticExpression right) =>
        left is SemanticExpression.Local { Id: var a } && right is SemanticExpression.Local { Id: var b } && a == b;

    /// <summary>闭包体里读到的局部：什么时候读由闭包什么时候跑决定，不能按出现位置看。</summary>
    private static HashSet<int> CapturedLocals(SemanticMethod method) =>
        method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Lambda>()
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();

    /// <summary>从 <paramref name="start"/> 块开头往下（普通边和异常边），有没有一条路在改写之前读 <paramref name="local"/>。</summary>
    internal static bool ReadBeforeWrite(ControlFlowGraph graph, int start, int local) =>
        ReadBeforeWrite(id => graph.Nodes.GetValueOrDefault(id)?.Block,
            block => graph.Nodes[block.Id].NormalSuccessors.Select(edge => edge.Target), start, local);

    private static bool ReadBeforeWrite(Dictionary<int, SemanticBlock> blocks, int start, int local) =>
        ReadBeforeWrite(id => blocks.GetValueOrDefault(id), SemanticReachability.StatementSuccessors, start, local);

    private static bool ReadBeforeWrite(
        Func<int, SemanticBlock?> byId, Func<SemanticBlock, IEnumerable<int>> successors, int start, int local)
    {
        var seen = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(start);
        while (pending.TryPop(out var current))
        {
            if (!seen.Add(current) || byId(current) is not { } block)
            {
                continue;
            }

            // 块里任何一句都可能抛：异常边算在块开头的状态上。
            foreach (var handler in block.ExceptionSuccessors.IsDefaultOrEmpty ? [] : block.ExceptionSuccessors)
            {
                pending.Push(handler);
            }

            var written = false;
            foreach (var statement in block.Statements)
            {
                var reads = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                    ? SemanticExpressionWalk.All(assign.Value)
                    : SemanticExpressionWalk.All(statement);
                if (reads.OfType<SemanticExpression.Local>().Any(item => item.Id == local))
                {
                    return true;
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && target.Id == local)
                {
                    written = true;
                    break;
                }
            }

            if (!written)
            {
                foreach (var next in successors(block))
                {
                    pending.Push(next);
                }
            }
        }

        return false;
    }
}
