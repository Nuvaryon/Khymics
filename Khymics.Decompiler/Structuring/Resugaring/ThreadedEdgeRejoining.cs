using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 撤销 clang 的跳转穿线（jump threading）。源码里汇合之后紧接着一个纯条件测试 <c>if (C) Y else X</c>
/// （<c>a = r?.x ?? …; b = r?.y ?? …;</c> 一串：每个字段的汇合点后面就是下一个字段的 <c>r == null</c>），
/// 某条进汇合点的路上 C 早已判定（同一个变量刚测过、之后没改），clang 就让那条路跳过测试直接进 X。
/// 块图上 X 多了一个绕过测试的前驱，汇合点不再是汇合点：区域归约只能复制尾巴或退回 goto，
/// 一个个字段串起来就是指数级的抄写。
///
/// 把绕过的边接回测试：X 除测试块 T 之外的每个前驱 S，在 S → X 这条边上 C 的取值都已定、且定的正是 T 走 X 的那一臂时，
/// 把 S → X 改成 S → T 的测试（T 前面有语句就把测试拆成单独一块）。改完 X 只剩测试一个前驱，测试块成了汇合点。
/// 多求一次值是纯的、结果已定，语义不变。
///
/// 条件只收「只读局部 / 形参与常量、没有内存读和调用」的；取值沿控制流按 must 分析传，赋值、按引用交出、交给运行时原语
/// （<see cref="SemanticVariableWrites"/>）就清掉。不改跳转表的边、不造新环、不跨受保护区间。判据只看块图和数据流。
/// </summary>
internal static class ThreadedEdgeRejoining
{
    private const int MaximumRounds = 64;

    /// <summary>IL2CPP_TRACE_REJOIN=1：每接回一处打一行。</summary>
    private static readonly bool Trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_REJOIN") == "1";

    public static SemanticMethod Apply(SemanticMethod method, ControlFlowGraph? graph = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var current = graph is { IsValid: true } ? RejoinDispatchEdges(method, graph) : method;
        if (graph is { IsValid: true } && ReferenceEquals(current, method))
        {
            current = RejoinValueGuards(method, graph);
        }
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

    // LLVM 可把汇合值的比较向前推到其定义处，常量臂直接穿过比较。若每条边都
    // 能证明选择相同的后继，就把比较还原到汇合点，保留提前退出与正常路径的公共尾部。
    private static SemanticMethod RejoinValueGuards(SemanticMethod method, ControlFlowGraph graph)
    {
        HashSet<int>? movable = null;
        Dictionary<int, SemanticBlock> changed = [];
        List<SemanticBlock> added = [];
        foreach (var arm in graph.Nodes.Values)
        {
            if (arm is not { Switch: null, Predecessors: [var incoming], Block.Statements:
                    [SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.Integer dst } target, Value: var value },
                     SemanticStatement.Branch jump] }
                || incoming.Kind is not (StructuredEdgeKind.True or StructuredEdgeKind.False)
                || !PreservesComparison(value, target, dst)
                || graph.Nodes[incoming.Source] is not { Switch: null, Block: var guard }
                || guard.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch
                    { Condition: SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" or "==" or "!=",
                        Right: SemanticExpression.Constant limit } comparison } branch
                || limit.Type is not TypeConstraint.Integer { Width: 32 or 64, Signedness: not Signedness.Unsigned }
                || !SemanticConstants.TryInt64(limit, out var threshold) || threshold is < int.MinValue or > int.MaxValue
                || !TypeConstraintShape.Same(comparison.Left.Type, value.Type)
                || !StructuralEquality.Equal(comparison.Left, value)
                || graph.Nodes[jump.TargetBlock] is not { Predecessors.Length: > 1 } join
                || join.Block.Id == graph.EntryBlock || arm.Block.Id == graph.EntryBlock
                || !SameRegion(guard, arm.Block) || !SameRegion(guard, join.Block)
                || changed.ContainsKey(guard.Id) || changed.ContainsKey(join.Block.Id))
            {
                continue;
            }

            var positive = branch.TrueBlock == arm.Block.Id;
            var skip = positive ? branch.FalseBlock : branch.TrueBlock;
            if (skip == jump.TargetBlock || skip == arm.Block.Id
                || !join.Predecessors.All(edge => edge.Kind == StructuredEdgeKind.Direct
                    && !changed.ContainsKey(edge.Source) && graph.Nodes[edge.Source] is { Switch: null, Block: var other }
                    && SameRegion(other, guard)
                    && (edge.Source == arm.Block.Id || TakesArm(other, target, comparison, positive)))
                || !(movable ??= LocalWebSplitting.SplittableLocals(method, graph, pinAllCallIntrinsicArgs: true)).Contains(target.Id)
                || DuplicatedTestRejoining.ReadBeforeWrite(graph, skip, target.Id))
            {
                continue;
            }

            var next = added.Count == 0 ? graph.Nodes.Keys.Max() + 1 : added[^1].Id + 1;
            var test = Retarget(branch with { Condition = comparison with { Left = target } }, arm.Block.Id, jump.TargetBlock);
            added.Add(new SemanticBlock(next, [test], guard.ExceptionSuccessors));
            changed[guard.Id] = guard with
            {
                Statements = [.. guard.Statements[..^1], new SemanticStatement.Branch(arm.Block.Id, branch.Evidence)]
            };
            foreach (var edge in join.Predecessors)
            {
                var source = graph.Nodes[edge.Source].Block;
                changed[source.Id] = source with
                {
                    Statements = [.. source.Statements[..^1], new SemanticStatement.Branch(next, edge.Evidence)]
                };
            }
        }

        return changed.Count == 0 ? method
            : SemanticReachability.WithBlocks(method, method.Blocks.Select(block => changed.GetValueOrDefault(block.Id, block)).Concat(added));
    }

    private static bool PreservesComparison(
        SemanticExpression value, SemanticExpression.Local target, TypeConstraint.Integer destination)
    {
        if (value.Type is not TypeConstraint.Integer { Width: 32 or 64, Signedness: Signedness.Signed } source
            || destination.Width is not (32 or 64) || destination.Width < source.Width
            || destination.Signedness == Signedness.Unsigned)
        {
            return false;
        }

        // 长度非负，扩展到宽寄存器后仍保持相同的值。其他 int 可能被零扩展或符号扩展。
        return value switch
        {
            SemanticExpression.Field { Key.Name: "Length", Receiver: SemanticExpression.Local or SemanticExpression.Parameter } length
                => ManagedArrayType.RankOf(length.Key.DeclaringType.Name) > 0,
            SemanticExpression.Local local => local.Id != target.Id && TypeConstraintShape.Same(local.Type, target.Type),
            SemanticExpression.Parameter => TypeConstraintShape.Same(value.Type, target.Type),
            _ => false
        };
    }

    private static bool TakesArm(
        SemanticBlock block, SemanticExpression.Local target, SemanticExpression.Binary comparison, bool positive) =>
        block.Statements is [.., SemanticStatement.Assign
            { Target: SemanticExpression.Local local, Value: SemanticExpression.Constant literal }, SemanticStatement.Branch]
        && local.Id == target.Id && TypeConstraintShape.Same(local.Type, target.Type)
        && literal.Type is TypeConstraint.Integer { Width: 32 or 64 }
        && SemanticConstants.TryInt64(literal, out var constant) && constant is >= 0 and <= int.MaxValue
        && StructuredConstantConditionPass.Evaluate(comparison with { Left = literal }) == positive;

    // 循环内直接进入另一 case 的边可等价地先给选择子赋值，再回到分发头。
    // 选择子只在分发时读取，且分发头没有其他操作，原有副作用和求值次序都保留。
    private static SemanticMethod RejoinDispatchEdges(SemanticMethod method, ControlFlowGraph graph)
    {
        ControlFlowAnalysis? analysis = null;
        Dictionary<int, SemanticBlock> replacements = [];
        List<SemanticBlock> added = [];
        foreach (var header in graph.Nodes.Values.Where(node => node.Switch is not null).OrderBy(node => node.Block.Id))
        {
            if (header.Switch is not { GuardBlock: null } table
                || header.Block.Statements is not [SemanticStatement.IndirectBranch branch]
                || table.Selector != branch.Target
                || !header.Block.ExceptionSuccessors.IsEmpty
                || header.Predecessors.Length < 2)
            {
                continue;
            }

            var selector = table.Selector;
            while (selector is SemanticExpression.Unary
                {
                    Operator: "sign_extend" or "zero_extend" or "cast" or "truncate",
                    Type: TypeConstraint.Integer { Width: 32 or 64 }
                } unary)
            {
                selector = unary.Operand;
            }

            if (selector is not SemanticExpression.Local { Type: TypeConstraint.Integer { Width: 32 or 64 } } state
                || !(analysis ??= ControlFlowAnalysis.Analyze(graph)).Loops.TryGetValue(header.Block.Id, out var loop)
                // 外部提供的 switch 选择子不一定出现在原始语句里。
                || graph.Nodes.Values.Any(node => node.Block.Id != header.Block.Id && node.Switch is { } other
                    && SemanticExpressionWalk.All(other.Selector).Any(value => value is SemanticExpression.Local local && local.Id == state.Id))
                || method.Blocks.Where(block => block.Id != header.Block.Id)
                    .SelectMany(block => block.Statements).SelectMany(LocalWebSplitting.ReadLocals).Contains(state.Id))
            {
                continue;
            }

            var handled = new HashSet<int>();
            foreach (var arm in table.Cases)
            {
                if (arm.TargetBlock == header.Block.Id || !loop.Nodes.Contains(arm.TargetBlock)
                    || arm.Match is not SemanticExpression.Constant match
                    || !SemanticConstants.TryInt64(match, out var value) || value is < 0 or > int.MaxValue
                    || !handled.Add(arm.TargetBlock))
                {
                    continue;
                }

                foreach (var edge in graph.Nodes[arm.TargetBlock].Predecessors)
                {
                    if (edge.Kind is not (StructuredEdgeKind.Direct or StructuredEdgeKind.True or StructuredEdgeKind.False)
                        || !loop.Nodes.Contains(edge.Source)
                        || graph.Nodes[edge.Source] is not { Switch: null, Block: var source }
                        || !SameRegion(source, header.Block))
                    {
                        continue;
                    }

                    source = replacements.GetValueOrDefault(edge.Source, source);
                    var evidence = edge.Evidence.Union(match.Evidence);
                    var assign = new SemanticStatement.Assign(state, new SemanticExpression.Constant((int)value, state.Type, evidence), evidence);
                    if (source.Statements.LastOrDefault() is SemanticStatement.Branch jump && jump.TargetBlock == arm.TargetBlock)
                    {
                        replacements[source.Id] = source with
                        {
                            Statements = [.. source.Statements[..^1], assign, jump with { TargetBlock = header.Block.Id }]
                        };
                    }
                    else if (source.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch test
                        && (test.TrueBlock == arm.TargetBlock || test.FalseBlock == arm.TargetBlock))
                    {
                        var nextId = added.Count == 0 ? graph.Nodes.Keys.Max() + 1 : added[^1].Id + 1;
                        added.Add(new SemanticBlock(nextId, [assign, new SemanticStatement.Branch(header.Block.Id, evidence)]));
                        replacements[source.Id] = source with
                        {
                            Statements = source.Statements.SetItem(source.Statements.Length - 1, Retarget(test, arm.TargetBlock, nextId))
                        };
                    }
                }
            }
        }

        return replacements.Count == 0 ? method
            : SemanticReachability.WithBlocks(method, method.Blocks.Select(block => replacements.GetValueOrDefault(block.Id, block)).Concat(added));
    }

    private sealed record Rewrite(int Join, int Test, ImmutableArray<int> Sources);

    private static SemanticMethod? RejoinOnce(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        if (!blocks.ContainsKey(method.EntryBlockId))
        {
            return null;
        }

        var atoms = new List<(SemanticExpression Condition, ImmutableHashSet<int> Locals, ImmutableHashSet<int> Parameters)>();
        var tests = new Dictionary<int, (int Atom, bool Positive)>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch branch
                && branch.TrueBlock != branch.FalseBlock
                && Intern(atoms, branch.Condition) is { } atom)
            {
                tests[block.Id] = atom;
            }
        }

        if (tests.Count < 2)
        {
            return null;
        }

        var predecessors = new Dictionary<int, List<int>>();
        var exceptionTargets = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block).Distinct())
            {
                Add(predecessors, successor, block.Id);
            }

            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                exceptionTargets.UnionWith(block.ExceptionSuccessors);
            }
        }

        var exits = Facts(method, blocks, atoms, tests);
        var components = Components(method, blocks);
        var used = new HashSet<int>();
        var rewrites = new List<Rewrite>();
        foreach (var join in method.Blocks)
        {
            if (join.Id == method.EntryBlockId
                || exceptionTargets.Contains(join.Id)
                || !predecessors.TryGetValue(join.Id, out var incoming)
                || incoming.Count < 2
                || used.Contains(join.Id))
            {
                continue;
            }

            foreach (var test in incoming)
            {
                if (used.Contains(test)
                    || !tests.TryGetValue(test, out var tested)
                    || blocks[test].Statements[^1] is not SemanticStatement.ConditionalBranch branch)
                {
                    continue;
                }

                // T 走 X 需要条件取什么值：X 是真臂就要条件为真。条件 = Positive ? 原子 : !原子。
                var takesJoinWhenTrue = branch.TrueBlock == join.Id;
                var needed = takesJoinWhenTrue == tested.Positive;
                var other = takesJoinWhenTrue ? branch.FalseBlock : branch.TrueBlock;
                var sources = incoming.Where(id => id != test).ToImmutableArray();
                // 测试块在环里时，接进来的边必须也从这个环里出发：从环外接到环中段的测试，测试就成了环的第二个入口，
                // 块图从可约变成不可约。
                if (sources.Any(used.Contains)
                    || !sources.All(source => Bypasses(blocks[source], join.Id, tested.Atom, needed, exits, atoms, tests))
                    || !sources.All(source => SameRegion(blocks[source], blocks[test]))
                    || components.Cyclic.Contains(components.Of[test]) && sources.Any(source => components.Of[source] != components.Of[test])
                    || Reaches(blocks, [join.Id, other], sources))
                {
                    continue;
                }

                rewrites.Add(new Rewrite(join.Id, test, sources));
                used.Add(join.Id);
                used.Add(test);
                used.UnionWith(sources);
                break;
            }
        }

        if (rewrites.Count == 0)
        {
            return null;
        }

        var nextId = method.Blocks.Max(block => block.Id) + 1;
        var rewritten = new Dictionary<int, SemanticBlock>(blocks);
        foreach (var (join, test, sources) in rewrites)
        {
            var block = rewritten[test];
            var target = test;
            if (block.Statements.Length > 1)
            {
                // 测试前面还有语句（上一段的收尾）：测试单独成块，绕过的边只接到测试上。
                target = nextId++;
                rewritten[target] = new SemanticBlock(target, [block.Statements[^1]], block.ExceptionSuccessors);
                rewritten[test] = block with
                {
                    Statements = [.. block.Statements.Take(block.Statements.Length - 1), new SemanticStatement.Branch(target, block.Statements[^1].Evidence)]
                };
            }

            foreach (var source in sources)
            {
                var origin = rewritten[source];
                rewritten[source] = origin with
                {
                    Statements = origin.Statements.SetItem(origin.Statements.Length - 1, Retarget(origin.Statements[^1], join, target))
                };
            }

            if (Trace)
            {
                Console.Error.WriteLine(
                    $"[rejoin] {method.Method} B{join}: {string.Join(",", sources.Select(id => $"B{id}"))} → B{target}（B{test} 的测试）");
            }
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        result.CopyMetadataFrom(method);
        foreach (var block in method.Blocks)
        {
            result.AddBlock(rewritten[block.Id]);
        }

        foreach (var block in rewritten.Values.Where(block => !blocks.ContainsKey(block.Id)).OrderBy(block => block.Id))
        {
            result.AddBlock(block);
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return result;
    }

    /// <summary>只读局部 / 形参与常量的条件收成原子（与已有原子同形或互为反面就复用）；返回原子号与极性。</summary>
    private static (int Atom, bool Positive)? Intern(
        List<(SemanticExpression Condition, ImmutableHashSet<int> Locals, ImmutableHashSet<int> Parameters)> atoms,
        SemanticExpression condition)
    {
        if (!IsVariableCondition(condition))
        {
            return null;
        }

        for (var index = 0; index < atoms.Count; index++)
        {
            if (FlowEquivalence.Polarity(condition, atoms[index].Condition) is { } positive)
            {
                return (index, positive);
            }
        }

        var nodes = SemanticExpressionWalk.All(condition).ToArray();
        atoms.Add((
            condition,
            [.. nodes.OfType<SemanticExpression.Local>().Select(local => local.Id)],
            [.. nodes.OfType<SemanticExpression.Parameter>().Select(parameter => parameter.Index)]));
        return (atoms.Count - 1, true);
    }

    private static bool IsVariableCondition(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Unary unary => IsVariableCondition(unary.Operand),
            SemanticExpression.Binary binary => IsVariableCondition(binary.Left) && IsVariableCondition(binary.Right),
            _ => false
        };

    /// <summary>
    /// 每块出口处已定的原子取值（must 分析：各前驱都定了同一个值才算）。块内的写清掉读到被写变量的原子；
    /// 条件边再带上本块测试的取值；异常边只带块内处处成立的那些。到不了的块没有记录。
    /// </summary>
    private static Dictionary<int, Dictionary<int, bool>> Facts(
        SemanticMethod method,
        Dictionary<int, SemanticBlock> blocks,
        List<(SemanticExpression Condition, ImmutableHashSet<int> Locals, ImmutableHashSet<int> Parameters)> atoms,
        Dictionary<int, (int Atom, bool Positive)> tests)
    {
        var order = new List<int>();
        var seen = new HashSet<int>();
        void Visit(int id)
        {
            if (!seen.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                return;
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                Visit(successor);
            }

            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                foreach (var successor in block.ExceptionSuccessors)
                {
                    Visit(successor);
                }
            }

            order.Add(id);
        }

        Visit(method.EntryBlockId);
        order.Reverse();
        var incoming = new Dictionary<int, List<(int Source, bool Exceptional)>>();
        foreach (var id in order)
        {
            var block = blocks[id];
            foreach (var successor in SemanticReachability.StatementSuccessors(block).Distinct())
            {
                Add(incoming, successor, (id, false));
            }

            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                foreach (var successor in block.ExceptionSuccessors.Distinct())
                {
                    Add(incoming, successor, (id, true));
                }
            }
        }

        var exits = new Dictionary<int, Dictionary<int, bool>>();
        var changed = true;
        for (var pass = 0; changed && pass < 32; pass++)
        {
            changed = false;
            foreach (var id in order)
            {
                Dictionary<int, bool>? entry = null;
                if (id == method.EntryBlockId)
                {
                    entry = [];
                }

                foreach (var (source, exceptional) in incoming.GetValueOrDefault(id) ?? [])
                {
                    if (!exits.TryGetValue(source, out var sourceExit))
                    {
                        continue;
                    }

                    var along = new Dictionary<int, bool>(sourceExit);
                    if (!exceptional
                        && tests.TryGetValue(source, out var tested)
                        && blocks[source].Statements[^1] is SemanticStatement.ConditionalBranch branch)
                    {
                        // 同一后继两条边都到不了这里（已排除 TrueBlock == FalseBlock）。
                        along[tested.Atom] = (branch.TrueBlock == id) == tested.Positive;
                    }

                    entry = entry is null ? along : Intersect(entry, along);
                }

                if (entry is null)
                {
                    continue;
                }

                var exit = Transfer(entry, blocks[id], atoms);
                if (!exits.TryGetValue(id, out var previous) || !Same(previous, exit))
                {
                    exits[id] = exit;
                    changed = true;
                }
            }
        }

        // 没收敛的乐观解可能多算取值：一处都不信。
        return changed ? [] : exits;
    }

    private static Dictionary<int, bool> Transfer(
        Dictionary<int, bool> entry,
        SemanticBlock block,
        List<(SemanticExpression Condition, ImmutableHashSet<int> Locals, ImmutableHashSet<int> Parameters)> atoms)
    {
        var facts = new Dictionary<int, bool>(entry);
        foreach (var statement in block.Statements)
        {
            if (facts.Count == 0)
            {
                break;
            }

            if (statement is SemanticStatement.Branch or SemanticStatement.ConditionalBranch)
            {
                continue;
            }

            var writes = SemanticVariableWrites.Of(statement);
            if (writes.Anything)
            {
                facts.Clear();
                break;
            }

            foreach (var atom in facts.Keys.ToArray())
            {
                if (atoms[atom].Locals.Overlaps(writes.Locals) || atoms[atom].Parameters.Overlaps(writes.Parameters))
                {
                    facts.Remove(atom);
                }
            }
        }

        return facts;
    }

    /// <summary>S → X 是普通跳转或条件的一臂，这条边上原子已定为 <paramref name="needed"/>。</summary>
    private static bool Bypasses(
        SemanticBlock source,
        int join,
        int atom,
        bool needed,
        Dictionary<int, Dictionary<int, bool>> exits,
        List<(SemanticExpression Condition, ImmutableHashSet<int> Locals, ImmutableHashSet<int> Parameters)> atoms,
        Dictionary<int, (int Atom, bool Positive)> tests)
    {
        if (!exits.TryGetValue(source.Id, out var exit))
        {
            return false;
        }

        switch (source.Statements.LastOrDefault())
        {
            case SemanticStatement.Branch branch when branch.TargetBlock == join:
                return exit.TryGetValue(atom, out var value) && value == needed;
            // 源块自己测的就是这个原子：那是 `a && b` 的短路求值（同一个结果局部先后测两次），不是被穿过线的汇合，不接。
            case SemanticStatement.ConditionalBranch conditional
                when conditional.TrueBlock != conditional.FalseBlock
                    && (conditional.TrueBlock == join || conditional.FalseBlock == join):
                return !(tests.TryGetValue(source.Id, out var tested) && tested.Atom == atom)
                    && exit.TryGetValue(atom, out var known)
                    && known == needed;
            default:
                return false;
        }
    }

    internal static bool SameRegion(SemanticBlock left, SemanticBlock right) =>
        (left.ExceptionSuccessors.IsDefaultOrEmpty ? [] : left.ExceptionSuccessors.ToHashSet())
            .SetEquals(right.ExceptionSuccessors.IsDefaultOrEmpty ? [] : right.ExceptionSuccessors);

    /// <summary>从 <paramref name="starts"/> 出发（普通边与异常边）能否走到 <paramref name="targets"/> 里的块：能的话改边会造出新环。</summary>
    internal static bool Reaches(Dictionary<int, SemanticBlock> blocks, IEnumerable<int> starts, ImmutableArray<int> targets)
    {
        var goal = targets.ToHashSet();
        var seen = new HashSet<int>();
        var pending = new Stack<int>(starts);
        while (pending.TryPop(out var id))
        {
            if (goal.Contains(id))
            {
                return true;
            }

            if (!seen.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                pending.Push(successor);
            }

            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                foreach (var successor in block.ExceptionSuccessors)
                {
                    pending.Push(successor);
                }
            }
        }

        return false;
    }

    /// <summary>强连通分量（普通边与异常边）：每块所属分量号，以及成环的分量（多于一块，或有自环）。</summary>
    internal static (Dictionary<int, int> Of, HashSet<int> Cyclic) Components(SemanticMethod method, Dictionary<int, SemanticBlock> blocks)
    {
        IEnumerable<int> Next(int id) =>
            blocks.TryGetValue(id, out var block)
                ? SemanticReachability.StatementSuccessors(block)
                    .Concat(block.ExceptionSuccessors.IsDefaultOrEmpty ? [] : block.ExceptionSuccessors)
                    .Where(blocks.ContainsKey)
                : [];

        // Tarjan，显式栈。
        var index = new Dictionary<int, int>();
        var low = new Dictionary<int, int>();
        var onStack = new HashSet<int>();
        var stack = new Stack<int>();
        var of = new Dictionary<int, int>();
        var cyclic = new HashSet<int>();
        var counter = 0;
        var component = 0;
        foreach (var root in method.Blocks.Select(block => block.Id))
        {
            if (index.ContainsKey(root))
            {
                continue;
            }

            var work = new Stack<(int Id, IEnumerator<int> Successors)>();
            index[root] = low[root] = counter++;
            stack.Push(root);
            onStack.Add(root);
            work.Push((root, Next(root).GetEnumerator()));
            while (work.TryPeek(out var frame))
            {
                if (frame.Successors.MoveNext())
                {
                    var next = frame.Successors.Current;
                    if (!index.ContainsKey(next))
                    {
                        index[next] = low[next] = counter++;
                        stack.Push(next);
                        onStack.Add(next);
                        work.Push((next, Next(next).GetEnumerator()));
                    }
                    else if (onStack.Contains(next))
                    {
                        low[frame.Id] = Math.Min(low[frame.Id], index[next]);
                    }

                    continue;
                }

                work.Pop();
                if (work.TryPeek(out var parent))
                {
                    low[parent.Id] = Math.Min(low[parent.Id], low[frame.Id]);
                }

                if (low[frame.Id] != index[frame.Id])
                {
                    continue;
                }

                var members = new List<int>();
                int member;
                do
                {
                    member = stack.Pop();
                    onStack.Remove(member);
                    of[member] = component;
                    members.Add(member);
                }
                while (member != frame.Id);

                if (members.Count > 1 || Next(frame.Id).Contains(frame.Id))
                {
                    cyclic.Add(component);
                }

                component++;
            }
        }

        return (of, cyclic);
    }

    private static SemanticStatement Retarget(SemanticStatement terminator, int from, int to) =>
        terminator switch
        {
            SemanticStatement.Branch branch => branch with { TargetBlock = to },
            SemanticStatement.ConditionalBranch conditional => conditional with
            {
                TrueBlock = conditional.TrueBlock == from ? to : conditional.TrueBlock,
                FalseBlock = conditional.FalseBlock == from ? to : conditional.FalseBlock
            },
            _ => terminator
        };

    private static Dictionary<int, bool> Intersect(Dictionary<int, bool> left, Dictionary<int, bool> right)
    {
        var result = new Dictionary<int, bool>();
        foreach (var (atom, value) in left)
        {
            if (right.TryGetValue(atom, out var other) && other == value)
            {
                result[atom] = value;
            }
        }

        return result;
    }

    private static bool Same(Dictionary<int, bool> left, Dictionary<int, bool> right) =>
        left.Count == right.Count && left.All(pair => right.TryGetValue(pair.Key, out var value) && value == pair.Value);

    private static void Add<TKey, TValue>(Dictionary<TKey, List<TValue>> map, TKey key, TValue value)
        where TKey : notnull
    {
        if (!map.TryGetValue(key, out var list))
        {
            list = [];
            map[key] = list;
        }

        list.Add(value);
    }
}
