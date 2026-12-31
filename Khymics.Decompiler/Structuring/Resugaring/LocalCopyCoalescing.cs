using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 局部拷贝合并：<c>a = b</c> 两侧生命期不相交（交叠处值相同）时并成一个变量，拷贝随之消失。
///
/// 出 SSA 的 φ 拷贝合并（<c>BuildCoalescing</c>）只合「源值只被这条 φ 用一次、定义就在前驱块」的那种；
/// 循环里转手的变量不满足——每条臂末尾 <c>next = cur</c>（源值还有别的读）、latch 上 <c>cur = next</c>，
/// 一个循环变量以两套名字轮流出现，latch 块因此不空，do-while / for 都认不出来，每条臂多出几行搬运。
///
/// 判据是经典的干扰图（Chaitin 式合并）：<c>a</c> 的某次定义之后 <c>b</c> 仍活跃（或反过来）即干扰；
/// 那一刻两者值相同时不算：拷贝 <c>a = b</c>，或 <c>a</c> 得到的常量正是 <c>b</c> 此刻确知的常量（循环头的 φ 初值 <c>i = 0</c> 与
/// 状态机提升字段的初值 <c>h = 0</c>）。两个不干扰的类合并后仍不能与对方任何邻居共存。
/// 并成一个变量的几个局部里恰有一个源码名时整类都叫它（同 <see cref="Semantics.IdentityCopyFolding"/>）：代表按编号取小的，
/// 常常只有寄存器名，按出现顺序起名会把源码名丢掉。
/// 活跃性在语义 CFG 上逐句算。异常只在可能抛出的语句（调用、访问、转换……）处离开受保护块，而且发生在那一句
/// 给目标赋值之前：落地点入口活跃的局部只在这些语句之前算活跃（块里一句都不像会抛时退回整块都算）。
/// 这样 <c>x = Path.Substring(…)</c> 之后不再抛的话，落地点读的旧值与新值不算干扰，各调用点的落地点拷贝
/// （<c>handlerPath = Path</c>）就能并掉，落地点变空、折叠到同一个处理器。
///
/// 按值传入的形参也参与：被拷进局部的形参先在入口物化成一个局部（入口块不是循环头时），合并完若它谁也没并上就
/// 原样换回形参；并上了的，结构化收尾时由 <see cref="ParameterLocalFusion"/> 把代表局部写回形参名。
/// 不参与合并的局部：同 <see cref="LocalWebSplitting"/> 的保守边界（原地修改、按引用、sret、取地址、
/// lambda 捕获、跳转表选择子），入口处就活跃（先读后写）的，以及两侧类型不同的。
/// 只改局部编号、删自拷贝，不改块与边。
/// </summary>
internal static class LocalCopyCoalescing
{
    public static SemanticMethod Apply(SemanticMethod method, ControlFlowGraph graph)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(graph);
        if (!graph.IsValid)
        {
            return method;
        }

        var original = method;
        var entryCopies = MaterializeParameters(ref method, graph);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var candidates = LocalWebSplitting.SplittableLocals(method, graph, pinSelectors: true, pinAllCallIntrinsicArgs: true);
        if (candidates.Count < 2)
        {
            return original;
        }

        var trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_COALESCE") == "1";

        var order = graph.ReachableWithExceptions
            .Where(graph.Nodes.ContainsKey)
            .Where(blocks.ContainsKey)
            .Order()
            .ToArray();
        var types = DefinitionTypes(order, blocks, candidates);
        HashSet<int>? singleUse = null;
        var copies = new List<(int Target, int Source, int Weight)>();
        foreach (var id in order)
        {
            var statements = blocks[id].Statements;
            // 纯 φ 转发边块（仅一条拷贝加无条件跳转）：并掉它能让整块变空、消除多余分支/else 臂，权重高于普通块内拷贝。
            var singleCopyForwarder = statements.Length is 1 or 2
                && statements[^1] is SemanticStatement.Branch
                && statements.Count(item => item is not SemanticStatement.Branch) == 1;
            var weight = singleCopyForwarder ? 3 : 1;
            foreach (var statement in statements)
            {
                if (trace && statement is SemanticStatement.Assign { Target: SemanticExpression.Local copyTarget, Value: SemanticExpression.Local copySource })
                {
                    Console.Error.WriteLine($"[coalesce] B{id} #{copyTarget.Id} = #{copySource.Id} 候选 {candidates.Contains(copyTarget.Id)}/{candidates.Contains(copySource.Id)} 类型 {types.GetValueOrDefault(copyTarget.Id)?.GetType().Name}/{types.GetValueOrDefault(copySource.Id)?.GetType().Name}");
                }

                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.Local source
                    }
                    && target.Id != source.Id
                    // 条件选择的参数臂与另一臂共享结果。合并会把临时结果写回形参，
                    // 并在方法入口引入跨越整段控制流的副本。
                    && !(entryCopies.ContainsKey(source.Id) && singleCopyForwarder
                        && IsValueChoiceArm(graph, id, target.Id))
                    && candidates.Contains(target.Id)
                    && candidates.Contains(source.Id)
                    && types.TryGetValue(target.Id, out var targetType)
                    && types.TryGetValue(source.Id, out var sourceType)
                    && targetType is not null
                    && SameLocalType(targetType, sourceType)
                    && !CanDeferToEdge(id, source.Id))
                {
                    copies.Add((target.Id, source.Id, weight));
                }
            }
        }

        if (copies.Count == 0)
        {
            return original;
        }

        var liveIn = LiveIn(order, graph, blocks, candidates);
        if (liveIn is null)
        {
            return original;
        }

        var neighbors = Interference(order, graph, blocks, candidates, liveIn);
        var enteringLive = liveIn.GetValueOrDefault(graph.EntryBlock) ?? [];
        var parent = new Dictionary<int, int>();
        int Find(int local)
        {
            while (parent.TryGetValue(local, out var next) && next != local)
            {
                local = next;
            }

            return local;
        }

        // 按合并收益动态贪心合并（加权 Chaitin 合并）：优先并掉跨多条边/重复出现以及能清空转发块的拷贝类，
        // 避免任意语句序下先并掉单次循环初值拷贝（如 `i = firstEscape`）而挤掉多条 φ 边（如 `lastWrite = firstEscape`）。
        var affinities = new Dictionary<(int Low, int High), (int Weight, int Order)>();
        for (var i = 0; i < copies.Count; i++)
        {
            var (target, source, weight) = copies[i];
            if (enteringLive.Contains(target) || enteringLive.Contains(source))
            {
                continue;
            }

            var key = target < source ? (target, source) : (source, target);
            if (affinities.TryGetValue(key, out var existing))
            {
                affinities[key] = (existing.Weight + weight, existing.Order);
            }
            else
            {
                affinities[key] = (weight, i);
            }
        }

        var merged = false;
        while (affinities.Count > 0)
        {
            (int Low, int High) bestKey = default;
            var bestWeight = -1;
            var bestOrder = int.MaxValue;
            List<(int Low, int High)>? dead = null;

            foreach (var (key, info) in affinities)
            {
                if (neighbors.TryGetValue(key.Low, out var around) && around.Contains(key.High))
                {
                    dead ??= [];
                    dead.Add(key);
                    if (trace)
                    {
                        Console.Error.WriteLine($"[coalesce] #{key.Low} = #{key.High} 干扰");
                    }

                    continue;
                }

                if (info.Weight > bestWeight || info.Weight == bestWeight && info.Order < bestOrder)
                {
                    bestKey = key;
                    bestWeight = info.Weight;
                    bestOrder = info.Order;
                }
            }

            if (dead is not null)
            {
                foreach (var key in dead)
                {
                    affinities.Remove(key);
                }
            }

            if (bestWeight < 0)
            {
                break;
            }

            var keep = bestKey.Low;
            var drop = bestKey.High;
            affinities.Remove(bestKey);
            parent[drop] = keep;
            var keepNeighbors = Neighbors(neighbors, keep);
            foreach (var other in Neighbors(neighbors, drop))
            {
                var otherNeighbors = Neighbors(neighbors, other);
                otherNeighbors.Remove(drop);
                otherNeighbors.Add(keep);
                keepNeighbors.Add(other);
            }

            neighbors.Remove(drop);

            // 把连向 drop 的其余亲和边重映射到 keep 并累加权重。
            var remap = affinities.Where(entry => entry.Key.Low == drop || entry.Key.High == drop).ToList();
            foreach (var (oldKey, info) in remap)
            {
                affinities.Remove(oldKey);
                var other = oldKey.Low == drop ? oldKey.High : oldKey.Low;
                if (other == keep)
                {
                    continue;
                }

                var newKey = keep < other ? (keep, other) : (other, keep);
                if (affinities.TryGetValue(newKey, out var existing))
                {
                    affinities[newKey] = (existing.Weight + info.Weight, Math.Min(existing.Order, info.Order));
                }
                else
                {
                    affinities[newKey] = info;
                }
            }

            merged = true;
        }

        if (!merged)
        {
            return original;
        }

        // 物化出来的形参局部谁也没并上：换回形参本身，入口那句拷贝随之成了自拷贝。
        var restored = new Dictionary<int, SemanticExpression.Parameter>();
        foreach (var (local, parameter) in entryCopies)
        {
            var root = Find(local);
            if (root == local && !parent.Any(pair => pair.Key != local && Find(pair.Key) == local))
            {
                restored[local] = parameter;
            }
        }

        var classes = parent.Keys.Select(Find).ToHashSet();
        var renamed = Rename(method, local => Find(local), restored, ClassNames(method, classes, Find));
        return DropOverwritten(renamed, graph, classes);

        // Merging a single-use computation with a conditional result turns a choice
        // into an unconditional initializer and an overwrite. Preserve the edge use
        // so the expression inliner can check aliasing and sink it into that arm.
        bool CanDeferToEdge(int block, int source)
        {
            if (graph.Nodes[block] is not { Predecessors: [var edge], NormalSuccessors: [var join] }
                || edge.Kind is not (StructuredEdgeKind.True or StructuredEdgeKind.False)
                || graph.Nodes[join.Target].Predecessors.Length < 2
                || !blocks.TryGetValue(edge.Source, out var predecessor)
                || !predecessor.ExceptionSuccessors.IsDefaultOrEmpty
                || !blocks[block].ExceptionSuccessors.IsDefaultOrEmpty)
                return false;

            if (singleUse is null)
            {
                singleUse = method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All)
                    .OfType<SemanticExpression.Local>().CountBy(l => l.Id)
                    .Where(pair => pair.Value == 2).Select(pair => pair.Key).ToHashSet();
            }
            return singleUse.Contains(source)
                && predecessor.Statements.Any(statement => statement is SemanticStatement.Assign
                    { Target: SemanticExpression.Local local, Value: var value }
                    && local.Id == source
                    && value is not (SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter)
                    && SemanticSubstitution.CannotThrow(value));
        }
    }

    private static bool IsValueChoiceArm(ControlFlowGraph graph, int id, int target)
    {
        if (graph.Nodes[id] is not { Predecessors: [var from], NormalSuccessors: [var to] }
            || from.Kind is not (StructuredEdgeKind.True or StructuredEdgeKind.False)
            || graph.Nodes[to.Target].Predecessors is not { Length: > 1 } incoming)
        {
            return false;
        }

        // 多级分支和短路条件也可形成同一个 φ。每条入边都提供值才保留这个临时局部。
        return incoming.All(edge => edge.Kind == StructuredEdgeKind.Direct
            && graph.Nodes[edge.Source].Block.Statements is
                [.., SemanticStatement.Assign { Target: SemanticExpression.Local result }, SemanticStatement.Branch]
            && result.Id == target);
    }

    /// <summary>
    /// 并成一个变量之后，某个成员的定义可能在被读之前就被另一个成员的定义盖掉（提升字段的初值 <c>i = 0</c> 之后循环头 φ 的
    /// <c>i = 0</c>）：这种只算纯值、之后不再活跃的赋值删掉，留下真正被读的那一次（for 才拿得到紧挨着的初值）。
    /// </summary>
    private static SemanticMethod DropOverwritten(SemanticMethod method, ControlFlowGraph graph, HashSet<int> classes)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var order = graph.ReachableWithExceptions
            .Where(graph.Nodes.ContainsKey)
            .Where(blocks.ContainsKey)
            .Order()
            .ToArray();
        if (classes.Count == 0 || LiveIn(order, graph, blocks, classes) is not { } liveIn)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var id in order)
        {
            var live = LiveOut(graph, id, liveIn);
            var thrown = Thrown(graph, id, liveIn);
            var statements = blocks[id].Statements;
            var anywhere = thrown.Count > 0 && !statements.Any(MayThrow);
            if (anywhere)
            {
                live.UnionWith(thrown);
            }

            var dropped = new HashSet<int>();
            for (var index = statements.Length - 1; index >= 0; index--)
            {
                if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                    && classes.Contains(target.Id)
                    && !live.Contains(target.Id)
                    && Inert(value))
                {
                    dropped.Add(index);
                    continue;
                }

                Step(statements[index], live, classes);
                if (anywhere || MayThrow(statements[index]))
                {
                    live.UnionWith(thrown);
                }
            }

            if (dropped.Count > 0)
            {
                rewritten[id] = blocks[id] with { Statements = [.. statements.Where((_, index) => !dropped.Contains(index))] };
            }
        }

        if (rewritten.Count == 0)
        {
            return method;
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        result.CopyMetadataFrom(method);
        foreach (var block in method.Blocks)
        {
            result.AddBlock(rewritten.GetValueOrDefault(block.Id) ?? block);
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return result;
    }

    /// <summary>合并过的类（代表 → 名字）：类里各局部出现处的名字（寄存器名、占位名不算）恰好一个时取它。</summary>
    private static Dictionary<int, string> ClassNames(SemanticMethod method, HashSet<int> merged, Func<int, int> representative)
    {
        var names = new Dictionary<int, HashSet<string>>();
        foreach (var local in method.Blocks
                     .SelectMany(block => block.Statements)
                     .SelectMany(SemanticExpressionWalk.All)
                     .OfType<SemanticExpression.Local>())
        {
            var root = representative(local.Id);
            if (!merged.Contains(root) || Semantics.IdentityCopyFolding.IsPlaceholderName(local.PreferredName))
            {
                continue;
            }

            if (!names.TryGetValue(root, out var found))
            {
                names[root] = found = new HashSet<string>(StringComparer.Ordinal);
            }

            found.Add(local.PreferredName!);
        }

        return names.Where(pair => pair.Value.Count == 1).ToDictionary(pair => pair.Key, pair => pair.Value.Single());
    }

    /// <summary>
    /// 被拷进局部（<c>x = p</c>）的按值形参在入口物化成局部：入口块开头补 <c>t = p</c>，其余对 p 的读都改读 t。
    /// 跳过 this、按引用传入的、体里被赋过值的、出现在 lambda 里的（lambda 自己的形参可能同号）、当跳转表选择子的；
    /// 入口块有前驱（是循环头）时整体不做。返回物化局部 → 形参。
    /// </summary>
    private static Dictionary<int, SemanticExpression.Parameter> MaterializeParameters(
        ref SemanticMethod method,
        ControlFlowGraph graph)
    {
        var result = new Dictionary<int, SemanticExpression.Parameter>();
        if (!graph.Nodes.TryGetValue(graph.EntryBlock, out var entry)
            || entry.Predecessors.Length > 0
            || !HasBlock(method, method.EntryBlockId))
        {
            return result;
        }

        var copied = new Dictionary<int, SemanticExpression.Parameter>();
        var excluded = new HashSet<int>();
        var dummyLocals = new HashSet<int>();
        var statementsList = method.Blocks.SelectMany(block => block.Statements).ToArray();
        SemanticAliasing.CollectAliased(
            statementsList,
            AliasPinOptions.ForLocalCopyCoalescing,
            dummyLocals,
            excluded,
            excludeLambdaOwnParams: false);

        foreach (var statement in statementsList)
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Parameter assigned }:
                    excluded.Add(assigned.Index);
                    break;
                case SemanticStatement.Assign { Target: var target }
                    when SemanticAliasing.UnwrapInPlaceRoot(target) is SemanticExpression.Parameter assignedRoot:
                    excluded.Add(assignedRoot.Index);
                    break;
                case SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local,
                    Value: SemanticExpression.Parameter source
                }:
                    copied.TryAdd(source.Index, source);
                    break;
            }
        }

        foreach (var node in graph.Nodes.Values)
        {
            if (node.Switch is { } table)
            {
                foreach (var expression in SemanticExpressionWalk.All(table.Selector))
                {
                    if (expression is SemanticExpression.Parameter selector)
                    {
                        excluded.Add(selector.Index);
                    }
                }
            }
        }

        var next = StructuredLocalNumbering.NextOuterId(SemanticLocalCollector.Collect(method));
        var replacements = new Dictionary<int, SemanticExpression.Local>();
        foreach (var (index, parameter) in copied.OrderBy(pair => pair.Key))
        {
            if (index < 0
                || excluded.Contains(index)
                || parameter.Name == "this"
                || parameter.Type is TypeConstraint.ManagedByRef or TypeConstraint.Unknown)
            {
                continue;
            }

            var local = new SemanticExpression.Local(next++, null, parameter.Type, parameter.Evidence);
            replacements[index] = local;
            result[local.Id] = parameter;
        }

        if (replacements.Count == 0)
        {
            return result;
        }

        SemanticExpression Map(SemanticExpression expression) =>
            expression is SemanticExpression.Parameter parameter && replacements.TryGetValue(parameter.Index, out var local)
                ? local
                : expression;

        var rewritten = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        rewritten.CopyMetadataFrom(method);
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.Select(statement => SemanticExpressionRewrite.Statement(statement, Map));
            if (block.Id == method.EntryBlockId)
            {
                statements = replacements
                    .Select(pair => (SemanticStatement)new SemanticStatement.Assign(pair.Value, result[pair.Value.Id], pair.Value.Evidence))
                    .Concat(statements);
            }

            rewritten.AddBlock(block with { Statements = [.. statements] });
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            rewritten.Diagnostics.Add(diagnostic);
        }

        method = rewritten;
        return result;
    }

    private static bool HasBlock(SemanticMethod method, int id)
    {
        foreach (var block in method.Blocks)
        {
            if (block.Id == id)
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 这句会不会把控制交给异常落地点：只搬运局部 / 形参 / 常量、做不会抛的算术与位运算的不会，其余（调用、字段 /
    /// 元素访问、分配、转换、除法……）都按会抛算。
    /// </summary>
    private static bool MayThrow(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign { Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef }, Value: var value } => !Inert(value),
            SemanticStatement.Branch => false,
            SemanticStatement.ConditionalBranch branch => !Inert(branch.Condition),
            SemanticStatement.Return { Value: var value } => value is not null && !Inert(value),
            _ => true
        };

    private static bool Inert(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef }
                or SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef }
                or SemanticExpression.Constant => true,
            SemanticExpression.Unary { Operator: "!" or "~" or "-" or "truncate" or "zero_extend" or "sign_extend" } unary =>
                Inert(unary.Operand),
            SemanticExpression.Binary { Operator: not ("/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un") } binary =>
                Inert(binary.Left) && Inert(binary.Right),
            _ => false
        };

    private static HashSet<int> Neighbors(Dictionary<int, HashSet<int>> neighbors, int local)
    {
        if (!neighbors.TryGetValue(local, out var set))
        {
            set = [];
            neighbors[local] = set;
        }

        return set;
    }

    // 字面量和元数据可能用不同核心库名标识同一引用类型。只对齐程序集名，保留完整类型名和泛型实参。
    private static bool SameLocalType(TypeConstraint left, TypeConstraint? right) =>
        TypeConstraintShape.Same(left, right)
        || left is TypeConstraint.ManagedReference { Type: { } a }
        && right is TypeConstraint.ManagedReference { Type: { } b }
        && TypeKey.SameAssemblyOrCoreLib(a.Assembly, b.Assembly)
        && (a with { Assembly = b.Assembly }).Equals(b);

    /// <summary>同一候选局部在各读写位置类型不一致时记 null，禁止合并。</summary>
    private static Dictionary<int, TypeConstraint?> DefinitionTypes(
        IEnumerable<int> order,
        Dictionary<int, SemanticBlock> blocks,
        HashSet<int> candidates)
    {
        var types = new Dictionary<int, TypeConstraint?>();
        foreach (var id in order)
        {
            foreach (var statement in blocks[id].Statements)
            {
                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    if (expression is not SemanticExpression.Local local || !candidates.Contains(local.Id))
                    {
                        continue;
                    }

                    if (!types.TryGetValue(local.Id, out var known))
                    {
                        types[local.Id] = local.Type;
                    }
                    else if (known is not null && !SameLocalType(known, local.Type))
                    {
                        types[local.Id] = null;
                    }
                }
            }
        }

        return types;
    }

    private static int? DefinedLocal(SemanticStatement statement) =>
        statement is SemanticStatement.Assign { Target: SemanticExpression.Local target }
            ? target.Id
            : null;

    private static IEnumerable<int> ExceptionTargets(ControlFlowGraph graph, int block) =>
        graph.Nodes[block].Successors
            .Where(edge => edge.Kind == StructuredEdgeKind.Exception)
            .Select(edge => edge.Target);

    private static IEnumerable<int> NormalTargets(ControlFlowGraph graph, int block) =>
        graph.Nodes[block].Successors
            .Where(edge => edge.Kind != StructuredEdgeKind.Exception)
            .Select(edge => edge.Target);

    /// <summary>块入口的活跃候选局部（异常落地点的入口活跃集在受保护块内处处活跃）。迭代不收敛时返回 null。</summary>
    private static Dictionary<int, HashSet<int>>? LiveIn(
        int[] order,
        ControlFlowGraph graph,
        Dictionary<int, SemanticBlock> blocks,
        HashSet<int> candidates)
    {
        var liveIn = order.ToDictionary(id => id, _ => new HashSet<int>());
        for (var round = 0; round < 256; round++)
        {
            var changed = false;
            for (var position = order.Length - 1; position >= 0; position--)
            {
                var id = order[position];
                var live = LiveOut(graph, id, liveIn);
                var thrown = Thrown(graph, id, liveIn);
                var statements = blocks[id].Statements;
                var anywhere = thrown.Count > 0 && !statements.Any(MayThrow);
                if (anywhere)
                {
                    live.UnionWith(thrown);
                }

                for (var index = statements.Length - 1; index >= 0; index--)
                {
                    Step(statements[index], live, candidates);
                    if (anywhere || MayThrow(statements[index]))
                    {
                        live.UnionWith(thrown);
                    }
                }

                if (!live.SetEquals(liveIn[id]))
                {
                    liveIn[id] = live;
                    changed = true;
                }
            }

            if (!changed)
            {
                return liveIn;
            }
        }

        return null;
    }

    private static HashSet<int> LiveOut(ControlFlowGraph graph, int block, Dictionary<int, HashSet<int>> liveIn)
    {
        var live = new HashSet<int>();
        foreach (var target in NormalTargets(graph, block))
        {
            if (liveIn.TryGetValue(target, out var set))
            {
                live.UnionWith(set);
            }
        }

        return live;
    }

    private static HashSet<int> Thrown(ControlFlowGraph graph, int block, Dictionary<int, HashSet<int>> liveIn)
    {
        var live = new HashSet<int>();
        foreach (var target in ExceptionTargets(graph, block))
        {
            if (liveIn.TryGetValue(target, out var set))
            {
                live.UnionWith(set);
            }
        }

        return live;
    }

    /// <summary>逆着一条语句走一步：先去掉它定义的，再加上它读的。</summary>
    private static void Step(SemanticStatement statement, HashSet<int> live, HashSet<int> candidates)
    {
        if (DefinedLocal(statement) is { } defined)
        {
            live.Remove(defined);
        }

        foreach (var read in LocalWebSplitting.ReadLocals(statement))
        {
            if (candidates.Contains(read))
            {
                live.Add(read);
            }
        }
    }

    /// <summary>
    /// 干扰边：每次定义 <c>a</c> 之后仍活跃的 <c>b</c>；拷贝 <c>a = b</c> 不连 <c>a</c>–<c>b</c>，也不连和 <c>b</c> 同值的局部（<see cref="CopyValues"/>）：
    /// 寄存器分配把一个值转手几次（<c>c = a; d = a; … e = a; e = d; a = e</c>）时，这几个名字活跃区间互相重叠，值却一直是同一个。
    /// 入口活跃的局部彼此相连（它们都在入口处“被定义”为各自的进入值）。
    /// </summary>
    private static Dictionary<int, HashSet<int>> Interference(
        int[] order,
        ControlFlowGraph graph,
        Dictionary<int, SemanticBlock> blocks,
        HashSet<int> candidates,
        Dictionary<int, HashSet<int>> liveIn)
    {
        var neighbors = new Dictionary<int, HashSet<int>>();
        void Edge(int a, int b)
        {
            if (a == b)
            {
                return;
            }

            Neighbors(neighbors, a).Add(b);
            Neighbors(neighbors, b).Add(a);
        }

        var constantsIn = ConstantsIn(order, graph, blocks, candidates);
        var copyValues = CopyValues(order, graph, blocks, candidates, liveIn);
        foreach (var id in order)
        {
            var live = LiveOut(graph, id, liveIn);
            var thrown = Thrown(graph, id, liveIn);
            var statements = blocks[id].Statements;
            var anywhere = thrown.Count > 0 && !statements.Any(MayThrow);
            if (anywhere)
            {
                live.UnionWith(thrown);
            }

            // 各定义之后确知的常量（只在定义得到常量的那几句留一份）。
            var known = new Dictionary<int, SemanticExpression.Constant>(constantsIn?.GetValueOrDefault(id) ?? []);
            var after = new Dictionary<int, Dictionary<int, SemanticExpression.Constant>>();
            for (var index = 0; index < statements.Length; index++)
            {
                Track(statements[index], known, candidates);
                if (DefinedLocal(statements[index]) is { } assigned && known.ContainsKey(assigned))
                {
                    after[index] = new Dictionary<int, SemanticExpression.Constant>(known);
                }
            }

            for (var index = statements.Length - 1; index >= 0; index--)
            {
                var statement = statements[index];
                if (DefinedLocal(statement) is { } defined && candidates.Contains(defined))
                {
                    var copied = statement is SemanticStatement.Assign { Value: SemanticExpression.Local source }
                        ? source.Id
                        : (int?)null;
                    var values = after.GetValueOrDefault(index);
                    foreach (var other in live)
                    {
                        if (other != copied
                            && !(copied is { } from && copyValues.TryGetValue(from, out var value) && copyValues.GetValueOrDefault(other, -1) == value)
                            && !(values is not null && values.TryGetValue(other, out var theirs) && SameConstant(values[defined], theirs)))
                        {
                            Edge(defined, other);
                        }
                    }
                }

                Step(statement, live, candidates);
                if (anywhere || MayThrow(statement))
                {
                    live.UnionWith(thrown);
                }
            }
        }

        var entering = liveIn.GetValueOrDefault(graph.EntryBlock) ?? [];
        foreach (var a in entering)
        {
            foreach (var b in entering)
            {
                Edge(a, b);
            }
        }

        return neighbors;
    }

    /// <summary>
    /// 拷贝网上每个局部装的是哪一个值（根局部的编号）：乐观地算，所有定义都是拷贝、来源都是同一个值的局部就是那个值；有别的定义的局部自己是根。
    /// 根重新算了一次（不是从同一个值抄来的定义）时还有同值的局部活着，那个局部装的是上一次的值：这一网都不算（经典的丢拷贝问题）。没有同伴的局部不出现。
    /// </summary>
    private static Dictionary<int, int> CopyValues(
        int[] order,
        ControlFlowGraph graph,
        Dictionary<int, SemanticBlock> blocks,
        HashSet<int> candidates,
        Dictionary<int, HashSet<int>> liveIn)
    {
        var sources = new Dictionary<int, HashSet<int>>();
        var roots = new HashSet<int>();
        foreach (var id in order)
        {
            foreach (var statement in blocks[id].Statements)
            {
                if (DefinedLocal(statement) is not { } defined || !candidates.Contains(defined))
                {
                    continue;
                }

                if (statement is SemanticStatement.Assign { Value: SemanticExpression.Local source } && candidates.Contains(source.Id))
                {
                    if (source.Id != defined)
                    {
                        if (!sources.TryGetValue(defined, out var from))
                        {
                            sources[defined] = from = [];
                        }

                        from.Add(source.Id);
                    }
                }
                else
                {
                    roots.Add(defined);
                }
            }
        }

        if (sources.Count == 0)
        {
            return [];
        }

        var values = new Dictionary<int, int>();
        foreach (var root in roots)
        {
            values[root] = root;
        }

        // 只往下走：未知 → 某个值 → 自己是根，所以一定收敛。
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (local, from) in sources)
            {
                if (roots.Contains(local))
                {
                    continue;
                }

                int? met = null;
                var conflict = false;
                foreach (var source in from)
                {
                    if (values.TryGetValue(source, out var value))
                    {
                        conflict |= met is { } seen && seen != value;
                        met = value;
                    }
                }

                if (conflict)
                {
                    roots.Add(local);
                    values[local] = local;
                    changed = true;
                }
                else if (met is { } only && values.GetValueOrDefault(local, -1) != only)
                {
                    values[local] = only;
                    changed = true;
                }
            }
        }

        // 根的每次重新计算：同值的局部不能还活着。
        var stale = new HashSet<int>();
        foreach (var id in order)
        {
            var live = LiveOut(graph, id, liveIn);
            var thrown = Thrown(graph, id, liveIn);
            var statements = blocks[id].Statements;
            var anywhere = thrown.Count > 0 && !statements.Any(MayThrow);
            if (anywhere)
            {
                live.UnionWith(thrown);
            }

            for (var index = statements.Length - 1; index >= 0; index--)
            {
                var statement = statements[index];
                // 抄来的也可能是新值：根局部从别的值抄（`i = next`）同样算重新计算，只有从同一个值抄才不是。
                if (DefinedLocal(statement) is { } defined
                    && values.TryGetValue(defined, out var value)
                    && !(statement is SemanticStatement.Assign { Value: SemanticExpression.Local copiedFrom } && values.GetValueOrDefault(copiedFrom.Id, -1) == value)
                    && live.Any(other => other != defined && values.GetValueOrDefault(other, -1) == value))
                {
                    stale.Add(value);
                }

                Step(statement, live, candidates);
                if (anywhere || MayThrow(statement))
                {
                    live.UnionWith(thrown);
                }
            }
        }

        return values.Where(pair => !stale.Contains(pair.Value)).ToDictionary(pair => pair.Key, pair => pair.Value);
    }

    /// <summary>
    /// 每块入口各候选局部确知的常量：可达的前驱出口都是同一个常量才算；异常落地点一律不知道。没有前驱的入口块什么都不知道；
    /// 入口块是循环头时，在它开头活着的局部在方法入口就活着，早已不是候选，从回边带来的值没人用得上。
    /// 只有赋常量、拷贝确知常量的局部会留下值。迭代不收敛时返回 null（谁的值都不知道）。
    /// </summary>
    private static Dictionary<int, Dictionary<int, SemanticExpression.Constant>>? ConstantsIn(
        int[] order,
        ControlFlowGraph graph,
        Dictionary<int, SemanticBlock> blocks,
        HashSet<int> candidates)
    {
        var outs = new Dictionary<int, Dictionary<int, SemanticExpression.Constant>>();
        var ins = new Dictionary<int, Dictionary<int, SemanticExpression.Constant>>();
        for (var round = 0; round < 256; round++)
        {
            var changed = false;
            foreach (var id in order)
            {
                var predecessors = graph.Nodes[id].Predecessors;
                Dictionary<int, SemanticExpression.Constant>? state = null;
                if (predecessors.All(edge => edge.Kind != StructuredEdgeKind.Exception))
                {
                    // 还没算出出口的前驱先不管（乐观初值），收敛时都已算到。
                    foreach (var edge in predecessors)
                    {
                        if (!outs.TryGetValue(edge.Source, out var incoming))
                        {
                            continue;
                        }

                        state = state is null
                            ? new Dictionary<int, SemanticExpression.Constant>(incoming)
                            : state.Where(pair => incoming.TryGetValue(pair.Key, out var other) && SameConstant(pair.Value, other))
                                .ToDictionary(pair => pair.Key, pair => pair.Value);
                    }
                }

                state ??= [];
                ins[id] = new Dictionary<int, SemanticExpression.Constant>(state);
                foreach (var statement in blocks[id].Statements)
                {
                    Track(statement, state, candidates);
                }

                if (!outs.TryGetValue(id, out var previous) || !SameState(previous, state))
                {
                    outs[id] = state;
                    changed = true;
                }
            }

            if (!changed)
            {
                return ins;
            }
        }

        return null;
    }

    private static bool SameState(
        Dictionary<int, SemanticExpression.Constant> left,
        Dictionary<int, SemanticExpression.Constant> right) =>
        left.Count == right.Count
        && left.All(pair => right.TryGetValue(pair.Key, out var other) && SameConstant(pair.Value, other));

    /// <summary>顺着一条语句更新确知常量：赋常量或拷贝确知常量的候选局部得到那个值，别的定义让它不再确知。</summary>
    private static void Track(SemanticStatement statement, Dictionary<int, SemanticExpression.Constant> known, HashSet<int> candidates)
    {
        if (DefinedLocal(statement) is not { } defined || !candidates.Contains(defined))
        {
            return;
        }

        var value = statement switch
        {
            SemanticStatement.Assign { Value: SemanticExpression.Constant constant } => constant,
            SemanticStatement.Assign { Value: SemanticExpression.Local source } => known.GetValueOrDefault(source.Id),
            _ => null
        };
        if (value is null)
        {
            known.Remove(defined);
        }
        else
        {
            known[defined] = value;
        }
    }

    /// <summary>同一个值：浮点按位，整数按精确数值（不把 char 混成 int，不把 -1L 混成 ulong.MaxValue），其余（null、字符串）按值相等。</summary>
    private static bool SameConstant(SemanticExpression.Constant left, SemanticExpression.Constant right) =>
        (left.Value, right.Value) switch
        {
            (float a, float b) => BitConverter.SingleToInt32Bits(a) == BitConverter.SingleToInt32Bits(b),
            (double a, double b) => BitConverter.DoubleToInt64Bits(a) == BitConverter.DoubleToInt64Bits(b),
            (float or double, _) or (_, float or double) => false,
            (sbyte or byte or short or ushort or int or uint or long or ulong,
             sbyte or byte or short or ushort or int or uint or long or ulong) =>
                TryNumericInteger(left.Value, out var x) && TryNumericInteger(right.Value, out var y) && x == y,
            (var a, var b) => Equals(a, b)
        };

    private static bool TryNumericInteger(object? value, out decimal numeric)
    {
        switch (value)
        {
            case ulong u:
                numeric = u;
                return true;
            case long s:
                numeric = s;
                return true;
            case uint u:
                numeric = u;
                return true;
            case int s:
                numeric = s;
                return true;
            case ushort u:
                numeric = u;
                return true;
            case short s:
                numeric = s;
                return true;
            case byte u:
                numeric = u;
                return true;
            case sbyte s:
                numeric = s;
                return true;
            default:
                numeric = 0m;
                return false;
        }
    }

    private static SemanticMethod Rename(
        SemanticMethod method,
        Func<int, int> representative,
        IReadOnlyDictionary<int, SemanticExpression.Parameter> restored,
        IReadOnlyDictionary<int, string> names)
    {
        SemanticExpression Map(SemanticExpression expression) =>
            expression is SemanticExpression.Local local
                ? restored.TryGetValue(local.Id, out var parameter)
                    ? parameter
                    : representative(local.Id) is var id
                        && names.GetValueOrDefault(id, local.PreferredName!) is var name
                        && (id != local.Id || name != local.PreferredName)
                        ? local with { Id = id, PreferredName = name }
                        : expression
                : expression;

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        result.CopyMetadataFrom(method);
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = SemanticExpressionRewrite.Statement(statement, Map);
                if (next is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.Local source
                    }
                    && target.Id == source.Id
                    || next is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Parameter assigned,
                        Value: SemanticExpression.Parameter read
                    }
                    && assigned.Index == read.Index)
                {
                    changed = true;
                    continue;
                }

                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            result.AddBlock(changed ? block with { Statements = statements.ToImmutable() } : block);
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return result;
    }
}
