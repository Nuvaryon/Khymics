using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics.Analyst;

namespace Khymics.Decompiler.Semantics;

public sealed record PhiAddressLoadSplittingResult(SemanticMethod Method, int Split);

/// <summary>
/// 撤销 clang 的公共指令下沉：几个前驱各自算出一个地址（<c>&amp;a.Name</c>、<c>&amp;String.Empty</c>……）、汇合块里只做一次
/// <c>ldr x0, [φ]</c>。地址经 φ 汇合后既不是某个对象的字段也不是某个静态字段，读法解不出来，
/// 结构化时还挡住了 return 尾巴的复制。把这次读搬回每个前驱、各读各的地址：
/// <c>x = load(φ(A, B))</c> → 前驱一 <c>x = load(A)</c>、前驱二 <c>x = load(B)</c>。
///
/// 条件全部来自控制流与数据流本身：φ 局部只被这一次读用到、每个前驱恰好给它赋一次值且只通向汇合块、
/// 从那次赋值到汇合块里这次读之间没有写内存或调用（读到的是同一份内存）、方法里没有跳转表（前驱才数得全）。
/// </summary>
public static class PhiAddressLoadSplitting
{
    /// <summary>
    /// 汇合块开头 <c>x = load(p)</c>，p 是 φ、只被这次读用到、至少一路（或一路里按条件选到）是栈帧地址；每个前驱都只通向汇合块。读搬到每个前驱末尾，
    /// 地址换成到达那里的那次定义：定义可以早在调用之前（<c>out</c> 实参的地址算好了才调 TryGetValue），只算地址没有副作用，读的时机没变。
    /// </summary>
    private static PhiAddressLoadSplittingResult SplitFrameAddressLoads(SemanticMethod method)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var mutatedParams = MutatedParameters(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = SemanticFlow.Predecessors(method);
        var uses = new Dictionary<int, int>();
        var defined = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                defined.Add(target.Id);
                Count(value, uses);
            }
            else
            {
                foreach (var root in SemanticExpressionWalk.Roots(statement))
                {
                    Count(root, uses);
                }
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var join in method.Blocks)
        {
            if (join.Statements is not [SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [SemanticExpression.Local address, .. var rest] } load
                } assign, ..]
                || !name.StartsWith("load.", StringComparison.Ordinal)
                || !rest.All(offset => offset is SemanticExpression.Constant)
                || definitions.ContainsKey(address.Id)
                || !defined.Contains(address.Id)
                || uses.GetValueOrDefault(address.Id) != 1
                || !predecessors.TryGetValue(join.Id, out var incoming)
                || incoming.Count < 2
                || !incoming.All(id => blocks[id] is { Statements: [.., SemanticStatement.Branch] } block
                    && !rewritten.ContainsKey(id)
                    && block.ExceptionSuccessors.SequenceEqual(join.ExceptionSuccessors)
                    && ((SemanticStatement.Branch)block.Statements[^1]).TargetBlock == join.Id))
            {
                continue;
            }

            var values = incoming.Select(id => ReachingAddress(id, address.Id, blocks, predecessors)).ToList();
            if (values.Any(value => value is null || !Rematerializable(value, definitions, mutatedParams))
                || !values.Any(value => ChoosesFrameAddress(value!, definitions)))
            {
                continue;
            }

            foreach (var (id, value) in incoming.Zip(values))
            {
                var block = blocks[id];
                rewritten[id] = block with
                {
                    Statements = block.Statements.Insert(
                        block.Statements.Length - 1,
                        new SemanticStatement.Assign(target, load with { Arguments = load.Arguments.SetItem(0, value!) }, assign.Evidence))
                };
            }

            rewritten[join.Id] = join with { Statements = join.Statements.RemoveAt(0) };
        }

        return rewritten.Count == 0
            ? new PhiAddressLoadSplittingResult(method, 0)
            : new PhiAddressLoadSplittingResult(AccessPathFolding.WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block))), rewritten.Count);
    }

    /// <summary>从前驱沿唯一前驱往回找地址局部最后一次赋值；走到分叉（这条路上不止一个定义）为空。</summary>
    private static SemanticExpression? ReachingAddress(
        int start,
        int address,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors)
    {
        var current = start;
        for (var steps = 0; steps < 16; steps++)
        {
            foreach (var statement in blocks[current].Statements.Reverse())
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } && target.Id == address)
                {
                    return value;
                }
            }

            if (!predecessors.TryGetValue(current, out var incoming) || incoming is not [var only])
            {
                return null;
            }

            current = only;
        }

        return null;
    }

    /// <summary>只由单次赋值的局部、未改写的形参、常数算出来：搬到前驱末尾还是同一个值。</summary>
    private static bool Rematerializable(
        SemanticExpression? value,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> mutatedParams) =>
        value is not null
        && SemanticExpressionWalk.All(value).All(node => node switch
        {
            SemanticExpression.Local local => definitions.ContainsKey(local.Id),
            SemanticExpression.Parameter param => !mutatedParams.Contains(param.Index),
            SemanticExpression.Constant or SemanticExpression.Binary or SemanticExpression.Unary => true,
            SemanticExpression.RuntimeIntrinsic { Name: var name } =>
                name is "ptr.add" or "ptr.subtract" or "ptr.sub" or "ssa.select" or "cselect"
                || name.StartsWith("arm64.condition.", StringComparison.Ordinal),
            _ => false
        });

    private static HashSet<int> MutatedParameters(SemanticMethod method)
    {
        var mutated = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(b => b.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter p })
            {
                mutated.Add(p.Index);
            }

            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (node is SemanticExpression.AddressOf { Target: SemanticExpression.Parameter ap })
                {
                    mutated.Add(ap.Index);
                }
                else if (node is SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } call)
                {
                    for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                    {
                        if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef && call.Arguments[i] is SemanticExpression.Parameter rp)
                        {
                            mutated.Add(rp.Index);
                        }
                    }
                }
                else if (node is SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: false } created)
                {
                    for (var i = 0; i < created.Arguments.Length && i < created.ParameterTypes.Length; i++)
                    {
                        if (created.ParameterTypes[i] is TypeConstraint.ManagedByRef && created.Arguments[i] is SemanticExpression.Parameter rp)
                        {
                            mutated.Add(rp.Index);
                        }
                    }
                }
            }
        }

        return mutated;
    }

    private static bool ChoosesFrameAddress(SemanticExpression value, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        AddressForm.Of(value, definitions).IsFrame
        || value is SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select", Arguments: [_, var whenTrue, var whenFalse] }
            && (AddressForm.Of(whenTrue, definitions).IsFrame || AddressForm.Of(whenFalse, definitions).IsFrame);

    /// <summary>IL2CPP_TRACE_PHILOAD=1：每拆一次打一行（汇合块与各前驱的地址）。</summary>
    private static readonly bool Trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_PHILOAD") == "1";

    /// <param name="frameOnly">
    /// 帧逐字节引擎之前那一次：只拆至少一路是栈帧地址（或按条件选到栈帧地址）的。地址进了 φ 就被那个引擎当成「交出去」，整方法的帧事实都没了
    /// （<c>TryGetValue(k, out a) ? a : (TryGetValue(k2, out b) ? b : this.f)</c> 先算地址、汇合后读一次）。
    /// </param>
    public static PhiAddressLoadSplittingResult Apply(SemanticMethod method, bool frameOnly = false, bool allowSelectorDemotion = true)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (method.Blocks.Any(block => block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch)))
        {
            return new PhiAddressLoadSplittingResult(method, 0);
        }

        if (frameOnly)
        {
            return SplitFrameAddressLoads(method);
        }

        var shared = SplitSharedAddressLoads(method);
        if (shared.Split > 0)
        {
            var rest = Apply(shared.Method, frameOnly: false, allowSelectorDemotion: allowSelectorDemotion);
            return new PhiAddressLoadSplittingResult(rest.Method, shared.Split + rest.Split);
        }


        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = new Dictionary<int, List<int>>();
        var exceptionTargets = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block).Distinct())
            {
                if (!predecessors.TryGetValue(successor, out var list))
                {
                    list = [];
                    predecessors[successor] = list;
                }

                list.Add(block.Id);
            }

            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                exceptionTargets.UnionWith(block.ExceptionSuccessors);
            }
        }

        var uses = new Dictionary<int, int>();
        var definitions = new Dictionary<int, List<(int Block, int Index)>>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    if (!definitions.TryGetValue(target.Id, out var list))
                    {
                        list = [];
                        definitions[target.Id] = list;
                    }

                    list.Add((block.Id, index));
                    Count(assign.Value, uses);
                }
                else
                {
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        Count(root, uses);
                    }
                }
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        SemanticBlock Current(int id) => rewritten.GetValueOrDefault(id, blocks[id]);
        var split = 0;
        foreach (var join in method.Blocks)
        {
            if (exceptionTargets.Contains(join.Id)
                || Sources(join.Id, blocks, predecessors, exceptionTargets) is not { Count: >= 2 } incoming)
            {
                continue;
            }

            var statements = Current(join.Id).Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                var statement = statements[index];
                if (statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [SemanticExpression.Local address, ..] } load
                    }
                    || !name.StartsWith("load.", StringComparison.Ordinal))
                {
                    if (!Inert(statement))
                    {
                        break;
                    }

                    continue;
                }

                if (uses.GetValueOrDefault(address.Id) != 1
                    || !definitions.TryGetValue(address.Id, out var sites)
                    || sites.Count != incoming.Count
                    || sites.Select(site => site.Block).Distinct().Count() != sites.Count
                    || !incoming.All(predecessor => sites.Any(site => site.Block == predecessor))
                    || !sites.All(site => Movable(Current(site.Block), site.Index))
                    // 至少一路是对象内部地址（&obj.f）：那才是“各读各的字段”被下沉合并。其余（运行时惰性解析的槽、
                    // 已初始化 / 刚解析出来的二选一）留给认那种汇合形状的趟。
                    || !sites.Any(site => IsInteriorPointer(((SemanticStatement.Assign)Current(site.Block).Statements[site.Index]).Value)))
                {
                    if (!Inert(statement))
                    {
                        break;
                    }

                    continue;
                }

                var assign = (SemanticStatement.Assign)statement;
                if (Trace)
                {
                    Console.Error.WriteLine(
                        $"[phiload] {method.Method} B{join.Id}: {string.Join(" | ", sites.Select(site => SemanticDump.Expression(((SemanticStatement.Assign)Current(site.Block).Statements[site.Index]).Value)))}");
                }

                foreach (var (blockId, siteIndex) in sites)
                {
                    var block = Current(blockId);
                    var definition = (SemanticStatement.Assign)block.Statements[siteIndex];
                    var moved = new SemanticStatement.Assign(
                        assign.Target,
                        load with { Arguments = load.Arguments.SetItem(0, definition.Value) },
                        definition.Evidence);
                    rewritten[blockId] = block with { Statements = block.Statements.SetItem(siteIndex, moved) };
                }

                statements = statements.RemoveAt(index);
                rewritten[join.Id] = Current(join.Id) with { Statements = statements };
                uses[address.Id] = 0;
                split++;
                break;
            }
        }

        if (split == 0)
        {
            if (!allowSelectorDemotion)
            {
                return new PhiAddressLoadSplittingResult(method, 0);
            }

            var demoted = DemoteAddressPhiToSelector(method);
            return demoted.Split > 0 ? demoted : new PhiAddressLoadSplittingResult(method, 0);
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            result.AddBlock(rewritten.GetValueOrDefault(block.Id, block));
        }

        result.CopyMetadataFrom(method, copyDiagnostics: true);

        if (!allowSelectorDemotion)
        {
            return new PhiAddressLoadSplittingResult(result, split);
        }

        var afterDirect = DemoteAddressPhiToSelector(result);
        return afterDirect.Split > 0
            ? new PhiAddressLoadSplittingResult(afterDirect.Method, split + afterDirect.Split)
            : new PhiAddressLoadSplittingResult(result, split);
    }

    /// <summary>
    /// 同一个 φ 地址在汇合块开头被读了几次（AmbientOcclusionComponent.PopulateCommandBuffer 的 Blit：两臂各在帧上拷好两颗
    /// 40 字节的 RenderTargetIdentifier、算好它们的地址，汇合后 <c>ldp q0, q1, [x9]; ldr x9, [x9, #32]</c> 读出来再拷进传参的临时量）。
    /// 下面那条规则要求地址只用一次（把来路里的地址赋值就地换成读）；这里地址只被汇合块开头这几次读用到时，把它们复制到每条来路的
    /// 末尾（跳转之前，来路里的写都已做完），汇合块里删掉。读原本就在整条来路之后执行，中间只隔着空跳板，先后不变；
    /// 之后每条路上读的都是一格具体的帧变量 / 字段。夹在这几次读中间、留在汇合块的语句只能是不改写这些读所读局部的纯赋值。
    /// </summary>
    private static PhiAddressLoadSplittingResult SplitSharedAddressLoads(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = new Dictionary<int, List<int>>();
        var exceptionTargets = new HashSet<int>();
        var uses = new Dictionary<int, int>();
        var definitions = new Dictionary<int, List<(int Block, int Index)>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block).Distinct())
            {
                if (!predecessors.TryGetValue(successor, out var list))
                {
                    predecessors[successor] = list = [];
                }

                list.Add(block.Id);
            }

            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                exceptionTargets.UnionWith(block.ExceptionSuccessors);
            }

            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    if (!definitions.TryGetValue(target.Id, out var sites))
                    {
                        definitions[target.Id] = sites = [];
                    }

                    sites.Add((block.Id, index));
                    Count(value, uses);
                }
                else
                {
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        Count(root, uses);
                    }
                }
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var split = 0;
        foreach (var join in method.Blocks)
        {
            if (exceptionTargets.Contains(join.Id)
                || Sources(join.Id, blocks, predecessors, exceptionTargets) is not { Count: >= 2 } incoming
                || incoming.Any(rewritten.ContainsKey))
            {
                continue;
            }

            // 汇合块开头的一段：经局部地址的读，和夹在中间的纯赋值。
            var leading = new List<(int Index, int Address)>();
            var assignedBefore = new HashSet<int>();
            var spoiled = new HashSet<int>();
            for (var index = 0; index < join.Statements.Length; index++)
            {
                var statement = join.Statements[index];
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local loaded,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [SemanticExpression.Local address, ..] } load
                    }
                    && name.StartsWith("load.", StringComparison.Ordinal))
                {
                    // 读到的局部若在它前面被这一段改写过，挪到来路里就读到了改写前的值。
                    if (SemanticExpressionWalk.All(load).OfType<SemanticExpression.Local>().Any(read => assignedBefore.Contains(read.Id)))
                    {
                        spoiled.Add(address.Id);
                    }

                    leading.Add((index, address.Id));
                    assignedBefore.Add(loaded.Id);
                    continue;
                }

                if (!Inert(statement))
                {
                    break;
                }

                assignedBefore.Add(((SemanticExpression.Local)((SemanticStatement.Assign)statement).Target).Id);
            }

            var moving = leading
                .GroupBy(entry => entry.Address)
                .Where(group => group.Count() >= 2
                    && !spoiled.Contains(group.Key)
                    && uses.GetValueOrDefault(group.Key) == group.Count()
                    && definitions.TryGetValue(group.Key, out var sites)
                    && sites.Count == incoming.Count
                    // 来路块常是放 φ 拷贝的边块（`x4 = 4; goto 汇合`），地址在它上面那块算：沿直线链往上各找到恰好一处。
                    && incoming.All(arm => sites.Count(site => Chain(arm).Contains(site.Block)) == 1)
                    && sites.Any(site => blocks[site.Block].Statements[site.Index] is SemanticStatement.Assign { Value: var value }
                        && (IsInteriorPointer(value) || IsFrameAddress(value) || IsElementAddress(value))))
                .SelectMany(group => group.Select(entry => entry.Index))
                .ToHashSet();
            // 留在汇合块、排在某次挪走的读前面的语句不能读那次读的结果（挪走之后它在来路里就先赋上了）。
            if (moving.Count == 0
                || leading.Any(entry => !moving.Contains(entry.Index) && ReadsMovedTarget(entry.Index))
                || Enumerable.Range(0, leading.Count == 0 ? 0 : leading.Max(entry => entry.Index) + 1)
                    .Where(index => !moving.Contains(index) && leading.All(entry => entry.Index != index))
                    .Any(ReadsMovedTarget))
            {
                continue;
            }

            // 到来路块为止的直线链：来路块本身，往上只要唯一前驱只通向它就接上。
            HashSet<int> Chain(int arm)
            {
                var chain = new HashSet<int> { arm };
                for (var current = arm;
                    chain.Count < 6
                    && predecessors.TryGetValue(current, out var above)
                    && above is [var upper]
                    && !chain.Contains(upper)
                    && SemanticReachability.StatementSuccessors(blocks[upper]).Distinct().Count() == 1;
                    current = upper)
                {
                    chain.Add(upper);
                }

                return chain;
            }

            // 地址算式读到的局部在它之后、到来路块末尾之间被改写过（直线链按块序从定义块走到来路块）。
            bool RewrittenAfter(SemanticExpression value, (int Block, int Index) site, HashSet<int> chain, int arm)
            {
                var read = SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
                var order = new List<int>();
                for (var current = arm; ; current = predecessors[current][0])
                {
                    order.Insert(0, current);
                    if (current == site.Block || !chain.Contains(current) || order.Count > chain.Count)
                    {
                        break;
                    }
                }

                foreach (var blockId in order)
                {
                    var statements = blocks[blockId].Statements;
                    for (var index = blockId == site.Block ? site.Index + 1 : 0; index < statements.Length; index++)
                    {
                        if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var written } }
                            && read.Contains(written))
                        {
                            return true;
                        }
                    }
                }

                return false;
            }

            bool ReadsMovedTarget(int index) =>
                moving.Where(moved => moved > index)
                    .Select(moved => ((SemanticExpression.Local)((SemanticStatement.Assign)join.Statements[moved]).Target).Id)
                    .Any(target => SemanticExpressionWalk.Roots(join.Statements[index])
                        .SelectMany(SemanticExpressionWalk.All)
                        .Any(node => node is SemanticExpression.Local { Id: var read } && read == target));

            var copied = moving.Order().Select(index => join.Statements[index]).ToImmutableArray();
            var addresses = leading.Where(entry => moving.Contains(entry.Index)).Select(entry => entry.Address).ToHashSet();
            foreach (var armId in incoming)
            {
                // 这条路上地址算成了什么：之后到路末没改写它读到的局部、算式是纯的，就把读里的地址局部换成它
                // （地址局部在各路各赋一次，单赋值定义看不见它，帧恢复 / 字段折叠要直接看到 `sp + c`）。
                var chain = Chain(armId);
                var values = new Dictionary<int, SemanticExpression>();
                foreach (var address in addresses)
                {
                    var site = definitions[address].Single(site => chain.Contains(site.Block));
                    var value = ((SemanticStatement.Assign)blocks[site.Block].Statements[site.Index]).Value;
                    if (Pure(value) && !RewrittenAfter(value, site, chain, armId))
                    {
                        values[address] = value;
                    }
                }

                var arm = blocks[armId];
                var placed = copied.Select(statement => values.Count == 0
                    ? statement
                    : SemanticExpressionMap.Map(statement, node =>
                        node is SemanticExpression.Local { Id: var id } && values.TryGetValue(id, out var computed) ? computed : node))
                    .ToImmutableArray();
                rewritten[armId] = arm with { Statements = arm.Statements.InsertRange(arm.Statements.Length - 1, placed) };
            }

            rewritten[join.Id] = join with
            {
                Statements = [.. join.Statements.Where((_, index) => !moving.Contains(index))]
            };
            if (Trace)
            {
                Console.Error.WriteLine($"[phiload] {method.Method} B{join.Id}: 共用地址的 {copied.Length} 次读挪进 {string.Join(",", incoming.Select(arm => "B" + arm))}");
            }

            split++;
        }

        if (split == 0)
        {
            return new PhiAddressLoadSplittingResult(method, 0);
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            result.AddBlock(rewritten.GetValueOrDefault(block.Id, block));
        }

        result.CopyMetadataFrom(method, copyDiagnostics: true);

        return new PhiAddressLoadSplittingResult(result, split);
    }

    /// <summary>帧上一格的地址：<c>sp + c</c> / <c>ptr.add(c, sp)</c>。</summary>
    private static bool IsFrameAddress(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Binary { Operator: "+" } binary =>
                IsStackPointer(binary.Left) && binary.Right is SemanticExpression.Constant
                || IsStackPointer(binary.Right) && binary.Left is SemanticExpression.Constant,
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var first, var second] } =>
                IsStackPointer(first) && second is SemanticExpression.Constant
                || IsStackPointer(second) && first is SemanticExpression.Constant,
            _ => false
        };

    private static bool IsStackPointer(SemanticExpression expression) =>
        expression is SemanticExpression.Local { PreferredName: "sp" };

    private static bool IsInteriorPointer(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: var parts } =>
                parts.Any(part => part.Type is TypeConstraint.ManagedReference)
                && parts.Any(part =>
                    (SemanticConstants.TryInt64(part, out var offset) && offset != 0)
                    || part is SemanticExpression.Local { Type: TypeConstraint.Integer }),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.subtract" or "ptr.sub", Arguments: [var lhs, var rhs] } =>
                (lhs.Type is TypeConstraint.ManagedReference || IsInteriorPointer(lhs))
                && SemanticConstants.TryInt64(rhs, out var subOff)
                && subOff != 0,
            SemanticExpression.RuntimeIntrinsic { Name: "arm64.store_writeback" or "arm64.load_writeback" or "arm64.address_writeback", Arguments: [var wbBase, var wbOff] } =>
                wbBase.Type is TypeConstraint.ManagedReference
                && SemanticConstants.TryInt64(wbOff, out var offset)
                && offset != 0,
            SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right } =>
                left.Type is TypeConstraint.ManagedReference && (SemanticConstants.TryInt64(right, out var offR) && offR != 0 || right is SemanticExpression.Local { Type: TypeConstraint.Integer })
                || right.Type is TypeConstraint.ManagedReference && (SemanticConstants.TryInt64(left, out var offL) && offL != 0 || left is SemanticExpression.Local { Type: TypeConstraint.Integer }),
            SemanticExpression.Binary { Operator: "-", Left: var left, Right: var right } =>
                (left.Type is TypeConstraint.ManagedReference || IsInteriorPointer(left))
                && SemanticConstants.TryInt64(right, out var subOff)
                && subOff != 0,
            _ => false
        };

    /// <summary>
    /// 将「仅在各分支被赋为字段地址（或含字段地址的 ssa.select/字串槽）、且在汇合后仅作为 <c>load.unknown(p)</c> 基址读取」的
    /// 地址 φ 降级为布尔选择器 <c>sel</c> 并在原读取点改写为 <c>ssa.select(sel, load.unknown(addrA), load.unknown(addrB))</c>：
    /// 即使汇合块中在读取之前存在外部调用（如 <c>DOLocalMoveX</c>）或多层嵌套菱形分支，加载仍严格保留在原程序点，零别名假设。
    /// </summary>
    private static PhiAddressLoadSplittingResult DemoteAddressPhiToSelector(SemanticMethod method)
    {
        var singleDefs = SemanticDefinitions.Collect(method);
        var blocksById = method.Blocks.ToDictionary(b => b.Id);
        var preds = SemanticFlow.Predecessors(method);
        var defSites = new Dictionary<int, List<(int Block, int Index)>>();
        var useSites = new Dictionary<int, List<(int Block, int Index)>>();
        var localWriteSites = new Dictionary<int, List<(int Block, int Index)>>();
        var assignCounts = new Dictionary<int, int>();
        var assignValues = new Dictionary<int, List<SemanticExpression>>();
        var expandedBySite = new Dictionary<(int Block, int Index), SemanticExpression>();
        var nonBareLoadUses = new HashSet<int>();
        // 同块内「派生地址赋值 target = ptr.sub(prev, c)」对 prev 的读取：若 target 自身也被降级，则该读取随之消失。
        var derivedAddressUses = new Dictionary<int, HashSet<int>>();
        var bareLoadUses = new HashSet<int>();
        var maxLocal = 0;

        static SemanticExpression ExpandSameBlockAddress(
            SemanticExpression expr,
            Dictionary<int, SemanticExpression> sameBlockAddrs,
            int targetId,
            List<int> expandedRefs)
        {
            if (expr is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.subtract" or "ptr.sub", Arguments: [var lhs, var rhs] } ri)
            {
                var newLhs = lhs is SemanticExpression.Local l && l.Id != targetId && sameBlockAddrs.TryGetValue(l.Id, out var lDef)
                    ? RecordExpand(l.Id, lDef, expandedRefs)
                    : lhs;
                var newRhs = rhs is SemanticExpression.Local r && r.Id != targetId && sameBlockAddrs.TryGetValue(r.Id, out var rDef)
                    ? RecordExpand(r.Id, rDef, expandedRefs)
                    : rhs;
                return ReferenceEquals(newLhs, lhs) && ReferenceEquals(newRhs, rhs)
                    ? expr
                    : ri with { Arguments = [newLhs, newRhs] };
            }

            if (expr is SemanticExpression.Binary { Operator: "+" or "-", Left: var bl, Right: var br } bin)
            {
                var newL = bl is SemanticExpression.Local l && l.Id != targetId && sameBlockAddrs.TryGetValue(l.Id, out var lDef)
                    ? RecordExpand(l.Id, lDef, expandedRefs)
                    : bl;
                var newR = br is SemanticExpression.Local r && r.Id != targetId && sameBlockAddrs.TryGetValue(r.Id, out var rDef)
                    ? RecordExpand(r.Id, rDef, expandedRefs)
                    : br;
                return ReferenceEquals(newL, bl) && ReferenceEquals(newR, br)
                    ? expr
                    : bin with { Left = newL, Right = newR };
            }

            return expr;

            static SemanticExpression RecordExpand(int id, SemanticExpression replacement, List<int> list)
            {
                list.Add(id);
                return replacement;
            }
        }

        foreach (var block in method.Blocks)
        {
            var sameBlockAddrs = new Dictionary<int, SemanticExpression>();
            for (var stmtIdx = 0; stmtIdx < block.Statements.Length; stmtIdx++)
            {
                var statement = block.Statements[stmtIdx];
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var assigned })
                {
                    var expandedRefs = new List<int>();
                    var effectiveAssigned = ExpandSameBlockAddress(assigned, sameBlockAddrs, target.Id, expandedRefs);
                    if (expandedRefs.Count > 0)
                    {
                        expandedBySite[(block.Id, stmtIdx)] = effectiveAssigned;
                        foreach (var refId in expandedRefs)
                        {
                            if (!derivedAddressUses.TryGetValue(refId, out var users))
                            {
                                derivedAddressUses[refId] = users = [];
                            }

                            users.Add(target.Id);
                        }
                    }

                    assignCounts[target.Id] = assignCounts.GetValueOrDefault(target.Id) + 1;
                    if (!assignValues.TryGetValue(target.Id, out var list))
                    {
                        assignValues[target.Id] = list = [];
                    }

                    list.Add(effectiveAssigned);
                    if (!defSites.TryGetValue(target.Id, out var dList))
                    {
                        defSites[target.Id] = dList = [];
                    }

                    dList.Add((block.Id, stmtIdx));
                    if (!localWriteSites.TryGetValue(target.Id, out var wList))
                    {
                        localWriteSites[target.Id] = wList = [];
                    }

                    wList.Add((block.Id, stmtIdx));

                    // 若目标被重新赋值，先清掉块内旧地址映射，再按展开后的地址登记。
                    sameBlockAddrs.Remove(target.Id);
                    foreach (var key in sameBlockAddrs.Keys.ToArray())
                    {
                        if (SemanticExpressionWalk.All(sameBlockAddrs[key]).OfType<SemanticExpression.Local>().Any(l => l.Id == target.Id))
                        {
                            sameBlockAddrs.Remove(key);
                        }
                    }

                    if (IsAddressOrStringSlot(effectiveAssigned))
                    {
                        sameBlockAddrs[target.Id] = effectiveAssigned;
                    }
                }

                foreach (var root in SemanticExpressionWalk.Roots(statement))
                {
                    foreach (var byRefId in SemanticFlow.ByRefLocals(root))
                    {
                        if (!localWriteSites.TryGetValue(byRefId, out var wList))
                        {
                            localWriteSites[byRefId] = wList = [];
                        }

                        wList.Add((block.Id, stmtIdx));
                    }
                }

                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    if (node is SemanticExpression.Local loc && loc.Id < SemanticLocalRenumbering.NestedBase)
                    {
                        maxLocal = Math.Max(maxLocal, loc.Id);
                    }
                }

                var roots = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } a
                    ? [expandedBySite.GetValueOrDefault((block.Id, stmtIdx), a.Value)]
                    : SemanticExpressionWalk.Roots(statement);
                foreach (var root in roots)
                {
                    WalkUses(root, null, block.Id, stmtIdx);
                }
            }
        }

        void WalkUses(SemanticExpression expr, SemanticExpression? parent, int blockId, int stmtIdx)
        {
            if (expr is SemanticExpression.Local loc)
            {
                if (parent is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: var args }
                    && ReferenceEquals(args[0], loc)
                    && (args.Length == 1 || args.Length == 2 && SemanticConstants.TryInt64(args[1], out var z) && z == 0))
                {
                    bareLoadUses.Add(loc.Id);
                    if (!useSites.TryGetValue(loc.Id, out var uList))
                    {
                        useSites[loc.Id] = uList = [];
                    }

                    uList.Add((blockId, stmtIdx));
                }
                else
                {
                    nonBareLoadUses.Add(loc.Id);
                }

                return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expr))
            {
                WalkUses(child, expr, blockId, stmtIdx);
            }
        }

        static bool IsStaticStorageBase(SemanticExpression expr) =>
            expr is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [SemanticExpression.RuntimeIntrinsic { Name: var meta }, SemanticExpression.Constant]
            }
            && meta.StartsWith("metadata.type:", StringComparison.Ordinal);

        static bool IsAddressOrStringSlot(SemanticExpression expr) =>
            IsInteriorPointer(expr)
            || IsStaticStorageBase(expr)
            || expr is SemanticExpression.Field { IsStatic: true }
            || expr is SemanticExpression.Constant { Value: string, Type: TypeConstraint.ManagedReference { Type: { Name: "String", Namespace: "System" } } }
            || expr is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var t, var f] }
                && IsAddressOrStringSlot(t) && IsAddressOrStringSlot(f);

        static bool ContainsInteriorPointer(SemanticExpression expr) =>
            IsInteriorPointer(expr)
            || expr is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var t, var f] }
                && (ContainsInteriorPointer(t) || ContainsInteriorPointer(f));

        // 判定局部 baseId 在候选 φ 地址 pId 的任一定义点到任一使用点之间（不跨过 pId 的再定义）均未被改写。
        bool IsLocalInvariantForPhi(int phiId, int baseId)
        {
            if (singleDefs.ContainsKey(baseId) || assignCounts.GetValueOrDefault(baseId) == 0)
            {
                return true;
            }

            if (!localWriteSites.TryGetValue(baseId, out var writes) || writes.Count == 0)
            {
                return true;
            }

            if (!defSites.TryGetValue(phiId, out var pDefs) || !useSites.TryGetValue(phiId, out var pUses))
            {
                return false;
            }

            var defBlocks = new HashSet<int>(pDefs.Select(d => d.Block));

            var fwd = new HashSet<int>();
            var queue = new Queue<int>();
            foreach (var (dBlock, _) in pDefs)
            {
                foreach (var succ in SemanticReachability.StatementSuccessors(blocksById[dBlock]))
                {
                    if (blocksById.ContainsKey(succ) && fwd.Add(succ) && !defBlocks.Contains(succ))
                    {
                        queue.Enqueue(succ);
                    }
                }
            }

            while (queue.Count > 0)
            {
                var cur = queue.Dequeue();
                foreach (var succ in SemanticReachability.StatementSuccessors(blocksById[cur]))
                {
                    if (blocksById.ContainsKey(succ) && fwd.Add(succ) && !defBlocks.Contains(succ))
                    {
                        queue.Enqueue(succ);
                    }
                }
            }

            // 逆向仅沿未重新定义 phiId 的路径上溯：遇到定义块即止步，不绕回循环回边把下一轮的步进算进当前活跃区间。
            var bwd = new HashSet<int>();
            foreach (var (uBlock, _) in pUses)
            {
                if (defBlocks.Contains(uBlock))
                {
                    continue;
                }

                if (preds.TryGetValue(uBlock, out var incoming))
                {
                    foreach (var pred in incoming)
                    {
                        if (bwd.Add(pred) && !defBlocks.Contains(pred))
                        {
                            queue.Enqueue(pred);
                        }
                    }
                }
            }

            while (queue.Count > 0)
            {
                var cur = queue.Dequeue();
                if (preds.TryGetValue(cur, out var incoming))
                {
                    foreach (var pred in incoming)
                    {
                        if (bwd.Add(pred) && !defBlocks.Contains(pred))
                        {
                            queue.Enqueue(pred);
                        }
                    }
                }
            }

            var minDefInBlock = new Dictionary<int, int>();
            foreach (var (dBlock, dIdx) in pDefs)
            {
                minDefInBlock[dBlock] = minDefInBlock.TryGetValue(dBlock, out var cur) ? Math.Min(cur, dIdx) : dIdx;
            }

            var maxUseInBlock = new Dictionary<int, int>();
            foreach (var (uBlock, uIdx) in pUses)
            {
                maxUseInBlock[uBlock] = maxUseInBlock.TryGetValue(uBlock, out var cur) ? Math.Max(cur, uIdx) : uIdx;
            }

            foreach (var (wBlock, wIdx) in writes)
            {
                if (fwd.Contains(wBlock) && bwd.Contains(wBlock))
                {
                    return false;
                }

                if (minDefInBlock.TryGetValue(wBlock, out var dIdx) && wIdx > dIdx)
                {
                    return false;
                }

                if (maxUseInBlock.TryGetValue(wBlock, out var uIdx) && wIdx < uIdx)
                {
                    return false;
                }
            }

            return true;
        }

        bool StableAndPureAddress(int phiId, SemanticExpression expr) =>
            SemanticExpressionWalk.All(expr).All(node => node switch
            {
                SemanticExpression.Parameter or SemanticExpression.Constant => true,
                SemanticExpression.Field { IsStatic: true } => true,
                SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter } => true,
                SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local l } => IsLocalInvariantForPhi(phiId, l.Id),
                SemanticExpression.Local l => IsLocalInvariantForPhi(phiId, l.Id),
                SemanticExpression.Unary { Operator: "cast" or "int_convert" or "zero_extend" or "sign_extend" or "to_pointer" or "!" } => true,
                SemanticExpression.Binary { Operator: "+" or "-" or "==" or "!=" or "<" or "<=" or ">" or ">=" } => true,
                SemanticExpression.RuntimeIntrinsic ri when IsStaticStorageBase(ri) => true,
                SemanticExpression.RuntimeIntrinsic { Name: var n } =>
                    n is "ptr.add" or "ptr.sub" or "ptr.subtract" or "arm64.store_writeback" or "arm64.load_writeback" or "arm64.address_writeback" or "ssa.select" or "cselect"
                    || n.StartsWith("arm64.condition.", StringComparison.Ordinal)
                    || n.StartsWith("metadata.type:", StringComparison.Ordinal),
                _ => false
            });

        var candidates = new Dictionary<int, (SemanticExpression.Local Selector, List<SemanticExpression> Arms)>();
        foreach (var (id, values) in assignValues)
        {
            if (values.Count < 2
                || !bareLoadUses.Contains(id)
                || nonBareLoadUses.Contains(id)
                || !values.All(v => IsAddressOrStringSlot(v) && StableAndPureAddress(id, v))
                || !values.Any(ContainsInteriorPointer))
            {
                continue;
            }

            var distinct = new List<SemanticExpression>();
            foreach (var v in values)
            {
                if (!distinct.Any(d => SemanticDefinitions.StructurallyEqual(d, v)))
                {
                    distinct.Add(v);
                }
            }

            if (distinct.Count is < 2 or > 8)
            {
                continue;
            }

            // 所有臂都是同常量位移的托管对象内址（如循环里的 `ptr.add(24, arr)` 读长度）属于共同位移提公因式范畴，
            // 由 AddressPhiLoadFolding / LockstepAddressRebasing 处理，不能降级成布尔选择器。
            if (HasCommonReferenceDisplacement(distinct))
            {
                continue;
            }

            var ev = values[0].Evidence;
            TypeConstraint selType = distinct.Count == 2
                ? new TypeConstraint.Integer(1, Signedness.Unsigned, ev)
                : new TypeConstraint.Integer(32, Signedness.Signed, ev);
            var sel = new SemanticExpression.Local(++maxLocal, null, selType, ev);
            candidates[id] = (sel, distinct);
        }

        // 不动点剪枝：若某候选的同块派生地址目标未能成为候选，则该候选仍被原地址语句使用，不能降级。
        var pruned = true;
        while (pruned)
        {
            pruned = false;
            foreach (var id in candidates.Keys.ToArray())
            {
                if (derivedAddressUses.TryGetValue(id, out var users) && users.Any(u => !candidates.ContainsKey(u)))
                {
                    candidates.Remove(id);
                    pruned = true;
                }
            }
        }

        if (candidates.Count == 0)
        {
            return new PhiAddressLoadSplittingResult(method, 0);
        }

        // 若某臂地址含实例字段读（如 this.tierColors），在该定义块捕获进单赋值局部，保证跨调用求值顺序与别名安全。
        var capturedFields = new Dictionary<string, (SemanticExpression.Field Field, SemanticExpression.Local Local)>(StringComparer.Ordinal);
        var blockFieldCaptures = new Dictionary<int, List<(SemanticExpression.Field Field, SemanticExpression.Local Local)>>();
        foreach (var (id, cand) in candidates.ToArray())
        {
            var rewrittenArms = new List<SemanticExpression>(cand.Arms.Count);
            foreach (var arm in cand.Arms)
            {
                var replacedArm = SemanticExpressionMap.Map(arm, node =>
                {
                    if (node is SemanticExpression.Field { IsStatic: false } field)
                    {
                        var key = SemanticDump.Expression(field);
                        if (!capturedFields.TryGetValue(key, out var cap))
                        {
                            cap = (field, new SemanticExpression.Local(++maxLocal, null, field.Type, field.Evidence));
                            capturedFields[key] = cap;
                        }

                        return cap.Local;
                    }

                    return node;
                });
                rewrittenArms.Add(replacedArm);
            }

            candidates[id] = (cand.Selector, rewrittenArms);
        }

        if (capturedFields.Count > 0)
        {
            foreach (var block in method.Blocks)
            {
                var seenKeys = new HashSet<string>(StringComparer.Ordinal);
                for (var stmtIdx = 0; stmtIdx < block.Statements.Length; stmtIdx++)
                {
                    if (block.Statements[stmtIdx] is SemanticStatement.Assign { Target: SemanticExpression.Local t, Value: var rawV }
                        && candidates.ContainsKey(t.Id))
                    {
                        var effV = expandedBySite.GetValueOrDefault((block.Id, stmtIdx), rawV);
                        foreach (var field in SemanticExpressionWalk.All(effV).OfType<SemanticExpression.Field>().Where(f => !f.IsStatic))
                        {
                            var key = SemanticDump.Expression(field);
                            if (capturedFields.TryGetValue(key, out var cap) && seenKeys.Add(key))
                            {
                                if (!blockFieldCaptures.TryGetValue(block.Id, out var capList))
                                {
                                    blockFieldCaptures[block.Id] = capList = [];
                                }

                                capList.Add(cap);
                            }
                        }
                    }
                }
            }
        }

        var split = 0;
        var newBlocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var outStmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var emittedCaptures = false;
            for (var stmtIdx = 0; stmtIdx < block.Statements.Length; stmtIdx++)
            {
                var stmt = block.Statements[stmtIdx];
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local t, Value: var rawV } assign
                    && candidates.TryGetValue(t.Id, out var cand))
                {
                    if (!emittedCaptures && blockFieldCaptures.TryGetValue(block.Id, out var capList))
                    {
                        emittedCaptures = true;
                        foreach (var (capField, capLocal) in capList)
                        {
                            outStmts.Add(new SemanticStatement.Assign(capLocal, capField, capField.Evidence));
                        }
                    }

                    var effV = expandedBySite.GetValueOrDefault((block.Id, stmtIdx), rawV);
                    if (capturedFields.Count > 0)
                    {
                        effV = SemanticExpressionMap.Map(effV, node =>
                            node is SemanticExpression.Field { IsStatic: false } field
                            && capturedFields.TryGetValue(SemanticDump.Expression(field), out var cap)
                                ? cap.Local
                                : node);
                    }

                    var armIndex = cand.Arms.FindIndex(d => SemanticDefinitions.StructurallyEqual(d, effV));
                    object selValue = cand.Arms.Count == 2 ? (object)(armIndex == 0) : armIndex;
                    outStmts.Add(new SemanticStatement.Assign(
                        cand.Selector,
                        new SemanticExpression.Constant(selValue, cand.Selector.Type, assign.Evidence),
                        assign.Evidence));
                    continue;
                }

                var updated = SemanticExpressionRewrite.Statement(stmt, expr =>
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [SemanticExpression.Local p, .. var rest] } load
                        && (rest.Length == 0 || rest.Length == 1 && SemanticConstants.TryInt64(rest[0], out var z) && z == 0)
                        && candidates.TryGetValue(p.Id, out var cand))
                    {
                        split++;
                        if (cand.Arms.Count == 2)
                        {
                            return new SemanticExpression.RuntimeIntrinsic(
                                "ssa.select",
                                [cand.Selector, load with { Arguments = [cand.Arms[0]] }, load with { Arguments = [cand.Arms[1]] }],
                                load.Type,
                                load.Evidence);
                        }

                        var boolType = new TypeConstraint.Integer(1, Signedness.Unsigned, load.Evidence);
                        SemanticExpression chain = load with { Arguments = [cand.Arms[^1]] };
                        for (var armIdx = cand.Arms.Count - 2; armIdx >= 0; armIdx--)
                        {
                            var cond = new SemanticExpression.Binary(
                                "==",
                                cand.Selector,
                                new SemanticExpression.Constant(armIdx, cand.Selector.Type, load.Evidence),
                                boolType,
                                load.Evidence);
                            chain = new SemanticExpression.RuntimeIntrinsic(
                                "ssa.select",
                                [cond, load with { Arguments = [cand.Arms[armIdx]] }, chain],
                                load.Type,
                                load.Evidence);
                        }

                        return chain;
                    }

                    return expr;
                });
                outStmts.Add(updated);
            }

            newBlocks.Add(block with { Statements = outStmts.ToImmutable() });
        }

        return split == 0
            ? new PhiAddressLoadSplittingResult(method, 0)
            : new PhiAddressLoadSplittingResult(AccessPathFolding.WithBlocks(method, newBlocks), split);

        static bool HasCommonReferenceDisplacement(List<SemanticExpression> arms)
        {
            long? sharedOffset = null;
            foreach (var arm in arms)
            {
                if (!TryRefDisplacement(arm, out var offset))
                {
                    return false;
                }

                if (sharedOffset is null)
                {
                    sharedOffset = offset;
                }
                else if (sharedOffset.Value != offset)
                {
                    return false;
                }
            }

            return sharedOffset is not null;

            static bool TryRefDisplacement(SemanticExpression expr, out long offset)
            {
                offset = 0;
                if (expr is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var a, var b] })
                {
                    if (a.Type is TypeConstraint.ManagedReference && SemanticConstants.TryInt64(b, out offset))
                    {
                        return true;
                    }

                    if (b.Type is TypeConstraint.ManagedReference && SemanticConstants.TryInt64(a, out offset))
                    {
                        return true;
                    }
                }
                else if (expr is SemanticExpression.Binary { Operator: "+", Left: var l, Right: var r })
                {
                    if (l.Type is TypeConstraint.ManagedReference && SemanticConstants.TryInt64(r, out offset))
                    {
                        return true;
                    }

                    if (r.Type is TypeConstraint.ManagedReference && SemanticConstants.TryInt64(l, out offset))
                    {
                        return true;
                    }
                }

                return false;
            }
        }
    }

    /// <summary>
    /// 数组里某颗元素的地址：数组（降层常把 <c>arr + 32</c> 也定成数组类型）加上按元素体积放大的下标，同样是对象内部地址。
    /// RopeVisual.GetTangentAt 两路各算 <c>&amp;_pos[i + 1]</c>，汇合后 <c>ldr d0, [φ]; ldr s1, [φ, #8]</c> 读同一颗 Vector3 的 xy 与 z。
    /// </summary>
    private static bool IsElementAddress(SemanticExpression expression) =>
        expression is SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right }
        && (ManagedArrayType.IsArray(left.Type) && IsScaledIndex(right)
            || ManagedArrayType.IsArray(right.Type) && IsScaledIndex(left));

    private static bool IsScaledIndex(SemanticExpression expression) =>
        expression is SemanticExpression.Binary { Operator: "*" or "<<" } scaled
            && (SemanticConstants.TryInt64(scaled.Right, out _) || SemanticConstants.TryInt64(scaled.Left, out _))
        || expression is SemanticExpression.Local { Type: TypeConstraint.Integer };

    private static void Count(SemanticExpression expression, Dictionary<int, int> uses)
    {
        foreach (var item in SemanticExpressionWalk.All(expression))
        {
            if (item is SemanticExpression.Local local)
            {
                uses[local.Id] = uses.GetValueOrDefault(local.Id) + 1;
            }
        }
    }

    /// <summary>
    /// 汇合块真正的来路：前驱若只是一条 goto 的空跳板（且只有一个前驱、不是落地点），就往上再走一层。
    /// 每个来路块都只通向这条链。数不清（来路块还有别的出口、跳板有多个前驱）时返回 null。
    /// </summary>
    /// <param name="throughJoins">
    /// 空跳板有几个前驱时也往上走（各前驱都只通向它）：汇合块里的语句搬空之后它就成了这样的跳板，
    /// 再往下那个汇合块的来路就是它的各个前驱。
    /// </param>
    internal static List<int>? Sources(
        int join,
        Dictionary<int, SemanticBlock> blocks,
        Dictionary<int, List<int>> predecessors,
        HashSet<int> exceptionTargets,
        bool throughJoins = false)
    {
        if (!predecessors.TryGetValue(join, out var direct))
        {
            return null;
        }

        var result = new List<int>();
        var pending = new Stack<(int Block, int Hops)>(direct.Select(predecessor => (predecessor, 0)).Reverse());
        while (pending.Count > 0)
        {
            var (current, hops) = pending.Pop();
            var block = blocks[current];
            if (SemanticReachability.StatementSuccessors(block).Distinct().Count() != 1 || hops > 8)
            {
                return null;
            }

            if (block.Statements is [SemanticStatement.Branch]
                && !exceptionTargets.Contains(current)
                && predecessors.TryGetValue(current, out var above)
                && (above is [_] || throughJoins && above.Count > 1)
                && above.All(item => SemanticReachability.StatementSuccessors(blocks[item]).Distinct().Count() == 1))
            {
                foreach (var item in Enumerable.Reverse(above))
                {
                    pending.Push((item, hops + 1));
                }

                continue;
            }

            result.Add(current);
        }

        return result.Distinct().Count() == result.Count ? result : null;
    }

    /// <summary>地址那次赋值能换成读：它之后到块尾只有不碰内存的局部赋值（块只通向汇合块由 <see cref="Sources"/> 保证）。</summary>
    private static bool Movable(SemanticBlock block, int index)
    {
        for (var next = index + 1; next < block.Statements.Length; next++)
        {
            var statement = block.Statements[next];
            if (statement is SemanticStatement.Branch)
            {
                continue;
            }

            if (!Inert(statement))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>只给局部赋一个不读写内存的值（局部、形参、常量、算术、地址运算）。</summary>
    private static bool Inert(SemanticStatement statement) =>
        statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
        && Pure(value);

    internal static bool Pure(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Unary unary => Pure(unary.Operand),
            SemanticExpression.Binary binary => Pure(binary.Left) && Pure(binary.Right),
            SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic
                when name is "ptr.add" or "ptr.sub" or "ssa.select" or "cselect"
                    || name.StartsWith("arm64.condition.", StringComparison.Ordinal) => intrinsic.Arguments.All(Pure),
            _ => false
        };
}
