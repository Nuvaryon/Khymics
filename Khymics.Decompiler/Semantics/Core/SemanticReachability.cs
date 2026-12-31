using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 语义块之间的可达关系。折叠类的 pass 都会把某条分支改成直落，被跳过的块随之不可达；
/// 留着它们，结构化阶段会照实报成"不可达"，把一次成功的折叠记成一处缺口。
/// </summary>
public static class SemanticReachability
{
    private static readonly AsyncLocal<JumpTableRegistry?> CurrentJumpTables = new();

    /// <summary>
    /// 分析一个方法期间可用的跳转表登记（管线在语义阶段入口设置，返回值释放时还原）。间接分支的目标按 <c>br</c> 指令地址从这里取；
    /// 语义阶段中间的趟不改 case 目标的块号（新块都用新号，降层建表时和收尾的空跳板折叠才改登记），所以按表算后继是准的。
    /// </summary>
    public static IDisposable UseJumpTables(JumpTableRegistry? registry)
    {
        var previous = CurrentJumpTables.Value;
        CurrentJumpTables.Value = registry;
        return new Restore(previous);
    }

    private sealed class Restore(JumpTableRegistry? previous) : IDisposable
    {
        public void Dispose() => CurrentJumpTables.Value = previous;
    }

    /// <summary>当前方法的跳转表登记；不在语义阶段里（单元测试直接调趟、结构化阶段）时为 null。</summary>
    internal static JumpTableRegistry? CurrentRegistry => CurrentJumpTables.Value;

    /// <summary>
    /// 使用新的基本块序列重建 <see cref="SemanticMethod"/>，并完整复制局部符号表、落地点、ABI 与诊断等元数据。
    /// </summary>
    public static SemanticMethod WithBlocks(SemanticMethod method, IEnumerable<SemanticBlock> blocks)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(blocks);
        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in blocks)
        {
            result.AddBlock(block);
        }

        result.CopyMetadataFrom(method, copyDiagnostics: true);
        return result;
    }

    /// <summary>
    /// 换掉改写过的块，并丢掉因此不可达的块。
    /// </summary>
    public static SemanticMethod KeepReachable(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> rewritten)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(rewritten);
        var blocks = method.Blocks
            .Select(block => rewritten.GetValueOrDefault(block.Id, block))
            .ToDictionary(block => block.Id);

        // 间接分支的后继不在语句里：按登记的跳转表取。查不到表（或表里的目标块不在方法里）时无从判断可达性，
        // 一个块都不敢删。查不到时死块会一直留到结构化，全方法扫描的趟（解引用集、赋值次数、定型）都被死代码带偏
        // （JValue.WriteToAsync：拆开的尾调用留下的旧汇合块让 castclass 的判空看着像被解引用过的值，InvalidCast 检查被删）。
        var indirect = method.Blocks
            .SelectMany(block => block.Statements)
            .Any(statement => statement is SemanticStatement.IndirectBranch);
        var tables = indirect ? TableSuccessors(blocks) : null;
        var reachable = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(method.EntryBlockId);
        while (pending.TryPop(out var current))
        {
            if (!reachable.Add(current) || !blocks.TryGetValue(current, out var block))
            {
                continue;
            }

            foreach (var successor in Successors(block).Concat(tables?.GetValueOrDefault(block.Id) ?? []))
            {
                pending.Push(successor);
            }
        }

        indirect &= tables is null;

        var result = new SemanticMethod(
            method.Method,
            method.IsStatic,
            method.ReturnType,
            method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks
            .Where(block => indirect || reachable.Contains(block.Id)))
        {
            result.AddBlock(blocks[block.Id]);
        }

        result.CopyMetadataFrom(method, copyDiagnostics: true);
        return result;
    }

    /// <summary>
    /// 穿过只做拷贝的块，返回真正汇合的那个块。
    ///
    /// SSA 消解会在每条 φ 边上插一个只有赋值加一次直落的块，所以「同一个汇合点」在语义 IR
    /// 里是两个不同的块号。跳过这些记账块才能判断两条路是否真的汇到一处。
    /// </summary>
    public static int Converge(IReadOnlyDictionary<int, SemanticBlock> blocks, int entry)
    {
        ArgumentNullException.ThrowIfNull(blocks);
        var current = entry;
        var visited = new HashSet<int>();
        while (visited.Add(current)
            && blocks.TryGetValue(current, out var block)
            && block.ExceptionSuccessors.IsEmpty
            && block.Statements.LastOrDefault() is SemanticStatement.Branch jump
            && block.Statements[..^1].All(statement => statement is SemanticStatement.Assign))
        {
            current = jump.TargetBlock;
        }

        return current;
    }

    /// <summary>
    /// 只沿语句后继（不含 LSDA 异常边）从入口能走到的块。
    /// finally 的异常 cookie 会在落地点再赋一次，那些赋值不能拿来判断成功路径。
    /// </summary>
    public static HashSet<int> StatementReachable(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var indirect = IndirectTargets(method);
        var reachable = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(method.EntryBlockId);
        while (pending.TryPop(out var current))
        {
            if (!reachable.Add(current) || !blocks.TryGetValue(current, out var block))
            {
                continue;
            }

            foreach (var successor in StatementSuccessors(block).Concat(IndirectSuccessors(block, indirect)))
            {
                pending.Push(successor);
            }
        }

        return reachable;
    }

    /// <summary>
    /// 往回看「后面还有没有人读」用的后继表：跳转表的目标不在语句里，也可能和别的路共用，这里说不清它去哪，只能算哪儿都到得了。
    /// 漏掉的话各个 case 里的读都看不见，switch 之前写进帧的值全成了死写（BlockDefenders TranslateMoveAction.OnUpdate）。
    /// </summary>
    internal static Dictionary<int, int[]> LivenessSuccessors(IEnumerable<SemanticBlock> blocks)
    {
        var all = blocks.ToList();
        var everywhere = all.Select(block => block.Id).ToArray();
        return all.ToDictionary(
            block => block.Id,
            block => block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch)
                ? everywhere
                : Successors(block).Distinct().ToArray());
    }

    /// <summary>
    /// 间接分支（跳转表 switch）的目标不在语句里：没有语句前驱、又不是异常落地点的块只可能经它到达，都算作它的后继。
    /// 不这样算，只经 switch 才到得了的各个 case 块（和它们之后、回边之前的块）全被当成不可达，块里的赋值从定义表里漏掉——
    /// SVG.ParsePathSegment 的 do-while 里 switch 之后的 <c>index2 += 6</c> 漏掉，循环变量只剩初值 0，
    /// <c>list[5 + index2]</c> 被常数折叠成 <c>list[5]</c>（错码）。
    /// </summary>
    internal static List<int> IndirectTargets(SemanticMethod method)
    {
        if (!method.Blocks.Any(block => block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch)))
        {
            return [];
        }

        // 登记表认得出每一处间接分支时用表里的目标：没有前驱的死块（拆调用 / 拆检查留下的旧汇合块）不是 case。
        if (TableSuccessors(method.Blocks.ToDictionary(block => block.Id)) is { } tables)
        {
            return [.. tables.Values.SelectMany(targets => targets).Distinct()];
        }

        var targeted = new HashSet<int> { method.EntryBlockId };
        foreach (var block in method.Blocks)
        {
            targeted.UnionWith(StatementSuccessors(block));
            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                targeted.UnionWith(block.ExceptionSuccessors);
            }
        }

        return [.. method.Blocks.Select(block => block.Id).Where(id => !targeted.Contains(id))];
    }

    /// <summary>
    /// 每个间接分支块按登记表的 case 目标。有一处间接分支查不到唯一的表、或表里有目标块不在方法里时为 null。
    /// </summary>
    private static Dictionary<int, int[]>? TableSuccessors(IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        if (CurrentJumpTables.Value is not { } registry)
        {
            return null;
        }

        var ids = blocks.Keys.ToHashSet();
        var result = new Dictionary<int, int[]>();
        foreach (var block in blocks.Values)
        {
            if (block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch))
            {
                if (SemanticJumpTables.Targets(block, registry, ids) is not { Count: > 0 } targets)
                {
                    return null;
                }

                result[block.Id] = [.. targets];
            }
        }

        return result;
    }

    private static IEnumerable<int> IndirectSuccessors(SemanticBlock block, List<int> targets) =>
        targets.Count > 0 && block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch) ? targets : [];

    /// <summary>
    /// 赋值会影响成功路径的块：<see cref="StatementReachable"/> 再加上只经异常边可达、却沿语句后继又汇回成功路径的块。
    /// 落地点里只是再抛 / resume 的 cookie 写不进来；但 il2cpp 的 finally 常是落地点先写
    /// <c>__last_unhandled_exception</c> 再跳进与正常路共用的 F 和 <c>if (ex) 再抛</c> 检查——那次写就到得了检查，
    /// 漏掉它会把检查当成恒假折掉，异常路改成正常返回。
    /// </summary>
    public static HashSet<int> AssignmentReachable(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var reachable = StatementReachable(method);
        var live = Reachable(method);
        var predecessors = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            if (!live.Contains(block.Id))
            {
                continue;
            }

            foreach (var successor in StatementSuccessors(block))
            {
                if (!predecessors.TryGetValue(successor, out var list))
                {
                    list = [];
                    predecessors[successor] = list;
                }

                list.Add(block.Id);
            }
        }

        var pending = new Stack<int>(reachable);
        var result = new HashSet<int>(reachable);
        while (pending.TryPop(out var current))
        {
            if (!predecessors.TryGetValue(current, out var list))
            {
                continue;
            }

            foreach (var predecessor in list)
            {
                if (result.Add(predecessor))
                {
                    pending.Push(predecessor);
                }
            }
        }

        return result;
    }

    /// <summary>
    /// 连只经异常边可达的块（catch 处理器里以 throw 收尾、不汇回成功路径的那些）一起：问的是处理器自己里面的到达定义时用它。
    /// <see cref="AssignmentReachable"/> 只收会影响成功路径的块，处理器体里的定义在它眼里全「到不了」。
    /// </summary>
    public static HashSet<int> WithHandlers(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        return Reachable(method);
    }

    /// <summary>沿语句后继、间接分支可能的目标与 LSDA 异常边从入口能走到的块。</summary>
    private static HashSet<int> Reachable(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var indirect = IndirectTargets(method);
        var reachable = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(method.EntryBlockId);
        while (pending.TryPop(out var current))
        {
            if (!reachable.Add(current) || !blocks.TryGetValue(current, out var block))
            {
                continue;
            }

            foreach (var successor in Successors(block).Concat(IndirectSuccessors(block, indirect)))
            {
                pending.Push(successor);
            }
        }

        return reachable;
    }

    public static IEnumerable<int> Successors(SemanticBlock block)
    {
        ArgumentNullException.ThrowIfNull(block);
        foreach (var successor in StatementSuccessors(block))
        {
            yield return successor;
        }

        if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
        {
            foreach (var successor in block.ExceptionSuccessors)
            {
                yield return successor;
            }
        }
    }

    /// <summary>
    /// 语句里的显式后继，不含 LSDA 异常边。接口派发 / 类型检查这类「内联运行时循环」
    /// 收集子图时必须走这个：try 里的 <c>call.unknown</c> 几乎总会挂一条落地点，
    /// 把落地点算进区域就会把 foreach 的 MoveNext 误判成不纯。
    /// 间接分支（跳转表 switch）的 case 目标按语义阶段的登记表算进来：语义层的分析都经这里取后继，
    /// 不算的话 case 块在每个前向分析里都「走不到」，和普通路汇合的块又少了经 case 进来的前驱——
    /// must 分析在汇合处只取了一侧的事实（StartAnimation 的出参区、各 case 里写的帧格）。
    /// 不在语义阶段（没有登记表）或认不出那张表时照旧只给语句里写明的边。
    /// </summary>
    public static IEnumerable<int> StatementSuccessors(SemanticBlock block)
    {
        ArgumentNullException.ThrowIfNull(block);
        foreach (var statement in block.Statements)
        {
            switch (statement)
            {
                case SemanticStatement.Branch branch:
                    yield return branch.TargetBlock;
                    break;
                case SemanticStatement.ConditionalBranch branch:
                    yield return branch.TrueBlock;
                    yield return branch.FalseBlock;
                    break;
                case SemanticStatement.IndirectBranch indirect
                    when !s_noTableEdges
                        && CurrentJumpTables.Value is { } registry
                        && SemanticJumpTables.Registered(indirect, registry) is { } targets:
                    foreach (var target in targets)
                    {
                        yield return target;
                    }

                    break;
            }
        }
    }

    /// <summary>
    /// 按节点引用把选中的表达式换掉（自顶向下）。替换物里引用的仍是原节点，嵌在里面的另一处已选残留也会被换掉。
    /// </summary>
    internal static SemanticMethod ReplaceByReference(
        SemanticMethod method,
        IReadOnlyDictionary<SemanticExpression, SemanticExpression> plan)
    {
        SemanticExpression Go(SemanticExpression expression)
        {
            var current = plan.TryGetValue(expression, out var replaced) ? replaced : expression;
            return current switch
            {
                SemanticExpression.Field { Receiver: { } receiver } field =>
                    Go(receiver) is var next && !ReferenceEquals(next, receiver) ? field with { Receiver = next } : current,
                SemanticExpression.Binary binary =>
                    Go(binary.Left) is var left && Go(binary.Right) is var right
                    && (!ReferenceEquals(left, binary.Left) || !ReferenceEquals(right, binary.Right))
                        ? binary with { Left = left, Right = right }
                        : current,
                SemanticExpression.Unary unary =>
                    Go(unary.Operand) is var operand && !ReferenceEquals(operand, unary.Operand) ? unary with { Operand = operand } : current,
                SemanticExpression.Call call =>
                    (call.Receiver is { } callee ? Go(callee) : null) is var receiver2
                    && All(call.Arguments) is var arguments
                    && (!ReferenceEquals(receiver2, call.Receiver) || arguments != call.Arguments)
                        ? call with { Receiver = receiver2, Arguments = arguments }
                        : current,
                SemanticExpression.RuntimeIntrinsic intrinsic =>
                    All(intrinsic.Arguments) is var intrinsicArguments && intrinsicArguments != intrinsic.Arguments
                        ? intrinsic with { Arguments = intrinsicArguments }
                        : current,
                SemanticExpression.NewObject created =>
                    All(created.Arguments) is var createdArguments && createdArguments != created.Arguments
                        ? created with { Arguments = createdArguments }
                        : current,
                SemanticExpression.ArrayElement element =>
                    Go(element.Array) is var array && Go(element.Index) is var index
                    && (element.Second is { } trailing ? Go(trailing) : null) is var second
                    && (!ReferenceEquals(array, element.Array) || !ReferenceEquals(index, element.Index) || !ReferenceEquals(second, element.Second))
                        ? element with { Array = array, Index = index, Second = second }
                        : current,
                SemanticExpression.Await awaited =>
                    Go(awaited.Expression) is var inner && !ReferenceEquals(inner, awaited.Expression) ? awaited with { Expression = inner } : current,
                _ => current
            };
        }

        ImmutableArray<SemanticExpression> All(ImmutableArray<SemanticExpression> items)
        {
            if (items.IsDefaultOrEmpty)
            {
                return items;
            }

            var next = items.Select(Go).ToImmutableArray();
            return next.Zip(items).All(pair => ReferenceEquals(pair.First, pair.Second)) ? items : next;
        }

        var blocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var rebuilt = ImmutableArray.CreateBuilder<SemanticStatement>();
            foreach (var statement in block.Statements)
            {
                SemanticStatement next = statement switch
                {
                    SemanticStatement.Assign assign =>
                        Go(assign.Target) is var target && Go(assign.Value) is var value
                        && (!ReferenceEquals(target, assign.Target) || !ReferenceEquals(value, assign.Value))
                            ? assign with { Target = target, Value = value }
                            : statement,
                    SemanticStatement.Expression expression =>
                        Go(expression.Value) is var value2 && !ReferenceEquals(value2, expression.Value) ? expression with { Value = value2 } : statement,
                    SemanticStatement.Return { Value: { } returned } ret =>
                        Go(returned) is var value3 && !ReferenceEquals(value3, returned) ? ret with { Value = value3 } : statement,
                    SemanticStatement.Throw thrown =>
                        Go(thrown.Value) is var value4 && !ReferenceEquals(value4, thrown.Value) ? thrown with { Value = value4 } : statement,
                    SemanticStatement.StoreIntrinsic store =>
                        All(store.Arguments) is var arguments && arguments != store.Arguments ? store with { Arguments = arguments } : statement,
                    SemanticStatement.ConditionalBranch branch =>
                        Go(branch.Condition) is var condition && !ReferenceEquals(condition, branch.Condition) ? branch with { Condition = condition } : statement,
                    SemanticStatement.IndirectBranch indirect =>
                        Go(indirect.Target) is var jump && !ReferenceEquals(jump, indirect.Target) ? indirect with { Target = jump } : statement,
                    _ => statement
                };
                changed |= !ReferenceEquals(next, statement);
                rebuilt.Add(next);
            }

            if (changed)
            {
                blocks[block.Id] = new SemanticBlock(block.Id, rebuilt.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return blocks.Count == 0 ? method : KeepReachable(method, blocks);
    }

    /// <summary>临时：A/B 对照用，关掉语句后继里的 case 边。</summary>
    private static readonly bool s_noTableEdges = Environment.GetEnvironmentVariable("IL2CPP_NO_TABLE_EDGES") == "1";
}
