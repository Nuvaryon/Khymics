using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 写多次的局部在某个使用点上的到达定义。
///
/// clang 把同一个地址局部在循环 / 分支里重算多次（<c>p = arr + (i&lt;&lt;1) + 32</c> 每轮一次），SSA 拷贝合并后
/// 它不再是写一次的局部，但在具体使用点上往往只有一处定义能到达。满足下面三条才把该定义交给地址求值：
/// 每条前驱路径都有最后一处赋值，不经过异常边、不落到入口未定义。TryResolve 要求唯一赋值，
/// TryResolveAll 由调用方证明各定义的语义等价；
/// 定义不引用自己（<c>p = p + 2</c> 是递推，不是地址）；定义里引用的局部 / 形参在从定义到使用的
/// 任何路径上都没被重新赋值。方法里有未解析的间接分支时整体不做（前驱不完整）。
/// </summary>
internal sealed class ReachingDefinitions
{
    private readonly record struct Variable(bool IsParameter, int Id)
    {
        public static Variable Local(int id) => new(false, id);
        public static Variable Parameter(int index) => new(true, index);
    }

    private readonly int _entry;
    private readonly Dictionary<int, SemanticBlock> _blocks = [];
    private readonly Dictionary<int, List<int>> _normalPredecessors = [];
    private readonly Dictionary<int, List<int>> _predecessors = [];
    private readonly Dictionary<int, List<int>> _successors = [];
    private readonly HashSet<int> _exceptionTargets = [];
    // 每份索引只对应构造时的不可变块快照。写入位置同时服务于最后赋值和区间透明性查询。
    private readonly Dictionary<Variable, Dictionary<int, List<int>>> _writes = [];
    private readonly Dictionary<(int Local, int Block), (int Block, int Index)> _entryDefinitions = [];
    private readonly bool _opaque;
    private readonly HashSet<int> _reachable;

    /// <summary>作 ref / out 实参交出去的局部：调用经引用改写它，那一刻的写不是语句里的赋值，看不见。</summary>
    private readonly HashSet<int> _byRef;

    public ReachingDefinitions(SemanticMethod method)
    {
        _entry = method.EntryBlockId;
        _byRef = SemanticDefinitions.ByRefArguments(method);
        var cfg = SemanticCfg.Build(method);
        foreach (var block in method.Blocks)
        {
            _blocks[block.Id] = block;
            _normalPredecessors[block.Id] = [];
            _predecessors[block.Id] = [];
            _successors[block.Id] = [];
            for (var index = 0; index < block.Statements.Length; index++)
            {
                foreach (var key in WrittenKeys(block.Statements[index]))
                {
                    if (!_writes.TryGetValue(key, out var byBlock))
                    {
                        _writes[key] = byBlock = [];
                    }

                    if (!byBlock.TryGetValue(block.Id, out var positions))
                    {
                        byBlock[block.Id] = positions = [];
                    }

                    if (positions.Count == 0 || positions[^1] != index)
                    {
                        positions.Add(index);
                    }
                }
            }
        }

        // 未解析的跳转表即使有推测的后继，也不能作为所有路径均赋值的证明。
        _opaque = cfg.HasUnresolvedIndirectBranch;
        _reachable = cfg.ReachableFrom(method.EntryBlockId);
        foreach (var block in method.Blocks)
        {
            if (!_reachable.Contains(block.Id))
            {
                continue;
            }

            foreach (var target in cfg.SuccessorsOf(block.Id, includeExceptions: false).Distinct().Where(_blocks.ContainsKey))
            {
                _normalPredecessors[target].Add(block.Id);
                _predecessors[target].Add(block.Id);
                _successors[block.Id].Add(target);
            }

            foreach (var target in block.ExceptionSuccessors.Distinct().Where(_blocks.ContainsKey))
            {
                _exceptionTargets.Add(target);
                _predecessors[target].Add(block.Id);
                _successors[block.Id].Add(target);
            }
        }
    }

    // 读的是已计算的局部值。只需保证该局部在所有正常路径上来自同一赋值，
    // 其右侧的参数与接收者可以在调用后发生变化。
    public SemanticStatement.Assign? AssignmentAt(int local, (int Block, int Index) use)
    {
        if (_byRef.Contains(local)
            || !_blocks.TryGetValue(use.Block, out var useBlock)
            || FindSite(local, use, useBlock) is not { } site)
        {
            return null;
        }

        return _blocks[site.Block].Statements[site.Index] as SemanticStatement.Assign;
    }

    // 只查询已保存的值。沿每条入边验证局部自最后一次赋值以来未被间接改写，
    // 允许循环上次迭代在使用点之后的赋值到达本次读取。调用方不能据此重放右值。
    public bool TryGetAssignments(int local, (int Block, int Index) use, out List<SemanticStatement.Assign> assignments)
    {
        assignments = [];
        var sites = new HashSet<(int Block, int Index)>();
        if (_byRef.Contains(local)
            || !_blocks.TryGetValue(use.Block, out var useBlock)
            || FindSite(local, use, useBlock, sites) is not { } first)
        {
            return false;
        }

        sites.Add(first);
        foreach (var site in sites)
        {
            assignments.Add((SemanticStatement.Assign)_blocks[site.Block].Statements[site.Index]);
        }

        return true;
    }

    public bool TryResolve(int local, (int Block, int Index) use, out SemanticExpression value)
    {
        value = null!;
        if (_byRef.Contains(local)
            || !_blocks.TryGetValue(use.Block, out var useBlock)
            || FindSite(local, use, useBlock) is not { } site
            || _blocks[site.Block].Statements[site.Index] is not SemanticStatement.Assign { Value: var defined })
        {
            return false;
        }

        if (!CanSubstitute(local, site, use, defined))
        {
            return false;
        }

        value = defined;
        return true;
    }

    public bool TryResolveAll(int local, (int Block, int Index) use, out List<SemanticExpression> values)
    {
        values = [];
        var additional = new HashSet<(int Block, int Index)>();
        if (_byRef.Contains(local)
            || !_blocks.TryGetValue(use.Block, out var useBlock)
            || FindSite(local, use, useBlock, additional) is not { } first)
        {
            return false;
        }

        additional.Add(first);
        var definitions = additional.Count > 1 ? additional.Select(site => site.Block).ToHashSet() : null;
        foreach (var site in additional)
        {
            if (_blocks[site.Block].Statements[site.Index] is not SemanticStatement.Assign { Value: var defined }
                || !CanSubstitute(local, site, use, defined, definitions))
            {
                values.Clear();
                return false;
            }
            values.Add(defined);
        }
        return true;
    }

    private bool CanSubstitute(int local, (int Block, int Index) site, (int Block, int Index) use,
        SemanticExpression defined, HashSet<int>? definitions = null)
    {
        var leaves = new HashSet<Variable>();
        foreach (var node in SemanticExpressionWalk.All(defined))
        {
            if (Key(node) is { } key) leaves.Add(key);
        }

        // FindSite 已验证左值未被直接或间接改写。这里还需排除自引用，并验证右侧的依赖。
        return !leaves.Contains(Variable.Local(local)) && Transparent(site, use, leaves, definitions);
    }

    private (int Block, int Index)? FindSite(int local, (int Block, int Index) use, SemanticBlock useBlock,
        HashSet<(int Block, int Index)>? additional = null)
    {
        if (!_reachable.Contains(use.Block) || !_writes.TryGetValue(Variable.Local(local), out var writes))
        {
            return null;
        }

        if (!TryLastAssignment(useBlock, writes, local, use.Index, out var before))
        {
            return null;
        }

        if (before >= 0)
        {
            return (use.Block, before);
        }

        if (_opaque || use.Block == _entry || _exceptionTargets.Contains(use.Block))
        {
            return null;
        }

        // 缓存块入口而非块内读点。必须先验证读点之前的写入及异常入口。
        if (_entryDefinitions.TryGetValue((local, use.Block), out var cached))
        {
            return cached;
        }

        (int Block, int Index)? found = null;
        var visited = new HashSet<int>();
        var work = new Stack<int>(_normalPredecessors[use.Block]);
        while (work.Count > 0)
        {
            var id = work.Pop();
            if (!visited.Add(id))
            {
                continue;
            }

            var block = _blocks[id];
            if (!TryLastAssignment(block, writes, local, block.Statements.Length, out var last))
            {
                return null;
            }

            (int Block, int Index) incoming = (id, last);
            if (last >= 0 || _entryDefinitions.TryGetValue((local, id), out incoming))
            {
                if (found is { } seen && seen != incoming)
                {
                    if (additional is null)
                    {
                        return null;
                    }
                    additional.Add(incoming);
                    continue;
                }

                found = incoming;
                continue;
            }

            if (id == _entry || _exceptionTargets.Contains(id) || _normalPredecessors[id].Count == 0)
            {
                return null;
            }

            foreach (var predecessor in _normalPredecessors[id])
            {
                work.Push(predecessor);
            }
        }

        // 所有路径到达同一赋值时，证据才对两类查询都适用。
        if (found is { } unique && additional is not { Count: > 0 })
        {
            _entryDefinitions[(local, use.Block)] = unique;
        }

        return found;
    }

    /// <summary>检查当前定义仍然到达使用点的路径。经过其他定义后，由那个定义单独验证其依赖。</summary>
    private bool Transparent((int Block, int Index) site, (int Block, int Index) use,
        HashSet<Variable> leaves, HashSet<int>? definitions)
    {
        var defBlock = _blocks[site.Block];
        var useBlock = _blocks[use.Block];
        if (site.Block == use.Block)
        {
            return site.Index < use.Index && Clean(useBlock, site.Index + 1, use.Index, leaves);
        }

        if (!Clean(defBlock, site.Index + 1, defBlock.Statements.Length, leaves)
            || !Clean(useBlock, 0, use.Index, leaves))
        {
            return false;
        }

        // 收集可能改写 leaves 中任意变量的块（不含 site.Block；use.Block 仅在 use.Index 之后仍有改写且位于环上时才可能污染）。
        var useBlockDirtyAfter = !Clean(useBlock, use.Index, useBlock.Statements.Length, leaves);
        HashSet<int>? dirtyBlocks = null;
        foreach (var leaf in leaves)
        {
            if (!_writes.TryGetValue(leaf, out var blocks))
            {
                continue;
            }

            foreach (var id in blocks.Keys)
            {
                if (id == site.Block || (id == use.Block && !useBlockDirtyAfter))
                {
                    continue;
                }

                dirtyBlocks ??= [];
                dirtyBlocks.Add(id);
            }
        }

        // 若全方法不存在任何可能位于 site → use 路径上的改写块（SSA 单定义局部或未改写形参），O(1) 直接放行。
        // FindSite 沿正常前驱从 use 回溯到 site，已保证 site.Block 可达 use.Block。
        if (dirtyBlocks is null)
        {
            return true;
        }

        // 仅在 site → use 之间受 site 截断的反向可达子图 back 内检验：
        // 任何不重入 site.Block 的 site → d → use 路径上的所有结点必均属于 back。
        var back = Reach(_predecessors[use.Block], _predecessors, site.Block, definitions);
        var hitDirty = false;
        foreach (var id in dirtyBlocks)
        {
            if (back.Contains(id))
            {
                hitDirty = true;
                break;
            }
        }

        if (!hitDirty)
        {
            return true;
        }

        // 在 back 诱导子图上从 site.Block 向前遍历，若碰到任何 dirtyBlock 即不透明。
        var seen = new HashSet<int>();
        var work = new Stack<int>();
        foreach (var next in _successors[site.Block])
        {
            if (back.Contains(next) && seen.Add(next))
            {
                work.Push(next);
            }
        }

        while (work.Count > 0)
        {
            var id = work.Pop();
            if (dirtyBlocks.Contains(id))
            {
                return false;
            }

            foreach (var next in _successors[id])
            {
                if (back.Contains(next) && seen.Add(next))
                {
                    work.Push(next);
                }
            }
        }

        return true;
    }

    private static HashSet<int> Reach(IEnumerable<int> start, Dictionary<int, List<int>> edges, int stop,
        HashSet<int>? definitions)
    {
        var seen = new HashSet<int>();
        var work = new Stack<int>(start);
        while (work.Count > 0)
        {
            var id = work.Pop();
            if (id == stop || definitions?.Contains(id) == true || !seen.Add(id))
            {
                continue;
            }

            foreach (var next in edges[id])
            {
                work.Push(next);
            }
        }

        return seen;
    }

    private bool Clean(SemanticBlock block, int from, int to, HashSet<Variable> leaves)
    {
        if (from >= to) return true;
        foreach (var key in leaves)
        {
            if (_writes.TryGetValue(key, out var writes) && writes.TryGetValue(block.Id, out var positions))
            {
                var index = LowerBound(positions, from);
                if (index < positions.Count && positions[index] < to) return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 一条语句可能改写的全部局部/形参键：除直接赋值目标外，还包含 <c>ref</c>/<c>out</c> 调用实参、
    /// <c>AddressOf</c> 取址目标、值类型结构体字段就地写与值类型实例方法接收者，以及 <c>Lambda</c> 捕获的局部。
    /// </summary>
    private static IEnumerable<Variable> WrittenKeys(SemanticStatement statement)
    {
        if (statement is SemanticStatement.Assign { Target: var target })
        {
            if (Key(target) is { } direct)
            {
                yield return direct;
            }
            else if (target is SemanticExpression.Field targetField && ValueRootKey(targetField.Receiver) is { } rootKey)
            {
                yield return rootKey;
            }
        }

        if (statement is SemanticStatement.StoreIntrinsic store)
        {
            var addrStart = store.KnownAddressStart
                ?? (store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _)
                    ? store.Arguments.Length - 2
                    : store.Arguments.Length >= 2 ? 1 : store.Arguments.Length);
            for (var i = addrStart; i < store.Arguments.Length; i++)
            {
                if (ValueRootKey(store.Arguments[i]) is { } storeRoot)
                {
                    yield return storeRoot;
                }
            }
        }

        foreach (var node in SemanticExpressionWalk.All(statement))
        {
            switch (node)
            {
                case SemanticExpression.AddressOf { Target: var addrTarget }:
                    if (Key(addrTarget) is { } addrKey)
                    {
                        yield return addrKey;
                    }
                    else if (addrTarget is SemanticExpression.Field addrField && ValueRootKey(addrField.Receiver) is { } addrRoot)
                    {
                        yield return addrRoot;
                    }

                    break;

                case SemanticExpression.Unary { Operand: var unaryOperand } unary
                    when SemanticMethodWalk.IsAddressTakenUnary(unary):
                    if (Key(unaryOperand) is { } unaryKey)
                    {
                        yield return unaryKey;
                    }
                    else if (unaryOperand is SemanticExpression.Field unaryField && ValueRootKey(unaryField.Receiver) is { } unaryRoot)
                    {
                        yield return unaryRoot;
                    }

                    break;

                case SemanticExpression.Call call:
                    if (call.Receiver is { Type: TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef } recv
                        && ValueRootKey(recv) is { } recvKey)
                    {
                        yield return recvKey;
                    }

                    if (!call.ParameterTypes.IsDefaultOrEmpty)
                    {
                        for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                        {
                            if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                            {
                                if (Key(call.Arguments[i]) is { } argKey)
                                {
                                    yield return argKey;
                                }
                                else if (call.Arguments[i] is SemanticExpression.Field argField && ValueRootKey(argField.Receiver) is { } argRoot)
                                {
                                    yield return argRoot;
                                }
                            }
                        }
                    }

                    break;

                case SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: false } created:
                    for (var i = 0; i < created.Arguments.Length && i < created.ParameterTypes.Length; i++)
                    {
                        if (created.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                        {
                            if (Key(created.Arguments[i]) is { } argKey)
                            {
                                yield return argKey;
                            }
                            else if (created.Arguments[i] is SemanticExpression.Field argField && ValueRootKey(argField.Receiver) is { } argRoot)
                            {
                                yield return argRoot;
                            }
                        }
                    }

                    break;

                case SemanticExpression.Lambda lambda:
                    foreach (var bodyStmt in lambda.BodyStatements)
                    {
                        foreach (var nestedKey in WrittenKeys(bodyStmt))
                        {
                            yield return nestedKey;
                        }
                    }

                    break;
            }
        }
    }

    private static Variable? ValueRootKey(SemanticExpression? expr)
    {
        while (expr is SemanticExpression.Field { Receiver: { } inner })
        {
            expr = inner;
        }

        return expr switch
        {
            SemanticExpression.Local { Type: TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef or TypeConstraint.Unknown } l => Variable.Local(l.Id),
            SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef } p => Variable.Parameter(p.Index),
            _ => null
        };
    }

    private static int LowerBound(List<int> positions, int limit)
    {
        var index = positions.BinarySearch(limit);
        return index < 0 ? ~index : index;
    }

    // 只需看读点前的最后一次写。直接赋值给出定义，间接写入使旧定义失效，没有写才沿前驱继续。
    private static bool TryLastAssignment(SemanticBlock block, Dictionary<int, List<int>> writes, int local, int end,
        out int index)
    {
        index = -1;
        if (!writes.TryGetValue(block.Id, out var positions)) return true;
        var cursor = LowerBound(positions, end) - 1;
        if (cursor < 0) return true;
        index = positions[cursor];
        return block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target }
            && target.Id == local;
    }

    internal bool AddressTaken(int local) => _byRef.Contains(local);

    internal bool IsUnwritten(SemanticExpression.Parameter parameter) =>
        !_opaque && !_writes.ContainsKey(Variable.Parameter(parameter.Index));

    private static Variable? Key(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Local local => Variable.Local(local.Id),
        SemanticExpression.Parameter parameter => Variable.Parameter(parameter.Index),
        _ => null
    };
}
