using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 写多次的局部在某个使用点上的唯一到达定义。
///
/// clang 把同一个地址局部在循环 / 分支里重算多次（<c>p = arr + (i&lt;&lt;1) + 32</c> 每轮一次），SSA 拷贝合并后
/// 它不再是写一次的局部，但在具体使用点上往往只有一处定义能到达。满足下面三条才把该定义交给地址求值：
/// 到达定义唯一（每条前驱路径都在同一处最后写它，不经过异常边、不落到入口未定义）；
/// 定义不引用自己（<c>p = p + 2</c> 是递推，不是地址）；定义里引用的局部 / 形参在从定义到使用的
/// 任何路径上都没被重新赋值。方法里有未解析的间接分支时整体不做（前驱不完整）。
/// </summary>
internal sealed class ReachingDefinitions
{
    private readonly SemanticMethod _method;
    private readonly Dictionary<int, SemanticBlock> _blocks = [];
    private readonly Dictionary<int, List<int>> _normalPredecessors = [];
    private readonly Dictionary<int, List<int>> _predecessors = [];
    private readonly Dictionary<int, List<int>> _successors = [];
    private readonly HashSet<int> _exceptionTargets = [];
    private readonly Dictionary<string, HashSet<int>> _assignBlocks = [];
    private readonly bool _opaque;

    /// <summary>作 ref / out 实参交出去的局部：调用经引用改写它，那一刻的写不是语句里的赋值，看不见。</summary>
    private readonly HashSet<int> _byRef;

    public ReachingDefinitions(SemanticMethod method)
    {
        _method = method;
        _byRef = SemanticDefinitions.ByRefArguments(method);
        var cfg = SemanticCfg.Build(method);
        foreach (var block in method.Blocks)
        {
            _blocks[block.Id] = block;
            _normalPredecessors[block.Id] = [];
            _predecessors[block.Id] = [];
            _successors[block.Id] = [];
            foreach (var statement in block.Statements)
            {
                foreach (var key in WrittenKeys(statement))
                {
                    if (!_assignBlocks.TryGetValue(key, out var set))
                    {
                        set = [];
                        _assignBlocks[key] = set;
                    }

                    set.Add(block.Id);
                }
            }
        }

        // 仅当存在未能经 SemanticCfg（含 JumpTableRegistry）解析出目标的 IndirectBranch 时才视为不可见 CFG。
        _opaque = method.Blocks.Any(block =>
            block.Statements.Any(s => s is SemanticStatement.IndirectBranch)
            && !cfg.SuccessorsOf(block.Id, includeExceptions: false).Any());
        foreach (var block in method.Blocks)
        {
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

        // 有未解析的间接分支时前驱不完整，只信同块里定义在前、使用在后的直线情形。
        if (_opaque && site.Block != use.Block)
        {
            return false;
        }

        var leaves = SemanticExpressionWalk.All(defined).Select(Key).Where(key => key is not null).ToHashSet();
        if (leaves.Contains("l" + local) || !Transparent(site, use, leaves!))
        {
            return false;
        }

        value = defined;
        return true;
    }

    private (int Block, int Index)? FindSite(int local, (int Block, int Index) use, SemanticBlock useBlock)
    {
        var before = LastAssign(useBlock, local, Math.Min(use.Index, useBlock.Statements.Length));
        if (before >= 0)
        {
            return (use.Block, before);
        }

        if (_opaque || use.Block == _method.EntryBlockId || _exceptionTargets.Contains(use.Block))
        {
            return null;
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
            var last = LastAssign(block, local, block.Statements.Length);
            if (last >= 0)
            {
                if (found is { } seen && seen != (id, last))
                {
                    return null;
                }

                found = (id, last);
                continue;
            }

            if (id == _method.EntryBlockId || _exceptionTargets.Contains(id))
            {
                return null;
            }

            foreach (var predecessor in _normalPredecessors[id])
            {
                work.Push(predecessor);
            }
        }

        return found;
    }

    /// <summary>从定义到使用的所有路径（不再穿过定义块）上，<paramref name="leaves"/> 都没被重新赋值。</summary>
    private bool Transparent((int Block, int Index) site, (int Block, int Index) use, HashSet<string> leaves)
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
            if (!_assignBlocks.TryGetValue(leaf, out var blocks))
            {
                continue;
            }

            foreach (var id in blocks)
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
        var back = Reach(_predecessors[use.Block], _predecessors, stop: site.Block);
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
            if (next != site.Block && back.Contains(next) && seen.Add(next))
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
                if (next != site.Block && back.Contains(next) && seen.Add(next))
                {
                    work.Push(next);
                }
            }
        }

        return true;
    }

    private static HashSet<int> Reach(IEnumerable<int> start, Dictionary<int, List<int>> edges, int? stop)
    {
        var seen = new HashSet<int>();
        var work = new Stack<int>(start);
        while (work.Count > 0)
        {
            var id = work.Pop();
            if (id == stop || !seen.Add(id))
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

    private static bool Clean(SemanticBlock block, int from, int to, HashSet<string> leaves)
    {
        for (var index = Math.Max(0, from); index < Math.Min(to, block.Statements.Length); index++)
        {
            foreach (var key in WrittenKeys(block.Statements[index]))
            {
                if (leaves.Contains(key))
                {
                    return false;
                }
            }
        }

        return true;
    }

    /// <summary>
    /// 一条语句可能改写的全部局部/形参键：除直接赋值目标外，还包含 <c>ref</c>/<c>out</c> 调用实参、
    /// <c>AddressOf</c> 取址目标、值类型结构体字段就地写与值类型实例方法接收者，以及 <c>Lambda</c> 捕获的局部。
    /// </summary>
    private static IEnumerable<string> WrittenKeys(SemanticStatement statement)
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

                case SemanticExpression.Lambda lambda when !lambda.Body.IsDefaultOrEmpty:
                    foreach (var bodyStmt in lambda.Body)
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

    private static string? ValueRootKey(SemanticExpression? expr)
    {
        while (expr is SemanticExpression.Field { Receiver: { } inner })
        {
            expr = inner;
        }

        return expr switch
        {
            SemanticExpression.Local { Type: TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef or TypeConstraint.Unknown } l => "l" + l.Id,
            SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef } p => "p" + p.Index,
            _ => null
        };
    }

    private static int LastAssign(SemanticBlock block, int local, int end)
    {
        for (var index = end - 1; index >= 0; index--)
        {
            if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                && target.Id == local)
            {
                return index;
            }
        }

        return -1;
    }

    private static string? Key(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Local local => "l" + local.Id,
        SemanticExpression.Parameter parameter => "p" + parameter.Index,
        _ => null
    };
}
