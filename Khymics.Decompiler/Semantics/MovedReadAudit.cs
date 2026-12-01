using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 诊断（<c>IL2CPP_TRACE_MOVEDREADS=1</c>）：每趟之后查「读内存的节点被抄 / 搬进了别的语句，原位置和新位置之间隔着可能写那块内存的语句」。
/// 表达式不可变，各趟按引用复用没改的子树：同一个读节点（引用相等）出现在一句新语句里，就是这一趟把它从原来那句抄了过来。
/// 读到的值取决于在哪儿求值——<c>int prev = maxTweeners; IncreaseCapacities(); Box(prev)</c> 被代成 <c>Box(maxTweeners)</c>
/// 读的就是调用之后的新值（静默错码，DOTween <c>TweenManager.GetTweener</c> 的容量提示）。
/// 两头的位置都在旧一版里比：新语句在旧版里的位置按它里头别的子树（不含搬来的那棵）原来在哪一句认，认不出再按前面最近一句没改的语句。
/// </summary>
internal sealed class MovedReadAudit
{
    private static readonly bool Verbose = Environment.GetEnvironmentVariable("IL2CPP_TRACE_MOVEDREADS_VERBOSE") == "1";

    private SemanticMethod? _before;
    private Dictionary<SemanticExpression, List<(int Block, int Index)>>? _readsBefore;
    private Dictionary<SemanticExpression, (int Block, int Index)>? _nodesBefore;
    private Dictionary<SemanticStatement, (int Block, int Index)>? _positionsBefore;
    private Dictionary<int, (int Block, int Index)>? _assignmentsBefore;

    public IEnumerable<string> Check(string stage, SemanticMethod current)
    {
        var findings = new List<string>();
        if (_before is not null && _readsBefore is not null && _nodesBefore is not null && _positionsBefore is not null)
        {
            var oldBlocks = _before.Blocks.ToDictionary(block => block.Id);
            foreach (var block in current.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    if (_positionsBefore.ContainsKey(statement))
                    {
                        continue;
                    }

                    foreach (var node in ReadNodes(statement).Distinct(ReferenceEqualityComparer.Instance).Cast<SemanticExpression>())
                    {
                        if (!_readsBefore.TryGetValue(node, out var origins)
                            || OldPosition(statement, node, block, index) is not { } at
                            || origins.Contains(at))
                        {
                            if (Verbose && _readsBefore.ContainsKey(node))
                            {
                                Console.Error.WriteLine(
                                    $"[movedread?] stage={stage} read={Short(SemanticDump.Expression(node))} now=B{block.Id}:{index}"
                                    + $" from={string.Join(",", _readsBefore[node].Select(origin => $"B{origin.Block}:{origin.Index}"))}"
                                    + $" at={(OldPosition(statement, node, block, index) is { } where ? $"B{where.Block}:{where.Index}" : "-")}");
                            }

                            continue;
                        }

                        string? write = null;
                        foreach (var from in origins)
                        {
                            if (InterveningWrite(oldBlocks, from, at, node) is not { } found)
                            {
                                write = null;
                                break;
                            }

                            write ??= found;
                        }

                        if (write is not null)
                        {
                            findings.Add(
                                $"[movedread] {current.Method} stage={stage} read={Short(SemanticDump.Expression(node))}"
                                + $" from={string.Join(",", origins.Select(origin => $"B{origin.Block}:{origin.Index}"))} to=B{at.Block}:{at.Index}"
                                + $" now=B{block.Id}:{index} past={Short(write)}");
                        }
                    }
                }
            }
        }

        _before = current;
        (_readsBefore, _nodesBefore, _positionsBefore) = Index(current);
        _assignmentsBefore = new Dictionary<int, (int Block, int Index)>();
        foreach (var block in current.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local local })
                {
                    // 赋值不止一处的局部认不出是哪一句。
                    _assignmentsBefore[local.Id] = _assignmentsBefore.ContainsKey(local.Id) ? (-1, -1) : (block.Id, index);
                }
            }
        }
        return findings;
    }

    /// <summary>
    /// 新语句在旧版里的位置。先看它里头除搬来的那棵（连同它的祖先）以外的子树原来在哪一句（重建过的语句、块合并之后的语句都认得回去）；
    /// 都是新的就按同一块里前面最近一句没改的语句之后算。
    /// </summary>
    private (int Block, int Index)? OldPosition(SemanticStatement statement, SemanticExpression moved, SemanticBlock block, int index)
    {
        var excluded = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            MarkAncestors(root, moved, excluded);
        }

        foreach (var inner in SemanticExpressionWalk.All(moved))
        {
            excluded.Add(inner);
        }

        var votes = new Dictionary<(int, int), int>();
        foreach (var node in SemanticExpressionWalk.All(statement))
        {
            if (excluded.Contains(node)
                || node is SemanticExpression.Constant
                || !_nodesBefore!.TryGetValue(node, out var position)
                || position.Block < 0)
            {
                continue;
            }

            votes[position] = votes.GetValueOrDefault(position) + (node is SemanticExpression.Local or SemanticExpression.Parameter ? 1 : 4);
        }

        if (votes.Count > 0)
        {
            return votes.MaxBy(vote => vote.Value).Key;
        }

        // 整句重建（有的趟每句都新造一份）时没有可投票的子树：给局部赋值的按「旧版里给同一个局部赋值的那一句」认；
        // 同一块的语句条数没变就按下标一一对上。
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target }
            && _assignmentsBefore!.TryGetValue(target.Id, out var assigned)
            && assigned.Block >= 0)
        {
            return assigned;
        }

        if (_before!.Blocks.FirstOrDefault(old => old.Id == block.Id) is { } same && same.Statements.Length == block.Statements.Length)
        {
            return (block.Id, index);
        }

        for (var earlier = index - 1; earlier >= 0; earlier--)
        {
            if (_positionsBefore!.TryGetValue(block.Statements[earlier], out var anchor))
            {
                return anchor.Block == block.Id ? (anchor.Block, anchor.Index + 1) : null;
            }
        }

        return null;
    }

    /// <summary>把 <paramref name="node"/> 里含 <paramref name="target"/> 的那条链（祖先）记进 <paramref name="marked"/>；返回含不含。</summary>
    private static bool MarkAncestors(SemanticExpression node, SemanticExpression target, HashSet<SemanticExpression> marked)
    {
        if (ReferenceEquals(node, target))
        {
            return true;
        }

        var contains = false;
        foreach (var child in SemanticExpressionWalk.Children(node))
        {
            contains |= MarkAncestors(child, target, marked);
        }

        if (contains)
        {
            marked.Add(node);
        }

        return contains;
    }

    private static (Dictionary<SemanticExpression, List<(int, int)>> Reads, Dictionary<SemanticExpression, (int, int)> Nodes, Dictionary<SemanticStatement, (int, int)> Statements) Index(SemanticMethod method)
    {
        var reads = new Dictionary<SemanticExpression, List<(int, int)>>(ReferenceEqualityComparer.Instance);
        var nodes = new Dictionary<SemanticExpression, (int, int)>(ReferenceEqualityComparer.Instance);
        var statements = new Dictionary<SemanticStatement, (int, int)>(ReferenceEqualityComparer.Instance);
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                statements.TryAdd(statement, (block.Id, index));
                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    // 出现在不止一句里的节点（各处共用的类令牌、局部）认不出是哪一句，记成 (-1, -1) 不投票。
                    if (!nodes.TryAdd(node, (block.Id, index)) && nodes[node] != (block.Id, index))
                    {
                        nodes[node] = (-1, -1);
                    }
                }

                foreach (var node in ReadNodes(statement))
                {
                    if (!reads.TryGetValue(node, out var at))
                    {
                        reads[node] = at = [];
                    }

                    if (!at.Contains((block.Id, index)))
                    {
                        at.Add((block.Id, index));
                    }
                }
            }
        }

        return (reads, nodes, statements);
    }

    /// <summary>这句求值时读到的内存节点：赋值目标本身是写，不算读（它的接收者 / 下标照样是读）。</summary>
    private static IEnumerable<SemanticExpression> ReadNodes(SemanticStatement statement)
    {
        var evaluated = statement switch
        {
            SemanticStatement.Assign { Target: var target } assign => SemanticExpressionWalk.Children(target)
                .SelectMany(SemanticExpressionWalk.Evaluated)
                .Concat(SemanticExpressionWalk.Evaluated(assign.Value)),
            _ => SemanticExpressionWalk.Evaluated(statement)
        };
        return evaluated.Where(IsMemoryRead);
    }

    /// <summary>
    /// 旧版里读在 <paramref name="from"/> 求值、现在挪到 <paramref name="to"/> 那句之前求值：两点之间（往后搬看 from→to 的路，往前搬看 to→from 的路）
    /// 第一句可能改写 <paramref name="read"/> 所读内存的语句。
    /// </summary>
    private static string? InterveningWrite(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        (int Block, int Index) from,
        (int Block, int Index) to,
        SemanticExpression read)
    {
        if (!blocks.ContainsKey(from.Block) || !blocks.ContainsKey(to.Block))
        {
            return null;
        }

        var root = LocalRoot(read);
        if (from.Block == to.Block)
        {
            // from 那句之后到 to 那句之前（往后搬）；to 那句起到 from 那句之前（往前搬）。
            var statements = blocks[from.Block].Statements;
            var (low, high) = from.Index < to.Index ? (from.Index + 1, to.Index) : (to.Index, from.Index);
            return FirstWrite(statements, low, high, root);
        }

        var forward = Closure(from.Block, blocks, successors: true);
        if (forward.Contains(to.Block))
        {
            return Between(blocks, from.Block, from.Index + 1, to.Block, to.Index, root);
        }

        var backward = Closure(to.Block, blocks, successors: true);
        return backward.Contains(from.Block)
            ? Between(blocks, to.Block, to.Index, from.Block, from.Index, root)
            : null;
    }

    /// <summary>从 (<paramref name="start"/>, <paramref name="startIndex"/>) 起到 (<paramref name="end"/>, <paramref name="endIndex"/>) 之前，任一条路上的第一句写。</summary>
    private static string? Between(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int start,
        int startIndex,
        int end,
        int endIndex,
        int? root)
    {
        if (FirstWrite(blocks[start].Statements, startIndex, int.MaxValue, root) is { } tail)
        {
            return tail;
        }

        // 两头之间所有路上的块：从 start 往后到得了、又往后到得了 end 的。两头的块只在环上（绕得回自己）时才整块落在交集里。
        var forward = Closure(start, blocks, successors: true);
        var backward = Closure(end, blocks, successors: false);
        foreach (var id in forward.Where(backward.Contains))
        {
            if (FirstWrite(blocks[id].Statements, 0, int.MaxValue, root) is { } inside)
            {
                return inside;
            }
        }

        return FirstWrite(blocks[end].Statements, 0, endIndex, root);
    }

    private static string? FirstWrite(System.Collections.Immutable.ImmutableArray<SemanticStatement> statements, int low, int high, int? root)
    {
        for (var index = Math.Max(low, 0); index < Math.Min(high, statements.Length); index++)
        {
            if (Writes(statements[index], root))
            {
                return SemanticDump.Statement(statements[index]);
            }
        }

        return null;
    }

    /// <summary>从 <paramref name="start"/> 出发（不含它自己，除非绕回来）沿后继 / 前驱到得了的块。</summary>
    private static HashSet<int> Closure(int start, IReadOnlyDictionary<int, SemanticBlock> blocks, bool successors)
    {
        var predecessors = successors
            ? null
            : blocks.Values
                .SelectMany(block => SemanticReachability.Successors(block).Select(next => (From: block.Id, To: next)))
                .GroupBy(edge => edge.To)
                .ToDictionary(group => group.Key, group => group.Select(edge => edge.From).ToArray());
        var seen = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(start);
        while (pending.Count > 0)
        {
            var id = pending.Pop();
            IEnumerable<int> next = successors
                ? blocks.TryGetValue(id, out var block) ? SemanticReachability.Successors(block) : []
                : predecessors!.GetValueOrDefault(id) ?? [];
            foreach (var other in next)
            {
                if (blocks.ContainsKey(other) && seen.Add(other))
                {
                    pending.Push(other);
                }
            }
        }

        return seen;
    }

    /// <summary>
    /// 这句可能改写那块内存：调用（访问器读除外）、构造、await、写字段 / 数组 / 内存。读的根是值类型局部
    /// （值的副本，地址没交出去就只有直接写它才改得了）时，只算写到同一个根上的。
    /// </summary>
    private static bool Writes(SemanticStatement statement, int? localRoot)
    {
        if (localRoot is { } root)
        {
            return statement switch
            {
                SemanticStatement.Assign { Target: SemanticExpression.Local target } => target.Id == root,
                SemanticStatement.Assign assign => LocalRoot(assign.Target) == root,
                SemanticStatement.StoreIntrinsic store => store.Arguments.SelectMany(SemanticExpressionWalk.All)
                    .Any(node => node is SemanticExpression.Local { } local && local.Id == root),
                _ => false
            };
        }

        if (statement is SemanticStatement.Assign { Target: not SemanticExpression.Local } or SemanticStatement.StoreIntrinsic)
        {
            return true;
        }

        return SemanticExpressionWalk.Evaluated(statement).Any(node => node switch
        {
            SemanticExpression.Call call => !InlinedAccessorPurity.IsPureLoad(call) && !InlinedAccessorPurity.IsPureStaticLoad(call),
            SemanticExpression.NewObject or SemanticExpression.Await => true,
            SemanticExpression.RuntimeIntrinsic { Name: var name } => name.StartsWith("call.", StringComparison.Ordinal),
            _ => false
        });
    }

    /// <summary>读的是值类型局部（不是引用）里的字段时，那个局部的编号。</summary>
    private static int? LocalRoot(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Field { Receiver: { } receiver })
        {
            current = receiver;
        }

        return current is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local && !ReferenceEquals(current, expression)
            ? local.Id
            : null;
    }

    private static bool IsMemoryRead(SemanticExpression expression) =>
        SemanticForwarding.IsMemoryRead(expression);

    private static string Short(string text) =>
        text.Length <= 140 ? text : text[..140] + "…";
}
