using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 局部的活跃范围分裂：把一个变量名下互不相干的几段生命期拆成各自独立的变量。
///
/// 出 SSA 时的 φ 拷贝合并（<c>BuildCoalescing</c>）把汇合点上的多个值并进同一个名字；尾部复制
/// 把汇合点拆开之后，这些值其实各自在自己的那份尾巴里独立——可名字已经合在一起了，于是一个变量
/// 在方法里有十几处赋值，每处各配一次使用。后面的单次使用内联按「整个方法里只用一次」判，认不出
/// <c>text = x; text2 = "…"; Debug.Log(text2 + text); return false;</c> 里两个临时其实各自只用一次，
/// 只好原样留着。寄存器复用也一样：同一个 <c>x20</c> 先后装不相干的值，声明被迫提到最外层并补 <c>default</c>。
///
/// 做法是经典的 web 分析：在 CFG 上算到达定义，凡是被同一次使用读到的定义连成一个 web，
/// 每个 web 改成各自的变量。判据只有数据流事实——定义能否到达使用——与块的形状、名字无关。
///
/// 保守边界（这些局部一律不分裂）：可能被原地修改的（值类型做调用接收者 / 字段写的接收者、按引用传递、sret 目标、
/// 取地址）、出现在 lambda 里的（lambda 捕获的是变量本身，不是值）。
/// 跳转表的选择子记在登记表里（按局部号），不在语句里：它在间接分支那一块的末尾读一次，读到的那几个定义是一个 web，
/// 这个 web 沿用原号（登记表才对得上），同一个寄存器上别的几段照拆——x8 这类临时寄存器先装选择子、各个 case 里再装别的，
/// 整颗不拆的话选择子就和数组、长度并成一个变量（Spine SkeletonBinary.ReadAttachment：<c>int[] hulllength = input.ReadByte(); switch (hulllength)</c>）。
/// 到达定义把异常边算进去：落地点读到的是受保护块里任何一处之后的状态。
/// </summary>
internal static class LocalWebSplitting
{
    /// <param name="dropDeadPureDefinitions">
    /// 没人读的 web 里、值没有副作用的赋值直接删掉。留在原变量里，这个局部就一直是多次赋值，只按单定义看穿局部的各趟都认不出它真正被读的那一次
    /// （AnyRPG InputManager：`x22 = this + 1153` 那次地址计算降层时已被落成字段写，剩下的死赋值让 `x22 = this + 1155; strb wzr, [x22]` 解不成字段）。
    /// 有副作用的（调用）照旧留在原变量里。
    /// </param>
    public static SemanticMethod Apply(SemanticMethod method, ControlFlowGraph graph, bool dropDeadPureDefinitions = false)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(graph);
        if (!graph.IsValid)
        {
            return method;
        }

        var splittable = SplittableLocals(method, graph, pinSelectors: false);
        if (splittable.Count == 0)
        {
            return method;
        }

        var order = graph.ReachableWithExceptions
            .Where(graph.Nodes.ContainsKey)
            .Order()
            .ToArray();
        if (!dropDeadPureDefinitions)
        {
            var realDefCounts = new Dictionary<int, int>();
            foreach (var id in order)
            {
                foreach (var stmt in graph.Nodes[id].Block.Statements)
                {
                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local t } && splittable.Contains(t.Id))
                    {
                        realDefCounts[t.Id] = realDefCounts.GetValueOrDefault(t.Id) + 1;
                    }
                }
            }

            splittable.RemoveWhere(id => realDefCounts.GetValueOrDefault(id) < 2);
            if (splittable.Count == 0)
            {
                return method;
            }
        }

        var definition = new Dictionary<(int Block, int Index), int>();
        var owner = new List<int>();
        foreach (var id in order)
        {
            var statements = graph.Nodes[id].Block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                    && splittable.Contains(target.Id))
                {
                    definition[(id, index)] = owner.Count;
                    owner.Add(target.Id);
                }
            }
        }

        if (owner.Count == 0)
        {
            return method;
        }

        // 每个局部再加一条「入口处未定义」的伪定义：读得到它说明有一条路径没赋过值。
        var realCount = owner.Count;
        var undefined = new Dictionary<int, int>();
        foreach (var local in splittable.Order())
        {
            undefined[local] = owner.Count;
            owner.Add(local);
        }

        var total = owner.Count;
        var defsOf = new Dictionary<int, List<int>>();
        for (var d = 0; d < total; d++)
        {
            if (!defsOf.TryGetValue(owner[d], out var list))
            {
                list = [];
                defsOf[owner[d]] = list;
            }

            list.Add(d);
        }

        var masksOf = new Dictionary<int, (int Word, ulong Mask)[]>(defsOf.Count);
        foreach (var (local, list) in defsOf)
        {
            var wordMap = new List<(int Word, ulong Mask)>();
            var currentWord = -1;
            var currentMask = 0UL;
            foreach (var d in list)
            {
                var w = d >> 6;
                var m = 1UL << (d & 63);
                if (w == currentWord)
                {
                    currentMask |= m;
                }
                else
                {
                    if (currentWord >= 0)
                    {
                        wordMap.Add((currentWord, currentMask));
                    }

                    currentWord = w;
                    currentMask = m;
                }
            }

            if (currentWord >= 0)
            {
                wordMap.Add((currentWord, currentMask));
            }

            masksOf[local] = [.. wordMap];
        }

        var words = (total + 63) >> 6;
        var generated = new Dictionary<int, ulong[]>(order.Length);
        var blockGen = new Dictionary<int, ulong[]>(order.Length);
        var blockPreserve = new Dictionary<int, ulong[]>(order.Length);
        foreach (var id in order)
        {
            var all = new ulong[words];
            var gen = new ulong[words];
            var preserve = new ulong[words];
            Array.Fill(preserve, ulong.MaxValue);
            var statements = graph.Nodes[id].Block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                if (definition.TryGetValue((id, index), out var d))
                {
                    all[d >> 6] |= 1UL << (d & 63);
                    foreach (var (ow, om) in masksOf[owner[d]])
                    {
                        preserve[ow] &= ~om;
                        gen[ow] &= ~om;
                    }

                    gen[d >> 6] |= 1UL << (d & 63);
                }
            }

            generated[id] = all;
            blockGen[id] = gen;
            blockPreserve[id] = preserve;
        }

        var inSet = order.ToDictionary(id => id, _ => new ulong[words]);
        var outSet = order.ToDictionary(id => id, _ => new ulong[words]);
        var entryIn = inSet[graph.EntryBlock];
        foreach (var bit in undefined.Values)
        {
            entryIn[bit >> 6] |= 1UL << (bit & 63);
        }

        // 前向数据流按逆后序优先级工作表 + 预计算块级 (Gen, Preserve) 64 位字向量收敛：
        // 异常后继依赖 inSet ∪ generated，普通后继依赖 outSet = (inSet & preserve) | gen，精确等价且消除大 CFG 上的 BitArray 分配与逐位清零开销。
        var sweep = ReversePostOrder(graph, inSet.Keys);
        var rpoRank = new Dictionary<int, int>(sweep.Count);
        for (var i = 0; i < sweep.Count; i++)
        {
            rpoRank[sweep[i]] = i;
        }

        var worklist = new PriorityQueue<int, int>(sweep.Count);
        var inQueue = new HashSet<int>(sweep.Count);
        foreach (var id in sweep)
        {
            worklist.Enqueue(id, rpoRank[id]);
            inQueue.Add(id);
        }

        var incoming = new ulong[words];
        var current = new ulong[words];
        while (worklist.Count > 0)
        {
            DecompilerCancellation.ThrowIfCancellationRequested();
            var id = worklist.Dequeue();
            inQueue.Remove(id);

            var blockIn = inSet[id];
            Array.Copy(blockIn, incoming, words);
            foreach (var edge in graph.Nodes[id].Predecessors)
            {
                if (!outSet.TryGetValue(edge.Source, out var fromOut))
                {
                    continue;
                }

                // 异常边：落地点看到的是受保护块里任何一处之后的状态，保守取「入口状态 ∪ 块内全部定义」。
                if (edge.Kind == StructuredEdgeKind.Exception)
                {
                    var fromIn = inSet[edge.Source];
                    var fromGen = generated[edge.Source];
                    for (var w = 0; w < words; w++)
                    {
                        incoming[w] |= fromIn[w] | fromGen[w];
                    }
                }
                else
                {
                    for (var w = 0; w < words; w++)
                    {
                        incoming[w] |= fromOut[w];
                    }
                }
            }

            if (!incoming.AsSpan().SequenceEqual(blockIn))
            {
                Array.Copy(incoming, blockIn, words);
                foreach (var edge in graph.Nodes[id].Successors)
                {
                    if (edge.Kind == StructuredEdgeKind.Exception
                        && inSet.ContainsKey(edge.Target)
                        && inQueue.Add(edge.Target))
                    {
                        worklist.Enqueue(edge.Target, rpoRank[edge.Target]);
                    }
                }
            }

            var preserve = blockPreserve[id];
            var gen = blockGen[id];
            for (var w = 0; w < words; w++)
            {
                current[w] = (blockIn[w] & preserve[w]) | gen[w];
            }

            var blockOut = outSet[id];
            if (!current.AsSpan().SequenceEqual(blockOut))
            {
                Array.Copy(current, blockOut, words);
                foreach (var edge in graph.Nodes[id].Successors)
                {
                    if (edge.Kind != StructuredEdgeKind.Exception
                        && inSet.ContainsKey(edge.Target)
                        && inQueue.Add(edge.Target))
                    {
                        worklist.Enqueue(edge.Target, rpoRank[edge.Target]);
                    }
                }
            }
        }

        var parent = Enumerable.Range(0, total).ToArray();
        int Find(int x)
        {
            while (parent[x] != x)
            {
                parent[x] = parent[parent[x]];
                x = parent[x];
            }

            return x;
        }

        void Union(int a, int b)
        {
            var ra = Find(a);
            var rb = Find(b);
            if (ra != rb)
            {
                parent[Math.Max(ra, rb)] = Math.Min(ra, rb);
            }
        }

        // 每条语句的读：同一条语句里读到的同一个局部，到达定义全部归到一个 web。
        var reads = new Dictionary<(int Block, int Index), Dictionary<int, int>>();
        // 跳转表选择子在块末读到的定义（每个局部一个代表）：这个 web 沿用原号。
        var selectorWebs = new Dictionary<int, int>();
        var blockReach = new ulong[words];
        foreach (var id in order)
        {
            Array.Copy(inSet[id], blockReach, words);
            var statements = graph.Nodes[id].Block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                foreach (var local in ReadLocals(statements[index]).Where(splittable.Contains).Distinct())
                {
                    var representative = -1;
                    foreach (var (wordIdx, mask) in masksOf[local])
                    {
                        var active = blockReach[wordIdx] & mask;
                        while (active != 0)
                        {
                            var bit = System.Numerics.BitOperations.TrailingZeroCount(active);
                            var d = (wordIdx << 6) + bit;
                            if (representative < 0)
                            {
                                representative = d;
                            }
                            else
                            {
                                Union(representative, d);
                            }

                            active &= active - 1;
                        }
                    }

                    if (representative >= 0)
                    {
                        if (!reads.TryGetValue((id, index), out var perStatement))
                        {
                            perStatement = [];
                            reads[(id, index)] = perStatement;
                        }

                        perStatement[local] = representative;
                    }
                }

                if (definition.TryGetValue((id, index), out var d2))
                {
                    Kill(blockReach, masksOf[owner[d2]], d2);
                }
            }

            if (graph.Nodes[id].Switch is { } table)
            {
                foreach (var local in SemanticExpressionWalk.All(table.Selector).OfType<SemanticExpression.Local>().Select(local => local.Id).Where(splittable.Contains).Distinct())
                {
                    // 同一个局部给几张表当选择子时，那几个 web 都得叫原号：并成一个。
                    var representative = selectorWebs.GetValueOrDefault(local, -1);
                    foreach (var (wordIdx, mask) in masksOf[local])
                    {
                        var active = blockReach[wordIdx] & mask;
                        while (active != 0)
                        {
                            var bit = System.Numerics.BitOperations.TrailingZeroCount(active);
                            var d = (wordIdx << 6) + bit;
                            if (representative < 0)
                            {
                                representative = d;
                            }
                            else
                            {
                                Union(representative, d);
                            }

                            active &= active - 1;
                        }
                    }

                    if (representative >= 0)
                    {
                        selectorWebs[local] = representative;
                    }
                }
            }
        }

        // 每个局部的 web 清单；第一个出现的 web 沿用原号，其余换新号。
        // 只有被读过的 web 参与分裂：没人读的定义（死存储）值不会被任何读取观察到，留在原变量里既安全，
        // 也不会把两臂里本来相同的赋值拆成互不相同的两句，破坏后面的公共前缀提升。
        var usedRoots = new HashSet<int>();
        foreach (var perStatement in reads.Values)
        {
            foreach (var representative in perStatement.Values)
            {
                usedRoots.Add(Find(representative));
            }
        }

        foreach (var representative in selectorWebs.Values)
        {
            usedRoots.Add(Find(representative));
        }

        var nextId = NextLocalId(method);
        var webId = new Dictionary<int, int>();
        var renamed = false;
        foreach (var (local, defs) in defsOf)
        {
            var roots = defs.Select(Find).Distinct().Where(usedRoots.Contains).OrderBy(root => root).ToArray();
            if (roots.Length <= 1)
            {
                continue;
            }

            var undefRoot = undefined.TryGetValue(local, out var undefDef) && usedRoots.Contains(Find(undefDef))
                ? Find(undefDef)
                : -1;
            if (undefRoot >= 0 && selectorWebs.TryGetValue(local, out var selCheck) && Find(selCheck) != undefRoot)
            {
                continue;
            }

            // 选择子或入口处已存活（形参 / 片段外部局部）的 web 沿用原号；没有选择子的照旧让第一个出现的沿用。
            var keeps = selectorWebs.TryGetValue(local, out var selected)
                ? Find(selected)
                : undefRoot >= 0
                    ? undefRoot
                    : roots[0];
            foreach (var root in roots)
            {
                webId[root] = root == keeps ? local : nextId++;
            }

            renamed = true;
        }

        var dropped = new HashSet<(int Block, int Index)>();
        if (dropDeadPureDefinitions)
        {
            var readLocals = usedRoots.Select(root => owner[root]).ToHashSet();
            foreach (var ((block, index), d) in definition)
            {
                if (!usedRoots.Contains(Find(d))
                    && readLocals.Contains(owner[d])
                    && graph.Nodes[block].Block.Statements[index] is SemanticStatement.Assign { Value: var value }
                    && Semantics.DeadLocalElimination.IsRemovableValue(value))
                {
                    dropped.Add((block, index));
                }
            }
        }

        if (!renamed && dropped.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var id in order)
        {
            var block = graph.Nodes[id].Block;
            var statements = block.Statements.ToBuilder();
            var changedBlock = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var readRename = new Dictionary<int, int>();
                if (reads.TryGetValue((id, index), out var perStatement))
                {
                    foreach (var (local, representative) in perStatement)
                    {
                        if (webId.TryGetValue(Find(representative), out var renamedId) && renamedId != local)
                        {
                            readRename[local] = renamedId;
                        }
                    }
                }

                int? defRename = null;
                if (definition.TryGetValue((id, index), out var d)
                    && webId.TryGetValue(Find(d), out var defId)
                    && defId != owner[d])
                {
                    defRename = defId;
                }

                if (readRename.Count == 0 && defRename is null)
                {
                    continue;
                }

                SemanticExpression Read(SemanticExpression expression) => expression switch
                {
                    SemanticExpression.Local local when readRename.TryGetValue(local.Id, out var next) =>
                        local with { Id = next },
                    SemanticExpression.Unknown { PendingReturnWordOf: int producer } pending
                        when readRename.TryGetValue(producer, out var next) =>
                        pending with { PendingReturnWordOf = next },
                    _ => expression
                };

                SemanticStatement next;
                if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    var value = SemanticExpressionRewrite.Expression(assign.Value, Read);
                    next = assign with
                    {
                        Target = defRename is { } renamedTarget ? target with { Id = renamedTarget } : target,
                        Value = value
                    };
                }
                else
                {
                    next = SemanticExpressionRewrite.Statement(statements[index], Read);
                }

                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changedBlock = true;
                }
            }

            if (dropped.Any(site => site.Block == id))
            {
                rewritten[id] = block with { Statements = [.. statements.Where((_, index) => !dropped.Contains((id, index)))] };
            }
            else if (changedBlock)
            {
                rewritten[id] = block with { Statements = statements.ToImmutable() };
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
            result.AddBlock(rewritten.GetValueOrDefault(block.Id, block));
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return RetypeFromFields(result, webId.Values.ToHashSet());
    }

    /// <summary>定义 <paramref name="defined"/> 杀掉同一局部的其余定义：按预聚合稀疏字掩码一次性清位，不逐定义遍历列表。</summary>
    private static void Kill(ulong[] current, (int Word, ulong Mask)[] sameLocalMasks, int defined)
    {
        foreach (var (wordIdx, mask) in sameLocalMasks)
        {
            current[wordIdx] &= ~mask;
        }

        current[defined >> 6] |= 1UL << (defined & 63);
    }

    /// <summary>
    /// <paramref name="blocks"/> 的逆后序（沿全部后继，含异常边）；从入口走不到的排在后面（按编号）。
    /// </summary>
    private static List<int> ReversePostOrder(ControlFlowGraph graph, IEnumerable<int> blocks)
    {
        var members = blocks.ToHashSet();
        var visited = new HashSet<int>();
        var postOrder = new List<int>(members.Count);
        var stack = new Stack<(int Block, int Next)>();
        if (members.Contains(graph.EntryBlock))
        {
            visited.Add(graph.EntryBlock);
            stack.Push((graph.EntryBlock, 0));
        }

        while (stack.Count > 0)
        {
            var (block, next) = stack.Pop();
            var successors = graph.Nodes[block].Successors;
            if (next < successors.Length)
            {
                stack.Push((block, next + 1));
                var target = successors[next].Target;
                if (members.Contains(target) && graph.Nodes.ContainsKey(target) && visited.Add(target))
                {
                    stack.Push((target, 0));
                }

                continue;
            }

            postOrder.Add(block);
        }

        postOrder.Reverse();
        postOrder.AddRange(members.Where(block => !visited.Contains(block)).Order());
        return postOrder;
    }

    private static int NextLocalId(SemanticMethod method) =>
        StructuredLocalNumbering.NextOuterId(
            method.Blocks.SelectMany(block => block.Statements)
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .Concat(SemanticLocalCollector.Collect(method)));

    /// <summary>这条语句读到的局部（赋值左边直接是局部时它不算读）。</summary>
    internal static IEnumerable<int> ReadLocals(SemanticStatement statement)
    {
        IEnumerable<SemanticExpression> roots = statement switch
        {
            SemanticStatement.Assign { Target: SemanticExpression.Local } assign => [assign.Value],
            _ => SemanticExpressionWalk.Roots(statement)
        };
        foreach (var root in roots)
        {
            foreach (var expression in SemanticExpressionWalk.All(root))
            {
                if (expression is SemanticExpression.Local local)
                {
                    yield return local.Id;
                }
                else if (expression is SemanticExpression.Unknown { PendingReturnWordOf: int producer })
                {
                    yield return producer;
                }
            }
        }
    }

    /// <param name="pinSelectors">
    /// 跳转表选择子引用的局部也不动（登记表按局部号记着它，改名的趟用）。分裂自己不用钉：它让选择子读到的那个 web 沿用原号。
    /// </param>
    internal static HashSet<int> SplittableLocals(
        SemanticMethod method,
        ControlFlowGraph graph,
        bool pinSelectors = true,
        bool pinAllCallIntrinsicArgs = false)
    {
        var seen = new HashSet<int>();
        var pinned = new HashSet<int>();
        if (pinSelectors)
        {
            foreach (var node in graph.Nodes.Values)
            {
                if (node.Switch is { } table)
                {
                    foreach (var expression in SemanticExpressionWalk.All(table.Selector))
                    {
                        if (expression is SemanticExpression.Local local)
                        {
                            pinned.Add(local.Id);
                        }
                    }
                }
            }
        }

        var statements = method.Blocks.SelectMany(block => block.Statements).ToArray();
        foreach (var statement in statements)
        {
            if (statement is SemanticStatement.Expression
                {
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "__test.keep_alive__" } keepAlive
                })
            {
                foreach (var keepNode in SemanticExpressionWalk.All(keepAlive))
                {
                    if (keepNode is SemanticExpression.Local keepLocal)
                    {
                        pinned.Add(keepLocal.Id);
                    }
                }
            }

            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (node is SemanticExpression.Local local)
                {
                    seen.Add(local.Id);
                }
                else if (pinAllCallIntrinsicArgs && node is SemanticExpression.Unknown { PendingReturnWordOf: int producer })
                {
                    // 复制合并允许恢复为形参，尚未定型的调用结果不能丢失局部身份。
                    pinned.Add(producer);
                }
            }
        }

        var dummyParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(
            statements,
            pinAllCallIntrinsicArgs ? AliasPinOptions.ForLocalCopyCoalescing : AliasPinOptions.ForLocalWebSplitting,
            pinned,
            dummyParams);

        foreach (var sym in method.Locals.Symbols.Values)
        {
            if (sym.IsCaptured)
            {
                pinned.Add(sym.Id);
            }
        }

        seen.ExceptWith(pinned);
        return seen;
    }

    /// <summary>
    /// 合并时的类型是几段值混出来的（同一个 w8 先后装枚举字段和 int 字段，局部定成了枚举）。拆开之后，这一段的定义全是读同一种标量字段：它就是那个类型。
    /// 引用类型不动：字段声明的基类不比局部已有的类型更准。
    /// 还没解出字段的读按指令宽度：这一段的定义全是 4 / 8 字节的读（<c>ldr x8, [x22]</c>），局部却标成更窄的整数
    /// （同一个 x8 另一段装的是 <c>ldrb</c> 读出的 bool，g3 AdsKeys.InitAdUnits），那个窄类型不是这一段的；按读宽定成整数，留给后面按字段定型
    /// （否则判空 <c>cbz x8</c> 写成了 <c>!this.AdUnits</c>）。
    /// </summary>
    private static SemanticMethod RetypeFromFields(SemanticMethod method, IReadOnlySet<int> webs)
    {
        var read = new Dictionary<int, TypeConstraint?>();
        var refCandidates = new Dictionary<int, (bool AllRefOrNull, bool HasRef)>();
        var poisonedRefToScalar = new Dictionary<int, (bool AllPureScalar, TypeConstraint? AgreedScalar)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                && webs.Contains(target.Id))
            {
                if (target.Type is TypeConstraint.ManagedReference)
                {
                    var peeled = PeelCast(value);
                    var isPureScalar = peeled is not SemanticExpression.Constant { Value: null }
                        && !(peeled is SemanticExpression.RuntimeIntrinsic { Name: var rn } && rn.StartsWith("metadata.type:", StringComparison.Ordinal))
                        && peeled.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum;
                    var prevState = poisonedRefToScalar.TryGetValue(target.Id, out var ps)
                        ? ps
                        : (AllPureScalar: true, AgreedScalar: (TypeConstraint?)null);
                    if (!isPureScalar || !prevState.AllPureScalar)
                    {
                        poisonedRefToScalar[target.Id] = (false, null);
                    }
                    else if (prevState.AgreedScalar is null || SameScalar(prevState.AgreedScalar, peeled.Type))
                    {
                        poisonedRefToScalar[target.Id] = (true, peeled.Type);
                    }
                    else
                    {
                        poisonedRefToScalar[target.Id] = (false, null);
                    }
                }

                if (target.Type is TypeConstraint.Integer { Width: < 64 })
                {
                    var peeled = PeelCast(value);
                    var isRef = peeled.Type is TypeConstraint.ManagedReference;
                    var isNullZero = peeled is SemanticExpression.Constant { Value: null or 0 or 0L or 0U or 0UL };
                    var prev = refCandidates.TryGetValue(target.Id, out var state) ? state : (AllRefOrNull: true, HasRef: false);
                    refCandidates[target.Id] = (prev.AllRefOrNull && (isRef || isNullZero), prev.HasRef || isRef);
                }

                if (target.Type is TypeConstraint.ManagedValue or TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.Float)
                {
                    var type = value switch
                    {
                        SemanticExpression.Field { Type: TypeConstraint.Integer or TypeConstraint.Float } field => field.Type,
                        SemanticExpression.RuntimeIntrinsic { Name: var name, AccessWidth: var width }
                            when width is 4 or 8
                                && name.StartsWith("load.", StringComparison.Ordinal)
                                && target.Type is TypeConstraint.Integer { Width: var held } && held < width * 8 =>
                            new TypeConstraint.Integer(width * 8, Signedness.Unknown, target.Type.Evidence),
                        _ => null
                    };
                    read[target.Id] = !read.TryGetValue(target.Id, out var seen) || (seen is not null && type is not null && SameScalar(seen, type)) ? type : null;
                }
            }
        }

        var retyped = read.Where(item => item.Value is not null).ToDictionary(item => item.Key, item => item.Value!);
        foreach (var (id, (allPureScalar, agreedScalar)) in poisonedRefToScalar)
        {
            if (allPureScalar && agreedScalar is not null && !retyped.ContainsKey(id))
            {
                retyped[id] = agreedScalar;
            }
        }

        if (retyped.Count > 0)
        {
            // Propagate unpoisoned scalar type to join locals whose only ManagedReference source was a copy from `retyped` (with other defs Unknown).
            var defsByTarget = method.Blocks
                .SelectMany(b => b.Statements)
                .OfType<SemanticStatement.Assign>()
                .Where(a => a.Target is SemanticExpression.Local { Type: TypeConstraint.ManagedReference })
                .GroupBy(a => ((SemanticExpression.Local)a.Target).Id);
            foreach (var grp in defsByTarget)
            {
                if (retyped.ContainsKey(grp.Key))
                {
                    continue;
                }

                TypeConstraint? propagated = null;
                var ok = true;
                foreach (var assign in grp)
                {
                    if (assign.Value is SemanticExpression.Local srcLoc && retyped.TryGetValue(srcLoc.Id, out var srcScalar))
                    {
                        if (propagated is null || SameScalar(propagated, srcScalar))
                        {
                            propagated = srcScalar;
                        }
                        else
                        {
                            ok = false;
                            break;
                        }
                    }
                    else if (assign.Value.Type is TypeConstraint.Unknown)
                    {
                        continue;
                    }
                    else
                    {
                        ok = false;
                        break;
                    }
                }

                if (ok && propagated is not null)
                {
                    retyped[grp.Key] = propagated;
                }
            }
        }

        var widenedRefLocals = new HashSet<int>();
        foreach (var (id, (allRefOrNull, hasRef)) in refCandidates)
        {
            if (allRefOrNull && hasRef && !retyped.ContainsKey(id))
            {
                retyped[id] = new TypeConstraint.Integer(64, Signedness.Unknown, Evidence.EvidenceSet.Empty);
                widenedRefLocals.Add(id);
            }
        }

        if (retyped.Count == 0)
        {
            return method;
        }

        if (widenedRefLocals.Count > 0)
        {
            var cleanedBlocks = new Dictionary<int, SemanticBlock>();
            foreach (var block in method.Blocks)
            {
                var changed = false;
                var builder = block.Statements.ToBuilder();
                for (var i = 0; i < builder.Count; i++)
                {
                    if (builder[i] is SemanticStatement.Assign { Target: SemanticExpression.Local t, Value: var rhs } assign
                        && widenedRefLocals.Contains(t.Id))
                    {
                        var peeledRhs = PeelCast(rhs);
                        if (!ReferenceEquals(peeledRhs, rhs) && peeledRhs.Type is TypeConstraint.ManagedReference)
                        {
                            builder[i] = assign with { Value = peeledRhs };
                            changed = true;
                        }
                    }
                }

                if (changed)
                {
                    cleanedBlocks[block.Id] = block with { Statements = builder.ToImmutable() };
                }
            }

            if (cleanedBlocks.Count > 0)
            {
                var updated = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
                {
                    EntryBlockId = method.EntryBlockId
                };
                updated.CopyMetadataFrom(method);
                foreach (var block in method.Blocks)
                {
                    updated.AddBlock(cleanedBlocks.GetValueOrDefault(block.Id, block));
                }

                foreach (var diagnostic in method.Diagnostics.Items)
                {
                    updated.Diagnostics.Add(diagnostic);
                }

                method = updated;
            }
        }

        return SemanticExpressionMap.Map(method, node =>
            node is SemanticExpression.Local local && retyped.TryGetValue(local.Id, out var type) && !SameScalar(local.Type, type) ? local with { Type = type } : node);
    }

    private static SemanticExpression PeelCast(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary
            {
                Operator: "cast" or "int_convert" or "uint_convert" or "truncate" or "zero_extend" or "sign_extend"
            } unary)
        {
            expression = unary.Operand;
        }

        return expression;
    }

    private static bool SameScalar(TypeConstraint left, TypeConstraint right) =>
        (left, right) switch
        {
            (TypeConstraint.Integer { Width: var a, Signedness: var c }, TypeConstraint.Integer { Width: var b, Signedness: var d }) => a == b && c == d,
            (TypeConstraint.Float { Width: var a }, TypeConstraint.Float { Width: var b }) => a == b,
            _ => false
        };
}
