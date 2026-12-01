using System.Collections;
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

        var generated = new Dictionary<int, BitArray>();
        foreach (var id in order)
        {
            var all = new BitArray(total);
            var statements = graph.Nodes[id].Block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                if (definition.TryGetValue((id, index), out var d))
                {
                    all[d] = true;
                }
            }

            generated[id] = all;
        }

        var inSet = order.ToDictionary(id => id, _ => new BitArray(total));
        var outSet = order.ToDictionary(id => id, _ => new BitArray(total));
        foreach (var bit in undefined.Values)
        {
            inSet[graph.EntryBlock][bit] = true;
        }

        // 前向数据流按逆后序扫：一轮里前驱（回边除外）都先算过，轮数只随循环嵌套深度增长。
        // 按块编号扫在几万块的方法里要几十轮，每轮每块复制整条位向量（不动点相同，只是收敛快慢）。
        var sweep = ReversePostOrder(graph, inSet.Keys);
        for (var round = 0; round < 64; round++)
        {
            var changed = false;
            foreach (var id in sweep)
            {
                var incoming = new BitArray(inSet[id]);
                foreach (var edge in graph.Nodes[id].Predecessors)
                {
                    if (!outSet.TryGetValue(edge.Source, out var fromOut))
                    {
                        continue;
                    }

                    // 异常边：落地点看到的是受保护块里任何一处之后的状态，保守取「入口状态 ∪ 块内全部定义」。
                    incoming.Or(edge.Kind == StructuredEdgeKind.Exception
                        ? new BitArray(inSet[edge.Source]).Or(generated[edge.Source])
                        : fromOut);
                }

                if (!Same(incoming, inSet[id]))
                {
                    inSet[id] = incoming;
                    changed = true;
                }

                var current = new BitArray(inSet[id]);
                Transfer(graph.Nodes[id].Block.Statements, id, definition, owner, defsOf, current);
                if (!Same(current, outSet[id]))
                {
                    outSet[id] = current;
                    changed = true;
                }
            }

            if (!changed)
            {
                break;
            }

            if (round == 63)
            {
                return method;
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
        foreach (var id in order)
        {
            var current = new BitArray(inSet[id]);
            var statements = graph.Nodes[id].Block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                foreach (var local in ReadLocals(statements[index]).Where(splittable.Contains).Distinct())
                {
                    var representative = -1;
                    foreach (var d in defsOf[local])
                    {
                        if (!current[d])
                        {
                            continue;
                        }

                        if (representative < 0)
                        {
                            representative = d;
                        }
                        else
                        {
                            Union(representative, d);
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
                    Kill(current, defsOf[owner[d2]], d2);
                }
            }

            if (graph.Nodes[id].Switch is { } table)
            {
                foreach (var local in SemanticExpressionWalk.All(table.Selector).OfType<SemanticExpression.Local>().Select(local => local.Id).Where(splittable.Contains).Distinct())
                {
                    // 同一个局部给几张表当选择子时，那几个 web 都得叫原号：并成一个。
                    var representative = selectorWebs.GetValueOrDefault(local, -1);
                    foreach (var d in defsOf[local])
                    {
                        if (!current[d])
                        {
                            continue;
                        }

                        if (representative < 0)
                        {
                            representative = d;
                        }
                        else
                        {
                            Union(representative, d);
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

            // 选择子读到的那个 web 沿用原号；没有选择子的照旧让第一个出现的沿用。
            var keeps = selectorWebs.TryGetValue(local, out var selected) ? Find(selected) : roots[0];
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

                SemanticExpression Read(SemanticExpression expression) =>
                    expression is SemanticExpression.Local local && readRename.TryGetValue(local.Id, out var next)
                        ? local with { Id = next }
                        : expression;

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

    private static void Transfer(
        ImmutableArray<SemanticStatement> statements,
        int block,
        Dictionary<(int Block, int Index), int> definition,
        List<int> owner,
        Dictionary<int, List<int>> defsOf,
        BitArray current)
    {
        for (var index = 0; index < statements.Length; index++)
        {
            if (definition.TryGetValue((block, index), out var d))
            {
                Kill(current, defsOf[owner[d]], d);
            }
        }
    }

    /// <summary>定义 <paramref name="defined"/> 杀掉同一局部的其余定义：只清这个局部自己那几位，不扫整条位向量。</summary>
    private static void Kill(BitArray current, List<int> sameLocal, int defined)
    {
        foreach (var other in sameLocal)
        {
            current[other] = false;
        }

        current[defined] = true;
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

    private static bool Same(BitArray left, BitArray right)
    {
        if (left.Length != right.Length)
        {
            return false;
        }

        // 按 32 位一字比；尾字只比有效位。
        var words = (left.Length + 31) / 32;
        var leftWords = System.Buffers.ArrayPool<int>.Shared.Rent(words);
        var rightWords = System.Buffers.ArrayPool<int>.Shared.Rent(words);
        try
        {
            left.CopyTo(leftWords, 0);
            right.CopyTo(rightWords, 0);
            var full = left.Length / 32;
            if (!leftWords.AsSpan(0, full).SequenceEqual(rightWords.AsSpan(0, full)))
            {
                return false;
            }

            var tail = left.Length % 32;
            if (tail == 0)
            {
                return true;
            }

            var mask = (int)((1u << tail) - 1);
            return (leftWords[full] & mask) == (rightWords[full] & mask);
        }
        finally
        {
            System.Buffers.ArrayPool<int>.Shared.Return(leftWords);
            System.Buffers.ArrayPool<int>.Shared.Return(rightWords);
        }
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
            }
        }
    }

    /// <param name="pinSelectors">
    /// 跳转表选择子引用的局部也不动（登记表按局部号记着它，改名的趟用）。分裂自己不用钉：它让选择子读到的那个 web 沿用原号。
    /// </param>
    internal static HashSet<int> SplittableLocals(SemanticMethod method, ControlFlowGraph graph, bool pinSelectors = true)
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

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local target } assign:
                    seen.Add(target.Id);
                    Visit(assign.Value, seen, pinned);
                    break;
                case SemanticStatement.Assign assign:
                    PinInPlaceReceiver(assign.Target, pinned);
                    Visit(assign.Target, seen, pinned);
                    Visit(assign.Value, seen, pinned);
                    break;
                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        Visit(root, seen, pinned);
                    }

                    break;
            }
        }

        seen.ExceptWith(pinned);
        return seen;
    }

    /// <summary>字段 / 元素写：接收者要是值类型（或说不清类型）的局部，这次写就是对它的原地修改。</summary>
    private static void PinInPlaceReceiver(SemanticExpression target, HashSet<int> pinned)
    {
        var receiver = target switch
        {
            SemanticExpression.Field { Receiver: { } r } => r,
            SemanticExpression.ArrayElement element => element.Array,
            _ => null
        };
        if (receiver is SemanticExpression.Local local && local.Type is not TypeConstraint.ManagedReference)
        {
            pinned.Add(local.Id);
        }
    }

    private static void Visit(SemanticExpression expression, HashSet<int> seen, HashSet<int> pinned)
    {
        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            switch (node)
            {
                case SemanticExpression.Local local:
                    seen.Add(local.Id);
                    break;
                case SemanticExpression.Lambda lambda:
                    foreach (var inner in SemanticExpressionWalk.All(lambda))
                    {
                        if (inner is SemanticExpression.Local captured)
                        {
                            pinned.Add(captured.Id);
                        }
                    }

                    break;
                case SemanticExpression.Call call:
                    if (call.Receiver is SemanticExpression.Local receiver
                        && receiver.Type is not TypeConstraint.ManagedReference)
                    {
                        pinned.Add(receiver.Id);
                    }

                    if (call.StructureReturn is SemanticExpression.Local sret)
                    {
                        pinned.Add(sret.Id);
                    }

                    for (var i = 0; i < call.Arguments.Length; i++)
                    {
                        if (call.Arguments[i] is not SemanticExpression.Local argument)
                        {
                            continue;
                        }

                        var byRef = !call.ParameterTypes.IsDefaultOrEmpty && i < call.ParameterTypes.Length
                            ? call.ParameterTypes[i] is TypeConstraint.ManagedByRef
                            : argument.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef;
                        if (byRef)
                        {
                            pinned.Add(argument.Id);
                        }
                    }

                    break;
                case SemanticExpression.RuntimeIntrinsic intrinsic:
                    foreach (var argument in intrinsic.Arguments)
                    {
                        if (argument is SemanticExpression.Local local
                            && local.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef)
                        {
                            pinned.Add(local.Id);
                        }
                    }

                    break;
                case SemanticExpression.Unary unary
                    when unary.Operand is SemanticExpression.Local operand
                         && (unary.Operator.Contains("addr", StringComparison.OrdinalIgnoreCase)
                             || unary.Operator is "&" or "ref" or "out"):
                    pinned.Add(operand.Id);
                    break;
            }
        }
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
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue or TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.Float } target, Value: var value }
                && webs.Contains(target.Id))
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

        var retyped = read.Where(item => item.Value is not null).ToDictionary(item => item.Key, item => item.Value!);
        if (retyped.Count == 0)
        {
            return method;
        }

        return SemanticExpressionMap.Map(method, node =>
            node is SemanticExpression.Local local && retyped.TryGetValue(local.Id, out var type) && !SameScalar(local.Type, type) ? local with { Type = type } : node);
    }

    private static bool SameScalar(TypeConstraint left, TypeConstraint right) =>
        (left, right) switch
        {
            (TypeConstraint.Integer { Width: var a, Signedness: var c }, TypeConstraint.Integer { Width: var b, Signedness: var d }) => a == b && c == d,
            (TypeConstraint.Float { Width: var a }, TypeConstraint.Float { Width: var b }) => a == b,
            _ => false
        };
}
