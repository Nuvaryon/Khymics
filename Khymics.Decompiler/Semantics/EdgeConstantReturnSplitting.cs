using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record EdgeConstantReturnSplittingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 按入边上已经定下的值，把共用的 return 块拆开。
///
/// LLVM 把 <c>for (…) if (p) return false; return true;</c> 收成一条共用的 <c>ret</c>：返回值放进一个寄存器，
/// 各出口在跳过去之前把它定成 0 / 1，而且常和循环条件共用同一次比较（<c>r = i &gt;= n; if (i &lt; n) continue;</c>），
/// 循环里还要把上一轮的 r 抄来抄去。结构化之后就是 <c>num2 = num; … return (int)(num2 &amp; 1L) != 0;</c>。
/// 源码是各个出口自己 return 常量。
///
/// 做法：沿 CFG 前向传播局部的 0 / 1 事实（比较的结果、bool 型的值只能是 0 或 1），在条件分支的两条出边上按条件细化：
/// <c>if (r)</c> 两臂上 0/1 值的 r 分别是 1 / 0；同块里 <c>m = a &lt; b</c> 之后按同一比较或它的否定分支，两臂上 m 分别定成 1 / 0。
/// 只 return 一个局部的纯函数的块，按入边上那个局部的常量各建一份 <c>return f(c)</c>，入边改指过去。
///
/// 返回值常在 return 前面的汇合块里才算出来（<c>r = 1 ^ m; goto ret</c>），所以拆的是「纯计算尾链」：只给局部赋
/// 无调用的值、直跳到 return 的那串块，按每条进链的边把链走一遍。
///
/// 只拆编译器合并出来的返回：那个局部至少有两处赋值（是汇合出来的值），每条进链的边上都定成了常量，
/// 而且是这条路上亲手赋的旗标式的值（尾链里，或边的来处；常量 / 拷贝 / 比较）。
/// 源码自己写的 <c>bool ok = TryX(); if (ok) Log(); return ok;</c> 只有一处赋值、赋的是调用结果，原样保留。
///
/// 判据只用数据流与整数比较的代数性质：有序比较取否定只对整数成立（浮点有 NaN）；只追踪 0 和 1 两个值，
/// 它们在任何位宽、任何符号性下都是同一个数，不用猜寄存器宽度。不绑方法、类型或 Unity 版本。
/// </summary>
public static class EdgeConstantReturnSplitting
{
    private const int MaximumSelector = 255;

    public static EdgeConstantReturnSplittingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var assignments = new Dictionary<int, int>();
        var uses = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local assigned })
            {
                assignments[assigned.Id] = assignments.GetValueOrDefault(assigned.Id) + 1;
            }

            SemanticSubstitution.CountUses(statement, uses);
        }

        var selectors = SelectorLocals(method);
        var candidates = new Dictionary<int, (SemanticStatement.Return Return, SemanticExpression.Local Local)>();
        var selected = new Dictionary<int, SemanticStatement.Return>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.Length >= 1
                && block.Statements[^1] is SemanticStatement.Return { Value: { } value } returned
                && block.ExceptionSuccessors.IsDefaultOrEmpty
                && block.Id != method.EntryBlockId
                && InlineTemporaries(block, value, assignments, uses) is { } inlined)
            {
                if (ReturnedLocal(inlined) is { } local)
                {
                    candidates[block.Id] = (returned with { Value = inlined }, local);
                }
                else if (ReadsSelector(inlined, selectors))
                {
                    selected[block.Id] = returned with { Value = inlined };
                }
            }
        }

        // 跳转只许出现在块尾：数据流按「块尾一个终结符」逐边传播。
        if (candidates.Count == 0 && selected.Count == 0
            || method.Blocks.Any(block => block.Statements
                .Take(block.Statements.Length - 1)
                .Any(statement => statement is SemanticStatement.Branch or SemanticStatement.ConditionalBranch or SemanticStatement.IndirectBranch))
            || method.Blocks.SelectMany(block => block.Statements).Any(statement => statement is SemanticStatement.IndirectBranch))
        {
            return new EdgeConstantReturnSplittingResult(method, 0);
        }

        var edges = Analyse(method, selectors);

        var landingPads = method.Blocks
            .Where(block => !block.ExceptionSuccessors.IsDefaultOrEmpty)
            .SelectMany(block => block.ExceptionSuccessors)
            .ToHashSet();

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var added = new List<SemanticBlock>();
        var nextId = blocks.Keys.Max() + 1;
        var folded = 0;
        foreach (var (returnBlock, (returned, local)) in candidates)
        {
            if (assignments.GetValueOrDefault(local.Id) < 2)
            {
                continue;
            }

            // 尾链：只给局部赋无调用的值、再直跳进 R（或尾链里别的块）的块，返回值常在这里算（`r = 1 ^ m`）。
            // 进尾链的每条边按边上的事实把尾链走一遍：走到 R 时 L 必须定成常量，而且是这条路上亲手赋的
            // （尾链里，或边的来处）。有一条定不下来，整条尾链不拆。
            var tail = PureTail(returnBlock, method, landingPads);
            var groups = new SortedDictionary<long, List<(int From, EdgeArm Arm)>>();
            var complete = true;
            foreach (var block in method.Blocks)
            {
                if (tail.Contains(block.Id))
                {
                    continue;
                }

                foreach (var (arm, target) in Arms(block))
                {
                    if (!tail.Contains(target))
                    {
                        continue;
                    }

                    if (!edges.TryGetValue(new Edge(block.Id, arm), out var state)
                        || Walk(target, returnBlock, blocks, new Dictionary<int, Fact>(state), local.Id, selectors) is not { } walked
                        || !walked.Facts.TryGetValue(local.Id, out var fact)
                        || fact.Kind != FactKind.Constant
                        || !walked.Assigned && !AssignsFlag(block, local.Id))
                    {
                        complete = false;
                        continue;
                    }

                    if (!groups.TryGetValue(fact.Value, out var members))
                    {
                        members = [];
                        groups[fact.Value] = members;
                    }

                    members.Add((block.Id, arm));
                }
            }

            if (!complete || groups.Count == 0)
            {
                continue;
            }

            foreach (var (value, members) in groups)
            {
                var copy = new SemanticBlock(
                    nextId++,
                    [returned with { Value = Substitute(returned.Value!, local, value) }]);
                added.Add(copy);
                foreach (var (from, arm) in members)
                {
                    var source = rewritten.GetValueOrDefault(from, blocks[from]);
                    rewritten[from] = Redirect(source, arm, copy.Id);
                }

                folded += members.Count;
            }
        }

        foreach (var (returnBlock, returned) in selected)
        {
            SplitSelectedReturn(returnBlock, returned, method, blocks, landingPads, edges, selectors, rewritten, added, ref nextId, ref folded);
        }

        if (folded == 0)
        {
            return new EdgeConstantReturnSplittingResult(method, 0);
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            result.AddBlock(rewritten.GetValueOrDefault(block.Id, block));
        }

        foreach (var block in added)
        {
            result.AddBlock(block);
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return new EdgeConstantReturnSplittingResult(
            SemanticReachability.KeepReachable(result, new Dictionary<int, SemanticBlock>()),
            folded);
    }

    /// <summary>
    /// return 值读编译器选择子：try 区出口把去向记成小整数（<c>num = 4</c> / <c>num = 5</c>），finally 之后 <c>return flag &amp;&amp; num == 4</c>。
    /// 进尾链的每条边上整个值都定成常量时各自 return 那个常量（<c>foreach (…) if (…) return true; return false;</c> 的源码形状）。
    /// </summary>
    private static void SplitSelectedReturn(
        int returnBlock,
        SemanticStatement.Return returned,
        SemanticMethod method,
        Dictionary<int, SemanticBlock> blocks,
        HashSet<int> landingPads,
        Dictionary<Edge, Dictionary<int, Fact>> edges,
        IReadOnlySet<int> selectors,
        Dictionary<int, SemanticBlock> rewritten,
        List<SemanticBlock> added,
        ref int nextId,
        ref int folded)
    {
        var tail = PureTail(returnBlock, method, landingPads);
        var groups = new SortedDictionary<long, List<(int From, EdgeArm Arm)>>();
        foreach (var block in method.Blocks.Where(block => !tail.Contains(block.Id)))
        {
            foreach (var (arm, target) in Arms(block).Where(pair => tail.Contains(pair.Target)))
            {
                if (!edges.TryGetValue(new Edge(block.Id, arm), out var state)
                    || Walk(target, returnBlock, blocks, new Dictionary<int, Fact>(state), -1, selectors) is not { } walked
                    || Evaluate(Peeled(returned.Value!), walked.Facts) is not { Kind: FactKind.Constant, Value: var value })
                {
                    return;
                }

                if (!groups.TryGetValue(value, out var members))
                {
                    groups[value] = members = [];
                }

                members.Add((block.Id, arm));
            }
        }

        foreach (var (value, members) in groups)
        {
            var peeled = Peeled(returned.Value!);
            var copy = new SemanticBlock(
                nextId++,
                [returned with
                {
                    Value = SemanticExpressionRewrite.Expression(returned.Value!, node =>
                        ReferenceEquals(node, peeled) ? new SemanticExpression.Constant(value, peeled.Type, peeled.Evidence) : node)
                }]);
            added.Add(copy);
            foreach (var (from, arm) in members)
            {
                rewritten[from] = Redirect(rewritten.GetValueOrDefault(from, blocks[from]), arm, copy.Id);
            }

            folded += members.Count;
        }
    }

    private static SemanticExpression Peeled(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner, ..] } ? inner : value;

    private static bool ReadsSelector(SemanticExpression value, IReadOnlySet<int> selectors) =>
        selectors.Count > 0
        && SemanticExpressionWalk.All(value).All(node => node
            is SemanticExpression.Local
            or SemanticExpression.Constant
            or SemanticExpression.Unary
            or SemanticExpression.Binary
            or SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast" })
        && SemanticExpressionWalk.All(value).Any(node => node is SemanticExpression.Local local && selectors.Contains(local.Id));

    /// <summary>编译器选择子：每次赋值都是小的非负整数字面量、至少两种值，每次读都只是和字面量比相等。用户的 bool 旗标赋的是 0 / 1，这里要求不止是 0 / 1 才算。</summary>
    private static HashSet<int> SelectorLocals(SemanticMethod method)
    {
        var values = new Dictionary<int, HashSet<long>>();
        var rejected = new HashSet<int>();
        var reads = new Dictionary<int, int>();
        var tested = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var read = statement;
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (Literal(value) is { } literal and >= 0 and <= MaximumSelector)
                {
                    if (!values.TryGetValue(target.Id, out var seen))
                    {
                        values[target.Id] = seen = [];
                    }

                    seen.Add(literal);
                }
                else
                {
                    rejected.Add(target.Id);
                }

                read = new SemanticStatement.Expression(value, statement.Evidence);
            }

            foreach (var node in SemanticExpressionWalk.All(read))
            {
                switch (node)
                {
                    case SemanticExpression.Local local:
                        reads[local.Id] = reads.GetValueOrDefault(local.Id) + 1;
                        break;
                    case SemanticExpression.Binary { Operator: "==" or "!=" } equality:
                        if (Literal(equality.Right) is not null && ConvertedLocal(equality.Left) is { } left)
                        {
                            tested[left.Id] = tested.GetValueOrDefault(left.Id) + 1;
                        }
                        else if (Literal(equality.Left) is not null && ConvertedLocal(equality.Right) is { } right)
                        {
                            tested[right.Id] = tested.GetValueOrDefault(right.Id) + 1;
                        }

                        break;
                }
            }
        }

        return values
            .Where(pair => !rejected.Contains(pair.Key)
                && pair.Value.Count >= 2
                && pair.Value.Any(value => value > 1)
                && reads.GetValueOrDefault(pair.Key) == tested.GetValueOrDefault(pair.Key))
            .Select(pair => pair.Key)
            .ToHashSet();
    }

    private static SemanticExpression.Local? ConvertedLocal(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local local => local,
            SemanticExpression.Unary { Operator: "truncate" or "zero_extend" or "int_convert" or "cast", Type: TypeConstraint.Integer { Width: >= 8 } } conversion =>
                ConvertedLocal(conversion.Operand),
            _ => null
        };

    /// <summary>赋值之后这个局部的事实：选择子按字面量记（小整数在够宽的比较里不用猜位宽），别的按 0 / 1 求值。</summary>
    private static Fact? Assigned(int local, SemanticExpression value, IReadOnlyDictionary<int, Fact> state, IReadOnlySet<int> selectors) =>
        selectors.Contains(local) && Literal(value) is { } literal
            ? Fact.Of(literal)
            : Evaluate(value, state);

    /// <summary>
    /// return 前面同块里只为它算的临时（<c>t = 1 &amp; r; return t</c>）代进 return 值：每个临时只赋一次、只在这里用一次、
    /// 值是旗标式的。块里还有别的语句就不是候选。
    /// </summary>
    private static SemanticExpression? InlineTemporaries(
        SemanticBlock block,
        SemanticExpression value,
        IReadOnlyDictionary<int, int> assignments,
        IReadOnlyDictionary<int, int> uses)
    {
        for (var index = block.Statements.Length - 2; index >= 0; index--)
        {
            if (block.Statements[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local temporary, Value: var computed }
                || !IsFlagValue(computed)
                || assignments.GetValueOrDefault(temporary.Id) != 1
                || uses.GetValueOrDefault(temporary.Id) != 1
                || !Mentions(value, temporary.Id))
            {
                return null;
            }

            value = SemanticExpressionRewrite.Expression(value, node =>
                node is SemanticExpression.Local read && read.Id == temporary.Id ? computed : node);
        }

        return value;
    }

    /// <summary>return 值里只出现一个局部、其余是常量 / 运算 / ABI 返回转换时，就是那个局部。</summary>
    private static SemanticExpression.Local? ReturnedLocal(SemanticExpression value)
    {
        SemanticExpression.Local? found = null;
        foreach (var node in SemanticExpressionWalk.All(value))
        {
            switch (node)
            {
                case SemanticExpression.Local local:
                    if (found is not null && found.Id != local.Id)
                    {
                        return null;
                    }

                    found ??= local;
                    break;
                case SemanticExpression.Constant
                    or SemanticExpression.Unary
                    or SemanticExpression.Binary
                    or SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast" }:
                    break;
                default:
                    return null;
            }
        }

        return found;
    }

    /// <summary>
    /// 从 R 往回收「只给局部赋旗标式的值、再直跳进已收的块」的块。入口、落地点、挂着异常边的块不收：
    /// 它们的来路改不了。每块的后继都已在集合里，收出来的是一棵指向 R 的树，没有环。
    /// </summary>
    private static HashSet<int> PureTail(int returnBlock, SemanticMethod method, IReadOnlySet<int> landingPads)
    {
        var tail = new HashSet<int> { returnBlock };
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var block in method.Blocks)
            {
                if (!tail.Contains(block.Id)
                    && block.Id != method.EntryBlockId
                    && !landingPads.Contains(block.Id)
                    && block.ExceptionSuccessors.IsDefaultOrEmpty
                    && block.Statements.Length >= 1
                    && block.Statements[^1] is SemanticStatement.Branch { TargetBlock: var next }
                    && tail.Contains(next)
                    && block.Statements.Take(block.Statements.Length - 1).All(statement =>
                        statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
                        && IsFlagValue(value)))
                {
                    tail.Add(block.Id);
                    changed = true;
                }
            }
        }

        return tail;
    }

    /// <summary>按边上的事实沿尾链走到 R；返回到 R 时的事实，以及路上是否给 <paramref name="local"/> 赋过值。</summary>
    private static (Dictionary<int, Fact> Facts, bool Assigned)? Walk(
        int start,
        int returnBlock,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        Dictionary<int, Fact> state,
        int local,
        IReadOnlySet<int> selectors)
    {
        var assigned = false;
        var current = start;
        for (var steps = 0; current != returnBlock; steps++)
        {
            if (steps > blocks.Count || !blocks.TryGetValue(current, out var block))
            {
                return null;
            }

            foreach (var statement in block.Statements)
            {
                switch (statement)
                {
                    case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }:
                        if (Assigned(target.Id, value, state, selectors) is { } fact)
                        {
                            state[target.Id] = fact;
                        }
                        else
                        {
                            state.Remove(target.Id);
                        }

                        assigned |= target.Id == local;
                        break;
                    case SemanticStatement.Branch branch:
                        current = branch.TargetBlock;
                        break;
                }
            }
        }

        return (state, assigned);
    }

    /// <summary>边的来处最后一次给 <paramref name="local"/> 赋的是旗标式的值：常量、另一个局部的拷贝、不含调用的比较 / 逻辑式。</summary>
    private static bool AssignsFlag(SemanticBlock block, int local)
    {
        foreach (var statement in block.Statements.Reverse())
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                && target.Id == local)
            {
                return IsFlagValue(value);
            }
        }

        return false;
    }

    private static bool IsFlagValue(SemanticExpression value) =>
        value is SemanticExpression.Constant or SemanticExpression.Local
        || value is SemanticExpression.Binary or SemanticExpression.Unary
            && SemanticExpressionWalk.All(value).All(node => node
                is SemanticExpression.Local
                or SemanticExpression.Parameter
                or SemanticExpression.Constant
                or SemanticExpression.Field
                or SemanticExpression.Unary
                or SemanticExpression.Binary);

    /// <summary>局部换成常量，能定下来的运算顺手折掉（只折出 0 / 1）。</summary>
    private static SemanticExpression Substitute(SemanticExpression value, SemanticExpression.Local local, long constant) =>
        SemanticExpressionRewrite.Expression(value, node =>
        {
            if (node is SemanticExpression.Local read && read.Id == local.Id)
            {
                return new SemanticExpression.Constant(constant, read.Type, read.Evidence);
            }

            return node is SemanticExpression.Unary or SemanticExpression.Binary
                && Evaluate(node, Empty) is { Kind: FactKind.Constant } fact
                    ? new SemanticExpression.Constant(fact.Value, node.Type, node.Evidence)
                    : node;
        });

    // ------------------------------------------------------------------ 数据流

    private enum FactKind
    {
        /// <summary>值就是 <see cref="Fact.Value"/>（0 或 1）。</summary>
        Constant,

        /// <summary>值是 0 或 1，哪一个不知道。</summary>
        Boolean
    }

    private readonly record struct Fact(FactKind Kind, long Value)
    {
        public static Fact Of(long value) => new(FactKind.Constant, value);

        public static readonly Fact Boolean = new(FactKind.Boolean, 0);
    }

    private enum EdgeArm
    {
        Jump,
        True,
        False
    }

    private readonly record struct Edge(int From, EdgeArm Arm);

    private static readonly IReadOnlyDictionary<int, Fact> Empty = new Dictionary<int, Fact>();

    private static IEnumerable<(EdgeArm Arm, int Target)> Arms(SemanticBlock block)
    {
        switch (block.Statements.LastOrDefault())
        {
            case SemanticStatement.Branch branch:
                yield return (EdgeArm.Jump, branch.TargetBlock);
                break;
            case SemanticStatement.ConditionalBranch branch:
                yield return (EdgeArm.True, branch.TrueBlock);
                yield return (EdgeArm.False, branch.FalseBlock);
                break;
        }
    }

    private static SemanticBlock Redirect(SemanticBlock block, EdgeArm arm, int target)
    {
        var last = block.Statements[^1];
        SemanticStatement next = (last, arm) switch
        {
            (SemanticStatement.Branch branch, EdgeArm.Jump) => branch with { TargetBlock = target },
            (SemanticStatement.ConditionalBranch branch, EdgeArm.True) => branch with { TrueBlock = target },
            (SemanticStatement.ConditionalBranch branch, EdgeArm.False) => branch with { FalseBlock = target },
            _ => last
        };
        return new SemanticBlock(block.Id, block.Statements.SetItem(block.Statements.Length - 1, next), block.ExceptionSuccessors);
    }

    /// <summary>
    /// 每条出边上的事实。入口块、落地点（异常边从块中任意一点进来）不继承事实；取过地址的局部可能被调用改写，不追踪。
    /// 格只有「常量 0/1 → 0 或 1 → 不知道」三层，迭代必然收敛。
    /// </summary>
    private static Dictionary<Edge, Dictionary<int, Fact>> Analyse(SemanticMethod method, IReadOnlySet<int> selectors)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var landingPads = method.Blocks
            .Where(block => !block.ExceptionSuccessors.IsDefaultOrEmpty)
            .SelectMany(block => block.ExceptionSuccessors)
            .ToHashSet();
        var untracked = AddressTakenLocals(method);
        // 作 ref / out 实参交给调用的局部：调用之后的值是被调方写的（`value = null; TryGetValue(k, out value)`）。
        untracked.UnionWith(SemanticDefinitions.ByRefArguments(method));
        var tracked = FlagLocals(method);
        untracked.RemoveWhere(id => !tracked.Contains(id));
        var incoming = new Dictionary<int, List<Edge>>();
        foreach (var block in method.Blocks)
        {
            foreach (var (arm, target) in Arms(block))
            {
                if (!incoming.TryGetValue(target, out var list))
                {
                    list = [];
                    incoming[target] = list;
                }

                list.Add(new Edge(block.Id, arm));
            }
        }

        var edges = new Dictionary<Edge, Dictionary<int, Fact>>();
        var pending = new Queue<int>();
        var queued = new HashSet<int>();
        // 落地点只经异常边可达：也从这里起步，否则它们之后汇进正常路的块只按正常前驱合并，事实就错了。
        foreach (var start in landingPads.Prepend(method.EntryBlockId))
        {
            if (queued.Add(start))
            {
                pending.Enqueue(start);
            }
        }

        var budget = method.Blocks.Count * 16 + 64;
        while (pending.TryDequeue(out var id) && budget-- > 0)
        {
            queued.Remove(id);
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            Dictionary<int, Fact> state;
            if (id == method.EntryBlockId || landingPads.Contains(id))
            {
                state = [];
            }
            else if (EntryState(incoming.GetValueOrDefault(id), edges) is { } merged)
            {
                state = merged;
            }
            else
            {
                continue;
            }

            foreach (var (edge, facts) in Transfer(block, state, tracked, untracked, selectors))
            {
                if (edges.TryGetValue(edge, out var previous) && SameFacts(previous, facts))
                {
                    continue;
                }

                edges[edge] = facts;
                var target = Arms(block).First(pair => pair.Arm == edge.Arm).Target;
                if (queued.Add(target))
                {
                    pending.Enqueue(target);
                }
            }
        }

        // 没收敛（预算用完）就当什么都不知道：宁可不拆。
        return budget < 0 ? [] : edges;
    }

    private static Dictionary<int, Fact>? EntryState(List<Edge>? incoming, Dictionary<Edge, Dictionary<int, Fact>> edges)
    {
        Dictionary<int, Fact>? merged = null;
        foreach (var edge in incoming ?? [])
        {
            if (!edges.TryGetValue(edge, out var facts))
            {
                continue;
            }

            if (merged is null)
            {
                merged = new Dictionary<int, Fact>(facts);
                continue;
            }

            foreach (var (local, fact) in merged.ToList())
            {
                if (facts.TryGetValue(local, out var other) && Meet(fact, other) is { } met)
                {
                    merged[local] = met;
                }
                else
                {
                    merged.Remove(local);
                }
            }
        }

        return merged;
    }

    private static Fact? Meet(Fact left, Fact right) =>
        left == right ? left : IsBit(left) && IsBit(right) ? Fact.Boolean : null;

    private static bool IsBit(Fact fact) => fact.Kind == FactKind.Boolean || fact.Value is 0 or 1;

    private static bool SameFacts(Dictionary<int, Fact> left, Dictionary<int, Fact> right) =>
        left.Count == right.Count
        && left.All(pair => right.TryGetValue(pair.Key, out var other) && other == pair.Value);

    /// <summary>可能带 0/1 事实的局部：bool 型的，或至少有一次赋的是旗标式的值。别的局部永远是「不知道」，不进事实表。</summary>
    private static HashSet<int> FlagLocals(SemanticMethod method)
    {
        var result = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                && (target.Type is TypeConstraint.Integer { Width: 1 }
                    || value.Type is TypeConstraint.Integer { Width: 1 }
                    || IsFlagValue(value)))
            {
                result.Add(target.Id);
            }
        }

        return result;
    }

    private static HashSet<int> AddressTakenLocals(SemanticMethod method)
    {
        var result = new HashSet<int>();
        foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Unary { Operator: "&" or "ref" or "out", Operand: SemanticExpression.Local local })
            {
                result.Add(local.Id);
            }
        }

        return result;
    }

    /// <summary>
    /// 走一遍块里的语句，返回各条出边上的事实。块内记下「m 装着比较 E」，E 的操作数被改写（局部重新赋值；
    /// E 读内存时任何写内存 / 调用）就作废；块尾按条件细化两臂。
    /// </summary>
    private static IEnumerable<(Edge Edge, Dictionary<int, Fact> Facts)> Transfer(
        SemanticBlock block,
        Dictionary<int, Fact> state,
        HashSet<int> tracked,
        HashSet<int> untracked,
        IReadOnlySet<int> selectors)
    {
        var relations = new Dictionary<int, SemanticExpression.Binary>();
        foreach (var statement in block.Statements)
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }:
                {
                    var fact = !tracked.Contains(target.Id) || untracked.Contains(target.Id) ? null : Assigned(target.Id, value, state, selectors);
                    if (fact is { } known)
                    {
                        state[target.Id] = known;
                    }
                    else
                    {
                        state.Remove(target.Id);
                    }

                    foreach (var (copy, relation) in relations.ToList())
                    {
                        if (copy == target.Id || Mentions(relation, target.Id))
                        {
                            relations.Remove(copy);
                        }
                    }

                    if (WritesMemory(value))
                    {
                        KillMemoryRelations(relations);
                    }

                    if (!untracked.Contains(target.Id)
                        && value is SemanticExpression.Binary comparison
                        && IsComparison(comparison.Operator)
                        && !Mentions(comparison, target.Id)
                        && !WritesMemory(comparison))
                    {
                        relations[target.Id] = comparison;
                    }

                    break;
                }

                case SemanticStatement.ConditionalBranch branch:
                {
                    var decided = Evaluate(branch.Condition, state);
                    if (decided is not { Kind: FactKind.Constant } || decided.Value.Value != 0)
                    {
                        yield return (new Edge(block.Id, EdgeArm.True), Refine(state, relations, branch.Condition, positive: true));
                    }

                    if (decided is not { Kind: FactKind.Constant } || decided.Value.Value == 0)
                    {
                        yield return (new Edge(block.Id, EdgeArm.False), Refine(state, relations, branch.Condition, positive: false));
                    }

                    yield break;
                }

                case SemanticStatement.Branch:
                    yield return (new Edge(block.Id, EdgeArm.Jump), state);
                    yield break;

                default:
                    // 字段 / 元素写、调用语句、store：都可能改到比较读的内存。
                    KillMemoryRelations(relations);
                    break;
            }
        }
    }

    private static Dictionary<int, Fact> Refine(
        Dictionary<int, Fact> state,
        Dictionary<int, SemanticExpression.Binary> relations,
        SemanticExpression condition,
        bool positive)
    {
        var refined = new Dictionary<int, Fact>(state);
        Learn(refined, relations, condition, positive);
        return refined;
    }

    /// <summary>条件 <paramref name="condition"/> 取值为 <paramref name="positive"/> 时能定下的局部。</summary>
    private static void Learn(
        Dictionary<int, Fact> state,
        Dictionary<int, SemanticExpression.Binary> relations,
        SemanticExpression condition,
        bool positive)
    {
        switch (condition)
        {
            case SemanticExpression.Unary { Operator: "!" } not:
                Learn(state, relations, not.Operand, !positive);
                return;
            case SemanticExpression.Binary { Operator: "&&" } both when positive:
                Learn(state, relations, both.Left, true);
                Learn(state, relations, both.Right, true);
                return;
            case SemanticExpression.Binary { Operator: "||" } either when !positive:
                Learn(state, relations, either.Left, false);
                Learn(state, relations, either.Right, false);
                return;
            case var truth when BooleanLocal(truth, signChangeAllowed: true) is { } local:
                // 只有已知是 0/1 的局部，「非零」才等于「是 1」，「为零」才能不管位宽地说是 0。
                if (IsBoolean(state, local))
                {
                    state[local.Id] = Fact.Of(positive ? 1 : 0);
                }

                return;
            case SemanticExpression.Binary { Operator: "==" or "!=" } equality
                when TryLocalAgainstBit(equality, out var tested, out var bit) && IsBoolean(state, tested):
            {
                var equal = equality.Operator == "==" ? positive : !positive;
                state[tested.Id] = Fact.Of(equal ? bit : 1 - bit);
                return;
            }
        }

        if (condition is not SemanticExpression.Binary { Operator: var op } test || !IsComparison(op))
        {
            return;
        }

        foreach (var (copy, relation) in relations)
        {
            if (Equivalent(relation, test))
            {
                state[copy] = Fact.Of(positive ? 1 : 0);
            }
            else if (Negate(relation) is { } negated && Equivalent(negated, test))
            {
                state[copy] = Fact.Of(positive ? 0 : 1);
            }
        }
    }

    private static bool IsBoolean(IReadOnlyDictionary<int, Fact> state, SemanticExpression.Local local) =>
        state.TryGetValue(local.Id, out var fact)
            ? fact.Kind == FactKind.Boolean || fact.Value is 0 or 1
            : local.Type is TypeConstraint.Integer { Width: 1 };

    private static bool TryLocalAgainstBit(SemanticExpression.Binary equality, out SemanticExpression.Local local, out long bit)
    {
        (local, bit) = (null!, 0);
        var (left, right) = (equality.Left, equality.Right);
        if (Literal(right) is { } r and (0 or 1) && BooleanLocal(left, signChangeAllowed: r == 0) is { } l)
        {
            (local, bit) = (l, r);
            return true;
        }

        if (Literal(left) is { } lv and (0 or 1) && BooleanLocal(right, signChangeAllowed: lv == 0) is { } rl)
        {
            (local, bit) = (rl, lv);
            return true;
        }

        return false;
    }

    /// <summary>
    /// 0/1 局部外面包着的 <c>&amp; 1</c>（bool 在 w 寄存器里只看最低位）与位宽转换：对 0/1 值都是恒等。
    /// 只有一种例外：1 位的 1 符号扩展成 -1，所以和 1 比相等时只许零扩展。是不是 0/1 由调用方按事实核。
    /// </summary>
    private static SemanticExpression.Local? BooleanLocal(SemanticExpression expression, bool signChangeAllowed) =>
        expression switch
        {
            SemanticExpression.Local local => local,
            SemanticExpression.Binary { Operator: "&" } mask when Literal(mask.Right) == 1 =>
                BooleanLocal(mask.Left, signChangeAllowed),
            SemanticExpression.Binary { Operator: "&" } mask when Literal(mask.Left) == 1 =>
                BooleanLocal(mask.Right, signChangeAllowed),
            SemanticExpression.Unary { Operator: "zero_extend" or "truncate" } conversion
                when conversion.Type is TypeConstraint.Integer { Width: >= 1 } =>
                BooleanLocal(conversion.Operand, signChangeAllowed),
            SemanticExpression.Unary { Operator: "sign_extend" or "int_convert" or "cast" } conversion
                when signChangeAllowed && conversion.Type is TypeConstraint.Integer =>
                BooleanLocal(conversion.Operand, signChangeAllowed),
            _ => null
        };

    // ------------------------------------------------------------------ 求值

    /// <summary>只求 0 / 1：比较的结果、bool 型的值、0 / 1 之间的位运算。别的值一律不知道。</summary>
    private static Fact? Evaluate(SemanticExpression expression, IReadOnlyDictionary<int, Fact> state)
    {
        switch (expression)
        {
            case SemanticExpression.Constant constant:
                return Literal(constant) is { } value and (0 or 1) ? Fact.Of(value) : null;
            case SemanticExpression.Local local:
                return state.TryGetValue(local.Id, out var fact)
                    ? fact
                    : local.Type is TypeConstraint.Integer { Width: 1 } ? Fact.Boolean : null;
            case SemanticExpression.Unary { Operator: "!" } not:
                return Evaluate(not.Operand, state) switch
                {
                    { Kind: FactKind.Constant, Value: var bit and (0 or 1) } => Fact.Of(1 - bit),
                    { Kind: FactKind.Boolean } => Fact.Boolean,
                    _ => null
                };
            case SemanticExpression.Unary { Operator: "truncate" or "zero_extend" or "sign_extend" or "int_convert" or "cast" } conversion
                when conversion.Type is TypeConstraint.Integer { Width: > 1 }
                    || conversion.Type is TypeConstraint.Integer { Width: 1, Signedness: not Signedness.Signed }:
                // 0 和 1 在任何不窄于 1 位（且 1 位时无符号）的整数里都是它自己；选择子的小整数至少 8 位才放得下。
                return Evaluate(conversion.Operand, state) is { } converted
                    && (IsBit(converted) || conversion.Type is TypeConstraint.Integer { Width: >= 8 })
                        ? converted
                        : null;
            case SemanticExpression.Binary { Operator: var op } comparison when IsComparison(op):
            {
                if (ComparedValue(comparison.Left, state) is { Kind: FactKind.Constant } left
                    && ComparedValue(comparison.Right, state) is { Kind: FactKind.Constant } right
                    && !IsSignedBit(comparison.Left.Type)
                    && !IsSignedBit(comparison.Right.Type))
                {
                    return Fact.Of(Compare(op, left.Value, right.Value) ? 1 : 0);
                }

                return Fact.Boolean;
            }

            case SemanticExpression.Binary { Operator: "&" or "|" or "^" or "&&" or "||" } logic:
            {
                var left = Evaluate(logic.Left, state);
                var right = Evaluate(logic.Right, state);
                if (left is { Kind: FactKind.Constant } a && right is { Kind: FactKind.Constant } b)
                {
                    return Fact.Of(logic.Operator switch
                    {
                        "&" or "&&" => a.Value & b.Value,
                        "|" or "||" => a.Value | b.Value,
                        _ => a.Value ^ b.Value
                    });
                }

                // `0 & x` 不管 x 是什么都是 0；`1 | x` 却要 x 先是 0/1（`1 | 6` 是 7），不折。
                if (logic.Operator is "&" or "&&" && (left is { Kind: FactKind.Constant, Value: 0 } || right is { Kind: FactKind.Constant, Value: 0 }))
                {
                    return Fact.Of(0);
                }

                // `1 & x` 不管 x 是什么都只能是 0 或 1；x 已知时就是 x。
                if (logic.Operator is "&" && left is { Kind: FactKind.Constant, Value: 1 })
                {
                    return right ?? Fact.Boolean;
                }

                if (logic.Operator is "&" && right is { Kind: FactKind.Constant, Value: 1 })
                {
                    return left ?? Fact.Boolean;
                }

                return left is not null && right is not null ? Fact.Boolean : null;
            }

            default:
                return expression.Type is TypeConstraint.Integer { Width: 1 } ? Fact.Boolean : null;
        }
    }

    /// <summary>比较的操作数：另一边是选择子时字面量可以不是 0 / 1（<c>num == 4</c>）。</summary>
    private static Fact? ComparedValue(SemanticExpression operand, IReadOnlyDictionary<int, Fact> state) =>
        Evaluate(operand, state)
        ?? (Literal(operand) is { } value and >= 0 and <= MaximumSelector ? Fact.Of(value) : null);

    private static long? Literal(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant { Value: bool flag } => flag ? 1 : 0,
            SemanticExpression.Constant { Type: TypeConstraint.Float } => null,
            SemanticExpression.Constant { Value: float or double } => null,
            SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out var value) => value,
            _ => null
        };

    private static bool IsSignedBit(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: 1, Signedness: Signedness.Signed };

    private static bool Compare(string op, long left, long right) =>
        op switch
        {
            "==" => left == right,
            "!=" => left != right,
            "<" => left < right,
            "<=" => left <= right,
            ">" => left > right,
            _ => left >= right
        };

    private static bool IsComparison(string op) => op is "==" or "!=" or "<" or "<=" or ">" or ">=";

    // ------------------------------------------------------------------ 比较的等价与否定

    /// <summary>
    /// 比较的否定。<c>==</c> / <c>!=</c> 互为否定对任何类型都成立；有序比较只在整数上成立：浮点里
    /// <c>!(a &lt; b)</c> 不是 <c>a &gt;= b</c>（NaN 两边都是假）。
    /// </summary>
    private static SemanticExpression.Binary? Negate(SemanticExpression.Binary comparison)
    {
        var negated = comparison.Operator switch
        {
            "==" => "!=",
            "!=" => "==",
            "<" => ">=",
            ">=" => "<",
            "<=" => ">",
            ">" => "<=",
            _ => null
        };
        if (negated is null
            || comparison.Operator is not ("==" or "!=") && !IsIntegerComparison(comparison))
        {
            return null;
        }

        return comparison with { Operator = negated };
    }

    private static bool IsIntegerComparison(SemanticExpression.Binary comparison) =>
        comparison.Left.Type is not TypeConstraint.Float
        && comparison.Right.Type is not TypeConstraint.Float
        && (comparison.Left.Type is TypeConstraint.Integer || comparison.Right.Type is TypeConstraint.Integer);

    /// <summary>
    /// 两次比较判的是同一件事：规范成「左 &lt; 右」/「左 &lt;= 右」/「==」/「!=」后操作数一样。
    /// 整数上和常量比时 <c>x &gt; 0</c> 与 <c>x &gt;= 1</c> 是同一件事，按常量加一减一规范到 <c>&lt;</c>。
    /// </summary>
    private static bool Equivalent(SemanticExpression.Binary left, SemanticExpression.Binary right) =>
        Canonical(left) is { } a
        && Canonical(right) is { } b
        && a.Operator == b.Operator
        && ComparisonSignedness(left) == ComparisonSignedness(right)
        && (SameValue(a.Left, b.Left) && SameValue(a.Right, b.Right)
            || a.Operator is "==" or "!=" && SameValue(a.Left, b.Right) && SameValue(a.Right, b.Left));

    private static (string Operator, SemanticExpression Left, SemanticExpression Right)? Canonical(SemanticExpression.Binary comparison)
    {
        var (op, left, right) = comparison.Operator switch
        {
            ">" => ("<", comparison.Right, comparison.Left),
            ">=" => ("<=", comparison.Right, comparison.Left),
            var same => (same, comparison.Left, comparison.Right)
        };
        if (op is "==" or "!=")
        {
            return (op, left, right);
        }

        if (!IsIntegerComparison(comparison))
        {
            return null;
        }

        // a <= k  ⇔  a < k+1；k <= a  ⇔  k-1 < a。只调不越过 0 与 int 上界的常量：无符号比较里 -1 是最大值，
        // 越过 0 就把恒真比较变成恒假。
        if (op == "<=" && right is SemanticExpression.Constant upperBound
            && Literal(upperBound) is { } upper and >= 0 and < int.MaxValue)
        {
            return ("<", left, upperBound with { Value = upper + 1 });
        }

        if (op == "<=" && left is SemanticExpression.Constant lowerBound
            && Literal(lowerBound) is { } lower and >= 1 and <= int.MaxValue)
        {
            return ("<", lowerBound with { Value = lower - 1 }, right);
        }

        return (op, left, right);
    }

    /// <summary>比较的符号性在操作数类型上：有一边是无符号就按无符号比。</summary>
    private static Signedness? ComparisonSignedness(SemanticExpression.Binary comparison) =>
        (comparison.Left.Type, comparison.Right.Type) switch
        {
            (TypeConstraint.Integer { Signedness: Signedness.Unsigned }, _) or (_, TypeConstraint.Integer { Signedness: Signedness.Unsigned }) =>
                Signedness.Unsigned,
            (TypeConstraint.Integer { Signedness: Signedness.Signed }, _) or (_, TypeConstraint.Integer { Signedness: Signedness.Signed }) =>
                Signedness.Signed,
            _ => null
        };

    private static bool SameValue(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
            (SemanticExpression.Constant, SemanticExpression.Constant) =>
                Literal(left) is { } a && Literal(right) is { } b && a == b,
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                a.Key == b.Key
                && a.IsStatic == b.IsStatic
                && (a.Receiver is null && b.Receiver is null
                    || a.Receiver is { } ar && b.Receiver is { } br && SameValue(ar, br)),
            (SemanticExpression.Unary a, SemanticExpression.Unary b) =>
                a.Operator == b.Operator && SameWidth(a.Type, b.Type) && SameValue(a.Operand, b.Operand),
            (SemanticExpression.Binary a, SemanticExpression.Binary b) =>
                a.Operator == b.Operator && SameValue(a.Left, b.Left) && SameValue(a.Right, b.Right),
            _ => false
        };

    private static bool SameWidth(TypeConstraint left, TypeConstraint right) =>
        left is TypeConstraint.Integer a && right is TypeConstraint.Integer b
            ? a.Width == b.Width && a.Signedness == b.Signedness
            : left.GetType() == right.GetType();

    private static bool Mentions(SemanticExpression expression, int local) =>
        SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Local read && read.Id == local);

    private static bool WritesMemory(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(WritesMemoryNode);

    private static bool WritesMemoryNode(SemanticExpression expression) =>
        expression is SemanticExpression.Call
            or SemanticExpression.NewObject
            or SemanticExpression.NewArray
            or SemanticExpression.Lambda
            or SemanticExpression.Await
            or SemanticExpression.RuntimeIntrinsic
            or SemanticExpression.Unknown;

    /// <summary>读内存的比较（字段 / 元素）遇到可能写内存的语句就作废。</summary>
    private static void KillMemoryRelations(Dictionary<int, SemanticExpression.Binary> relations)
    {
        foreach (var (copy, relation) in relations.ToList())
        {
            if (SemanticExpressionWalk.All(relation).Any(node => node is SemanticExpression.Field or SemanticExpression.ArrayElement))
            {
                relations.Remove(copy);
            }
        }
    }
}
