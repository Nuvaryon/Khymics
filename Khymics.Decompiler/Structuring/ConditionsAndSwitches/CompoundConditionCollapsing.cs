using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 在块图上把短路求值的条件链收回一个复合条件，再交给尾巴复制与区域归约。
///
/// C# 的 <c>if (a || b) X; else Y;</c> 编出来是两块：A 测 a，真去 X、假去 B；B 只测 b，真去 X、假去 Y。
/// X 因此有两个前驱，后面的尾巴复制把它抄进 A、B 各一份（<c>if (a) X; else if (b) X; else Y;</c>），
/// 或者 clang 合并过的 <c>return true</c> 被当成两处源码各拆一份——`||` 就再也拼不回来
/// （四个游戏里产物的 `||` 只有源码的 22%–44%）。在复制之前先合：
/// <list type="bullet">
/// <item>A 假去 B、B 真去 A 的真后继：<c>a || b</c>；B 假去 A 的真后继：<c>a || !b</c>。</item>
/// <item>A 真去 B、B 假去 A 的假后继：<c>a &amp;&amp; b</c>；B 真去 A 的假后继：<c>a &amp;&amp; !b</c>。</item>
/// </list>
/// 语义完全相同：b 只在 A 那一测没定下来时才求值，短路正是这样。B 必须只有 A 一个前驱（含异常边）、
/// 和 A 同一组异常后继，除了条件分支只能有给条件准备的单次使用临时量（<c>t = op_Equality(x, null); if (t)</c>）：
/// 临时量在方法里只被这一处读，读在条件里无条件先求值的位置（之前只算寄存器值），代回条件之后求值的时刻与次序都不变。
/// 两个条件都得是 bool（寄存器宽度推出来的整数写成 <c>a || b</c> 编不过）。跳转表核实过的越界守卫不并
/// （并了就认不出它是守卫）；只是有一条边通到分发块的普通条件照并。判据只看块图与数据流，不绑类型名、方法名或 Unity 版本。
/// </summary>
internal static class CompoundConditionCollapsing
{
    private const int MaximumMerges = 4096;

    public static SemanticMethod Apply(SemanticMethod method, ISwitchStructureProvider? switches = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var current = method;
        var merged = 0;
        while (merged < MaximumMerges && TryMergeOne(current, blocks, switches))
        {
            merged++;
            if (switches is not null)
            {
                current = Rebuild(method, blocks);
            }
        }

        if (merged == 0)
        {
            return method;
        }

        return switches is not null ? current : Rebuild(method, blocks);
    }

    private static SemanticMethod Rebuild(SemanticMethod original, Dictionary<int, SemanticBlock> blocks)
    {
        var result = new SemanticMethod(original.Method, original.IsStatic, original.ReturnType, original.Parameters)
        {
            EntryBlockId = original.EntryBlockId
        };
        result.CopyMetadataFrom(original);
        foreach (var block in original.Blocks)
        {
            if (blocks.TryGetValue(block.Id, out var kept))
            {
                result.AddBlock(kept);
            }
        }

        foreach (var diagnostic in original.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return result;
    }

    private static bool TryMergeOne(SemanticMethod method, Dictionary<int, SemanticBlock> blocks, ISwitchStructureProvider? switches)
    {
        var predecessors = new Dictionary<int, int>();
        foreach (var block in blocks.Values)
        {
            // 跳转表的 case 边也是前驱：看不见它的话，是 case 目标的块会被当成只有一个前驱并掉，表就指向不存在的块了。
            var successors = block.Statements.LastOrDefault() is SemanticStatement.IndirectBranch
                && switches?.GetSwitch(method, block) is { } table
                    ? table.Cases.Select(item => item.TargetBlock).Append(table.DefaultBlock)
                    : SemanticReachability.Successors(block);
            foreach (var successor in successors.Distinct())
            {
                predecessors[successor] = predecessors.GetValueOrDefault(successor) + 1;
            }
        }

        var landingPads = blocks.Values
            .Where(block => !block.ExceptionSuccessors.IsDefaultOrEmpty)
            .SelectMany(block => block.ExceptionSuccessors)
            .ToHashSet();
        var uses = new Dictionary<int, int>();
        var definitions = new Dictionary<int, int>();
        foreach (var statement in blocks.Values.SelectMany(block => block.Statements))
        {
            SemanticSubstitution.CountUses(statement, uses);
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local defined })
            {
                definitions[defined.Id] = definitions.GetValueOrDefault(defined.Id) + 1;
            }
        }

        foreach (var outer in blocks.Values.OrderBy(block => block.Id))
        {
            if (outer.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch first
                || first.TrueBlock == first.FalseBlock
                || !ConditionMergePass.IsBooleanValued(first.Condition))
            {
                continue;
            }

            foreach (var innerId in new[] { first.FalseBlock, first.TrueBlock })
            {
                if (Test(outer, innerId) is not { } test
                    || Fold(test.Statements, test.Branch.Condition, uses, definitions) is not { } condition
                    || !ConditionMergePass.IsBooleanValued(condition)
                    || new[] { first.TrueBlock, first.FalseBlock, test.Branch.TrueBlock, test.Branch.FalseBlock }
                        .Any(target => GuardsDispatch(target, outer.Id, test.Chain)))
                {
                    continue;
                }

                var second = test.Branch;
                (string Operator, bool Negate, int True, int False)? shape = innerId == first.FalseBlock
                    ? second.TrueBlock == first.TrueBlock ? ("||", false, first.TrueBlock, second.FalseBlock)
                    : second.FalseBlock == first.TrueBlock ? ("||", true, first.TrueBlock, second.TrueBlock)
                    : null
                    : second.FalseBlock == first.FalseBlock ? ("&&", false, second.TrueBlock, first.FalseBlock)
                    : second.TrueBlock == first.FalseBlock ? ("&&", true, second.FalseBlock, first.FalseBlock)
                    : null;
                if (shape is not { } merge)
                {
                    continue;
                }

                var right = merge.Negate ? StructuredStatementFactory.Negate(condition) : condition;
                var evidence = first.Evidence.Union(second.Evidence);
                var compound = new SemanticExpression.Binary(merge.Operator, first.Condition, right, first.Condition.Type, evidence);
                blocks[outer.Id] = outer with
                {
                    Statements = outer.Statements.SetItem(
                        outer.Statements.Length - 1,
                        new SemanticStatement.ConditionalBranch(compound, merge.True, merge.False, evidence)),
                    ExceptionSuccessors = test.Handlers
                };
                foreach (var removed in test.Chain)
                {
                    blocks.Remove(removed);
                }

                return true;
            }

            // 值的短路（`bool x = a && b` 编出来的形状）：一臂只给 b 求值写进 x，另一臂只把常量 0 / 1 写进同一个 x，
            // 两臂落到同一个汇合点 J。A 直接写 x = a && b（或 !a || b、a || b、!a && b）再跳 J：汇合点的 φ 收成一个值，
            // 后面的尾巴复制不会把 J 抄进两臂、把 b 和常量各自代进 J 里的运算。
            if (ValueMerge(outer, first) is { } valued)
            {
                blocks[outer.Id] = outer with
                {
                    Statements = outer.Statements
                        .RemoveAt(outer.Statements.Length - 1)
                        .AddRange(valued.Assign, new SemanticStatement.Branch(valued.Join, valued.Assign.Evidence))
                };
                foreach (var removed in valued.Removed)
                {
                    blocks.Remove(removed);
                }

                return true;
            }
        }

        return false;

        int ResolveThrough(int id)
        {
            var currentId = id;
            var visited = new HashSet<int>();
            while (visited.Add(currentId)
                && blocks.TryGetValue(currentId, out var candidate)
                && candidate.Statements.Length == 1
                && candidate.Statements[0] is SemanticStatement.Branch jump)
            {
                currentId = jump.TargetBlock;
            }

            return currentId;
        }

        // 去处是一处分发（间接分支块），而这两测里有一测正是那张表核实过的越界守卫（`idx > N` 去 default）：不并——
        // 守卫并进复合条件之后提供者就认不出它，分发块自己那条走不到的 default 会被当真。
        // 表的事实问不到时也不并（不知道谁是守卫）。别的条件只是碰巧一条边通到分发块（比较树收成的分发没有守卫；
        // `if (a || b) X; else switch (c) { … }` 的 b）：照并，否则后面的尾巴复制把 X 抄成两份，`||` 再也拼不回来。
        bool GuardsDispatch(int target, int outerId, IReadOnlyCollection<int> inner)
        {
            var resolved = ResolveThrough(target);
            return blocks.TryGetValue(resolved, out var reached)
                && reached.Statements.LastOrDefault() is SemanticStatement.IndirectBranch
                && (switches?.GetSwitch(method, reached) is not { } table
                    || table.GuardBlock is { } guard && (guard == outerId || inner.Contains(guard)));
        }

        (SemanticStatement.Assign Assign, int Join, List<int> Removed)? ValueMerge(SemanticBlock outer, SemanticStatement.ConditionalBranch first)
        {
            foreach (var valueIsTrue in new[] { true, false })
            {
                var (valueStart, constantStart) = valueIsTrue ? (first.TrueBlock, first.FalseBlock) : (first.FalseBlock, first.TrueBlock);
                if (ValueArm(outer, valueStart) is not { } arm
                    || arm.Statements[^1] is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var assigned }
                    || Fold(arm.Statements.Take(arm.Statements.Count - 1).ToList(), assigned, uses, definitions) is not { } value
                    || !ConditionMergePass.IsBooleanValued(value)
                    || ConstantArm(outer, constantStart, arm.Join, target.Id) is not { } constant
                    || blocks.TryGetValue(ResolveThrough(arm.Join), out var join) && join.Statements.LastOrDefault() is SemanticStatement.IndirectBranch)
                {
                    continue;
                }

                // x = a ? b : K（值在真臂）或 x = a ? K : b（值在假臂）。
                var (@operator, negate) = valueIsTrue
                    ? constant.Value ? ("||", true) : ("&&", false)
                    : constant.Value ? ("||", false) : ("&&", true);
                var evidence = first.Evidence.Union(arm.Statements[^1].Evidence);
                var left = negate ? StructuredStatementFactory.Negate(first.Condition) : first.Condition;
                // x 常是寄存器宽度的整数（存 0 / 1）：复合值本身是 bool，写进整数局部时由发射层补转换。
                var compound = new SemanticExpression.Binary(@operator, left, value, new TypeConstraint.Integer(1, Signedness.Unsigned, evidence), evidence);
                return (new SemanticStatement.Assign(target, compound, evidence), arm.Join, [.. arm.Chain, .. constant.Removable]);
            }

            return null;
        }

        // 值那一臂：从 A 的后继起只经 goto 相连、每块只有上一块一个前驱的一串直线块；第一个不止一个前驱的块就是汇合点。
        (List<int> Chain, List<SemanticStatement> Statements, int Join)? ValueArm(SemanticBlock outer, int start)
        {
            var chain = new List<int>();
            var statements = new List<SemanticStatement>();
            var current = start;
            while (predecessors.GetValueOrDefault(current) == 1)
            {
                if (current == outer.Id
                    || current == method.EntryBlockId
                    || landingPads.Contains(current)
                    || chain.Contains(current)
                    || !blocks.TryGetValue(current, out var block)
                    || !block.ExceptionSuccessors.SequenceEqual(outer.ExceptionSuccessors)
                    || block.Statements.LastOrDefault() is not SemanticStatement.Branch { TargetBlock: var next })
                {
                    return null;
                }

                chain.Add(current);
                statements.AddRange(block.Statements.Take(block.Statements.Length - 1));
                current = next;
            }

            return chain.Count == 0 || statements.Count == 0 || current == outer.Id ? null : (chain, statements, current);
        }

        // 常量那一臂：经空跳板（可以与别的路径共用）走到汇合点，一路上只有一句 x = 0 / 1。只有这条路才走到的开头那几块随合并删掉。
        (bool Value, List<int> Removable)? ConstantArm(SemanticBlock outer, int start, int joinId, int localId)
        {
            var removable = new List<int>();
            var seen = new HashSet<int>();
            var exclusive = true;
            SemanticStatement? only = null;
            var current = start;
            while (current != joinId)
            {
                if (current == outer.Id
                    || current == method.EntryBlockId
                    || landingPads.Contains(current)
                    || !seen.Add(current)
                    || seen.Count > 8
                    || !blocks.TryGetValue(current, out var block)
                    || !block.ExceptionSuccessors.SequenceEqual(outer.ExceptionSuccessors)
                    || block.Statements.LastOrDefault() is not SemanticStatement.Branch { TargetBlock: var next })
                {
                    return null;
                }

                exclusive &= predecessors.GetValueOrDefault(current) == 1;
                if (exclusive)
                {
                    removable.Add(current);
                }

                foreach (var statement in block.Statements.Take(block.Statements.Length - 1))
                {
                    if (only is not null)
                    {
                        return null;
                    }

                    only = statement;
                }

                current = next;
            }

            return only is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id }, Value: var constant }
                && id == localId
                && SemanticConstants.TryInt64(constant, out var number)
                && number is 0 or 1
                ? (number == 1, removable)
                : null;
        }

        // 从 A 的这个后继起，只经 goto 相连、每块只有上一块一个前驱（含异常边）、异常后继都与 A 相同的一串直线块，
        // 末块以条件分支收尾：这一串只在给 b 求值（条件常被调用 / 取字段切成几块：`t = x.f; goto` → `u = op_Equality(t, y); goto` → `if (u)`）。
        // 只是看穿这串块，合不成就原样不动——不先把直线块接起来，免得改掉落地点 / catch 体的块形。
        // 第二个条件的那串块受某个 try 保护、A 不受（`converter != null && converter.CanRead`：取值器那一块有落地点，判空那一块
        // 没有调用、什么也不会抛）时，合起来的条件就在那个 try 里：A 只有那一句分支、条件不会抛，合并后的块接过那组落地点，
        // 每个能抛的地方归属不变。以前要求两边落地点完全一样，这种 && 合不起来，共用的 else 块成了两个条件的汇合，
        // try 里的整个循环体归约不掉（Newtonsoft PopulateList 退回显式控制流，再被拼成层层嵌套的标志 do-while）。
        (ImmutableArray<int> Chain, List<SemanticStatement> Statements, SemanticStatement.ConditionalBranch Branch, ImmutableArray<int> Handlers)? Test(SemanticBlock outer, int start)
        {
            var chain = ImmutableArray.CreateBuilder<int>();
            var statements = new List<SemanticStatement>();
            var current = start;
            while (true)
            {
                if (current == outer.Id
                    || current == method.EntryBlockId
                    || predecessors.GetValueOrDefault(current) != 1
                    || landingPads.Contains(current)
                    || chain.Contains(current)
                    || !blocks.TryGetValue(current, out var block))
                {
                    return null;
                }

                chain.Add(current);
                switch (block.Statements.LastOrDefault())
                {
                    case SemanticStatement.Branch { TargetBlock: var next }:
                        statements.AddRange(block.Statements.Take(block.Statements.Length - 1));
                        current = next;
                        continue;
                    case SemanticStatement.ConditionalBranch branch
                        when !chain.Contains(branch.TrueBlock) && !chain.Contains(branch.FalseBlock):
                        statements.AddRange(block.Statements.Take(block.Statements.Length - 1));
                        return SharedHandlers(outer, chain.Select(id => blocks[id])) is { } handlers
                            ? (chain.ToImmutable(), statements, branch, handlers)
                            : null;
                    default:
                        return null;
                }
            }
        }
    }

    /// <summary>
    /// 合并后那一块的落地点：A 与链上各块里，有落地点的必须是同一组；没有落地点的那些块什么也不会抛
    /// （只有一句分支或给局部赋值，表达式只读局部 / 形参 / 常量、只做比较与不会抛的运算：不调用、不访存、不除、不转换引用）。
    /// 合起来的条件里每个能抛的地方都还在原来那个 try 里，什么也不会抛的地方放进 try 也不改变语义。
    /// </summary>
    private static ImmutableArray<int>? SharedHandlers(SemanticBlock outer, IEnumerable<SemanticBlock> chain)
    {
        var blocks = chain.Prepend(outer).ToList();
        // 都不受保护（方法里没有 try，或这段在 try 外）就是同一组：空。只有一部分受保护时，不受保护的那些才要求什么也不会抛。
        if (blocks.FirstOrDefault(block => !block.ExceptionSuccessors.IsDefaultOrEmpty) is not { ExceptionSuccessors: var shared })
        {
            return outer.ExceptionSuccessors;
        }

        return blocks.All(block => block.ExceptionSuccessors.IsDefaultOrEmpty
            ? CannotThrow(block)
            : block.ExceptionSuccessors.SequenceEqual(shared))
            ? shared
            : null;
    }

    private static bool CannotThrow(SemanticBlock block) =>
        block.Statements.All(statement => statement switch
        {
            SemanticStatement.Branch => true,
            SemanticStatement.ConditionalBranch { Condition: var condition } => Pure(condition),
            SemanticStatement.Assign { Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef }, Value: var value } => Pure(value),
            _ => false
        });

    private static bool Pure(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(node => node switch
        {
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef }
                or SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef }
                or SemanticExpression.Constant => true,
            SemanticExpression.Binary { Operator: not ("/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un") } => true,
            SemanticExpression.Unary { Operator: "!" or "-" or "~" } => true,
            _ => false
        });

    /// <summary>
    /// 内块的条件（或值那一臂写进 x 的值），连同前面给它准备的单次使用临时量一并代回（从后往前）。临时量只在方法里定义一次、
    /// 只被这个表达式读一次，且读在表达式里无条件先求值的位置（之前只算寄存器值）：代回之后求值的时刻、次序与有无都不变。
    /// 别的语句一律不收。
    /// </summary>
    private static SemanticExpression? Fold(
        IReadOnlyList<SemanticStatement> prefix,
        SemanticExpression expression,
        IReadOnlyDictionary<int, int> uses,
        IReadOnlyDictionary<int, int> definitions)
    {
        var condition = expression;
        for (var index = prefix.Count - 1; index >= 0; index--)
        {
            if (prefix[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local temporary, Value: var value }
                || uses.GetValueOrDefault(temporary.Id) != 1
                || definitions.GetValueOrDefault(temporary.Id) != 1
                || !ReadFirst(condition, temporary.Id))
            {
                return null;
            }

            condition = SemanticExpressionRewrite.Expression(
                condition,
                node => node is SemanticExpression.Local { Id: var id } && id == temporary.Id ? value : node);
        }

        return condition;
    }

    /// <summary>
    /// 按求值次序走 <paramref name="expression"/>：读到这个局部之前只碰过寄存器值（局部、形参、常量与它们的运算），
    /// 而且它在无条件求值的部分（短路运算的右侧、三元式的两臂都不算）。
    /// </summary>
    private static bool ReadFirst(SemanticExpression expression, int localId)
    {
        var pure = true;
        return Visit(expression) == true;

        bool? Visit(SemanticExpression node)
        {
            switch (node)
            {
                case SemanticExpression.Local local when local.Id == localId:
                    return pure;
                case SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
                    or SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef }:
                    pure = false;
                    return null;
                case SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant:
                    return null;
                case SemanticExpression.Binary { Operator: "&&" or "||" } logical:
                    return Visit(logical.Left);
                case SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" } divMod:
                {
                    var found = Visit(divMod.Left) ?? Visit(divMod.Right);
                    if (found is not null)
                    {
                        return found;
                    }

                    if (!(divMod.Operator is "/" or "%" or "div" or "rem"
                        && divMod.Type is TypeConstraint.Float
                        && divMod.Left.Type is not TypeConstraint.Integer
                        && divMod.Right.Type is not TypeConstraint.Integer))
                    {
                        pure = false;
                    }

                    return null;
                }
                case SemanticExpression.Binary binary:
                    return Visit(binary.Left) ?? Visit(binary.Right);
                case SemanticExpression.Unary unary:
                {
                    var found = Visit(unary.Operand);
                    if (found is not null)
                    {
                        return found;
                    }

                    if (SemanticAliasing.IsMutatingUnary(unary)
                        || SemanticAliasing.IsAddressTakenUnary(unary)
                        || unary.Operator is "cast" or "unbox" or "unbox_any" or "checked_cast" or "*" or "deref" or "box")
                    {
                        pure = false;
                    }

                    return null;
                }
                case SemanticExpression.Lambda:
                    // lambda 体不在这里求值。
                    pure = false;
                    return null;
                default:
                    // 调用、字段 / 元素读、分配……先求值它的子表达式，再求值它自己：子表达式里先读到就算，
                    // 否则它本身算一次有副作用 / 读内存的求值。
                    foreach (var child in SemanticExpressionWalk.Children(node))
                    {
                        if (node is SemanticExpression.RuntimeIntrinsic select && Semantics.SemanticSubstitution.IsSelect(select.Name))
                        {
                            return Visit(child) ?? Fail();
                        }

                        if (Visit(child) is { } found)
                        {
                            return found;
                        }
                    }

                    pure = false;
                    return null;
            }
        }

        bool? Fail()
        {
            pure = false;
            return false;
        }
    }
}
