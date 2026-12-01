using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Semantics;

public sealed record CorrelatedBranchThreadingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 相关分支穿线（jump threading）：块 K 以「局部 L 与常量比较 / 判空」结尾，汇入 K 的各条路上 L 由不同的赋值决定，
/// 其中一些赋值已经定下了这次比较（常量、null、不可能为 null 的值——刚捕到的异常对象、new 出来的对象、this）。
/// 把「这些赋值之后、到 K 为止、不再写 L」的那段区域按结果各复制一份，入边改指副本，副本里的 K 直接跳到定下的那臂。
///
/// il2cpp 的 finally 正是这样：正常路 <c>__last_unhandled_exception = 0</c>、落地点 <c>= e.ex</c>，两路汇进共用的 F
/// 和 <c>if (ex) 再抛</c>；2021+ 的 FinallyHelper 把 <c>m_Exception</c> 放在帧上，恢复成局部后也是这一形；
/// leave 目标的 <c>switch</c> 同理。按值分路之后各路的出口才看得清，try / finally 才拆得开。
/// 判据只用数据流与 Itanium C++ ABI（begin_catch 拿到的 wrapper 里装的是被抛出的托管异常，不会是 null）。
/// 只拆「异常路与正常路被 C++ 代码生成汇到一起」的那种汇合：入口里既要有只经异常边可达的块、也要有正常路上的块，
/// 而且每个入口的值都定得下来。普通的 bool 旗标汇合不动——那是源码自己的写法，拆开只会把后面的代码抄几份。
/// </summary>
public static class CorrelatedBranchThreading
{
    private const int MaximumRegionBlocks = 24;
    private const int MaximumRegionStatements = 96;
    private const int MaximumRounds = 32;

    public static CorrelatedBranchThreadingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var folded = 0;
        var failed = new HashSet<int>();
        for (var round = 0; round < MaximumRounds; round++)
        {
            if (ThreadOnce(method, failed) is not { } next)
            {
                break;
            }

            method = next;
            folded++;
        }

        return new CorrelatedBranchThreadingResult(method, folded);
    }

    private enum Outcome
    {
        Unknown,
        True,
        False
    }

    private readonly record struct Value(long? Constant, bool NonNull)
    {
        public static readonly Value Unknown = new(null, false);
    }

    /// <summary>一个入口：<paramref name="From"/> 块里最后一次给 L 赋值，然后沿语句后继进入区域的 <paramref name="Into"/>。</summary>
    private readonly record struct Entry(int From, int Into, Outcome Outcome, long? Written = null);

    private static SemanticMethod? ThreadOnce(SemanticMethod method, HashSet<int> failed)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        if (method.Blocks.SelectMany(block => block.Statements).Any(statement => statement is SemanticStatement.IndirectBranch))
        {
            return null;
        }

        var predecessors = StatementPredecessors(method);
        var normal = SemanticReachability.StatementReachable(method);
        var landingPads = method.Blocks
            .Where(block => !block.ExceptionSuccessors.IsDefaultOrEmpty)
            .SelectMany(block => block.ExceptionSuccessors)
            .ToHashSet();
        var definitions = SemanticDefinitions.Collect(method);
        foreach (var block in method.Blocks)
        {
            if (failed.Contains(block.Id)
                || block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                || !TryTest(branch.Condition, out var localId, out var decide)
                || AssignsLocal(block, localId))
            {
                continue;
            }

            var result = TryThread(method, blocks, predecessors, landingPads, definitions, normal, block, branch, localId, decide);
            if (result is not null)
            {
                return result;
            }

            failed.Add(block.Id);
        }

        return null;
    }

    private static SemanticMethod? TryThread(
        SemanticMethod method,
        Dictionary<int, SemanticBlock> blocks,
        Dictionary<int, List<int>> predecessors,
        HashSet<int> landingPads,
        Dictionary<int, SemanticExpression> definitions,
        HashSet<int> normal,
        SemanticBlock test,
        SemanticStatement.ConditionalBranch branch,
        int localId,
        Func<Value, Outcome> decide)
    {
        // 从 K 往回收区域：区域里的块都不写 L；写 L 的前驱是入口，按它最后一次赋的值定结果。
        // 汇合可以套汇合（finally 的两份副本各有一个 φ，再汇到再抛的判断）：`L = M`、M 又有几个定义时，这一块也在区域里，往回看 M。
        // 每块进来时看的是哪颗局部记在 watched 里，同一块被要求看两颗不同的局部时放弃。
        var region = new HashSet<int> { test.Id };
        var watched = new Dictionary<int, int> { [test.Id] = localId };
        var entries = new List<Entry>();
        var unknownEntry = false;
        var pending = new Stack<int>();
        pending.Push(test.Id);
        while (pending.TryPop(out var current))
        {
            if (current == method.EntryBlockId || landingPads.Contains(current))
            {
                // 方法入口 / 落地点进来的 L 不知道是什么。
                unknownEntry = true;
            }

            var tracked = watched[current];
            foreach (var predecessor in predecessors.GetValueOrDefault(current) ?? [])
            {
                if (region.Contains(predecessor))
                {
                    if (LastAssignment(blocks[predecessor], tracked) is null && watched[predecessor] != tracked)
                    {
                        return null;
                    }

                    continue;
                }

                if (!blocks.TryGetValue(predecessor, out var from))
                {
                    unknownEntry = true;
                    continue;
                }

                var reads = tracked;
                if (LastAssignment(from, tracked) is { } assigned)
                {
                    if (assigned is not SemanticExpression.Local copied
                        || definitions.ContainsKey(copied.Id)
                        || AssignsLocal(from, copied.Id))
                    {
                        var written = ValueOf(assigned, definitions, method, 0);
                        entries.Add(new Entry(predecessor, current, decide(written), written.Constant));
                        continue;
                    }

                    reads = copied.Id;
                }
                else if (WritesThroughReference(from, tracked))
                {
                    unknownEntry = true;
                    continue;
                }

                region.Add(predecessor);
                watched[predecessor] = reads;
                if (region.Count > MaximumRegionBlocks)
                {
                    return null;
                }

                pending.Push(predecessor);
            }
        }

        if (unknownEntry || entries.Count == 0 || entries.Any(entry => entry.Outcome == Outcome.Unknown))
        {
            return null;
        }

        // 各入口定下的结果都一样：就地折成直跳，不用复制。结果不一样才要按值分路复制区域，
        // 那只给「异常路与正常路的汇合」做。
        // il2cpp 的 leave 目标也是这种汇合，只是两路都是正常路：每个出口写一个常数（IL 偏移，不止 0 / 1），经 finally 之后按它分发。
        var mixed = entries.Select(entry => entry.Outcome).Distinct().Count() > 1;
        if (mixed
            && (!entries.Any(entry => !normal.Contains(entry.From)) || !entries.Any(entry => normal.Contains(entry.From)))
            && !(entries.All(entry => entry.Written is not null) && entries.Any(entry => entry.Written is not (0 or 1))))
        {
            return null;
        }

        if (region.Sum(id => blocks[id].Statements.Length) > MaximumRegionStatements
            || !IsAcyclic(region, blocks)
            || region.Contains(branch.TrueBlock)
            || region.Contains(branch.FalseBlock))
        {
            return null;
        }

        var decided = entries
            .Where(entry => entry.Outcome != Outcome.Unknown)
            .GroupBy(entry => entry.Outcome)
            .OrderByDescending(group => group.Count())
            .ToList();
        var anyUnknown = false;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var added = new List<SemanticBlock>();
        var nextId = blocks.Keys.Max() + 1;
        foreach (var group in decided)
        {
            var target = group.Key == Outcome.True ? branch.TrueBlock : branch.FalseBlock;
            var evidence = branch.Evidence;
            if (!anyUnknown && ReferenceEquals(group, decided[0]))
            {
                // 没有不明入口时，最多的那一类直接用原区域：K 改成直跳。
                rewritten[test.Id] = Replace(test, new SemanticStatement.Branch(target, evidence));
                continue;
            }

            var map = region.Order().ToDictionary(id => id, _ => nextId++);
            foreach (var id in region)
            {
                var original = blocks[id];
                var statements = original.Statements.Select(statement => Remap(statement, map)).ToImmutableArray();
                if (id == test.Id)
                {
                    statements = statements.SetItem(statements.Length - 1, new SemanticStatement.Branch(target, evidence));
                }

                added.Add(new SemanticBlock(map[id], statements, original.ExceptionSuccessors));
            }

            foreach (var entry in group)
            {
                var from = rewritten.TryGetValue(entry.From, out var already) ? already : blocks[entry.From];
                rewritten[entry.From] = Redirect(from, entry.Into, map[entry.Into]);
            }
        }

        if (added.Count == 0 && rewritten.Count == 0)
        {
            return null;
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

        return SemanticReachability.KeepReachable(result, new Dictionary<int, SemanticBlock>());
    }

    /// <summary>
    /// 分支条件是「局部与常量比较」：<c>L == c</c>、<c>L != c</c>，L 外面可以套截断 / 扩展 / 转换，
    /// 也可以先 <c>&amp; 1</c>（bool 在 w 寄存器里只看最低位）。返回按 L 的值判定结果的函数。
    /// </summary>
    private static bool TryTest(SemanticExpression condition, out int localId, out Func<Value, Outcome> decide)
    {
        localId = 0;
        decide = _ => Outcome.Unknown;
        var negate = false;
        while (condition is SemanticExpression.Unary { Operator: "!", Operand: var inner })
        {
            negate = !negate;
            condition = inner;
        }

        // 裸的真值测试 `if (L)` / `if (!L)` 就是 `L != 0`：条件折叠把只取 0 / 1 的局部上的 `(L & 1) == 0` 收成了 `!L`
        // （leave 目标、再抛与否这些旗标都是这种局部），不认它的话这些汇合就不再按来路的常量分开。
        var truth = condition;
        while (truth is SemanticExpression.Unary { Operator: "truncate" or "zero_extend" or "sign_extend" or "cast" or "int_convert" or "uint_convert", Operand: var operand })
        {
            truth = operand;
        }

        if (truth is SemanticExpression.Local)
        {
            condition = new SemanticExpression.Binary(
                "!=",
                condition,
                new SemanticExpression.Constant(0L, new TypeConstraint.Integer(64, Signedness.Unknown, condition.Evidence), condition.Evidence),
                new TypeConstraint.Integer(1, Signedness.Unsigned, condition.Evidence),
                condition.Evidence);
        }

        if (condition is not SemanticExpression.Binary { Operator: "==" or "!=" } comparison)
        {
            return false;
        }

        SemanticExpression side;
        long constant;
        if (SemanticConstants.TryInt64(comparison.Right, out constant))
        {
            side = comparison.Left;
        }
        else if (SemanticConstants.TryInt64(comparison.Left, out constant))
        {
            side = comparison.Right;
        }
        else
        {
            return false;
        }

        long? mask = null;
        while (true)
        {
            switch (side)
            {
                case SemanticExpression.Unary { Operator: "truncate" or "zero_extend" or "sign_extend" or "cast" or "int_convert" or "uint_convert", Operand: var operand }:
                    side = operand;
                    continue;
                case SemanticExpression.Binary { Operator: "&" } masked
                    when SemanticConstants.TryInt64(masked.Right, out var bits) && mask is null:
                    mask = bits;
                    side = masked.Left;
                    continue;
            }

            break;
        }

        if (side is not SemanticExpression.Local local)
        {
            return false;
        }

        localId = local.Id;
        var equal = comparison.Operator == "==";
        var expected = constant;
        var masking = mask;
        decide = value =>
        {
            bool? holds = null;
            if (value.Constant is { } known)
            {
                holds = (masking is { } m ? known & m : known) == expected;
            }
            else if (value.NonNull && masking is null && expected == 0)
            {
                holds = false;
            }

            if (holds is not { } result)
            {
                return Outcome.Unknown;
            }

            var taken = equal ? result : !result;
            return (taken ^ negate) ? Outcome.True : Outcome.False;
        };
        return true;
    }

    /// <summary>赋给 L 的值能定到什么程度：常量、或不可能为 null。</summary>
    private static Value ValueOf(
        SemanticExpression value,
        Dictionary<int, SemanticExpression> definitions,
        SemanticMethod method,
        int depth)
    {
        if (SemanticConstants.TryInt64(value, out var constant))
        {
            return new Value(constant, constant != 0);
        }

        switch (value)
        {
            case SemanticExpression.NewObject or SemanticExpression.NewArray:
                return new Value(null, true);
            case SemanticExpression.Constant { Value: string }:
                return new Value(null, true);
            case SemanticExpression.Parameter { Index: -1 }:
                return new Value(null, true);
            case SemanticExpression.RuntimeIntrinsic intrinsic when StructuredCxxPersonality.IsCaughtException(intrinsic):
                return new Value(null, true);
            case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [SemanticExpression.Local wrapper, ..] } load
                when (load.Arguments.Length == 1
                        || load.Arguments.Length == 2 && SemanticConstants.TryInt64(load.Arguments[1], out var offset) && offset == 0)
                    && definitions.TryGetValue(wrapper.Id, out var caught)
                    && StructuredCxxPersonality.IsBeginCatch(caught):
                // Itanium ABI：begin_catch 返回异常对象（Il2CppExceptionWrapper），偏移 0 是被抛出的托管异常。
                return new Value(null, true);
            case SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate", Operand: var operand }:
                return depth < 4 ? ValueOf(operand, definitions, method, depth + 1) : Value.Unknown;
            case SemanticExpression.Local local when depth < 4 && definitions.TryGetValue(local.Id, out var definition):
                return ValueOf(definition, definitions, method, depth + 1);
            default:
                return Value.Unknown;
        }
    }

    private static SemanticExpression? LastAssignment(SemanticBlock block, int localId)
    {
        for (var index = block.Statements.Length - 1; index >= 0; index--)
        {
            if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                && target.Id == localId)
            {
                return assign.Value;
            }
        }

        return null;
    }

    private static bool AssignsLocal(SemanticBlock block, int localId) =>
        LastAssignment(block, localId) is not null || WritesThroughReference(block, localId);

    /// <summary>L 作 ref / out 实参交给调用：被调方可以改它。</summary>
    private static bool WritesThroughReference(SemanticBlock block, int localId) =>
        block.Statements
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Call>()
            .Any(call => !call.ParameterTypes.IsDefaultOrEmpty
                && call.Arguments
                    .Select((argument, index) => (argument, index))
                    .Any(pair => pair.argument is SemanticExpression.Local { Id: var id }
                        && id == localId
                        && pair.index < call.ParameterTypes.Length
                        && call.ParameterTypes[pair.index] is TypeConstraint.ManagedByRef));

    private static bool IsAcyclic(HashSet<int> region, Dictionary<int, SemanticBlock> blocks)
    {
        var state = new Dictionary<int, int>();
        foreach (var start in region)
        {
            if (!Visit(start))
            {
                return false;
            }
        }

        return true;

        bool Visit(int id)
        {
            switch (state.GetValueOrDefault(id))
            {
                case 1:
                    return false;
                case 2:
                    return true;
            }

            state[id] = 1;
            foreach (var successor in SemanticReachability.StatementSuccessors(blocks[id]))
            {
                if (region.Contains(successor) && !Visit(successor))
                {
                    return false;
                }
            }

            state[id] = 2;
            return true;
        }
    }

    private static Dictionary<int, List<int>> StatementPredecessors(SemanticMethod method)
    {
        var predecessors = new Dictionary<int, List<int>>();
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
        }

        return predecessors;
    }

    private static SemanticBlock Replace(SemanticBlock block, SemanticStatement terminator) =>
        new(block.Id, block.Statements.SetItem(block.Statements.Length - 1, terminator), block.ExceptionSuccessors);

    private static SemanticBlock Redirect(SemanticBlock block, int from, int to)
    {
        var terminator = block.Statements[^1] switch
        {
            SemanticStatement.Branch jump when jump.TargetBlock == from => jump with { TargetBlock = to },
            SemanticStatement.ConditionalBranch conditional => conditional with
            {
                TrueBlock = conditional.TrueBlock == from ? to : conditional.TrueBlock,
                FalseBlock = conditional.FalseBlock == from ? to : conditional.FalseBlock
            },
            var other => other
        };
        return Replace(block, terminator);
    }

    private static SemanticStatement Remap(SemanticStatement statement, IReadOnlyDictionary<int, int> map) =>
        statement switch
        {
            SemanticStatement.Branch branch => branch with { TargetBlock = map.GetValueOrDefault(branch.TargetBlock, branch.TargetBlock) },
            SemanticStatement.ConditionalBranch conditional => conditional with
            {
                TrueBlock = map.GetValueOrDefault(conditional.TrueBlock, conditional.TrueBlock),
                FalseBlock = map.GetValueOrDefault(conditional.FalseBlock, conditional.FalseBlock)
            },
            _ => statement with { }
        };
}
