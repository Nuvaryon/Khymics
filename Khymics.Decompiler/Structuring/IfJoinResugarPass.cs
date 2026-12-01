using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把 if/else 两侧相同的尾巴和开头提出来，并把钻石形收成 <c>||</c>。
///
/// il2cpp 常把 <c>if (a || !b) x; y;</c> 编成「两条臂各自做完 x 再跳到 y」。
/// 结构化之后是三层嵌套、每臂一份 <c>y</c>。尾巴是同一组赋值时提出来不改求值次数；
/// 剩下 <c>if (a) { if (b) x; } else x;</c> 就是源码里的 <c>if (!a || b) x;</c>。
/// 内层带 else 时同样：<c>if (a) x; else { if (b) y; else x; }</c> 是
/// <c>if (a || !b) x; else y</c>。
///
/// 比较之后两臂又常各抄一份相同的字段/局部：<c>handle = this.handle; delta = …</c>。
/// 条件无副作用、开头赋值也不读条件写过的位置时，提到 if 前面仍是算一次。
///
/// 两侧整段相同且条件无副作用时，整个 if 删掉，只留那一段——
/// <c>if (p != null) get; else get;</c> 就是源码里的一句 <c>get;</c>。
///
/// 比臂时跳过发射层本来就不写的 ABI leftover（未绑定 live-in / caller-saved）。
/// il2cpp 常在两臂各留一份不同 SSA 编号的隐藏 MethodInfo*，不跳过就合不上钻石。
/// </summary>
public sealed partial class IfJoinResugarPass : IControlFlowRewrite
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body, new Census(StructuredExpressionWalk.CountLocals(body), StructuredLiveness.CollectCaptured(body)));
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        Census census)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            var rewritten = RewriteStatement(statement, census);
            if (rewritten is StructuredStatement.Block nested)
            {
                output.AddRange(nested.Statements);
                continue;
            }

            output.Add(rewritten);
        }

        return StructuredStatementFactory.Block(LiftFallthroughSuffixes(output, census));
    }

    /// <summary>
    /// 无 else 的 if 后面常跟着假支那一段：<c>if (c) { unique; TAIL } unique'; TAIL</c>。
    /// il2cpp 把汇合抄进真支之后就是这个形状。从右往左抽，后面的 if 先丢掉自己的
    /// 尾巴，左边的 if 才能把「中间那段独有语句」收成 else。
    /// </summary>
    private static List<StructuredStatement> LiftFallthroughSuffixes(
        List<StructuredStatement> statements,
        Census census)
    {
        var work = statements.ToList();
        for (var index = work.Count - 1; index >= 0; index--)
        {
            if (work[index] is not StructuredStatement.If { Else: null } conditional)
            {
                continue;
            }

            if (!TryLiftFallthrough(
                    conditional,
                    work,
                    index + 1,
                    out var lifted,
                    out var consumed,
                    census))
            {
                continue;
            }

            work.RemoveRange(index, 1 + consumed);
            work.InsertRange(index, lifted);
        }

        return work;
    }

    private static bool TryLiftFallthrough(
        StructuredStatement.If conditional,
        IReadOnlyList<StructuredStatement> statements,
        int followStart,
        out List<StructuredStatement> lifted,
        out int consumedFollowing,
        Census census)
    {
        lifted = [];
        consumedFollowing = 0;
        if (followStart >= statements.Count)
        {
            return false;
        }

        var thenItems = Unwrap(conditional.Then.Statements);
        var followItems = statements.Skip(followStart).ToImmutableArray();
        if (!TryFindFallthroughSuffix(
                thenItems,
                followItems,
                out var suffix,
                out var followUniqueLength,
                census,
                out var renames))
        {
            return false;
        }

        var thenUnique = thenItems.Take(thenItems.Length - suffix).ToArray();
        var followPrefix = followItems.Take(followUniqueLength).ToArray();
        // 不得把含标签的语句搬进 else 块内部，否则外层指向该标签的 goto 会越域或悬空。
        if (followPrefix.Any(StructuredLabels.ContainsLabel))
        {
            return false;
        }

        var followUnique = Rename(StructuredStatementFactory.Block(followPrefix), renames)
            .Statements.ToArray();
        var tail = thenItems.Skip(thenItems.Length - suffix).ToArray();
        var remaining = Continue(census, Normalize(conditional with
        {
            Then = StructuredStatementFactory.Block(thenUnique),
            Else = followUnique.Length == 0
                ? null
                : StructuredStatementFactory.Block(followUnique)
        }));
        lifted = remaining is StructuredStatement.If
            {
                Then.Statements.IsEmpty: true,
                Else: null
            } emptyRemaining
            && IsPure(emptyRemaining.Condition)
            ? [.. tail]
            : [.. FlattenOne(remaining), .. tail];
        consumedFollowing = followUniqueLength + suffix;
        return true;
    }

    private static bool TryFindFallthroughSuffix(
        ImmutableArray<StructuredStatement> thenItems,
        ImmutableArray<StructuredStatement> followItems,
        out int suffix,
        out int followUniqueLength,
        Census census,
        out IReadOnlyDictionary<int, int> renames)
    {
        suffix = 0;
        followUniqueLength = 0;
        renames = new Dictionary<int, int>();
        // 真支不终结时会接着往下走、把后面那份尾巴再执行一遍，哪个候选都不收：先判，省掉下面整个 长度 × 起点 的匹配。
        if (thenItems.IsEmpty || !Terminates(thenItems[^1]))
        {
            return false;
        }

        var max = Math.Min(thenItems.Length, followItems.Length);
        for (var length = max; length >= 1; length--)
        {
            var thenStart = thenItems.Length - length;
            for (var start = 0; start + length <= followItems.Length; start++)
            {
                if (SuffixMatches(thenItems, followItems, thenStart, start, length, census) is not { } matched)
                {
                    continue;
                }

                var thenUniqueLength = thenItems.Length - length;
                if ((thenUniqueLength == 0 && start > 0 || census.WorkTailsOnly)
                    && IsBareTerminatorSuffix(thenItems, length))
                {
                    // if (c) return; work; return → 那是提前返回，不是汇合尾巴。
                    continue;
                }

                suffix = length;
                followUniqueLength = start;
                renames = matched;
                return true;
            }
        }

        return false;
    }

    private static bool Terminates(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Return or SemanticStatement.Throw
            } => true,
            StructuredStatement.Break or StructuredStatement.Continue => true,
            StructuredStatement.Block { Statements.Length: > 0 } block =>
                Terminates(block.Statements[^1]),
            StructuredStatement.If { Then: var then, Else: { } otherwise } =>
                then.Statements.Length > 0
                && otherwise.Statements.Length > 0
                && Terminates(then.Statements[^1])
                && Terminates(otherwise.Statements[^1]),
            _ => false
        };

    private static bool IsBareTerminatorSuffix(
        ImmutableArray<StructuredStatement> thenItems,
        int suffix) =>
        thenItems.Skip(thenItems.Length - suffix).All(IsBareTerminator);

    private static bool IsBareTerminator(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Return or SemanticStatement.Throw
            }
            or StructuredStatement.Break
            or StructuredStatement.Continue;

    private static StructuredStatement RewriteStatement(
        StructuredStatement statement,
        Census census) =>
        statement switch
        {
            StructuredStatement.Block block => RewriteBlock(block, census),
            StructuredStatement.If conditional => Resugar(conditional with
            {
                Then = RewriteBlock(conditional.Then, census),
                Else = conditional.Else is null ? null : RewriteBlock(conditional.Else, census)
            }, census),
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body, census) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body, census) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body, census) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = RewriteBlock(item.Body, census) })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default, census)
            },
            StructuredStatement.ForEach loop => loop with { Body = RewriteBlock(loop.Body, census) },
            StructuredStatement.Using scope => scope with { Body = RewriteBlock(scope.Body, census) },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, census),
                Handler = RewriteBlock(guarded.Handler, census),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with { Body = RewriteBlock(clause.Body, census) })],
                Finally = guarded.Finally is { } fin ? RewriteBlock(fin, census) : null
            },
            _ => statement
        };

    private static StructuredStatement Resugar(
        StructuredStatement.If conditional,
        Census census)
    {
        if (conditional.Else is null)
        {
            return conditional;
        }

        if (SameStatements(conditional.Then.Statements, conditional.Else.Statements)
            && IsPure(conditional.Condition))
        {
            return conditional.Then;
        }

        var thenItems = conditional.Then.Statements;
        var elseItems = conditional.Else.Statements;
        var (suffix, renames) = CommonSuffix(thenItems, elseItems, census);
        if (suffix == 0 && census.Renames && TryHoleSuffix(thenItems, elseItems, census) is { } holed)
        {
            // 两份尾巴只差一处值（各臂内联进去的结果）：值留在臂里写进新临时量，尾巴只留一份。
            (thenItems, elseItems, suffix, renames) = holed;
        }

        if (suffix > 0)
        {
            var thenPrefix = StructuredStatementFactory.Block(
                thenItems.Take(thenItems.Length - suffix));
            var elsePrefix = Rename(
                StructuredStatementFactory.Block(elseItems.Take(elseItems.Length - suffix)),
                renames);
            var tail = thenItems.Skip(thenItems.Length - suffix).ToArray();
            var remaining = Continue(census, Normalize(conditional with
            {
                Then = thenPrefix,
                Else = elsePrefix.Statements.IsEmpty ? null : elsePrefix
            }));
            if (remaining is StructuredStatement.If
                {
                    Then.Statements.IsEmpty: true,
                    Else: null
                } emptyRemaining
                && IsPure(emptyRemaining.Condition))
            {
                return StructuredStatementFactory.Block(tail);
            }

            return StructuredStatementFactory.Block([.. FlattenOne(remaining), .. tail]);
        }

        var prefix = CommonPrefix(thenItems, elseItems, conditional.Condition, census.Captured);
        if (prefix > 0)
        {
            var head = thenItems.Take(prefix).ToArray();
            var remaining = Continue(census, Normalize(conditional with
            {
                Then = StructuredStatementFactory.Block(thenItems.Skip(prefix)),
                Else = StructuredStatementFactory.Block(elseItems.Skip(prefix))
            }));
            if (remaining is StructuredStatement.If
                {
                    Then.Statements.IsEmpty: true,
                    Else: null
                } emptyRemaining2
                && IsPure(emptyRemaining2.Condition))
            {
                return StructuredStatementFactory.Block(head);
            }

            return StructuredStatementFactory.Block([.. head, .. FlattenOne(remaining)]);
        }

        return Finish(conditional);
    }

    private static StructuredStatement Finish(StructuredStatement.If conditional)
    {
        var joined = OrPattern(conditional) ?? conditional;
        return joined is StructuredStatement.If result
            ? PreferPositiveCondition(result)
            : joined;
    }

    /// <summary>
    /// 两臂都在时，编译器常留下 <c>if (a || !b) 失败; else 工作</c>。
    /// 取反后 <c>!</c> 更少就换成正条件，短路顺序与原来一致。
    /// 单独的 <c>!=</c> / <c>== null</c> 不翻——那经常是人手写的早退极性。
    /// </summary>
    private static StructuredStatement.If PreferPositiveCondition(
        StructuredStatement.If conditional)
    {
        if (conditional.Else is not null && HasUnaryNot(conditional.Condition))
        {
            var inverted = InvertWithDeMorgan(conditional.Condition);
            if (NegationWeight(inverted) < NegationWeight(conditional.Condition))
            {
                return conditional with
                {
                    Condition = inverted,
                    Then = conditional.Else,
                    Else = conditional.Then
                };
            }
        }

        // 不换极性：合并时整个包了一层 `!` 的那一侧按 De Morgan 摊开（`!` 不增多时）。
        var distributed = StructuredStatementFactory.DistributeNegations(conditional.Condition);
        return ReferenceEquals(distributed, conditional.Condition) ? conditional : conditional with { Condition = distributed };
    }

    /// <summary>
    /// 无条件按德摩根逐层取反（比较翻运算符、其余交给 <c>Negate</c>）。全局 <c>Negate</c> 只在 <c>!</c> 不增多时才摊开；
    /// 合并处先用不摊开的取反（<c>distribute: false</c>），这里才看得出哪一侧是被取反过的。
    /// </summary>
    private static SemanticExpression InvertWithDeMorgan(SemanticExpression expression) =>
        expression is SemanticExpression.Binary { Operator: "||" or "&&" } logic
            ? logic with
            {
                Operator = logic.Operator == "||" ? "&&" : "||",
                Left = InvertWithDeMorgan(logic.Left),
                Right = InvertWithDeMorgan(logic.Right)
            }
            : StructuredStatementFactory.Negate(expression);

    private static bool HasUnaryNot(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Unary { Operator: "!" } => true,
            SemanticExpression.Binary binary =>
                HasUnaryNot(binary.Left) || HasUnaryNot(binary.Right),
            SemanticExpression.Unary unary => HasUnaryNot(unary.Operand),
            SemanticExpression.Call call =>
                (call.Receiver is { } receiver && HasUnaryNot(receiver))
                || call.Arguments.Any(HasUnaryNot),
            _ => false
        };

    private static int NegationWeight(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Unary { Operator: "!" } unary =>
                1 + NegationWeight(unary.Operand),
            SemanticExpression.Binary binary =>
                NegationWeight(binary.Left) + NegationWeight(binary.Right),
            SemanticExpression.Call call =>
                (call.Receiver is { } receiver ? NegationWeight(receiver) : 0)
                + call.Arguments.Sum(NegationWeight),
            SemanticExpression.Unary unary => NegationWeight(unary.Operand),
            _ => 0
        };

    /// <summary>
    /// 抽完尾巴或开头之后，剩下的 if 可能还能再收一层（另一头的公共语句、钻石形）。
    /// </summary>
    private static StructuredStatement Continue(
        Census census,
        StructuredStatement remaining)
    {
        // 尾巴合并那一趟只提尾巴，不顺手做 OrPattern / 公共前缀这些受闸门保护的控制流改写。
        if (census.Renames)
        {
            return remaining;
        }

        if (remaining is StructuredStatement.If nested)
        {
            remaining = Resugar(nested, census);
        }

        return remaining is StructuredStatement.If leftover
            ? Finish(leftover)
            : remaining;
    }

    private static IEnumerable<StructuredStatement> FlattenOne(StructuredStatement statement) =>
        statement is StructuredStatement.Block block
            ? block.Statements
            : [statement];

    /// <summary>
    /// 钻石形的两极：
    /// <c>if (a) { if (b) x; } else x;</c> → <c>if (!a || b) x;</c>；
    /// <c>if (a) x; else { if (b) x; }</c> → <c>if (a || b) x;</c>。
    /// il2cpp 为跳转方向取反之后，结构化出来常是后一种。
    /// </summary>
    private static StructuredStatement? OrPattern(StructuredStatement statement)
    {
        if (statement is not StructuredStatement.If
            {
                Else: { } otherwise,
                Then: var then
            } conditional)
        {
            return null;
        }

        if (SoleIf(then) is { Else: null } nestedThen
            && IsBooleanPair(conditional.Condition, nestedThen.Condition)
            && SameStatements(nestedThen.Then.Statements, otherwise.Statements))
        {
            return OrIf(
                StructuredStatementFactory.Negate(conditional.Condition, distribute: false),
                nestedThen.Condition,
                nestedThen.Then,
                conditional,
                nestedThen);
        }

        if (SoleIf(otherwise) is { Else: null } nestedElse
            && IsBooleanPair(conditional.Condition, nestedElse.Condition)
            && SameStatements(then.Statements, nestedElse.Then.Statements))
        {
            return OrIf(
                conditional.Condition,
                nestedElse.Condition,
                nestedElse.Then,
                conditional,
                nestedElse);
        }

        return SharedArmPattern(conditional);
    }

    /// <summary>
    /// 内层带 else 时，两臂仍常共用同一段：clang 为跳转方向拆开
    /// <c>if (a || !b) x; else y</c> / <c>if (a &amp;&amp; b) y; else x</c>。
    /// 短路顺序与原来一致。不绑脚本。
    /// </summary>
    private static StructuredStatement? SharedArmPattern(StructuredStatement.If conditional)
    {
        if (conditional.Else is not { } otherwise)
        {
            return null;
        }

        var then = conditional.Then;
        if (SoleIf(otherwise) is { Else: { } nestedMiss } nestedElse
            && IsBooleanPair(conditional.Condition, nestedElse.Condition))
        {
            // if (a) x; else { if (b) x; else y } → if (a || b) x; else y
            if (SameStatements(then.Statements, nestedElse.Then.Statements))
            {
                return JoinIf(
                    "||",
                    conditional.Condition,
                    nestedElse.Condition,
                    then,
                    nestedMiss,
                    conditional,
                    nestedElse);
            }

            // if (a) x; else { if (b) y; else x } → if (a || !b) x; else y
            if (SameStatements(then.Statements, nestedMiss.Statements))
            {
                return JoinIf(
                    "||",
                    conditional.Condition,
                    StructuredStatementFactory.Negate(nestedElse.Condition, distribute: false),
                    then,
                    nestedElse.Then,
                    conditional,
                    nestedElse);
            }
        }

        if (SoleIf(then) is { Else: { } nestedThenMiss } nestedThen
            && IsBooleanPair(conditional.Condition, nestedThen.Condition))
        {
            // if (a) { if (b) x; else y } else x → if (!a || b) x; else y
            if (SameStatements(nestedThen.Then.Statements, otherwise.Statements))
            {
                return JoinIf(
                    "||",
                    StructuredStatementFactory.Negate(conditional.Condition, distribute: false),
                    nestedThen.Condition,
                    nestedThen.Then,
                    nestedThenMiss,
                    conditional,
                    nestedThen);
            }

            // if (a) { if (b) y; else x } else x → if (a && b) y; else x
            if (SameStatements(nestedThenMiss.Statements, otherwise.Statements))
            {
                return JoinIf(
                    "&&",
                    conditional.Condition,
                    nestedThen.Condition,
                    nestedThen.Then,
                    otherwise,
                    conditional,
                    nestedThen);
            }
        }

        return null;
    }

    private static bool IsBooleanPair(SemanticExpression left, SemanticExpression right) =>
        ConditionMergePass.IsBooleanValued(left)
        && ConditionMergePass.IsBooleanValued(right);

    private static StructuredStatement.If OrIf(
        SemanticExpression left,
        SemanticExpression right,
        StructuredStatement.Block body,
        StructuredStatement.If first,
        StructuredStatement.If second) =>
        JoinIf("||", left, right, body, null, first, second);

    private static StructuredStatement.If JoinIf(
        string @operator,
        SemanticExpression left,
        SemanticExpression right,
        StructuredStatement.Block then,
        StructuredStatement.Block? otherwise,
        StructuredStatement.If first,
        StructuredStatement.If second) =>
        new(
            new SemanticExpression.Binary(
                @operator,
                left,
                right,
                first.Condition.Type,
                first.Condition.Evidence.Union(second.Condition.Evidence)),
            then,
            otherwise,
            first.Evidence.Union(second.Evidence));

    private static StructuredStatement.If Normalize(StructuredStatement.If conditional)
    {
        var otherwise = conditional.Else is { Statements.IsEmpty: false }
            ? conditional.Else
            : null;
        if (!conditional.Then.Statements.IsEmpty)
        {
            return conditional with { Else = otherwise };
        }

        return otherwise is null
            ? conditional with { Else = null }
            : conditional with
            {
                Condition = StructuredStatementFactory.Negate(conditional.Condition),
                Then = otherwise,
                Else = null
            };
    }

    private static StructuredStatement.If? SoleIf(StructuredStatement.Block block)
    {
        var visible = Visible(block.Statements);
        if (visible.Length != 1)
        {
            return null;
        }

        return visible[0] switch
        {
            StructuredStatement.Block nested => SoleIf(nested),
            StructuredStatement.If conditional => conditional,
            _ => null
        };
    }

    private static (int Length, IReadOnlyDictionary<int, int> Renames) CommonSuffix(
        ImmutableArray<StructuredStatement> left,
        ImmutableArray<StructuredStatement> right,
        Census census)
    {
        var limit = Math.Min(left.Length, right.Length);
        for (var length = limit; length >= 1; length--)
        {
            if (SuffixMatches(
                    left,
                    right,
                    left.Length - length,
                    right.Length - length,
                    length,
                    census) is { } renames)
            {
                return (length, renames);
            }
        }

        return (0, new Dictionary<int, int>());
    }

    /// <summary>
    /// 后缀里的局部经常是各臂一份 SSA（尾巴复制之后各份尾巴各自拆了网）。两份只差局部编号时可以换名，但必须是：
    /// <list type="bullet">
    /// <item>只活在这段后缀里的临时量：整个体里只在这段后缀出现、而且先写后读；或者</item>
    /// <item>臂内局部：整个体里只出现在各自那条臂（前缀 + 后缀）里，彼此不在对方臂出现——右臂前缀里的它整体改成左臂的名字，
    /// 提出去的后缀在两条路上读到的都是本臂写的值。</item>
    /// </list>
    /// 读进来的值（如循环里转手的 <c>next = cur</c>）或 if 之后还要读的变量一旦换名，
    /// 提出去之后另一臂就读到旧值、或者漏写了自己那份变量。
    /// 匹配上时返回右侧要改的名字（右 → 左），对不上为空。
    /// </summary>
    private static IReadOnlyDictionary<int, int>? SuffixMatches(
        ImmutableArray<StructuredStatement> left,
        ImmutableArray<StructuredStatement> right,
        int leftStart,
        int rightStart,
        int length,
        Census census)
    {
        // 先只比形状（任何局部都算对得上）：形状都对不上就不可能匹配。大块里候选（长度 × 起点）成千上万，
        // 每个都先把整段计数与前缀局部算一遍是三次方（TextCore GenerateTextMesh 在这里卡十几分钟）。
        for (var offset = 0; offset < length; offset++)
        {
            var first = left[leftStart + offset];
            if (!IsSuffixHoistable(first)
                || !SameStatement(first, right[rightStart + offset], AnyLocal, [], []))
            {
                return null;
            }
        }

        var leftCounts = CountIn(left, 0, left.Length);
        var rightCounts = CountIn(right, 0, right.Length);
        var frozenLeft = new HashSet<int>();
        var frozenRight = new HashSet<int>();
        for (var index = 0; index < leftStart; index++)
        {
            CollectLocals(left[index], frozenLeft);
        }

        for (var index = 0; index < rightStart; index++)
        {
            CollectLocals(right[index], frozenRight);
        }

        // 臂内局部在前缀里出现也允许换名（整条臂一起改），其余前缀局部仍须原样相同。
        frozenLeft.RemoveWhere(id => IsArmLocal(id, leftCounts, rightCounts, census));
        frozenRight.RemoveWhere(id => IsArmLocal(id, rightCounts, leftCounts, census));
        var mapping = new Dictionary<int, int>();
        for (var offset = 0; offset < length; offset++)
        {
            var first = left[leftStart + offset];
            var second = right[rightStart + offset];
            if (!IsSuffixHoistable(first)
                || !SameStatement(first, second, mapping, frozenLeft, frozenRight))
            {
                return null;
            }
        }

        var renames = new Dictionary<int, int>();
        foreach (var (from, to) in mapping)
        {
            if (from == to)
            {
                continue;
            }

            if (!census.Renames)
            {
                return null;
            }

            var temporaries = IsSuffixTemporary(left, leftStart, length, from, census)
                && IsSuffixTemporary(right, rightStart, length, to, census);
            var armLocals = census.ArmLocalRenames
                && IsArmLocal(from, leftCounts, rightCounts, census)
                && IsArmLocal(to, rightCounts, leftCounts, census);
            if (!temporaries && !armLocals)
            {
                return null;
            }

            renames[to] = from;
        }

        return renames;
    }

    /// <summary>整个体里只出现在这条臂里（计数全在 <paramref name="own"/>），而且对面那条臂完全没有它。</summary>
    private static bool IsArmLocal(
        int id,
        IReadOnlyDictionary<int, int> own,
        IReadOnlyDictionary<int, int> other,
        Census census) =>
        own.GetValueOrDefault(id) > 0
        && census.Count(id) == own.GetValueOrDefault(id)
        && other.GetValueOrDefault(id) == 0;

    private static Dictionary<int, int> CountIn(ImmutableArray<StructuredStatement> items, int start, int end)
    {
        var counts = new Dictionary<int, int>();
        for (var index = start; index < end; index++)
        {
            foreach (var expression in StructuredExpressionWalk.All(items[index]))
            {
                if (expression is SemanticExpression.Local local)
                {
                    counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
                }
            }
        }

        return counts;
    }

    /// <summary>把语句里的局部按 <paramref name="renames"/> 改名（没有要改的时候原样返回）。</summary>
    private static StructuredStatement.Block Rename(StructuredStatement.Block block, IReadOnlyDictionary<int, int> renames) =>
        renames.Count == 0
            ? block
            : StructuredExpressionMap.Map(block, expression =>
                expression is SemanticExpression.Local local && renames.TryGetValue(local.Id, out var to)
                    ? local with { Id = to }
                    : expression);

    /// <summary>
    /// <paramref name="id"/> 在整个体里只出现在 <c>items[start..start+length)</c> 这段，
    /// 而且这段里第一次出现就是对它的整体赋值（值里不读它自己）。
    /// </summary>
    private static bool IsSuffixTemporary(
        ImmutableArray<StructuredStatement> items,
        int start,
        int length,
        int id,
        Census census)
    {
        var seen = 0;
        var defined = false;
        for (var index = start; index < start + length; index++)
        {
            var mentions = StructuredExpressionWalk.All(items[index])
                .Count(expression => expression is SemanticExpression.Local local && local.Id == id);
            if (mentions == 0)
            {
                continue;
            }

            if (!defined)
            {
                if (items[index] is not StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local target,
                            Value: var value
                        }
                    }
                    || target.Id != id
                    || SemanticExpressionWalk.All(value).Any(expression =>
                        expression is SemanticExpression.Local local && local.Id == id))
                {
                    return false;
                }

                defined = true;
            }

            seen += mentions;
        }

        return defined && census.Count(id) == seen;
    }

    private static bool IsSuffixHoistable(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => IsHoistable(semantic.Statement),
            StructuredStatement.Break or StructuredStatement.Continue
                or StructuredStatement.Goto => true,
            StructuredStatement.If conditional =>
                conditional.Then.Statements.All(IsSuffixHoistable)
                && (conditional.Else is null
                    || conditional.Else.Statements.All(IsSuffixHoistable)),
            StructuredStatement.Block block => block.Statements.All(IsSuffixHoistable),
            _ => false
        };

    private static void CollectLocals(StructuredStatement statement, HashSet<int> locals)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                foreach (var expression in SemanticExpressionWalk.All(semantic.Statement))
                {
                    if (expression is SemanticExpression.Local local)
                    {
                        locals.Add(local.Id);
                    }
                }

                break;
            case StructuredStatement.If conditional:
                foreach (var expression in SemanticExpressionWalk.All(conditional.Condition))
                {
                    if (expression is SemanticExpression.Local local)
                    {
                        locals.Add(local.Id);
                    }
                }

                foreach (var child in conditional.Then.Statements)
                {
                    CollectLocals(child, locals);
                }

                if (conditional.Else is { } otherwise)
                {
                    foreach (var child in otherwise.Statements)
                    {
                        CollectLocals(child, locals);
                    }
                }

                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectLocals(child, locals);
                }

                break;
        }
    }

    /// <summary>
    /// 提到 if 前面等于先于条件求值。条件有副作用、或赋值会改条件读的局部/字段时不能动。
    /// 调用也不能提前：条件若抛，源码里这次调用根本不会发生。
    /// 条件只读局部 / 形参 / 字面量、不会抛（<see cref="IsQuiet"/>）时没有这个顾虑：先做这句再算条件，条件的值与原来相同，
    /// 也没有可观察的先后——两臂相同的首句（含调用，ChainOffer 两臂里的 <c>text2 = textPrice.text;</c>）只要不写条件读的局部就能提前。
    /// </summary>
    private static int CommonPrefix(
        ImmutableArray<StructuredStatement> left,
        ImmutableArray<StructuredStatement> right,
        SemanticExpression condition,
        IReadOnlySet<int> captured)
    {
        if (!IsPure(condition))
        {
            return 0;
        }

        var quiet = IsQuiet(condition);
        var count = 0;
        var limit = Math.Min(left.Length, right.Length);
        while (count < limit
            && left[count] is StructuredStatement.Semantic first
            && right[count] is StructuredStatement.Semantic second
            && (IsPrefixHoistable(first.Statement) || quiet && IsQuietlyHoistable(first.Statement, condition, captured))
            && SameSemantic(first.Statement, second.Statement)
            && !WritesStorageReadBy(first.Statement, condition))
        {
            count++;
        }

        return count;
    }

    /// <summary>只读局部 / 形参 / 字面量、不会抛的条件（整数除 / 取余、取址、任何内存读与调用都不算）。</summary>
    private static bool IsQuiet(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
        SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "sdiv" or "udiv" } binary =>
            binary.Type is TypeConstraint.Float && IsQuiet(binary.Left) && IsQuiet(binary.Right),
        SemanticExpression.Binary binary => IsQuiet(binary.Left) && IsQuiet(binary.Right),
        SemanticExpression.Unary { Operator: "&" or "ref" or "out" } => false,
        SemanticExpression.Unary { Operator: "cast" } unary =>
            unary.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum && IsQuiet(unary.Operand),
        SemanticExpression.Unary unary => IsQuiet(unary.Operand),
        _ => false
    };

    /// <summary>条件安静时可提前的首句：赋值或表达式语句，不写条件读的局部 / 形参（整句写、字段写的接收者、取址、按引用或传法不明的实参、以及闭包捕获局部上的调用）。</summary>
    private static bool IsQuietlyHoistable(
        SemanticStatement statement,
        SemanticExpression condition,
        IReadOnlySet<int> captured)
    {
        if (statement is not (SemanticStatement.Assign or SemanticStatement.Expression))
        {
            return false;
        }

        var read = SemanticExpressionWalk.All(condition)
            .Select(Name)
            .OfType<string>()
            .ToHashSet(StringComparer.Ordinal);
        var readsCaptured = SemanticExpressionWalk.All(condition)
            .OfType<SemanticExpression.Local>()
            .Any(local => captured.Contains(local.Id));
        var written = new HashSet<string>(StringComparer.Ordinal);
        if (statement is SemanticStatement.Assign { Target: var target })
        {
            while (target is SemanticExpression.Field { Receiver: { } receiver })
            {
                target = receiver;
            }

            if (Name(target) is { } root)
            {
                written.Add(root);
            }
        }

        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            switch (expression)
            {
                case SemanticExpression.Unary { Operator: "&" or "ref" or "out", Operand: var operand } when Name(operand) is { } taken:
                    written.Add(taken);
                    break;
                case SemanticExpression.Call call:
                    // 条件读到被闭包捕获的局部时，任意非纯调用都可能间接改写该局部，绝不可把调用提到条件前！
                    if (readsCaptured && !Semantics.KnownPureCalls.IsPure(call))
                    {
                        return false;
                    }

                    if (call.Receiver is { } self && Name(self) is { } receiver)
                    {
                        written.Add(receiver);
                    }

                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        if (Name(call.Arguments[index]) is { } passed
                            && (call.ParameterTypes.IsDefault
                                || index >= call.ParameterTypes.Length
                                || call.ParameterTypes[index] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In } or TypeConstraint.Unknown))
                        {
                            written.Add(passed);
                        }
                    }

                    break;
                case SemanticExpression.NewObject created when readsCaptured && !Semantics.KnownPureCalls.IsPure(created):
                case SemanticExpression.Lambda:
                    return false;
            }
        }

        return !written.Overlaps(read);

        static string? Name(SemanticExpression expression) => expression switch
        {
            SemanticExpression.Local local => $"L{local.Id}",
            SemanticExpression.Parameter parameter => $"P{parameter.Index}",
            _ => null
        };
    }

    private static bool IsHoistable(SemanticStatement statement) =>
        statement is SemanticStatement.Assign
            or SemanticStatement.Expression
            or SemanticStatement.StoreIntrinsic
            or SemanticStatement.Return
            or SemanticStatement.Throw;

    private static bool IsPrefixHoistable(SemanticStatement statement) =>
        statement is SemanticStatement.Assign assign
        && IsPure(assign.Value)
        && IsPureLocation(assign.Target);

    private static bool IsPureLocation(SemanticExpression expression) =>
        expression is SemanticExpression.Local
            or SemanticExpression.Field { Receiver: null }
        || expression is SemanticExpression.Field { Receiver: { } receiver }
            && IsPure(receiver);

    private static bool WritesStorageReadBy(
        SemanticStatement statement,
        SemanticExpression condition)
    {
        if (statement is not SemanticStatement.Assign { Target: { } target })
        {
            return false;
        }

        return SemanticExpressionWalk.All(condition).Any(read => SameStorage(read, target));
    }

    private static bool SameStorage(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key == second.Key
                && first.IsStatic == second.IsStatic
                // 引用类型字段写 `q.x = 5` 可能与条件读的 `p.x` 别名（p == q）：同名同声明类型实例字段保守视为可能别名；
                // 仅当两侧均落在独立值类型局部上才按接收者区分。
                && (SameReceiver(first.Receiver, second.Receiver)
                    || !first.IsStatic
                        && (first.Receiver?.Type is not TypeConstraint.ManagedValue
                            || second.Receiver?.Type is not TypeConstraint.ManagedValue)),
            (SemanticExpression.ArrayElement, SemanticExpression.ArrayElement) => true,
            _ => false
        };

    private static bool IsPure(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Constant or SemanticExpression.Local
            or SemanticExpression.Parameter => true,
        // 仅绝不会抛 NullReferenceException / 触发 .cctor 的字段读（this 实例字段或值类型上的字段）才可被纯化或随空 if 删除！
        SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: -1 } } => true,
        SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } receiver } => IsPure(receiver),
        SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "sdiv" or "udiv" } binary =>
            binary.Type is TypeConstraint.Float && IsPure(binary.Left) && IsPure(binary.Right),
        SemanticExpression.Binary binary =>
            IsPure(binary.Left) && IsPure(binary.Right),
        SemanticExpression.Unary { Operator: "cast" or "unbox" or "box" or "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec" } => false,
        SemanticExpression.Unary unary => IsPure(unary.Operand),
        SemanticExpression.RuntimeIntrinsic intrinsic =>
            IsReadOnlyIntrinsic(intrinsic)
            && intrinsic.Arguments.All(IsPure),
        _ => false
    };

    /// <summary>
    /// 读 TypeInfo / 静态槽 / 比较标志。il2cpp 常按 cctor 旗标把同一段
    /// 用户代码抄进两臂；条件只是读，两臂相同就只留一份。
    /// 任意裸指针解引用 <c>load.*</c> 只有在读 <c>metadata.type:</c>/<c>typeof:</c> 静态元数据时才无异常风险。
    /// </summary>
    private static bool IsReadOnlyIntrinsic(SemanticExpression.RuntimeIntrinsic intrinsic) =>
        intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
        || intrinsic.Name.StartsWith("typeof:", StringComparison.Ordinal)
        || intrinsic.Name.StartsWith("arm64.condition.", StringComparison.Ordinal)
        || intrinsic.Name is "compare" or "compare.f"
        || (intrinsic.Name.StartsWith("load.", StringComparison.Ordinal)
            && intrinsic.Arguments.Length > 0
            && intrinsic.Arguments[0] is SemanticExpression.RuntimeIntrinsic { Name: var argName }
            && (argName.StartsWith("metadata.type:", StringComparison.Ordinal)
                || argName.StartsWith("typeof:", StringComparison.Ordinal)));

    private static ImmutableArray<StructuredStatement> Unwrap(
        ImmutableArray<StructuredStatement> statements) =>
        statements.Length == 1 && statements[0] is StructuredStatement.Block nested
            ? Unwrap(nested.Statements)
            : statements;

    /// <summary>
    /// 发射层本来就不会写出来的 ABI leftover / 合成 noreturn。
    /// 两臂各抄一份不同 SSA 编号的 live-in 赋值时，不跳过就合不上钻石。
    /// </summary>
    private static ImmutableArray<StructuredStatement> Visible(
        ImmutableArray<StructuredStatement> statements) =>
        [.. Unwrap(statements).Where(statement => !StructuredContinuation.IsInvisible(statement))];

    private static bool SameStatements(
        ImmutableArray<StructuredStatement> left,
        ImmutableArray<StructuredStatement> right,
        Dictionary<int, int>? locals = null,
        HashSet<int>? frozenLeft = null,
        HashSet<int>? frozenRight = null)
    {
        left = Visible(left);
        right = Visible(right);
        if (left.Length != right.Length)
        {
            return false;
        }

        for (var index = 0; index < left.Length; index++)
        {
            if (!SameStatement(left[index], right[index], locals, frozenLeft, frozenRight))
            {
                return false;
            }
        }

        return true;
    }

    private static bool SameStatement(
        StructuredStatement left,
        StructuredStatement right,
        Dictionary<int, int>? locals = null,
        HashSet<int>? frozenLeft = null,
        HashSet<int>? frozenRight = null) =>
        (left, right) switch
        {
            (StructuredStatement.Semantic first, StructuredStatement.Semantic second) =>
                SameSemantic(first.Statement, second.Statement, locals, frozenLeft, frozenRight),
            (StructuredStatement.If first, StructuredStatement.If second) =>
                SameExpression(first.Condition, second.Condition, locals, frozenLeft, frozenRight)
                && SameStatements(
                    first.Then.Statements,
                    second.Then.Statements,
                    locals,
                    frozenLeft,
                    frozenRight)
                && (first.Else is null && second.Else is null
                    || first.Else is { } leftElse
                        && second.Else is { } rightElse
                        && SameStatements(
                            leftElse.Statements,
                            rightElse.Statements,
                            locals,
                            frozenLeft,
                            frozenRight)),
            (StructuredStatement.Break, StructuredStatement.Break) => true,
            (StructuredStatement.Continue, StructuredStatement.Continue) => true,
            (StructuredStatement.Goto first, StructuredStatement.Goto second) =>
                first.TargetLabel == second.TargetLabel,
            _ => false
        };

    private static bool SameSemantic(
        SemanticStatement left,
        SemanticStatement right,
        Dictionary<int, int>? locals = null,
        HashSet<int>? frozenLeft = null,
        HashSet<int>? frozenRight = null) =>
        (left, right) switch
        {
            (SemanticStatement.Assign first, SemanticStatement.Assign second) =>
                SameExpression(first.Target, second.Target, locals, frozenLeft, frozenRight)
                && SameExpression(first.Value, second.Value, locals, frozenLeft, frozenRight),
            (SemanticStatement.Expression first, SemanticStatement.Expression second) =>
                SameExpression(first.Value, second.Value, locals, frozenLeft, frozenRight),
            (SemanticStatement.StoreIntrinsic first, SemanticStatement.StoreIntrinsic second) =>
                first.Name == second.Name
                && SameExpressions(first.Arguments, second.Arguments, locals, frozenLeft, frozenRight),
            (SemanticStatement.Return first, SemanticStatement.Return second) =>
                SameExpression(first.Value, second.Value, locals, frozenLeft, frozenRight),
            (SemanticStatement.Throw first, SemanticStatement.Throw second) =>
                SameExpression(first.Value, second.Value, locals, frozenLeft, frozenRight),
            _ => false
        };

    private static bool SameExpressions(
        ImmutableArray<SemanticExpression> left,
        ImmutableArray<SemanticExpression> right,
        Dictionary<int, int>? locals = null,
        HashSet<int>? frozenLeft = null,
        HashSet<int>? frozenRight = null)
    {
        if (left.Length != right.Length)
        {
            return false;
        }

        for (var index = 0; index < left.Length; index++)
        {
            if (!SameExpression(left[index], right[index], locals, frozenLeft, frozenRight))
            {
                return false;
            }
        }

        return true;
    }

    private static bool SameExpression(
        SemanticExpression? left,
        SemanticExpression? right,
        Dictionary<int, int>? locals = null,
        HashSet<int>? frozenLeft = null,
        HashSet<int>? frozenRight = null) =>
        (left, right) switch
        {
            (null, null) => true,
            (null, _) or (_, null) => false,
            (SemanticExpression.Constant first, SemanticExpression.Constant second) =>
                SameConstant(first.Value, second.Value),
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                SameLocal(first, second, locals, frozenLeft, frozenRight),
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key == second.Key
                && first.IsStatic == second.IsStatic
                && SameReceiver(first.Receiver, second.Receiver, locals, frozenLeft, frozenRight),
            (SemanticExpression.Binary first, SemanticExpression.Binary second) =>
                first.Operator == second.Operator
                && SameExpression(first.Left, second.Left, locals, frozenLeft, frozenRight)
                && SameExpression(first.Right, second.Right, locals, frozenLeft, frozenRight),
            (SemanticExpression.Unary first, SemanticExpression.Unary second) =>
                first.Operator == second.Operator
                && (first.Operator is not ("as" or "cast") || first.Type == second.Type)
                && SameExpression(first.Operand, second.Operand, locals, frozenLeft, frozenRight),
            (SemanticExpression.Call first, SemanticExpression.Call second) =>
                first.DisplayName == second.DisplayName
                && first.Dispatch == second.Dispatch
                && Equals(first.Method, second.Method)
                && SameExpression(first.Receiver, second.Receiver, locals, frozenLeft, frozenRight)
                && SameExpressions(first.Arguments, second.Arguments, locals, frozenLeft, frozenRight),
            (SemanticExpression.RuntimeIntrinsic first, SemanticExpression.RuntimeIntrinsic second) =>
                first.Name == second.Name
                && SameExpressions(first.Arguments, second.Arguments, locals, frozenLeft, frozenRight),
            (SemanticExpression.ArrayElement first, SemanticExpression.ArrayElement second) =>
                SameExpression(first.Array, second.Array, locals, frozenLeft, frozenRight)
                && SameExpression(first.Index, second.Index, locals, frozenLeft, frozenRight)
                && SameExpression(first.Second, second.Second, locals, frozenLeft, frozenRight),
            (SemanticExpression.Unknown first, SemanticExpression.Unknown second) =>
                first.Reason == second.Reason && first.Address == second.Address,
            (SemanticExpression.NewObject first, SemanticExpression.NewObject second) =>
                first.ObjectType == second.ObjectType
                && first.SameInitializerForm(second)
                && SameExpressions(first.Arguments, second.Arguments, locals, frozenLeft, frozenRight),
            (SemanticExpression.NewArray first, SemanticExpression.NewArray second) =>
                first.ElementType == second.ElementType
                && SameExpression(first.Length, second.Length, locals, frozenLeft, frozenRight)
                && SameExpressions(first.ExtraLengths, second.ExtraLengths, locals, frozenLeft, frozenRight)
                && SameExpressions(first.Elements, second.Elements, locals, frozenLeft, frozenRight),
            _ => false
        };

    /// <summary>只比形状时传的映射表：任何两颗局部都算对得上（不记、不查映射）。</summary>
    private static readonly Dictionary<int, int> AnyLocal = [];

    private static bool SameLocal(
        SemanticExpression.Local left,
        SemanticExpression.Local right,
        Dictionary<int, int>? locals,
        HashSet<int>? frozenLeft,
        HashSet<int>? frozenRight)
    {
        if (ReferenceEquals(locals, AnyLocal))
        {
            return true;
        }

        if (locals is null || frozenLeft is null || frozenRight is null)
        {
            return left.Id == right.Id;
        }

        if (frozenLeft.Contains(left.Id) || frozenRight.Contains(right.Id))
        {
            return left.Id == right.Id;
        }

        if (locals.TryGetValue(left.Id, out var mapped))
        {
            return mapped == right.Id;
        }

        if (locals.ContainsValue(right.Id))
        {
            return false;
        }

        // 换名之后两颗值共用一个局部，声明只能取二者的公共类型：两边是不同的具体引用 / 值类型时，臂里按各自类型做的成员访问
        // 在公共类型上找不到（TinyJson 的 ParseAnonymousValue：List 与 Dictionary 并成 ICollection，两处 Add 都错）。
        if (left.Id != right.Id && DistinctConcreteTypes(left.Type, right.Type))
        {
            return false;
        }

        locals[left.Id] = right.Id;
        return true;
    }

    /// <summary>
    /// 两边都是定了型的引用类型或值类型，而且不是同一个（一边是 object 也算：并成 object 局部，另一臂的成员访问一样找不到）。
    /// 标量（基元值类型按它的标量算）浮点与整数、宽度不同也是两种值：装箱出的是不同类型的对象，算术也不同
    /// （CBJSON.ParseNumber：两臂 <c>long.TryParse(s, out long a)</c> / <c>double.TryParse(s, out double b)</c> 共用一格、各自装箱返回，
    /// 并成一个 double 局部成了 <c>out (long)result</c>）。不换名只是两臂各留一份尾巴。
    /// </summary>
    private static bool DistinctConcreteTypes(TypeConstraint left, TypeConstraint right)
    {
        if (ScalarShape(left) is { } first && ScalarShape(right) is { } second)
        {
            return first != second;
        }

        return (left, right) switch
        {
            (TypeConstraint.ManagedReference { Type: { } a }, TypeConstraint.ManagedReference { Type: { } b }) => !Semantics.AccessPathFacts.SameType(a, b),
            (TypeConstraint.ManagedValue { Type: var a }, TypeConstraint.ManagedValue { Type: var b }) => !Semantics.AccessPathFacts.SameType(a, b),
            _ => false
        };
    }

    /// <summary>标量的种类与位宽；<c>System.Int64</c> 这类基元值类型按它的标量算。说不清（没定宽、非基元）为空。</summary>
    private static (bool IsFloat, int Width)? ScalarShape(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Float { Width: > 0 and var width } => (true, width),
            TypeConstraint.Integer { Width: > 0 and var width } => (false, width),
            TypeConstraint.ManagedValue { Type: { Namespace: "System", GenericArguments.IsDefaultOrEmpty: true } key } => key.Name switch
            {
                "Single" => (true, 32),
                "Double" => (true, 64),
                "Boolean" => (false, 1),
                "Byte" or "SByte" => (false, 8),
                "Char" or "Int16" or "UInt16" => (false, 16),
                "Int32" or "UInt32" => (false, 32),
                "Int64" or "UInt64" or "IntPtr" or "UIntPtr" => (false, 64),
                _ => null
            },
            _ => null
        };

    /// <summary>
    /// 复制薄汇合之后，一侧还用参数，另一侧已经是局部：要看定义才知道是不是同一处存储，这里只认写法相同的。
    /// </summary>
    private static bool SameReceiver(
        SemanticExpression? left,
        SemanticExpression? right,
        Dictionary<int, int>? locals = null,
        HashSet<int>? frozenLeft = null,
        HashSet<int>? frozenRight = null) =>
        SameExpression(left, right, locals, frozenLeft, frozenRight);

    private static bool SameConstant(object? left, object? right)
    {
        if (Equals(left, right))
        {
            return true;
        }

        if (left is string or bool || right is string or bool
            || left is not IConvertible || right is not IConvertible)
        {
            return false;
        }

        try
        {
            return Convert.ToDouble(left) == Convert.ToDouble(right);
        }
        catch (Exception exception) when (exception is FormatException
            or InvalidCastException
            or OverflowException)
        {
            return false;
        }
    }
}
