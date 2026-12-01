using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;
using Values = Khymics.Decompiler.Structuring.SelectorValues;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把选择子上的相等级联收成 <c>switch</c>。
///
/// 编译器对稠密 / 稀疏 <c>switch</c> 会生成二分查找树：枢轴是
/// <c>&lt;</c> / <c>&lt;=</c>，叶子才是 <c>==</c>。只在每片叶子都能收成
/// 「<c>selector == K</c>」或真正的 default 时才转；区间叶子
/// （<c>c &gt; ':' &amp;&amp; c &lt;= ']' &amp;&amp; c != '['</c>）不能收成
/// 单个 <c>case</c>——区间里还有别的字符。
/// case 体里还有用户条件时，clang 常写成
/// <c>if (c != ':' || depth != 0) 默认; else 工作</c>，等价于
/// <c>case ':': if (depth == 0) 工作; else 默认</c>。额外条件不读选择子
/// 才收；读选择子的仍是区间叶子。体相同的 case 合并到同一臂。
/// 空 case 保留。不绑脚本、不写关系模式（C# 9），Unity 2020 仍是 C# 8。
/// </summary>
public sealed class StructuredEqualitySwitchPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body, StructuredDuplicationBudget.For(context, body));
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block, StructuredDuplicationBudget budget) =>
        StructuredStatementFactory.Block(block.Statements.Select(statement => RewriteNested(statement, budget)));

    private static StructuredStatement RewriteIf(StructuredStatement.If conditional, StructuredDuplicationBudget budget)
    {
        // 必须先整棵收集。若先把内层 else-if 收成 switch，外层级联就只剩
        // 一个相等叶子，过不了「至少两个 case」。
        // 带守卫的相等叶子（`sel == a && extra`）守卫不成立时要走剩下的级联：收成 `case a: if (extra) … else 剩下的` 是把剩下的整段抄进这一臂，
        // 几个守卫叶子就抄几份，副本里还会再收出一层层死的 switch（TextCore ValidateHtmlTag：四个 `#` 颜色分支各抄一份几千行的标签哈希 switch，
        // 2000 行的方法成了 26000 行）。净增长记进本方法的抄写额度（每个 case 补的 break 不算），放不下就留着 if 级联。
        if (TryCollect(conditional, out var collected)
            && budget.TrySpend(StructuredDuplicationBudget.Count(collected) - collected.Cases.Length - StructuredDuplicationBudget.Count(conditional)))
        {
            return SplitDefault(collected with
            {
                Cases = collected.Cases
                    .Select(item => item with { Body = RewriteBlock(item.Body, budget) })
                    .ToImmutableArray(),
                Default = RewriteBlock(collected.Default, budget)
            });
        }

        return new StructuredStatement.If(
            conditional.Condition,
            RewriteBlock(conditional.Then, budget),
            conditional.Else is { } otherwise ? RewriteBlock(otherwise, budget) : null,
            conditional.Evidence);
    }

    private static StructuredStatement RewriteNested(StructuredStatement statement, StructuredDuplicationBudget budget) =>
        statement switch
        {
            StructuredStatement.If conditional => RewriteIf(conditional, budget),
            StructuredStatement.Switch selection => SplitDefault((StructuredStatement.Switch)StructuredRewrite.MapBlocks(selection, inner => RewriteBlock(inner, budget))),
            _ => StructuredRewrite.MapBlocks(statement, inner => RewriteBlock(inner, budget))
        };

    /// <summary>
    /// default 里只剩「选择子 == C」的分派：拆回 <c>case C:</c>，其余值仍走 default。LLVM SimplifyCFG 把只给汇合 φ 供常量的
    /// case 并进了 default 的选值（<c>default: a = x == 8 ? 10 : 1; b = x == 8 ? 20000 : 500;</c>），也可能留成 default 里的
    /// <c>if (x == 8) {…} else {…}</c>；C 不在已有 case 里时两种都等价于多一个 <c>case 8:</c>。default（去掉收尾的 break）
    /// 要整个是这样的 if，或者全是以同一个「选择子 == C」为条件、两侧都不调用、不写选择子的选值赋值。
    /// </summary>
    private static StructuredStatement.Switch SplitDefault(StructuredStatement.Switch selection)
    {
        var statements = StructuredBlocks.Flatten(selection.Default).Statements;
        if (statements.Length > 0 && statements[^1] is StructuredStatement.Break)
        {
            statements = statements.RemoveAt(statements.Length - 1);
        }

        var taken = new HashSet<long>();
        if (statements.Length == 0
            || selection.Cases.Any(item => item.IncludesDefault
                || item.Matches.Any(match => !TryConstant(match, out var label) || !taken.Add(label))))
        {
            return selection;
        }

        SemanticExpression? constant;
        StructuredStatement.Block matched;
        StructuredStatement.Block rest;
        if (statements is [StructuredStatement.If conditional]
            && DefaultTest(conditional.Condition, selection.Selector) is { } test)
        {
            constant = test.Constant;
            matched = test.Negated ? conditional.Else ?? Empty() : conditional.Then;
            rest = test.Negated ? conditional.Then : conditional.Else ?? Empty();
        }
        else if (!SelectedDefault(statements, selection.Selector, out constant, out matched, out rest))
        {
            return selection;
        }

        // 相等一侧什么也不做（default 里只是 if (x != C) …）不拆：拆出来是个空 case。
        return constant is null || !TryConstant(constant, out var value) || taken.Contains(value) || matched.Statements.Length == 0
            ? selection
            : selection with
            {
                Cases = selection.Cases.Add(new StructuredStatement.SwitchCase(constant, Terminate(matched), selection.Evidence)),
                Default = rest
            };
    }

    /// <summary>条件是「选择子 == C」或它的否定（同一选择子）：返回常量那一侧与是否取反。</summary>
    private static (SemanticExpression Constant, bool Negated)? DefaultTest(SemanticExpression condition, SemanticExpression selector)
    {
        if (!TryEquality(condition, out var tested, out _, out var negated)
            || !SameSelector(tested, selector)
            || UnwrapNot(condition, out _) is not SemanticExpression.Binary binary)
        {
            return null;
        }

        return (TryConstant(binary.Right, out _) ? binary.Right : binary.Left, negated);
    }

    /// <summary>
    /// default 全是 <c>t = 选择子 == C ? a : b</c>（同一个 C）：相等一侧收成 <c>t = a</c>，其余收成 <c>t = b</c>；写回自己的一侧省掉。
    /// 两侧只能是不调用的值（csel 两侧本来都已算好），目标不能是选择子本身。
    /// </summary>
    private static bool SelectedDefault(
        ImmutableArray<StructuredStatement> statements,
        SemanticExpression selector,
        out SemanticExpression? constant,
        out StructuredStatement.Block matched,
        out StructuredStatement.Block rest)
    {
        constant = null;
        matched = Empty();
        rest = Empty();
        long? value = null;
        var whenEqual = new List<StructuredStatement>();
        var otherwise = new List<StructuredStatement>();
        foreach (var statement in statements)
        {
            if (statement is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local or SemanticExpression.Field,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var condition, var whenTrue, var whenFalse] }
                    } assign
                } semantic
                || DefaultTest(condition, selector) is not { } test
                || !TryConstant(test.Constant, out var tested)
                || value is { } first && first != tested
                || SameSelector(assign.Target, selector)
                || !CallFree(whenTrue)
                || !CallFree(whenFalse))
            {
                return false;
            }

            value = tested;
            constant ??= test.Constant;
            var (equal, other) = test.Negated ? (whenFalse, whenTrue) : (whenTrue, whenFalse);
            if (!SameSelector(equal, assign.Target))
            {
                whenEqual.Add(semantic with { Statement = assign with { Value = equal } });
            }

            if (!SameSelector(other, assign.Target))
            {
                otherwise.Add(semantic with { Statement = assign with { Value = other } });
            }
        }

        matched = StructuredStatementFactory.Block(whenEqual);
        rest = StructuredStatementFactory.Block(otherwise);
        return value is not null;
    }

    private static bool CallFree(SemanticExpression expression) =>
        !SemanticExpressionWalk.All(expression).Any(item => item is SemanticExpression.Call or SemanticExpression.NewObject
            or SemanticExpression.RuntimeIntrinsic { Name: not "ssa.select" });

    private static bool TryCollect(
        StructuredStatement.If root,
        out StructuredStatement.Switch selection)
    {
        selection = null!;
        var cases = new List<(long Value, StructuredStatement.Block Body, EvidenceSet Evidence)>();
        StructuredStatement.Block? fallback = null;
        SemanticExpression? selector = null;
        if (!WalkIf(root, new Trail(null, Values.All), ref selector, cases, ref fallback)
            || selector is null
            || cases.Count < 2)
        {
            return false;
        }

        // 叶子里有落到外层循环（或外层 switch）的 break：收进新的 switch 之后它就只跳出这个 switch 了，循环的出口没了
        // （`while (true) { …; if (c == '}') { n--; if (n <= 0) break; } else if (c == '{') n++; }` 收成 switch 之后成了死循环）。
        // C# 没有带标签的 break，这种级联留成 if。
        if (cases.Any(item => FreeJumps.Of(item.Body).Break) || fallback is { } rest && FreeJumps.Of(rest).Break)
        {
            return false;
        }

        var seen = new HashSet<long>();
        var groups = new List<(List<long> Values, StructuredStatement.Block Body, EvidenceSet Evidence)>();
        foreach (var (value, body, evidence) in cases)
        {
            if (!seen.Add(value))
            {
                return false;
            }

            var index = groups.FindIndex(item => SameBody(item.Body, body));
            if (index >= 0)
            {
                groups[index].Values.Add(value);
                continue;
            }

            groups.Add(([value], body, evidence));
        }

        var arms = ImmutableArray.CreateBuilder<StructuredStatement.SwitchCase>(groups.Count);
        foreach (var (values, body, evidence) in groups)
        {
            arms.Add(new StructuredStatement.SwitchCase(
                values
                    .Select(value => (SemanticExpression)new SemanticExpression.Constant(
                        value,
                        selector.Type,
                        evidence))
                    .ToImmutableArray(),
                Terminate(body),
                evidence));
        }

        selection = new StructuredStatement.Switch(
            selector,
            arms.ToImmutable(),
            fallback ?? StructuredStatementFactory.Block([]),
            root.Evidence);
        return true;
    }

    private readonly record struct Trail(long? Equal, Values Domain)
    {
        public bool ContainsValue(long value) => !Domain.Intersect(Values.Single(value)).IsEmpty;
    }

    private static bool WalkIf(
        StructuredStatement.If conditional,
        Trail trail,
        ref SemanticExpression? selector,
        List<(long Value, StructuredStatement.Block Body, EvidenceSet Evidence)> cases,
        ref StructuredStatement.Block? fallback)
    {
        if (TryEquality(conditional.Condition, out var next, out var value, out var negated))
        {
            if (selector is { } current && !SameSelector(Peel(current), Peel(next)))
            {
                return AddLeaf(
                    StructuredStatementFactory.Block([conditional]),
                    trail,
                    cases,
                    ref fallback,
                    conditional.Evidence);
            }

            if (!BindSelector(ref selector, next))
            {
                return false;
            }

            if (trail.Equal is { } already && already != value)
            {
                return false;
            }

            if (!trail.ContainsValue(value))
            {
                return false;
            }

            var single = Values.Single(value);
            var matched = new Trail(value, trail.Domain.Intersect(single));
            var missed = new Trail(trail.Equal, trail.Domain.Except(single));
            return negated
                ? WalkBlock(conditional.Else ?? Empty(), matched, ref selector, cases, ref fallback)
                    && WalkBlock(conditional.Then, missed, ref selector, cases, ref fallback)
                : WalkBlock(conditional.Then, matched, ref selector, cases, ref fallback)
                    && WalkBlock(
                        conditional.Else ?? Empty(),
                        missed,
                        ref selector,
                        cases,
                        ref fallback);
        }

        // `sel == a || sel == b`（短路链收成的复合条件）与它的否定 `sel != a && sel != b`：同一个体的几个 case 标签。
        if (TryEqualitySet(conditional.Condition, out next, out var values, out var setNegated))
        {
            if (selector is { } grouped && !SameSelector(Peel(grouped), Peel(next)))
            {
                return AddLeaf(
                    StructuredStatementFactory.Block([conditional]),
                    trail,
                    cases,
                    ref fallback,
                    conditional.Evidence);
            }

            if (!BindSelector(ref selector, next) || trail.Equal is not null)
            {
                return false;
            }

            var hit = setNegated ? conditional.Else ?? Empty() : conditional.Then;
            var rest = setNegated ? conditional.Then : conditional.Else ?? Empty();
            var remainingDomain = trail.Domain;
            foreach (var label in values)
            {
                if (!trail.ContainsValue(label))
                {
                    return false;
                }

                var single = Values.Single(label);
                if (!AddLeaf(StructuredBlocks.Flatten(hit), new Trail(label, trail.Domain.Intersect(single)), cases, ref fallback, conditional.Evidence))
                {
                    return false;
                }

                remainingDomain = remainingDomain.Except(single);
            }

            return WalkBlock(rest, new Trail(trail.Equal, remainingDomain), ref selector, cases, ref fallback);
        }

        if (TryGuardedEquality(
                conditional.Condition,
                out next,
                out var guardedValues,
                out var extra,
                out var missIsThen))
        {
            if (selector is { } guarded && !SameSelector(Peel(guarded), Peel(next)))
            {
                return AddLeaf(
                    StructuredStatementFactory.Block([conditional]),
                    trail,
                    cases,
                    ref fallback,
                    conditional.Evidence);
            }

            if (!BindSelector(ref selector, next))
            {
                return false;
            }

            // 几个值共用一个守卫（`(sel == a || sel == b) && extra`）时，外层已经定下某个值就不是这一形。
            if (trail.Equal is { } already && (guardedValues.Count > 1 || already != guardedValues[0]))
            {
                return false;
            }

            var caseBody = StructuredStatementFactory.Block(
            [
                new StructuredStatement.If(
                    extra,
                    conditional.Then,
                    conditional.Else,
                    conditional.Evidence)
            ]);
            var miss = missIsThen ? conditional.Then : conditional.Else ?? Empty();
            var remainingDomain = trail.Domain;
            foreach (var label in guardedValues)
            {
                if (!trail.ContainsValue(label))
                {
                    return false;
                }

                var single = Values.Single(label);
                if (!AddLeaf(caseBody, new Trail(label, trail.Domain.Intersect(single)), cases, ref fallback, conditional.Evidence))
                {
                    return false;
                }

                remainingDomain = remainingDomain.Except(single);
            }

            return WalkBlock(miss, new Trail(trail.Equal, remainingDomain), ref selector, cases, ref fallback);
        }

        if (TryRelation(conditional.Condition, out next, out var relOp, out var relConstant, out var relFlipped, out var relConstantExpr))
        {
            if (selector is { } related && !SameSelector(Peel(related), Peel(next)))
            {
                return AddLeaf(
                    StructuredStatementFactory.Block([conditional]),
                    trail,
                    cases,
                    ref fallback,
                    conditional.Evidence);
            }

            if (!BindSelector(ref selector, next))
            {
                return false;
            }

            bool? unsigned = next.Type is TypeConstraint.Integer { Signedness: var s } && s != Signedness.Unknown
                ? s == Signedness.Unsigned
                : null;
            var sawRelation = false;
            SemanticExpression? labelTemplate = null;
            var holds = SelectorTests.Comparison(relOp, relConstant, relFlipped, relConstantExpr, ref unsigned, ref sawRelation, ref labelTemplate);
            if (holds is null)
            {
                return false;
            }

            var thenTrail = new Trail(trail.Equal, trail.Domain.Intersect(holds));
            var elseTrail = new Trail(trail.Equal, trail.Domain.Except(holds));
            return WalkBlock(conditional.Then, thenTrail, ref selector, cases, ref fallback)
                && WalkBlock(
                    conditional.Else ?? Empty(),
                    elseTrail,
                    ref selector,
                    cases,
                    ref fallback);
        }

        return AddLeaf(
            StructuredStatementFactory.Block([conditional]),
            trail,
            cases,
            ref fallback,
            conditional.Evidence);
    }

    private static bool WalkBlock(
        StructuredStatement.Block block,
        Trail trail,
        ref SemanticExpression? selector,
        List<(long Value, StructuredStatement.Block Body, EvidenceSet Evidence)> cases,
        ref StructuredStatement.Block? fallback)
    {
        var flattened = StructuredBlocks.Flatten(block);
        if (flattened.Statements.Length == 1
            && flattened.Statements[0] is StructuredStatement.If nested)
        {
            return WalkIf(nested, trail, ref selector, cases, ref fallback);
        }

        if (flattened.Statements.Length == 1
            && flattened.Statements[0] is StructuredStatement.Block inner)
        {
            return WalkBlock(inner, trail, ref selector, cases, ref fallback);
        }

        return AddLeaf(
            flattened,
            trail,
            cases,
            ref fallback,
            flattened.Evidence);
    }

    private static bool AddLeaf(
        StructuredStatement.Block body,
        Trail trail,
        List<(long Value, StructuredStatement.Block Body, EvidenceSet Evidence)> cases,
        ref StructuredStatement.Block? fallback,
        EvidenceSet evidence)
    {
        if (trail.Equal is { } value)
        {
            cases.Add((value, body, evidence));
            return true;
        }

        // 枢轴两侧的「剩余」叶子只有在体相同（真正的 default）时才能合并。
        // `c > ':' && c <= ']' && c != '['` 与 `c > ']' && c != '}'` 体不同，整棵树不动。
        if (fallback is not null)
        {
            return SameBody(fallback, body);
        }

        fallback = body;
        return true;
    }

    private static bool BindSelector(ref SemanticExpression? selector, SemanticExpression next)
    {
        var peeled = Peel(next);
        if (selector is null)
        {
            selector = peeled;
            return true;
        }

        return SameSelector(selector, peeled);
    }

    private static SemanticExpression Peel(SemanticExpression expression)
    {
        var current = IntegerWidthMasks.PeelWidening(expression);
        return IntegerWidthMasks.TryPeel(current) ?? current;
    }

    private static bool SameSelector(SemanticExpression left, SemanticExpression right) =>
        (Peel(left), Peel(right)) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key.Name == second.Key.Name
                && first.IsStatic == second.IsStatic
                && ((first.Receiver, second.Receiver) is (null, null)
                    || first.Receiver is { } leftReceiver
                        && second.Receiver is { } rightReceiver
                        && SameSelector(leftReceiver, rightReceiver)),
            // 调用不是值：级联里每个比较各求值一次（源码 `f() != 8 && f() != 9` 就是两次调用），
            // 收成 `switch (f())` 会少调一次。同一次求值在 IR 里是同一个局部。
            _ => false
        };

    private static bool TryEquality(
        SemanticExpression condition,
        out SemanticExpression selector,
        out long value,
        out bool negated)
    {
        selector = default!;
        value = 0;
        negated = false;
        condition = UnwrapNot(condition, out negated);
        if (condition is not SemanticExpression.Binary binary
            || binary.Operator is not ("==" or "!=" or "eq" or "ne"))
        {
            return false;
        }

        negated ^= binary.Operator is "!=" or "ne";
        if (TryConstant(binary.Right, out value) && IsSwitchSelector(binary.Left))
        {
            selector = binary.Left;
            return true;
        }

        if (TryConstant(binary.Left, out value) && IsSwitchSelector(binary.Right))
        {
            selector = binary.Right;
            return true;
        }

        return false;
    }

    /// <summary>
    /// <c>if (sel != K || extra) 默认; else 工作</c> 是
    /// <c>case K: if (extra) 默认; else 工作</c>。
    /// <c>if (sel == K &amp;&amp; extra) 工作; else 默认</c> 同形。
    /// 选择子一侧也可以是几个值的相等析取（<c>(sel == a || sel == b) &amp;&amp; extra</c>，短路链收成的复合条件）
    /// 或它的否定：几个 case 标签共用这个守卫。
    /// 额外条件再读选择子时不收——那是区间，不是单个 case。
    /// </summary>
    private static bool TryGuardedEquality(
        SemanticExpression condition,
        out SemanticExpression selector,
        out List<long> values,
        out SemanticExpression extra,
        out bool missIsThen)
    {
        selector = default!;
        extra = default!;
        values = [];
        missIsThen = false;
        if (condition is not SemanticExpression.Binary
            {
                Operator: "||" or "&&"
            } binary)
        {
            return false;
        }

        // 额外条件写在右侧时它只在选择子命中后才求值，正是 case 体里的 if；写在左侧时原来每次都先求它，
        // 收进 case 就成了只在命中时求——只有它只算寄存器值（无调用、无内存读）时两者才没有区别。
        foreach (var (side, other, first) in new[] { (binary.Left, binary.Right, false), (binary.Right, binary.Left, true) })
        {
            if (Labels(side, out selector, out values, out var negated)
                && !MentionsSelector(other, selector)
                && IsGuardedShape(binary.Operator, negated)
                && (!first || IsRegisterValue(other)))
            {
                extra = other;
                missIsThen = binary.Operator is "||";
                return true;
            }
        }

        return false;

        static bool IsRegisterValue(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Local => true,
                SemanticExpression.Binary pair
                    when pair.Operator is not ("/" or "%" or "/u" or "%u" or "sdiv" or "udiv") =>
                    IsRegisterValue(pair.Left) && IsRegisterValue(pair.Right),
                SemanticExpression.Unary unary
                    when unary.Operator is not ("++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec" or "cast" or "unbox" or "box") =>
                    IsRegisterValue(unary.Operand),
                _ => false
            };

        static bool Labels(SemanticExpression side, out SemanticExpression selector, out List<long> values, out bool negated)
        {
            if (TryEquality(side, out selector, out var value, out negated))
            {
                values = [value];
                return true;
            }

            return TryEqualitySet(side, out selector, out values, out negated);
        }
    }

    /// <summary>
    /// 同一选择子上的相等析取 <c>sel == a || sel == b || …</c>（<paramref name="negated"/> 为假），或它的否定
    /// <c>sel != a &amp;&amp; sel != b &amp;&amp; …</c>（为真）。至少两个值、值不重复。
    /// </summary>
    private static bool TryEqualitySet(
        SemanticExpression condition,
        out SemanticExpression selector,
        out List<long> values,
        out bool negated)
    {
        selector = default!;
        values = [];
        negated = false;
        var leaves = new List<SemanticExpression>();
        if (condition is not SemanticExpression.Binary { Operator: "||" or "&&" } top)
        {
            return false;
        }

        Flatten(condition, top.Operator, leaves);
        SemanticExpression? bound = null;
        foreach (var leaf in leaves)
        {
            if (!TryEquality(leaf, out var leafSelector, out var value, out var leafNegated)
                || leafNegated != (top.Operator == "&&")
                || bound is not null && !SameSelector(Peel(bound), Peel(leafSelector))
                || values.Contains(value))
            {
                return false;
            }

            bound ??= leafSelector;
            values.Add(value);
        }

        selector = bound!;
        negated = top.Operator == "&&";
        return values.Count >= 2;

        static void Flatten(SemanticExpression expression, string @operator, List<SemanticExpression> output)
        {
            if (expression is SemanticExpression.Binary binary && binary.Operator == @operator)
            {
                Flatten(binary.Left, @operator, output);
                Flatten(binary.Right, @operator, output);
                return;
            }

            output.Add(expression);
        }
    }

    private static bool IsGuardedShape(string @operator, bool negated) =>
        @operator is "||" && negated || @operator is "&&" && !negated;

    private static bool MentionsSelector(
        SemanticExpression expression,
        SemanticExpression selector)
    {
        if (SameSelector(Peel(expression), Peel(selector)))
        {
            return true;
        }

        return expression switch
        {
            SemanticExpression.Binary binary =>
                MentionsSelector(binary.Left, selector)
                || MentionsSelector(binary.Right, selector),
            SemanticExpression.Unary unary => MentionsSelector(unary.Operand, selector),
            SemanticExpression.Call call =>
                call.Receiver is { } receiver && MentionsSelector(receiver, selector)
                || call.Arguments.Any(argument => MentionsSelector(argument, selector)),
            SemanticExpression.Field field =>
                field.Receiver is { } owner && MentionsSelector(owner, selector),
            SemanticExpression.ArrayElement element =>
                MentionsSelector(element.Array, selector)
                || MentionsSelector(element.Index, selector)
                || element.Second is { } second && MentionsSelector(second, selector),
            _ => false
        };
    }

    private static bool TryRelation(
        SemanticExpression condition,
        out SemanticExpression selector,
        out string op,
        out long constant,
        out bool flipped,
        out SemanticExpression constantExpr)
    {
        selector = default!;
        op = string.Empty;
        constant = 0;
        flipped = false;
        constantExpr = default!;
        if (condition is not SemanticExpression.Binary binary)
        {
            return false;
        }

        op = binary.Operator switch
        {
            "<" or "lt" or "cmp.lt" => "<",
            "<=" or "le" or "cmp.le" => "<=",
            ">" or "gt" or "cmp.gt" => ">",
            ">=" or "ge" or "cmp.ge" => ">=",
            "<u" or "<=u" or ">u" or ">=u" => binary.Operator,
            _ => string.Empty
        };
        if (op.Length == 0)
        {
            return false;
        }

        if (TryConstant(binary.Right, out constant) && IsSwitchSelector(binary.Left))
        {
            selector = binary.Left;
            constantExpr = binary.Right;
            flipped = false;
            return true;
        }

        if (TryConstant(binary.Left, out constant) && IsSwitchSelector(binary.Right))
        {
            selector = binary.Right;
            constantExpr = binary.Left;
            flipped = true;
            return true;
        }

        return false;
    }

    /// <summary>
    /// 选择子是整数 / 枚举一类的值。浮点比较链（<c>fcmp</c>：<c>direction != -1f &amp;&amp; direction != 1f</c>）不是 switch：
    /// case 标签按整数发出就成了 <c>case -1L:</c>，源码也不会对浮点写 switch。
    /// </summary>
    private static bool IsSwitchSelector(SemanticExpression expression)
    {
        var peeled = Peel(expression);
        return peeled is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Field
            or SemanticExpression.Call
            or SemanticExpression.ArrayElement
            && peeled.Type is not TypeConstraint.Float;
    }

    private static SemanticExpression UnwrapNot(SemanticExpression condition, out bool negated)
    {
        negated = false;
        while (condition is SemanticExpression.Unary { Operator: "!" } unary)
        {
            negated = !negated;
            condition = unary.Operand;
        }

        return condition;
    }

    /// <summary>case 标签：整数常量。整数值的浮点常量（<c>-1f</c>）是浮点比较的一侧，不当标签。</summary>
    private static bool TryConstant(SemanticExpression expression, out long value)
    {
        var peeled = IntegerWidthMasks.PeelWidening(expression);
        value = 0;
        return peeled is not SemanticExpression.Constant { Value: float or double }
            && peeled.Type is not TypeConstraint.Float
            && SemanticConstants.TryInt64(peeled, out value);
    }

    private static StructuredStatement.Block Empty() =>
        StructuredStatementFactory.Block([]);

    private static StructuredStatement.Block Terminate(StructuredStatement.Block body)
    {
        if (body.Statements.Length == 0)
        {
            return StructuredStatementFactory.Block(
                [new StructuredStatement.Break(body.Evidence)]);
        }

        return EndsWithJump(body.Statements[^1])
            ? body
            : StructuredStatementFactory.Block(
                body.Statements.Add(new StructuredStatement.Break(body.Evidence)));
    }

    private static bool EndsWithJump(StructuredStatement statement) =>
        statement is StructuredStatement.Break
            or StructuredStatement.Continue
            or StructuredStatement.Goto
            or StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Return or SemanticStatement.Throw
            };

    private static bool SameBody(StructuredStatement.Block left, StructuredStatement.Block right) =>
        StructuredEquality.SameStatement(
            StructuredBlocks.Flatten(left),
            StructuredBlocks.Flatten(right));
}
