using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;
using Values = Khymics.Decompiler.Structuring.SelectorValues;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把同一选择子上的判定树收成一条 <c>switch</c>。
///
/// clang 把稀疏 switch 编成二分查找树：关系枢轴（<c>x &lt;= 4</c>）、相等叶子、几张小跳转表，叶子各自 return。
/// IAPPayoutHandler.HandleIAPBuy 写出来是 <c>if (x &gt; 4) { if (x &lt;= 6) { switch… } if (x == 7) … } else { if (x &lt;= 1) { switch… } … }</c>，
/// 判定节点还常是提前返回的写法（<c>if (c) { …; return; } 其余</c>）。相等级联与「两张 switch 被一个枢轴劈开」各有专门的趟，
/// 这里按值域整棵求：每个判定节点把当前值集合按条件劈开，switch 节点按标签劈开，走到不再测选择子的语句段就是叶子。
/// 叶子都自终结（return / throw / continue / goto，或落出 void 方法的末尾）时，体相同的叶子并成一组标签：有限值集合成 case，
/// 至多一个无限值集合（树之外的值）成 default。判定条件只能是选择子与整数常量的比较（及其 &amp;&amp; / || / !），
/// 有符号与无符号比较不混用；叶子里不能有跳出外层的 break（收进 switch 后 break 的去处会变）。至少有一个关系比较、
/// 收出至少两组 case 才收。只看 AST 与 C# 语义，跟脚本、Unity 版本无关。
/// <para>
/// 叶子不自终结时也有一种收法：一条 if 语句（前面可带一句 <c>t = x - C</c>）自己就是整棵树，叶子落出去就走到它后面的语句，收成 case 末尾的 break（「就地」）。
/// 枢轴和相等之外还认 LLVM 的位测试 <c>(uint)(x - C) &gt; K || (1L &lt;&lt; (x - C) &amp; M) == 0</c>：几个相邻的 case 共一个体时 switch 就降成这样（GA_MiniJSON 的转义字符）。
/// 这种写法也可能是源码本来就写的 if，要收出至少三组 case、见过枢轴或位测试才算 switch。
/// </para>
/// </summary>
public sealed class StructuredDecisionTreeSwitchPass : IStructuredResugaringPass
{
    private const int MaximumLabels = 256;

    private const int MaximumLabelsPerCase = 64;

    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var fallsOffAsReturn = context.Semantic.ReturnType is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } };
        return new StructuredDecisionTreeSwitchPass { _mentions = Mentions(body) }.RewriteBlock(body, fallsOffAsReturn);
    }

    private Dictionary<int, int>? _mentions;

    /// <summary>每个局部在方法体里出现几次（读写都算）：树里的偏移临时量要全部用在判定上才能随树一起消失。</summary>
    private static Dictionary<int, int> Mentions(StructuredStatement.Block body)
    {
        var mentions = new Dictionary<int, int>();
        StructuredExpressionMap.Map(body, expression =>
        {
            if (expression is SemanticExpression.Local local)
            {
                mentions[local.Id] = mentions.GetValueOrDefault(local.Id) + 1;
            }

            return expression;
        });
        return mentions;
    }

    /// <summary><paramref name="fallsOff"/>：这一块落出去就是 void 方法的末尾（顶层方法体，或它尾部位置上的分支）。</summary>
    private StructuredStatement.Block RewriteBlock(StructuredStatement.Block block, bool fallsOff)
    {
        var tail = StructuredContinuation.PreviousVisible(block.Statements, block.Statements.Length);
        var statements = block.Statements.Select((statement, index) => RewriteNested(statement, fallsOff && index == tail)).ToImmutableArray();
        for (var index = 0; index < statements.Length; index++)
        {
            if (TryCollapse(statements, index, fallsOff) is { } selection)
            {
                return StructuredStatementFactory.Block([.. statements.Take(index), selection]);
            }

            if (TryCollapseInPlace(statements, index) is var (inPlace, consumed))
            {
                statements = [.. statements.Take(index), inPlace, .. statements.Skip(index + consumed)];
            }
        }

        return StructuredStatementFactory.Block(statements);
    }

    /// <summary>
    /// 从 <paramref name="index"/> 起的那条 if（前面可带一句偏移临时量）自己就是整棵树：只看这一两句，叶子落出去就是 switch 之后。
    /// 返回 switch 和它顶掉了几句。
    /// </summary>
    private (StructuredStatement.Switch Selection, int Consumed)? TryCollapseInPlace(ImmutableArray<StructuredStatement> statements, int index)
    {
        var at = index;
        SemanticExpression? selector = null;
        if (statements[at] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var offsetValue } }
            && at + 1 < statements.Length
            && BaseOfOffset(offsetValue) is { } based)
        {
            selector = based;
            at++;
        }

        if (statements[at] is not StructuredStatement.If { Condition: var condition } root
            || (selector ?? SelectorOf(condition)) is not { } chosen)
        {
            return null;
        }

        var tree = new Tree(chosen, false) { InPlace = true, LabelTemplate = chosen };
        var head = statements[index..(at + 1)];
        if (!Interpret(tree, head, 0, Values.All, depth: 0)
            || !tree.SawRelation
            || tree.Consumed.Any(pair => _mentions?.GetValueOrDefault(pair.Key) != pair.Value))
        {
            return null;
        }

        return Assemble(tree, root.Evidence, MinimumInPlaceCases) is { } selection ? (selection, at + 1 - index) : null;
    }

    /// <summary>就地收成 switch 至少要几组 case：两组以内和源码的 if / else if 分不开。</summary>
    private const int MinimumInPlaceCases = 3;

    /// <summary><c>x - C</c> / <c>x + C</c>（外面可带无损扩展）里的 x。</summary>
    private static SemanticExpression? BaseOfOffset(SemanticExpression value)
    {
        var current = UnwrapLosslessConversions(value);
        return current is SemanticExpression.Binary { Operator: "-" or "+" } offset && TryConstant(offset.Right, out _) && IsSelector(offset.Left)
            ? offset.Left
            : null;
    }

    /// <summary><paramref name="value"/> 比选择子大多少（经偏移临时量看）；不是选择子上的偏移时为空。</summary>
    private static long? OffsetFromSelector(Tree tree, SemanticExpression value)
    {
        var current = UnwrapLosslessConversions(value);
        if (current is SemanticExpression.Local temporary && tree.Offsets.TryGetValue(temporary.Id, out var known))
        {
            return known;
        }

        if (SameSelector(current, tree.Selector))
        {
            return 0;
        }

        if (current is SemanticExpression.Binary { Operator: "-" or "+" } offset
            && TryConstant(offset.Right, out var amount)
            && OffsetFromSelector(tree, offset.Left) is { } inner)
        {
            try
            {
                return offset.Operator == "+" ? checked(inner + amount) : checked(inner - amount);
            }
            catch (OverflowException)
            {
                return null;
            }
        }

        return null;
    }

    private static SemanticExpression UnwrapLosslessConversions(SemanticExpression value)
    {
        var current = IntegerWidthMasks.PeelWidening(value);
        while (current is SemanticExpression.Unary
            {
                Operator: "cast" or "int_convert" or "uint_convert" or "truncate" or "zero_extend" or "sign_extend"
            } converted && IsLosslessConversion(converted))
        {
            current = IntegerWidthMasks.PeelWidening(converted.Operand);
        }

        return current;
    }

    private static bool IsLosslessConversion(SemanticExpression.Unary unary)
    {
        if (unary.Operand.Type is not TypeConstraint.Integer { Width: > 0 and var srcWidth, IsCharacter: false } srcInt
            || unary.Type is not TypeConstraint.Integer { Width: > 0 and var dstWidth, IsCharacter: false } dstInt)
        {
            return false;
        }

        if (dstWidth < srcWidth)
        {
            return false;
        }

        if (unary.Operator == "zero_extend" && srcInt.Signedness != Signedness.Unsigned)
        {
            return false;
        }

        if (unary.Operator == "sign_extend" && srcInt.Signedness == Signedness.Unsigned)
        {
            return false;
        }

        return dstWidth > srcWidth || dstInt.Signedness == srcInt.Signedness;
    }

    private StructuredStatement RewriteNested(StructuredStatement statement, bool tail) =>
        statement switch
        {
            StructuredStatement.Block nested => RewriteBlock(nested, tail),
            StructuredStatement.If conditional => conditional with
            {
                Then = RewriteBlock(conditional.Then, tail),
                Else = conditional.Else is { } otherwise ? RewriteBlock(otherwise, tail) : null
            },
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body, false) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body, false) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body, false) },
            StructuredStatement.ForEach loop => loop with { Body = RewriteBlock(loop.Body, false) },
            StructuredStatement.Using resource => resource with { Body = RewriteBlock(resource.Body, false) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = RewriteBlock(item.Body, tail) })],
                Default = RewriteBlock(selection.Default, tail)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, false),
                Handler = RewriteBlock(guarded.Handler, false),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with { Body = RewriteBlock(clause.Body, false) })],
                Finally = guarded.Finally is { } finallyBlock ? RewriteBlock(finallyBlock, false) : null
            },
            _ => statement
        };

    private sealed class Tree(SemanticExpression selector, bool fallsOff)
    {
        public SemanticExpression Selector { get; } = selector;

        public bool FallsOff { get; } = fallsOff;

        public bool? Unsigned { get; set; }

        public bool SawRelation { get; set; }

        public SemanticExpression? LabelTemplate { get; set; }

        public List<(Values Values, ImmutableArray<StructuredStatement> Body)> Leaves { get; } = [];

        /// <summary>就地：叶子落出去走到 switch 之后的语句，<c>return;</c> 不是落出。</summary>
        public bool InPlace { get; init; }

        /// <summary>偏移临时量：局部 → 比选择子大多少。</summary>
        public Dictionary<int, long> Offsets { get; } = [];

        /// <summary>判定用掉的偏移临时量出现次数。</summary>
        public Dictionary<int, int> Consumed { get; } = [];

        /// <summary>已经查过范围的偏移：位测试的移位数要先落在范围里才有意义。</summary>
        public HashSet<long> RangeChecked { get; } = [];
    }

    private static StructuredStatement.Switch? TryCollapse(ImmutableArray<StructuredStatement> statements, int index, bool fallsOff)
    {
        if (statements[index] is not StructuredStatement.If { Condition: var condition } first
            || SelectorOf(condition) is not { } selector)
        {
            return null;
        }

        var tree = new Tree(selector, fallsOff);
        if (!Interpret(tree, statements, index, Values.All, depth: 0) || !tree.SawRelation || tree.LabelTemplate is null)
        {
            return null;
        }

        return Assemble(tree, first.Evidence, MinimumCases);
    }

    private const int MinimumCases = 2;

    /// <summary>叶子按体分组，有限值集合成 case，至多一个无限值集合成 default。</summary>
    private static StructuredStatement.Switch? Assemble(Tree tree, Khymics.Decompiler.Evidence.EvidenceSet evidence, int minimumCases)
    {
        var groups = new List<(Values Values, ImmutableArray<StructuredStatement> Body)>();
        foreach (var (values, body) in tree.Leaves)
        {
            var at = groups.FindIndex(group => SameBody(group.Body, body));
            if (at < 0)
            {
                groups.Add((values, body));
            }
            else
            {
                groups[at] = (groups[at].Values.Union(values), groups[at].Body);
            }
        }

        var cases = new List<(long First, StructuredStatement.SwitchCase Case)>();
        StructuredStatement.Block? fallback = null;
        var labels = 0;
        foreach (var (values, body) in groups)
        {
            if (values.Enumerate(MaximumLabelsPerCase) is not { } finite)
            {
                if (fallback is not null)
                {
                    return null;
                }

                fallback = Terminate(body, evidence);
                continue;
            }

            labels += finite.Count;
            if (labels > MaximumLabels)
            {
                return null;
            }

            cases.Add((finite[0], new StructuredStatement.SwitchCase(
                [.. finite.Select(value => (SemanticExpression)new SemanticExpression.Constant(value, tree.LabelTemplate.Type, evidence))],
                Terminate(body, evidence),
                evidence)));
        }

        return cases.Count < minimumCases
            ? null
            : new StructuredStatement.Switch(
                tree.Selector,
                [.. cases.OrderBy(item => item.First).Select(item => item.Case)],
                fallback is { } otherwise && !(tree.InPlace ? IsOnlyBreak(otherwise) : IsBareFallOff(otherwise)) ? otherwise : StructuredStatementFactory.Block([]),
                evidence);
    }

    /// <summary>
    /// 从 <paramref name="start"/> 起的语句段在值集合 <paramref name="domain"/> 上的判定树：判定节点往下劈，其余就是叶子。
    /// 不是完整判定树（条件不是选择子比较、叶子不自终结、叶子里有会改去处的 break）时返回 false。
    /// </summary>
    private static bool Interpret(Tree tree, ImmutableArray<StructuredStatement> statements, int start, Values domain, int depth)
    {
        if (domain.IsEmpty)
        {
            return true;
        }

        if (depth > 32)
        {
            return false;
        }

        while (start < statements.Length && StructuredContinuation.IsInvisible(statements[start]))
        {
            start++;
        }

        var rest = statements[(start + (start < statements.Length ? 1 : 0))..];
        switch (start < statements.Length ? statements[start] : null)
        {
            case StructuredStatement.If conditional when Predicate(tree, conditional.Condition, domain) is { } holds:
            {
                if (StructuredLabels.ContainsLabel(conditional))
                {
                    return false;
                }

                foreach (var read in SemanticExpressionWalk.All(conditional.Condition).OfType<SemanticExpression.Local>().Where(local => tree.Offsets.ContainsKey(local.Id)))
                {
                    tree.Consumed[read.Id] = tree.Consumed.GetValueOrDefault(read.Id) + 1;
                }

                var thenFlows = !Transfers(conditional.Then.Statements);
                var elseFlows = conditional.Else is not { } elseBlock || !Transfers(elseBlock.Statements);
                if (thenFlows && elseFlows && (Size(rest) > MaximumSharedTail || rest.Any(StructuredLabels.ContainsLabel)))
                {
                    return false;
                }

                var thenOk = Interpret(tree, thenFlows ? Concat(conditional.Then.Statements, rest) : conditional.Then.Statements, 0, domain.Intersect(holds), depth + 1);
                var elseOk = thenOk && Interpret(tree, elseFlows ? Concat(conditional.Else?.Statements ?? [], rest) : conditional.Else!.Statements, 0, domain.Except(holds), depth + 1);
                return elseOk;
            }

            case StructuredStatement.Switch selection
                when SameSelector(selection.Selector, tree.Selector)
                    && selection.Cases.All(item => !item.IncludesDefault):
            {
                if (StructuredLabels.ContainsLabel(selection))
                {
                    return false;
                }

                if (selection.Cases.Select(item => item.Body).Append(selection.Default).Count(body => !Transfers(body.Statements) || EndsWithBreak(body.Statements)) > 1
                    && (Size(rest) > MaximumSharedTail || rest.Any(StructuredLabels.ContainsLabel)))
                {
                    return false;
                }

                var covered = Values.None;
                foreach (var item in selection.Cases)
                {
                    var values = Values.None;
                    foreach (var match in item.Matches)
                    {
                        if (!TryConstant(match, out var label))
                        {
                            return false;
                        }

                        tree.LabelTemplate ??= match;
                        values = values.Union(Values.Single(label));
                    }

                    if (CaseFlow(item.Body, rest) is not { } flow
                        || !Interpret(tree, flow, 0, domain.Intersect(values).Except(covered), depth + 1))
                    {
                        return false;
                    }

                    covered = covered.Union(values);
                }

                return CaseFlow(selection.Default, rest) is { } otherwise
                    && Interpret(tree, otherwise, 0, domain.Except(covered), depth + 1);
            }

            // `t = x - C`，下一句的判定读它：不是叶子，判定收走之后它也没了。
            case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local temporary, Value: var offsetValue } }
                when tree.InPlace
                    && OffsetFromSelector(tree, offsetValue) is { } offset and not 0
                    && rest.FirstOrDefault(item => !StructuredContinuation.IsInvisible(item)) is StructuredStatement.If:
                tree.Offsets[temporary.Id] = offset;
                tree.Consumed[temporary.Id] = tree.Consumed.GetValueOrDefault(temporary.Id) + 1;
                return Interpret(tree, rest, 0, domain, depth + 1);

            default:
            {
                var leaf = Leaf(statements[start..], tree.FallsOff, tree.InPlace);
                if (leaf is null || BreaksOut(leaf))
                {
                    return false;
                }

                tree.Leaves.Add((domain, leaf.Value));
                return true;
            }
        }
    }

    /// <summary>条件是选择子与整数常量的比较（及其 &amp;&amp; / || / !）时，返回条件成立的值集合；第一次见到时定下选择子的有无符号。</summary>
    private static Values? Predicate(Tree tree, SemanticExpression condition, Values domain)
    {
        switch (condition)
        {
            case SemanticExpression.Unary { Operator: "!" } negation:
                return Predicate(tree, negation.Operand, domain) is { } inner ? Values.All.Except(inner) : null;
            case SemanticExpression.Binary { Operator: "&&" } andExpr:
            {
                if (Predicate(tree, andExpr.Left, domain) is not { } leftHolds)
                {
                    return null;
                }

                return Predicate(tree, andExpr.Right, domain.Intersect(leftHolds)) is { } rightHolds
                    ? leftHolds.Intersect(rightHolds)
                    : null;
            }
            case SemanticExpression.Binary { Operator: "||" } orExpr:
            {
                if (Predicate(tree, orExpr.Left, domain) is not { } leftHolds)
                {
                    return null;
                }

                return Predicate(tree, orExpr.Right, domain.Except(leftHolds)) is { } rightHolds
                    ? leftHolds.Union(rightHolds)
                    : null;
            }
            case SemanticExpression.Binary binary:
            {
                var (operand, constant, flipped) = TryConstant(binary.Right, out var right)
                    ? (binary.Left, right, false)
                    : TryConstant(binary.Left, out var left) ? (binary.Right, left, true) : (null!, 0L, false);
                if (operand is not null && tree.InPlace && OffsetPredicate(tree, binary.Operator, operand, constant, flipped, domain) is { } offsetHolds)
                {
                    return offsetHolds;
                }

                if (operand is null || !SameSelector(operand, tree.Selector))
                {
                    return null;
                }

                var (unsigned, sawRelation, labelTemplate) = (tree.Unsigned, tree.SawRelation, tree.LabelTemplate);
                var holds = SelectorTests.Comparison(binary.Operator, constant, flipped, flipped ? binary.Left : binary.Right, ref unsigned, ref sawRelation, ref labelTemplate);
                (tree.Unsigned, tree.SawRelation, tree.LabelTemplate) = (unsigned, sawRelation, labelTemplate);
                return holds;
            }

            default:
                return null;
        }
    }

    /// <summary>
    /// LLVM 把几个相邻的 case 降成的两步：范围 <c>(uint)(x - C) &gt; K</c> 和位测试 <c>(1L &lt;&lt; (x - C) &amp; M) != 0</c>。
    /// 位测试只有在当前到达值域 <paramref name="domain"/> 已严格证明落在不发生模回绕的移位区间 <c>[0, bitWidth - 1]</c> 内时才认。
    /// </summary>
    private static Values? OffsetPredicate(Tree tree, string op, SemanticExpression operand, long constant, bool flipped, Values domain)
    {
        var relation = op.EndsWith('u') ? op[..^1] : op;
        if (relation is "<" or "<=" or ">" or ">="
            && (op.EndsWith('u') || operand.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned })
            && constant >= 0
            && OffsetFromSelector(tree, operand) is { } offset and not 0)
        {
            // 仅当操作数没有截断宽选择子（如 (uint)(longExpr - C) 丢失高 32 位）且上界不溢出才可折叠范围测试。
            if (operand.Type is TypeConstraint.Integer { Width: 32 }
                && tree.Selector.Type is TypeConstraint.Integer { Width: 64 })
            {
                return null;
            }

            var effective = flipped ? Flip(relation) : relation;
            var upper = effective is "<" or ">=" ? constant - 1 : constant;
            if (upper < 0)
            {
                return null;
            }

            long low;
            long high;
            try
            {
                low = checked(-offset);
                high = checked(upper - offset);
            }
            catch (OverflowException)
            {
                return null;
            }

            var inside = Values.All.Intersect(Values.Relation(">=", low)).Intersect(Values.Relation("<=", high));
            tree.SawRelation = true;
            return effective is "<" or "<=" ? inside : Values.All.Except(inside);
        }

        if (relation is "==" or "!="
            && constant == 0
            && operand is SemanticExpression.Binary { Operator: "&" } tested
            && (TryConstant(tested.Right, out var mask) ? tested.Left : TryConstant(tested.Left, out mask) ? tested.Right : null) is SemanticExpression.Binary { Operator: "<<" } bit
            && TryConstant(bit.Left, out var one)
            && one == 1
            && OffsetFromSelector(tree, bit.Right) is { } shifted and not 0)
        {
            var bitWidth = bit.Type is TypeConstraint.Integer { Width: 32 } ? 32 : 64;
            long validLow;
            long validHigh;
            try
            {
                validLow = checked(-shifted);
                validHigh = checked(bitWidth - 1 - shifted);
            }
            catch (OverflowException)
            {
                return null;
            }

            var validRange = Values.All
                .Intersect(Values.Relation(">=", validLow))
                .Intersect(Values.Relation("<=", validHigh));
            if (!domain.Except(validRange).IsEmpty)
            {
                return null;
            }

            var set = Values.None;
            for (var index = 0; index < bitWidth; index++)
            {
                if ((unchecked((ulong)mask) >> index & 1) != 0)
                {
                    set = set.Union(Values.Single(index - shifted));
                }
            }

            tree.SawRelation = true;
            return relation == "!=" ? set : Values.All.Except(set);
        }

        return null;
    }

    private static string Flip(string relation) => SelectorTests.Flip(relation);

    /// <summary>条件里第一个和整数常量比较的那一侧：判定树的选择子（局部、形参或字段，宽度转换剥掉）。</summary>
    private static SemanticExpression? SelectorOf(SemanticExpression condition) =>
        condition switch
        {
            SemanticExpression.Unary { Operator: "!" } negation => SelectorOf(negation.Operand),
            SemanticExpression.Binary { Operator: "&&" or "||" } logical => SelectorOf(logical.Left),
            SemanticExpression.Binary binary when TryConstant(binary.Right, out _) && IsSelector(binary.Left) => binary.Left,
            SemanticExpression.Binary binary when TryConstant(binary.Left, out _) && IsSelector(binary.Right) => binary.Right,
            _ => null
        };

    private static bool IsSelector(SemanticExpression expression) => SelectorTests.IsSelector(expression);

    private static SemanticExpression Peel(SemanticExpression expression) => SelectorTests.Peel(expression);

    private static bool SameSelector(SemanticExpression left, SemanticExpression right) => SelectorTests.SameSelector(left, right);

    private static bool TryConstant(SemanticExpression expression, out long value) => SelectorTests.TryConstant(expression, out value);

    /// <summary>
    /// case 体接着走的语句段：体末的 break（跳出这张 switch）去掉、接上 switch 之后的语句；体里别处还有跳出这张 switch 的 break 时放弃。
    /// </summary>
    private static ImmutableArray<StructuredStatement>? CaseFlow(StructuredStatement.Block body, ImmutableArray<StructuredStatement> rest)
    {
        var statements = body.Statements;
        var last = StructuredContinuation.PreviousVisible(statements, statements.Length);
        var exits = last >= 0 && statements[last] is StructuredStatement.Break;
        var head = exits ? statements[..last] : statements;
        if (BreaksOut(head))
        {
            return null;
        }

        return exits || last < 0 || !StructuredContinuation.AlwaysTransfers(statements[last])
            ? Concat(head, rest)
            : head;
    }

    private static ImmutableArray<StructuredStatement> Concat(ImmutableArray<StructuredStatement> left, ImmutableArray<StructuredStatement> right) =>
        left.IsDefaultOrEmpty ? right : right.IsDefaultOrEmpty ? left : left.AddRange(right);

    private static bool Transfers(ImmutableArray<StructuredStatement> statements) =>
        StructuredContinuation.EndsWithTransfer(StructuredStatementFactory.Block(statements)) && !EndsWithBreak(statements);

    private static bool EndsWithBreak(ImmutableArray<StructuredStatement> statements) =>
        StructuredContinuation.PreviousVisible(statements, statements.Length) is var last and >= 0 && statements[last] is StructuredStatement.Break;

    /// <summary>
    /// 节点之后的续流会抄进每片落进它的叶子（收成 case 后各写一份）：两条以上的路都流进续流时，只接不超过三句的短尾巴
    /// （汇合后的 <c>alignRTL = num;</c>），长的不收，免得把共享代码抄成几份。提前返回写法里「否则」就是续流本身，不算抄。
    /// </summary>
    private const int MaximumSharedTail = 3;

    private static int Size(IEnumerable<StructuredStatement> statements) =>
        statements.Sum(SizeOfStatement);

    private static int SizeOfStatement(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block => Size(block.Statements),
            StructuredStatement.Label => 0,
            _ when StructuredContinuation.IsInvisible(statement) => 0,
            _ => 1 + StructuredBlocks.Children(statement).Sum(child => Size(child.Statements))
        };

    /// <summary>
    /// 叶子：截到第一句一定转移走的语句为止（之后的到不了）。没有这样的语句时整段落出——只在 void 方法的顶层末尾成立；
    /// 那里末尾的 <c>return;</c> 与落出是一回事，去掉它，体相同的叶子才认得出是同一组。不自终结或含标签时返回 null。
    /// </summary>
    private static ImmutableArray<StructuredStatement>? Leaf(ImmutableArray<StructuredStatement> statements, bool fallsOff, bool inPlace)
    {
        for (var index = 0; index < statements.Length; index++)
        {
            if (StructuredLabels.ContainsLabel(statements[index]))
            {
                return null;
            }

            if (!StructuredContinuation.AlwaysTransfers(statements[index]))
            {
                continue;
            }

            if (statements[index] is StructuredStatement.Break)
            {
                return null;
            }

            // 终结语句之后若仍有标签（外层 goto 的落点），绝不能截断丢弃！
            for (var tail = index + 1; tail < statements.Length; tail++)
            {
                if (StructuredLabels.ContainsLabel(statements[tail]))
                {
                    return null;
                }
            }

            return fallsOff && statements[index] is StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: null } }
                ? statements[..index]
                : statements[..(index + 1)];
        }

        return fallsOff || inPlace ? statements : null;
    }

    /// <summary>不在内层循环 / switch 里的 break：它跳出的是包着这棵树的循环，收进 switch 以后就成了跳出 switch。</summary>
    private static bool BreaksOut(IEnumerable<StructuredStatement> statements) =>
        FreeJumps.Of(statements).Break;

    /// <summary>case 体收尾：自己转移走的照旧；落出方法末尾的补 break（switch 之后就是方法末尾）。</summary>
    private static StructuredStatement.Block Terminate(ImmutableArray<StructuredStatement> body, Khymics.Decompiler.Evidence.EvidenceSet evidence)
    {
        var last = StructuredContinuation.PreviousVisible(body, body.Length);
        return last >= 0 && StructuredContinuation.AlwaysTransfers(body[last])
            ? StructuredStatementFactory.Block(body)
            : StructuredStatementFactory.Block(body.Add(new StructuredStatement.Break(evidence)));
    }

    private static bool IsOnlyBreak(StructuredStatement.Block block) =>
        block.Statements.All(statement => statement is StructuredStatement.Break || StructuredContinuation.IsInvisible(statement));

    private static bool IsBareFallOff(StructuredStatement.Block block) =>
        block.Statements.All(statement => statement is StructuredStatement.Break || StructuredContinuation.IsInvisible(statement))
        || block.Statements.Where(statement => !StructuredContinuation.IsInvisible(statement)).ToArray()
            is [StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: null } }];

    private static bool SameBody(ImmutableArray<StructuredStatement> left, ImmutableArray<StructuredStatement> right) =>
        StructuredEquality.SameStatement(StructuredStatementFactory.Block(left), StructuredStatementFactory.Block(right));
}
