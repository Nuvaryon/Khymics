using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// Roslyn 的字符串 switch 收回 <c>switch (s) { case "x": … }</c>。
///
/// case 多时 Roslyn 先算 <c>&lt;PrivateImplementationDetails&gt;.ComputeStringHash(s)</c>（FNV-1a），按哈希二分 / 跳转，
/// 每片叶子再用 <c>s == "x"</c> 确认；clang 再把它编成比较树。结构化出来是几十行嵌套的
/// <c>if (h &gt; K) … if (h != K || !(s == "x")) 默认; 体</c>。
///
/// 判定靠模拟执行，不靠形状：对树里出现过的每个字面量 L，取 h = FNV-1a(L)、s = L 走一遍决策节点（只读 h 与 s 的 if / switch），
/// 走到的语句就是 L 的 case 体，而且途中必须真的确认过 <c>s == L</c>；再对比较常数切出的每段哈希各取代表值、
/// 令 s 不等于任何字面量走一遍，走到的必须都是同一个默认体（s 为 null 时哈希是 0，也在代表值里）。
/// 体落出树的补 <c>break;</c>；体相同的字面量合成一个 case 的多个标签。h 只能在树里被读，s 在树里不能被写。
/// 只用 Roslyn 的代码生成约定（那个哈希函数和 op_Equality 确认），不绑游戏、类型名或 Unity 版本。
/// </summary>
public sealed class StructuredStringSwitchPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body, new Dictionary<int, int>());
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block, IReadOnlyDictionary<int, int> outsideCounts)
    {
        var items = new List<StructuredStatement>(block.Statements.Length);
        var changed = false;
        var childTotal = new Dictionary<int, int>(outsideCounts);
        foreach (var statement in block.Statements)
        {
            foreach (var (id, count) in StructuredExpressionWalk.CountLocals(statement))
            {
                childTotal[id] = childTotal.GetValueOrDefault(id) + count;
            }
        }

        for (var i = 0; i < block.Statements.Length; i++)
        {
            var original = block.Statements[i];
            var origCounts = StructuredExpressionWalk.CountLocals(original);
            var childOutside = new Dictionary<int, int>(childTotal);
            foreach (var (id, count) in origCounts)
            {
                var remaining = childOutside.GetValueOrDefault(id) - count;
                if (remaining > 0)
                {
                    childOutside[id] = remaining;
                }
                else
                {
                    childOutside.Remove(id);
                }
            }

            var rewrittenChild = RewriteNested(original, childOutside);
            if (!ReferenceEquals(rewrittenChild, original))
            {
                changed = true;
            }

            items.Add(rewrittenChild);
            childTotal = new Dictionary<int, int>(childOutside);
            foreach (var (id, count) in StructuredExpressionWalk.CountLocals(rewrittenChild))
            {
                childTotal[id] = childTotal.GetValueOrDefault(id) + count;
            }
        }

        Dictionary<int, int> ComputeCounts()
        {
            var merged = new Dictionary<int, int>(outsideCounts);
            foreach (var item in items)
            {
                foreach (var (id, count) in StructuredExpressionWalk.CountLocals(item))
                {
                    merged[id] = merged.GetValueOrDefault(id) + count;
                }
            }

            return merged;
        }

        var counts = ComputeCounts();
        for (var index = 0; index < items.Count; index++)
        {
            // 选择子直接是哈希调用（跳转表，或比较树收成的 switch）：switch (ComputeStringHash(s)) { … }
            // 后面的语句是落出 switch 的那条路接着走的（没有一个哈希对上时的默认）；它们留在原处，不并进哪一段。
            if (items[index] is StructuredStatement.Switch { Selector: var selector } direct
                && HashedSubject(selector) is { } directSubject
                && TryBuild([direct], items.Skip(index + 1).ToList(), absorbTail: false, new Decider(null, directSubject, new HashSet<int>()), counts, out var built, out _))
            {
                items[index] = built;
                changed = true;
                counts = ComputeCounts();
                continue;
            }

            if (items[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local hash, Value: var value }
                }
                || HashedSubject(value) is not { } subject)
            {
                continue;
            }

            // 中间只许有声明占位（`text = Uninitialized()` / `text = Default()`）。
            var tree = index + 1;
            while (tree < items.Count && IsPlaceholder(items[tree]))
            {
                tree++;
            }

            if (tree >= items.Count)
            {
                continue;
            }

            // 共用一个体的几个 case 被 clang 跨跳合并时，字面量先按哈希选进一个局部，之后统一 `s == x8` 确认：
            // 只被赋字符串常量（或占位）、只在确认里读、别处不出现的局部当作分发用的字面量。
            var rest = items.Skip(index + 1).ToList();
            var literals = DispatchLiterals(rest, subject, counts);
            var decider = new Decider(hash.Id, subject, literals);
            // 分发一直延伸到最后一个含决策节点的语句；之后是公共尾巴。
            var end = tree;
            for (var at = tree; at < items.Count; at++)
            {
                if (HasDecision(items[at], decider))
                {
                    end = at;
                }
            }

            var region = items.Skip(tree).Take(end - tree + 1).ToList();
            var tail = items.Skip(end + 1).ToList();
            // 哈希与分发树之间的声明占位（`x20 = Default()`）只是声明：那里的出现不算分发树外的读写。
            var outside = new Dictionary<int, int>(counts);
            foreach (var placeholder in items.Skip(index + 1).Take(tree - index - 1))
            {
                foreach (var node in StructuredExpressionWalk.All(placeholder))
                {
                    if (node is SemanticExpression.Local local && outside.TryGetValue(local.Id, out var seen))
                    {
                        outside[local.Id] = seen - 1;
                    }
                }
            }

            if (counts.GetValueOrDefault(hash.Id) != 1 + region.Sum(statement => Occurrences(statement, hash.Id))
                || !TryBuild(region, tail, absorbTail: true, decider, outside, out var rewritten, out var absorbedTail))
            {
                continue;
            }

            // 哈希与分发字面量局部的定义随后都删掉：建好的 switch 与留在后面的尾巴里不能再读它们
            // （没展开的选择——臂里有调用——条件里的 `s == x8` 就是这种读）。
            var dropped = new HashSet<int>(literals) { hash.Id };
            IEnumerable<StructuredStatement> kept = absorbedTail ? [rewritten] : [rewritten, .. tail];
            if (kept.SelectMany(StructuredExpressionWalk.All).Any(node => node is SemanticExpression.Local { Id: var id } && dropped.Contains(id)))
            {
                continue;
            }

            items.RemoveRange(tree, (absorbedTail ? items.Count : end + 1) - tree);
            items.Insert(tree, rewritten);
            // 哈希定义与分发局部的占位一起删（它们只为分发服务）。
            items.RemoveAt(index);
            items.RemoveAll(statement => IsPlaceholder(statement)
                && statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target } }
                && literals.Contains(target.Id));
            changed = true;
            counts = ComputeCounts();
        }

        return changed ? StructuredStatementFactory.Block(items) : block;
    }

    private static StructuredStatement RewriteNested(StructuredStatement statement, IReadOnlyDictionary<int, int> outsideCounts) =>
        StructuredRewrite.MapBlocks(statement, inner => RewriteBlock(inner, outsideCounts));

    /// <summary><c>&lt;PrivateImplementationDetails&gt;.ComputeStringHash(s)</c> 的 s（局部或形参），否则为空。</summary>
    private static SemanticExpression? HashedSubject(SemanticExpression expression) =>
        expression is SemanticExpression.Call
        {
            DisplayName: "ComputeStringHash",
            Receiver: null,
            Arguments: [SemanticExpression.Local or SemanticExpression.Parameter],
            Method.DeclaringType.Name: var owner
        } call
        && owner.Contains("PrivateImplementationDetails", StringComparison.Ordinal)
            ? call.Arguments[0]
            : null;

    private static bool IsPlaceholder(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Target: SemanticExpression.Local,
                Value: SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default", Arguments.IsEmpty: true }
            }
        };

    private static int Occurrences(StructuredStatement statement, int localId) =>
        StructuredExpressionWalk.All(statement).Count(expression => expression is SemanticExpression.Local local && local.Id == localId);

    /// <summary>
    /// 决策节点里的原子：读哈希局部（或哈希调用本身）的无符号比较，和 s 与字符串常量的相等。
    /// <paramref name="HashLocal"/> 为空时哈希就是选择子里的那次调用。
    /// </summary>
    private sealed record Decider(int? HashLocal, SemanticExpression Subject, IReadOnlySet<int> Literals)
    {
        public bool IsHash(SemanticExpression expression) =>
            HashLocal is { } id
                ? expression is SemanticExpression.Local local && local.Id == id
                : HashedSubject(expression) is { } subject && SameSubject(subject, Subject);

        public bool SameSubject(SemanticExpression left, SemanticExpression right) =>
            (left, right) switch
            {
                (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
                (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
                _ => false
            };
    }

    /// <summary>一次模拟的输入：哈希值，和 s 等于哪个字面量（为空表示一个也不等）。</summary>
    private readonly record struct Input(uint Hash, string? Literal);

    /// <summary>一次模拟走到的叶子：执行到的非决策语句、是否落出树、途中是否确认过 <c>s == 字面量</c>。</summary>
    private sealed class Run
    {
        public List<StructuredStatement> Body { get; } = [];

        public bool Exited { get; set; }

        public bool Confirmed { get; set; }

        public bool Failed { get; set; }

        /// <summary>刚执行了一句离开哈希 switch 的 break（之后接着执行那个 switch 后面的语句）。</summary>
        public bool LeftSwitch { get; set; }

        /// <summary>分发字面量局部此刻的值。</summary>
        public Dictionary<int, string> Literals { get; } = [];
    }

    /// <param name="tail">分发树后面的语句：落出树的那条路接着执行它们。</param>
    /// <param name="absorbTail">尾巴只有一段会走到时并进那一段（否则留在 switch 后面）。</param>
    private static bool TryBuild(
        List<StructuredStatement> region,
        List<StructuredStatement> tail,
        bool absorbTail,
        Decider decider,
        IReadOnlyDictionary<int, int> counts,
        out StructuredStatement result,
        out bool absorbedTail)
    {
        result = region[0];
        absorbedTail = false;
        var tree = StructuredStatementFactory.Block(region.Select(statement => ExpandSelects(statement, decider)));
        var literals = new Dictionary<string, SemanticExpression.Constant>(StringComparer.Ordinal);
        var constants = new HashSet<uint>();
        if (!CollectAtoms(tree, decider, literals, constants) || literals.Count < 2 || WritesSubject(tree, decider.Subject))
        {
            return false;
        }

        // 每个字面量：哈希取它的 FNV-1a，s 等于它。
        var cases = new List<(string Literal, Run Run)>();
        foreach (var literal in literals.Keys)
        {
            var run = Prune(Simulate(tree, decider, new Input(Fnv(literal), literal)), tree, counts);
            if (run.Failed || !run.Confirmed)
            {
                return false;
            }

            cases.Add((literal, run));
        }

        // 默认：每段哈希的代表值、s 不等于任何字面量，必须都走到同一处。
        Run? fallback = null;
        foreach (var hash in Representatives(constants))
        {
            var run = Prune(Simulate(tree, decider, new Input(hash, null)), tree, counts);
            if (run.Failed)
            {
                return false;
            }

            if (fallback is null)
            {
                fallback = run;
            }
            else if (!SameLeaf(fallback, run, tail))
            {
                return false;
            }
        }

        // 叶子里跳出外层循环的 break 换进 switch 之后会变成跳出 switch：有就不改。
        if (fallback is null || cases.Select(item => item.Run).Append(fallback).Any(run => run.Body.Any(HasFreeBreak)))
        {
            return false;
        }

        var sections = new List<(List<string> Labels, Run Run)>();
        foreach (var (literal, run) in cases)
        {
            if (sections.FirstOrDefault(section => SameLeaf(section.Run, run, tail)) is { Labels: { } labels })
            {
                labels.Add(literal);
            }
            else
            {
                sections.Add(([literal], run));
            }
        }

        // 分发之后的公共尾巴只有一段会走到（别的段与默认都已离开）：并进那一段，不必留在 switch 后面、也不抄。
        var falling = sections.Where(section => !section.Run.Exited).ToList();
        if (absorbTail && tail.Count > 0 && fallback.Exited && falling.Count == 1 && !tail.Any(HasFreeBreak))
        {
            falling[0].Run.Body.AddRange(tail);
            falling[0].Run.Exited = StructuredContinuation.EndsWithTransfer(StructuredStatementFactory.Block(tail));
            absorbedTail = true;
        }

        var evidence = region[0].Evidence;
        result = new StructuredStatement.Switch(
            decider.Subject,
            [.. sections.Select(section => new StructuredStatement.SwitchCase(
                [.. section.Labels.Select(label => (SemanticExpression)literals[label])],
                Section(section.Run, evidence),
                evidence))],
            fallback.Body.Count == 0 && !fallback.Exited ? StructuredStatementFactory.Block([]) : Section(fallback, evidence),
            evidence);
        return true;
    }

    /// <summary>
    /// 叶子里按 <c>s == L</c> 选值的一句（UniverseDialog：<c>case H: return (name == "Sports Car") ? "car.sports_car" : null;</c>，
    /// MenuSettings：<c>num = (code == "zh-TW") ? 11 : 0;</c>）展开成 <c>if (s == L) { …a… } else { …b… }</c>：clang 把「确认之后进 case 体、
    /// 否则落到默认」合成了一次 csel。两臂是寄存器里已经算好的值（没有调用），只求值一臂不改行为；展开后模拟照常按决策节点走。
    /// 只在分发树的副本上展开，建不成 switch 时原树不动。
    /// </summary>
    private static StructuredStatement ExpandSelects(StructuredStatement statement, Decider decider)
    {
        switch (statement)
        {
            case StructuredStatement.Block block:
                return StructuredStatementFactory.Block(block.Statements.Select(child => ExpandSelects(child, decider)));
            case StructuredStatement.If conditional:
                return conditional with
                {
                    Then = (StructuredStatement.Block)ExpandSelects(conditional.Then, decider),
                    Else = conditional.Else is { } otherwise ? (StructuredStatement.Block)ExpandSelects(otherwise, decider) : null
                };
            case StructuredStatement.Switch selection:
                return selection with
                {
                    Cases = [.. selection.Cases.Select(item => item with { Body = (StructuredStatement.Block)ExpandSelects(item.Body, decider) })],
                    Default = (StructuredStatement.Block)ExpandSelects(selection.Default, decider)
                };
            case StructuredStatement.Semantic semantic:
            {
                var selects = SemanticExpressionWalk.All(semantic.Statement)
                    .OfType<SemanticExpression.RuntimeIntrinsic>()
                    .Where(node => node is { Name: "ssa.select", Arguments.Length: 3 })
                    .ToList();
                // 确认的结果直接当值（`cset`：MenuSettings 的 `num = (code == "fr")`，case 值恰是 1、默认是 0）：同样展开，两臂各是 1 / 0。
                // 常数按写进去的位置定型：赋值按目标的类型（int 局部写 1 不写 true），return 按比较本身的类型（发射时按方法的返回类型落成 true / 1）。
                if (selects.Count == 0 && ConfirmationValue(semantic.Statement, decider) is { Compare: var compare, Type: var type })
                {
                    StructuredStatement.Block Flag(long value)
                    {
                        var constant = new SemanticExpression.Constant(value, type, compare.Evidence);
                        return StructuredStatementFactory.Block([semantic with
                        {
                            Statement = semantic.Statement switch
                            {
                                SemanticStatement.Assign assign => assign with { Value = constant },
                                SemanticStatement.Return returned => returned with { Value = constant },
                                var other => other
                            }
                        }]);
                    }

                    return new StructuredStatement.If(compare, Flag(1), Flag(0), semantic.Evidence);
                }

                if (selects is not [var select]
                    || StringCompare(select.Arguments[0], decider) is null
                    || !IsPureArm(select.Arguments[1])
                    || !IsPureArm(select.Arguments[2]))
                {
                    return statement;
                }

                // 引用类型的选择里整数 0 那臂就是空引用（`csel x0, x20, xzr`），写成 null 才与默认那句 `return null` 对得上。
                StructuredStatement.Block Arm(SemanticExpression value) =>
                    StructuredStatementFactory.Block([semantic with
                    {
                        Statement = SemanticExpressionMap.Map(
                            semantic.Statement,
                            // 这一句里只有这一个选择；映射自底向上重建节点，按形状认它。
                            node => node is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments.Length: 3 }
                                ? select.Type is TypeConstraint.ManagedReference && value is SemanticExpression.Constant { Value: not (string or null) } zero
                                    && SemanticConstants.TryInt64(zero, out var bits) && bits == 0
                                        ? new SemanticExpression.Constant(null, select.Type, zero.Evidence)
                                        : value
                                : node)
                    }]);
                return new StructuredStatement.If(select.Arguments[0], Arm(select.Arguments[1]), Arm(select.Arguments[2]), semantic.Evidence);
            }
            default:
                return statement;
        }
    }

    /// <summary>整句的值就是对选择子的一次字符串确认：<c>x = (s == L)</c> / <c>return s == L</c>；带上展开后 1 / 0 该用的类型。</summary>
    private static (SemanticExpression Compare, TypeConstraint Type)? ConfirmationValue(SemanticStatement statement, Decider decider) =>
        statement switch
        {
            SemanticStatement.Assign { Value: var value } assign when StringCompare(value, decider) is not null => (value, assign.Target.Type),
            SemanticStatement.Return { Value: { } value } when StringCompare(value, decider) is not null => (value, value.Type),
            _ => null
        };

    /// <summary>选择的一臂：常量、局部、形参、无副作用字段读与非抛出运算（寄存器里已算好的值，没有调用）。</summary>
    private static bool IsPureArm(SemanticExpression value) =>
        SemanticExpressionWalk.All(value).All(node => node switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: -1 } } => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } } => true,
            SemanticExpression.Binary { Operator: not ("/" or "%" or "/u" or "%u" or "sdiv" or "udiv" or "srem" or "urem" or "div.un" or "rem.un") } => true,
            SemanticExpression.Unary
            {
                Operator: not ("++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec"
                    or "cast" or "checked_cast" or "unbox" or "unbox_any" or "box" or "*" or "deref" or "&" or "address_of" or "addressof" or "ref")
            } => true,
            _ => false
        });

    private static StructuredStatement.Block Section(Run run, EvidenceSet evidence) =>
        StructuredStatementFactory.Block(run.Exited ? run.Body : [.. run.Body, new StructuredStatement.Break(evidence)]);

    /// <summary>
    /// 两次模拟落到同样的叶子：执行到的语句逐句结构相同（尾巴复制给每片叶子各抄了一份 `return s`）、落出与否相同。
    /// 一条落出树、一条在树里就离开了的，把落出的那条接着走的尾巴算上再比：哈希 switch 里每个 case 确认不中时各抄了一份
    /// `return s`，一个哈希也没对上的那条路落出 switch 才走到原来那一句（g2 LocalizeSlingshotUpgradeName）。
    /// </summary>
    private static bool SameLeaf(Run left, Run right, List<StructuredStatement> tail) =>
        left.Exited == right.Exited
            ? SameStatements(left.Body, right.Body)
            : tail.FindIndex(StructuredContinuation.AlwaysTransfers) >= 0
                && SameStatements(Continued(left, tail), Continued(right, tail));

    private static bool SameStatements(List<StructuredStatement> left, List<StructuredStatement> right) =>
        left.Count == right.Count
        && left.Zip(right).All(pair => StructuralEquality.Equal(pair.First, pair.Second));

    /// <summary>
    /// 这条路到离开为止执行的语句：落出树的接着走尾巴，到第一句必然转移的为止。尾巴里没有转移时（接到树外面去了）什么也不接——
    /// 没有以转移收尾，和在树里就离开的那条怎么也对不上。
    /// </summary>
    private static List<StructuredStatement> Continued(Run run, List<StructuredStatement> tail)
    {
        if (run.Exited)
        {
            return run.Body;
        }

        var transfer = tail.FindIndex(StructuredContinuation.AlwaysTransfers);
        return transfer >= 0 ? [.. run.Body, .. tail.Take(transfer + 1)] : run.Body;
    }

    /// <summary>比较常数把 32 位哈希切成若干段：每个常数、它两侧各一个值，加上两端（0 也是 s 为 null 时的哈希）。</summary>
    private static IEnumerable<uint> Representatives(HashSet<uint> constants)
    {
        var values = new SortedSet<uint> { 0, uint.MaxValue };
        foreach (var constant in constants)
        {
            values.Add(constant);
            values.Add(unchecked(constant - 1));
            values.Add(unchecked(constant + 1));
        }

        return values;
    }

    /// <summary>Roslyn 的 ComputeStringHash：FNV-1a，逐个 UTF-16 码元。</summary>
    private static uint Fnv(string text)
    {
        var hash = 2166136261u;
        foreach (var unit in text)
        {
            hash = unchecked((unit ^ hash) * 16777619u);
        }

        return hash;
    }

    /// <summary>
    /// 走一遍树里的决策节点，收下所有原子：字符串字面量与哈希比较常数。决策节点里有别的条件（不只读 h / s）就不是这种树。
    /// 决策节点只看「条件全由原子组成」的 if 与选择子是哈希的 switch；别的语句当作叶子里的普通语句。
    /// </summary>
    private static bool CollectAtoms(
        StructuredStatement statement,
        Decider decider,
        Dictionary<string, SemanticExpression.Constant> literals,
        HashSet<uint> constants)
    {
        switch (statement)
        {
            case StructuredStatement.Block block:
                return block.Statements.All(child => CollectAtoms(child, decider, literals, constants));
            case StructuredStatement.If conditional when IsDecision(conditional.Condition, decider):
                Atoms(conditional.Condition, decider, literals, constants);
                return CollectAtoms(conditional.Then, decider, literals, constants)
                    && (conditional.Else is not { } otherwise || CollectAtoms(otherwise, decider, literals, constants));
            case StructuredStatement.Switch selection when decider.IsHash(selection.Selector):
                foreach (var item in selection.Cases)
                {
                    foreach (var match in item.Matches)
                    {
                        if (!TryHashConstant(match, out var value))
                        {
                            return false;
                        }

                        constants.Add(value);
                    }

                    if (!CollectAtoms(item.Body, decider, literals, constants))
                    {
                        return false;
                    }
                }

                return CollectAtoms(selection.Default, decider, literals, constants);
            default:
                if (DispatchAssignment(statement, decider) is { } assigned)
                {
                    if (assigned.Constant is { Value: string literal } constant)
                    {
                        literals.TryAdd(literal, constant);
                    }

                    return true;
                }

                // 叶子里的语句不能再读哈希（读了就说明它不只是分发用的）。
                return !StructuredExpressionWalk.All(statement).Any(decider.IsHash);
        }
    }

    /// <summary>给分发字面量局部赋值：<c>x8 = "zh-TW"</c>（Constant 为那个字面量）或占位（Constant 为空）。</summary>
    private static (int Local, SemanticExpression.Constant? Constant)? DispatchAssignment(StructuredStatement statement, Decider decider) =>
        statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } }
        && decider.Literals.Contains(target.Id)
            ? value switch
            {
                SemanticExpression.Constant { Value: string } constant => (target.Id, constant),
                SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default", Arguments.IsEmpty: true } => (target.Id, null),
                _ => null
            }
            : null;

    /// <summary>
    /// 分发字面量局部：在哈希之后的语句里只被赋字符串常量或占位、只作为确认 <c>s == x</c> 的一侧被读、整个体里别处不出现。
    /// </summary>
    private static HashSet<int> DispatchLiterals(List<StructuredStatement> statements, SemanticExpression subject, IReadOnlyDictionary<int, int> counts)
    {
        var assigned = new Dictionary<int, int>();
        var compared = new Dictionary<int, int>();
        var withLiteral = new HashSet<int>();
        void Visit(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } }
                    when value is SemanticExpression.Constant { Value: string }
                        or SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default", Arguments.IsEmpty: true }:
                    assigned[target.Id] = assigned.GetValueOrDefault(target.Id) + 1;
                    if (value is SemanticExpression.Constant)
                    {
                        withLiteral.Add(target.Id);
                    }

                    break;
                case StructuredStatement.Block block:
                    block.Statements.ToList().ForEach(Visit);
                    break;
                case StructuredStatement.If conditional:
                    foreach (var local in ComparedLocals(conditional.Condition, subject))
                    {
                        compared[local] = compared.GetValueOrDefault(local) + 1;
                    }

                    Visit(conditional.Then);
                    if (conditional.Else is { } otherwise)
                    {
                        Visit(otherwise);
                    }

                    break;
                case StructuredStatement.Switch selection:
                    selection.Cases.ToList().ForEach(item => Visit(item.Body));
                    Visit(selection.Default);
                    break;
                // 叶子里按 `s == x` 选值（clang 把确认与 case 体合成一次 csel）：选择条件里的确认也算；
                // 确认的结果直接当值（`n = (s == x8)` / `return s == x8`，cset）也算。
                case StructuredStatement.Semantic semantic:
                    foreach (var select in SemanticExpressionWalk.All(semantic.Statement).OfType<SemanticExpression.RuntimeIntrinsic>()
                        .Where(node => node is { Name: "ssa.select", Arguments.Length: 3 }))
                    {
                        foreach (var local in ComparedLocals(select.Arguments[0], subject))
                        {
                            compared[local] = compared.GetValueOrDefault(local) + 1;
                        }
                    }

                    if (semantic.Statement switch
                        {
                            SemanticStatement.Assign assign => assign.Value,
                            SemanticStatement.Return returned => returned.Value,
                            _ => null
                        } is { } whole)
                    {
                        foreach (var local in ComparedLocals(whole, subject))
                        {
                            compared[local] = compared.GetValueOrDefault(local) + 1;
                        }
                    }

                    break;
                default:
                    foreach (var child in StructuredBlocks.Children(statement))
                    {
                        Visit(child);
                    }

                    break;
            }
        }

        statements.ForEach(Visit);
        var occurrences = new Dictionary<int, int>();
        foreach (var expression in statements.SelectMany(StructuredExpressionWalk.All))
        {
            if (expression is SemanticExpression.Local local)
            {
                occurrences[local.Id] = occurrences.GetValueOrDefault(local.Id) + 1;
            }
        }

        return [.. withLiteral.Where(id =>
            compared.GetValueOrDefault(id) > 0
            && occurrences.GetValueOrDefault(id) == assigned.GetValueOrDefault(id) + compared.GetValueOrDefault(id)
            && counts.GetValueOrDefault(id) == occurrences.GetValueOrDefault(id))];
    }

    /// <summary>条件里以 <c>s == x</c> / <c>s != x</c> 形式出现、另一侧是局部的那些局部。</summary>
    private static IEnumerable<int> ComparedLocals(SemanticExpression condition, SemanticExpression subject)
    {
        switch (condition)
        {
            case SemanticExpression.Binary { Operator: "&&" or "||" } junction:
                return ComparedLocals(junction.Left, subject).Concat(ComparedLocals(junction.Right, subject));
            case SemanticExpression.Unary { Operator: "!" } negation:
                return ComparedLocals(negation.Operand, subject);
        }

        var probe = new Decider(null, subject, new HashSet<int>());
        var (left, right, _) = StringOperands(condition);
        var found = new List<int>();
        if (left is not null && right is not null)
        {
            if (probe.SameSubject(left, subject) && right is SemanticExpression.Local a)
            {
                found.Add(a.Id);
            }

            if (probe.SameSubject(right, subject) && left is SemanticExpression.Local b)
            {
                found.Add(b.Id);
            }
        }

        return found;
    }

    /// <summary>字符串相等比较的两个操作数与是否为相等（不是这种比较时两侧为空）。</summary>
    private static (SemanticExpression? Left, SemanticExpression? Right, bool Equal) StringOperands(SemanticExpression condition) =>
        condition switch
        {
            // 比较结果再和 0 比（bool 按整数落下来）：`op_Equality(s, "x") == 0` 就是不等。
            SemanticExpression.Binary { Operator: "==" or "!=", Left: var inner, Right: SemanticExpression.Constant zero } compare
                when IsFalse(zero) && StringOperands(inner) is { Left: not null } parsed =>
                (parsed.Left, parsed.Right, compare.Operator == "!=" ? parsed.Equal : !parsed.Equal),
            SemanticExpression.Call { DisplayName: "op_Equality", Receiver: null, Arguments: [var a, var b] } => (a, b, true),
            SemanticExpression.Call { DisplayName: "op_Inequality", Receiver: null, Arguments: [var a, var b] } => (a, b, false),
            SemanticExpression.Binary { Operator: "==", Left: var a, Right: var b } => (a, b, true),
            SemanticExpression.Binary { Operator: "!=", Left: var a, Right: var b } => (a, b, false),
            _ => (null, null, false)
        };

    private static bool IsFalse(SemanticExpression.Constant constant) =>
        constant.Value is false || constant.Value is not (string or bool) && SemanticConstants.TryInt64(constant, out var value) && value == 0;

    private static bool HasDecision(StructuredStatement statement, Decider decider) =>
        statement switch
        {
            StructuredStatement.If conditional when IsDecision(conditional.Condition, decider) => true,
            StructuredStatement.Switch selection when decider.IsHash(selection.Selector) => true,
            StructuredStatement.Block block => block.Statements.Any(child => HasDecision(child, decider)),
            StructuredStatement.If conditional => HasDecision(conditional.Then, decider)
                || conditional.Else is { } otherwise && HasDecision(otherwise, decider),
            _ => false
        };

    private static bool IsDecision(SemanticExpression condition, Decider decider) =>
        condition switch
        {
            SemanticExpression.Binary { Operator: "&&" or "||" } junction =>
                IsDecision(junction.Left, decider) && IsDecision(junction.Right, decider),
            SemanticExpression.Unary { Operator: "!" } negation => IsDecision(negation.Operand, decider),
            _ => HashCompare(condition, decider) is not null || StringCompare(condition, decider) is not null
        };

    private static void Atoms(
        SemanticExpression condition,
        Decider decider,
        Dictionary<string, SemanticExpression.Constant> literals,
        HashSet<uint> constants)
    {
        switch (condition)
        {
            case SemanticExpression.Binary { Operator: "&&" or "||" } junction:
                Atoms(junction.Left, decider, literals, constants);
                Atoms(junction.Right, decider, literals, constants);
                return;
            case SemanticExpression.Unary { Operator: "!" } negation:
                Atoms(negation.Operand, decider, literals, constants);
                return;
        }

        if (HashCompare(condition, decider) is { } hash)
        {
            constants.Add(hash.Constant);
        }
        else if (StringCompare(condition, decider) is { Literal: { } literal, Constant: { } constant })
        {
            literals.TryAdd(literal, constant);
        }
    }

    /// <summary><c>h op K</c>（或 <c>K op h</c>）：比较符已换成 h 在左边的写法，同时保留有符号/无符号语义。</summary>
    private static (string Operator, uint Constant, bool Signed)? HashCompare(SemanticExpression condition, Decider decider)
    {
        if (condition is not SemanticExpression.Binary
            {
                Operator: "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u" or "==" or "!="
            } compare)
        {
            return null;
        }

        var op = compare.Operator.TrimEnd('u');
        var signed = !compare.Operator.EndsWith('u')
            && compare.Left.Type is TypeConstraint.Integer { Signedness: Signedness.Signed }
            && compare.Right.Type is TypeConstraint.Integer { Signedness: Signedness.Signed };
        if (decider.IsHash(compare.Left) && TryHashConstant(compare.Right, out var right))
        {
            return (op, right, signed);
        }

        return decider.IsHash(compare.Right) && TryHashConstant(compare.Left, out var left)
            ? (op switch { "<" => ">", "<=" => ">=", ">" => "<", ">=" => "<=", var same => same }, left, signed)
            : null;
    }

    /// <summary>
    /// <c>s == "x"</c> / <c>s != "x"</c>（op_Equality / op_Inequality 调用或二元比较），另一侧也可以是分发字面量局部：
    /// 返回字面量（或那个局部）与是否为相等。
    /// </summary>
    private static (string? Literal, SemanticExpression.Constant? Constant, int? Local, bool Equal)? StringCompare(SemanticExpression condition, Decider decider)
    {
        var (left, right, equal) = StringOperands(condition);
        if (left is null || right is null)
        {
            return null;
        }

        var other = decider.SameSubject(left, decider.Subject) ? right : decider.SameSubject(right, decider.Subject) ? left : null;
        return other switch
        {
            SemanticExpression.Constant { Value: string literal } constant => (literal, constant, null, equal),
            SemanticExpression.Local local when decider.Literals.Contains(local.Id) => (null, null, local.Id, equal),
            _ => null
        };
    }

    private static bool TryHashConstant(SemanticExpression expression, out uint value)
    {
        value = 0;
        if (expression is not SemanticExpression.Constant { Value: not (string or bool) } || !SemanticConstants.TryInt64(expression, out var raw))
        {
            return false;
        }

        value = unchecked((uint)raw);
        return true;
    }

    private static bool? Evaluate(SemanticExpression condition, Decider decider, Input input, Run run) =>
        condition switch
        {
            SemanticExpression.Binary { Operator: "&&" } both =>
                Evaluate(both.Left, decider, input, run) is { } first ? first && Evaluate(both.Right, decider, input, run) is true : null,
            SemanticExpression.Binary { Operator: "||" } either =>
                Evaluate(either.Left, decider, input, run) is { } first ? first || Evaluate(either.Right, decider, input, run) is true : null,
            SemanticExpression.Unary { Operator: "!" } negation =>
                Evaluate(negation.Operand, decider, input, run) is { } inner ? !inner : null,
            _ when HashCompare(condition, decider) is { } hash => hash.Operator switch
            {
                "<" => hash.Signed ? unchecked((int)input.Hash) < unchecked((int)hash.Constant) : input.Hash < hash.Constant,
                "<=" => hash.Signed ? unchecked((int)input.Hash) <= unchecked((int)hash.Constant) : input.Hash <= hash.Constant,
                ">" => hash.Signed ? unchecked((int)input.Hash) > unchecked((int)hash.Constant) : input.Hash > hash.Constant,
                ">=" => hash.Signed ? unchecked((int)input.Hash) >= unchecked((int)hash.Constant) : input.Hash >= hash.Constant,
                "==" => input.Hash == hash.Constant,
                _ => input.Hash != hash.Constant
            },
            _ when StringCompare(condition, decider) is { } text => Compare(run, text.Literal ?? Resolve(run, text.Local), input, text.Equal),
            _ => null
        };

    /// <summary>字符串比较的结果；真的比出相等时记下「确认过」。比的是此刻没赋过值的分发局部：这条路不是纯分发，失败。</summary>
    private static bool Compare(Run run, string? literal, Input input, bool equal)
    {
        if (literal is null)
        {
            run.Failed = true;
            return false;
        }

        var matches = literal == input.Literal;
        run.Confirmed |= matches;
        return equal ? matches : !matches;
    }

    private static string? Resolve(Run run, int? local) =>
        local is { } id && run.Literals.TryGetValue(id, out var value) ? value : null;

    /// <summary>
    /// 叶子里的死写：给只在分发树里出现的局部赋纯值、叶子后面再没读它。clang 把各 case 的值先放进同一个寄存器再统一选
    /// （UniverseDialog 的 <c>x20 = "car.sports_car"; return (name == x8) ? x20 : null;</c>），选不中那条路上那句赋值没人看，
    /// 不去掉它叶子就与默认对不上。
    /// </summary>
    private static Run Prune(Run run, StructuredStatement tree, IReadOnlyDictionary<int, int> counts)
    {
        var inTree = new Dictionary<int, int>();
        foreach (var node in StructuredExpressionWalk.All(tree))
        {
            if (node is SemanticExpression.Local local)
            {
                inTree[local.Id] = inTree.GetValueOrDefault(local.Id) + 1;
            }
        }

        for (var index = run.Body.Count - 1; index >= 0; index--)
        {
            if (run.Body[index] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } }
                && IsPureArm(value)
                && counts.GetValueOrDefault(target.Id) == inTree.GetValueOrDefault(target.Id)
                && !run.Body.Skip(index + 1).SelectMany(StructuredExpressionWalk.All).Any(node => node is SemanticExpression.Local { Id: var id } && id == target.Id))
            {
                run.Body.RemoveAt(index);
            }
        }

        return run;
    }

    private static Run Simulate(StructuredStatement tree, Decider decider, Input input)
    {
        var run = new Run();
        Execute(tree, decider, input, run, inSwitch: false);
        return run;
    }

    /// <summary>
    /// 执行一句：决策节点按输入选分支；别的语句收进叶子（收过之后再遇到决策节点就不是纯分发树，失败）。
    /// 返回之后是否还继续往下执行（落出 / 遇到转移）。
    /// </summary>
    private static bool Execute(StructuredStatement statement, Decider decider, Input input, Run run, bool inSwitch)
    {
        if (run.Failed || run.Exited)
        {
            return false;
        }

        switch (statement)
        {
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    if (!Execute(child, decider, input, run, inSwitch))
                    {
                        return false;
                    }
                }

                return true;
            case StructuredStatement.If conditional when IsDecision(conditional.Condition, decider):
            {
                if (!PureAssignmentsOnly(run.Body) || Evaluate(conditional.Condition, decider, input, run) is not { } taken)
                {
                    run.Failed = true;
                    return false;
                }

                return taken
                    ? Execute(conditional.Then, decider, input, run, inSwitch)
                    : conditional.Else is not { } otherwise || Execute(otherwise, decider, input, run, inSwitch);
            }

            case StructuredStatement.Switch selection when decider.IsHash(selection.Selector):
            {
                if (run.Body.Count > 0)
                {
                    run.Failed = true;
                    return false;
                }

                var chosen = selection.Cases.FirstOrDefault(item =>
                    item.Matches.Any(match => TryHashConstant(match, out var value) && value == input.Hash))?.Body ?? selection.Default;
                // 分支里的 break 是离开这个 switch：之后接着执行 switch 后面的语句。
                Execute(chosen, decider, input, run, inSwitch: true);
                if (run.Failed || run.Exited && !run.LeftSwitch)
                {
                    return false;
                }

                run.LeftSwitch = false;
                run.Exited = false;
                return true;
            }

            case StructuredStatement.Break when inSwitch:
                run.Exited = true;
                run.LeftSwitch = true;
                return false;
            default:
                if (StructuredContinuation.IsInvisible(statement)
                    || statement is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" } }
                    })
                {
                    return true;
                }

                if (DispatchAssignment(statement, decider) is { } assigned)
                {
                    if (assigned.Constant is { Value: string literal })
                    {
                        run.Literals[assigned.Local] = literal;
                    }
                    else
                    {
                        run.Literals.Remove(assigned.Local);
                    }

                    return true;
                }

                if (StructuredLabels.ContainsLabel(statement)
                    || inSwitch && FreeJumps.Of(statement).Break)
                {
                    run.Failed = true;
                    return false;
                }

                run.Body.Add(statement);
                if (StructuredContinuation.AlwaysTransfers(statement))
                {
                    run.Exited = true;
                    return false;
                }

                return true;
        }
    }

    /// <summary>
    /// 决策之前已收进叶子的只是纯的局部赋值：两臂都会执行它们，与决策的先后无关（UniverseDialog 每个桶里先把 case 的值放进 x20、
    /// 再按 <c>name == x8</c> 选）。决策条件只读哈希、选择子与分发字面量局部，这几样都进不了叶子里的赋值（读写哈希的叶子、写选择子的树不收，
    /// 给分发字面量局部的赋值不进叶子），条件不会读到它们。别的语句（调用、存储）之后再决策就不是纯分发树。
    /// </summary>
    private static bool PureAssignmentsOnly(List<StructuredStatement> body) =>
        body.All(statement => statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
            }
            && IsPureArm(value));

    /// <summary>不在内层循环 / switch 里的 break（跳的是这棵树外面的循环）。</summary>
    private static bool HasFreeBreak(StructuredStatement statement) =>
        FreeJumps.Of(statement).Break;

    private static bool WritesSubject(StructuredStatement tree, SemanticExpression subject) =>
        subject switch
        {
            SemanticExpression.Local local => StructuredLocalWrites.Writes(tree, local.Id),
            SemanticExpression.Parameter parameter => StructuredParameterWrites(tree, parameter.Index),
            _ => true
        };

    private static bool StructuredParameterWrites(StructuredStatement statement, int index)
    {
        var aliasedLocals = new HashSet<int>();
        var aliasedParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(
            statement,
            AliasPinOptions.ForStructuringAliasPinning,
            aliasedLocals,
            aliasedParams,
            excludeLambdaOwnParams: false);
        if (aliasedParams.Contains(index))
        {
            return true;
        }

        foreach (var semantic in StructuredExpressionWalk.Semantics(statement))
        {
            if (semantic is SemanticStatement.Assign { Target: SemanticExpression.Parameter target } && target.Index == index)
            {
                return true;
            }
        }

        return StructuredExpressionWalk.All(statement)
            .OfType<SemanticExpression.Lambda>()
            .Any(lambda => lambda.BodyStatements.Any(s => s is SemanticStatement.Assign { Target: SemanticExpression.Parameter p } && p.Index == index)
                || lambda.StructuredBody is { } body && StructuredParameterWrites(body, index));
    }
}
