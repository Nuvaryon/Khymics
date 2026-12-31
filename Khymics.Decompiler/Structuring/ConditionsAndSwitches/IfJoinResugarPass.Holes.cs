using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 两份尾巴只差一处值时的合并：尾巴复制（TTD / clang 的 jump threading）之后，汇合点上的 φ 值被内联进了各自那份尾巴，
/// 于是两臂末尾是同一个模板、只在一个位置上填了不同的值（<c>Format("+{0}", (float)E1)</c> 对 <c>Format("+{0}", (float)E2)</c>）。
/// 把那个值留在臂里写进一个新临时量，模板只保留一份——这就是源码里那个汇合变量。
///
/// 只在能证明求值次序不变时做：洞只出现在后缀第一句，模板里先于洞求值的只有常量（洞本身可以有副作用，
/// 它仍在同一位置相对其它副作用求值）；洞不在赋值左边；两份值类型相同；模板值得合（后缀至少两句，或洞外至少两次调用），
/// 一句 <c>Log("a")</c> 对 <c>Log("b")</c> 这种不动——那多半是源码本来就写了两次。
/// </summary>
public sealed partial class IfJoinResugarPass
{
    /// <summary>整个体里每个局部的出现次数；新造的临时量也记进来，外层比臂时按它判「只活在臂里」。</summary>
    private sealed class Census(Dictionary<int, int> counts, IReadOnlySet<int>? captured = null)
    {
        private int _next = StructuredLocalNumbering.NextOuterId(counts.Keys);

        public IReadOnlySet<int> Captured { get; } = captured ?? new HashSet<int>();

        /// <summary>
        /// 允许按换名规则 / 洞合并尾巴。受控制流闸门检查的 IfJoin 不开：闸门逐句比较、连局部编号一起比，
        /// 换了名的那一趟会被整趟撤回，连带别的合并一起丢。换名与洞由 <see cref="TailMergePass"/> 单独做。
        /// </summary>
        public bool Renames { get; init; }

        /// <summary>
        /// 只合带正文的后缀（至少一句不是 return / throw / break / continue）。守卫子句定形之后的那次合并用：
        /// 只差一句出口的后缀合回去，就是把守卫子句又收成 if / else。
        /// </summary>
        public bool WorkTailsOnly { get; init; }

        /// <summary>
        /// 允许按「臂内局部」换名（两份尾巴读的是各臂前缀里各自算出来的值）。守卫定形之后那次合并不开：
        /// 那种尾巴多半是 clang 把源码两条臂里各自那句（<c>Append(a)</c> / <c>Append(b)</c>）并进了同一块，
        /// 合回去会多出一层 if / else 和一个汇合变量；只差尾巴内部临时量名的，才是同一段收尾被复制。
        /// </summary>
        public bool ArmLocalRenames { get; init; } = true;

        public int Count(int id) => counts.GetValueOrDefault(id);

        public SemanticExpression.Local Fresh(TypeConstraint type, int occurrences, Khymics.Decompiler.Evidence.EvidenceSet evidence)
        {
            var id = _next++;
            counts[id] = occurrences;
            return new SemanticExpression.Local(id, string.Empty, type, evidence);
        }
    }

    private static (ImmutableArray<StructuredStatement> Then, ImmutableArray<StructuredStatement> Else, int Suffix, IReadOnlyDictionary<int, int> Renames)? TryHoleSuffix(
        ImmutableArray<StructuredStatement> thenItems,
        ImmutableArray<StructuredStatement> elseItems,
        Census census)
    {
        var limit = Math.Min(thenItems.Length, elseItems.Length);
        for (var length = limit; length >= 1; length--)
        {
            var leftStart = thenItems.Length - length;
            var rightStart = elseItems.Length - length;
            if (thenItems[leftStart] is not StructuredStatement.Semantic { Statement: var leftFirst } leftWrapper
                || elseItems[rightStart] is not StructuredStatement.Semantic { Statement: var rightFirst } rightWrapper
                || !TryStatementHole(leftFirst, rightFirst, out var leftHole, out var rightHole)
                || !TypeConstraintShape.Same(leftHole.Type, rightHole.Type)
                || leftHole.Type is TypeConstraint.Unknown
                || !OnlyConstantsBefore(leftFirst, leftHole)
                || length < 2 && CallsOutside(leftFirst, leftHole) < 2)
            {
                continue;
            }

            var temporary = census.Fresh(leftHole.Type, occurrences: 3, leftHole.Evidence);
            var then = Rebuild(thenItems, leftStart, leftWrapper, leftFirst, leftHole, temporary);
            var otherwise = Rebuild(elseItems, rightStart, rightWrapper, rightFirst, rightHole, temporary);
            var (suffix, renames) = CommonSuffix(then, otherwise, census);
            if (suffix < length || renames.Count > 0 && renames.Keys.Any(id => id == temporary.Id))
            {
                continue;
            }

            return (then, otherwise, suffix, renames);
        }

        return null;
    }

    private static ImmutableArray<StructuredStatement> Rebuild(
        ImmutableArray<StructuredStatement> items,
        int start,
        StructuredStatement.Semantic wrapper,
        SemanticStatement first,
        SemanticExpression hole,
        SemanticExpression.Local temporary) =>
    [
        .. items.Take(start),
        new StructuredStatement.Semantic(
            new SemanticStatement.Assign(temporary, hole, hole.Evidence),
            wrapper.Evidence),
        wrapper with { Statement = ReplaceNode(first, hole, temporary) },
        .. items.Skip(start + 1)
    ];

    /// <summary>两句除一处子树外完全同形（局部可以不同名，由后面的后缀比较按换名规则核对）。洞不能在赋值左边。</summary>
    private static bool TryStatementHole(
        SemanticStatement left,
        SemanticStatement right,
        out SemanticExpression leftHole,
        out SemanticExpression rightHole)
    {
        leftHole = rightHole = null!;
        (SemanticExpression Left, SemanticExpression Right)? hole = null;
        var shaped = (left, right) switch
        {
            (SemanticStatement.Assign a, SemanticStatement.Assign b) =>
                Unify(a.Target, b.Target, ref hole) && hole is null && Unify(a.Value, b.Value, ref hole),
            (SemanticStatement.Expression a, SemanticStatement.Expression b) => Unify(a.Value, b.Value, ref hole),
            (SemanticStatement.Return { Value: { } a }, SemanticStatement.Return { Value: { } b }) => Unify(a, b, ref hole),
            _ => false
        };
        if (!shaped || hole is not { } found)
        {
            return false;
        }

        (leftHole, rightHole) = found;
        return true;
    }

    /// <summary>同形比较，至多容许一处不同的子树（记进 <paramref name="hole"/>）。</summary>
    private static bool Unify(
        SemanticExpression left,
        SemanticExpression right,
        ref (SemanticExpression Left, SemanticExpression Right)? hole)
    {
        if (left is SemanticExpression.Local && right is SemanticExpression.Local)
        {
            return true;
        }

        var same = (left, right) switch
        {
            (SemanticExpression.Constant a, SemanticExpression.Constant b) => Equals(a.Value, b.Value) ? true : (bool?)null,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index ? true : null,
            (SemanticExpression.Field a, SemanticExpression.Field b)
                when Model.FieldKey.TokenCompatibleEquals(a.Key, b.Key) && a.IsStatic == b.IsStatic && (a.Receiver is null) == (b.Receiver is null) =>
                a.Receiver is null || Unify(a.Receiver, b.Receiver!, ref hole),
            (SemanticExpression.Binary a, SemanticExpression.Binary b) when a.Operator == b.Operator =>
                Unify(a.Left, b.Left, ref hole) && Unify(a.Right, b.Right, ref hole),
            (SemanticExpression.Unary a, SemanticExpression.Unary b)
                when a.Operator == b.Operator && TypeConstraintShape.Same(a.Type, b.Type) =>
                Unify(a.Operand, b.Operand, ref hole),
            (SemanticExpression.Call a, SemanticExpression.Call b)
                when a.DisplayName == b.DisplayName && Equals(a.Method, b.Method) && a.Dispatch == b.Dispatch
                    && a.Arguments.Length == b.Arguments.Length && (a.Receiver is null) == (b.Receiver is null) =>
                (a.Receiver is null || Unify(a.Receiver, b.Receiver!, ref hole)) && UnifyAll(a.Arguments, b.Arguments, ref hole),
            (SemanticExpression.RuntimeIntrinsic a, SemanticExpression.RuntimeIntrinsic b)
                when a.Name == b.Name && a.Arguments.Length == b.Arguments.Length =>
                UnifyAll(a.Arguments, b.Arguments, ref hole),
            (SemanticExpression.NewObject a, SemanticExpression.NewObject b)
                when a.ObjectType == b.ObjectType && a.Arguments.Length == b.Arguments.Length && a.SameInitializerForm(b) =>
                UnifyAll(a.Arguments, b.Arguments, ref hole),
            _ => null
        };
        if (same is { } shaped)
        {
            return shaped;
        }

        if (hole is not null)
        {
            return false;
        }

        hole = (left, right);
        return true;
    }

    private static bool UnifyAll(
        ImmutableArray<SemanticExpression> left,
        ImmutableArray<SemanticExpression> right,
        ref (SemanticExpression Left, SemanticExpression Right)? hole)
    {
        for (var index = 0; index < left.Length; index++)
        {
            if (!Unify(left[index], right[index], ref hole))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>按 C# 求值次序（操作数自左向右、先子后父）走这一句，走到洞之前遇到的只能是常量。</summary>
    private static bool OnlyConstantsBefore(SemanticStatement statement, SemanticExpression hole)
    {
        var reached = false;
        var clean = true;
        void Visit(SemanticExpression expression)
        {
            if (reached || !clean)
            {
                return;
            }

            if (ReferenceEquals(expression, hole))
            {
                reached = true;
                return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                Visit(child);
                if (reached || !clean)
                {
                    return;
                }
            }

            if (expression is not SemanticExpression.Constant)
            {
                clean = false;
            }
        }

        switch (statement)
        {
            case SemanticStatement.Assign { Target: SemanticExpression.Local } assign:
                Visit(assign.Value);
                break;
            case SemanticStatement.Assign assign:
                Visit(assign.Target);
                Visit(assign.Value);
                break;
            case SemanticStatement.Expression expression:
                Visit(expression.Value);
                break;
            case SemanticStatement.Return { Value: { } value }:
                Visit(value);
                break;
            default:
                return false;
        }

        return reached && clean;
    }

    /// <summary>洞以外的调用 / 构造次数：模板值不值得合。</summary>
    private static int CallsOutside(SemanticStatement statement, SemanticExpression hole)
    {
        var count = 0;
        void Visit(SemanticExpression expression)
        {
            if (ReferenceEquals(expression, hole))
            {
                return;
            }

            if (expression is SemanticExpression.Call or SemanticExpression.NewObject)
            {
                count++;
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                Visit(child);
            }
        }

        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            Visit(root);
        }

        return count;
    }

    /// <summary>把语句里那一个子树（按引用找）换成 <paramref name="replacement"/>。</summary>
    private static SemanticStatement ReplaceNode(SemanticStatement statement, SemanticExpression target, SemanticExpression replacement) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = ReplaceNode(assign.Target, target, replacement),
                Value = ReplaceNode(assign.Value, target, replacement)
            },
            SemanticStatement.Expression expression => expression with { Value = ReplaceNode(expression.Value, target, replacement) },
            SemanticStatement.Return { Value: { } value } returned => returned with { Value = ReplaceNode(value, target, replacement) },
            _ => statement
        };

    private static SemanticExpression ReplaceNode(SemanticExpression expression, SemanticExpression target, SemanticExpression replacement)
    {
        if (ReferenceEquals(expression, target))
        {
            return replacement;
        }

        SemanticExpression Child(SemanticExpression child) => ReplaceNode(child, target, replacement);
        ImmutableArray<SemanticExpression> All(ImmutableArray<SemanticExpression> items) =>
            items.IsDefaultOrEmpty ? items : [.. items.Select(Child)];
        return expression switch
        {
            SemanticExpression.Field { Receiver: { } receiver } field => field with { Receiver = Child(receiver) },
            SemanticExpression.Binary binary => binary with { Left = Child(binary.Left), Right = Child(binary.Right) },
            SemanticExpression.Unary unary => unary with { Operand = Child(unary.Operand) },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver ? Child(receiver) : null,
                Arguments = All(call.Arguments)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with { Arguments = All(intrinsic.Arguments) },
            SemanticExpression.NewObject created => created with { Arguments = All(created.Arguments) },
            _ => expression
        };
    }

    /// <summary>
    /// 只做尾巴合并（换名 / 洞）的遍历：每个带 else 的 if 合并两臂相同的后缀，每个无 else 的 if 合并它和后面那份相同的尾巴。
    /// 不做 OrPattern、公共前缀这些受闸门保护的控制流改写。
    /// </summary>
    internal static StructuredStatement.Block MergeTails(StructuredStatement.Block body)
    {
        var census = new Census(StructuredExpressionWalk.CountLocals(body), StructuredLiveness.CollectCaptured(body)) { Renames = true };
        return MergeTailsIn(body, census);
    }

    private static StructuredStatement.Block MergeTailsIn(StructuredStatement.Block block, Census census)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            var rewritten = MergeTailsIn(statement, census);
            if (rewritten is StructuredStatement.Block nested)
            {
                output.AddRange(nested.Statements);
                continue;
            }

            output.Add(rewritten);
        }

        return StructuredStatementFactory.Block(LiftFallthroughSuffixes(output, census));
    }

    private static StructuredStatement MergeTailsIn(StructuredStatement statement, Census census) =>
        statement switch
        {
            StructuredStatement.Block block => MergeTailsIn(block, census),
            StructuredStatement.If conditional => MergeIfTail(conditional with
            {
                Then = MergeTailsIn(conditional.Then, census),
                Else = conditional.Else is null ? null : MergeTailsIn(conditional.Else, census)
            }, census),
            StructuredStatement.While loop => loop with { Body = MergeTailsIn(loop.Body, census) },
            StructuredStatement.DoWhile loop => loop with { Body = MergeTailsIn(loop.Body, census) },
            StructuredStatement.For loop => loop with { Body = MergeTailsIn(loop.Body, census) },
            StructuredStatement.ForEach loop => loop with { Body = MergeTailsIn(loop.Body, census) },
            StructuredStatement.Using scope => scope with { Body = MergeTailsIn(scope.Body, census) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = MergeTailsIn(item.Body, census) })
                    .ToImmutableArray(),
                Default = MergeTailsIn(selection.Default, census)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = MergeTailsIn(guarded.Body, census),
                Handler = MergeTailsIn(guarded.Handler, census),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with { Body = MergeTailsIn(clause.Body, census) })],
                Finally = guarded.Finally is { } fin ? MergeTailsIn(fin, census) : null
            },
            _ => statement
        };

    private static StructuredStatement MergeIfTail(StructuredStatement.If conditional, Census census)
    {
        // 一次合掉一段后缀；剩下的 if 两臂可能又只差一处值（换名合掉 Show(text) 之后才露出 text = 模板(值)），接着合。
        var current = conditional;
        var hoisted = new List<StructuredStatement>();
        for (var round = 0; round < MaximumTailRounds && current.Else is { } otherwise; round++)
        {
            var thenItems = current.Then.Statements;
            var elseItems = otherwise.Statements;
            var (suffix, renames) = CommonSuffix(thenItems, elseItems, census);
            // 洞合并同样是让共用尾巴读各臂各自的值（新起一个汇合临时量），归 ArmLocalRenames 管。
            if (suffix == 0 && census.ArmLocalRenames && TryHoleSuffix(thenItems, elseItems, census) is { } holed)
            {
                // 洞合并之后两份尾巴仍可能只差臂内局部名（各臂各自那份 Round 结果）：换名表一起带走。
                (thenItems, elseItems, suffix, renames) = holed;
            }

            if (suffix == 0 || census.WorkTailsOnly && IsBareTerminatorSuffix(thenItems, suffix))
            {
                break;
            }

            hoisted.InsertRange(0, thenItems.Skip(thenItems.Length - suffix));
            var thenPrefix = StructuredStatementFactory.Block(thenItems.Take(thenItems.Length - suffix));
            var elsePrefix = Rename(StructuredStatementFactory.Block(elseItems.Take(elseItems.Length - suffix)), renames);
            current = Normalize(current with
            {
                Then = thenPrefix,
                Else = elsePrefix.Statements.IsEmpty ? null : elsePrefix
            });
        }

        if (hoisted.Count == 0)
        {
            return conditional;
        }

        // 两臂的前缀都空了：条件只剩求值。纯条件整个去掉，否则留下空 if 让后面的趟决定。
        if (current.Then.Statements.IsEmpty && current.Else is null && IsPure(current.Condition))
        {
            return StructuredStatementFactory.Block(hoisted);
        }

        return StructuredStatementFactory.Block([current, .. hoisted]);
    }

    /// <summary>
    /// <see cref="StructuredWorkTailMergePass"/>：同 <see cref="MergeTails"/>，但只合带正文的后缀；块末落出就是
    /// return（void 方法体）/ continue（循环体）时，比对时把这句隐含出口补在块末，合完不留。
    /// </summary>
    internal static StructuredStatement.Block MergeWorkTails(StructuredStatement.Block body, bool returnsVoid)
    {
        var census = new Census(StructuredExpressionWalk.CountLocals(body), StructuredLiveness.CollectCaptured(body)) { Renames = true, WorkTailsOnly = true, ArmLocalRenames = false };
        var none = Khymics.Decompiler.Evidence.EvidenceSet.Empty;
        return MergeWorkTailsIn(
            body,
            census,
            returnsVoid ? new StructuredStatement.Semantic(new SemanticStatement.Return(null, none), none) : null);
    }

    private static StructuredStatement.Block MergeWorkTailsIn(
        StructuredStatement.Block block,
        Census census,
        StructuredStatement? fallthrough)
    {
        var last = StructuredContinuation.PreviousVisible(block.Statements, block.Statements.Length);
        var output = new List<StructuredStatement>(block.Statements.Length + 1);
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var rewritten = MergeWorkTailsIn(block.Statements[index], census, index == last ? fallthrough : null);
            if (rewritten is StructuredStatement.Block nested)
            {
                output.AddRange(nested.Statements);
                continue;
            }

            output.Add(rewritten);
        }

        // 臂里抄的那份尾巴带着 return / continue，主路径上的那份靠落出：比对前补上那句出口，合完去掉。
        var implied = fallthrough is not null && !StructuredContinuation.EndsWithTransfer(StructuredStatementFactory.Block(output));
        if (implied)
        {
            output.Add(fallthrough!);
        }

        var merged = LiftFallthroughSuffixes(output, census);
        if (implied && merged.Count > 0 && IsExit(merged[^1], fallthrough!))
        {
            merged.RemoveAt(merged.Count - 1);
        }

        return StructuredStatementFactory.Block(merged);

        static bool IsExit(StructuredStatement statement, StructuredStatement exit) =>
            (statement, exit) switch
            {
                (StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: null } },
                    StructuredStatement.Semantic { Statement: SemanticStatement.Return }) => true,
                (StructuredStatement.Continue, StructuredStatement.Continue) => true,
                _ => false
            };
    }

    private static StructuredStatement MergeWorkTailsIn(
        StructuredStatement statement,
        Census census,
        StructuredStatement? fallthrough)
    {
        var next = new StructuredStatement.Continue(Khymics.Decompiler.Evidence.EvidenceSet.Empty);
        return statement switch
        {
            StructuredStatement.Block block => MergeWorkTailsIn(block, census, fallthrough),
            StructuredStatement.If conditional => MergeIfTail(conditional with
            {
                Then = MergeWorkTailsIn(conditional.Then, census, fallthrough),
                Else = conditional.Else is null ? null : MergeWorkTailsIn(conditional.Else, census, fallthrough)
            }, census),
            StructuredStatement.While loop => loop with { Body = MergeWorkTailsIn(loop.Body, census, next) },
            StructuredStatement.DoWhile loop => loop with { Body = MergeWorkTailsIn(loop.Body, census, next) },
            StructuredStatement.For loop => loop with { Body = MergeWorkTailsIn(loop.Body, census, next) },
            StructuredStatement.ForEach loop => loop with { Body = MergeWorkTailsIn(loop.Body, census, next) },
            // using / try 体里的 return / continue 先跑 Dispose / finally，与落出之后再走相同；finally 体与 switch 分支落出不是出口。
            StructuredStatement.Using resource => resource with { Body = MergeWorkTailsIn(resource.Body, census, fallthrough) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = MergeWorkTailsIn(item.Body, census, null) })],
                Default = MergeWorkTailsIn(selection.Default, census, null)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = MergeWorkTailsIn(guarded.Body, census, fallthrough),
                Handler = MergeWorkTailsIn(guarded.Handler, census, guarded.IsFinally ? null : fallthrough),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with { Body = MergeWorkTailsIn(clause.Body, census, fallthrough) })],
                Finally = guarded.Finally is { } fin ? MergeWorkTailsIn(fin, census, null) : null
            },
            _ => statement
        };
    }

    private const int MaximumTailRounds = 4;
}
