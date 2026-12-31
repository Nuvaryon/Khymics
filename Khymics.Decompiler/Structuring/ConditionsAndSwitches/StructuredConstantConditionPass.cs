using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 条件全由常量构成的 if：恒真只留 then 臂，恒假只留 else 臂，判断本身删掉。
///
/// 常量代进条件之后才露出来：leave 目标分派剩下的上界比较（<c>if ((uint)13 &lt;= 13) return;</c>）、
/// 已证不为空之后的判空（<c>if (null != null)</c>）。源码里没有这句判断。
/// 只求整数 / bool / null 常量上的六种比较、<c>!</c>、<c>&amp;&amp;</c>、<c>||</c> 与位宽转换；参与比较的值都要落在
/// 各自位宽的非负半区（有符号、无符号两种读法一致），否则不下结论。条件里有局部、字段、调用的不动。
/// 丢掉的那一臂里有标签时不动：别处的 goto 还可能跳进来。
/// <para>
/// 外层守卫已经定下的条件同样是常量：外层 if 的条件只读局部、按值形参、常量和局部数组的 Length 时，进 then 臂它为真、进 else 臂为假，
/// 守卫子句（一臂 return / throw / break / continue）之后为另一臂的值，while / for 的体开头条件为真；直到某一句可能改写其中的局部为止
/// （进循环、try 时先按整句的写去掉）。内层同一个条件或它的取反因此恒真 / 恒假：clang 把同一个判断复制进汇合后的各路
/// （g3 ObjectBreak.RefreshFallCheck 的 <c>if (vertices.Length &lt; 1) {…} else {…; if (vertices.Length &gt;= 1) {…}}</c>）。
/// 读字段、调用的条件不算（别的线程、调用都改得了，双重检查的 <c>_instance == null</c> 是源码）；lambda 里提到的局部不算；
/// 方法里有标签时不推（goto 可能绕过外层守卫跳进来）。
/// </para>
/// </summary>
public sealed class StructuredConstantConditionPass : IStructuredResugaringPass
{
    private static readonly HashSet<string> Relations = new(StringComparer.Ordinal) { "==", "!=", "<", "<=", ">", ">=", "<u", "<=u", ">u", ">=u", "&&", "||" };

    private static readonly HashSet<string> Conversions =
        new(StringComparer.Ordinal) { "!", "truncate", "zero_extend", "sign_extend", "int_convert", "uint_convert", "cast" };

    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var tracking = !HasLabel(body);
        var captured = tracking
            ? StructuredExpressionWalk.All(body)
                .OfType<SemanticExpression.Lambda>()
                .SelectMany(lambda => SemanticExpressionWalk.All(lambda))
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .ToHashSet()
            : [];
        Func<SemanticExpression, SemanticExpression?>? hasParentFolder = context.FieldLookup is IStaticFieldLookup
        {
            TypeHierarchyDepthDisplacement: not null,
            TypeHierarchyDisplacement: not null
        } layout
            ? RuntimeHelperCallFolding.HasParentUnsafeFolder(context.Semantic, layout)
            : null;
        return new Rewriter(tracking, captured, hasParentFolder).Block(body, []);
    }

    /// <summary>条件无副作用、两臂都空（或没有 else）的 if：整句无语义效果，可直接消除。</summary>
    internal static bool IsDeadIf(StructuredStatement statement) =>
        statement is StructuredStatement.If conditional
        && IsEmptyBlock(conditional.Then)
        && (conditional.Else is null || IsEmptyBlock(conditional.Else))
        && ConditionEvaluation.CanDiscard(conditional.Condition)
        && !MayFaultNullParameter(conditional.Condition)
        && !HasLabel(conditional);

    internal static bool MayFaultNullParameter(SemanticExpression condition) =>
        SemanticExpressionWalk.Evaluated(condition).Any(node =>
            node is SemanticExpression.Field
            {
                IsStatic: false,
                Receiver: SemanticExpression.Parameter { Index: >= 0, Type: not TypeConstraint.ManagedValue }
            });

    private static bool IsEmptyBlock(StructuredStatement.Block block) =>
        block.Statements.All(statement => StructuredContinuation.IsInvisible(statement)
            || statement is StructuredStatement.Block nested && IsEmptyBlock(nested));

    /// <summary>守卫定下的一个条件：在这里它的值是 <paramref name="Value"/>，读的局部 / 形参是 <paramref name="Reads"/>。</summary>
    private sealed record Known(SemanticExpression Condition, bool Value, ImmutableArray<SemanticExpression> Reads);

    private sealed class Rewriter(bool tracking, IReadOnlySet<int> captured, Func<SemanticExpression, SemanticExpression?>? hasParentFolder)
    {
        public StructuredStatement.Block Block(StructuredStatement.Block block, ImmutableList<Known> known)
        {
            var output = new List<StructuredStatement>(block.Statements.Length);
            var unreachable = false;
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (unreachable)
                {
                    if (!HasLabel(statement))
                    {
                        changed = true;
                        continue;
                    }

                    unreachable = false;
                }

                var rewritten = Nested(statement, known);
                changed |= !ReferenceEquals(rewritten, statement);
                if (rewritten is StructuredStatement.If conditional
                    && (Evaluate(conditional.Condition) ?? Decide(conditional.Condition, known)) is { } truth
                    && !HasLabel(truth ? conditional.Else : conditional.Then))
                {
                    changed = true;
                    if ((truth ? conditional.Then : conditional.Else) is { } taken)
                    {
                        foreach (var takenStmt in taken.Statements)
                        {
                            if (unreachable)
                            {
                                if (!HasLabel(takenStmt))
                                {
                                    continue;
                                }

                                unreachable = false;
                            }

                            output.Add(takenStmt);
                            unreachable = !StructuredContinuation.CanCompleteNormally(takenStmt);
                        }

                        known = After(known, taken);
                    }

                    continue;
                }

                if (rewritten is StructuredStatement.If emptyThenIf
                    && IsEmptyBlock(emptyThenIf.Then)
                    && !HasLabel(emptyThenIf.Then)
                    && ConditionEvaluation.CanDiscard(emptyThenIf.Condition))
                {
                    if (emptyThenIf.Else is null || (IsEmptyBlock(emptyThenIf.Else) && !HasLabel(emptyThenIf.Else)))
                    {
                        if (!MayFaultNullParameter(emptyThenIf.Condition))
                        {
                            changed = true;
                            continue;
                        }
                    }
                    else
                    {
                        changed = true;
                        rewritten = new StructuredStatement.If(
                            StructuredStatementFactory.Negate(emptyThenIf.Condition),
                            emptyThenIf.Else,
                            null,
                            emptyThenIf.Evidence);
                    }
                }

                output.Add(rewritten);
                unreachable = !StructuredContinuation.CanCompleteNormally(rewritten);
                known = After(known, rewritten);
                if (rewritten is StructuredStatement.If guard)
                {
                    // 守卫子句：落不出去的那一臂走不到后面，后面的路上条件是另一臂的值（另一臂不改写它读的局部）。
                    if (!FallsThrough(guard.Then) && (guard.Else is null || FallsThrough(guard.Else) && !Rewrites(guard.Else, guard.Condition)))
                    {
                        known = With(known, guard.Condition, false);
                    }
                    else if (guard.Else is { } otherwise && !FallsThrough(otherwise) && FallsThrough(guard.Then) && !Rewrites(guard.Then, guard.Condition))
                    {
                        known = With(known, guard.Condition, true);
                    }
                }
            }

            if (!changed && output.Count == block.Statements.Length)
            {
                return block;
            }

            return StructuredStatementFactory.Block(output);
        }

        private StructuredStatement Nested(StructuredStatement statement, ImmutableList<Known> known) =>
            statement switch
            {
                StructuredStatement.Semantic { Statement: var semantic } node =>
                    SimplifySemantic(node, semantic, known),
                StructuredStatement.Block nested => Block(nested, known),
                // 条件自己也可能写局部（`if (TryGet(out x))`）：先去掉它改写了的事实，再记它定下的值。
                StructuredStatement.If conditional => SimplifyIf(conditional, known),
                StructuredStatement.While loop => SimplifyWhile(loop, known),
                StructuredStatement.DoWhile loop => SimplifyDoWhile(loop, known),
                StructuredStatement.For loop => SimplifyFor(loop, known),
                StructuredStatement.ForEach loop => loop with { Collection = SimplifySelects(loop.Collection, known), Body = Block(loop.Body, After(known, loop)) },
                StructuredStatement.Using scoped => scoped with { Initializer = SimplifySelects(scoped.Initializer, known), Body = Block(scoped.Body, After(known, scoped)) },
                StructuredStatement.GotoCase jumped when jumped.CaseValue is not null => jumped with { CaseValue = SimplifySelects(jumped.CaseValue, known) },
                StructuredStatement.Switch selection => selection with
                {
                    Selector = SimplifySelects(selection.Selector, known),
                    Cases = selection.Cases
                        .Select(item => item with
                        {
                            Matches = [.. item.Matches.Select(match => SimplifySelects(match, known))],
                            Body = Block(item.Body, After(known, selection))
                        })
                        .ToImmutableArray(),
                    Default = Block(selection.Default, After(known, selection))
                },
                StructuredStatement.Try guarded => guarded with
                {
                    Body = Block(guarded.Body, After(known, guarded)),
                    Handler = Block(guarded.Handler, After(known, guarded)),
                    Catches = guarded.Catches.IsDefault
                        ? guarded.Catches
                        : guarded.Catches.Select(c => c with
                        {
                            Filter = c.Filter is { } filter ? SimplifySelects(filter, After(known, guarded)) : null,
                            Body = Block(c.Body, After(known, guarded))
                        }).ToImmutableArray(),
                    Finally = guarded.Finally is { } fin ? Block(fin, After(known, guarded)) : null
                },
                _ => statement
            };

        private StructuredStatement.While SimplifyWhile(StructuredStatement.While loop, ImmutableList<Known> known)
        {
            // 循环条件在回边上每轮都会重新求值：只能用循环体不修改的事实化简条件，绝不能把循环前的一次性条件带进后续迭代。
            var invariant = After(known, loop);
            var condition = SimplifySelects(loop.Condition, invariant);
            return loop with
            {
                Condition = condition,
                Body = Block(loop.Body, With(Evaluated(invariant, condition), condition, true))
            };
        }

        private StructuredStatement.DoWhile SimplifyDoWhile(StructuredStatement.DoWhile loop, ImmutableList<Known> known)
        {
            var invariant = After(known, loop);
            return loop with
            {
                Body = Block(loop.Body, invariant),
                Condition = SimplifySelects(loop.Condition, invariant)
            };
        }

        private StructuredStatement.For SimplifyFor(StructuredStatement.For loop, ImmutableList<Known> known)
        {
            var invariant = After(known, loop);
            var condition = SimplifySelects(loop.Condition, invariant);
            return loop with
            {
                Initializer = (SemanticStatement.Assign)SimplifySemantic(new StructuredStatement.Semantic(loop.Initializer, loop.Evidence), loop.Initializer, known).Statement,
                ExtraInitializers = loop.ExtraInitializers.IsDefaultOrEmpty
                    ? loop.ExtraInitializers
                    : [.. loop.ExtraInitializers.Select(e => (SemanticStatement.Assign)SimplifySemantic(new StructuredStatement.Semantic(e, loop.Evidence), e, known).Statement)],
                Condition = condition,
                Iterator = (SemanticStatement.Assign)SimplifySemantic(new StructuredStatement.Semantic(loop.Iterator, loop.Evidence), loop.Iterator, invariant).Statement,
                ExtraIterators = loop.ExtraIterators.IsDefaultOrEmpty
                    ? loop.ExtraIterators
                    : [.. loop.ExtraIterators.Select(e => (SemanticStatement.Assign)SimplifySemantic(new StructuredStatement.Semantic(e, loop.Evidence), e, invariant).Statement)],
                Body = Block(loop.Body, With(Evaluated(invariant, condition), condition, true))
            };
        }

        private StructuredStatement.If SimplifyIf(StructuredStatement.If conditional, ImmutableList<Known> known)
        {
            var condition = SimplifySelects(conditional.Condition, known);
            var afterCond = Evaluated(known, condition);
            return new StructuredStatement.If(
                condition,
                Block(conditional.Then, With(afterCond, condition, true)),
                conditional.Else is { } otherwise ? Block(otherwise, With(afterCond, condition, false)) : null,
                conditional.Evidence);
        }

        /// <summary>
        /// 化简语句内的 <c>ssa.select</c> / <c>cselect</c>（含赋值目标的接收者与下标）：
        /// 两臂结构相同（<c>c ? x : x</c>）直接取 <c>x</c>；条件由常量或外层已知守卫定下真假时直接取对应臂，
        /// 既消除冗余三元也避免 <c>(flag ? a : b).y = v</c> 触发 CS0131。
        /// </summary>
        private StructuredStatement.Semantic SimplifySemantic(
            StructuredStatement.Semantic node,
            SemanticStatement semantic,
            ImmutableList<Known> known)
        {
            var simplified = SemanticExpressionMap.MapReads(
                semantic,
                expr => SimplifySelects(expr, known),
                written: target => target is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect" }
                    ? SimplifySelectNode(target, known)
                    : target);
            return ReferenceEquals(simplified, semantic) ? node : node with { Statement = simplified };
        }

        private SemanticExpression SimplifySelects(SemanticExpression expression, ImmutableList<Known> known)
        {
            var preFolded = hasParentFolder is null ? expression : FoldTopDown(expression, hasParentFolder);
            return SemanticExpressionMap.MapEvaluated(preFolded, node => SimplifySelectNode(node, known));
        }

        private static SemanticExpression FoldTopDown(
            SemanticExpression expression,
            Func<SemanticExpression, SemanticExpression?> fold)
        {
            if (fold(expression) is { } folded)
            {
                return folded;
            }

            return expression switch
            {
                SemanticExpression.Binary binary =>
                    FoldTopDown(binary.Left, fold) is var l && FoldTopDown(binary.Right, fold) is var r
                    && (!ReferenceEquals(l, binary.Left) || !ReferenceEquals(r, binary.Right))
                        ? binary with { Left = l, Right = r }
                        : expression,
                SemanticExpression.Unary unary =>
                    FoldTopDown(unary.Operand, fold) is var op && !ReferenceEquals(op, unary.Operand)
                        ? unary with { Operand = op }
                        : expression,
                SemanticExpression.RuntimeIntrinsic intrinsic when !intrinsic.Arguments.IsDefaultOrEmpty =>
                    intrinsic.Arguments.Select(a => FoldTopDown(a, fold)).ToImmutableArray() is var args
                    && !args.Zip(intrinsic.Arguments).All(p => ReferenceEquals(p.First, p.Second))
                        ? intrinsic with { Arguments = args }
                        : expression,
                _ => expression
            };
        }

        private static SemanticExpression SimplifySelectNode(SemanticExpression node, ImmutableList<Known> known)
        {
            if (node is not SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var cond, var whenTrue, var whenFalse] })
            {
                return node;
            }

            if (StructuralEquality.Equal(whenTrue, whenFalse) && FlowEquivalence.IsPure(cond))
            {
                return whenTrue;
            }

            if ((Evaluate(cond) ?? Decide(cond, known)) is { } truth)
            {
                return truth ? whenTrue : whenFalse;
            }

            return node;
        }

        /// <summary>按短路求值顺序用已定下的条件判真值；判不出的部分不跳过（只在左边已定时才看右边）。</summary>
        private static bool? Decide(SemanticExpression condition, ImmutableList<Known> known)
        {
            if (known.IsEmpty)
            {
                return null;
            }

            switch (condition)
            {
                case SemanticExpression.Unary { Operator: "!" } negation when Decide(negation.Operand, known) is { } inner:
                    return !inner;
                case SemanticExpression.Binary { Operator: "&&" } both:
                    return Decide(both.Left, known) switch
                    {
                        false => false,
                        true => Decide(both.Right, known),
                        null => Lookup(condition, known)
                    };
                case SemanticExpression.Binary { Operator: "||" } either:
                    return Decide(either.Left, known) switch
                    {
                        true => true,
                        false => Decide(either.Right, known),
                        null => Lookup(condition, known)
                    };
                default:
                    return Lookup(condition, known);
            }
        }

        private static bool? Lookup(SemanticExpression condition, ImmutableList<Known> known)
        {
            for (var index = known.Count - 1; index >= 0; index--)
            {
                var fact = known[index];
                if (StructuralEquality.Equal(condition, fact.Condition))
                {
                    return fact.Value;
                }

                if (StructuralEquality.Equal(condition, StructuredStatementFactory.Negate(fact.Condition))
                    || StructuralEquality.Equal(StructuredStatementFactory.Negate(condition), fact.Condition))
                {
                    return !fact.Value;
                }
            }

            return null;
        }

        /// <summary>条件在这条路上取 <paramref name="value"/>：条件读得住（<see cref="Reads"/>）才记；真的 <c>a &amp;&amp; b</c>、假的 <c>a || b</c> 两边各记一条。</summary>
        private ImmutableList<Known> With(ImmutableList<Known> known, SemanticExpression condition, bool value)
        {
            if (!tracking || Reads(condition) is not { } reads)
            {
                return known;
            }

            known = known.Add(new Known(condition, value, reads));
            return condition switch
            {
                SemanticExpression.Binary { Operator: "&&" } both when value => With(With(known, both.Left, true), both.Right, true),
                SemanticExpression.Binary { Operator: "||" } either when !value => With(With(known, either.Left, false), either.Right, false),
                SemanticExpression.Unary { Operator: "!" } negation => With(known, negation.Operand, !value),
                _ => known
            };
        }

        /// <summary>条件读的局部 / 按值形参；读了别的（字段、调用、lambda 里提到的局部）为 null。</summary>
        private ImmutableArray<SemanticExpression>? Reads(SemanticExpression condition)
        {
            var reads = ImmutableArray.CreateBuilder<SemanticExpression>();
            bool Visit(SemanticExpression node)
            {
                switch (node)
                {
                    case SemanticExpression.Constant:
                        return true;
                    case SemanticExpression.Local local when !captured.Contains(local.Id):
                    case SemanticExpression.Parameter { Index: >= 0 } param when !ByRefParameterAccessFolding.IsByRef(param):
                        reads.Add(node);
                        return true;
                    case SemanticExpression.Field { Key.Name: "Length", Receiver: { } array }
                        when array is SemanticExpression.Local or SemanticExpression.Parameter { Index: >= 0 } && ManagedArrayType.IsArray(array.Type):
                        return Visit(array);
                    case SemanticExpression.Binary binary when Relations.Contains(binary.Operator):
                        return Visit(binary.Left) && Visit(binary.Right);
                    case SemanticExpression.Unary unary when Conversions.Contains(unary.Operator):
                        return Visit(unary.Operand);
                    default:
                        return false;
                }
            }

            return Visit(condition) && reads.Count > 0 ? reads.ToImmutable() : null;
        }

        private static ImmutableList<Known> Evaluated(ImmutableList<Known> known, SemanticExpression condition) =>
            After(known, new StructuredStatement.Semantic(new SemanticStatement.Expression(condition, condition.Evidence), condition.Evidence));

        private static ImmutableList<Known> After(ImmutableList<Known> known, StructuredStatement statement) =>
            known.IsEmpty ? known : known.RemoveAll(fact => fact.Reads.Any(read => Writes(statement, read)));

        private bool Rewrites(StructuredStatement statement, SemanticExpression condition) =>
            Reads(condition) is not { } reads || reads.Any(read => Writes(statement, read));

        private static bool Writes(StructuredStatement statement, SemanticExpression read) =>
            StructuredLocalWrites.Writes(statement, node => (node, read) switch
            {
                (SemanticExpression.Local local, SemanticExpression.Local other) => local.Id == other.Id,
                (SemanticExpression.Parameter parameter, SemanticExpression.Parameter other) => parameter.Index == other.Index,
                _ => false
            });

        /// <summary>块能不能正常落出。</summary>
        private static bool FallsThrough(StructuredStatement.Block block) =>
            StructuredContinuation.CanCompleteNormally(block);
    }

    /// <summary>条件的真值；有任何一处不是常量就是 null（短路掉的那一侧不必是常量——它根本不会求值）。</summary>
    private static bool IsNull(SemanticExpression value) =>
        value is SemanticExpression.Constant { Value: null } || SemanticConstants.TryInt64(value, out var bits) && bits == 0;

    internal static bool? Evaluate(SemanticExpression condition) =>
        condition switch
        {
            SemanticExpression.Unary { Operator: "!" } negation =>
                Evaluate(negation.Operand) is { } inner ? !inner : null,
            SemanticExpression.Binary { Operator: "&&" } both =>
                Evaluate(both.Left) switch
                {
                    false => false,
                    true => Evaluate(both.Right),
                    null => Evaluate(both.Right) == false && ConditionEvaluation.CanDiscard(both.Left)
                        ? false
                        : IsComplementaryPurePair(both.Left, both.Right)
                            ? false
                            : null
                },
            SemanticExpression.Binary { Operator: "||" } either =>
                Evaluate(either.Left) switch
                {
                    true => true,
                    false => Evaluate(either.Right),
                    null => Evaluate(either.Right) == true && ConditionEvaluation.CanDiscard(either.Left)
                        ? true
                        : IsComplementaryPurePair(either.Left, either.Right)
                            ? true
                            : null
                },
            // UnityEngine.Object 的 == / != 是调用（比的是原生对象是否还活着），LLVM 折不掉：路径上已知为 null 的局部代进来之后才看得出恒真。两个 null 总相等。
            SemanticExpression.Call
            {
                Method: { Name: "op_Equality" or "op_Inequality", DeclaringType: { Namespace: "UnityEngine", Name: "Object" } } equality,
                Arguments: [var nullLeft, var nullRight]
            } when IsNull(nullLeft) && IsNull(nullRight) => equality.Name == "op_Equality",
            // System.Type 的 == / != 是静态运算符调用（如内联 SpanHelpers.IndexOf<char> 里的 typeof(char) == typeof(byte)）：
            // 两个闭合类型字面量在编译期恒定，直接求值以消除死分支。
            SemanticExpression.Call
            {
                Method: { Name: "op_Equality" or "op_Inequality", DeclaringType: { Namespace: "System", Name: "Type" } } typeEquality,
                Arguments: [var typeLeft, var typeRight]
            } when TryTypeofEquality(typeLeft, typeRight, typeEquality.Name == "op_Equality") is { } sameType => sameType,
            SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u" } compare =>
                (compare.Operator is "==" or "!=" ? TryTypeofEquality(compare.Left, compare.Right, compare.Operator == "==") : null)
                ?? (Value(compare.Left) is { } left && Value(compare.Right) is { } right
                    ? compare.Operator switch
                    {
                        "==" => left == right,
                        "!=" => left != right,
                        "<" or "<u" => left < right,
                        "<=" or "<=u" => left <= right,
                        ">" or ">u" => left > right,
                        _ => left >= right
                    }
                    : null),
            _ => Value(condition) is { } value ? value != 0 : null
        };

    /// <summary>
    /// 两个闭合 <c>typeof(T)</c> / <c>metadata.type:T</c> 常量之间的 <c>==</c> / <c>!=</c>：
    /// 不含未实例化泛型形参（<c>T</c>、<c>!0</c>、<c>!!0</c>、<c>__Il2CppFullySharedGenericType</c>）时结果在编译期恒定，
    /// 例如内联后的 <c>SpanHelpers.IndexOf&lt;char&gt;</c> 里的 <c>typeof(char) == typeof(byte)</c> 与 <c>typeof(char) == typeof(char)</c>。
    /// </summary>
    private static bool? TryTypeofEquality(SemanticExpression leftExpr, SemanticExpression rightExpr, bool isEquality)
    {
        if (ClosedTypeLiteral(leftExpr) is not { } left
            || ClosedTypeLiteral(rightExpr) is not { } right)
        {
            return null;
        }

        var equal = string.Equals(left, right, StringComparison.Ordinal);
        return isEquality ? equal : !equal;
    }

    private static string? ClosedTypeLiteral(SemanticExpression expression)
    {
        var current = expression;
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Unary { Operator: "cast" } cast)
            {
                current = cast.Operand;
                continue;
            }

            if (current is SemanticExpression.Call
                {
                    Method: { Name: "GetTypeFromHandle", DeclaringType: { Namespace: "System", Name: "Type" } },
                    Arguments: [var handle]
                })
            {
                current = handle;
                continue;
            }

            break;
        }

        if (current is not SemanticExpression.RuntimeIntrinsic { Name: var name })
        {
            return null;
        }

        string raw;
        if (name.StartsWith("typeof:", StringComparison.Ordinal))
        {
            raw = name["typeof:".Length..];
        }
        else if (name.StartsWith("metadata.type:", StringComparison.Ordinal))
        {
            raw = name["metadata.type:".Length..];
        }
        else
        {
            return null;
        }

        if (string.IsNullOrWhiteSpace(raw)
            || raw.Contains("__Il2CppFullySharedGeneric", StringComparison.Ordinal)
            || raw.Contains('!'))
        {
            return null;
        }

        // 裸类型形参通常无命名空间/程序集前缀（如 `:T` 或 `::T`），保守只认带程序集与类型全名的闭合类型。
        var colon = raw.IndexOf(':');
        if (colon <= 0 || colon + 1 >= raw.Length)
        {
            return null;
        }

        var fullName = raw[(colon + 1)..];
        if (!fullName.Contains('.') || fullName.Contains('<'))
        {
            return null;
        }

        return fullName;
    }

    /// <summary>常量（或常量上的位宽转换）的值；要落在它的位宽的非负半区，两种符号读法才一致。</summary>
    private static long? Value(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant { Value: bool flag } => flag ? 1 : 0,
            SemanticExpression.Constant { Value: null } => 0,
            SemanticExpression.Constant constant
                when constant.Value is not string
                    && SemanticConstants.TryInt64(constant, out var bits)
                    && FitsNonNegative(bits, constant.Type) => bits,
            SemanticExpression.Unary
            {
                Operator: "truncate" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "cast"
            } converted
                when Value(converted.Operand) is { } inner && FitsNonNegative(inner, converted.Type) => inner,
            _ => null
        };

    private static bool FitsNonNegative(long value, TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Integer { Width: <= 1 } => value is 0 or 1,
            TypeConstraint.Integer { Width: < 64 } integer => value >= 0 && value < 1L << (integer.Width - 1),
            TypeConstraint.Integer or TypeConstraint.Unknown => value >= 0,
            // 引用 / 值类型上的常量只有 0（null / default）有意义。
            TypeConstraint.ManagedReference or TypeConstraint.ManagedValue => value == 0,
            _ => false
        };

    private static bool IsComplementaryPurePair(SemanticExpression left, SemanticExpression right) =>
        ConditionEvaluation.CanDiscard(left)
        && ConditionEvaluation.CanDiscard(right)
        && (StructuralEquality.Equal(StructuredStatementFactory.Negate(left), right)
            || StructuralEquality.Equal(left, StructuredStatementFactory.Negate(right)));

    private static bool HasLabel(StructuredStatement? statement) =>
        statement is not null && StructuredLabels.ContainsLabel(statement);
}
