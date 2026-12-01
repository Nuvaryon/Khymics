using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// φ 的恒等拷贝臂：<c>if (x != null) { y = x; } else { y = E; }</c>（两种极性）就是源码里的 <c>y = x ?? E</c>
/// （或 <c>if (x == null) x = E;</c>——编译器给两条路各一个 SSA 名，汇合局部 y 一臂抄 x、一臂算 E）。
/// 两臂各恰好一句、写同一个局部，一臂的值就是被判空的那个引用；E 不受限——三元 / <c>??</c> 本来就是惰性求值，
/// 与原 if/else 的求值次数一致。收成 <c>y = select(x != null, x, E)</c>，发射层写成 <c>x ?? E</c>。
/// 一臂是 x 的引用转换、另一臂是 null 时就是 castclass 本身：<c>y = (T)x</c>。
/// </summary>
public sealed class NullCoalesceAssignPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        // 整棵树里每个局部出现的次数（含赋值目标、嵌套 lambda 体）：臂里多出来的纯赋值只有在别处完全没人提到它时才能扔掉。
        var occurrences = new Dictionary<int, int>();
        StructuredExpressionMap.Map(body, expression =>
        {
            if (expression is SemanticExpression.Local local)
            {
                occurrences[local.Id] = occurrences.GetValueOrDefault(local.Id) + 1;
            }

            return expression;
        });
        var assigned = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in StructuredExpressionWalk.Semantics(body))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
            {
                if (!assigned.TryGetValue(local.Id, out var values))
                {
                    assigned[local.Id] = values = [];
                }

                values.Add(value);
            }
        }

        return new Rewriter(occurrences, assigned).RewriteBlock(body);
    }

    private sealed class Rewriter(IReadOnlyDictionary<int, int> occurrences, IReadOnlyDictionary<int, List<SemanticExpression>> assigned)
    {
        public StructuredStatement.Block RewriteBlock(StructuredStatement.Block block) =>
            StructuredStatementFactory.Block(block.Statements.Select(RewriteStatement));

        private StructuredStatement RewriteStatement(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.If conditional => TryCoalesce(conditional) ?? conditional with
                {
                    Then = RewriteBlock(conditional.Then),
                    Else = conditional.Else is null ? null : RewriteBlock(conditional.Else)
                },
                StructuredStatement.Block block => RewriteBlock(block),
                StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body) },
                StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body) },
                StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body) },
                StructuredStatement.ForEach loop => loop with { Body = RewriteBlock(loop.Body) },
                StructuredStatement.Using scope => scope with { Body = RewriteBlock(scope.Body) },
                StructuredStatement.Switch selection => selection with
                {
                    Cases = selection.Cases
                        .Select(item => item with { Body = RewriteBlock(item.Body) })
                        .ToImmutableArray(),
                    Default = RewriteBlock(selection.Default)
                },
                StructuredStatement.Try guarded => guarded with
                {
                    Body = RewriteBlock(guarded.Body),
                    Handler = RewriteBlock(guarded.Handler),
                    Catches = guarded.Catches.IsDefaultOrEmpty
                        ? guarded.Catches
                        : [.. guarded.Catches.Select(c => c with { Body = RewriteBlock(c.Body) })],
                    Finally = guarded.Finally is { } fin ? RewriteBlock(fin) : null
                },
                _ => statement
            };

        private StructuredStatement? TryCoalesce(StructuredStatement.If conditional)
        {
            if (conditional.Else is null
                || ArmAssign(conditional.Then) is not { } thenAssign
                || ArmAssign(conditional.Else) is not { } elseAssign
                || !Structuring.StructuredEquality.Same(thenAssign.Target, elseAssign.Target)
                || !TryNullTest(conditional.Condition, out var tested, out var nullIsTrue, out var notNull))
            {
                return null;
            }

            return CastOfTested(conditional, thenAssign, elseAssign, thenAssign.Target, tested, nullIsTrue, Resolved)
                ?? (thenAssign.Target is SemanticExpression.Local target ? Coalesce(conditional, thenAssign, elseAssign, target, tested, nullIsTrue, notNull) : null);
        }

        /// <summary>只赋值过一次的局部看它的值（<c>T a = (T)x; if (x != null) f = a; else f = null;</c>）。</summary>
        private SemanticExpression Resolved(SemanticExpression value)
        {
            for (var depth = 0;
                depth < 4
                    && value is SemanticExpression.Local local
                    && assigned.TryGetValue(local.Id, out var values)
                    && values is [SemanticExpression.Local or SemanticExpression.Unary { Operator: "cast" or "as" }];
                depth++)
            {
                value = values[0];
            }

            return value;
        }

        /// <summary>
        /// 臂的最后一句赋值；前面只许有别处完全没人提到的纯赋值（typeof 落局部、泛型折叠后已死的实参准备），
        /// 它们随 if 一起消失。
        /// </summary>
        private SemanticStatement.Assign? ArmAssign(StructuredStatement.Block block)
        {
            if (block.Statements.Length == 0
                || block.Statements[^1] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign last })
            {
                return null;
            }

            foreach (var statement in block.Statements[..^1])
            {
                if (statement is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local dead } leading }
                    || occurrences.GetValueOrDefault(dead.Id) != 1
                    || !IsPure(leading.Value))
                {
                    return null;
                }
            }

            return last;
        }
    }

    private static bool IsPure(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(node => node switch
        {
            SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                or SemanticExpression.Await or SemanticExpression.Dereference or SemanticExpression.ArrayElement
                or SemanticExpression.StackAlloc or SemanticExpression.Lambda => false,
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" } => false,
            SemanticExpression.Unary { Operator: "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec" or "cast" or "unbox" or "box" } => false,
            SemanticExpression.Field { IsStatic: true } => false,
            SemanticExpression.Field { IsStatic: false, Receiver: not SemanticExpression.Parameter { Index: -1 } and not { Type: TypeConstraint.ManagedValue } } => false,
            SemanticExpression.RuntimeIntrinsic { Name: var name } =>
                name.StartsWith("metadata.", StringComparison.Ordinal)
                || name is "ssa.select" or "cselect" or "Default" or "Uninitialized"
                    or "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub",
            _ => true
        });

    /// <summary>
    /// castclass 的判空：<c>if (x != null) y = (T)x; else y = null;</c>——引用类型的转换遇到 null 本来就得 null，
    /// 源码就是 <c>y = (T)x;</c>。只认裸引用比较（重载运算符的假空对象转换后不是 null）。
    /// </summary>
    private static StructuredStatement? CastOfTested(
        StructuredStatement.If conditional,
        SemanticStatement.Assign thenAssign,
        SemanticStatement.Assign elseAssign,
        SemanticExpression target,
        SemanticExpression tested,
        bool nullIsTrue,
        Func<SemanticExpression, SemanticExpression> resolved)
    {
        var (converted, fallback) = nullIsTrue
            ? (elseAssign.Value, thenAssign.Value)
            : (thenAssign.Value, elseAssign.Value);
        if (conditional.Condition is not SemanticExpression.Binary
            || !IsNull(fallback)
            || !IsPureReference(tested)
            // 臂里抄的就是 x 本身（或它的引用转换，可能早先读进了局部）：x 是 null 时值也是 null，两臂一样。
            || !(resolved(converted) is SemanticExpression.Unary { Operator: "cast" or "as", Type: TypeConstraint.ManagedReference, Operand: var operand }
                    ? Structuring.StructuredEquality.Same(resolved(operand), resolved(tested))
                    : target is not SemanticExpression.Local && Structuring.StructuredEquality.Same(resolved(converted), resolved(tested))))
        {
            return null;
        }

        var evidence = conditional.Evidence.Union(thenAssign.Evidence).Union(elseAssign.Evidence);
        return new StructuredStatement.Semantic(new SemanticStatement.Assign(target, converted, evidence), evidence);
    }

    private static StructuredStatement? Coalesce(
        StructuredStatement.If conditional,
        SemanticStatement.Assign thenAssign,
        SemanticStatement.Assign elseAssign,
        SemanticExpression.Local target,
        SemanticExpression tested,
        bool nullIsTrue,
        Func<Evidence.EvidenceSet, SemanticExpression> notNull)
    {
        if (tested.Type is not TypeConstraint.ManagedReference || !IsPureReference(tested))
        {
            return null;
        }

        // `!= null`：then 臂抄 x；`== null`：else 臂抄 x。
        var (same, fallback) = nullIsTrue
            ? (elseAssign.Value, thenAssign.Value)
            : (thenAssign.Value, elseAssign.Value);
        if (!Structuring.StructuredEquality.Same(same, tested))
        {
            return null;
        }

        var evidence = conditional.Evidence.Union(thenAssign.Evidence).Union(elseAssign.Evidence);
        var resultType = target.Type is TypeConstraint.ManagedReference ? target.Type : tested.Type;
        // 另一臂写 null（castclass 内联后 null 单走一路：ConsentMessenger.Broadcast 的 `(SpConsents)list[0]`）：`x ?? null` 就是 x。
        // 只认裸引用比较——重载运算符的假空对象判等于 null 却不是 null 引用，两臂的值不一样。
        if (IsNull(fallback) && conditional.Condition is SemanticExpression.Binary)
        {
            return new StructuredStatement.Semantic(
                new SemanticStatement.Assign(target with { Type = resultType }, tested, evidence),
                evidence);
        }

        var select = new SemanticExpression.RuntimeIntrinsic(
            "ssa.select",
            [notNull(evidence), tested, fallback],
            resultType,
            evidence);
        return new StructuredStatement.Semantic(
            new SemanticStatement.Assign(target with { Type = resultType }, select, evidence),
            evidence);
    }

    /// <summary>
    /// 判空的两种写法：裸引用比较 <c>x == null</c> / <c>x != null</c>（结果写成 <c>x ?? E</c>），
    /// 与重载运算符 <c>op_Equality(x, null)</c> / <c>op_Inequality(x, null)</c>（UnityEngine.Object 的假空：
    /// 已销毁对象与 null 相等但引用非空，不能写成 <c>??</c>，只能是 <c>op_Inequality(x, null) ? x : E</c>）。
    /// <paramref name="notNull"/> 造出"非空"那一面的条件。
    /// </summary>
    private static bool TryNullTest(
        SemanticExpression condition,
        out SemanticExpression tested,
        out bool nullIsTrue,
        out Func<Evidence.EvidenceSet, SemanticExpression> notNull)
    {
        tested = default!;
        nullIsTrue = false;
        notNull = default!;
        switch (condition)
        {
            case SemanticExpression.Binary { Operator: "==" or "!=" } comparison:
            {
                if (IsNull(comparison.Right))
                {
                    tested = comparison.Left;
                }
                else if (IsNull(comparison.Left))
                {
                    tested = comparison.Right;
                }
                else
                {
                    return false;
                }

                nullIsTrue = comparison.Operator == "==";
                var reference = tested;
                notNull = evidence => new SemanticExpression.Binary(
                    "!=",
                    reference,
                    new SemanticExpression.Constant(null, reference.Type, evidence),
                    new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
                    evidence);
                return true;
            }

            case SemanticExpression.Call { Arguments: [var left, var right] } call
                when (call.Method?.Name ?? call.DisplayName) is "op_Equality" or "op_Inequality":
            {
                if (IsNull(right))
                {
                    tested = left;
                }
                else if (IsNull(left))
                {
                    tested = right;
                }
                else
                {
                    return false;
                }

                nullIsTrue = (call.Method?.Name ?? call.DisplayName) == "op_Equality";
                var reference = tested;
                var nullConstant = new SemanticExpression.Constant(null, reference.Type, call.Evidence);
                var inequality = call.Method is { } key ? key with { Name = "op_Inequality", Token = null } : call.Method;
                notNull = _ => call with
                {
                    Method = inequality,
                    DisplayName = call.DisplayName.Replace("op_Equality", "op_Inequality", StringComparison.Ordinal),
                    Arguments = [reference, nullConstant]
                };
                return true;
            }

            default:
                return false;
        }
    }

    private static bool IsNull(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || SemanticConstants.TryInt64(expression, out var zero) && zero == 0;

    /// <summary>被判空的值要能重复求值：局部或形参（三元 <c>x != null ? x : E</c> 会读两次，不对可变堆字段重复求值）。</summary>
    private static bool IsPureReference(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Local or SemanticExpression.Parameter => true,
        _ => false
    };
}
