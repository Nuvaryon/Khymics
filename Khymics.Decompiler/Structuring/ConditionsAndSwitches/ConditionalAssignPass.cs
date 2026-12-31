using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把无分支的条件赋值写回 <c>if</c>。
///
/// 源码里的 <c>if (c) n++;</c> 被编译器做成了 <c>cinc</c>——一条不跳转的指令，
/// 归约出来是 <c>n = c ? n + 1 : n</c>。两者语义相同，但后者读起来像在算什么，
/// 而它其实只是个条件自增；<c>n = c ? n + 1 : n</c> 这种"某一侧就是自己"的三元式，
/// 在源码里从来不会有人这么写。
///
/// 判据是有一侧与赋值目标是同一处存储：那一侧什么也没做，整句就只在另一侧生效。
/// </summary>
public sealed class ConditionalAssignPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body);
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block) =>
        StructuredStatementFactory.Block(block.Statements.Select(RewriteStatement));

    private static StructuredStatement RewriteStatement(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => Split(semantic),
            StructuredStatement.Block block => RewriteBlock(block),
            StructuredStatement.If conditional => ValueOrItsNull(conditional with
            {
                Then = RewriteBlock(conditional.Then),
                Else = conditional.Else is null ? null : RewriteBlock(conditional.Else)
            }),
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

    /// <summary>
    /// <c>if (x != null) t = x; else t = null;</c> 就是 <c>t = x</c>：写进引用数组之前的类型检查只有非空才做，折掉之后两臂只差这一点（<c>array[1] = font</c>）。
    /// </summary>
    private static StructuredStatement ValueOrItsNull(StructuredStatement.If conditional)
    {
        if (conditional is not
            {
                Condition: SemanticExpression.Binary { Operator: "==" or "!=" } test,
                Then.Statements: [StructuredStatement.Semantic { Statement: SemanticStatement.Assign then } kept],
                Else.Statements: [StructuredStatement.Semantic { Statement: SemanticStatement.Assign otherwise } other]
            }
            || !StructuralEquality.Equal(then.Target, otherwise.Target)
            || test.Right is not SemanticExpression.Constant { Value: null or 0L or 0UL or 0 })
        {
            return conditional;
        }

        var (whenPresent, whenNull) = test.Operator == "!=" ? (then, otherwise) : (otherwise, then);
        return IsPureAndNonThrowing(test.Left)
            && TargetIsNonThrowing(whenPresent.Target)
            && StructuralEquality.Equal(whenPresent.Value, test.Left)
            && test.Left.Type is TypeConstraint.ManagedReference
            && whenNull.Value is SemanticExpression.Constant { Value: null or 0L or 0UL or 0 }
                ? test.Operator == "!=" ? kept : other
                : conditional;
    }

    private static StructuredStatement Split(StructuredStatement.Semantic semantic)
    {
        if (semantic.Statement is not SemanticStatement.Assign
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select",
                    Arguments: [var condition, var whenTrue, var whenFalse]
                }
            } assign
            || !ConditionMergePass.IsBooleanValued(condition)
            || !TargetIsNonThrowing(assign.Target))
        {
            return semantic;
        }

        if (SameStorage(assign.Target, whenFalse))
        {
            return Guarded(semantic, assign, condition, whenTrue);
        }

        return SameStorage(assign.Target, whenTrue)
            ? Guarded(
                semantic,
                assign,
                new SemanticExpression.Unary(
                    "!",
                    condition,
                    condition.Type,
                    condition.Evidence),
                whenFalse)
            : semantic;
    }

    private static StructuredStatement Guarded(
        StructuredStatement.Semantic semantic,
        SemanticStatement.Assign assign,
        SemanticExpression condition,
        SemanticExpression value) =>
        new StructuredStatement.If(
            condition,
            StructuredStatementFactory.Block(
            [
                semantic with { Statement = assign with { Value = value } }
            ]),
            null,
            semantic.Evidence);

    /// <summary>
    /// 两个表达式指的是不是同一处存储。局部按编号认，字段按键与接收者认——同一个字段读回来
    /// 的表达式是两个不同的节点，但存储是一处。
    /// </summary>
    private static bool SameStorage(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                Model.FieldKey.TokenCompatibleEquals(first.Key, second.Key)
                && first.IsStatic == second.IsStatic
                && (first.Receiver is null && second.Receiver is null
                    || first.Receiver is { } left2 && second.Receiver is { } right2
                        && SameStorage(left2, right2)),
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.ArrayElement first, SemanticExpression.ArrayElement second) =>
                SameStorage(first.Array, second.Array)
                && StructuralEquality.Equal(first.Index, second.Index)
                && ((first.Second is null && second.Second is null)
                    || (first.Second is { } s1 && second.Second is { } s2 && StructuralEquality.Equal(s1, s2)))
                && first.ExtraIndices.Length == second.ExtraIndices.Length
                && first.ExtraIndices.Zip(second.ExtraIndices, StructuralEquality.Equal).All(eq => eq),
            _ => false
        };

    internal static bool IsPureAndNonThrowing(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(node => node switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef } param
                when !ByRefParameterAccessFolding.IsByRef(param) => true,
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" } binary =>
                binary.Operator is "/" or "%" or "div" or "rem"
                && binary.Type is TypeConstraint.Float,
            SemanticExpression.Binary => true,
            SemanticExpression.Unary unary =>
                !SemanticAliasing.IsMutatingUnary(unary)
                && !SemanticAliasing.IsAddressTakenUnary(unary)
                && unary.Operator is not ("cast" or "unbox" or "unbox_any" or "box" or "deref" or "*" or "checked_cast"),
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: -1 } } => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } } => true,
            _ => false
        });

    /// <summary>
    /// 目标地址本身不可能抛异常（局部、非 byref 形参、this 字段、值类型栈字段）：
    /// 否则 <c>obj.f = c ? v : obj.f</c> 改写成 <c>if (c) obj.f = v;</c> 会在 <c>obj == null &amp;&amp; !c</c> 时吞掉 NRE。
    /// </summary>
    private static bool TargetIsNonThrowing(SemanticExpression target) =>
        target switch
        {
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef } param
                when !ByRefParameterAccessFolding.IsByRef(param) => true,
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: -1 } } => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } recv } => TargetIsNonThrowing(recv),
            _ => false
        };
}
