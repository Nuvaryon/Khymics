using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// <c>x?.M()</c>。机器码里 <c>?.</c> 就是一次裸的判空（<c>cbz x</c>，不走 UnityEngine.Object 的 <c>op_Inequality</c>）接着一次访问；判空和访问读的是同一个不变的值。
/// 写成 <c>if (x != null) { x.M(); }</c>、<c>(x == null) ? null : x.a</c> 只是把它拆开了。只认裸判空：比较运算符折回来的 <c>x != null</c>（调用）语义不同。
/// </summary>
internal static class CSharpNullConditional
{
    /// <summary><paramref name="condition"/> 是对纯读的裸判空：返回被判的值和判的方向（<c>!=</c> 为真）。</summary>
    public static (SemanticExpression Tested, bool NotNull)? NullTest(SemanticExpression condition, Func<SemanticExpression, TypeConstraint> typeOf) =>
        condition is SemanticExpression.Binary { Operator: var op, Left: var tested, Right: SemanticExpression.Constant zero }
        && op is "==" or "!="
        && (zero.Value is null || SemanticConstants.TryInt64(zero, out var value) && value == 0)
        && typeOf(tested) is TypeConstraint.ManagedReference { Type: var refKey }
        && (refKey is null || CSharpCoercion.IsValueType?.Invoke(refKey.Value) != true)
        && IsStableRead(tested)
            ? (tested, op == "!=")
            : null;

    private static bool IsStableRead(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Field { IsStatic: true } => true,
            SemanticExpression.Field { Receiver: { } receiver } => IsStableRead(receiver),
            // 仅允许确定无副作用的纯内联字段读 getter 折叠为 `x.Prop?.M()`；
            // 避免把两次有副作用的属性读取（如 meshFilter.mesh / Singleton.Instance）折叠成一次！
            SemanticExpression.Call { Receiver: { } receiver } call
                when (KnownPureCalls.IsPure(call) || InlinedAccessorPurity.IsPureLoad(call)) => IsStableRead(receiver),
            _ => false
        };

    /// <summary><paramref name="access"/> 是从 <paramref name="receiver"/> 起的成员访问链时，写成 <c>receiver?.…</c>；否则 null。</summary>
    public static ExpressionSyntax? Bind(ExpressionSyntax receiver, ExpressionSyntax access)
    {
        var text = receiver.ToString();
        var boundReceiver = NeedsParentheses(receiver)
            ? SyntaxFactory.ParenthesizedExpression(receiver)
            : receiver;
        // 委托直接调用（`handler(a)`）：`handler?.Invoke(a)`。
        if (access is InvocationExpressionSyntax { Expression: var callee } call && MatchesReceiver(callee, text))
        {
            return SyntaxFactory.ConditionalAccessExpression(
                boundReceiver,
                call.WithExpression(SyntaxFactory.MemberBindingExpression(SyntaxFactory.IdentifierName("Invoke"))));
        }

        return Rebound(access, text) is { } bound ? SyntaxFactory.ConditionalAccessExpression(boundReceiver, bound) : null;
    }

    private static bool NeedsParentheses(ExpressionSyntax receiver) =>
        receiver is CastExpressionSyntax
            or BinaryExpressionSyntax
            or ConditionalExpressionSyntax
            or PrefixUnaryExpressionSyntax
            or AssignmentExpressionSyntax
            or LambdaExpressionSyntax
            or AwaitExpressionSyntax
            or SwitchExpressionSyntax;

    private static bool MatchesReceiver(ExpressionSyntax candidate, string receiverText) =>
        candidate.ToString() == receiverText
        || candidate is ParenthesizedExpressionSyntax parenthesized && parenthesized.Expression.ToString() == receiverText;

    private static ExpressionSyntax? Rebound(ExpressionSyntax node, string receiver) =>
        node switch
        {
            MemberAccessExpressionSyntax member when MatchesReceiver(member.Expression, receiver) =>
                SyntaxFactory.MemberBindingExpression(member.Name),
            MemberAccessExpressionSyntax member =>
                Rebound(member.Expression, receiver) is { } inner ? member.WithExpression(inner) : null,
            InvocationExpressionSyntax call =>
                Rebound(call.Expression, receiver) is { } inner ? call.WithExpression(inner) : null,
            ElementAccessExpressionSyntax element when MatchesReceiver(element.Expression, receiver) =>
                SyntaxFactory.ElementBindingExpression(element.ArgumentList),
            ElementAccessExpressionSyntax element =>
                Rebound(element.Expression, receiver) is { } inner ? element.WithExpression(inner) : null,
            _ => null
        };
}
