using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 结构化之后摊平 il2cpp 插入的空引用检查。
///
/// codegen 在成员访问前写 <c>if (obj == null) raise_null_reference()</c>。
/// 语义层 <see cref="ImplicitCheckFolding"/> 只在失败边仍是 throw helper 时删除；结构化之后
/// 还剩 <c>if (obj != null) { obj.Foo(); … } else { throw }</c>。C# 的 <c>obj.Foo()</c>
/// 自己会抛 <c>NullReferenceException</c>，去掉这层 if 求值位置不变。
///
/// 判据：条件是与 null / 0 比较的对象，失败边是编译器的失败路径（throw helper，外加 spill），
/// 另一臂里第一句非物化语句把同一对象当调用或字段接收者。失败边为空的不是检查：
/// <c>if (obj != null) { obj.Foo(); }</c> 在 obj 为 null 时什么都不做、接着往下走，那是用户自己的判空，
/// 去掉就成了无条件调用。Else 只有赋值没有 throw、第一句是无关调用的，也都不动。
/// </summary>
public sealed class StructuredImplicitNullCheckPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body, new StructuredLiveness(body));
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block, StructuredLiveness liveness)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        var statements = block.Statements;
        for (var index = 0; index < statements.Length; index++)
        {
            var original = statements[index];
            var rewritten = RewriteNested(original, liveness);
            if (rewritten is StructuredStatement.If guard
                && TryNullCompare(guard.Condition, out var receiver, out var whenNull)
                && StructuredCompilerCheck.IsCompilerFailPath(whenNull ? guard.Then : guard.Else))
            {
                var success = whenNull ? guard.Else : guard.Then;
                if (success is not null && BlockLeadsWithReceiverUse(success, receiver))
                {
                    output.AddRange(success.Statements);
                    continue;
                }

                // 访问移到了汇合点，只能连同不会被读到的寄存器赋值一起删除检查。
                if ((success is null || IsSpillOnly(success, original, liveness))
                    && FindReceiverUse(statements, index + 1, receiver))
                {
                    continue;
                }
            }

            output.Add(rewritten);
        }

        return StructuredStatementFactory.Block(output);
    }

    private static StructuredStatement RewriteNested(StructuredStatement statement, StructuredLiveness liveness) =>
        StructuredRewrite.MapBlocks(statement, child => RewriteBlock(child, liveness));

    private static bool FindReceiverUse(
        ImmutableArray<StructuredStatement> statements,
        int start,
        SemanticExpression checkedObject)
    {
        for (var index = start; index < statements.Length; index++)
        {
            var next = statements[index];
            if (IsMaterialization(next, checkedObject))
            {
                continue;
            }

            return LeadsWithReceiverUse(next, checkedObject);
        }

        return false;
    }

    /// <summary>
    /// 去掉检查之后，对象为 null 时第一件可观察的事仍是在它上面调用 / 读字段（C# 在那里抛同一个 NullReferenceException）。
    /// 内层 if：条件本身就把它当接收者，或者条件是纯的、两臂第一句都这样用它。只有一臂用、或者前面还有别的调用，
    /// 对象为 null 时原来抛、去掉之后不抛或先做了别的事（<c>if (value as JProperty != null) { ((JProperty)value).Value… }</c>
    /// 里条件对 null 安全、只有一臂用）。
    /// </summary>
    private static bool LeadsWithReceiverUse(StructuredStatement statement, SemanticExpression receiver) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => UsesAsReceiver(semantic.Statement, receiver),
            StructuredStatement.Block nested => BlockLeadsWithReceiverUse(nested, receiver),
            StructuredStatement.If inner => UsesAsReceiver(inner.Condition, receiver) || EveryArmLeadsWithReceiverUse(inner, receiver),
            _ => false
        };

    /// <summary>条件已定（常量）只看会走的那一臂；否则条件要纯、两臂都得先用它。</summary>
    private static bool EveryArmLeadsWithReceiverUse(StructuredStatement.If inner, SemanticExpression receiver)
    {
        if (!ConditionEvaluation.CanDiscard(inner.Condition))
        {
            return false;
        }

        if (StructuredConstantConditionPass.Evaluate(inner.Condition) is { } taken)
        {
            return taken
                ? BlockLeadsWithReceiverUse(inner.Then, receiver)
                : inner.Else is { } otherwise && BlockLeadsWithReceiverUse(otherwise, receiver);
        }

        return inner.Else is { } elseArm
            && BlockLeadsWithReceiverUse(inner.Then, receiver)
            && BlockLeadsWithReceiverUse(elseArm, receiver);
    }

    private static bool BlockLeadsWithReceiverUse(
        StructuredStatement.Block block,
        SemanticExpression receiver)
    {
        foreach (var statement in block.Statements)
        {
            if (IsMaterialization(statement, receiver))
            {
                continue;
            }

            return LeadsWithReceiverUse(statement, receiver);
        }

        return false;
    }

    private static bool IsMaterialization(StructuredStatement statement, SemanticExpression receiver) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } local, Value: var value
            }
        }
        && !SemanticExpressionWalk.All(receiver).Any(node => node is SemanticExpression.Local use && use.Id == local.Id)
        && (SemanticAbi.IsPlaceholder(value) || ConditionEvaluation.CanDiscard(value));

    private static bool TryNullCompare(
        SemanticExpression condition,
        out SemanticExpression checkedObject,
        out bool whenNull)
    {
        checkedObject = condition;
        whenNull = false;
        if (condition is SemanticExpression.Unary { Operator: "!" } unary)
        {
            condition = StructuredStatementFactory.Negate(unary.Operand);
        }

        if (condition is not SemanticExpression.Binary { Operator: "==" or "eq" or "!=" or "ne" } binary)
        {
            return false;
        }

        whenNull = binary.Operator is "==" or "eq";

        if (StructuredCompilerCheck.IsNullLike(binary.Right)
            && IsObjectLike(binary.Left))
        {
            checkedObject = binary.Left;
            return true;
        }

        if (StructuredCompilerCheck.IsNullLike(binary.Left)
            && IsObjectLike(binary.Right))
        {
            checkedObject = binary.Right;
            return true;
        }

        return false;
    }

    private static bool IsSpillOnly(StructuredStatement.Block block, StructuredStatement originalGuard, StructuredLiveness liveness)
    {
        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Block nested)
            {
                if (!IsSpillOnly(nested, originalGuard, liveness))
                {
                    return false;
                }

                continue;
            }

            if (statement is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } local } assign
                }
                || !ConditionEvaluation.CanDiscard(assign.Value)
                || liveness.LiveAfter(originalGuard, local.Id))
            {
                return false;
            }
        }

        return true;
    }

    private static bool IsObjectLike(SemanticExpression expression) =>
        expression.Type is TypeConstraint.ManagedReference or TypeConstraint.Unknown or TypeConstraint.NativePointer
        && ConditionEvaluation.CanDiscard(expression) && ConditionEvaluation.CanRemember(expression);

    private static bool UsesAsReceiver(SemanticStatement statement, SemanticExpression receiver)
    {
        var mayThrowOrCall = false;
        return statement switch
        {
            SemanticStatement.Assign assign =>
                UsesTargetAsReceiver(assign.Target, assign.Value, receiver, ref mayThrowOrCall),
            SemanticStatement.Expression expr =>
                GuaranteedUsesAsReceiver(expr.Value, receiver, ref mayThrowOrCall),
            SemanticStatement.Return { Value: { } val } =>
                GuaranteedUsesAsReceiver(val, receiver, ref mayThrowOrCall),
            SemanticStatement.Throw thrown =>
                GuaranteedUsesAsReceiver(thrown.Value, receiver, ref mayThrowOrCall),
            _ => false
        };
    }

    private static bool UsesAsReceiver(SemanticExpression expression, SemanticExpression receiver)
    {
        var mayThrowOrCall = false;
        return GuaranteedUsesAsReceiver(expression, receiver, ref mayThrowOrCall);
    }

    private static bool UsesTargetAsReceiver(
        SemanticExpression target,
        SemanticExpression value,
        SemanticExpression receiver,
        ref bool mayThrowOrCall)
    {
        switch (target)
        {
            case SemanticExpression.Local:
                return GuaranteedUsesAsReceiver(value, receiver, ref mayThrowOrCall);
            case SemanticExpression.Field { IsStatic: false, Receiver: { } fieldReceiver }:
                if (GuaranteedUsesAsReceiver(fieldReceiver, receiver, ref mayThrowOrCall))
                {
                    return true;
                }

                if (mayThrowOrCall)
                {
                    return false;
                }

                if (GuaranteedUsesAsReceiver(value, receiver, ref mayThrowOrCall))
                {
                    return true;
                }

                if (mayThrowOrCall)
                {
                    return false;
                }

                return SemanticDefinitions.StructurallyEqual(fieldReceiver, receiver);
            case SemanticExpression.ArrayElement element:
                if (GuaranteedUsesAsReceiver(element.Array, receiver, ref mayThrowOrCall) || mayThrowOrCall)
                {
                    return !mayThrowOrCall;
                }

                if (GuaranteedUsesAsReceiver(element.Index, receiver, ref mayThrowOrCall) || mayThrowOrCall)
                {
                    return !mayThrowOrCall;
                }

                if (element.Second is { } second
                    && (GuaranteedUsesAsReceiver(second, receiver, ref mayThrowOrCall) || mayThrowOrCall))
                {
                    return !mayThrowOrCall;
                }

                if (!element.ExtraIndices.IsDefaultOrEmpty)
                {
                    foreach (var extra in element.ExtraIndices)
                    {
                        if (GuaranteedUsesAsReceiver(extra, receiver, ref mayThrowOrCall) || mayThrowOrCall)
                        {
                            return !mayThrowOrCall;
                        }
                    }
                }

                return GuaranteedUsesAsReceiver(value, receiver, ref mayThrowOrCall);
            case SemanticExpression.Dereference deref:
                if (GuaranteedUsesAsReceiver(deref.Pointer, receiver, ref mayThrowOrCall) || mayThrowOrCall)
                {
                    return !mayThrowOrCall;
                }

                mayThrowOrCall = true;
                return false;
            default:
                return false;
        }
    }

    private static bool GuaranteedUsesAsReceiver(
        SemanticExpression expression,
        SemanticExpression receiver,
        ref bool mayThrowOrCall)
    {
        switch (expression)
        {
            case SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter:
                return false;

            case SemanticExpression.Field { IsStatic: false, Receiver: { } fieldReceiver }:
                if (GuaranteedUsesAsReceiver(fieldReceiver, receiver, ref mayThrowOrCall))
                {
                    return true;
                }

                if (mayThrowOrCall)
                {
                    return false;
                }

                if (SemanticDefinitions.StructurallyEqual(fieldReceiver, receiver))
                {
                    return true;
                }

                if (fieldReceiver.Type is not TypeConstraint.ManagedValue)
                {
                    mayThrowOrCall = true;
                }

                return false;

            case SemanticExpression.Field { IsStatic: true }:
                mayThrowOrCall = true;
                return false;

            case SemanticExpression.Call call:
                if (call.Receiver is { } callReceiver)
                {
                    if (GuaranteedUsesAsReceiver(callReceiver, receiver, ref mayThrowOrCall))
                    {
                        return true;
                    }

                    if (mayThrowOrCall)
                    {
                        return false;
                    }
                }

                foreach (var arg in call.Arguments)
                {
                    if (GuaranteedUsesAsReceiver(arg, receiver, ref mayThrowOrCall))
                    {
                        return true;
                    }

                    if (mayThrowOrCall)
                    {
                        return false;
                    }
                }

                if (call.Receiver is { } recv && SemanticDefinitions.StructurallyEqual(recv, receiver))
                {
                    return true;
                }

                mayThrowOrCall = true;
                return false;

            case SemanticExpression.Binary { Operator: "&&" or "||" or "??" } shortCircuit:
                if (GuaranteedUsesAsReceiver(shortCircuit.Left, receiver, ref mayThrowOrCall))
                {
                    return true;
                }

                mayThrowOrCall = true;
                return false;

            case SemanticExpression.Binary binary:
                if (GuaranteedUsesAsReceiver(binary.Left, receiver, ref mayThrowOrCall))
                {
                    return true;
                }

                if (mayThrowOrCall)
                {
                    return false;
                }

                if (binary.Operator is "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un"
                    && binary.Type is not TypeConstraint.Float)
                {
                    if (GuaranteedUsesAsReceiver(binary.Right, receiver, ref mayThrowOrCall))
                    {
                        return true;
                    }

                    mayThrowOrCall = true;
                    return false;
                }

                return GuaranteedUsesAsReceiver(binary.Right, receiver, ref mayThrowOrCall);

            case SemanticExpression.Unary unary:
                if (GuaranteedUsesAsReceiver(unary.Operand, receiver, ref mayThrowOrCall))
                {
                    return true;
                }

                if (SemanticAliasing.IsMutatingUnary(unary)
                    || SemanticAliasing.IsAddressTakenUnary(unary)
                    || unary.Operator is "cast" or "unbox" or "unbox_any" or "checked_cast" or "box" or "deref" or "*")
                {
                    mayThrowOrCall = true;
                }

                return false;

            case SemanticExpression.RuntimeIntrinsic select when SemanticSubstitution.IsSelect(select.Name) && select.Arguments.Length > 0:
                if (GuaranteedUsesAsReceiver(select.Arguments[0], receiver, ref mayThrowOrCall))
                {
                    return true;
                }

                mayThrowOrCall = true;
                return false;

            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var arg in intrinsic.Arguments)
                {
                    if (GuaranteedUsesAsReceiver(arg, receiver, ref mayThrowOrCall))
                    {
                        return true;
                    }

                    if (mayThrowOrCall)
                    {
                        return false;
                    }
                }

                if (!SemanticAliasing.IsPureIntrinsicForAliasing(intrinsic) || SemanticAliasing.IsCallIntrinsic(intrinsic))
                {
                    mayThrowOrCall = true;
                }

                return false;

            case SemanticExpression.NewObject created:
                foreach (var arg in created.Arguments)
                {
                    if (GuaranteedUsesAsReceiver(arg, receiver, ref mayThrowOrCall))
                    {
                        return true;
                    }

                    if (mayThrowOrCall)
                    {
                        return false;
                    }
                }

                mayThrowOrCall = true;
                return false;

            case SemanticExpression.ArrayElement element:
                if (GuaranteedUsesAsReceiver(element.Array, receiver, ref mayThrowOrCall))
                {
                    return true;
                }

                if (mayThrowOrCall)
                {
                    return false;
                }

                if (GuaranteedUsesAsReceiver(element.Index, receiver, ref mayThrowOrCall))
                {
                    return true;
                }

                if (mayThrowOrCall)
                {
                    return false;
                }

                if (element.Second is { } second)
                {
                    if (GuaranteedUsesAsReceiver(second, receiver, ref mayThrowOrCall))
                    {
                        return true;
                    }

                    if (mayThrowOrCall)
                    {
                        return false;
                    }
                }

                if (!element.ExtraIndices.IsDefaultOrEmpty)
                {
                    foreach (var extra in element.ExtraIndices)
                    {
                        if (GuaranteedUsesAsReceiver(extra, receiver, ref mayThrowOrCall))
                        {
                            return true;
                        }

                        if (mayThrowOrCall)
                        {
                            return false;
                        }
                    }
                }

                mayThrowOrCall = true;
                return false;

            default:
                mayThrowOrCall = true;
                return false;
        }
    }
}
