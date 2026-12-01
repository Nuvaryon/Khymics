using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// <c>awaiter.IsCompleted</c> 被内联（UniTask 的 <c>source != null &amp;&amp; source.GetStatus(token) == Pending</c>）时，状态机折回之后还留着判断：
/// <c>r = null; if (task.source != null &amp;&amp; …) { r = await task; }</c>。同步完成的那条路（<c>GetResult</c> 同样内联）是 await 自己的一部分，留着就成了完成时 r 为 null。
/// 条件只读 await 的那颗值类型任务上的东西（它的字段是私有的，源码写不了）时，这个 if 就是 await 本身：写回 <c>r = await task;</c>，同步那条臂、前面给 r 的占位都不要了。
/// </summary>
public sealed class StructuredAwaitGuardPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return StructuredExpressionWalk.All(body).Any(node => node is SemanticExpression.Await) ? Block(body) : body;
    }

    private static StructuredStatement.Block Block(StructuredStatement.Block block)
    {
        var changed = false;
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var original in block.Statements)
        {
            var statement = StructuredRewrite.MapChildren(original, JumpScope.Root(null), (child, _) => Block(child));
            changed |= !ReferenceEquals(statement, original);
            if (statement is StructuredStatement.If { Then.Statements: [StructuredStatement.Semantic { Statement: var inside } awaited] } conditional
                && AwaitedTask(inside) is { } task
                && OnlyReads(conditional.Condition, task)
                && IsDroppableSyncElseArm(conditional.Else, inside, task))
            {
                // 前面那句 `r = null` 只是给同步那条路的占位。
                if (inside is SemanticStatement.Assign { Target: SemanticExpression.Local result }
                    && output.Count > 0
                    && output[^1] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local earlier, Value: var seed } }
                    && earlier.Id == result.Id
                    && (seed is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" } || seed is SemanticExpression.Constant constant && (constant.Value is null || SemanticConstants.TryInt64(constant, out var bits) && bits == 0)))
                {
                    output.RemoveAt(output.Count - 1);
                }

                output.Add(awaited);
                changed = true;
                continue;
            }

            output.Add(statement);
        }

        return changed ? block with { Statements = [.. output] } : block;
    }

    private static SemanticExpression.Local? AwaitedTask(SemanticStatement statement) =>
        (statement switch
        {
            SemanticStatement.Assign { Value: SemanticExpression.Await await } => await,
            SemanticStatement.Expression { Value: SemanticExpression.Await await } => await,
            _ => null
        }) is { Expression: SemanticExpression.Local { Type: TypeConstraint.ManagedValue } task }
            ? task
            : null;

    /// <summary>
    /// 同步完成臂（else）只能包含纯读取 <paramref name="task"/> 并写入同一个 await 结果局部的赋值（或不可见语句），
    /// 绝不删除带任意调用、静态/堆字段写、新对象分配或写入其它局部的用户 else 分支！
    /// </summary>
    private static bool IsDroppableSyncElseArm(
        StructuredStatement.Block? elseBlock,
        SemanticStatement awaitedStatement,
        SemanticExpression.Local task)
    {
        if (elseBlock is null)
        {
            return true;
        }

        var resultLocalId = awaitedStatement is SemanticStatement.Assign { Target: SemanticExpression.Local result }
            ? result.Id
            : (int?)null;
        foreach (var item in elseBlock.Statements)
        {
            if (StructuredContinuation.IsInvisible(item))
            {
                continue;
            }

            if (item is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                }
                || resultLocalId is null
                || target.Id != resultLocalId.Value
                || !OnlyReads(value, task, allowConstantOnly: true))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 白名单校验：表达式只能是对该值类型任务 <paramref name="task"/> 的无副作用协议检查（局部本身、实例字段、常量、纯比较/逻辑/位运算、
    /// 以及已知的 awaiter 协议查询 <c>get_IsCompleted</c>/<c>GetStatus</c>/<c>UnsafeGetStatus</c>/<c>GetResult</c>）。
    /// 严格禁止任意用户调用（如 <c>if (ShouldAwait(vt))</c>）、静态字段访问、对象/数组分配、数组索引与带副作用运算！
    /// </summary>
    private static bool OnlyReads(SemanticExpression expression, SemanticExpression.Local task, bool allowConstantOnly = false)
    {
        var sawTask = false;
        if (!Check(expression, task, ref sawTask))
        {
            return false;
        }

        return allowConstantOnly || sawTask;

        static bool Check(SemanticExpression expr, SemanticExpression.Local task, ref bool sawTask)
        {
            switch (expr)
            {
                case SemanticExpression.Constant:
                    return true;
                case SemanticExpression.Local local:
                    if (local.Id != task.Id)
                    {
                        return false;
                    }

                    sawTask = true;
                    return true;
                case SemanticExpression.Field { IsStatic: false, Receiver: { } receiver }:
                    return Check(receiver, task, ref sawTask);
                case SemanticExpression.Unary { Operator: not ("++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec") } unary:
                    return Check(unary.Operand, task, ref sawTask);
                case SemanticExpression.Binary { Operator: not ("/" or "%" or "/u" or "%u") } binary:
                    return Check(binary.Left, task, ref sawTask) && Check(binary.Right, task, ref sawTask);
                case SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" or "load.unknown" or "load.compound_part" or "ssa.select" or "cselect" } intrinsic:
                    foreach (var arg in intrinsic.Arguments)
                    {
                        if (!Check(arg, task, ref sawTask))
                        {
                            return false;
                        }
                    }

                    return true;
                case SemanticExpression.Call { Receiver: { } receiver } call
                    when IsAwaiterProtocolQuery(call):
                    if (!Check(receiver, task, ref sawTask))
                    {
                        return false;
                    }

                    foreach (var arg in call.Arguments)
                    {
                        if (!Check(arg, task, ref sawTask))
                        {
                            return false;
                        }
                    }

                    return true;
                default:
                    return false;
            }
        }
    }

    private static bool IsAwaiterProtocolQuery(SemanticExpression.Call call)
    {
        if (call.InlinedAccessor == InlinedAccessorKind.Getter && call.Arguments.IsEmpty)
        {
            return true;
        }

        var name = call.Method?.Name ?? call.DisplayName;
        var dot = name.LastIndexOf('.');
        var simple = dot >= 0 ? name[(dot + 1)..] : name;
        return simple is "get_IsCompleted" or "IsCompleted" or "GetStatus" or "UnsafeGetStatus" or "GetResult" or "get_Result";
    }
}
