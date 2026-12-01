using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 拆掉包着 jump table 的上界守卫：<c>if (idx &lt;= N) { switch (idx) { … } }</c>，所有 case 都在界内、default 为空、if 里没有别的语句时，
/// 越界值原来跳过整段，现在走空 default，结果一样（clang 的 <c>cmp idx, #N; b.hi default; br table</c>，源码只有那张 switch）。
/// 判据见 <see cref="SwitchGuardHoistPass.TryUnwrapBounds"/>。这是值域推理：控制流等价闸门按路径比较、看不出守卫多余，
/// 所以单独成趟、不当作 <see cref="IControlFlowRewrite"/>（RFFragment.SetFragmentProperties 的两层守卫曾一直被撤回）。
/// </summary>
public sealed class SwitchBoundsGuardPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body);
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements.Select(RewriteNested))
        {
            if (SwitchGuardHoistPass.TryUnwrapBounds(statement, out var prefix, out var inner, out var suffix))
            {
                output.AddRange(prefix);
                output.Add(inner);
                output.AddRange(suffix);
                continue;
            }

            output.Add(statement);
        }

        return StructuredStatementFactory.Block(DropGuardsRepeatingDefault(output));
    }

    /// <summary>
    /// <c>if (x - 1 &gt; 10) { F; return; } switch (x) { case 1: … default: F; return; }</c>：越界那一臂和 default 一模一样，所有 case 值都不满足守卫——
    /// 落到 default 就是一回事，源码只有那张 switch（<c>default</c> 处理未知值，clang 把表的越界检查提到前面、又把同一份尾巴抄给守卫）。
    /// </summary>
    private static List<StructuredStatement> DropGuardsRepeatingDefault(List<StructuredStatement> statements)
    {
        var output = new List<StructuredStatement>(statements.Count);
        for (var index = 0; index < statements.Count; index++)
        {
            // 守卫和 switch 之间可以隔着各臂才赋值的局部的占位。
            var next = index + 1;
            while (next < statements.Count
                && statements[next] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized", Arguments.Length: 0 } }
                })
            {
                next++;
            }

            if (next < statements.Count
                && statements[index] is StructuredStatement.If { Else: null } guard
                && statements[next] is StructuredStatement.Switch selection
                && !selection.Default.Statements.IsEmpty
                && !FreeJumps.Of(guard.Then).Break
                && StructuredDump.Key(guard.Then) == StructuredDump.Key(selection.Default)
                && IsPure(guard.Condition)
                && selection.Cases.All(item => item.Matches.All(match => SemanticConstants.TryInt64(match, out var value)
                    && Evaluate(guard.Condition, selection.Selector, value) is 0L)))
            {
                continue;
            }

            output.Add(statements[index]);
        }

        return output;
    }

    /// <summary>把 selector 当成 value 算这个式子（比较得 1 / 0）；有说不清的东西为 null。</summary>
    private static long? Evaluate(SemanticExpression expression, SemanticExpression selector, long value)
    {
        if (StructuralEquality.Equal(expression, selector))
        {
            return value;
        }

        switch (expression)
        {
            case SemanticExpression.Constant when SemanticConstants.TryInt64(expression, out var constant):
                return constant;
            case SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "int_convert" or "uint_convert", Operand: var operand } unary:
            {
                if (Evaluate(operand, selector, value) is not { } inner)
                {
                    return null;
                }

                // 绝不可剥掉窄化转换（如 `(byte)x == 0` 对 x = 256 求值为真而非假），必须按目标整数位宽与符号精确截断/扩展。
                return unary.Type switch
                {
                    TypeConstraint.Integer { Width: 8, Signedness: Signedness.Unsigned } => (byte)inner,
                    TypeConstraint.Integer { Width: 8, Signedness: Signedness.Signed } => (sbyte)inner,
                    TypeConstraint.Integer { Width: 16, Signedness: Signedness.Unsigned } => (ushort)inner,
                    TypeConstraint.Integer { Width: 16, Signedness: Signedness.Signed } => (short)inner,
                    TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned } => (uint)inner,
                    TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed } => (int)inner,
                    TypeConstraint.Integer { Width: 64 } => inner,
                    TypeConstraint.Integer { Width: 1 } => inner != 0 ? 1L : 0L,
                    TypeConstraint.Enum => (int)inner,
                    _ when unary.Operator is "zero_extend" or "sign_extend" => inner,
                    _ => null
                };
            }
            case SemanticExpression.Unary { Operator: "!", Operand: var negated }:
                return Evaluate(negated, selector, value) is { } truth ? (truth == 0 ? 1 : 0) : null;
            case SemanticExpression.Binary binary:
                if (Evaluate(binary.Left, selector, value) is not { } left || Evaluate(binary.Right, selector, value) is not { } right)
                {
                    return null;
                }

                var unsigned = binary.Left.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                    || binary.Right.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                    || binary.Operator.EndsWith('u');
                var is32Bit = binary.Type is TypeConstraint.Integer { Width: 32 }
                    || (binary.Left.Type is TypeConstraint.Integer { Width: <= 32 }
                        && binary.Right.Type is TypeConstraint.Integer { Width: <= 32 });
                var op = binary.Operator.EndsWith('u') ? binary.Operator[..^1] : binary.Operator;
                return op switch
                {
                    "+" => is32Bit
                        ? (unsigned ? unchecked((uint)((uint)left + (uint)right)) : unchecked((int)left + (int)right))
                        : unchecked(left + right),
                    "-" => is32Bit
                        ? (unsigned ? unchecked((uint)((uint)left - (uint)right)) : unchecked((int)left - (int)right))
                        : unchecked(left - right),
                    ">" => (unsigned
                        ? (is32Bit ? (uint)left > (uint)right : (ulong)left > (ulong)right)
                        : (is32Bit ? (int)left > (int)right : left > right)) ? 1 : 0,
                    ">=" => (unsigned
                        ? (is32Bit ? (uint)left >= (uint)right : (ulong)left >= (ulong)right)
                        : (is32Bit ? (int)left >= (int)right : left >= right)) ? 1 : 0,
                    "<" => (unsigned
                        ? (is32Bit ? (uint)left < (uint)right : (ulong)left < (ulong)right)
                        : (is32Bit ? (int)left < (int)right : left < right)) ? 1 : 0,
                    "<=" => (unsigned
                        ? (is32Bit ? (uint)left <= (uint)right : (ulong)left <= (ulong)right)
                        : (is32Bit ? (int)left <= (int)right : left <= right)) ? 1 : 0,
                    "==" => (is32Bit ? (uint)left == (uint)right : left == right) ? 1 : 0,
                    "!=" => (is32Bit ? (uint)left != (uint)right : left != right) ? 1 : 0,
                    _ => null
                };
            default:
                return null;
        }
    }

    private static bool IsPure(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Field field => !field.IsStatic && (field.Receiver is null || IsPure(field.Receiver)),
            SemanticExpression.Unary unary =>
                unary.Operator is not ("++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec" or "unbox" or "box")
                && (unary.Operator != "cast" || unary.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum)
                && IsPure(unary.Operand),
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" } => false,
            SemanticExpression.Binary binary => IsPure(binary.Left) && IsPure(binary.Right),
            SemanticExpression.Call call => InlinedAccessorPurity.IsPureLoad(call) && call.Receiver is { } receiver && IsPure(receiver),
            _ => false
        };

    private static StructuredStatement RewriteNested(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block => RewriteBlock(block),
            StructuredStatement.If conditional => conditional with
            {
                Then = RewriteBlock(conditional.Then),
                Else = conditional.Else is { } otherwise ? RewriteBlock(otherwise) : null
            },
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.ForEach loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.Using resource => resource with { Body = RewriteBlock(resource.Body) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = RewriteBlock(item.Body) })],
                Default = RewriteBlock(selection.Default)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body),
                Handler = RewriteBlock(guarded.Handler)
            },
            _ => statement
        };
}
