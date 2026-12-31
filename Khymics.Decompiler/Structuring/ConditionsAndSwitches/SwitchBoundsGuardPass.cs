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
            // 守卫和 switch 之间可以隔着各臂才赋值的局部的占位（条件不读它们）。
            var next = index + 1;
            var skippedLocals = new HashSet<int>();
            while (next < statements.Count
                && statements[next] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local placeholderLocal, Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized", Arguments.Length: 0 } }
                })
            {
                skippedLocals.Add(placeholderLocal.Id);
                next++;
            }

            if (next < statements.Count
                && statements[index] is StructuredStatement.If { Else: null } guard
                && statements[next] is StructuredStatement.Switch selection
                && !selection.Default.Statements.IsEmpty
                && !StructuredContinuation.CanCompleteNormally(guard.Then)
                && !StructuredLabels.ContainsLabel(guard.Then)
                && !FreeJumps.Of(guard.Then).Break
                && (skippedLocals.Count == 0
                    || !SemanticExpressionWalk.All(guard.Condition).OfType<SemanticExpression.Local>().Any(l => skippedLocals.Contains(l.Id)))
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

    private static TypeConstraint.Integer? UnwrapInteger(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer integer => integer,
        TypeConstraint.Enum { Underlying: var underlying } => underlying,
        _ => null
    };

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
                return UnwrapInteger(expression.Type) switch
                {
                    { Width: 8, Signedness: Signedness.Unsigned } => (byte)constant,
                    { Width: 8, Signedness: Signedness.Signed } => (sbyte)constant,
                    { Width: 16, Signedness: Signedness.Unsigned } => (ushort)constant,
                    { Width: 16, Signedness: Signedness.Signed } => (short)constant,
                    { Width: 32, Signedness: Signedness.Unsigned } => (uint)constant,
                    { Width: 32, Signedness: Signedness.Signed } => (int)constant,
                    { Width: 1 } => constant != 0 ? 1L : 0L,
                    _ => constant
                };
            case SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "int_convert" or "uint_convert", Operand: var operand } unary:
            {
                if (Evaluate(operand, selector, value) is not { } inner)
                {
                    return null;
                }

                if (unary.Operator is "zero_extend" or "uint_convert")
                {
                    inner = UnwrapInteger(operand.Type) switch
                    {
                        { Width: 8 } => (byte)inner,
                        { Width: 16 } => (ushort)inner,
                        { Width: 32 } => (uint)inner,
                        { Width: 1 } => inner != 0 ? 1L : 0L,
                        _ => inner
                    };
                }
                else if (unary.Operator == "sign_extend")
                {
                    inner = UnwrapInteger(operand.Type) switch
                    {
                        { Width: 8 } => (sbyte)inner,
                        { Width: 16 } => (short)inner,
                        { Width: 32 } => (int)inner,
                        { Width: 1 } => inner != 0 ? 1L : 0L,
                        _ => inner
                    };
                }

                // 绝不可剥掉窄化转换（如 `(byte)x == 0` 对 x = 256 求值为真而非假），必须按目标整数位宽与符号精确截断/扩展。
                return UnwrapInteger(unary.Type) switch
                {
                    { Width: 8, Signedness: Signedness.Unsigned } => (byte)inner,
                    { Width: 8, Signedness: Signedness.Signed } => (sbyte)inner,
                    { Width: 16, Signedness: Signedness.Unsigned } => (ushort)inner,
                    { Width: 16, Signedness: Signedness.Signed } => (short)inner,
                    { Width: 32, Signedness: Signedness.Unsigned } => (uint)inner,
                    { Width: 32, Signedness: Signedness.Signed } => (int)inner,
                    { Width: 64 } => inner,
                    { Width: 1 } => inner != 0 ? 1L : 0L,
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

                var lt = UnwrapInteger(binary.Left.Type);
                var rt = UnwrapInteger(binary.Right.Type);
                var bt = UnwrapInteger(binary.Type);
                var op = binary.Operator.EndsWith('u') ? binary.Operator[..^1] : binary.Operator;
                bool unsigned;
                bool is32Bit;
                if (binary.Operator.EndsWith('u'))
                {
                    unsigned = true;
                    is32Bit = bt is { Width: 32 }
                        || (lt is { Width: <= 32 } && rt is { Width: <= 32 });
                }
                else if ((lt is { Width: 64, Signedness: Signedness.Signed } && rt is { Width: 64, Signedness: Signedness.Unsigned })
                    || (rt is { Width: 64, Signedness: Signedness.Signed } && lt is { Width: 64, Signedness: Signedness.Unsigned }))
                {
                    return null;
                }
                else if (lt is { Width: 64, Signedness: Signedness.Unsigned } && rt is { Width: < 64, Signedness: Signedness.Signed })
                {
                    if (right < 0)
                    {
                        return null;
                    }

                    unsigned = true;
                    is32Bit = false;
                }
                else if (rt is { Width: 64, Signedness: Signedness.Unsigned } && lt is { Width: < 64, Signedness: Signedness.Signed })
                {
                    if (left < 0)
                    {
                        return null;
                    }

                    unsigned = true;
                    is32Bit = false;
                }
                else if ((lt is { Width: 64, Signedness: Signedness.Unsigned } && rt is { Width: < 64, Signedness: Signedness.Unsigned })
                    || (rt is { Width: 64, Signedness: Signedness.Unsigned } && lt is { Width: < 64, Signedness: Signedness.Unsigned }))
                {
                    unsigned = true;
                    is32Bit = false;
                }
                else if (lt is { Width: >= 32, Signedness: Signedness.Unsigned }
                    && rt is { Width: >= 32, Signedness: Signedness.Unsigned })
                {
                    unsigned = true;
                    is32Bit = lt.Width == 32 && rt.Width == 32;
                }
                else if ((lt is { Width: 32, Signedness: Signedness.Unsigned } && rt is { Width: <= 32 })
                    || (rt is { Width: 32, Signedness: Signedness.Unsigned } && lt is { Width: <= 32 }))
                {
                    if (op is "+" or "-" && bt is { Width: 32, Signedness: Signedness.Unsigned })
                    {
                        unsigned = true;
                        is32Bit = true;
                    }
                    else
                    {
                        // uint vs int/byte/short promotes to signed 64-bit long in C#.
                        unsigned = false;
                        is32Bit = false;
                    }
                }
                else
                {
                    // Sub-32-bit unsigned types (byte/ushort) promote to signed int when compared/combined with signed int.
                    unsigned = false;
                    is32Bit = op is "+" or "-"
                        ? bt is { Width: 32 }
                            || (lt is { Width: <= 32 } && rt is { Width: <= 32 })
                        : (lt is null or { Width: <= 32 }) && (rt is null or { Width: <= 32 });
                }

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
            SemanticExpression.Constant => true,
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Field field => !field.IsStatic && (field.Receiver is null || IsPure(field.Receiver)),
            SemanticExpression.Unary unary =>
                !SemanticAliasing.IsMutatingUnary(unary)
                && !SemanticAliasing.IsAddressTakenUnary(unary)
                && unary.Operator is not ("unbox" or "unbox_any" or "checked_cast" or "box" or "*" or "deref")
                && (unary.Operator != "cast" || unary.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum)
                && IsPure(unary.Operand),
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" } div =>
                div.Operator is "/" or "%" or "div" or "rem" && div.Type is TypeConstraint.Float && IsPure(div.Left) && IsPure(div.Right),
            SemanticExpression.Binary binary => IsPure(binary.Left) && IsPure(binary.Right),
            SemanticExpression.Call call => InlinedAccessorPurity.IsPureLoad(call) && call.Receiver is { } receiver && IsPure(receiver),
            _ => false
        };

    private static StructuredStatement RewriteNested(StructuredStatement statement) =>
        StructuredRewrite.MapBlocks(statement, RewriteBlock);
}
