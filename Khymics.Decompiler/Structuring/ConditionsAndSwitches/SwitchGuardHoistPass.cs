using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把「上界守卫 + 跳进 switch」收成先 switch、后汇合。
///
/// clang 稠密 jump table 是 <c>cmp idx, #N; b.hi default; br table</c>。
/// 归约常先发出 <c>if (idx &lt;= N) goto L; 汇合; L: switch</c>——守卫的假臂
/// 其实是表后的共享收尾，真源码没有这层 if，也没有跳到 switch 的 goto。
/// 标签只被这一处 goto 引用时，把 switch 提到汇合前面，守卫即可删掉。
/// 另一常见形状是守卫已经包住表：<c>if (idx &lt;= N) { switch(idx); }</c>。
/// 所有 case 常量都落在上界内时拆掉这层 if——越界走 default，和 <c>b.hi</c> 一样。
///
/// 判据是 AST 形状，跟 Unity / metadata / 脚本无关。
/// </summary>
public sealed class SwitchGuardHoistPass : IControlFlowRewrite
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var counts = new Dictionary<string, int>(StringComparer.Ordinal);
        CollectGotoCounts(body, counts);
        return RewriteBlock(body, counts);
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        IReadOnlyDictionary<string, int> counts)
    {
        var nested = block.Statements.Select(item => RewriteNested(item, counts)).ToList();
        var skip = new HashSet<int>();
        var output = new List<StructuredStatement>(nested.Count);
        for (var index = 0; index < nested.Count; index++)
        {
            if (skip.Contains(index))
            {
                continue;
            }

            if (TryHoist(nested, index, counts, out var selection, out var labelIndex, out var switchIndex))
            {
                output.Add(selection);
                skip.Add(labelIndex);
                skip.Add(switchIndex);
                continue;
            }

            output.Add(nested[index]);
        }

        return StructuredStatementFactory.Block(output);
    }

    private static bool TryHoist(
        IReadOnlyList<StructuredStatement> statements,
        int index,
        IReadOnlyDictionary<string, int> counts,
        out StructuredStatement.Switch selection,
        out int labelIndex,
        out int switchIndex)
    {
        selection = null!;
        labelIndex = -1;
        switchIndex = -1;
        if (statements[index] is not StructuredStatement.If
            {
                Then.Statements: [StructuredStatement.Goto jump],
                Else: null
            } guard)
        {
            return false;
        }

        if (!counts.TryGetValue(jump.TargetLabel, out var refs) || refs != 1)
        {
            return false;
        }

        for (var cursor = index + 1; cursor < statements.Count - 1; cursor++)
        {
            if (statements[cursor] is not StructuredStatement.Label label
                || label.Name != jump.TargetLabel)
            {
                continue;
            }

            if (statements[cursor + 1] is not StructuredStatement.Switch found)
            {
                return false;
            }

            // 守卫条件必须是 selector 上的无副作用比较且范围覆盖所有 case；
            // switch 与守卫之间若有非空尾巴，尾巴必须自终结且 switch 分支不能 break 落进尾巴，并且所有守卫命中值都有 case 接住（不落进 default/尾巴）。
            if (ContainsSideEffectOrCall(guard.Condition)
                || !MentionsSelector(guard.Condition, found.Selector)
                || !TryBoundOnSelector(guard.Condition, found.Selector, out var op, out var threshold, out var unsigned)
                || !CasesFitBound(found, op, threshold, unsigned)
                || !found.Default.Statements.All(IsEmptyStep))
            {
                return false;
            }

            var tail = statements.Skip(index + 1).Take(cursor - index - 1).ToArray();
            if (tail.Any(statement => !StructuredContinuation.IsInvisible(statement)))
            {
                var tailBlock = StructuredStatementFactory.Block(tail);
                if (StructuredContinuation.CanCompleteNormally(tailBlock)
                    || !CasesTransferWithoutBreakAndCoverBound(found, op, threshold, unsigned))
                {
                    return false;
                }
            }

            selection = found;
            labelIndex = cursor;
            switchIndex = cursor + 1;
            return true;
        }

        return false;
    }

    private static bool CasesTransferWithoutBreakAndCoverBound(
        StructuredStatement.Switch selection,
        string @operator,
        long threshold,
        bool unsigned)
    {
        if (!unsigned || @operator is not ("<=" or "le" or "ls" or "<" or "lt" or "lo" or "cc"))
        {
            return false;
        }

        var upper = @operator is "<" or "lt" or "lo" or "cc" ? threshold - 1 : threshold;
        if (upper < 0 || upper > 4096)
        {
            return false;
        }

        var covered = new HashSet<long>();
        foreach (var item in selection.Cases)
        {
            if (StructuredContinuation.CanCompleteNormally(item.Body) || FreeJumps.Of(item.Body.Statements).Break)
            {
                return false;
            }

            foreach (var match in item.Matches)
            {
                if (ReadConstant(match) is { } value)
                {
                    covered.Add(value);
                }
            }
        }

        for (var v = 0L; v <= upper; v++)
        {
            if (!covered.Contains(v))
            {
                return false;
            }
        }

        return true;
    }

    private static bool ContainsSideEffectOrCall(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(node => node switch
        {
            SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                or SemanticExpression.Await or SemanticExpression.Lambda or SemanticExpression.Dereference
                or SemanticExpression.AddressOf or SemanticExpression.StackAlloc or SemanticExpression.Unknown => true,
            SemanticExpression.Unary unary when
                unary.Operator is "cast" or "unbox" or "unbox_any" or "checked_cast" or "box" or "*" or "deref"
                || SemanticAliasing.IsMutatingUnary(unary)
                || SemanticAliasing.IsAddressTakenUnary(unary) => true,
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "sdiv" or "udiv" or "srem" or "urem" or "div.un" or "rem.un" } => true,
            SemanticExpression.RuntimeIntrinsic { Name: var name } =>
                name.StartsWith("call.", StringComparison.Ordinal)
                || name.StartsWith("store.", StringComparison.Ordinal)
                || name.StartsWith("atomic.", StringComparison.Ordinal)
                || name == "address_of",
            _ => false
        });

    private static bool ContainsPotentiallyThrowing(SemanticExpression expression) =>
        ContainsSideEffectOrCall(expression)
        || SemanticExpressionWalk.All(expression).Any(node => node switch
        {
            SemanticExpression.ArrayElement => true,
            SemanticExpression.Field { IsStatic: false, Receiver: not SemanticExpression.Parameter { Index: -1 } and not { Type: TypeConstraint.ManagedValue } } => true,
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Field inner } when ContainsPotentiallyThrowing(inner) => true,
            SemanticExpression.Field { IsStatic: true } => true,
            _ => false
        });

    private static bool MentionsSelector(SemanticExpression condition, SemanticExpression selector)
    {
        var stripped = Semantics.IntegerWidthMasks.PeelWidening(selector);
        return SemanticExpressionWalk.All(condition).Any(node => StructuralEquality.Equal(Semantics.IntegerWidthMasks.PeelWidening(node), stripped));
    }

    /// <summary>
    /// <c>if (selector ⋈ N) { switch(selector) }</c>（或包着它的 <c>try { switch } catch</c>）且每个 case
    /// 常量都满足 ⋈ N 时，拆掉 if。越界值不会命中任何 case，只会走 default——default 为空、if 里没有别的语句时，
    /// 和原来越界跳过整段是一回事。这是值域推理，不是控制流形状的改写，由 <see cref="SwitchBoundsGuardPass"/> 调用
    /// （放在受闸门核对的这一趟里时，闸门按路径看不出守卫多余，总把它撤回）。
    /// </summary>
    internal static bool TryUnwrapBounds(
        StructuredStatement statement,
        out List<StructuredStatement> prefix,
        out StructuredStatement inner,
        out List<StructuredStatement> suffix)
    {
        prefix = [];
        suffix = [];
        inner = null!;
        if (statement is not StructuredStatement.If
            {
                Else: null,
                Then: var then
            } guard)
        {
            return false;
        }

        var switchIndex = -1;
        StructuredStatement.Switch? selection = null;
        StructuredStatement? wrapper = null;
        for (var index = 0; index < then.Statements.Length; index++)
        {
            if (then.Statements[index] is StructuredStatement.Switch found)
            {
                switchIndex = index;
                selection = found;
                wrapper = found;
                break;
            }

            // jump table 上界 if 常包住整个 try { switch } catch。
            // 越界走 default，和 b.hi 一样，这层 if 不是源码。
            if (then.Statements[index] is StructuredStatement.Try guarded
                && FindSwitch(guarded.Body) is { } nested)
            {
                switchIndex = index;
                selection = nested;
                wrapper = guarded;
                break;
            }
        }

        if (switchIndex < 0
            || selection is null
            || wrapper is null
            || !TryBoundOnSelector(
                guard.Condition,
                selection.Selector,
                out var @operator,
                out var threshold,
                out var unsigned)
            || !CasesFitBound(selection, @operator, threshold, unsigned)
            || !selection.Default.Statements.All(IsEmptyStep)
            || !then.Statements.Where((_, index) => index != switchIndex).All(StructuredContinuation.IsInvisible)
            || wrapper is StructuredStatement.Try { Body.Statements: var guardedBody }
                && (!guardedBody.All(statement => ReferenceEquals(statement, selection) || StructuredContinuation.IsInvisible(statement))
                    // 不可把可能抛异常的 selector / 守卫条件移入 try 块内部，否则 catch 会错误拦截原本在 try 之前抛出的异常！
                    || ContainsPotentiallyThrowing(selection.Selector)
                    || ContainsPotentiallyThrowing(guard.Condition)))
        {
            return false;
        }

        prefix = then.Statements.Take(switchIndex).ToList();
        suffix = then.Statements.Skip(switchIndex + 1).ToList();
        inner = wrapper;
        return true;
    }

    /// <summary>越界值走进 default 什么也不做：只有 break 与不可见语句。</summary>
    private static bool IsEmptyStep(StructuredStatement statement) =>
        statement is StructuredStatement.Break || StructuredContinuation.IsInvisible(statement);

    private static StructuredStatement.Switch? FindSwitch(StructuredStatement.Block block)
    {
        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Switch selection)
            {
                return selection;
            }
        }

        return null;
    }

    private static bool TryBoundOnSelector(
        SemanticExpression condition,
        SemanticExpression selector,
        out string @operator,
        out long threshold,
        out bool unsigned)
    {
        @operator = "";
        threshold = 0;
        unsigned = false;
        if (condition is not SemanticExpression.Binary comparison
            || ReadConstant(comparison.Right) is not { } bound
            || !SameSelector(comparison.Left, selector))
        {
            return false;
        }

        @operator = comparison.Operator;
        threshold = bound;
        unsigned = @operator is "ls" or "lo" or "cc" or "hs" or "cs" or "hi"
            || comparison.Left.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
            || comparison.Right.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned };
        return @operator is "<=" or "le" or "ls" or "<" or "lt" or "lo" or "cc"
            or ">=" or "ge" or "hs" or "cs" or ">" or "gt" or "hi";
    }

    private static bool CasesFitBound(
        StructuredStatement.Switch selection,
        string @operator,
        long threshold,
        bool unsigned)
    {
        foreach (var item in selection.Cases)
        {
            foreach (var match in item.Matches)
            {
                if (ReadConstant(match) is not { } value
                    || !InRange(value, @operator, threshold, unsigned))
                {
                    return false;
                }
            }
        }

        return true;
    }

    private static bool InRange(long value, string @operator, long threshold, bool unsigned) =>
        @operator switch
        {
            "<=" or "le" or "ls" => unsigned ? (ulong)value <= (ulong)threshold : value <= threshold,
            "<" or "lt" or "lo" or "cc" => unsigned ? (ulong)value < (ulong)threshold : value < threshold,
            ">=" or "ge" or "hs" or "cs" => unsigned ? (ulong)value >= (ulong)threshold : value >= threshold,
            ">" or "gt" or "hi" => unsigned ? (ulong)value > (ulong)threshold : value > threshold,
            _ => false
        };

    private static bool SameSelector(SemanticExpression left, SemanticExpression right) =>
        (Peel(left), Peel(right)) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                Model.FieldKey.TokenCompatibleEquals(first.Key, second.Key)
                && first.IsStatic == second.IsStatic
                && (first.Receiver, second.Receiver) switch
                {
                    (null, null) => true,
                    ({ } leftReceiver, { } rightReceiver) =>
                        SameSelector(leftReceiver, rightReceiver),
                    _ => false
                },
            _ => false
        };

    /// <summary>
    /// 仅剥离无损扩展（零/符号扩展与枚举 .value__），绝不剥离截断转换（如 <c>(byte)x</c>），
    /// 否则 <c>if (x &lt;= 2) switch ((byte)x)</c> 拆掉守卫后 <c>x = 257</c> 会误命中 <c>case 1:</c>。
    /// </summary>
    private static SemanticExpression Peel(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Unary
            {
                Operator: "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "cast" or "truncate",
                Operand: var operand
            } unary when !IsNarrowing(unary.Type, operand.Type) => Peel(operand),
            SemanticExpression.Call
            {
                DisplayName: "op_Implicit" or "op_Explicit" or "int_convert" or "uint_convert" or "abi.return_cast",
                Arguments: [var converted]
            } call when !IsNarrowing(call.Type, converted.Type) => Peel(converted),
            SemanticExpression.Field
            {
                Key.Name: "value__",
                IsStatic: false,
                Receiver: { } receiver
            } => Peel(receiver),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "int_convert" or "uint_convert" or "abi.return_cast",
                Arguments: [var intrinsic]
            } conv when !IsNarrowing(conv.Type, intrinsic.Type) => Peel(intrinsic),
            _ => expression
        };

    private static bool IsNarrowing(TypeConstraint target, TypeConstraint source)
    {
        if (target is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue)
        {
            return false;
        }

        if (target is TypeConstraint.Integer { Width: > 0 and var dst })
        {
            if (source is TypeConstraint.Integer { Width: > 0 and var src })
            {
                return dst < src;
            }

            if (source is TypeConstraint.Enum)
            {
                return dst < 32;
            }

            if (source is TypeConstraint.Unknown)
            {
                return dst < 64;
            }
        }

        return false;
    }

    private static long? ReadConstant(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant { Value: byte value } => value,
            SemanticExpression.Constant { Value: sbyte value } => value,
            SemanticExpression.Constant { Value: short value } => value,
            SemanticExpression.Constant { Value: ushort value } => value,
            SemanticExpression.Constant { Value: int value } => value,
            SemanticExpression.Constant { Value: uint value } => value,
            SemanticExpression.Constant { Value: long value } => value,
            SemanticExpression.Constant { Value: ulong value } when value <= long.MaxValue =>
                (long)value,
            _ => null
        };

    private static StructuredStatement RewriteNested(
        StructuredStatement statement,
        IReadOnlyDictionary<string, int> counts) =>
        StructuredRewrite.MapBlocks(statement, block => RewriteBlock(block, counts));

    private static void CollectGotoCounts(
        StructuredStatement statement,
        IDictionary<string, int> counts)
    {
        if (statement is StructuredStatement.Goto jump)
        {
            counts[jump.TargetLabel] = counts.TryGetValue(jump.TargetLabel, out var seen)
                ? seen + 1
                : 1;
            return;
        }

        if (statement is StructuredStatement.Block block)
        {
            foreach (var child in block.Statements)
            {
                CollectGotoCounts(child, counts);
            }

            return;
        }

        foreach (var child in StructuredBlocks.Children(statement))
        {
            CollectGotoCounts(child, counts);
        }
    }
}
