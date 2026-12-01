namespace Khymics.Decompiler.Ir;

/// <summary>
/// 调用破坏的 caller-saved、以及本方法从未写入的实参寄存器。
/// 发射层单独成句时丢掉；结构化看「下一句」时同样跳过。
/// 文案是本仓库 lowering 的标记，跟 Unity / metadata 版本无关。
/// </summary>
internal static class SemanticAbi
{
    public static bool IsPlaceholder(SemanticExpression expression) =>
        IsCallerSaved(expression) || IsUnboundLiveIn(expression);

    public static bool IsCallerSaved(SemanticExpression expression) =>
        expression is SemanticExpression.Unknown unknown
        && unknown.Reason.StartsWith("调用破坏了 caller-saved", StringComparison.Ordinal);

    public static bool IsUnboundLiveIn(SemanticExpression expression) =>
        expression is SemanticExpression.Unknown unknown
        && unknown.Reason.StartsWith("未绑定的 SSA live-in ", StringComparison.Ordinal);

    public static bool IsPlaceholderStatement(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign { Value: { } value } => IsPlaceholder(value),
            SemanticStatement.Expression { Value: { } value } => IsPlaceholder(value),
            _ => false
        };

    public static bool IsCallerSavedStatement(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign { Value: { } value } => IsCallerSaved(value),
            SemanticStatement.Expression { Value: { } value } => IsCallerSaved(value),
            _ => false
        };

    /// <summary>
    /// AAPCS64 多出来的整型寄存器残留：未绑定 / caller-saved 先被整宽掩码
    /// （<c>and wN, wN, #0xffffffff</c>）或与 0 比较，再塞进调用尾部。
    /// il2cpp 2020–6000 都这样用 W 寄存器传 bool/int。
    /// 裸的占位不收——那可能是丢失的枚举 / 对象，不能当多余实参删。
    /// </summary>
    public static bool IsRegisterResidue(SemanticExpression expression) =>
        IsRegisterResidue(expression, IsPlaceholder);

    public static bool IsRegisterResidue(
        SemanticExpression expression,
        Func<SemanticExpression, bool> isPlaceholder)
    {
        ArgumentNullException.ThrowIfNull(isPlaceholder);
        expression = PeelIntegerConvert(expression);
        if (IsBooleanTest(expression, out var tested))
        {
            return IsRegisterResidue(tested, isPlaceholder)
                || isPlaceholder(PeelIntegerConvert(tested))
                    && tested.Type is not TypeConstraint.Enum;
        }

        return TryWidthMaskOperand(expression, out var masked)
            && isPlaceholder(PeelIntegerConvert(masked));
    }

    public static SemanticExpression PeelIntegerConvert(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary
            {
                Operator: "sign_extend" or "zero_extend" or "truncate"
                    or "int_convert" or "uint_convert" or "cast",
                Operand: var inner
            })
        {
            expression = inner;
        }

        return expression;
    }

    public static bool TryWidthMaskOperand(
        SemanticExpression expression,
        out SemanticExpression operand)
    {
        operand = expression;
        if (expression is not SemanticExpression.Binary { Operator: "&" } binary)
        {
            return false;
        }

        if (IsWidthMaskConstant(binary.Right))
        {
            operand = binary.Left;
            return true;
        }

        if (IsWidthMaskConstant(binary.Left))
        {
            operand = binary.Right;
            return true;
        }

        return false;
    }

    public static bool IsWidthMaskConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } raw }
        && TryUInt64(raw, out var bits)
        && bits is 0xFFul or 0xFFFFul or 0xFFFFFFFFul;

    private static bool IsBooleanTest(
        SemanticExpression expression,
        out SemanticExpression operand)
    {
        operand = expression;
        if (expression is SemanticExpression.Unary { Operator: "!", Operand: var negated })
        {
            operand = negated;
            return true;
        }

        if (expression is not SemanticExpression.Binary
            {
                Operator: "==" or "!=" or "eq" or "ne"
            } binary)
        {
            return false;
        }

        if (IsIntegerZero(binary.Right))
        {
            operand = binary.Left;
            return true;
        }

        if (IsIntegerZero(binary.Left))
        {
            operand = binary.Right;
            return true;
        }

        return false;
    }

    private static bool IsIntegerZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } raw }
        && TryUInt64(raw, out var bits)
        && bits == 0;

    private static bool TryUInt64(object raw, out ulong bits)
    {
        switch (raw)
        {
            case ulong unsigned:
                bits = unsigned;
                return true;
            case long signed when signed >= 0:
                bits = (ulong)signed;
                return true;
            case uint unsigned:
                bits = unsigned;
                return true;
            case int signed when signed >= 0:
                bits = (uint)signed;
                return true;
            case ushort unsigned:
                bits = unsigned;
                return true;
            case short signed when signed >= 0:
                bits = (ushort)signed;
                return true;
            case byte unsigned:
                bits = unsigned;
                return true;
            default:
                bits = 0;
                return false;
        }
    }
}
