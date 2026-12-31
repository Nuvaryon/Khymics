using Khymics.Decompiler.Evidence;

namespace Khymics.Decompiler.Ir;

/// <summary>
/// 调用破坏的 caller-saved、以及本方法从未写入的实参寄存器。
/// 发射层单独成句时丢掉；结构化看「下一句」时同样跳过。
/// 优先识别结构化 <see cref="UnknownKind"/>/<see cref="SemanticExpression.Unknown.Register"/>，
/// 仅在 <see cref="UnknownKind.Unspecified"/> 时兼容历史中文文案。
/// </summary>
internal static class SemanticAbi
{
    private const string LegacyCallerSavedPrefix = "调用破坏了 caller-saved";
    private const string LegacyCallerSavedRegPrefix = "调用破坏了 caller-saved 寄存器";
    private const string LegacyUnboundLiveInPrefix = "未绑定的 SSA live-in ";
    private const string LegacyUndefinedLocalPrefix = "未定义局部值 ";

    public static bool IsUndefinedLocal(SemanticExpression expression) =>
        expression is SemanticExpression.Unknown unknown
        && (unknown.Kind == UnknownKind.UndefinedLocal
            || unknown.Kind == UnknownKind.Unspecified && unknown.Register is null
                && unknown.Reason.StartsWith(LegacyUndefinedLocalPrefix, StringComparison.Ordinal)
                && int.TryParse(unknown.Reason.AsSpan(LegacyUndefinedLocalPrefix.Length),
                    System.Globalization.NumberStyles.None, System.Globalization.CultureInfo.InvariantCulture, out _));

    public static bool IsPlaceholder(SemanticExpression expression) =>
        IsCallerSaved(expression) || IsUnboundLiveIn(expression);

    public static bool IsCallerSaved(SemanticExpression expression) =>
        expression is SemanticExpression.Unknown unknown
        && (unknown.Kind == UnknownKind.CallerSavedClobber
            || (unknown.Kind == UnknownKind.Unspecified
                && unknown.Reason.StartsWith(LegacyCallerSavedPrefix, StringComparison.Ordinal)));

    public static bool IsUnboundLiveIn(SemanticExpression expression) =>
        expression is SemanticExpression.Unknown unknown
        && (unknown.Kind == UnknownKind.UnboundLiveIn
            || (unknown.Kind == UnknownKind.Unspecified
                && unknown.Reason.StartsWith(LegacyUnboundLiveInPrefix, StringComparison.Ordinal)));

    public static bool TryGetRegister(SemanticExpression expression, out string? register)
    {
        if (expression is not SemanticExpression.Unknown unknown)
        {
            register = null;
            return false;
        }

        if (!string.IsNullOrWhiteSpace(unknown.Register))
        {
            register = unknown.Register;
            return true;
        }

        if (unknown.Kind == UnknownKind.Unspecified)
        {
            if (unknown.Reason.StartsWith(LegacyCallerSavedRegPrefix, StringComparison.Ordinal))
            {
                var suffix = unknown.Reason[LegacyCallerSavedRegPrefix.Length..].Trim();
                if (!string.IsNullOrEmpty(suffix))
                {
                    register = suffix;
                    return true;
                }
            }
            else if (unknown.Reason.StartsWith(LegacyUnboundLiveInPrefix, StringComparison.Ordinal))
            {
                var rest = unknown.Reason[LegacyUnboundLiveInPrefix.Length..].Trim();
                var hash = rest.IndexOf('#');
                var reg = (hash >= 0 ? rest[..hash] : rest).Trim();
                if (!string.IsNullOrEmpty(reg))
                {
                    register = reg;
                    return true;
                }
            }
        }

        register = null;
        return false;
    }

    public static SemanticExpression.Unknown CallerSavedClobber(
        string register,
        ulong? address,
        TypeConstraint type,
        EvidenceSet evidence,
        string? reason = null) =>
        new(reason ?? $"{LegacyCallerSavedRegPrefix} {register}", address, type, evidence)
        {
            Kind = UnknownKind.CallerSavedClobber,
            Register = register
        };

    public static SemanticExpression.Unknown UnboundLiveIn(
        string register,
        int version,
        ulong? address,
        TypeConstraint type,
        EvidenceSet evidence,
        string? reason = null) =>
        new(reason ?? $"{LegacyUnboundLiveInPrefix}{register}#{version}", address, type, evidence)
        {
            Kind = UnknownKind.UnboundLiveIn,
            Register = register,
            LiveInVersion = version
        };

    public static bool TryGetEntryRegister(SemanticExpression.Unknown unknown, out string? register)
    {
        register = null;
        if (unknown.PendingReturnWordOf.HasValue || !IsUnboundLiveIn(unknown) || !TryGetRegister(unknown, out register))
        {
            return false;
        }

        if (unknown.LiveInVersion is { } version)
        {
            return version == 0;
        }
        var hash = unknown.Reason.IndexOf('#');
        return hash < 0 || unknown.Reason.AsSpan(hash).SequenceEqual("#0");
    }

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
    public static bool IsRegisterResidue(SemanticExpression expression, int pointerSize = 8) =>
        IsRegisterResidue(expression, IsPlaceholder, pointerSize);

    public static bool IsRegisterResidue(
        SemanticExpression expression,
        Func<SemanticExpression, bool> isPlaceholder,
        int pointerSize = 8)
    {
        ArgumentNullException.ThrowIfNull(isPlaceholder);
        expression = PeelIntegerConvert(expression);
        if (IsBooleanTest(expression, out var tested))
        {
            return IsRegisterResidue(tested, isPlaceholder, pointerSize)
                || isPlaceholder(PeelIntegerConvert(tested))
                    && tested.Type is not TypeConstraint.Enum;
        }

        return TryWidthMaskOperand(expression, out var masked, pointerSize)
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
        out SemanticExpression operand,
        int pointerSize = 8)
    {
        operand = expression;
        if (expression is not SemanticExpression.Binary { Operator: "&" } binary)
        {
            return false;
        }

        if (IsWidthMaskConstant(binary.Right, pointerSize))
        {
            operand = binary.Left;
            return true;
        }

        if (IsWidthMaskConstant(binary.Left, pointerSize))
        {
            operand = binary.Right;
            return true;
        }

        return false;
    }

    public static bool IsWidthMaskConstant(SemanticExpression expression, int pointerSize = 8) =>
        expression is SemanticExpression.Constant { Value: { } raw }
        && TryUInt64(raw, out var bits)
        && (pointerSize == 4
            ? bits is 0xFFul or 0xFFFFul
            : bits is 0xFFul or 0xFFFFul or 0xFFFFFFFFul);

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
