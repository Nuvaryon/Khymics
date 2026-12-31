using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 整宽相与是空操作。ARM64 取 <c>char</c> / <c>ushort</c> / <c>byte</c> 要靠
/// <c>and w8, w0, #0xffff</c> 一类立即数截位；值本来就是那个宽度的无符号数时，
/// 这一步什么也没改。
///
/// 有符号数不算：符号扩展过的值被截位会真的改掉。普通 <c>int &amp; 0xFFFF</c>
/// 也是截位，不能收。字符还要能顺着 <c>get_Chars</c> / <c>IsCharacter</c>
/// 认出来——GPR 里类型常被抬成 i32。
/// </summary>
internal static class IntegerWidthMasks
{
    public static SemanticExpression? TryPeel(
        SemanticExpression expression,
        Func<SemanticExpression, bool>? isCharacter = null)
    {
        if (expression is not SemanticExpression.Binary { Operator: "&" } binary)
        {
            return null;
        }

        isCharacter ??= IsCharacterAccess;
        if (TryMaskedOperand(binary.Left, binary.Right, binary.Type, isCharacter) is { } left)
        {
            return left;
        }

        if (TryMaskedOperand(binary.Right, binary.Left, binary.Type, isCharacter) is { } right)
        {
            return right;
        }

        return null;
    }

    public static bool IsCharacterAccess(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Integer { IsCharacter: true }
        || expression is SemanticExpression.Call call
            && (string.Equals(call.DisplayName, "get_Chars", StringComparison.Ordinal)
                || string.Equals(call.Method?.Name, "get_Chars", StringComparison.Ordinal));

    public static bool IsCharacterLike(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        IReadOnlySet<int>? characterLocals = null)
    {
        var seen = new HashSet<int>();
        var current = PeelWidening(expression);
        while (true)
        {
            if (IsCharacterAccess(current)
                || current is SemanticExpression.Local local
                    && characterLocals is not null
                    && characterLocals.Contains(local.Id))
            {
                return true;
            }

            if (TryPeel(current, candidate => IsCharacterAccess(PeelWidening(candidate)))
                is { } peeled)
            {
                current = PeelWidening(peeled);
                continue;
            }

            if (current is not SemanticExpression.Local next
                || !seen.Add(next.Id)
                || definitions is null
                || !definitions.TryGetValue(next.Id, out var definition))
            {
                return false;
            }

            current = PeelWidening(definition);
        }
    }

    public static SemanticExpression PeelWidening(SemanticExpression expression)
    {
        while (true)
        {
            switch (expression)
            {
                case SemanticExpression.Unary unary when IsIntegerWidening(unary.Operator)
                    && unary.Operator != "truncate"
                    && !(unary.Type is TypeConstraint.Integer nTarget && unary.Operand.Type is TypeConstraint.Integer nSource && nTarget.Width < nSource.Width)
                    && !IsSignReinterpretation(unary):
                    expression = unary.Operand;
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: { } name,
                    Arguments.Length: 1
                } intrinsic when IsIntegerWidening(name):
                    expression = intrinsic.Arguments[0];
                    continue;
                default:
                    return expression;
            }
        }
    }

    private static SemanticExpression? TryMaskedOperand(
        SemanticExpression operand,
        SemanticExpression mask,
        TypeConstraint resultType,
        Func<SemanticExpression, bool> isCharacter)
    {
        if (mask is not SemanticExpression.Constant { Value: { } raw }
            || MaskValue(raw) is not { } bits)
        {
            return null;
        }

        var inner = PeelWidening(operand);
        if (isCharacter(inner) && bits == 0xFFFF)
        {
            return inner;
        }

        if (inner.Type is TypeConstraint.Integer
            {
                Signedness: Signedness.Unsigned,
                Width: var width and > 0 and < 64,
                IsCharacter: var character
            }
            && bits == (1UL << (character ? 16 : width)) - 1)
        {
            return inner;
        }

        // 窄有符号整数（sbyte / short）按自身位宽截掩码并提升到更宽整数（如 `short & 65535` 在 i32 中）：
        // 等价于同宽无符号重解释 `(ushort)s` / `(byte)sb`，不能直接剥掉掩码（否则负数符号扩展高位全 1）。
        if (inner.Type is TypeConstraint.Integer
            {
                Signedness: Signedness.Signed,
                Width: (8 or 16) and var signedWidth,
                IsCharacter: false
            }
            && bits == (1UL << signedWidth) - 1
            && resultType is TypeConstraint.Integer { Width: var outerWidth }
            && outerWidth > signedWidth)
        {
            return new SemanticExpression.Unary(
                "cast",
                inner,
                new TypeConstraint.Integer(signedWidth, Signedness.Unsigned, inner.Evidence, IsCharacter: false),
                inner.Evidence);
        }

        // 32 位里证得出非负的量（数组 / 字符串长度、集合个数）按 64 位用：`ldr w8, [arr, #24]` 再 `uxtw`，
        // 零扩展和符号扩展是同一个数，掩码只是寄存器宽度的痕迹（`(verts.Length & 4294967295L) - 1` 就是 `verts.Length - 1`）。
        if (bits == 0xFFFFFFFF && inner.Type is TypeConstraint.Integer { Width: <= 32 } && IsNonNegativeCount(inner))
        {
            return inner;
        }

        return null;
    }

    /// <summary>长度 / 个数一类按定义就非负的 32 位量：数组的 Length 字段，BCL 字符串 / 集合的 Length / Count 取值器。</summary>
    public static bool IsNonNegativeCount(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.Field { Key.Name: "Length", Receiver.Type: var owner } => ManagedArrayType.IsArray(owner),
            SemanticExpression.Call { Receiver: { } receiver, Arguments.IsDefaultOrEmpty: true, Method: { Name: "get_Length" or "get_Count" } method } =>
                IsKnownCountOwner(receiver, method),
            _ => false
        };

    private static bool IsKnownCountOwner(SemanticExpression receiver, Model.MethodKey method)
    {
        var key = receiver.Type switch
        {
            TypeConstraint.ManagedReference reference => reference.Type,
            TypeConstraint.ManagedValue managedValue => managedValue.Type,
            _ => method.DeclaringType
        };

        return key is { } typeKey
            && Model.TypeKey.IsCoreLibAssembly(typeKey.Assembly)
            && (typeKey.Namespace == "System" && typeKey.Name is "String" or "Array" or "Span`1" or "ReadOnlySpan`1" or "Memory`1" or "ReadOnlyMemory`1"
                || typeKey.Namespace.StartsWith("System.Collections", StringComparison.Ordinal));
    }

    public static ulong? MaskValue(object value) => value switch
    {
        char character => character,
        byte number => number,
        ushort number => number,
        uint number => number,
        ulong number => number,
        sbyte number => number >= 0 ? (ulong)number : null,
        short number => number >= 0 ? (ulong)number : null,
        int number => number >= 0 ? (ulong)number : null,
        long number => number >= 0 ? (ulong)number : null,
        _ => null
    };

    private static bool IsIntegerWidening(string name) =>
        name is "int_convert" or "uint_convert" or "cast"
            or "zero_extend" or "sign_extend" or "truncate"
            or "op_Implicit" or "op_Explicit";

    /// <summary>
    /// 同宽换有无符号的窄整数转换（<c>(ushort)version</c>：窄读的扩展方式与字段类型不一致时降层写的）不是加宽，
    /// 剥掉它，加宽时的零扩展就成了符号扩展。
    /// </summary>
    public static bool IsSignReinterpretation(SemanticExpression.Unary unary) =>
        unary.Operator == "cast"
        && unary.Type is TypeConstraint.Integer { Width: 8 or 16, Signedness: var to and not Signedness.Unknown } target
        && unary.Operand.Type is TypeConstraint.Integer { Signedness: var from and not Signedness.Unknown } source
        && source.Width == target.Width
        && from != to;
}
