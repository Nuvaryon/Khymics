using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public sealed partial class ConstantFoldingPass : ISsaPass
{
    public string Name => "constant-fold";

    public SsaFacts Reads => SsaFacts.Expressions | SsaFacts.Constants;

    private readonly SsaConstantSolver.Scope _scope;

    public ConstantFoldingPass() : this(SsaConstantSolver.Scope.OneLayer) { }

    internal ConstantFoldingPass(SsaConstantSolver.Scope scope) => _scope = scope;

    // 单独运行的接口保留单轮语义。默认流水线直接求所有 SSA 使用者的闭包。
    public bool Run(SsaPassContext context) =>
        SsaConstantSolver.Solve(context, _scope);

    /// <summary>按给定的常量表求一条单输出运算的值（输入都得在表里），结果按输出宽度截断。供乐观 φ 常量传播在格上求值。</summary>
    internal static bool TryEvaluateWith(
        SsaPassContext context,
        SsaOperation operation,
        IReadOnlyDictionary<SsaValueId, ulong> constants,
        out ulong value)
    {
        if (operation.Outputs.Length != 1 || !TryEvaluate(context, operation, constants, out value))
        {
            value = 0;
            return false;
        }

        value = Mask(value, context.Method.Values[operation.Outputs[0]].Width);
        return true;
    }

    private static bool TryEvaluate(
        SsaPassContext context,
        SsaOperation operation,
        IReadOnlyDictionary<SsaValueId, ulong> constants,
        out ulong value)
    {
        value = 0;
        if (operation.Opcode is MachineOpcode.Copy or MachineOpcode.Subpiece
            && operation.Attributes?.GetValueOrDefault("vector-splat") == "true")
        {
            return false;
        }

        if (!IsFoldable(operation.Opcode)
            || operation.Inputs.Any(input => !constants.ContainsKey(input)))
        {
            return false;
        }

        var inputs = operation.Inputs.Select(input => constants[input]).ToArray();
        if (!HasRequiredArity(operation.Opcode, inputs.Length))
        {
            return false;
        }

        var outputWidth = context.Method.Values[operation.Outputs[0]].Width;
        // 第二源带移位 / 扩展修饰（`add xd, xn, xm, lsl #3`）时参与运算的是修饰后的值；bic/orn/eon 再取反。
        // 修饰只写在 operand-text 里，按裸寄存器算会得出错常数。解析不了的修饰不折。
        if (operation.Opcode is MachineOpcode.Add or MachineOpcode.Subtract
                or MachineOpcode.And or MachineOpcode.Or or MachineOpcode.Xor
            && inputs.Length == 2)
        {
            if (RegisterOperandModifier.TryParse(operation, out var modifier, context.Method.Abi))
            {
                inputs[1] = RegisterOperandModifier.Apply(inputs[1], modifier, outputWidth);
            }
            else if (RegisterOperandModifier.Has(operation, context.Method.Abi))
            {
                return false;
            }

            if (operation.Attributes?.GetValueOrDefault("invert-rhs") == "true")
            {
                inputs[1] = Mask(~inputs[1], outputWidth);
            }
        }

        try
        {
            switch (operation.Opcode)
            {
                case MachineOpcode.Copy:
                case MachineOpcode.BitCast:
                case MachineOpcode.Truncate:
                // `adr/adrp` 的操作数已经是算好的绝对地址，取值就是它。不把这一步的结果记成
                // 常量，`adrp` 立的页基址就传不到下面那条 `ldr`，访存永远算不出有效地址。
                case MachineOpcode.Address:
                    value = inputs[0];
                    return true;
                case MachineOpcode.ZeroExtend:
                {
                    var inputWidth = ExtendSourceWidth(
                        operation,
                        context.SourceOf(operation),
                        context.Method.Values[operation.Inputs[0]].Width);
                    value = Mask(inputs[0], inputWidth);
                    return true;
                }
                case MachineOpcode.SignExtend:
                {
                    var inputWidth = ExtendSourceWidth(
                        operation,
                        context.SourceOf(operation),
                        context.Method.Values[operation.Inputs[0]].Width);
                    value = unchecked((ulong)Sign(inputs[0], inputWidth));
                    return true;
                }
                case MachineOpcode.Add when inputs.Length == 2:
                    value = unchecked(inputs[0] + inputs[1]);
                    return true;
                case MachineOpcode.MultiplySubtract:
                    return TryMultiplySubtract(operation, inputs, out value);
                case MachineOpcode.Subtract
                    when TryMultiplySubtract(operation, inputs, out value):
                    return true;
                case MachineOpcode.Subtract when inputs.Length == 2:
                    value = unchecked(inputs[0] - inputs[1]);
                    return true;
                case MachineOpcode.Multiply:
                    return TryMultiply(operation, inputs, out value);
                case MachineOpcode.UnsignedDivide:
                {
                    var divWidth = outputWidth > 0 ? outputWidth : context.Method.Values[operation.Inputs[0]].Width;
                    var divisor = Mask(inputs[1], divWidth);
                    if (divisor == 0)
                    {
                        return false;
                    }

                    value = Mask(inputs[0], divWidth) / divisor;
                    return true;
                }
                case MachineOpcode.SignedDivide:
                {
                    var divWidth = outputWidth > 0 ? outputWidth : context.Method.Values[operation.Inputs[0]].Width;
                    var rightSigned = Sign(inputs[1], divWidth);
                    if (rightSigned == 0)
                    {
                        return false;
                    }

                    value = unchecked((ulong)(Sign(inputs[0], divWidth) / rightSigned));
                    return true;
                }
                case MachineOpcode.And:
                    value = inputs[0] & inputs[1];
                    return true;
                case MachineOpcode.Or:
                    value = inputs[0] | inputs[1];
                    return true;
                case MachineOpcode.Xor:
                    value = inputs[0] ^ inputs[1];
                    return true;
                case MachineOpcode.ShiftLeft:
                    value = unchecked(Mask(inputs[0], outputWidth) << ShiftAmount(inputs[1], outputWidth));
                    return true;
                case MachineOpcode.LogicalShiftRight:
                    value = Mask(inputs[0], outputWidth) >> ShiftAmount(inputs[1], outputWidth);
                    return true;
                case MachineOpcode.ArithmeticShiftRight:
                {
                    var width = outputWidth > 0 ? outputWidth : context.Method.Values[operation.Inputs[0]].Width;
                    value = unchecked((ulong)(Sign(inputs[0], width)
                        >> ShiftAmount(inputs[1], width)));
                    return true;
                }
                case MachineOpcode.RotateRight:
                {
                    var width = outputWidth is > 0 and <= 64 ? outputWidth : context.Method.Values[operation.Inputs[0]].Width;
                    var rotWidth = width <= 32 ? 32 : 64;
                    var raw = Mask(inputs[0], rotWidth);
                    var amount = ShiftAmount(inputs[1], rotWidth);
                    value = amount == 0
                        ? raw
                        : Mask((raw >> amount) | (raw << (rotWidth - amount)), rotWidth);
                    return true;
                }
                case MachineOpcode.Select when inputs.Length >= 3:
                {
                    var source = context.SourceOf(operation);
                    var condition = Attribute(operation, source, "condition", "predicate");
                    bool holds;
                    if (!string.IsNullOrEmpty(condition))
                    {
                        if (!EvaluateNzcv(condition, inputs[0], out holds))
                        {
                            return false;
                        }
                    }
                    else
                    {
                        holds = inputs[0] != 0;
                    }

                    var selected = holds ? inputs[1] : inputs[2];
                    var transformKey = holds ? "true-transform" : "false-transform";
                    var transform = Attribute(operation, source, transformKey);
                    value = transform?.ToLowerInvariant() switch
                    {
                        "inc" or "increment" => unchecked(selected + 1UL),
                        "inv" or "invert" => ~selected,
                        "neg" or "negate" => unchecked(0UL - selected),
                        _ => selected
                    };
                    return true;
                }
                case MachineOpcode.Piece:
                    return TryPiece(context, operation, inputs, out value);
                case MachineOpcode.Subpiece:
                    return TrySubpiece(context, operation, inputs, out value);
                case MachineOpcode.Compare:
                    return TryCompare(context, operation, inputs, out value);
                default:
                    return false;
            }
        }
        catch (OverflowException)
        {
            value = 0;
            return false;
        }
    }

    private static bool TryPiece(
        SsaPassContext context,
        SsaOperation operation,
        IReadOnlyList<ulong> inputs,
        out ulong value)
    {
        value = 0;
        var source = context.SourceOf(operation);
        if (string.Equals(
                Attribute(source, "vector-insert"),
                "true",
                StringComparison.OrdinalIgnoreCase))
        {
            return false;
        }

        if (inputs.Count >= 2
            && string.Equals(
                Attribute(source, "preserve-other-bits"),
                "true",
                StringComparison.OrdinalIgnoreCase))
        {
            var offset = AttributeInt(source, "insert-offset");
            var insertWidth = AttributeInt(source, "insert-width");
            if (insertWidth <= 0)
            {
                insertWidth = 16;
            }

            if (offset < 0 || insertWidth > 64 || offset + insertWidth > 64)
            {
                return false;
            }

            var mask = insertWidth >= 64
                ? ulong.MaxValue
                : ((1UL << insertWidth) - 1) << offset;
            // movk 的立即数在抬升时已经按 insert-offset 移位，这里按位插入，
            // 不能按输入宽度拼接——那会把 32 位旧值推到高半。
            value = (inputs[0] & ~mask) | (inputs[1] & mask);
            return true;
        }

        var used = 0;
        for (var index = inputs.Count - 1; index >= 0; --index)
        {
            var width = context.Method.Values[operation.Inputs[index]].Width;
            if (width <= 0 || width > 64 || used + width > 64)
            {
                return false;
            }

            value |= Mask(inputs[index], width) << used;
            used += width;
        }

        return true;
    }

    private static bool TrySubpiece(
        SsaPassContext context,
        SsaOperation operation,
        IReadOnlyList<ulong> inputs,
        out ulong value)
    {
        var source = context.SourceOf(operation);
        int offset;
        if (inputs.Count > 1)
        {
            if (inputs[1] >= 8)
            {
                value = 0;
                return false;
            }

            offset = (int)inputs[1];
        }
        else
        {
            offset = AttributeInt(operation, source, "offset", "subpiece.offset");
            if (offset < 0 || offset >= 8)
            {
                value = 0;
                return false;
            }
        }

        var raw = inputs[0] >> (offset * 8);
        var elementWidth = AttributeInt(operation, source, "element-width");
        var signExtend = string.Equals(
            Attribute(operation, source, "sign-extend"),
            "true",
            StringComparison.OrdinalIgnoreCase);
        if (elementWidth is > 0 and < 64)
        {
            value = signExtend
                ? unchecked((ulong)Sign(raw, elementWidth))
                : Mask(raw, elementWidth);
            return true;
        }

        if (signExtend)
        {
            var outWidth = context.Method.Values[operation.Outputs[0]].Width;
            value = unchecked((ulong)Sign(raw, outWidth));
            return true;
        }

        value = raw;
        return true;
    }

    private static bool TryCompare(
        SsaPassContext context,
        SsaOperation operation,
        IReadOnlyList<ulong> inputs,
        out ulong value)
    {
        var source = context.SourceOf(operation);
        var predicate = Attribute(operation, source, "predicate", "condition", "compare");
        var compareKind = Attribute(operation, source, "compare-kind")?.ToLowerInvariant()
            ?? Attribute(operation, source, "mnemonic")?.ToLowerInvariant();
        var fallback = Attribute(operation, source, "nzcv-immediate");
        var conditional = fallback is not null || compareKind is "ccmp" or "ccmpe" or "ccmn" or "ccmne";
        if (conditional)
        {
            // CCMP/CCMN 的输入是旧 NZCV、左值、右值。条件只控制采用哪组标志，结果始终是四位 NZCV。
            if (inputs.Count != 3
                || !uint.TryParse(fallback, System.Globalization.NumberStyles.None,
                    System.Globalization.CultureInfo.InvariantCulture, out var immediate)
                || immediate > 15 || !EvaluateNzcv(predicate, inputs[0], out var holds))
            {
                value = 0;
                return false;
            }

            if (!holds)
            {
                value = immediate;
                return true;
            }
        }

        var first = conditional ? 1 : 0;
        var width = CompareWidth(context, operation, source, first);
        var rightRaw = inputs[first + 1];
        if (RegisterOperandModifier.TryParse(operation, out var modifier, context.Method.Abi))
        {
            rightRaw = RegisterOperandModifier.Apply(rightRaw, modifier, width);
        }
        else if (RegisterOperandModifier.Has(operation, context.Method.Abi))
        {
            value = 0;
            return false;
        }

        var left = Mask(inputs[first], width);
        var right = Mask(rightRaw, width);
        var compareOp = Attribute(operation, source, "comparison-operation")?.ToLowerInvariant();
        bool n;
        bool z;
        bool c;
        bool v;
        if (compareOp == "add" || compareKind is "cmn" or "ccmn" or "ccmne")
        {
            // cmn（ADDS）：按 ARM64 加法标志 (N, Z, C, V) 严格求值
            var sum = Mask(unchecked(left + right), width);
            n = width > 0 && ((sum >> (width - 1)) & 1UL) != 0;
            z = sum == 0;
            c = width is <= 0 or >= 64
                ? left > ulong.MaxValue - right
                : unchecked(left + right) >= (1UL << width) || left > ulong.MaxValue - right;
            var sLeft = Sign(left, width);
            var sRight = Sign(right, width);
            var sSum = Sign(sum, width);
            v = (sLeft >= 0 && sRight >= 0 && sSum < 0)
                || (sLeft < 0 && sRight < 0 && sSum >= 0);
        }
        else if (compareOp == "and" || compareKind == "tst")
        {
            // tst（ANDS）：N/Z 由 left & right 决定，C=0、V=0。
            var bits = left & right;
            n = width > 0 && ((bits >> (width - 1)) & 1UL) != 0;
            z = bits == 0;
            c = false;
            v = false;
        }
        else if (compareOp is null or "sub" or "subtract")
        {
            var diff = Mask(unchecked(left - right), width);
            n = width > 0 && ((diff >> (width - 1)) & 1UL) != 0;
            z = diff == 0;
            c = left >= right;
            var sLeft = Sign(left, width);
            var sRight = Sign(right, width);
            var sDiff = Sign(diff, width);
            v = (sLeft >= 0 && sRight < 0 && sDiff < 0)
                || (sLeft < 0 && sRight >= 0 && sDiff >= 0);
        }
        else
        {
            value = 0;
            return false;
        }

        if (conditional || string.IsNullOrEmpty(predicate))
        {
            if (conditional || inputs.Count == 2
                && compareKind is "cmp" or "cmn" or "tst" or "adds" or "subs" or "ands")
            {
                value = (n ? 8UL : 0UL) | (z ? 4UL : 0UL) | (c ? 2UL : 0UL) | (v ? 1UL : 0UL);
                return true;
            }

            value = 0;
            return false;
        }

        if (!EvaluateNzcv(predicate, n, z, c, v, out var result))
        {
            value = 0;
            return false;
        }

        value = result ? 1UL : 0UL;
        return true;
    }

    private static bool EvaluateNzcv(string? predicate, ulong flags, out bool result) =>
        EvaluateNzcv(predicate, (flags & 8) != 0, (flags & 4) != 0, (flags & 2) != 0, (flags & 1) != 0, out result);

    private static bool EvaluateNzcv(string? predicate, bool n, bool z, bool c, bool v, out bool result)
    {
        switch (predicate?.ToLowerInvariant())
        {
            case "eq":
            case "equal":
                result = z;
                return true;
            case "ne":
            case "notequal":
                result = !z;
                return true;
            case "ult":
            case "lo":
            case "cc":
                result = !c;
                return true;
            case "uge":
            case "hs":
            case "cs":
                result = c;
                return true;
            case "ugt":
            case "hi":
                result = c && !z;
                return true;
            case "ule":
            case "ls":
                result = !c || z;
                return true;
            case "slt":
            case "lt":
                result = n != v;
                return true;
            case "sge":
            case "ge":
                result = n == v;
                return true;
            case "sgt":
            case "gt":
                result = !z && n == v;
                return true;
            case "sle":
            case "le":
                result = z || n != v;
                return true;
            case "mi":
                result = n;
                return true;
            case "pl":
                result = !n;
                return true;
            case "vs":
                result = v;
                return true;
            case "vc":
                result = !v;
                return true;
            case "al":
            case "nv":
                result = true;
                return true;
            default:
                result = false;
                return false;
        }
    }

    private static int ExtendSourceWidth(SsaOperation operation, MachineOperation? source, int fallbackWidth)
    {
        var mnemonic = Attribute(operation, source, "mnemonic") ?? source?.Mnemonic;
        return mnemonic?.ToLowerInvariant() switch
        {
            "sxtb" or "uxtb" => 8,
            "sxth" or "uxth" => 16,
            "sxtw" or "uxtw" => 32,
            _ => fallbackWidth
        };
    }

    private static int CompareWidth(SsaPassContext context, SsaOperation operation, MachineOperation? source, int first)
    {
        var explicitWidth = Attribute(operation, source, "compare-width", "width");
        if (!string.IsNullOrWhiteSpace(explicitWidth)
            && int.TryParse(explicitWidth, System.Globalization.NumberStyles.Integer, System.Globalization.CultureInfo.InvariantCulture, out var parsedWidth)
            && parsedWidth > 0)
        {
            return parsedWidth;
        }

        var inputValue = context.Method.Values[operation.Inputs[first]];
        if (inputValue.Shape.Domain is MachineValueDomain.Integer or MachineValueDomain.Address
            && inputValue.Shape.ViewWidth > 0)
        {
            return inputValue.Shape.ViewWidth;
        }

        var operandText = Attribute(operation, source, "operand-text")?.TrimStart();
        if (!string.IsNullOrEmpty(operandText)
            && TargetAbiDescriptor.For(context.Method.Abi).TryGetOperandRegisterWidth(operandText) is { } regWidth)
        {
            return regWidth;
        }

        return inputValue.Width;
    }

    private static int AttributeInt(SsaOperation operation, MachineOperation? source, params string[] keys) =>
        int.TryParse(Attribute(operation, source, keys), out var result) ? result : -1;

    private static string? Attribute(SsaOperation operation, MachineOperation? source, params string[] keys)
    {
        if (operation.Attributes is not null)
        {
            foreach (var key in keys)
            {
                foreach (var pair in operation.Attributes)
                {
                    if (string.Equals(pair.Key, key, StringComparison.OrdinalIgnoreCase))
                    {
                        return pair.Value;
                    }
                }
            }
        }

        return Attribute(source, keys);
    }

}
