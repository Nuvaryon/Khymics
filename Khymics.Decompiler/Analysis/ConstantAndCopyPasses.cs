using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public sealed partial class ConstantFoldingPass : ISsaPass
{
    public string Name => "constant-fold";

    public bool Run(SsaPassContext context)
    {
        var folded = new Dictionary<OperationId, ulong>();
        foreach (var operation in context.Method.Blocks.Values
                     .SelectMany(block => block.Operations))
        {
            if (operation.Outputs.Length != 1
                || context.Constants.ContainsKey(operation.Outputs[0])
                || !TryEvaluate(context, operation, out var value))
            {
                continue;
            }

            var width = context.Method.Values[operation.Outputs[0]].Width;
            value = Mask(value, width);
            folded[operation.SourceOperation] = value;
        }

        if (folded.Count == 0)
        {
            return false;
        }

        var byValue = new Dictionary<SsaValueId, ulong>();
        foreach (var operation in context.Method.Blocks.Values.SelectMany(block => block.Operations))
        {
            if (operation.Outputs.Length == 1
                && folded.TryGetValue(operation.SourceOperation, out var foldedValue))
            {
                byValue[operation.Outputs[0]] = foldedValue;
            }
        }
        context.UpdateConstants(byValue);
        context.RewriteOperations((_, operation) =>
            folded.ContainsKey(operation.SourceOperation)
                ? SsaPassContext.FoldedConstant(operation)
                : operation);
        return true;
    }

    private static bool TryEvaluate(
        SsaPassContext context,
        SsaOperation operation,
        out ulong value) =>
        TryEvaluate(context, operation, context.Constants, out value);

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
            if (RegisterOperandModifier.TryParse(operation, out var modifier))
            {
                inputs[1] = RegisterOperandModifier.Apply(inputs[1], modifier, outputWidth);
            }
            else if (RegisterOperandModifier.Has(operation))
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
                // mneg xd, xn, xm = -(xn * xm)（ARM ARM C6.2.192）：必须在普通双操作数 Subtract 之前拦截。
                case MachineOpcode.Subtract
                    when inputs.Length == 2
                         && operation.Attributes?.GetValueOrDefault("mnemonic") == "mneg":
                    value = unchecked(0UL - (inputs[0] * inputs[1]));
                    return true;
                case MachineOpcode.Subtract when inputs.Length == 2:
                    value = unchecked(inputs[0] - inputs[1]);
                    return true;
                // msub xd, xn, xm, xa = xa − xn·xm（ARM ARM C6.2.196）。
                case MachineOpcode.Subtract
                    when inputs.Length == 3
                         && operation.Attributes?.GetValueOrDefault("mnemonic") == "msub":
                    value = unchecked(inputs[2] - (inputs[0] * inputs[1]));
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
                case MachineOpcode.Select when inputs.Length >= 3:
                    value = inputs[0] != 0 ? inputs[1] : inputs[2];
                    return true;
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
        var width = CompareWidth(context, operation, source);
        var rightRaw = inputs[1];
        if (RegisterOperandModifier.TryParse(operation, out var modifier))
        {
            rightRaw = RegisterOperandModifier.Apply(rightRaw, modifier, width);
        }
        else if (RegisterOperandModifier.Has(operation))
        {
            value = 0;
            return false;
        }

        var left = Mask(inputs[0], width);
        var right = Mask(rightRaw, width);
        var compareOp = Attribute(operation, source, "comparison-operation")?.ToLowerInvariant();
        bool result;
        if (compareOp == "add")
        {
            // cmn（ADDS）：按 ARM64 加法标志 (N, Z, C, V) 严格求值，不能简化成 left == -right 或普通减法比较。
            var sum = Mask(unchecked(left + right), width);
            var n = width > 0 && ((sum >> (width - 1)) & 1UL) != 0;
            var z = sum == 0;
            var c = width is <= 0 or >= 64
                ? left > ulong.MaxValue - right
                : unchecked(left + right) >= (1UL << width) || left > ulong.MaxValue - right;
            var sLeft = Sign(left, width);
            var sRight = Sign(right, width);
            var sSum = Sign(sum, width);
            var v = (sLeft >= 0 && sRight >= 0 && sSum < 0)
                || (sLeft < 0 && sRight < 0 && sSum >= 0);
            if (!EvaluateNzcv(predicate, n, z, c, v, out result))
            {
                value = 0;
                return false;
            }
        }
        else if (compareOp == "and")
        {
            // tst（ANDS）：N/Z 由 left & right 决定，C=0、V=0。
            var bits = left & right;
            var n = width > 0 && ((bits >> (width - 1)) & 1UL) != 0;
            var z = bits == 0;
            if (!EvaluateNzcv(predicate, n, z, c: false, v: false, out result))
            {
                value = 0;
                return false;
            }
        }
        else if (compareOp is null or "sub" or "subtract")
        {
            switch (predicate?.ToLowerInvariant())
            {
                case "eq":
                case "equal":
                    result = left == right;
                    break;
                case "ne":
                case "notequal":
                    result = left != right;
                    break;
                case "ult":
                case "lo":
                case "cc":
                    result = left < right;
                    break;
                case "ule":
                case "ls":
                    result = left <= right;
                    break;
                case "ugt":
                case "hi":
                    result = left > right;
                    break;
                case "uge":
                case "hs":
                case "cs":
                    result = left >= right;
                    break;
                case "slt":
                case "lt":
                    result = Sign(left, width) < Sign(right, width);
                    break;
                case "sle":
                case "le":
                    result = Sign(left, width) <= Sign(right, width);
                    break;
                case "sgt":
                case "gt":
                    result = Sign(left, width) > Sign(right, width);
                    break;
                case "sge":
                case "ge":
                    result = Sign(left, width) >= Sign(right, width);
                    break;
                default:
                    value = 0;
                    return false;
            }
        }
        else
        {
            value = 0;
            return false;
        }

        value = result ? 1UL : 0UL;
        return true;
    }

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

    private static int CompareWidth(SsaPassContext context, SsaOperation operation, MachineOperation? source)
    {
        var operandText = Attribute(operation, source, "operand-text")?.TrimStart();
        if (!string.IsNullOrEmpty(operandText))
        {
            if (operandText[0] is 'w' or 'W')
            {
                return 32;
            }

            if (operandText[0] is 'x' or 'X'
                || operandText.StartsWith("sp", StringComparison.OrdinalIgnoreCase))
            {
                return 64;
            }
        }

        return context.Method.Values[operation.Inputs[0]].Width;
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
