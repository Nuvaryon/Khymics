using System.Globalization;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Dynamic;

internal sealed partial class MachineExecutionContext
{
    public bool TryLoad(
        MachineOperation operation,
        IReadOnlyList<EvaluatedValue> inputs)
    {
        if (!TryAddress(operation, inputs, out var address, out var addressExpression)
            || operation.Outputs.Length == 0)
        {
            return false;
        }

        var pair = IsTrue(operation, "pair");
        var destinationCount = pair ? 2 : 1;
        var totalSize = GetSize(
            operation,
            _method.Values.GetValueOrDefault(operation.Outputs[0])?.Width ?? 0,
            pair);
        var elementSize = pair ? totalSize / 2 : totalSize;
        if (elementSize is <= 0 or > 8 || operation.Outputs.Length < destinationCount)
        {
            return false;
        }

        for (var index = 0; index < destinationCount; index++)
        {
            if (!SafeNumerics.TryAddUInt64(address, (ulong)(index * elementSize), out var elementAddress))
            {
                return false;
            }
            if (!_memory.TryRead(elementAddress, elementSize, out var rawValue)
                || !_budget.ConsumeTraceEntries(1)
                || !_method.Values.TryGetValue(operation.Outputs[index], out var output)
                || !EvaluatedValue.IsSupportedWidth(output.Width))
            {
                return false;
            }

            var extendedValue = ExtendLoad(operation, rawValue, elementSize, output.Width);
            var location = BehaviorDigestBuilder.NormalizeAddress(_request, elementAddress);
            var expression = $"load{elementSize}({location})";
            _accesses.Add(new(
                operation.Address,
                elementAddress,
                elementSize,
                MemoryAccessKind.Read,
                rawValue,
                expression));
            _values[operation.Outputs[index]] =
                EvaluatedValue.Create(extendedValue, output.Width, expression);
        }

        WriteBack(operation, inputs, destinationCount, addressExpression);
        return _budget.FailureReason is null;
    }

    public bool TryStore(
        MachineOperation operation,
        IReadOnlyList<EvaluatedValue> inputs)
    {
        if (!TryAddress(operation, inputs, out var address, out var addressExpression))
        {
            return false;
        }

        var pair = IsTrue(operation, "pair");
        var valueCount = pair ? 2 : 1;
        var addressIndex = AttributeInt(operation, "addressInput", 0);
        var indexInput = AttributeInt(operation, "indexInput", -1);
        int valueIndex;
        if (operation.Attributes.ContainsKey("valueInput"))
        {
            valueIndex = AttributeInt(operation, "valueInput", -1);
        }
        else if (pair)
        {
            valueIndex = Enumerable.Range(0, Math.Max(0, inputs.Count - 1))
                .FirstOrDefault(
                    index => index != addressIndex
                        && (index + 1) != addressIndex
                        && index != indexInput
                        && (index + 1) != indexInput,
                    -1);
        }
        else
        {
            valueIndex = Enumerable.Range(0, inputs.Count)
                .LastOrDefault(index => index != addressIndex && index != indexInput, -1);
        }
        if (valueIndex < 0 || valueIndex + valueCount > inputs.Count)
        {
            return false;
        }

        var totalSize = GetSize(operation, inputs[valueIndex].Width, pair);
        var elementSize = pair ? totalSize / 2 : totalSize;
        if (elementSize is <= 0 or > 8)
        {
            return false;
        }

        for (var index = 0; index < valueCount; index++)
        {
            if (!SafeNumerics.TryAddUInt64(address, (ulong)(index * elementSize), out var elementAddress))
            {
                return false;
            }
            var value = inputs[valueIndex + index];
            if (!_memory.TryWrite(elementAddress, elementSize, value.Bits)
                || !_budget.ConsumeTraceEntries(1))
            {
                return false;
            }

            _accesses.Add(new(
                operation.Address,
                elementAddress,
                elementSize,
                MemoryAccessKind.Write,
                value.Bits,
                value.Expression));
        }

        WriteBack(operation, inputs, 0, addressExpression);
        return _budget.FailureReason is null;
    }

    public bool TryPhi(
        MachineOperation operation,
        IReadOnlyList<EvaluatedValue> inputs,
        MachineBasicBlock? previous,
        out EvaluatedValue value)
    {
        value = default;
        if (inputs.Count == 0)
        {
            return false;
        }

        var index = 0;
        if (previous is not null
            && operation.Attributes.TryGetValue(
                $"from:{previous.Id}",
                out var text)
            && (!int.TryParse(text, NumberStyles.None, CultureInfo.InvariantCulture, out index)
                || index < 0
                || index >= inputs.Count))
        {
            return false;
        }

        value = inputs[index];
        return true;
    }

    private static int GetSize(MachineOperation operation, int width, bool pair)
    {
        if (operation.Attributes.TryGetValue("size", out var text)
            && int.TryParse(text, NumberStyles.None, CultureInfo.InvariantCulture, out var size))
        {
            return size is > 0 and <= 16 ? size : 0;
        }

        if (pair)
        {
            var mnemonic = MachineValueEvaluator.ResolveMnemonic(operation);
            if (mnemonic.StartsWith("ldpsw", StringComparison.Ordinal)
                || mnemonic.StartsWith("stpsw", StringComparison.Ordinal))
            {
                return 8;
            }
        }

        if (width is > 0 and <= 64 && width % 8 == 0)
        {
            var elementBytes = width / 8;
            return pair ? elementBytes * 2 : elementBytes;
        }

        return 0;
    }

    private bool TryAddress(
        MachineOperation operation,
        IReadOnlyList<EvaluatedValue> inputs,
        out ulong address,
        out string expression)
    {
        address = 0;
        expression = "invalid";
        var addressIndex = AttributeInt(operation, "addressInput", 0);
        if (addressIndex < 0 || addressIndex >= inputs.Count)
        {
            return false;
        }

        var basis = inputs[addressIndex];
        address = basis.Bits;
        expression = basis.Expression;
        var indexInput = AttributeInt(operation, "indexInput", -1);
        if (indexInput >= 0)
        {
            if (indexInput >= inputs.Count)
            {
                return false;
            }

            var index = inputs[indexInput];
            var indexBits = ApplyIndexExtend(operation, index);
            var shift = AttributeInt(operation, "index-shift", 0);
            address = unchecked(address + (indexBits << shift));
            expression = $"({expression}+({index.Expression}<<{shift}))";
        }

        var displacement = AttributeLong(operation, "displacement", 0);
        address = unchecked((ulong)(unchecked((long)address) + displacement));
        expression = $"({expression}{displacement:+#;-#;+0})";
        return true;
    }

    private static ulong ApplyIndexExtend(MachineOperation operation, EvaluatedValue index)
    {
        var extend = operation.Attributes.GetValueOrDefault("index-extend", string.Empty)
            .ToLowerInvariant();
        if (string.IsNullOrEmpty(extend)
            && operation.Attributes.TryGetValue("operand-text", out var operandText))
        {
            extend = ParseIndexExtendFromOperandText(operandText);
        }

        return extend switch
        {
            "sxtb" => unchecked((ulong)(long)(sbyte)(byte)index.Bits),
            "sxth" => unchecked((ulong)(long)(short)(ushort)index.Bits),
            "sxtw" => unchecked((ulong)(long)(int)(uint)index.Bits),
            "sxtx" => unchecked((ulong)index.SignedValue),
            "uxtb" => index.Bits & 0xFFUL,
            "uxth" => index.Bits & 0xFFFFUL,
            "uxtw" => index.Bits & 0xFFFF_FFFFUL,
            "uxtx" => index.Bits,
            "sxt" => unchecked((ulong)index.SignedValue),
            _ => index.Bits
        };
    }

    private static string ParseIndexExtendFromOperandText(string operandText)
    {
        string[] tokens = ["sxtb", "sxth", "sxtw", "sxtx", "uxtb", "uxth", "uxtw", "uxtx"];
        foreach (var token in tokens)
        {
            if (operandText.Contains(token, StringComparison.OrdinalIgnoreCase))
            {
                return token;
            }
        }

        return operandText.Contains("sxt", StringComparison.OrdinalIgnoreCase)
            ? "sxt"
            : string.Empty;
    }

    private void WriteBack(
        MachineOperation operation,
        IReadOnlyList<EvaluatedValue> inputs,
        int firstOutput,
        string addressExpression)
    {
        if (!IsTrue(operation, "writeback"))
        {
            return;
        }

        var addressIndex = AttributeInt(operation, "addressInput", 0);
        if (addressIndex < 0 || addressIndex >= inputs.Count)
        {
            _budget.Fail(StopReason.InterpreterUnsupported);
            return;
        }

        var update = AttributeLong(operation, "writeback-offset", 0);
        var bits = unchecked((ulong)(unchecked((long)inputs[addressIndex].Bits) + update));
        var expression = $"({inputs[addressIndex].Expression}{update:+#;-#;+0})";
        for (var index = firstOutput; index < operation.Outputs.Length; index++)
        {
            var outputId = operation.Outputs[index];
            if (!_method.Values.TryGetValue(outputId, out var output)
                || !EvaluatedValue.IsSupportedWidth(output.Width))
            {
                _budget.Fail(StopReason.InterpreterUnsupported);
                return;
            }

            if (operation.Attributes.TryGetValue("base-register", out var baseRegister)
                && output.Register != baseRegister)
            {
                continue;
            }

            _values[outputId] = EvaluatedValue.Create(bits, output.Width, expression);
        }
    }

    private static ulong ExtendLoad(
        MachineOperation operation,
        ulong value,
        int size,
        int outputWidth)
    {
        var mnemonic = MachineValueEvaluator.ResolveMnemonic(operation);
        var shouldExtend = mnemonic.StartsWith("ldrs", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldurs", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldtrs", StringComparison.Ordinal)
            || mnemonic == "ldpsw"
            || mnemonic is "movsx" or "movsxd"
            || IsTrue(operation, "sign-extend");
        if (!shouldExtend)
        {
            return value;
        }

        var width = size * 8;
        if (width <= 0 || width >= 64)
        {
            return value;
        }

        var mask = (1UL << width) - 1;
        var masked = value & mask;
        var sign = 1UL << (width - 1);
        var signed = unchecked((long)((masked ^ sign) - sign));
        return EvaluatedValue.Create(unchecked((ulong)signed), outputWidth, "sign-extend").Bits;
    }

    private static bool IsTrue(MachineOperation operation, string key) =>
        operation.Attributes.TryGetValue(key, out var value)
        && (value == "1" || bool.TryParse(value, out var result) && result);

    private static int AttributeInt(
        MachineOperation operation,
        string key,
        int fallback) =>
        operation.Attributes.TryGetValue(key, out var text)
        && int.TryParse(text, NumberStyles.Integer, CultureInfo.InvariantCulture, out var value)
            ? value
            : fallback;

    private static long AttributeLong(
        MachineOperation operation,
        string key,
        long fallback) =>
        operation.Attributes.TryGetValue(key, out var text)
        && long.TryParse(text, NumberStyles.Integer, CultureInfo.InvariantCulture, out var value)
            ? value
            : fallback;
}
