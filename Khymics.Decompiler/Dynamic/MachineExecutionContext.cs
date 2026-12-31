using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Dynamic;

internal sealed partial class MachineExecutionContext
{
    private readonly MachineMethod _method;
    private readonly ProbeRequest _request;
    private readonly ProbeBudgetGuard _budget;
    private readonly InterpreterMemory _memory;
    private readonly Dictionary<ValueId, EvaluatedValue> _values = [];
    private readonly List<MemoryAccess> _accesses = [];
    private readonly List<CallObservation> _calls = [];
    private EvaluatedValue? _returnValue;

    public MachineExecutionContext(
        MachineMethod method,
        ProbeRequest request,
        ProbeBudgetGuard budget,
        InterpreterMemory memory,
        List<ulong>? executedAddresses = null,
        List<MemoryAccess>? accesses = null,
        List<CallObservation>? calls = null)
    {
        _method = method;
        _request = request;
        _budget = budget;
        _memory = memory;
        ExecutedAddresses = executedAddresses ?? [];
        _accesses = accesses ?? [];
        _calls = calls ?? [];
    }

    public List<ulong> ExecutedAddresses { get; }

    public StopReason CurrentStopReason =>
        _budget.FailureReason ?? StopReason.InterpreterUnsupported;

    public bool TryResolveInputs(
        MachineOperation operation,
        out List<EvaluatedValue> inputs)
    {
        inputs = new List<EvaluatedValue>(operation.Inputs.Length);
        var allowSpeculativeSkip = operation.Opcode is MachineOpcode.Return
            or MachineOpcode.Call
            or MachineOpcode.TailCall;
        for (var i = 0; i < operation.Inputs.Length; i++)
        {
            if (TryResolve(operation.Inputs[i], out var value))
            {
                inputs.Add(value);
                continue;
            }

            if (allowSpeculativeSkip && IsSpeculativeInput(operation, i))
            {
                inputs.Add(new EvaluatedValue(0, 0, string.Empty));
                continue;
            }

            return false;
        }

        return true;
    }

    private static bool IsSpeculativeInput(MachineOperation operation, int index) =>
        index is >= 0 and < 32
        && (operation.SpeculativeInputMask & (1u << index)) != 0;

    public bool TryEvaluate(
        MachineOperation operation,
        IReadOnlyList<EvaluatedValue> inputs)
    {
        if (operation.Outputs.Length == 0
            || !_method.Values.TryGetValue(operation.Outputs[0], out var output)
            || !MachineValueEvaluator.TryEvaluate(
                operation,
                inputs,
                output.Width,
                out var result))
        {
            return false;
        }

        if (operation.Attributes.GetValueOrDefault("writes-flags", "false") == "true")
        {
            if (operation.Outputs.Length < 2
                || !MachineValueEvaluator.TryEvaluateFlags(operation, inputs, out var flags))
            {
                return false;
            }

            var resultId = operation.Outputs[0];
            var flagsId = operation.Outputs[^1];
            if (!_method.Values.TryGetValue(resultId, out var resultValue)
                || !_method.Values.TryGetValue(flagsId, out var flagsValue)
                || !EvaluatedValue.IsSupportedWidth(resultValue.Width)
                || !EvaluatedValue.IsSupportedWidth(flagsValue.Width))
            {
                return false;
            }

            _values[resultId] = EvaluatedValue.Create(
                result.Bits,
                resultValue.Width,
                result.Expression);
            _values[flagsId] = EvaluatedValue.Create(
                flags.Bits,
                flagsValue.Width,
                flags.Expression);
            return true;
        }

        WriteOutputs(operation, result);
        return _budget.FailureReason is null;
    }

    public void WriteOutputs(
        MachineOperation operation,
        EvaluatedValue result)
    {
        foreach (var outputId in operation.Outputs)
        {
            if (!WriteOutput(outputId, result))
            {
                return;
            }
        }
    }

    public bool WriteOutput(ValueId outputId, EvaluatedValue result)
    {
        if (!_method.Values.TryGetValue(outputId, out var output)
            || !EvaluatedValue.IsSupportedWidth(output.Width))
        {
            _budget.Fail(StopReason.InterpreterUnsupported);
            return false;
        }

        _values[outputId] = EvaluatedValue.Create(
            result.Bits,
            output.Width,
            result.Expression);
        return true;
    }

    public static bool TryResolveCallTarget(
        MachineOperation operation,
        IReadOnlyList<EvaluatedValue> inputs,
        out ulong target,
        out CallKind kind,
        out int argumentCount)
    {
        var indirect = operation.Attributes.GetValueOrDefault("indirect", "false")
            .Equals("true", StringComparison.OrdinalIgnoreCase);
        if (indirect)
        {
            var targetIndex = operation.Attributes.TryGetValue("target-input-index", out var text)
                && int.TryParse(text, out var parsed)
                    ? parsed
                    : inputs.Count - 1;
            if (targetIndex < 0
                || targetIndex >= inputs.Count
                || !EvaluatedValue.IsSupportedWidth(inputs[targetIndex].Width))
            {
                target = 0;
                kind = CallKind.Indirect;
                argumentCount = 0;
                return false;
            }

            target = inputs[targetIndex].Bits;
            kind = CallKind.Indirect;
            argumentCount = targetIndex;
            return true;
        }

        kind = CallKind.Direct;
        argumentCount = inputs.Count;
        return TryTarget(operation, out target);
    }

    public void RecordCall(
        MachineOperation operation,
        IReadOnlyList<EvaluatedValue> inputs)
    {
        if (!TryResolveCallTarget(operation, inputs, out var target, out var kind, out _))
        {
            return;
        }

        if (!_budget.EnterCall() || !_budget.ConsumeTraceEntries(1))
        {
            return;
        }

        _calls.Add(new(
            operation.Address,
            target,
            kind,
            _budget.CallDepth));
    }

    private static bool TryTarget(MachineOperation operation, out ulong target)
    {
        target = 0;
        if (!operation.Attributes.TryGetValue("target", out var text))
        {
            return false;
        }

        var normalized = text.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            ? text[2..]
            : text;
        return ulong.TryParse(
            normalized,
            System.Globalization.NumberStyles.AllowHexSpecifier,
            System.Globalization.CultureInfo.InvariantCulture,
            out target);
    }

    public void SetReturn(EvaluatedValue value) => _returnValue = value;

    public EvaluatedValue? ReturnValue => _returnValue;

    public RawTrace Finish(StopReason reason, string? diagnostic = null)
    {
        var finalReason = _budget.FailureReason ?? reason;
        return new(
            _request.Case,
            ExecutedAddresses.ToImmutableArray(),
            _accesses.ToImmutableArray(),
            _calls.ToImmutableArray(),
            _returnValue?.Bits,
            _returnValue?.Expression,
            finalReason,
            _memory.UsedSyntheticZeroPage,
            finalReason == StopReason.PltReturnStub,
            _budget.InstructionCount,
            _budget.PeakMappedBytes,
            diagnostic);
    }

    private bool TryResolve(ValueId id, out EvaluatedValue value)
    {
        if (_values.TryGetValue(id, out value))
        {
            return true;
        }

        if (!_method.Values.TryGetValue(id, out var machineValue)
            || !EvaluatedValue.IsSupportedWidth(machineValue.Width))
        {
            return false;
        }

        if (machineValue.Kind == MachineValueKind.Constant
            && machineValue.Constant is not null)
        {
            value = EvaluatedValue.Create(
                machineValue.Constant.Value,
                machineValue.Width,
                $"const:0x{machineValue.Constant.Value:x}");
            return true;
        }

        if (machineValue.Kind == MachineValueKind.RegisterInput
            && !string.IsNullOrWhiteSpace(machineValue.Register))
        {
            var trimmed = machineValue.Register.Trim();
            var name = trimmed.ToLowerInvariant();
            if (name is "xzr" or "wzr" or "zero")
            {
                value = EvaluatedValue.Create(0, machineValue.Width, $"reg:{name}");
                return true;
            }

            var abiDescriptor = TargetAbiDescriptor.For(_request.Abi);
            if (abiDescriptor.IsStackPointerRegister(trimmed))
            {
                value = EvaluatedValue.Create(
                    _memory.StackTop,
                    machineValue.Width,
                    $"reg:{name}");
                return true;
            }

            var register = _request.Registers.FirstOrDefault(item =>
                item.Name.Trim().Equals(trimmed, StringComparison.OrdinalIgnoreCase));
            if (register is null)
            {
                var canonicalTarget = abiDescriptor.TryClassifyRegister(trimmed, out var targetInfo)
                    ? targetInfo.CanonicalName
                    : name;
                register = _request.Registers.FirstOrDefault(item =>
                {
                    var candidateTrimmed = item.Name.Trim();
                    var canonicalItem = abiDescriptor.TryClassifyRegister(candidateTrimmed, out var itemInfo)
                        ? itemInfo.CanonicalName
                        : candidateTrimmed.ToLowerInvariant();
                    return string.Equals(canonicalItem, canonicalTarget, StringComparison.OrdinalIgnoreCase);
                });
            }
            var rawBits = register?.Value ?? 0;
            if (name is "ah" or "ch" or "dh" or "bh"
                && register is not null
                && !register.Name.Trim().Equals(name, StringComparison.OrdinalIgnoreCase))
            {
                rawBits >>= 8;
            }

            value = EvaluatedValue.Create(
                rawBits,
                machineValue.Width,
                $"reg:{name}");
            return true;
        }

        return false;
    }
}
