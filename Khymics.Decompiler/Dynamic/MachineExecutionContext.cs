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
        InterpreterMemory memory)
    {
        _method = method;
        _request = request;
        _budget = budget;
        _memory = memory;
    }

    public List<ulong> ExecutedAddresses { get; } = [];

    public StopReason CurrentStopReason =>
        _budget.FailureReason ?? StopReason.InterpreterUnsupported;

    public bool TryResolveInputs(
        MachineOperation operation,
        out List<EvaluatedValue> inputs)
    {
        inputs = [];
        foreach (var id in operation.Inputs)
        {
            if (!TryResolve(id, out var value))
            {
                return false;
            }

            inputs.Add(value);
        }

        return true;
    }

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
            if (!_method.Values.TryGetValue(outputId, out var output)
                || !EvaluatedValue.IsSupportedWidth(output.Width))
            {
                _budget.Fail(StopReason.InterpreterUnsupported);
                return;
            }

            _values[outputId] = EvaluatedValue.Create(
                result.Bits,
                output.Width,
                result.Expression);
        }
    }

    public void RecordCall(
        MachineOperation operation,
        IReadOnlyList<EvaluatedValue> inputs)
    {
        var indirect = operation.Attributes.GetValueOrDefault("indirect", "false")
            .Equals("true", StringComparison.OrdinalIgnoreCase);
        ulong target;
        if (indirect)
        {
            var targetIndex = operation.Attributes.TryGetValue("target-input-index", out var text)
                && int.TryParse(text, out var parsed)
                    ? parsed
                    : inputs.Count - 1;
            if (targetIndex < 0 || targetIndex >= inputs.Count)
            {
                return;
            }

            target = inputs[targetIndex].Bits;
        }
        else if (!TryTarget(operation, out target))
        {
            return;
        }

        var kind = indirect ? CallKind.Indirect : CallKind.Direct;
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

    public RawTrace Finish(StopReason reason, string? diagnostic = null) =>
        new(
            _request.Case,
            ExecutedAddresses.ToImmutableArray(),
            _accesses.ToImmutableArray(),
            _calls.ToImmutableArray(),
            _returnValue?.Bits,
            _returnValue?.Expression,
            _budget.FailureReason ?? reason,
            _memory.UsedSyntheticZeroPage,
            false,
            _budget.InstructionCount,
            _budget.PeakMappedBytes,
            diagnostic);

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
            var name = machineValue.Register.ToLowerInvariant();
            var isStack = name == "sp"
                || _request.Abi.PointerSize == 4 && name == "r13";
            var register = _request.Registers.FirstOrDefault(item =>
                item.Name.Equals(machineValue.Register, StringComparison.OrdinalIgnoreCase));
            value = EvaluatedValue.Create(
                isStack ? _memory.StackTop : register?.Value ?? 0,
                machineValue.Width,
                $"reg:{name}");
            return true;
        }

        return false;
    }
}
