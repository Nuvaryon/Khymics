using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Dynamic;

/// <summary>只解释已证明的整数、内存和控制流操作，不猜测未知语义。</summary>
public sealed class MachineIrInterpreter(Func<ulong, MachineMethod?>? resolveCallee = null)
{
    private readonly Func<ulong, MachineMethod?>? _resolveCallee = resolveCallee;

    public MachineIrInterpreter()
        : this(null)
    {
    }

    public RawTrace Execute(
        MachineMethod method,
        ProbeRequest request,
        ProbeConfig config,
        CancellationToken cancellationToken = default)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(request);
        ArgumentNullException.ThrowIfNull(config);
        if (method.Abi != request.Abi)
        {
            return RawTrace.Empty(
                request.Case,
                StopReason.InterpreterUnsupported,
                "Machine IR 与探针 ABI 不一致。");
        }

        var budget = new ProbeBudgetGuard(config, cancellationToken);
        var memory = new InterpreterMemory(request, config, budget);
        var executedAddresses = new List<ulong>();
        var accesses = new List<MemoryAccess>();
        var calls = new List<CallObservation>();
        var context = ExecuteFrame(
            method,
            request,
            budget,
            memory,
            executedAddresses,
            accesses,
            calls,
            isNestedFrame: false,
            out var stopReason,
            out var diagnostic);
        return context.Finish(stopReason, diagnostic);
    }

    private MachineExecutionContext ExecuteFrame(
        MachineMethod method,
        ProbeRequest request,
        ProbeBudgetGuard budget,
        InterpreterMemory memory,
        List<ulong> executedAddresses,
        List<MemoryAccess> accesses,
        List<CallObservation> calls,
        bool isNestedFrame,
        out StopReason stopReason,
        out string? diagnostic)
    {
        diagnostic = null;
        var context = new MachineExecutionContext(
            method,
            request,
            budget,
            memory,
            executedAddresses,
            accesses,
            calls);
        if (budget.FailureReason is not null)
        {
            stopReason = budget.FailureReason.Value;
            return context;
        }

        if (!method.Blocks.TryGetValue(method.EntryBlock, out var block))
        {
            stopReason = StopReason.InterpreterUnsupported;
            diagnostic = "入口基本块不存在。";
            return context;
        }

        MachineBasicBlock? previous = null;
        while (true)
        {
            if (!budget.CheckExternalStop())
            {
                stopReason = budget.FailureReason!.Value;
                return context;
            }

            BlockId? selectedTarget = null;
            var terminated = false;
            foreach (var operation in block.Operations)
            {
                if (!budget.ConsumeInstruction())
                {
                    stopReason = budget.FailureReason!.Value;
                    return context;
                }

                context.ExecutedAddresses.Add(operation.Address);
                if (!context.TryResolveInputs(operation, out var inputs))
                {
                    stopReason = StopReason.InterpreterUnsupported;
                    diagnostic = $"操作 {operation.Id} 含有无法求值的输入。";
                    return context;
                }

                switch (operation.Opcode)
                {
                    case MachineOpcode.Nop:
                        continue;
                    case MachineOpcode.Phi:
                        if (!context.TryPhi(operation, inputs, previous, out var phi))
                        {
                            stopReason = StopReason.InterpreterUnsupported;
                            return context;
                        }

                        context.WriteOutputs(operation, phi);
                        continue;
                    case MachineOpcode.Load:
                        if (!context.TryLoad(operation, inputs))
                        {
                            stopReason = context.CurrentStopReason;
                            return context;
                        }

                        continue;
                    case MachineOpcode.Store:
                        if (!context.TryStore(operation, inputs))
                        {
                            stopReason = context.CurrentStopReason;
                            return context;
                        }

                        continue;
                    case MachineOpcode.Return:
                        if (request.ExpectsReturnValue && inputs.Count > 0)
                        {
                            if (!EvaluatedValue.IsSupportedWidth(inputs[0].Width))
                            {
                                stopReason = StopReason.InterpreterUnsupported;
                                diagnostic = $"操作 {operation.Id} 含有无法求值的输入。";
                                return context;
                            }

                            context.SetReturn(inputs[0]);
                        }

                        if (isNestedFrame)
                        {
                            budget.LeaveCall();
                        }

                        stopReason = StopReason.Returned;
                        return context;
                    case MachineOpcode.Branch:
                        selectedTarget = SelectEdge(block, ControlFlowEdgeKind.Direct)
                            ?? SelectEdge(block, ControlFlowEdgeKind.FallThrough);
                        terminated = true;
                        break;
                    case MachineOpcode.ConditionalBranch:
                        if (!TryBranchCondition(method.Abi, operation, inputs, out var branchTaken))
                        {
                            stopReason = StopReason.InterpreterUnsupported;
                            return context;
                        }

                        selectedTarget = SelectEdge(
                            block,
                            branchTaken
                                ? ControlFlowEdgeKind.True
                                : ControlFlowEdgeKind.False);
                        terminated = true;
                        break;
                    case MachineOpcode.IndirectBranch:
                        selectedTarget = inputs.Count == 0
                            ? null
                            : FindBlockAt(method, inputs[0].Bits);
                        terminated = true;
                        break;
                    case MachineOpcode.Call:
                    case MachineOpcode.TailCall:
                        if (!MachineExecutionContext.TryResolveCallTarget(
                                operation,
                                inputs,
                                out var target,
                                out _,
                                out var argumentCount))
                        {
                            stopReason = StopReason.InterpreterUnsupported;
                            return context;
                        }

                        context.RecordCall(operation, inputs);
                        if (budget.FailureReason is not null)
                        {
                            stopReason = budget.FailureReason.Value;
                            return context;
                        }

                        if (IsPltAddress(request, target))
                        {
                            stopReason = StopReason.PltReturnStub;
                            return context;
                        }

                        var callee = _resolveCallee?.Invoke(target);
                        if (callee is null || callee.Abi != method.Abi)
                        {
                            budget.LeaveCall();
                            stopReason = StopReason.InterpreterUnsupported;
                            return context;
                        }

                        var calleeRequest = BuildCalleeRequest(
                            request,
                            method.Abi,
                            target,
                            inputs,
                            argumentCount,
                            operation.Opcode == MachineOpcode.TailCall
                                ? request.ExpectsReturnValue
                                : operation.Outputs.Length > 0);
                        var calleeContext = ExecuteFrame(
                            callee,
                            calleeRequest,
                            budget,
                            memory,
                            executedAddresses,
                            accesses,
                            calls,
                            isNestedFrame: true,
                            out var calleeStop,
                            out var calleeDiagnostic);
                        if (calleeStop != StopReason.Returned)
                        {
                            stopReason = calleeStop;
                            diagnostic = calleeDiagnostic;
                            return context;
                        }

                        if (operation.Opcode == MachineOpcode.TailCall)
                        {
                            if (request.ExpectsReturnValue && calleeContext.ReturnValue is { } tailReturn)
                            {
                                context.SetReturn(tailReturn);
                            }

                            if (isNestedFrame)
                            {
                                budget.LeaveCall();
                            }

                            stopReason = StopReason.Returned;
                            return context;
                        }

                        if (calleeContext.ReturnValue is { } callReturn && operation.Outputs.Length > 0)
                        {
                            WriteCallReturnOutputs(method, context, operation, callReturn);
                        }

                        continue;
                    default:
                        if (!context.TryEvaluate(operation, inputs))
                        {
                            stopReason = StopReason.InterpreterUnsupported;
                            diagnostic = $"暂不支持操作 {operation.Opcode}。";
                            return context;
                        }

                        continue;
                }

                if (terminated)
                {
                    break;
                }
            }

            if (!terminated)
            {
                var implicitEdges = block.Successors
                    .Where(edge => edge.Kind is ControlFlowEdgeKind.FallThrough
                        or ControlFlowEdgeKind.Direct)
                    .ToArray();
                if (implicitEdges.Length == 0)
                {
                    stopReason = StopReason.InterpreterUnsupported;
                    diagnostic = "基本块没有显式返回或后继。";
                    return context;
                }

                selectedTarget = implicitEdges.Length == 1
                    ? implicitEdges[0].Target
                    : null;
            }

            if (selectedTarget is null
                || !method.Blocks.TryGetValue(selectedTarget.Value, out var next))
            {
                stopReason = StopReason.InterpreterUnsupported;
                diagnostic = "控制流目标无法解析。";
                return context;
            }

            previous = block;
            block = next;
        }
    }

    private static ProbeRequest BuildCalleeRequest(
        ProbeRequest callerRequest,
        TargetAbi abi,
        ulong target,
        List<EvaluatedValue> inputs,
        int argumentCount,
        bool expectsReturnValue)
    {
        var descriptor = TargetAbiDescriptor.For(abi);
        var argRegs = TargetAbiSpec.From(abi).IntArgumentRegisters;
        var mapped = new Dictionary<string, ulong>(StringComparer.OrdinalIgnoreCase);
        foreach (var existing in callerRequest.Registers)
        {
            mapped[existing.Name] = existing.Value;
        }

        var count = Math.Min(argumentCount, argRegs.Count);
        for (var i = 0; i < count; i++)
        {
            if (!EvaluatedValue.IsSupportedWidth(inputs[i].Width))
            {
                continue;
            }

            var argReg = argRegs[i];
            var argCanonical = descriptor.TryClassifyRegister(argReg, out var argInfo)
                ? argInfo.CanonicalName
                : argReg.ToLowerInvariant();
            var aliasesToRemove = mapped.Keys
                .Where(key =>
                {
                    var keyCanonical = descriptor.TryClassifyRegister(key, out var keyInfo)
                        ? keyInfo.CanonicalName
                        : key.ToLowerInvariant();
                    return string.Equals(keyCanonical, argCanonical, StringComparison.OrdinalIgnoreCase);
                })
                .ToArray();
            foreach (var alias in aliasesToRemove)
            {
                mapped.Remove(alias);
            }

            mapped[argReg] = inputs[i].Bits;
        }

        var registers = mapped
            .Select(pair => new ProbeRegisterValue(pair.Key, pair.Value))
            .ToImmutableArray();
        return callerRequest with
        {
            EntryAddress = target,
            Registers = registers,
            ExpectsReturnValue = expectsReturnValue
        };
    }

    private static void WriteCallReturnOutputs(
        MachineMethod method,
        MachineExecutionContext context,
        MachineOperation operation,
        EvaluatedValue returnValue)
    {
        var descriptor = TargetAbiDescriptor.For(method.Abi);
        var returnCanonical = descriptor.TryClassifyRegister(descriptor.IntReturnRegister, out var retInfo)
            ? retInfo.CanonicalName
            : descriptor.IntReturnRegister.ToLowerInvariant();
        var wroteAny = false;
        foreach (var outputId in operation.Outputs)
        {
            if (!method.Values.TryGetValue(outputId, out var output)
                || !EvaluatedValue.IsSupportedWidth(output.Width))
            {
                continue;
            }

            if (!string.IsNullOrWhiteSpace(output.Register))
            {
                var outCanonical = descriptor.TryClassifyRegister(output.Register, out var outInfo)
                    ? outInfo.CanonicalName
                    : output.Register.ToLowerInvariant();
                if (!string.Equals(outCanonical, returnCanonical, StringComparison.OrdinalIgnoreCase))
                {
                    continue;
                }
            }
            else if (operation.Outputs.Length > 1 && wroteAny)
            {
                continue;
            }

            context.WriteOutput(outputId, returnValue);
            wroteAny = true;
        }

        if (!wroteAny && operation.Outputs.Length > 0)
        {
            context.WriteOutput(operation.Outputs[0], returnValue);
        }
    }

    private static bool IsPltAddress(ProbeRequest request, ulong address) =>
        request.Segments.Any(segment =>
            (segment.IsPlt
                || segment.Name.Contains("plt", StringComparison.OrdinalIgnoreCase))
            && address >= segment.Address
            && address - segment.Address < segment.EffectiveSize);

    private static BlockId? SelectEdge(
        MachineBasicBlock block,
        ControlFlowEdgeKind kind) =>
        block.Successors.FirstOrDefault(edge => edge.Kind == kind)?.Target;

    private static BlockId? FindBlockAt(MachineMethod method, ulong address) =>
        method.Blocks.Values.FirstOrDefault(block => block.StartAddress == address)?.Id;

    private static bool TryBranchCondition(
        TargetAbi abi,
        MachineOperation operation,
        List<EvaluatedValue> inputs,
        out bool taken)
    {
        taken = false;
        var mnemonic = MachineValueEvaluator.ResolveMnemonic(operation);
        if (mnemonic is "cbz" or "cbnz"
            || operation.Attributes.ContainsKey("compare-zero"))
        {
            if (inputs.Count < 1)
            {
                return false;
            }

            var isZeroBranch = mnemonic == "cbz"
                || string.Equals(
                    operation.Attributes.GetValueOrDefault("compare-zero"),
                    "eq",
                    StringComparison.OrdinalIgnoreCase);
            var compareWidth = ResolveCompareZeroWidth(abi, operation, inputs[0].Width);
            var masked = inputs[0].Bits & EvaluatedValue.Mask(compareWidth);
            taken = isZeroBranch ? masked == 0 : masked != 0;
            return true;
        }

        if (mnemonic is "tbz" or "tbnz")
        {
            if (inputs.Count < 2 || inputs[1].Bits >= (ulong)inputs[0].Width)
            {
                return false;
            }

            var isSet = (inputs[0].Bits & (1UL << (int)inputs[1].Bits)) != 0;
            taken = mnemonic == "tbz" ? !isSet : isSet;
            return true;
        }

        if (operation.Attributes.TryGetValue("condition", out var condition)
            && !string.IsNullOrWhiteSpace(condition))
        {
            if (inputs.Count < 1)
            {
                return false;
            }

            return MachineValueEvaluator.TryConditionCode(condition, inputs[0].Bits, out taken);
        }

        if (mnemonic.StartsWith("b.", StringComparison.Ordinal)
            || mnemonic.StartsWith("bc.", StringComparison.Ordinal))
        {
            return false;
        }

        if (inputs.Count < 1)
        {
            return false;
        }

        taken = inputs[0].Bits != 0;
        return true;
    }

    private static int ResolveCompareZeroWidth(
        TargetAbi abi,
        MachineOperation operation,
        int inputWidth)
    {
        if (operation.Attributes.TryGetValue("compare-width", out var widthText)
            && int.TryParse(widthText, NumberStyles.Integer, CultureInfo.InvariantCulture, out var parsed)
            && EvaluatedValue.IsSupportedWidth(parsed))
        {
            return parsed;
        }

        if (TargetAbiDescriptor.For(abi).TryGetOperandRegisterWidth(
                operation.Attributes.GetValueOrDefault("operand-text")) is { } regWidth
            && EvaluatedValue.IsSupportedWidth(regWidth))
        {
            return regWidth;
        }

        return inputWidth;
    }
}
