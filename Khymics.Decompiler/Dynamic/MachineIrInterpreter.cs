using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Dynamic;

/// <summary>只解释已证明的整数、内存和控制流操作，不猜测未知语义。</summary>
public sealed class MachineIrInterpreter
{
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
        var context = new MachineExecutionContext(method, request, budget, memory);
        if (budget.FailureReason is not null)
        {
            return context.Finish(budget.FailureReason.Value);
        }

        if (!method.Blocks.TryGetValue(method.EntryBlock, out var block))
        {
            return context.Finish(
                StopReason.InterpreterUnsupported,
                "入口基本块不存在。");
        }

        MachineBasicBlock? previous = null;
        while (true)
        {
            if (!budget.CheckExternalStop())
            {
                return context.Finish(budget.FailureReason!.Value);
            }

            BlockId? selectedTarget = null;
            var terminated = false;
            foreach (var operation in block.Operations)
            {
                if (!budget.ConsumeInstruction())
                {
                    return context.Finish(budget.FailureReason!.Value);
                }

                context.ExecutedAddresses.Add(operation.Address);
                if (!context.TryResolveInputs(operation, out var inputs))
                {
                    return context.Finish(
                        StopReason.InterpreterUnsupported,
                        $"操作 {operation.Id} 含有无法求值的输入。");
                }

                switch (operation.Opcode)
                {
                    case MachineOpcode.Nop:
                        continue;
                    case MachineOpcode.Phi:
                        if (!context.TryPhi(operation, inputs, previous, out var phi))
                        {
                            return context.Finish(StopReason.InterpreterUnsupported);
                        }

                        context.WriteOutputs(operation, phi);
                        continue;
                    case MachineOpcode.Load:
                        if (!context.TryLoad(operation, inputs))
                        {
                            return context.Finish(context.CurrentStopReason);
                        }

                        continue;
                    case MachineOpcode.Store:
                        if (!context.TryStore(operation, inputs))
                        {
                            return context.Finish(context.CurrentStopReason);
                        }

                        continue;
                    case MachineOpcode.Return:
                        if (inputs.Count > 0)
                        {
                            context.SetReturn(inputs[0]);
                        }

                        return context.Finish(StopReason.Returned);
                    case MachineOpcode.Branch:
                        selectedTarget = SelectEdge(block, ControlFlowEdgeKind.Direct)
                            ?? SelectEdge(block, ControlFlowEdgeKind.FallThrough);
                        terminated = true;
                        break;
                    case MachineOpcode.ConditionalBranch:
                        if (!TryBranchCondition(operation, inputs, out var branchTaken))
                        {
                            return context.Finish(StopReason.InterpreterUnsupported);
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
                        context.RecordCall(operation, inputs);
                        return context.Finish(StopReason.InterpreterUnsupported);
                    default:
                        if (!context.TryEvaluate(operation, inputs))
                        {
                            return context.Finish(
                                StopReason.InterpreterUnsupported,
                                $"暂不支持操作 {operation.Opcode}。");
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
                    return context.Finish(
                        StopReason.InterpreterUnsupported,
                        "基本块没有显式返回或后继。");
                }

                selectedTarget = implicitEdges.Length == 1
                    ? implicitEdges[0].Target
                    : null;
            }

            if (selectedTarget is null
                || !method.Blocks.TryGetValue(selectedTarget.Value, out var next))
            {
                return context.Finish(
                    StopReason.InterpreterUnsupported,
                    "控制流目标无法解析。");
            }

            previous = block;
            block = next;
        }
    }

    private static BlockId? SelectEdge(
        MachineBasicBlock block,
        ControlFlowEdgeKind kind) =>
        block.Successors.FirstOrDefault(edge => edge.Kind == kind)?.Target;

    private static BlockId? FindBlockAt(MachineMethod method, ulong address) =>
        method.Blocks.Values.FirstOrDefault(block => block.StartAddress == address)?.Id;

    private static bool TryBranchCondition(
        MachineOperation operation,
        IReadOnlyList<EvaluatedValue> inputs,
        out bool taken)
    {
        taken = false;
        var mnemonic = operation.Attributes.GetValueOrDefault("mnemonic", string.Empty);
        if (mnemonic is "cbz" or "cbnz")
        {
            if (inputs.Count < 1)
            {
                return false;
            }

            taken = mnemonic == "cbz" ? inputs[0].Bits == 0 : inputs[0].Bits != 0;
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

        if (mnemonic.StartsWith("b.", StringComparison.Ordinal)
            || mnemonic.StartsWith("bc.", StringComparison.Ordinal))
        {
            if (inputs.Count < 1)
            {
                return false;
            }

            return MachineValueEvaluator.TryConditionCode(
                operation.Attributes.GetValueOrDefault("condition", string.Empty),
                inputs[0].Bits,
                out taken);
        }

        if (inputs.Count < 1)
        {
            return false;
        }

        taken = inputs[0].Bits != 0;
        return true;
    }
}
