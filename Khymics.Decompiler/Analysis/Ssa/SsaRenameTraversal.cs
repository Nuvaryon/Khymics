using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

internal sealed partial class SsaRenamer
{
    private void Visit(BlockId block, bool recurse)
    {
        // 支配树按深度递归：超大方法（上万块）的支配树会退化成几千层深的链，调用栈耗尽
        // → StackOverflow 无法捕获，整个导出随之中断（InitializeNameParts 即此）。
        // 改用手写栈做等价遍历：进入时处理并记录压入的变量版本，子树全部处理完后统一弹掉；
        // 先序进入 / 后序弹出的次序与递归版一致，Current()/ResolveUse() 看到的版本栈也一样。
        var work = new Stack<(BlockId Block, List<string>? Exiting)>();
        work.Push((block, null));
        while (work.Count > 0)
        {
            var (current, exiting) = work.Pop();
            if (exiting is not null)
            {
                for (var index = exiting.Count - 1; index >= 0; --index)
                {
                    _stacks[exiting[index]].Pop();
                }

                continue;
            }

            if (!_visited.Add(current))
            {
                continue;
            }

            var pushed = ProcessBlock(current);
            if (recurse && _dominance.DominatorTree.TryGetValue(current, out var children))
            {
                work.Push((current, pushed));
                for (var index = children.Length - 1; index >= 0; --index)
                {
                    work.Push((children[index], null));
                }

                continue;
            }

            for (var index = pushed.Count - 1; index >= 0; --index)
            {
                _stacks[pushed[index]].Pop();
            }
        }
    }

    /// <summary>处理单个块（φ、落地点寄存器、操作数与后继 φ 回填），返回本块压栈的变量。</summary>
    private List<string> ProcessBlock(BlockId block)
    {
        var pushed = new List<string>();
        var output = new List<MutableSsaOperation>();
        foreach (var (variable, phi) in _phis[block].OrderBy(pair => pair.Key, StringComparer.Ordinal))
        {
            var phiWidth = InferWidth(variable);
            var value = NewValue(
                variable,
                phiWidth,
                new TypeConstraint.Unknown(EvidenceSet.Empty),
                EvidenceSet.Empty,
                shape: InferShape(variable, phiWidth));
            phi.Outputs.Add(value);
            Push(variable, value, pushed);
            _definitions[value] = new SsaDefinition(
                value,
                SsaDefinitionKind.Phi,
                block,
                phi.SourceOperation,
                variable);
            output.Add(phi);
        }

        // Itanium ABI：落地点入口的 x0 是异常对象指针、x1 是 selector，都是 unwinder 交来的，
        // 与受保护块里最后一次给 x0/x1 的赋值无关。不另起版本的话，`__cxa_begin_catch(x0)` 会读到
        // 抛出前那次调用的返回值，把它当成真正的读，挡住内联和死值删除。
        // 其余 caller-saved 也一样：落地点只从调用进入（见 ControlFlowGraphBuilder.ExceptionEdges），
        // 那次调用已按 AAPCS64 把它们毁掉，入口值和哪个抛出点无关。不另起版本的话，各抛出点的破坏值
        // 在落地点汇成 φ，每条异常边各要一块搬运，同一个落地点被拆成一串只差一颗 v0 的入口。
        if (LandingPads.Contains(block) && Environment.GetEnvironmentVariable("IL2CPP_DISABLE_LANDING_PAD_REGS") != "1")
        {
            var personalitySet = _abi.ExceptionPersonalityRegisters;
            foreach (var register in _abi.CallerSavedRegisters)
            {
                var variable = register.CanonicalName;
                var personality = personalitySet.Contains(variable, StringComparer.OrdinalIgnoreCase);
                // 与 SsaBuilder.CollectDefinitionBlocks 保持同一追踪集合：仅在 Cytron 定义块表里登记过的变量
                // （真实写入过，或被 kill 后仍有非 Call/Return 真实读）才在着陆点另起版本，杜绝只被 kill 的寄存器失配。
                if (!personality
                    && (!_stacks.ContainsKey(variable)
                        || (_trackedVariables.Count > 0 && !_trackedVariables.Contains(variable))))
                {
                    continue;
                }

                var regWidth = personality ? _abi.PointerBits : register.WidthBits;
                var value = NewValue(
                    variable,
                    regWidth,
                    new TypeConstraint.Unknown(EvidenceSet.Empty),
                    EvidenceSet.Empty,
                    landingPadBlock: block,
                    shape: InferShape(variable, regWidth));
                Push(variable, value, pushed);
                _definitions[value] = new SsaDefinition(
                    value,
                    SsaDefinitionKind.Undef,
                    block,
                    null,
                    variable);
            }
        }

        // 找出异常边对应的抛出点（本块最后一次 Call/TailCall）：异常发生时该调用尚未返回，
        // 其 Outputs 与 caller-saved Kills 均不应流向着陆点 φ 输入，而应在抛出点压栈之前快照版本！
        var exceptionSuccessors = _machine.Blocks.TryGetValue(block, out var machineBlock)
            ? machineBlock.Successors
                .Where(edge => edge.Kind == ControlFlowEdgeKind.Exception
                    && edge.Target is { } target
                    && _graph.Blocks.Contains(target))
                .Select(edge => edge.Target!.Value)
                .ToHashSet()
            : null;
        var throwSiteIndex = -1;
        if (exceptionSuccessors is { Count: > 0 })
        {
            var plannedOps = _plan[block];
            for (var i = plannedOps.Length - 1; i >= 0; i--)
            {
                if (plannedOps[i].Opcode is MachineOpcode.Call or MachineOpcode.TailCall)
                {
                    throwSiteIndex = i;
                    break;
                }
            }
        }

        Dictionary<string, SsaValueId>? preThrowSnapshot = null;
        var blockPlan = _plan[block];
        for (var opIndex = 0; opIndex < blockPlan.Length; opIndex++)
        {
            var planned = blockPlan[opIndex];
            if (opIndex == throwSiteIndex)
            {
                preThrowSnapshot = new Dictionary<string, SsaValueId>(StringComparer.Ordinal);
                foreach (var excSucc in exceptionSuccessors!)
                {
                    if (!_phis.TryGetValue(excSucc, out var excPhis))
                    {
                        continue;
                    }

                    foreach (var variable in excPhis.Keys)
                    {
                        if (!preThrowSnapshot.ContainsKey(variable))
                        {
                            preThrowSnapshot[variable] = Current(variable);
                        }
                    }
                }
            }

            var promoted = _mem2Reg.IsPromoted(planned.Source.Id);
            var operation = new MutableSsaOperation(
                planned.Source.Id,
                planned.Opcode,
                planned.Source.Evidence,
                planned.Source.Attributes)
            {
                MemoryInput = promoted ? null : planned.Source.MemoryInput,
                MemoryOutput = promoted ? null : planned.Source.MemoryOutput,
                Address = planned.Source.Address,
                MemoryRegion = promoted ? null : planned.Source.MemoryRegion,
                InputModifier = planned.Source.InputModifier,
                SpeculativeInputMask = planned.Source.SpeculativeInputMask
            };
            for (var useIndex = 0; useIndex < planned.Uses.Length; useIndex++)
            {
                var plannedUse = planned.Uses[useIndex];
                operation.Inputs.Add(ResolveUse(block, planned.Source, plannedUse, useIndex));
                if (_abi.ImplicitZeroExtend32To64
                    && plannedUse.DirectValue is { } directId
                    && _machine.Values.TryGetValue(directId, out var machineVal)
                    && machineVal.Kind == MachineValueKind.RegisterInput
                    && machineVal.Width == 64
                    && machineVal.Reason != "abi.may-use"
                    && !(operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall or MachineOpcode.Return
                        && useIndex < 32
                        && (planned.Source.SpeculativeInputMask & (1u << useIndex)) != 0)
                    && _abi.TryClassifyRegister(plannedUse.Variable, out var regInfo)
                    && regInfo.Domain == AbiRegisterDomain.Integer)
                {
                    _pendingWideRegisterUses.Add((block, operation, useIndex));
                }
            }

            foreach (var definition in planned.Definitions)
            {
                var details = definition.MachineValue is { } machineValue
                    && _machine.Values.TryGetValue(machineValue, out var resolvedDetails)
                        ? resolvedDetails
                        : null;
                var width = details?.Width ?? InferWidth(definition.Variable);
                var shape = details is { Shape.Domain: not MachineValueDomain.Unknown }
                    ? details.Shape
                    : InferShape(definition.Variable, width);
                var value = NewValue(
                    definition.Variable,
                    width,
                    TypeForOperation(planned.Source, definition.Variable, width),
                    planned.Source.Evidence,
                    shape: shape);
                if (definition.IsKill)
                {
                    operation.Kills.Add(value);
                }
                else
                {
                    operation.Outputs.Add(value);
                }

                Push(definition.Variable, value, pushed);
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STACKSLOT") == "2"
                    && definition.Variable.StartsWith("stack:", StringComparison.Ordinal))
                {
                    Console.Error.WriteLine(
                        $"[ssapush] {_machine.Method}\t{planned.Source.Id}\t{planned.Source.Opcode}"
                        + $"\tvar={definition.Variable}\tblock={block.Id}");
                }
                _definitions[value] = new SsaDefinition(
                    value,
                    // kill 只是把寄存器打成未定义，读到它应当渲染成 unknown，
                    // 不能当作本方法算出来的值。
                    definition.IsKill
                        ? SsaDefinitionKind.Undef
                        : SsaDefinitionKind.Operation,
                    block,
                    planned.Source.Id,
                    definition.Variable);
                if (definition.MachineValue is { } id && !_machineValues.TryAdd(id, value))
                {
                    _machine.Diagnostics.Warn(
                        "SSA005",
                        $"Machine value {id} 被多个定义覆盖，保留首次映射。",
                        planned.Source.Address);
                }
            }

            output.Add(operation);

            // 部分 callee-saved 向量寄存器（如 AAPCS64 v8–v15 低 64 位）的高位在非 empty-ret 调用后被破坏。
            if (planned.Opcode == MachineOpcode.Call
                && !_abi.PartialCalleeSavedRegisters.IsDefaultOrEmpty
                && planned.Source.Attributes.ContainsKey("clobbers-high64")
                && !planned.Source.Attributes.ContainsKey("empty-ret"))
            {
                foreach (var reg in _abi.PartialCalleeSavedRegisters)
                {
                    var preserveBits = reg.PreservedWidthBits > 0 ? reg.PreservedWidthBits : 64;
                    if (!_stacks.TryGetValue(reg.CanonicalName, out var vecStack) || vecStack.Count == 0)
                    {
                        continue;
                    }

                    var currentId = vecStack.Peek();
                    if (!_values.TryGetValue(currentId, out var currentVal)
                        || currentVal.Width <= preserveBits
                        || (_definitions.TryGetValue(currentId, out var curDef) && curDef.Kind == SsaDefinitionKind.Undef))
                    {
                        continue;
                    }

                    var subpieceOpId = new OperationId(_nextPhiOperation--);
                    var narrowedShape = MachineValueShape.SimdVector(preserveBits, 1, preserveBits);
                    var narrowedType = currentVal.Type is TypeConstraint.Float { Width: <= 64 } scalarFloat
                        ? new TypeConstraint.Float(Math.Min(preserveBits, scalarFloat.Width), EvidenceSet.Empty)
                        : (TypeConstraint)new TypeConstraint.Unknown(EvidenceSet.Empty);
                    var narrowedId = NewValue(
                        reg.CanonicalName,
                        preserveBits,
                        narrowedType,
                        EvidenceSet.Empty,
                        shape: narrowedShape);
                    var subpieceAttrs = ImmutableDictionary<string, string>.Empty
                        .Add("clobbers-high64-preserve", "true")
                        .Add("offset", "0");
                    var subpieceOp = new MutableSsaOperation(
                        subpieceOpId,
                        MachineOpcode.Subpiece,
                        EvidenceSet.Empty,
                        subpieceAttrs)
                    {
                        Address = planned.Source.Address
                    };
                    subpieceOp.Inputs.Add(currentId);
                    subpieceOp.Outputs.Add(narrowedId);
                    Push(reg.CanonicalName, narrowedId, pushed);
                    _definitions[narrowedId] = new SsaDefinition(
                        narrowedId,
                        SsaDefinitionKind.Operation,
                        block,
                        subpieceOpId,
                        reg.CanonicalName);
                    output.Add(subpieceOp);
                }
            }
        }

        _operations[block] = output;
        foreach (var successor in _graph.SuccessorsOf(block))
        {
            var useSnapshot = preThrowSnapshot is not null
                && exceptionSuccessors is not null
                && exceptionSuccessors.Contains(successor);
            foreach (var (variable, phi) in _phis[successor])
            {
                phi.PhiInputs[block] = useSnapshot && preThrowSnapshot!.TryGetValue(variable, out var beforeThrow)
                    ? beforeThrow
                    : Current(variable);
            }
        }

        return pushed;
    }

    private SsaValueId ResolveUse(
        BlockId block,
        MachineOperation operation,
        PlannedUse use,
        int inputIndex)
    {
        var speculativeArgName = _abi.CanonicalArgumentRegister(use.Variable)
            ?? (inputIndex >= 0 && inputIndex < _abi.CallArgumentRegisters.Length
                ? _abi.CallArgumentRegisters[inputIndex]
                : null);
        if (operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall
            && _calleeReads is not null
            && operation.Attributes.GetValueOrDefault("indirect") != "true"
            && inputIndex is >= 0 and < 32
            && (operation.SpeculativeInputMask & (1u << inputIndex)) != 0
            && speculativeArgName is not null
            && SsaBuilder.TryParseHexAddress(operation.Attributes.GetValueOrDefault("target"), out var targetAddress)
            && !_calleeReads(targetAddress, speculativeArgName)
            && _stacks.TryGetValue(use.Variable, out var specStack)
            && specStack.Count != 0)
        {
            var candidateId = specStack.Peek();
            var isProvenUnreadDeadValue = _definitions.TryGetValue(candidateId, out var candDef)
                && (candDef.Kind is SsaDefinitionKind.Input or SsaDefinitionKind.Undef
                    || (string.Equals(speculativeArgName, _abi.FloatReturnRegister, StringComparison.OrdinalIgnoreCase)
                        && candDef.Kind == SsaDefinitionKind.Operation
                        && candDef.Operation is { } defOpId
                        && _plan.GetValueOrDefault(candDef.Block, [])
                            .Any(p => p.Source.Id == defOpId && p.Opcode is MachineOpcode.Call or MachineOpcode.TailCall)));
            if (isProvenUnreadDeadValue)
            {
                return NewUnusedAbiValue(block, use.Variable);
            }
        }

        // 变量版本栈是唯一按支配序压弹的结构，寄存器读一律以它为准。
        //
        // 不能走 machine value 直连：机器 IR 里一个寄存器整个函数只有一个 ValueId，
        // `_machineValues` 又只保留首次映射，于是 `bl` 之后对 x0 的读会退回入口 live-in，
        // 把调用返回值渲染成 this——看着通顺，其实是错的。直连只在版本栈确实没有该变量
        // 时兜底（纯机器临时值没有寄存器名）。
        if (_stacks.TryGetValue(use.Variable, out var stack) && stack.Count != 0)
        {
            // 诊断（IL2CPP_TRACE_STACKSLOT=2）：提升的栈槽读到种子（version 0）——
            // 该变量在支配路径上从未被写过，值是 undef。定位「写」为何没到达读点。
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STACKSLOT") == "2"
                && use.Variable.StartsWith("stack:", StringComparison.Ordinal)
                && _values.TryGetValue(stack.Peek(), out var topValue)
                && topValue.Version == 0)
            {
                Console.Error.WriteLine(
                    $"[ssainit] {_machine.Method}\t{operation.Id}\t{operation.Opcode}"
                    + $"\tvar={use.Variable}\tblock={block.Id}");
            }

            return stack.Peek();
        }

        if (use.DirectValue is { } direct
            && _machineValues.TryGetValue(direct, out var mapped)
            && _definitions.TryGetValue(mapped, out var definition)
            && (definition.Kind is SsaDefinitionKind.Constant
                || definition.Block == block
                || _dominance.Dominates(definition.Block, block)))
        {
            return mapped;
        }

        if (use.DirectValue is { } missing)
        {
            _machine.Diagnostics.Warn(
                "SSA006",
                $"{operation.Id} 使用的 {missing} 尚无可支配定义；回退到变量栈。",
                operation.Address);
        }

        // 诊断（IL2CPP_TRACE_STACKSLOT=2）：提升的栈槽在访问点没有任何版本——
        // 说明「写」的定义没有到达这里（块序/支配/不可达）。静默的 default 值来源。
        if (use.Variable.StartsWith("stack:", StringComparison.Ordinal)
            && Environment.GetEnvironmentVariable("IL2CPP_TRACE_STACKSLOT") == "2")
        {
            Console.Error.WriteLine(
                $"[ssaunbound] {_machine.Method}\t{operation.Id}\t{operation.Opcode}"
                + $"\tvar={use.Variable}\tblock={block.Id}");
        }

        return Current(use.Variable);
    }

    private SsaValueId Current(string variable)
    {
        if (_stacks.TryGetValue(variable, out var stack) && stack.Count != 0)
        {
            return stack.Peek();
        }

        // 规划阶段应已为所有变量建种子；此分支只防御损坏输入。
        var id = new SsaValueId(_nextValue++);
        var evidence = EvidenceSet.Empty;
        var width = InferWidth(variable);
        _values[id] = new SsaValue(
            id,
            width,
            new TypeConstraint.Unknown(evidence),
            variable,
            0,
            evidence)
        {
            Shape = InferShape(variable, width)
        };
        _versions[variable] = 0;
        _stacks[variable] = new Stack<SsaValueId>([id]);
        _definitions[id] = new SsaDefinition(
            id,
            SsaDefinitionKind.Undef,
            _graph.Entry,
            null,
            variable);
        return id;
    }

    private SsaValueId NewUnusedAbiValue(BlockId block, string variable)
    {
        var id = new SsaValueId(_nextValue++);
        var width = InferWidth(variable);
        var evidence = EvidenceSet.Empty;
        _values[id] = new SsaValue(
            id,
            width,
            new TypeConstraint.Unknown(evidence),
            variable,
            0,
            evidence)
        {
            Shape = InferShape(variable, width)
        };
        _definitions[id] = new SsaDefinition(
            id,
            SsaDefinitionKind.Undef,
            block,
            null,
            variable);
        return id;
    }

    private SsaValueId NewValue(
        string variable,
        int width,
        TypeConstraint type,
        EvidenceSet evidence,
        BlockId? landingPadBlock = null,
        MachineValueShape shape = default)
    {
        var version = _versions.GetValueOrDefault(variable) + 1;
        _versions[variable] = version;
        var id = new SsaValueId(_nextValue++);
        _values[id] = new SsaValue(id, width, type, variable, version, evidence, LandingPadBlock: landingPadBlock)
        {
            Shape = shape.Domain != MachineValueDomain.Unknown ? shape : InferShape(variable, width)
        };
        return id;
    }

    private void Push(string variable, SsaValueId value, ICollection<string> pushed)
    {
        if (!_stacks.TryGetValue(variable, out var stack))
        {
            stack = [];
            _stacks[variable] = stack;
        }

        stack.Push(value);
        pushed.Add(variable);
    }

    private void CompleteMissingPhiInputs()
    {
        foreach (var block in _graph.Blocks)
        {
            foreach (var (variable, phi) in _phis[block])
            {
                foreach (var predecessor in _graph.PredecessorsOf(block))
                {
                    if (!phi.PhiInputs.ContainsKey(predecessor))
                    {
                        phi.PhiInputs[predecessor] = Current(variable);
                        _machine.Diagnostics.Warn(
                            "SSA007",
                            $"{block} 的 {variable} phi 缺少来自 {predecessor} 的定义，填入入口 undef。");
                    }
                }
            }
        }
    }
}
