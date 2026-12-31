using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

internal sealed partial class SsaRenamer
{
    private SsaMethod MaterializeMethod()
    {
        var result = new SsaMethod(
            _machine.Method,
            _graph.Entry,
            _machine.EntryAddress)
        {
            Abi = _machine.Abi,
            StackAnalysis = _stackAnalysis
        };
        foreach (var value in _values.Values.OrderBy(value => value.Id.Id))
        {
            result.AddValue(value);
        }

        foreach (var block in _graph.Blocks)
        {
            var operations = _operations.GetValueOrDefault(block, [])
                .Select(operation => MaterializeOperation(block, operation))
                .ToImmutableArray();
            result.AddBlock(new SsaBlock(
                block,
                operations,
                _graph.PredecessorsOf(block),
                _graph.SuccessorsOf(block),
                _machine.Blocks.TryGetValue(block, out var machineBlock)
                    ? machineBlock.Successors.ToImmutableArray()
                    : []));
        }

        foreach (var diagnostic in _machine.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return result;
    }

    private SsaOperation MaterializeOperation(BlockId block, MutableSsaOperation operation)
    {
        var phiInputs = operation.Opcode == MachineOpcode.Phi
            ? _graph.PredecessorsOf(block)
                .Select(predecessor => new PhiInput(predecessor, operation.PhiInputs[predecessor]))
                .ToImmutableArray()
            : [];
        return new SsaOperation(
            operation.SourceOperation,
            operation.Opcode,
            operation.Inputs.ToImmutableArray(),
            operation.Outputs.ToImmutableArray(),
            phiInputs,
            operation.MemoryInput,
            operation.MemoryOutput,
            operation.Evidence,
            operation.Attributes,
            operation.Kills.ToImmutableArray())
        {
            Address = operation.Address,
            MemoryRegion = operation.MemoryRegion,
            InputModifier = operation.InputModifier,
            SpeculativeInputMask = operation.SpeculativeInputMask
        };
    }

    private ImmutableDictionary<SsaValueId, ImmutableArray<SsaUse>> BuildUses(SsaMethod method)
    {
        var result = method.Values.Keys.ToDictionary(id => id, _ => new List<SsaUse>());
        foreach (var block in method.Blocks.Values)
        {
            foreach (var operation in block.Operations)
            {
                for (var index = 0; index < operation.Inputs.Length; ++index)
                {
                    result[operation.Inputs[index]].Add(new SsaUse(
                        operation.Inputs[index],
                        block.Id,
                        operation.SourceOperation,
                        index,
                        false));
                }

                for (var index = 0; index < operation.PhiInputs.Length; ++index)
                {
                    var input = operation.PhiInputs[index];
                    result[input.Value].Add(new SsaUse(
                        input.Value,
                        block.Id,
                        operation.SourceOperation,
                        index,
                        true,
                        input.Predecessor));
                }
            }
        }

        return result.ToImmutableDictionary(
            pair => pair.Key,
            pair => pair.Value.ToImmutableArray());
    }

    private ImmutableDictionary<OperationId, MachineOperation> BuildSourceOperationMap()
    {
        var result = new Dictionary<OperationId, MachineOperation>();
        foreach (var operation in _plan.Values.SelectMany(operations => operations))
        {
            if (!result.TryAdd(operation.Source.Id, operation.Source))
            {
                _machine.Diagnostics.Warn(
                    "SSA008",
                    $"重复 OperationId {operation.Source.Id}；分析映射保留首次出现。",
                    operation.Source.Address);
            }
        }

        return result.ToImmutableDictionary();
    }

    private Dictionary<string, int>? _definedWidths;

    /// <summary>
    /// 每个变量在计划里各次定义的最大宽度，整方法算一次。以前每问一次都扫全部操作，
    /// φ 与定义各问一次，几千条指令的方法在这里是二次方。
    /// </summary>
    private Dictionary<string, int> DefinedWidths()
    {
        if (_definedWidths is not null)
        {
            return _definedWidths;
        }

        var widths = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (var operation in _plan.Values.SelectMany(operations => operations))
        {
            foreach (var definition in operation.Definitions)
            {
                if (definition.MachineValue is not { } machineValue)
                {
                    continue;
                }

                var width = _machine.Values.GetValueOrDefault(machineValue)?.Width ?? 0;
                if (width > 0 && width > widths.GetValueOrDefault(definition.Variable))
                {
                    widths[definition.Variable] = width;
                }
            }
        }

        _definedWidths = widths;
        return widths;
    }

    private int InferWidth(string variable)
    {
        if (DefinedWidths().TryGetValue(variable, out var defined))
        {
            return defined;
        }

        var stack = _mem2Reg.PromotedSlots.FirstOrDefault(
            slot => StackSlotAnalysisResult.VariableName(slot) == variable);
        return stack.Size > 0 ? stack.Size * 8 : _machine.Abi.PointerSize * 8;
    }

    private TypeConstraint TypeForOperation(MachineOperation operation, string variable, int width)
    {
        if (operation.Opcode == MachineOpcode.Copy
            && operation.Attributes.GetValueOrDefault("float-immediate") is { } lane)
        {
            return new TypeConstraint.Float(
                int.TryParse(lane, NumberStyles.Integer, CultureInfo.InvariantCulture, out var laneWidth)
                    && laneWidth is 16 or 32 or 64
                    ? laneWidth
                    : width <= 32 ? 32 : 64,
                operation.Evidence);
        }

        if (operation.Opcode == MachineOpcode.FloatConvert)
        {
            var outputIsIntegerShape = operation.Outputs.Length > 0
                && _machine.Values.TryGetValue(operation.Outputs[0], out var outputVal)
                && outputVal.Shape.Domain is MachineValueDomain.Integer or MachineValueDomain.Address;
            if (outputIsIntegerShape
                || _abi.IsGeneralPurposeRegister(variable)
                || FloatConversionDirection.ProducesInteger(operation.Attributes))
            {
                return new TypeConstraint.Integer(
                    width,
                    FloatConversionDirection.IntegerSignedness(operation.Attributes),
                    operation.Evidence);
            }

            return new TypeConstraint.Float(width, operation.Evidence);
        }

        return operation.Opcode switch
        {
            MachineOpcode.FloatAdd or MachineOpcode.FloatSubtract
                or MachineOpcode.FloatNegate
                or MachineOpcode.FloatMultiply or MachineOpcode.FloatDivide =>
                new TypeConstraint.Float(width, operation.Evidence),
            MachineOpcode.Compare or MachineOpcode.FloatCompare =>
                new TypeConstraint.Integer(width, Signedness.Unsigned, operation.Evidence),
            MachineOpcode.Address =>
                new TypeConstraint.NativePointer(
                    null,
                    operation.MemoryRegion ?? MemoryRegion.UnknownHeap,
                    operation.Evidence),
            _ => new TypeConstraint.Unknown(operation.Evidence)
        };
    }

    private static ulong Mask(ulong value, int width) =>
        width is > 0 and < 64 ? value & ((1UL << width) - 1) : value;
}
