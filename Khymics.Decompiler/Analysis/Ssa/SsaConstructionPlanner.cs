using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

internal static class SsaConstructionPlanner
{
    public static ImmutableDictionary<BlockId, ImmutableArray<PlannedOperation>> Build(
        MachineMethod method,
        Mem2RegResult mem2Reg)
    {
        var result = new Dictionary<BlockId, ImmutableArray<PlannedOperation>>();
        foreach (var block in method.Blocks.Values)
        {
            var operations = block.Operations
                .Select(operation => PlanOperation(method, block.Id, operation, mem2Reg))
                .ToImmutableArray();
            result[block.Id] = operations;
        }

        return result.ToImmutableDictionary();
    }

    public static string VariableForValue(MachineMethod method, ValueId valueId)
    {
        if (method.Values.TryGetValue(valueId, out var value)
            && !string.IsNullOrWhiteSpace(value.Register))
        {
            return NormalizeVariable(value.Register!);
        }

        return $"value:{valueId.Id}";
    }

    private static PlannedOperation PlanOperation(
        MachineMethod method,
        BlockId block,
        MachineOperation operation,
        Mem2RegResult mem2Reg)
    {
        if (mem2Reg.StackAnalysis.TryGetPromotableAccess(operation.Id, out var stackAccess))
        {
            return stackAccess.Kind == StackAccessKind.Load
                ? PlanPromotedLoad(method, block, operation, stackAccess)
                : PlanPromotedStore(method, block, operation, stackAccess);
        }

        var explicitUses = AttributeVariables(operation, "uses");
        var explicitDefinitions = AttributeVariables(operation, "defines");
        ReportMismatch(method, operation, "uses", explicitUses.Length, operation.Inputs.Length);
        ReportMismatch(method, operation, "defines", explicitDefinitions.Length, operation.Outputs.Length);

        var uses = new List<PlannedUse>();
        var useCount = Math.Max(explicitUses.Length, operation.Inputs.Length);
        for (var index = 0; index < useCount; ++index)
        {
            if (index < explicitUses.Length)
            {
                uses.Add(new PlannedUse(explicitUses[index], null));
            }
            else
            {
                var value = operation.Inputs[index];
                uses.Add(new PlannedUse(VariableForValue(method, value), value));
            }
        }

        var definitions = PlanDefinitions(method, operation, explicitDefinitions);
        if (explicitDefinitions.Length == 0 && operation.Outputs.Length != 0)
        {
            // 带上操作码与助记符：这条诊断在大方法里成百上千条，只有编号的话看不出缺口
            // 集中在哪几类指令上，而那正是判断"该补哪条提升规则"的依据。
            method.Diagnostics.Warn(
                "SSA001",
                $"操作 {operation.Id}（{operation.Opcode}"
                + (operation.Attributes?.GetValueOrDefault("mnemonic") is { } mnemonic
                    ? $"/{mnemonic}"
                    : string.Empty)
                + "）没有 defines 属性；按 ValueId 建立保守临时变量。",
                operation.Address);
        }

        return new PlannedOperation(
            block,
            operation,
            operation.Opcode,
            uses.ToImmutableArray(),
            definitions);
    }

    private static PlannedOperation PlanPromotedLoad(
        MachineMethod method,
        BlockId block,
        MachineOperation operation,
        StackAccess access)
    {
        var explicitDefinitions = AttributeVariables(operation, "defines");
        var definitions = PlanDefinitions(method, operation, explicitDefinitions);
        if (explicitDefinitions.Length == 0 && operation.Outputs.Length != 0)
        {
            method.Diagnostics.Warn(
                "SSA001",
                $"提升后的栈读取 {operation.Id} 没有 defines；输出按 ValueId 建立临时变量。",
                operation.Address);
        }

        return new PlannedOperation(
            block,
            operation,
            MachineOpcode.Copy,
            [new PlannedUse(StackSlotAnalysisResult.VariableName(access.Slot), null)],
            definitions);
    }

    private static PlannedOperation PlanPromotedStore(
        MachineMethod method,
        BlockId block,
        MachineOperation operation,
        StackAccess access)
    {
        var uses = new List<PlannedUse>();
        if (access.ValueInputIndex is { } index && index < operation.Inputs.Length)
        {
            var input = operation.Inputs[index];
            uses.Add(new PlannedUse(VariableForValue(method, input), input));
        }
        else
        {
            method.Diagnostics.Warn(
                "SSA002",
                $"栈写入 {operation.Id} 没有可识别的数据输入，提升值按 undef 处理。",
                operation.Address);
            uses.Add(new PlannedUse($"undef:store:{operation.Id.Id}", null));
        }

        return new PlannedOperation(
            block,
            operation,
            MachineOpcode.Copy,
            uses.ToImmutableArray(),
            [new PlannedDefinition(StackSlotAnalysisResult.VariableName(access.Slot), null)]);
    }

    private static ImmutableArray<PlannedDefinition> PlanDefinitions(
        MachineMethod method,
        MachineOperation operation,
        ImmutableArray<string> explicitDefinitions)
    {
        // 调用的输出里只有 ABI 返回寄存器承载结果，其余是 caller-saved 被破坏；
        // 后者规划成 kill，别让残值以“结果”的身份进入数据流。
        var results = operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall
            ? ResultRegisters(method.Abi, operation)
            : null;
        var definitions = new List<PlannedDefinition>();
        var count = Math.Max(explicitDefinitions.Length, operation.Outputs.Length);
        for (var index = 0; index < count; ++index)
        {
            var machineValue = index < operation.Outputs.Length
                ? operation.Outputs[index]
                : (ValueId?)null;
            var variable = index < explicitDefinitions.Length
                ? explicitDefinitions[index]
                : VariableForValue(method, machineValue!.Value);
            definitions.Add(new PlannedDefinition(
                variable,
                machineValue,
                results is not null && !results.Contains(variable)));
        }

        return definitions.ToImmutableArray();
    }

    private static HashSet<string> ResultRegisters(Model.TargetAbi abi, MachineOperation operation)
    {
        var configured = operation.Attributes
            .FirstOrDefault(item => string.Equals(
                item.Key,
                "result-registers",
                StringComparison.OrdinalIgnoreCase))
            .Value;
        return string.IsNullOrWhiteSpace(configured)
            ? [.. TargetAbiDescriptor.For(abi).DefaultReturnRegisters.Select(NormalizeVariable)]
            : configured
                .Split([',', ';', ' ', '\t'], StringSplitOptions.RemoveEmptyEntries)
                .Select(NormalizeVariable)
                .ToHashSet(StringComparer.Ordinal);
    }

    private static ImmutableArray<string> AttributeVariables(
        MachineOperation operation,
        string key)
    {
        var pair = operation.Attributes.FirstOrDefault(
            item => string.Equals(item.Key, key, StringComparison.OrdinalIgnoreCase));
        if (pair.Key is null || string.IsNullOrWhiteSpace(pair.Value))
        {
            return [];
        }

        return pair.Value
            .Split([',', ';', ' ', '\t'], StringSplitOptions.RemoveEmptyEntries)
            .Select(NormalizeVariable)
            .ToImmutableArray();
    }

    private static string NormalizeVariable(string variable) =>
        variable.Trim().ToLowerInvariant();

    private static void ReportMismatch(
        MachineMethod method,
        MachineOperation operation,
        string attribute,
        int attributeCount,
        int valueCount)
    {
        if (attributeCount != 0 && attributeCount != valueCount)
        {
            method.Diagnostics.Warn(
                "SSA003",
                $"{operation.Id} 的 {attribute} 数量 {attributeCount} 与值数量 {valueCount} 不同；"
                + "缺项按 ValueId，超出项按隐式变量处理。",
                operation.Address);
        }
    }
}
