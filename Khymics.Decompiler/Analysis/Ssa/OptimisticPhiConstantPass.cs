using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

/// <summary>独立调用时只发布 φ 结论。默认流水线与标量运算一起求闭包。</summary>
public sealed class OptimisticPhiConstantPass : ISsaPass
{
    public string Name => "optimistic-phi-constant";

    public SsaFacts Reads => SsaFacts.Expressions | SsaFacts.Constants;

    public bool Run(SsaPassContext context) =>
        SsaConstantSolver.Solve(context, SsaConstantSolver.Scope.PhiOnly);
}

/// <summary>
/// SSA 常量格：未到达 → 已知常量 → 变化值。允许循环中的 φ 暂时忽略未到达输入，
/// 但外部活入、调用破坏值或无法求值的定义从一开始就是变化值。只在整个队列静止后发布结论。
/// </summary>
internal static class SsaConstantSolver
{
    internal enum Scope { OneLayer, PhiOnly, All }

    private static readonly bool DisablePhi = Environment.GetEnvironmentVariable("IL2CPP_NO_OPTIMISTIC_PHI") == "1";

    internal static bool Solve(SsaPassContext context, Scope scope)
    {
        ArgumentNullException.ThrowIfNull(context);
        var includePhi = !DisablePhi && scope is Scope.All or Scope.PhiOnly;
        if (!includePhi && scope == Scope.PhiOnly) return false;

        var definitions = new Dictionary<SsaValueId, SsaOperation>();
        var constants = new Dictionary<SsaValueId, ulong>(context.Constants);
        var varying = new HashSet<SsaValueId>();
        var users = new Dictionary<SsaValueId, List<SsaValueId>>();
        var known = new Dictionary<SsaValueId, ulong>();
        foreach (var block in context.Method.Blocks.Values)
        {
            context.CancellationToken.ThrowIfCancellationRequested();
            foreach (var operation in block.Operations)
            {
                if (operation.Outputs is not [var id] || constants.ContainsKey(id)
                    || operation.MemoryInput is not null || operation.MemoryOutput is not null || !operation.Kills.IsEmpty
                    || !(ConstantFoldingPass.IsFoldable(operation.Opcode)
                        || includePhi && operation.Opcode == MachineOpcode.Phi && !operation.PhiInputs.IsEmpty))
                    continue;

                if (scope == Scope.OneLayer)
                {
                    if (ConstantFoldingPass.TryEvaluateWith(context, operation, constants, out var value))
                        known[id] = value;
                    continue;
                }

                definitions.Add(id, operation);
                if (operation.Opcode == MachineOpcode.Phi)
                {
                    foreach (var input in operation.PhiInputs) AddUse(input.Value, id);
                }
                else
                {
                    foreach (var input in operation.Inputs) AddUse(input, id);
                }
            }
        }

        var pending = new Queue<SsaValueId>(definitions.Keys);
        var queued = new HashSet<SsaValueId>(definitions.Keys);
        while (pending.TryDequeue(out var id))
        {
            context.CancellationToken.ThrowIfCancellationRequested();
            queued.Remove(id);
            if (varying.Contains(id)) continue;
            var definition = definitions[id];
            var (settled, result) = Evaluate(definition);
            if (!settled) continue;
            if (constants.TryGetValue(id, out var previous))
            {
                if (previous == result) continue;
                result = null;
            }
            if (result is { } value)
            {
                constants[id] = value;
                if (scope != Scope.PhiOnly || definition.Opcode == MachineOpcode.Phi) known[id] = value;
            }
            else
            {
                constants.Remove(id);
                known.Remove(id);
                varying.Add(id);
            }

            if (users.TryGetValue(id, out var readers))
                foreach (var reader in readers)
                    if (!varying.Contains(reader) && queued.Add(reader)) pending.Enqueue(reader);
        }

        if (known.Count == 0) return false;
        context.UpdateConstants(known);
        context.RewriteOperations((_, operation) => operation.Outputs is [var id] && known.ContainsKey(id)
            ? SsaPassContext.FoldedConstant(operation) : operation);
        return true;

        void AddUse(SsaValueId input, SsaValueId output)
        {
            if (context.Constants.ContainsKey(input)) return;
            if (!users.TryGetValue(input, out var readers)) users[input] = readers = [];
            readers.Add(output);
        }

        (bool Settled, ulong? Value) Evaluate(SsaOperation operation)
        {
            if (operation.Opcode == MachineOpcode.Phi)
            {
                ulong? common = null;
                foreach (var input in operation.PhiInputs)
                {
                    if (constants.TryGetValue(input.Value, out var value))
                    {
                        // 合流后参与运算的是结果位宽截断过的值。
                        var width = context.Method.Values[operation.Outputs[0]].Width;
                        if (width is > 0 and < 64) value &= (1UL << width) - 1;
                        if (common is not null && common != value) return (true, null);
                        common = value;
                    }
                    else if (!definitions.ContainsKey(input.Value) || varying.Contains(input.Value))
                        return (true, null);
                }
                return (common.HasValue, common);
            }

            var waiting = false;
            foreach (var input in operation.Inputs)
            {
                if (constants.ContainsKey(input)) continue;
                if (varying.Contains(input) || !definitions.ContainsKey(input)) return (true, null);
                waiting = true;
            }
            if (waiting) return (false, null);
            return ConstantFoldingPass.TryEvaluateWith(context, operation, constants, out var bits)
                ? (true, bits) : (true, null);
        }
    }
}
