using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public sealed class CommonSubexpressionEliminationPass : ISsaPass
{
    public SsaFacts Reads => SsaFacts.Expressions;

    public string Name => "cse";

    public bool Run(SsaPassContext context)
    {
        var candidates = new Dictionary<ExpressionKey, List<Candidate>>();
        var replacements = new Dictionary<SsaValueId, SsaValueId>();
        var evidence = new Dictionary<SsaValueId, EvidenceSet>();
        var blockOrder = context.ControlFlow.ReversePostOrder
            .Concat(context.ControlFlow.Blocks.Except(context.ControlFlow.Reachable));
        foreach (var blockId in blockOrder)
        {
            foreach (var operation in context.Method.Blocks[blockId].Operations)
            {
                if (!IsPure(operation) || operation.Outputs.Length == 0)
                {
                    continue;
                }

                var key = MakeKey(context, operation);
                var previous = candidates.GetValueOrDefault(key, []);
                var dominating = previous.LastOrDefault(candidate =>
                    context.Dominance.Dominates(candidate.Block, blockId));
                if (dominating is not null
                    && dominating.Outputs.Length == operation.Outputs.Length)
                {
                    for (var index = 0; index < operation.Outputs.Length; ++index)
                    {
                        replacements[operation.Outputs[index]] = dominating.Outputs[index];
                    }

                    var lead = dominating.Outputs[0];
                    evidence[lead] = evidence.GetValueOrDefault(lead, dominating.Evidence).Union(operation.Evidence);
                    continue;
                }

                previous.Add(new Candidate(
                    blockId,
                    operation.Outputs,
                    operation.Evidence));
                candidates[key] = previous;
            }
        }

        if (replacements.Count == 0)
        {
            return false;
        }

        context.ReplaceUses(replacements);
        context.RewriteOperations((_, operation) =>
        {
            if (operation.Outputs.IsEmpty) return operation;
            if (replacements.ContainsKey(operation.Outputs[0]))
            {
                return context.Retire(operation);
            }

            return evidence.TryGetValue(operation.Outputs[0], out var merged)
                ? operation with { Evidence = merged }
                : operation;
        });
        return true;
    }

    private static ExpressionKey MakeKey(SsaPassContext context, SsaOperation operation)
    {
        var inputs = operation.Inputs.Select(input => input.Id).ToArray();
        // 带右侧移位/扩展修饰（如 add x0, x1, x2, lsl #2）的操作绝不可交换；
        // 三输入乘加 `madd`/`smaddl`/`umaddl`（Inputs=[n, m, a]，结果 a + n*m）也绝不能把 3 个输入一起排序！
        if (IsCommutative(operation.Opcode)
            && inputs.Length == 2
            && !InvertsRightHandSide(context, operation)
            && !IsReplicatedVectorMask(context, operation)
            && !RegisterOperandModifier.Has(operation))
        {
            Array.Sort(inputs);
        }

        var widths = operation.Outputs
            .Select(output => context.Method.Values[output].Width);
        var mnemonic = context.SourceOf(operation)?.Mnemonic ?? string.Empty;
        // 排除物理编码与寄存器列表噪声（raw-word / defines / uses），对 operand-text 仅规范化物理寄存器编号
        // （如 x10 -> x、v3.4s -> v.4s、v2.s[1] -> v.s[1]），严格保留寄存器位宽、SIMD 排列、lane 索引、条件码与立即数，
        // 防止把不同宽度/不同 lane/不同条件的 ARM64 指令错误合并为同一公共子表达式。
        var rawAttrs = operation.Attributes ?? context.SourceOf(operation)?.Attributes;
        var attributes = rawAttrs?
            .Where(pair => pair.Key is not ("raw-word" or "defines" or "uses"))
            .OrderBy(pair => pair.Key, StringComparer.Ordinal)
            .Select(pair => pair.Key == "operand-text"
                ? $"operand-shape={NormalizeOperandShape(pair.Value)}"
                : $"{pair.Key}={pair.Value}")
            ?? [];
        var modifierKey = operation.InputModifier.IsNone
            ? string.Empty
            : $"|mod:{operation.InputModifier.Kind}:{operation.InputModifier.Amount}";
        return new ExpressionKey(
            operation.Opcode,
            string.Join(",", inputs),
            string.Join(",", widths),
            $"{mnemonic}|{string.Join(";", attributes)}{modifierKey}");
    }

    /// <summary>
    /// 仅剥离物理寄存器编号（x8/x10 -> x、w2/w5 -> w、v0.4s/v3.4s -> v.4s、v2.s[1] -> v.s[1]），
    /// 完整保留寄存器族/位宽前缀、SIMD 排列、lane 下标、条件码、移位修饰与立即数。
    /// </summary>
    private static string NormalizeOperandShape(string operandText)
    {
        if (string.IsNullOrEmpty(operandText))
        {
            return string.Empty;
        }

        var sb = new System.Text.StringBuilder(operandText.Length);
        var i = 0;
        while (i < operandText.Length)
        {
            var c = operandText[i];
            var atBoundary = i == 0 || operandText[i - 1] is ' ' or ',' or '[' or '{' or '\t';
            if (atBoundary
                && c is 'x' or 'X' or 'w' or 'W' or 'v' or 'V' or 'q' or 'Q' or 'd' or 'D' or 's' or 'S' or 'h' or 'H' or 'b' or 'B'
                && i + 1 < operandText.Length
                && char.IsAsciiDigit(operandText[i + 1]))
            {
                var j = i + 1;
                while (j < operandText.Length && char.IsAsciiDigit(operandText[j]))
                {
                    j++;
                }

                // 物理寄存器后只能跟结尾或分隔符（空格、逗号、点、右括号），排除意外拼接词。
                if (j == operandText.Length || operandText[j] is ' ' or ',' or '.' or ']' or '}' or '\t')
                {
                    sb.Append(char.ToLowerInvariant(c));
                    i = j;
                    continue;
                }
            }

            sb.Append(c);
            i++;
        }

        return sb.ToString();
    }

    private static bool IsPure(SsaOperation operation) =>
        operation.MemoryInput is null
        && operation.MemoryOutput is null
        && operation.Opcode is not (
            MachineOpcode.Nop or MachineOpcode.Copy or MachineOpcode.Phi or MachineOpcode.Load
            or MachineOpcode.Store or MachineOpcode.Call or MachineOpcode.TailCall
            or MachineOpcode.Return or MachineOpcode.Branch
            or MachineOpcode.ConditionalBranch or MachineOpcode.IndirectBranch
            or MachineOpcode.Opaque);

    private static bool IsCommutative(MachineOpcode opcode) =>
        opcode is MachineOpcode.Add or MachineOpcode.Multiply
            or MachineOpcode.And or MachineOpcode.Or or MachineOpcode.Xor;

    private static bool InvertsRightHandSide(SsaPassContext context, SsaOperation operation) =>
        operation.Attributes?.GetValueOrDefault("invert-rhs", "false") == "true"
        || context.SourceOf(operation)?.Attributes.GetValueOrDefault("invert-rhs", "false")
            == "true";

    private static bool IsReplicatedVectorMask(SsaPassContext context, SsaOperation operation) =>
        operation.Attributes?.GetValueOrDefault("vector-mask-replicated", "false") == "true"
        || context.SourceOf(operation)?.Attributes.GetValueOrDefault("vector-mask-replicated", "false")
            == "true";

    private sealed record Candidate(
        BlockId Block,
        System.Collections.Immutable.ImmutableArray<SsaValueId> Outputs,
        EvidenceSet Evidence);

    private readonly record struct ExpressionKey(
        MachineOpcode Opcode,
        string Inputs,
        string Widths,
        string Attributes);
}

public sealed class DeadCodeEliminationPass : ISsaPass
{
    public SsaFacts Reads => SsaFacts.Uses;

    public string Name => "dead-code";

    public bool Run(SsaPassContext context)
    {
        var operations = context.Method.Blocks.Values
            .SelectMany(block => block.Operations.Select(
                operation => new OperationLocation(block.Id, operation)))
            .ToArray();
        var producers = new Dictionary<SsaValueId, OperationLocation>();
        foreach (var location in operations)
        {
            foreach (var output in location.Operation.Outputs)
            {
                producers[output] = location;
            }
        }

        var live = new HashSet<OperationLocation>();
        var work = new Queue<OperationLocation>(
            operations.Where(location => HasObservableEffect(location.Operation)));
        while (work.Count != 0)
        {
            var location = work.Dequeue();
            if (!live.Add(location))
            {
                continue;
            }

            foreach (var input in location.Operation.Inputs
                         .Concat(location.Operation.PhiInputs.Select(phi => phi.Value)))
            {
                if (producers.TryGetValue(input, out var producer))
                {
                    work.Enqueue(producer);
                }
            }
        }

        var dead = operations
            .Where(location => !live.Contains(location)
                && location.Operation.Opcode != MachineOpcode.Nop)
            .Select(location => location.Operation)
            .ToHashSet<SsaOperation>(ReferenceEqualityComparer.Instance);
        if (dead.Count == 0)
        {
            return false;
        }

        context.RewriteOperations((_, operation) =>
            dead.Contains(operation)
                ? context.Retire(operation)
                : operation);
        return true;
    }

    private static bool HasObservableEffect(SsaOperation operation)
    {
        if (operation.Opcode == MachineOpcode.Load)
        {
            if (operation.Attributes is null)
            {
                return false;
            }

            if (string.Equals(
                    operation.Attributes.GetValueOrDefault("volatile"),
                    "true",
                    StringComparison.OrdinalIgnoreCase))
            {
                return true;
            }

            return operation.Attributes.Keys.Any(key =>
                key.Contains("atomic", StringComparison.OrdinalIgnoreCase)
                || key.Contains("memory-order", StringComparison.OrdinalIgnoreCase));
        }

        return operation.MemoryInput is not null
            || operation.MemoryOutput is not null
            || operation.Opcode is MachineOpcode.Nop
                or MachineOpcode.Store or MachineOpcode.Call or MachineOpcode.TailCall
                or MachineOpcode.Return or MachineOpcode.Branch
                or MachineOpcode.ConditionalBranch or MachineOpcode.IndirectBranch
                or MachineOpcode.Opaque;
    }

    private sealed record OperationLocation(BlockId Block, SsaOperation Operation);
}
