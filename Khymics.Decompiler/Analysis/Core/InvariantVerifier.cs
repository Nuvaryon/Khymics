using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public sealed record InvariantViolation(
    string Code,
    string Message,
    BlockId? Block = null,
    OperationId? Operation = null);

public sealed record VerificationResult(ImmutableArray<InvariantViolation> Violations)
{
    public bool IsValid => Violations.Length == 0;
}

public static partial class InvariantVerifier
{
    public static VerificationResult Verify(SsaMethod method) =>
        VerifySsa(method, ImmutableHashSet<SsaValueId>.Empty);

    public static VerificationResult Verify(SsaPassContext context) =>
        VerifySsa(context.Method, context.Constants.Keys.ToImmutableHashSet());

    public static VerificationResult Verify(MemorySsaResult memory, ControlFlowGraph graph)
    {
        ArgumentNullException.ThrowIfNull(memory);
        ArgumentNullException.ThrowIfNull(graph);
        var errors = ImmutableArray.CreateBuilder<InvariantViolation>();
        var dominance = DominanceAnalysis.Compute(graph);
        foreach (var (block, phis) in memory.Phis)
        {
            var preds = graph.Predecessors.TryGetValue(block, out var incoming) ? incoming : ImmutableArray<BlockId>.Empty;
            foreach (var phi in phis)
            {
                if (!memory.Values.ContainsKey(phi.Output))
                {
                    errors.Add(new InvariantViolation("MSSA001", $"MemoryPhi 输出 {phi.Output} 未登记。", block));
                }

                if (phi.Inputs.Length != preds.Length)
                {
                    errors.Add(new InvariantViolation("MSSA002", $"MemoryPhi 入边数与块 {block} 前驱数不一致。", block));
                }

                foreach (var input in phi.Inputs)
                {
                    if (!memory.Values.TryGetValue(input.Value, out var def))
                    {
                        errors.Add(new InvariantViolation("MSSA003", $"MemoryPhi 使用未定义值 {input.Value}。", block));
                    }
                    else if (def.DefinitionKind != MemorySsaDefinitionKind.Initial
                        && def.DefinitionBlock != input.Predecessor
                        && !dominance.Dominates(def.DefinitionBlock, input.Predecessor))
                    {
                        errors.Add(new InvariantViolation("MSSA004", $"MemoryPhi 输入 {input.Value} 不支配前驱 {input.Predecessor}。", block));
                    }
                }
            }
        }

        foreach (var (block, accesses) in memory.Accesses)
        {
            foreach (var access in accesses)
            {
                if (!memory.Values.TryGetValue(access.Input, out var def))
                {
                    errors.Add(new InvariantViolation("MSSA005", $"访存输入 {access.Input} 未定义。", block, access.Operation));
                }
                else if (def.DefinitionKind != MemorySsaDefinitionKind.Initial
                    && def.DefinitionBlock != block
                    && !dominance.Dominates(def.DefinitionBlock, block))
                {
                    errors.Add(new InvariantViolation("MSSA006", $"访存输入 {access.Input} 不支配块 {block}。", block, access.Operation));
                }
            }
        }

        return new VerificationResult(errors.ToImmutable());
    }

    private static VerificationResult VerifySsa(
        SsaMethod method,
        ImmutableHashSet<SsaValueId> extraRoots)
    {
        ArgumentNullException.ThrowIfNull(method);
        var errors = ImmutableArray.CreateBuilder<InvariantViolation>();
        VerifySsaEdges(method, errors);
        var graph = ControlFlowGraph.FromSsa(method);
        var dominance = DominanceAnalysis.Compute(graph);
        var producers = new Dictionary<SsaValueId, Producer>();
        var roots = method.Values.Values.Where(value => value.Version == 0)
            .Select(value => value.Id)
            .Concat(extraRoots)
            .ToHashSet();

        // 异常处理落地点入口由 unwinder 提供的寄存器版本（SsaValue.LandingPadBlock 非空）：
        // 视作该落地点块入口（索引 -1）的合法定义，既不误报 SSA014，又继续校验其支配所有使用点。
        foreach (var value in method.Values.Values)
        {
            if (value.LandingPadBlock is { } lpBlock && method.Blocks.ContainsKey(lpBlock))
            {
                producers.TryAdd(value.Id, new Producer(lpBlock, -1, default));
            }
        }

        foreach (var block in method.Blocks.Values)
        {
            for (var operationIndex = 0; operationIndex < block.Operations.Length; ++operationIndex)
            {
                var operation = block.Operations[operationIndex];
                // kill 与 output 一样是该变量的一次定义（只是值未定义），
                // 否则用到它的地方会被当成“无生产者”。
                foreach (var output in operation.Outputs.Concat(operation.Kills))
                {
                    if (!method.Values.ContainsKey(output))
                    {
                        errors.Add(new InvariantViolation(
                            "SSA009",
                            $"输出 {output} 不在值表中。",
                            block.Id,
                            operation.SourceOperation));
                    }
                    else if (!producers.TryAdd(
                                 output,
                                 new Producer(block.Id, operationIndex, operation.SourceOperation)))
                    {
                        errors.Add(new InvariantViolation(
                            "SSA010",
                            $"{output} 有多个定义。",
                            block.Id,
                            operation.SourceOperation));
                    }
                }

                VerifyPhiAlignment(block, operation, errors);
            }
        }

        foreach (var block in method.Blocks.Values)
        {
            for (var operationIndex = 0; operationIndex < block.Operations.Length; ++operationIndex)
            {
                var operation = block.Operations[operationIndex];
                for (var inputIndex = 0; inputIndex < operation.Inputs.Length; ++inputIndex)
                {
                    VerifyUse(
                        method,
                        dominance,
                        producers,
                        roots,
                        operation.Inputs[inputIndex],
                        block.Id,
                        operationIndex,
                        null,
                        operation.SourceOperation,
                        errors);
                }

                foreach (var input in operation.PhiInputs)
                {
                    VerifyUse(
                        method,
                        dominance,
                        producers,
                        roots,
                        input.Value,
                        block.Id,
                        operationIndex,
                        input.Predecessor,
                        operation.SourceOperation,
                        errors);
                }
            }
        }

        return new VerificationResult(errors.ToImmutable());
    }

    private static void VerifySsaEdges(
        SsaMethod method,
        ImmutableArray<InvariantViolation>.Builder errors)
    {
        if (!method.Blocks.ContainsKey(method.EntryBlock))
        {
            errors.Add(new InvariantViolation("CFG001", "SSA 入口块不存在。", method.EntryBlock));
        }

        foreach (var (key, block) in method.Blocks)
        {
            if (key != block.Id)
            {
                errors.Add(new InvariantViolation("CFG002", "块字典键与块 Id 不一致。", key));
            }

            if (block.Predecessors.Distinct().Count() != block.Predecessors.Length
                || block.Successors.Distinct().Count() != block.Successors.Length)
            {
                errors.Add(new InvariantViolation("CFG005", "predecessor/successor 中存在重复块。", block.Id));
            }

            foreach (var successor in block.Successors)
            {
                if (!method.Blocks.TryGetValue(successor, out var target)
                    || !target.Predecessors.Contains(block.Id))
                {
                    errors.Add(new InvariantViolation("CFG006", "successor 缺少反向 predecessor。", block.Id));
                }
            }

            foreach (var predecessor in block.Predecessors)
            {
                if (!method.Blocks.TryGetValue(predecessor, out var source)
                    || !source.Successors.Contains(block.Id))
                {
                    errors.Add(new InvariantViolation("CFG007", "predecessor 缺少正向 successor。", block.Id));
                }
            }
        }
    }

    private static void VerifyPhiAlignment(
        SsaBlock block,
        SsaOperation operation,
        ImmutableArray<InvariantViolation>.Builder errors)
    {
        if (operation.Opcode == MachineOpcode.Phi)
        {
            if (!operation.PhiInputs.Select(input => input.Predecessor)
                    .SequenceEqual(block.Predecessors))
            {
                errors.Add(new InvariantViolation(
                    "SSA011",
                    "phi incoming 必须按 predecessor 顺序一一对齐。",
                    block.Id,
                    operation.SourceOperation));
            }
        }
        else if (operation.PhiInputs.Length != 0)
        {
            errors.Add(new InvariantViolation(
                "SSA012",
                "非 phi 操作携带了 phi incoming。",
                block.Id,
                operation.SourceOperation));
        }
    }

    private static void VerifyUse(
        SsaMethod method,
        DominanceInfo dominance,
        IReadOnlyDictionary<SsaValueId, Producer> producers,
        IReadOnlySet<SsaValueId> roots,
        SsaValueId value,
        BlockId useBlock,
        int useIndex,
        BlockId? phiPredecessor,
        OperationId operation,
        ImmutableArray<InvariantViolation>.Builder errors)
    {
        if (!method.Values.ContainsKey(value))
        {
            errors.Add(new InvariantViolation(
                "SSA013",
                $"使用 {value}，但值表中不存在。",
                useBlock,
                operation));
            return;
        }

        if (roots.Contains(value))
        {
            return;
        }

        if (!producers.TryGetValue(value, out var producer))
        {
            errors.Add(new InvariantViolation(
                "SSA014",
                $"使用 {value}，但没有定义。",
                useBlock,
                operation));
            return;
        }

        var endpoint = phiPredecessor ?? useBlock;
        var dominates = producer.Block == endpoint
            || dominance.Dominates(producer.Block, endpoint);
        if (!dominates
            || (phiPredecessor is null
                && producer.Block == useBlock
                && producer.OperationIndex >= useIndex))
        {
            errors.Add(new InvariantViolation(
                "SSA015",
                $"{value} 的定义不支配该使用。",
                useBlock,
                operation));
        }
    }

    private sealed record Producer(BlockId Block, int OperationIndex, OperationId Operation);
}
