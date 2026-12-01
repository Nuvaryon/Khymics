using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public static partial class InvariantVerifier
{
    public static VerificationResult Verify(MachineMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var errors = ImmutableArray.CreateBuilder<InvariantViolation>();
        if (!method.Blocks.ContainsKey(method.EntryBlock))
        {
            errors.Add(new InvariantViolation("CFG001", "入口块不存在。", method.EntryBlock));
        }

        foreach (var (key, block) in method.Blocks)
        {
            if (key != block.Id)
            {
                errors.Add(new InvariantViolation("CFG002", "块字典键与块 Id 不一致。", key));
            }

            var targets = new HashSet<BlockId>();
            foreach (var edge in block.Successors)
            {
                if (edge.Source != block.Id)
                {
                    errors.Add(new InvariantViolation("CFG003", "控制流边源块不一致。", block.Id));
                }

                if (edge.Target is not { } target)
                {
                    continue;
                }

                if (!method.Blocks.ContainsKey(target))
                {
                    errors.Add(new InvariantViolation("CFG004", "控制流边目标块不存在。", block.Id));
                }

                if (!targets.Add(target))
                {
                    errors.Add(new InvariantViolation("CFG005", "同一目标存在重复控制流边。", block.Id));
                }
            }
        }

        return new VerificationResult(errors.ToImmutable());
    }

    public static VerificationResult Verify(
        MemorySsaResult memory,
        ControlFlowGraph graph)
    {
        ArgumentNullException.ThrowIfNull(memory);
        ArgumentNullException.ThrowIfNull(graph);
        var errors = ImmutableArray.CreateBuilder<InvariantViolation>();
        foreach (var block in graph.Blocks)
        {
            foreach (var phi in memory.Phis.GetValueOrDefault(block, []))
            {
                var expected = graph.PredecessorsOf(block);
                var actual = phi.Inputs.Select(input => input.Predecessor);
                if (!actual.SequenceEqual(expected))
                {
                    errors.Add(new InvariantViolation(
                        "MSSA002",
                        $"{phi.Region} memory phi 的 incoming 与 predecessor 未对齐。",
                        block));
                }

                CheckMemoryValue(memory, phi.Output, phi.Region, errors, block, null);
                foreach (var input in phi.Inputs)
                {
                    CheckMemoryValue(memory, input.Value, phi.Region, errors, block, null);
                }
            }

            foreach (var access in memory.Accesses.GetValueOrDefault(block, []))
            {
                CheckMemoryValue(memory, access.Input, access.Region, errors, block, access.Operation);
                if (access.Output is { } output)
                {
                    CheckMemoryValue(memory, output, access.Region, errors, block, access.Operation);
                }
            }
        }

        return new VerificationResult(errors.ToImmutable());
    }

    private static void CheckMemoryValue(
        MemorySsaResult memory,
        MemoryId value,
        MemoryRegion expectedRegion,
        ImmutableArray<InvariantViolation>.Builder errors,
        BlockId block,
        OperationId? operation)
    {
        if (!memory.Values.TryGetValue(value, out var definition))
        {
            errors.Add(new InvariantViolation(
                "MSSA003",
                $"Memory value {value} 没有定义。",
                block,
                operation));
        }
        else if (definition.Region != expectedRegion)
        {
            errors.Add(new InvariantViolation(
                "MSSA004",
                $"{value} 属于 {definition.Region}，却用于 {expectedRegion}。",
                block,
                operation));
        }
    }
}
