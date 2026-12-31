using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public static class MemorySsaBuilder
{
    public static MemorySsaResult Build(
        MachineMethod method,
        SsaBuildResult? scalarSsa = null,
        Func<MachineOperation, CallMemoryEffect?>? callEffects = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var graph = scalarSsa?.ControlFlow ?? ControlFlowGraph.FromMachine(method);
        var dominance = scalarSsa?.Dominance ?? DominanceAnalysis.Compute(graph);
        var promoted = scalarSsa?.Mem2Reg;
        var effects = ClassifyOperations(method, promoted, callEffects);
        var definitions = CollectDefinitionBlocks(effects, graph.Reachable);
        var namedDefinitions = definitions.ToDictionary(
            pair => pair.Key.ToString(),
            pair => pair.Value,
            StringComparer.Ordinal);
        var namedPhis = SsaBuilder.PlacePhis(namedDefinitions, dominance.DominanceFrontiers);
        var phiPlacement = namedPhis.ToDictionary(
            pair => Enum.Parse<MemoryRegion>(pair.Key),
            pair => pair.Value);
        return new MemorySsaRenamer(method, graph, dominance, effects, phiPlacement).Run();
    }

    private static ImmutableDictionary<BlockId, ImmutableArray<ClassifiedMemoryOperation>>
        ClassifyOperations(
            MachineMethod method,
            Mem2RegResult? promoted,
            Func<MachineOperation, CallMemoryEffect?>? callEffects)
    {
        return method.Blocks.Values.ToImmutableDictionary(
            block => block.Id,
            block => block.Operations
                .Where(operation => promoted?.IsPromoted(operation.Id) != true)
                .Select(operation => new ClassifiedMemoryOperation(
                    operation,
                    MemoryEffectClassifier.Classify(operation, callEffects)))
                .ToImmutableArray());
    }

    private static Dictionary<MemoryRegion, ImmutableHashSet<BlockId>> CollectDefinitionBlocks(
        IReadOnlyDictionary<BlockId, ImmutableArray<ClassifiedMemoryOperation>> operations,
        ImmutableHashSet<BlockId> reachable)
    {
        var result = Enum.GetValues<MemoryRegion>()
            .ToDictionary(region => region, _ => new HashSet<BlockId>());
        foreach (var (block, blockOperations) in operations)
        {
            if (!reachable.Contains(block))
            {
                continue;
            }

            foreach (var operation in blockOperations)
            {
                foreach (var region in operation.Effect.Writes)
                {
                    result[region].Add(block);
                }
            }
        }

        return result.ToDictionary(
            pair => pair.Key,
            pair => pair.Value.ToImmutableHashSet());
    }

}
