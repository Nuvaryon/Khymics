using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Disassembly;

public sealed class X64Lifter : IArchitectureLifter
{
    private readonly ControlFlowGraphBuilder _graphBuilder;
    private readonly TargetAbi _defaultAbi;

    public X64Lifter(ControlFlowGraphBuilder? graphBuilder = null, TargetAbi? defaultAbi = null)
    {
        var effectiveDefault = defaultAbi ?? TargetAbi.SysV_x64;
        if (effectiveDefault.Architecture != TargetArchitecture.X64)
        {
            throw new ArgumentException($"X64Lifter 不支持架构 {effectiveDefault.Architecture}。", nameof(defaultAbi));
        }

        _graphBuilder = graphBuilder ?? new ControlFlowGraphBuilder();
        _defaultAbi = effectiveDefault;
    }

    public TargetArchitecture Architecture => TargetArchitecture.X64;

    MachineMethod IArchitectureLifter.Lift(
        MethodKey method,
        ulong entryAddress,
        InstructionDecodeResult decoded,
        MachineLiftOptions? options) =>
        Lift(method, entryAddress, decoded, options ?? new MachineLiftOptions());

    MachineMethod IArchitectureLifter.Lift(
        MethodKey method,
        ulong entryAddress,
        IReadOnlyList<DecodedInstruction> instructions,
        MachineLiftOptions? options) =>
        Lift(method, entryAddress, instructions, options ?? new MachineLiftOptions());

    public MachineMethod Lift(
        MethodKey method,
        ulong entryAddress,
        InstructionDecodeResult decoded,
        MachineLiftOptions? options = null)
    {
        ArgumentNullException.ThrowIfNull(decoded);
        options ??= new MachineLiftOptions();
        var result = Lift(method, entryAddress, decoded.Instructions, options);
        foreach (var diagnostic in decoded.Diagnostics)
        {
            result.Diagnostics.Add(new DecompilerDiagnostic(
                diagnostic.Code,
                diagnostic.Severity switch
                {
                    DecoderDiagnosticSeverity.Info => DiagnosticSeverity.Info,
                    DecoderDiagnosticSeverity.Warning => DiagnosticSeverity.Warning,
                    _ => DiagnosticSeverity.Error
                },
                diagnostic.Message,
                diagnostic.Address));
        }

        return result;
    }

    public MachineMethod Lift(
        MethodKey method,
        ulong entryAddress,
        IReadOnlyList<DecodedInstruction> instructions,
        MachineLiftOptions? options = null)
    {
        ArgumentNullException.ThrowIfNull(instructions);
        options ??= new MachineLiftOptions();
        var effectiveAbi = options.Abi ?? _defaultAbi;
        if (effectiveAbi.Architecture != TargetArchitecture.X64)
        {
            throw new ArgumentException($"X64Lifter 不支持架构 {effectiveAbi.Architecture}。", nameof(options));
        }

        IReadOnlyList<DecodedInstruction> methodInstructions = instructions;
        if (options.Boundaries is not null
            && options.Boundaries.TryGetMethod(entryAddress, out var boundary))
        {
            methodInstructions = instructions
                .Where(instruction => boundary.Contains(instruction.Address) || InstructionSubstitutions.IsIslandAddress(instruction.Address))
                .ToArray();
        }

        var machine = new MachineMethod(method, entryAddress, effectiveAbi)
        {
            DecodedInstructionCount = methodInstructions.Count
        };
        if (methodInstructions.Count == 0)
        {
            machine.Diagnostics.Error("X64LIFT002", "方法边界内没有可提升指令。", entryAddress);
            return machine;
        }

        var graphOptions = (options.GraphOptions ?? new ControlFlowGraphOptions()) with
        {
            FlowClassifier = X64InstructionFlowClassifier.Instance,
            FallbackDecoder = options.GraphOptions?.FallbackDecoder ?? new X64InstructionDecoder()
        };

        var graph = _graphBuilder.Build(methodInstructions, entryAddress, options.Boundaries, graphOptions);
        if (DecidedBranches.Dead(graph) is { Count: > 0 } dead)
        {
            methodInstructions = [.. methodInstructions.Where(instruction => !dead.Contains(instruction.Address))];
            machine.DecodedInstructionCount = methodInstructions.Count;
            graph = _graphBuilder.Build(methodInstructions, entryAddress, options.Boundaries, graphOptions);
        }

        if (!options.Unmerge.IsDefaultOrEmpty)
        {
            var before = graph.Blocks.Sum(block => block.Instructions.Length);
            graph = TailUnmerging.Apply(graph, options.Unmerge, graphOptions.JumpTableRegistry);
            machine.DecodedInstructionCount += graph.Blocks.Sum(block => block.Instructions.Length) - before;
        }

        machine.EntryBlock = graph.EntryBlock;
        foreach (var diagnostic in graph.Diagnostics)
        {
            machine.Diagnostics.Add(diagnostic);
        }

        var isWin64 = TargetAbiSpec.From(effectiveAbi).ShadowSpaceBytes > 0;
        var neededOutMasks = ComputeCrossBlockNeededReadMasks(graph, isWin64);
        var (incomingDefinedWidths, incomingMaxWidths, methodSeedWidths) =
            ComputeCrossBlockGprWidthsAndSeeds(graph, isWin64, neededOutMasks);
        var initialLiveInReadWidths = new int[16];
        var futureReadWidths = new int[16];
        var context = new X64LiftContext(machine, graphOptions.ReturnsVoid);
        context.SetMethodSeedWidths(methodSeedWidths);
        foreach (var sourceBlock in graph.Blocks)
        {
            ComputeInitialLiveInReadWidths(sourceBlock.Instructions, isWin64, initialLiveInReadWidths);
            var blockNeededOut = neededOutMasks.GetValueOrDefault(sourceBlock.Id);
            context.BeginBlock(
                incomingDefinedWidths.GetValueOrDefault(sourceBlock.Id),
                incomingMaxWidths.GetValueOrDefault(sourceBlock.Id),
                initialLiveInReadWidths);
            var targetBlock = new MachineBasicBlock(sourceBlock.Id, sourceBlock.StartAddress);
            for (var index = 0; index < sourceBlock.Instructions.Length; index++)
            {
                ImmutableArray<Arm64ControlFlowEdge> outgoing =
                    index == sourceBlock.Instructions.Length - 1
                        ? sourceBlock.Successors
                        : [];
                var instruction = sourceBlock.Instructions[index];
                ComputeIntraBlockFutureReadWidths(sourceBlock.Instructions, index, isWin64, blockNeededOut, futureReadWidths);
                context.SetPendingFutureReadWidths(futureReadWidths);
                context.CurrentAddress = instruction.Address;
                var operation = Tagged(
                    X64LiftSemantics.Lift(context, instruction, outgoing),
                    instruction);

                foreach (var microOp in context.DrainPreOperations())
                {
                    targetBlock.Add(microOp);
                }

                targetBlock.Add(operation);
                foreach (var microOp in context.DrainPostOperations())
                {
                    targetBlock.Add(microOp);
                }

                if (operation.Opcode == MachineOpcode.Opaque && !IsPureOrFenceOpaque(operation))
                {
                    machine.Diagnostics.Warn(
                        "X64LIFT003",
                        $"指令 {operation.Mnemonic} 已按不透明副作用保守提升。",
                        operation.Address);
                }
            }

            foreach (var edge in sourceBlock.Successors)
            {
                if (edge.Kind is Arm64ControlFlowEdgeKind.Return
                    or Arm64ControlFlowEdgeKind.DirectCall
                    or Arm64ControlFlowEdgeKind.IndirectCall
                    or Arm64ControlFlowEdgeKind.TailCall)
                {
                    continue;
                }

                targetBlock.AddEdge(new ControlFlowEdge(
                    edge.Source,
                    edge.Target,
                    MapEdgeKind(edge),
                    edge.NativeTarget,
                    edge.ExceptionSite?.IsCleanupOnly,
                    edge.ExceptionSite?.ActionOffset));
            }

            machine.AddBlock(targetBlock);
        }

        if (machine.HasSilentInstructionLoss)
        {
            machine.Diagnostics.Error(
                "X64LIFT001",
                $"解码 {machine.DecodedInstructionCount} 条，Machine IR 仅记账 {machine.AccountedInstructionCount} 条。",
                entryAddress);
        }

        return machine;
    }

    private static bool IsPureOrFenceOpaque(MachineOperation operation) =>
        operation.Attributes.GetValueOrDefault("memory.effects") == "none"
        || operation.Attributes.ContainsKey("memory-fence");

    private static MachineOperation Tagged(MachineOperation operation, DecodedInstruction instruction)
    {
        if (instruction.Site == 0 && instruction.Facts is null)
        {
            return operation;
        }

        var attributes = operation.Attributes;
        if (instruction.Site != 0)
        {
            attributes = attributes.SetItem("site", instruction.Site.ToString(CultureInfo.InvariantCulture));
        }

        if (instruction.Facts is { } facts)
        {
            attributes = attributes.SetItems(facts);
        }

        return operation with { Attributes = attributes };
    }

    private static int MaskToWidth(ulong mask)
    {
        if (mask == 0) return 0;
        if ((mask & ~0xFFUL) == 0) return 8;
        if ((mask & ~0xFFFFUL) == 0) return 16;
        if ((mask & ~0xFFFF_FFFFUL) == 0) return 32;
        return 64;
    }

    private static List<Arm64BasicBlock> ComputeRpoAndReachable(
        Arm64ControlFlowGraph graph,
        Dictionary<BlockId, Arm64BasicBlock> blockMap,
        out HashSet<BlockId> reachable,
        out Dictionary<BlockId, List<BlockId>> preds)
    {
        preds = new Dictionary<BlockId, List<BlockId>>(graph.Blocks.Length);
        foreach (var b in graph.Blocks)
        {
            preds[b.Id] = [];
        }

        var rpo = new List<Arm64BasicBlock>(graph.Blocks.Length);
        reachable = [];
        var stack = new Stack<(BlockId Id, int EdgeIdx)>();
        if (blockMap.ContainsKey(graph.EntryBlock))
        {
            reachable.Add(graph.EntryBlock);
            stack.Push((graph.EntryBlock, 0));
            while (stack.Count > 0)
            {
                var (curId, edgeIdx) = stack.Pop();
                var cur = blockMap[curId];
                if (edgeIdx < cur.Successors.Length)
                {
                    stack.Push((curId, edgeIdx + 1));
                    var edge = cur.Successors[edgeIdx];
                    if (edge.Kind is not (Arm64ControlFlowEdgeKind.Return
                            or Arm64ControlFlowEdgeKind.DirectCall
                            or Arm64ControlFlowEdgeKind.IndirectCall
                            or Arm64ControlFlowEdgeKind.TailCall)
                        && edge.Target is { } tgt
                        && blockMap.ContainsKey(tgt)
                        && reachable.Add(tgt))
                    {
                        stack.Push((tgt, 0));
                    }
                }
                else
                {
                    rpo.Add(cur);
                }
            }

            rpo.Reverse();
        }

        foreach (var b in graph.Blocks)
        {
            if (!reachable.Contains(b.Id))
            {
                continue;
            }

            foreach (var edge in b.Successors)
            {
                if (edge.Kind is not (Arm64ControlFlowEdgeKind.Return
                        or Arm64ControlFlowEdgeKind.DirectCall
                        or Arm64ControlFlowEdgeKind.IndirectCall
                        or Arm64ControlFlowEdgeKind.TailCall)
                    && edge.Target is { } tgt
                    && preds.TryGetValue(tgt, out var predList))
                {
                    predList.Add(b.Id);
                }
            }
        }

        foreach (var b in graph.Blocks)
        {
            if (!reachable.Contains(b.Id))
            {
                rpo.Add(b);
            }
        }

        return rpo;
    }

    private static Dictionary<BlockId, ulong[]> ComputeCrossBlockNeededReadMasks(
        Arm64ControlFlowGraph graph,
        bool isWin64)
    {
        var blockMap = graph.Blocks.ToDictionary(b => b.Id);
        var rpo = ComputeRpoAndReachable(graph, blockMap, out _, out _);
        var neededIn = new Dictionary<BlockId, ulong[]>(graph.Blocks.Length);
        var neededOut = new Dictionary<BlockId, ulong[]>(graph.Blocks.Length);
        foreach (var b in graph.Blocks)
        {
            neededIn[b.Id] = new ulong[16];
            neededOut[b.Id] = new ulong[16];
        }

        var postOrder = new List<Arm64BasicBlock>(rpo);
        postOrder.Reverse();

        Span<ulong> readMasks = stackalloc ulong[16];
        Span<int> readWidths = stackalloc int[16];
        Span<ulong> writeMasks = stackalloc ulong[16];
        Span<int> writeWidths = stackalloc int[16];
        Span<bool> writeHigh = stackalloc bool[16];
        var tempIn = new ulong[16];
        var tempOut = new ulong[16];

        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var b in postOrder)
            {
                Array.Clear(tempOut);
                foreach (var edge in b.Successors)
                {
                    if (edge.Kind is not (Arm64ControlFlowEdgeKind.Return
                            or Arm64ControlFlowEdgeKind.DirectCall
                            or Arm64ControlFlowEdgeKind.IndirectCall
                            or Arm64ControlFlowEdgeKind.TailCall)
                        && edge.Target is { } tgt
                        && neededIn.TryGetValue(tgt, out var succIn))
                    {
                        for (var r = 0; r < 16; r++)
                        {
                            if (r != 4)
                            {
                                tempOut[r] |= succIn[r];
                            }
                        }
                    }
                }

                var curOut = neededOut[b.Id];
                for (var r = 0; r < 16; r++)
                {
                    if (curOut[r] != tempOut[r])
                    {
                        curOut[r] = tempOut[r];
                        changed = true;
                    }
                }

                Array.Copy(tempOut, tempIn, 16);
                for (var i = b.Instructions.Length - 1; i >= 0; i--)
                {
                    var ins = b.Instructions[i];
                    writeMasks.Clear();
                    writeWidths.Clear();
                    writeHigh.Clear();
                    var unusedNarrow = false;
                    CollectWrittenGprs(ins, isWin64, writeMasks, writeWidths, writeHigh, ref unusedNarrow);
                    for (var r = 0; r < 16; r++)
                    {
                        if (r == 4 || writeMasks[r] == 0)
                        {
                            continue;
                        }

                        tempIn[r] = writeMasks[r] == ulong.MaxValue ? 0UL : (tempIn[r] & ~writeMasks[r]);
                    }

                    readMasks.Clear();
                    readWidths.Clear();
                    CollectReadGprs(ins, readMasks, readWidths);
                    for (var r = 0; r < 16; r++)
                    {
                        if (r != 4 && readMasks[r] != 0)
                        {
                            tempIn[r] |= readMasks[r];
                        }
                    }
                }

                var curIn = neededIn[b.Id];
                for (var r = 0; r < 16; r++)
                {
                    if (curIn[r] != tempIn[r])
                    {
                        curIn[r] = tempIn[r];
                        changed = true;
                    }
                }
            }
        }

        return neededOut;
    }

    private static (
        Dictionary<BlockId, int[]> IncomingDefinedWidths,
        Dictionary<BlockId, int[]> IncomingMaxWidths,
        int[] MethodSeedWidths)
        ComputeCrossBlockGprWidthsAndSeeds(
            Arm64ControlFlowGraph graph,
            bool isWin64,
            Dictionary<BlockId, ulong[]> neededOutMasks)
    {
        var blockMap = graph.Blocks.ToDictionary(b => b.Id);
        var rpo = ComputeRpoAndReachable(graph, blockMap, out var reachable, out var preds);

        var inDefWidths = new Dictionary<BlockId, int[]>(graph.Blocks.Length);
        var inMaxWidths = new Dictionary<BlockId, int[]>(graph.Blocks.Length);
        var inAllDefined = new Dictionary<BlockId, bool[]>(graph.Blocks.Length);
        var outWidths = new Dictionary<BlockId, int[]>(graph.Blocks.Length);
        var outDefined = new Dictionary<BlockId, bool[]>(graph.Blocks.Length);
        var blockInitialReadWidths = new Dictionary<BlockId, int[]>(graph.Blocks.Length);

        foreach (var b in graph.Blocks)
        {
            inDefWidths[b.Id] = new int[16];
            inMaxWidths[b.Id] = new int[16];
            var initAllDef = new bool[16];
            var initOutDef = new bool[16];
            if (b.Id != graph.EntryBlock && reachable.Contains(b.Id) && preds[b.Id].Count > 0)
            {
                Array.Fill(initAllDef, true);
                Array.Fill(initOutDef, true);
                initAllDef[4] = false;
                initOutDef[4] = false;
            }

            inAllDefined[b.Id] = initAllDef;
            outWidths[b.Id] = new int[16];
            outDefined[b.Id] = initOutDef;

            var initReads = new int[16];
            ComputeInitialLiveInReadWidths(b.Instructions, isWin64, initReads);
            blockInitialReadWidths[b.Id] = initReads;
        }

        var methodSeedWidths = new int[16];
        var nextSeedWidths = new int[16];
        var tempInMax = new int[16];
        var tempInDef = new int[16];
        var tempInAllDef = new bool[16];
        var tempOutW = new int[16];
        var tempOutDef = new bool[16];
        var blockSeedW = new int[16];

        for (var seedIter = 0; seedIter < 8; seedIter++)
        {
            foreach (var b in graph.Blocks)
            {
                Array.Clear(inDefWidths[b.Id]);
                Array.Clear(inMaxWidths[b.Id]);
                Array.Clear(outWidths[b.Id]);
                var isOptimistic = b.Id != graph.EntryBlock && reachable.Contains(b.Id) && preds[b.Id].Count > 0;
                Array.Fill(inAllDefined[b.Id], isOptimistic);
                Array.Fill(outDefined[b.Id], isOptimistic);
                inAllDefined[b.Id][4] = false;
                outDefined[b.Id][4] = false;
            }

            var changed = true;
            while (changed)
            {
                changed = false;
                foreach (var b in rpo)
                {
                    Array.Clear(tempInMax);
                    Array.Clear(tempInDef);
                    var canBeAllDef = b.Id != graph.EntryBlock && reachable.Contains(b.Id) && preds[b.Id].Count > 0;
                    Array.Fill(tempInAllDef, canBeAllDef);
                    tempInAllDef[4] = false;

                    foreach (var pred in preds[b.Id])
                    {
                        var predOut = outWidths[pred];
                        var predDef = outDefined[pred];
                        for (var r = 0; r < 16; r++)
                        {
                            if (r == 4) continue;
                            if (!predDef[r])
                            {
                                tempInAllDef[r] = false;
                            }

                            if (predOut[r] > tempInMax[r])
                            {
                                tempInMax[r] = predOut[r];
                            }
                        }
                    }

                    for (var r = 0; r < 16; r++)
                    {
                        tempInDef[r] = tempInAllDef[r] ? tempInMax[r] : 0;
                    }

                    var curInDef = inDefWidths[b.Id];
                    var curInMax = inMaxWidths[b.Id];
                    var curInAllDef = inAllDefined[b.Id];
                    for (var r = 0; r < 16; r++)
                    {
                        if (curInDef[r] != tempInDef[r] || curInMax[r] != tempInMax[r] || curInAllDef[r] != tempInAllDef[r])
                        {
                            curInDef[r] = tempInDef[r];
                            curInMax[r] = tempInMax[r];
                            curInAllDef[r] = tempInAllDef[r];
                            changed = true;
                        }
                    }

                    SimulateBlockGprState(
                        b,
                        isWin64,
                        neededOutMasks.GetValueOrDefault(b.Id),
                        tempInAllDef,
                        tempInDef,
                        tempInMax,
                        blockInitialReadWidths[b.Id],
                        methodSeedWidths,
                        tempOutW,
                        tempOutDef,
                        blockSeedW);

                    var curOutW = outWidths[b.Id];
                    var curOutDef = outDefined[b.Id];
                    for (var r = 0; r < 16; r++)
                    {
                        if (curOutW[r] != tempOutW[r] || curOutDef[r] != tempOutDef[r])
                        {
                            curOutW[r] = tempOutW[r];
                            curOutDef[r] = tempOutDef[r];
                            changed = true;
                        }
                    }
                }
            }

            Array.Copy(methodSeedWidths, nextSeedWidths, 16);
            foreach (var b in graph.Blocks)
            {
                SimulateBlockGprState(
                    b,
                    isWin64,
                    neededOutMasks.GetValueOrDefault(b.Id),
                    inAllDefined[b.Id],
                    inDefWidths[b.Id],
                    inMaxWidths[b.Id],
                    blockInitialReadWidths[b.Id],
                    methodSeedWidths,
                    tempOutW,
                    tempOutDef,
                    blockSeedW);

                for (var r = 0; r < 16; r++)
                {
                    if (r != 4 && blockSeedW[r] > nextSeedWidths[r])
                    {
                        nextSeedWidths[r] = blockSeedW[r];
                    }
                }
            }

            var seedsChanged = false;
            for (var r = 0; r < 16; r++)
            {
                if (nextSeedWidths[r] != methodSeedWidths[r])
                {
                    methodSeedWidths[r] = nextSeedWidths[r];
                    seedsChanged = true;
                }
            }

            if (!seedsChanged)
            {
                break;
            }
        }

        return (inDefWidths, inMaxWidths, methodSeedWidths);
    }

    private static void SimulateBlockGprState(
        Arm64BasicBlock block,
        bool isWin64,
        ulong[]? blockNeededOut,
        bool[] inAllDefined,
        int[] inDefWidths,
        int[] inMaxWidths,
        int[] initReadWidths,
        int[] methodSeedWidths,
        int[] outWidths,
        bool[] outDefined,
        int[] blockSeedWidths)
    {
        Array.Copy(inMaxWidths, outWidths, 16);
        Array.Copy(inAllDefined, outDefined, 16);
        Array.Clear(blockSeedWidths);

        Span<bool> seeded = stackalloc bool[16];
        Span<int> curRegWidths = stackalloc int[16];
        Span<ulong> readMasks = stackalloc ulong[16];
        Span<int> readWidths = stackalloc int[16];
        Span<ulong> writeMasks = stackalloc ulong[16];
        Span<int> writeWidths = stackalloc int[16];
        Span<bool> writeHigh = stackalloc bool[16];
        Span<int> futureReadWidths = stackalloc int[16];

        var instructions = block.Instructions;
        for (var index = 0; index < instructions.Length; index++)
        {
            var ins = instructions[index];
            var flow = X64InstructionFlowClassifier.Instance.Classify(ins);
            var isTailCall = index == instructions.Length - 1
                && flow is MachineFlowKind.DirectBranch or MachineFlowKind.IndirectBranch
                && block.Successors.Any(edge => edge.Kind == Arm64ControlFlowEdgeKind.TailCall);
            if (flow is MachineFlowKind.DirectCall or MachineFlowKind.IndirectCall or MachineFlowKind.Return || isTailCall)
            {
                if (flow == MachineFlowKind.Return)
                {
                    // ReturnCandidateRegisters: rax (0), plus rdx (2) on SysV
                    if (!seeded[0]) blockSeedWidths[0] = Math.Max(blockSeedWidths[0], 64);
                    if (!isWin64 && !seeded[2]) blockSeedWidths[2] = Math.Max(blockSeedWidths[2], 64);
                }
                else
                {
                    // CallArgumentRegisters: Win64 = rcx(1), rdx(2), r8(8), r9(9); SysV = rdi(7), rsi(6), rdx(2), rcx(1), r8(8), r9(9)
                    ReadOnlySpan<int> argRegs = isWin64 ? [1, 2, 8, 9] : [7, 6, 2, 1, 8, 9];
                    foreach (var ar in argRegs)
                    {
                        if (!seeded[ar])
                        {
                            blockSeedWidths[ar] = Math.Max(blockSeedWidths[ar], 64);
                        }
                    }

                    if (flow == MachineFlowKind.IndirectCall || (isTailCall && flow == MachineFlowKind.IndirectBranch))
                    {
                        readMasks.Clear();
                        readWidths.Clear();
                        CollectReadGprs(ins, readMasks, readWidths);
                        for (var r = 0; r < 16; r++)
                        {
                            if (r == 4 || readMasks[r] == 0 || seeded[r]) continue;
                            seeded[r] = true;
                            var w = inAllDefined[r]
                                ? inDefWidths[r]
                                : Math.Max(readWidths[r], Math.Max(inMaxWidths[r], Math.Max(initReadWidths[r], methodSeedWidths[r])));
                            blockSeedWidths[r] = Math.Max(blockSeedWidths[r], w);
                            curRegWidths[r] = w;
                        }
                    }

                    if (flow is MachineFlowKind.DirectCall or MachineFlowKind.IndirectCall)
                    {
                        outDefined[0] = true;
                        outWidths[0] = 64;
                        seeded[0] = true;
                        curRegWidths[0] = 64;
                        if (!isWin64)
                        {
                            outDefined[2] = true;
                            outWidths[2] = 64;
                            seeded[2] = true;
                            curRegWidths[2] = 64;
                        }
                        else
                        {
                            outDefined[2] = false;
                            outWidths[2] = 64;
                            seeded[2] = true;
                            curRegWidths[2] = 64;
                        }

                        outDefined[1] = false; outWidths[1] = 64; seeded[1] = true; curRegWidths[1] = 64;
                        if (!isWin64)
                        {
                            outDefined[6] = false; outWidths[6] = 64; seeded[6] = true; curRegWidths[6] = 64;
                            outDefined[7] = false; outWidths[7] = 64; seeded[7] = true; curRegWidths[7] = 64;
                        }

                        outDefined[8] = false; outWidths[8] = 64; seeded[8] = true; curRegWidths[8] = 64;
                        outDefined[9] = false; outWidths[9] = 64; seeded[9] = true; curRegWidths[9] = 64;
                        outDefined[10] = false; outWidths[10] = 64; seeded[10] = true; curRegWidths[10] = 64;
                        outDefined[11] = false; outWidths[11] = 64; seeded[11] = true; curRegWidths[11] = 64;
                    }
                }

                continue;
            }

            readMasks.Clear();
            readWidths.Clear();
            CollectReadGprs(ins, readMasks, readWidths);
            for (var r = 0; r < 16; r++)
            {
                if (r == 4 || readMasks[r] == 0 || seeded[r])
                {
                    continue;
                }

                seeded[r] = true;
                var isHighRead = readMasks[r] == 0xFF00UL;
                if (inAllDefined[r])
                {
                    var w = inDefWidths[r];
                    blockSeedWidths[r] = Math.Max(blockSeedWidths[r], w);
                    curRegWidths[r] = w;
                }
                else
                {
                    var minW = isHighRead ? 16 : readWidths[r];
                    var w = Math.Max(minW, Math.Max(inMaxWidths[r], Math.Max(initReadWidths[r], methodSeedWidths[r])));
                    blockSeedWidths[r] = Math.Max(blockSeedWidths[r], w);
                    curRegWidths[r] = w;
                }
            }

            var mnem = ins.NormalizedMnemonic;
            if (mnem.StartsWith("lock ", StringComparison.Ordinal))
            {
                mnem = mnem[5..];
            }

            if (mnem is "idiv" or "div" && InferInstructionWidthBits(ins) == 8)
            {
                outDefined[0] = true;
                outWidths[0] = Math.Max(outWidths[0], 16);
                continue;
            }

            writeMasks.Clear();
            writeWidths.Clear();
            writeHigh.Clear();
            var hasNarrow = false;
            CollectWrittenGprs(ins, isWin64, writeMasks, writeWidths, writeHigh, ref hasNarrow);
            if (hasNarrow)
            {
                ComputeIntraBlockFutureReadWidthsSpan(instructions, index, isWin64, blockNeededOut, futureReadWidths);
            }
            else
            {
                futureReadWidths.Clear();
            }

            for (var r = 0; r < 16; r++)
            {
                if (r == 4 || writeMasks[r] == 0)
                {
                    continue;
                }

                var regW = writeWidths[r];
                var isHigh = writeHigh[r];
                if (writeMasks[r] == ulong.MaxValue)
                {
                    outDefined[r] = true;
                    outWidths[r] = regW;
                    seeded[r] = true;
                    curRegWidths[r] = regW;
                }
                else
                {
                    var curLive = seeded[r] ? curRegWidths[r] : 0;
                    var inDefW = inAllDefined[r] ? inDefWidths[r] : 0;
                    var futW = futureReadWidths[r];
                    var seedW = curLive == 0 && inDefW == 0 ? methodSeedWidths[r] : 0;
                    var baseW = curLive > 0
                        ? curLive
                        : Math.Max(inDefW, Math.Max(inMaxWidths[r], seedW));
                    var cappedFut = (curLive == 32 || (curLive == 0 && inDefW == 32)) && futW > 32 ? 32 : futW;
                    var wideW = isHigh
                        ? Math.Max(16, Math.Max(baseW, cappedFut))
                        : Math.Max(baseW, cappedFut);

                    if (isHigh || wideW > regW)
                    {
                        if (!seeded[r])
                        {
                            var createdSeed = (inDefW > 0 && inDefW < wideW) ? inDefW : wideW;
                            blockSeedWidths[r] = Math.Max(blockSeedWidths[r], createdSeed);
                        }

                        seeded[r] = true;
                        curRegWidths[r] = wideW;
                        outDefined[r] = true;
                        outWidths[r] = wideW;
                    }
                    else
                    {
                        seeded[r] = true;
                        curRegWidths[r] = regW;
                        outDefined[r] = true;
                        outWidths[r] = regW;
                    }
                }
            }
        }
    }

    private static void ComputeInitialLiveInReadWidths(
        ImmutableArray<DecodedInstruction> instructions,
        bool isWin64,
        int[] initialReadWidths)
    {
        Array.Clear(initialReadWidths);
        Span<ulong> killedMasks = stackalloc ulong[16];
        Span<ulong> readMasks = stackalloc ulong[16];
        Span<int> readWidths = stackalloc int[16];
        Span<ulong> writeMasks = stackalloc ulong[16];
        Span<int> writeWidths = stackalloc int[16];
        Span<bool> writeHigh = stackalloc bool[16];

        for (var i = 0; i < instructions.Length; i++)
        {
            var ins = instructions[i];
            readMasks.Clear();
            readWidths.Clear();
            CollectReadGprs(ins, readMasks, readWidths);

            for (var r = 0; r < 16; r++)
            {
                if (r == 4 || killedMasks[r] == ulong.MaxValue)
                {
                    continue;
                }

                if (readMasks[r] != 0 && (readMasks[r] & ~killedMasks[r]) != 0 && readWidths[r] > initialReadWidths[r])
                {
                    initialReadWidths[r] = readWidths[r];
                }
            }

            writeMasks.Clear();
            writeWidths.Clear();
            writeHigh.Clear();
            var unused = false;
            CollectWrittenGprs(ins, isWin64, writeMasks, writeWidths, writeHigh, ref unused);
            for (var r = 0; r < 16; r++)
            {
                if (r == 4 || killedMasks[r] == ulong.MaxValue || writeMasks[r] == 0)
                {
                    continue;
                }

                killedMasks[r] = writeMasks[r] == ulong.MaxValue
                    ? ulong.MaxValue
                    : killedMasks[r] | writeMasks[r];
            }
        }
    }

    private static void ComputeIntraBlockFutureReadWidths(
        ImmutableArray<DecodedInstruction> instructions,
        int index,
        bool isWin64,
        ulong[]? blockNeededOut,
        int[] futureReadWidths) =>
        ComputeIntraBlockFutureReadWidthsSpan(instructions, index, isWin64, blockNeededOut, futureReadWidths);

    private static void ComputeIntraBlockFutureReadWidthsSpan(
        ImmutableArray<DecodedInstruction> instructions,
        int index,
        bool isWin64,
        ulong[]? blockNeededOut,
        Span<int> futureReadWidths)
    {
        futureReadWidths.Clear();
        var current = instructions[index];
        Span<ulong> initialMasks = stackalloc ulong[16];
        Span<int> initialWidths = stackalloc int[16];
        Span<bool> initialHigh = stackalloc bool[16];
        var hasNarrowWrite = false;

        CollectWrittenGprs(current, isWin64, initialMasks, initialWidths, initialHigh, ref hasNarrowWrite);
        if (!hasNarrowWrite)
        {
            return;
        }

        Span<ulong> readMasks = stackalloc ulong[16];
        Span<int> readWidths = stackalloc int[16];
        Span<ulong> laterWriteMasks = stackalloc ulong[16];
        Span<int> laterWriteWidths = stackalloc int[16];
        Span<bool> laterWriteHigh = stackalloc bool[16];

        for (var r = 0; r < 16; r++)
        {
            if (r == 4 || initialMasks[r] is 0 or ulong.MaxValue)
            {
                continue;
            }

            var writtenMask = initialMasks[r];
            var killedLaterMask = 0UL;
            for (var j = index + 1; j < instructions.Length; j++)
            {
                var next = instructions[j];
                readMasks.Clear();
                readWidths.Clear();
                CollectReadGprs(next, readMasks, readWidths);
                if (readMasks[r] != 0 && (readMasks[r] & ~writtenMask) != 0 && readWidths[r] > futureReadWidths[r])
                {
                    futureReadWidths[r] = readWidths[r];
                }

                laterWriteMasks.Clear();
                laterWriteWidths.Clear();
                laterWriteHigh.Clear();
                var unused = false;
                CollectWrittenGprs(next, isWin64, laterWriteMasks, laterWriteWidths, laterWriteHigh, ref unused);
                if (laterWriteMasks[r] == ulong.MaxValue)
                {
                    killedLaterMask = ulong.MaxValue;
                    break;
                }

                writtenMask |= laterWriteMasks[r];
                killedLaterMask |= laterWriteMasks[r];
            }

            if (blockNeededOut is not null && killedLaterMask != ulong.MaxValue)
            {
                var liveAcrossExitMask = blockNeededOut[r] & ~killedLaterMask;
                var crossBlockW = MaskToWidth(liveAcrossExitMask);
                if (crossBlockW > futureReadWidths[r])
                {
                    futureReadWidths[r] = crossBlockW;
                }
            }
        }
    }

    private static void CollectWrittenGprs(
        DecodedInstruction ins,
        bool isWin64,
        Span<ulong> masks,
        Span<int> widths,
        Span<bool> isHighBytes,
        ref bool hasNarrowWrite)
    {
        var flow = X64InstructionFlowClassifier.Instance.Classify(ins);
        if (flow is MachineFlowKind.DirectCall or MachineFlowKind.IndirectCall)
        {
            masks[0] = ulong.MaxValue; widths[0] = 64;
            masks[1] = ulong.MaxValue; widths[1] = 64;
            masks[2] = ulong.MaxValue; widths[2] = 64;
            if (!isWin64)
            {
                masks[6] = ulong.MaxValue; widths[6] = 64;
                masks[7] = ulong.MaxValue; widths[7] = 64;
            }

            masks[8] = ulong.MaxValue; widths[8] = 64;
            masks[9] = ulong.MaxValue; widths[9] = 64;
            masks[10] = ulong.MaxValue; widths[10] = 64;
            masks[11] = ulong.MaxValue; widths[11] = 64;
            return;
        }

        if (flow != MachineFlowKind.Normal)
        {
            return;
        }

        var mnem = ins.NormalizedMnemonic;
        if (mnem.StartsWith("lock ", StringComparison.Ordinal))
        {
            mnem = mnem[5..];
        }

        static void RecordReg(Register reg, Span<ulong> dstMasks, Span<int> dstWidths, Span<bool> dstHigh, ref bool narrow)
        {
            if (reg.Class != RegisterClass.GeneralPurpose || reg.Index is < 0 or >= 16 or 4)
            {
                return;
            }

            var mask = WriteMaskForRegister(reg);
            dstMasks[reg.Index] |= mask;
            if (reg.Width > dstWidths[reg.Index])
            {
                dstWidths[reg.Index] = reg.Width;
            }

            if (reg is { ElementIndex: 1, ElementWidth: 8 })
            {
                dstHigh[reg.Index] = true;
            }

            if (mask != ulong.MaxValue)
            {
                narrow = true;
            }
        }

        switch (mnem)
        {
            case "leave":
                masks[5] = ulong.MaxValue;
                widths[5] = 64;
                return;
            case "cbw":
                masks[0] |= 0xFFFFUL;
                widths[0] = Math.Max(widths[0], 16);
                hasNarrowWrite = true;
                return;
            case "cwde":
                masks[0] = ulong.MaxValue;
                widths[0] = 32;
                return;
            case "cdqe":
                masks[0] = ulong.MaxValue;
                widths[0] = 64;
                return;
            case "cwd":
                masks[2] |= 0xFFFFUL;
                widths[2] = Math.Max(widths[2], 16);
                hasNarrowWrite = true;
                return;
            case "cdq":
                masks[2] = ulong.MaxValue;
                widths[2] = 32;
                return;
            case "cqo":
                masks[2] = ulong.MaxValue;
                widths[2] = 64;
                return;
            case "idiv" or "div":
            {
                var w = InferInstructionWidthBits(ins);
                if (w >= 32)
                {
                    masks[0] = ulong.MaxValue; widths[0] = w;
                    masks[2] = ulong.MaxValue; widths[2] = w;
                }
                else if (w == 16)
                {
                    masks[0] |= 0xFFFFUL; widths[0] = Math.Max(widths[0], 16);
                    masks[2] |= 0xFFFFUL; widths[2] = Math.Max(widths[2], 16);
                    hasNarrowWrite = true;
                }
                else if (w == 8)
                {
                    masks[0] |= 0xFFFFUL; widths[0] = Math.Max(widths[0], 16);
                    hasNarrowWrite = true;
                }

                return;
            }
            case "cmpxchg8b":
                masks[0] = ulong.MaxValue; widths[0] = 32;
                masks[2] = ulong.MaxValue; widths[2] = 32;
                return;
            case "cmpxchg16b":
                masks[0] = ulong.MaxValue; widths[0] = 64;
                masks[2] = ulong.MaxValue; widths[2] = 64;
                return;
            case "cmpxchg":
            {
                var w = InferInstructionWidthBits(ins);
                if (ins.Operands.Length > 0 && ins.Operands[0].Register is { } dstReg)
                {
                    RecordReg(dstReg, masks, widths, isHighBytes, ref hasNarrowWrite);
                }

                var accMask = w >= 32 ? ulong.MaxValue : (w == 16 ? 0xFFFFUL : 0xFFUL);
                masks[0] |= accMask;
                if (w > widths[0])
                {
                    widths[0] = w;
                }

                if (accMask != ulong.MaxValue)
                {
                    hasNarrowWrite = true;
                }

                return;
            }
            case "xadd" or "xchg":
                if (ins.Operands.Length > 0 && ins.Operands[0].Register is { } r0)
                {
                    RecordReg(r0, masks, widths, isHighBytes, ref hasNarrowWrite);
                }

                if (ins.Operands.Length > 1 && ins.Operands[1].Register is { } r1)
                {
                    RecordReg(r1, masks, widths, isHighBytes, ref hasNarrowWrite);
                }

                return;
        }

        if (!DoesNotWriteDstReg(mnem, ins)
            && ins.Operands.Length > 0
            && ins.Operands[0].Kind == OperandKind.Register
            && ins.Operands[0].Register is { } dst)
        {
            RecordReg(dst, masks, widths, isHighBytes, ref hasNarrowWrite);
        }
    }

    private static void CollectReadGprs(
        DecodedInstruction ins,
        Span<ulong> readMasks,
        Span<int> readWidths)
    {
        static void RecordRead(Register? reg, Span<ulong> dstMasks, Span<int> dstWidths)
        {
            if (reg is null || reg.Class != RegisterClass.GeneralPurpose || reg.Index is < 0 or >= 16 or 4)
            {
                return;
            }

            var (mask, width) = reg switch
            {
                { Width: 8, ElementIndex: 1, ElementWidth: 8 } => (0xFF00UL, 16),
                { Width: 8 } => (0xFFUL, 8),
                { Width: 16 } => (0xFFFFUL, 16),
                { Width: 32 } => (0xFFFF_FFFFUL, 32),
                _ => (ulong.MaxValue, 64)
            };
            dstMasks[reg.Index] |= mask;
            if (width > dstWidths[reg.Index])
            {
                dstWidths[reg.Index] = width;
            }
        }

        var flow = X64InstructionFlowClassifier.Instance.Classify(ins);
        if (flow is MachineFlowKind.IndirectBranch or MachineFlowKind.IndirectCall)
        {
            if (ins.Operands.Length > 0)
            {
                var op0 = ins.Operands[0];
                if (op0.Kind == OperandKind.Register)
                {
                    RecordRead(op0.Register, readMasks, readWidths);
                }
                else if (op0.Kind == OperandKind.Memory && op0.Memory is { } mem)
                {
                    RecordRead(mem.Base, readMasks, readWidths);
                    RecordRead(mem.Index, readMasks, readWidths);
                }
            }

            return;
        }

        if (flow != MachineFlowKind.Normal)
        {
            return;
        }

        var mnem = ins.NormalizedMnemonic;
        if (mnem.StartsWith("lock ", StringComparison.Ordinal))
        {
            mnem = mnem[5..];
        }

        switch (mnem)
        {
            case "leave":
                RecordRead(X64RegisterModel.Gpr64(5), readMasks, readWidths);
                return;
            case "cbw":
                RecordRead(X64RegisterModel.Gpr(0, 8, true), readMasks, readWidths);
                return;
            case "cwde" or "cwd":
                RecordRead(X64RegisterModel.Gpr(0, 16, true), readMasks, readWidths);
                return;
            case "cdqe" or "cdq":
                RecordRead(X64RegisterModel.Gpr32(0), readMasks, readWidths);
                return;
            case "cqo":
                RecordRead(X64RegisterModel.Gpr64(0), readMasks, readWidths);
                return;
            case "idiv" or "div":
            {
                var w = InferInstructionWidthBits(ins);
                if (w >= 16)
                {
                    RecordRead(X64RegisterModel.Gpr(0, w, true), readMasks, readWidths);
                    RecordRead(X64RegisterModel.Gpr(2, w, true), readMasks, readWidths);
                }
                else if (w == 8)
                {
                    RecordRead(X64RegisterModel.Gpr(0, 16, true), readMasks, readWidths);
                }

                break;
            }
            case "cmpxchg":
                RecordRead(X64RegisterModel.Gpr(0, InferInstructionWidthBits(ins), true), readMasks, readWidths);
                break;
            case "cmpxchg8b":
                RecordRead(X64RegisterModel.Gpr32(0), readMasks, readWidths);
                RecordRead(X64RegisterModel.Gpr32(2), readMasks, readWidths);
                RecordRead(X64RegisterModel.Gpr32(1), readMasks, readWidths);
                RecordRead(X64RegisterModel.Gpr32(3), readMasks, readWidths);
                break;
            case "cmpxchg16b":
                RecordRead(X64RegisterModel.Gpr64(0), readMasks, readWidths);
                RecordRead(X64RegisterModel.Gpr64(2), readMasks, readWidths);
                RecordRead(X64RegisterModel.Gpr64(1), readMasks, readWidths);
                RecordRead(X64RegisterModel.Gpr64(3), readMasks, readWidths);
                break;
        }

        if (IsSelfXorZeroIdiom(mnem, ins))
        {
            return;
        }

        var skipOp0Reg = IsPureWriteDst(mnem, ins);
        for (var i = 0; i < ins.Operands.Length; i++)
        {
            var op = ins.Operands[i];
            if (op.Kind == OperandKind.Memory && op.Memory is { } mem)
            {
                RecordRead(mem.Base, readMasks, readWidths);
                RecordRead(mem.Index, readMasks, readWidths);
            }
            else if (op.Kind == OperandKind.Register && !(i == 0 && skipOp0Reg))
            {
                RecordRead(op.Register, readMasks, readWidths);
            }
        }
    }

    private static ulong WriteMaskForRegister(Register reg) =>
        reg switch
        {
            { Width: >= 32 } => ulong.MaxValue,
            { Width: 16 } => 0xFFFFUL,
            { Width: 8, ElementIndex: 1, ElementWidth: 8 } => 0xFF00UL,
            _ => 0xFFUL
        };

    private static bool IsSelfXorZeroIdiom(string mnem, DecodedInstruction ins) =>
        mnem == "xor"
        && ins.Operands.Length >= 2
        && ins.Operands[0].Kind == OperandKind.Register
        && ins.Operands[1].Kind == OperandKind.Register
        && ins.Operands[0].Register is { } r0
        && ins.Operands[1].Register is { } r1
        && r0.Width >= 32
        && string.Equals(r0.CanonicalName, r1.CanonicalName, StringComparison.OrdinalIgnoreCase);

    private static bool IsPureWriteDst(string mnem, DecodedInstruction ins)
    {
        if (mnem is "mov" or "movabs" or "movzx" or "movsx" or "movsxd" or "lea" or "pop"
                or "movd" or "movq" or "cvtsi2ss" or "cvtsi2sd" or "vcvtsi2ss" or "vcvtsi2sd"
                or "cvtss2si" or "cvtsd2si" or "cvttss2si" or "cvttsd2si"
                or "vcvtss2si" or "vcvtsd2si" or "vcvttss2si" or "vcvttsd2si"
            || mnem.StartsWith("set", StringComparison.Ordinal))
        {
            return true;
        }

        if (mnem == "imul" && ins.Operands.Length >= 3)
        {
            return true;
        }

        return IsSelfXorZeroIdiom(mnem, ins);
    }

    private static bool DoesNotWriteDstReg(string mnem, DecodedInstruction ins) =>
        mnem is "cmp" or "test" or "ucomiss" or "ucomisd" or "comiss" or "comisd"
            or "vucomiss" or "vucomisd" or "vcomiss" or "vcomisd"
            or "push" or "ret" or "retf" or "iret" or "iretq"
            or "jmp" or "call" or "nop" or "pause" or "endbr64"
            or "lfence" or "mfence" or "sfence" or "ud2" or "int3" or "hlt" or "int"
            or "mul"
        || (mnem == "imul" && ins.Operands.Length == 1)
        || mnem.StartsWith('j')
        || mnem.StartsWith("loop", StringComparison.Ordinal);

    private static int InferInstructionWidthBits(DecodedInstruction ins)
    {
        if (ins.Operands.Length > 0 && ins.Operands[0].Kind == OperandKind.Register && ins.Operands[0].Register is { } r0)
        {
            return r0.Width;
        }

        if (ins.Operands.Length > 1 && ins.Operands[1].Kind == OperandKind.Register && ins.Operands[1].Register is { } r1)
        {
            return r1.Width;
        }

        if (ins.Facts is not null
            && ins.Facts.TryGetValue("mem-size", out var ms)
            && int.TryParse(ms, NumberStyles.Integer, CultureInfo.InvariantCulture, out var parsed)
            && parsed > 0)
        {
            return parsed * 8;
        }

        var text = ins.Operands.FirstOrDefault()?.Text ?? ins.OperandText ?? string.Empty;
        if (text.StartsWith("byte ptr", StringComparison.OrdinalIgnoreCase)) return 8;
        if (text.StartsWith("word ptr", StringComparison.OrdinalIgnoreCase)) return 16;
        if (text.StartsWith("dword ptr", StringComparison.OrdinalIgnoreCase)) return 32;
        return 64;
    }

    private static ControlFlowEdgeKind MapEdgeKind(Arm64ControlFlowEdge edge) =>
        edge.Kind switch
        {
            Arm64ControlFlowEdgeKind.FallThrough => ControlFlowEdgeKind.FallThrough,
            Arm64ControlFlowEdgeKind.True => ControlFlowEdgeKind.True,
            Arm64ControlFlowEdgeKind.False => ControlFlowEdgeKind.False,
            Arm64ControlFlowEdgeKind.Exception => ControlFlowEdgeKind.Exception,
            Arm64ControlFlowEdgeKind.IndirectBranch
                or Arm64ControlFlowEdgeKind.IndirectCall => ControlFlowEdgeKind.Indirect,
            Arm64ControlFlowEdgeKind.TailCall when edge.IsIndirect =>
                ControlFlowEdgeKind.Indirect,
            _ => ControlFlowEdgeKind.Direct
        };
}
