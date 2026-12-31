using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Disassembly;

public sealed class Arm32Lifter : IArchitectureLifter
{
    private const ulong SyntheticDiamondBase = 0x0000_0400_0000_0000UL;
    private readonly ControlFlowGraphBuilder _graphBuilder;
    private readonly TargetAbi _defaultAbi;

    public Arm32Lifter(ControlFlowGraphBuilder? graphBuilder = null, TargetAbi? defaultAbi = null)
    {
        var effectiveDefault = defaultAbi ?? TargetAbi.Aapcs32;
        if (effectiveDefault.Architecture != TargetArchitecture.Arm32)
        {
            throw new ArgumentException($"Arm32Lifter 不支持架构 {effectiveDefault.Architecture}。", nameof(defaultAbi));
        }

        _graphBuilder = graphBuilder ?? new ControlFlowGraphBuilder();
        _defaultAbi = effectiveDefault;
    }

    public TargetArchitecture Architecture => TargetArchitecture.Arm32;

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
        if (effectiveAbi.Architecture != TargetArchitecture.Arm32)
        {
            throw new ArgumentException($"Arm32Lifter 不支持架构 {effectiveAbi.Architecture}。", nameof(options));
        }

        var normEntry = entryAddress & ~1UL;
        IReadOnlyList<DecodedInstruction> methodInstructions = instructions;
        if (options.Boundaries is not null
            && options.Boundaries.TryGetMethod(normEntry, out var boundary))
        {
            methodInstructions = instructions
                .Where(instruction => boundary.Contains(instruction.Address) || InstructionSubstitutions.IsIslandAddress(instruction.Address))
                .ToArray();
        }

        var machine = new MachineMethod(method, normEntry, effectiveAbi)
        {
            DecodedInstructionCount = methodInstructions.Count
        };
        if (methodInstructions.Count == 0)
        {
            machine.Diagnostics.Error("ARM32LIFT002", "方法边界内没有可提升指令。", normEntry);
            return machine;
        }

        var expandedInstructions = ExpandConditionalInstructions(methodInstructions);
        var graphOptions = (options.GraphOptions ?? new ControlFlowGraphOptions()) with
        {
            FlowClassifier = Arm32InstructionFlowClassifier.Instance,
            FallbackDecoder = options.GraphOptions?.FallbackDecoder
                ?? new Arm32InstructionDecoder(Arm32DecodeMode.AutoFromAddressBit0, effectiveAbi.IsLittleEndian)
        };

        var graph = _graphBuilder.Build(expandedInstructions, normEntry, options.Boundaries, graphOptions);
        if (DecidedBranches.Dead(graph) is { Count: > 0 } dead)
        {
            var filtered = methodInstructions.Where(instruction => !dead.Contains(instruction.Address)).ToArray();
            machine.DecodedInstructionCount = filtered.Length;
            expandedInstructions = ExpandConditionalInstructions(filtered);
            graph = _graphBuilder.Build(expandedInstructions, normEntry, options.Boundaries, graphOptions);
        }

        if (!options.Unmerge.IsDefaultOrEmpty)
        {
            var before = graph.Blocks.Sum(block => block.Instructions.Count(i => !IsZeroSizeSynthetic(i)));
            graph = TailUnmerging.Apply(graph, options.Unmerge, graphOptions.JumpTableRegistry);
            machine.DecodedInstructionCount += graph.Blocks.Sum(block => block.Instructions.Count(i => !IsZeroSizeSynthetic(i))) - before;
        }

        machine.EntryBlock = graph.EntryBlock;
        foreach (var diagnostic in graph.Diagnostics)
        {
            machine.Diagnostics.Add(diagnostic);
        }

        var (vfpInS, vfpReadDMask) = ComputeCrossBlockVfpState(graph);
        var context = new Arm32LiftContext(machine, options.ReadInstruction, options.ClassifyEmptyRet, graphOptions.ReturnsVoid);
        foreach (var sourceBlock in graph.Blocks)
        {
            context.BeginBlock();
            if (vfpInS.TryGetValue(sourceBlock.Id, out var seedSMask) && seedSMask != 0)
            {
                context.SeedDirtySFromD(seedSMask);
            }

            var targetBlock = new MachineBasicBlock(sourceBlock.Id, sourceBlock.StartAddress);
            var hasTrailingControlFlow = sourceBlock.Instructions.Length > 0
                && Arm32InstructionFlowClassifier.Instance.Classify(sourceBlock.Instructions[^1])
                    is not (MachineFlowKind.Normal or MachineFlowKind.DirectCall or MachineFlowKind.IndirectCall);
            for (var index = 0; index < sourceBlock.Instructions.Length; index++)
            {
                ImmutableArray<Arm64ControlFlowEdge> outgoing =
                    index == sourceBlock.Instructions.Length - 1
                        ? sourceBlock.Successors
                        : [];
                var instruction = sourceBlock.Instructions[index];
                if (index == sourceBlock.Instructions.Length - 1 && hasTrailingControlFlow && vfpReadDMask != 0)
                {
                    foreach (var flushOp in context.FlushDirtyDFromS(
                                 vfpReadDMask,
                                 instruction.Address,
                                 Arm32LiftContext.EvidenceFor(instruction, "vfp-alias-flush")))
                    {
                        targetBlock.Add(flushOp);
                    }
                }

                context.CurrentAddress = instruction.Address;
                var operation = Tagged(
                    Arm32LiftSemantics.Lift(context, instruction, outgoing),
                    instruction);
                if (IsZeroSizeSynthetic(instruction))
                {
                    operation = operation with { InstructionSize = 0 };
                }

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
                        "ARM32LIFT003",
                        $"指令 {operation.Mnemonic} 已按不透明副作用保守提升。",
                        operation.Address);
                }
            }

            if (!hasTrailingControlFlow && vfpReadDMask != 0 && sourceBlock.Instructions.Length > 0)
            {
                var lastIns = sourceBlock.Instructions[^1];
                foreach (var flushOp in context.FlushDirtyDFromS(
                             vfpReadDMask,
                             lastIns.Address,
                             Arm32LiftContext.EvidenceFor(lastIns, "vfp-alias-flush")))
                {
                    targetBlock.Add(flushOp);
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
                "ARM32LIFT001",
                $"解码 {machine.DecodedInstructionCount} 条，Machine IR 仅记账 {machine.AccountedInstructionCount} 条。",
                normEntry);
        }

        return machine;
    }

    /// <summary>
    /// 将条件执行但不可内联为单条 <see cref="MachineOpcode.Select"/> 的指令
    /// （条件返回 <c>bxeq lr</c>/<c>popeq {..., pc}</c>、条件调用 <c>blne</c>、条件访存 <c>ldreq</c>/<c>strne</c>）
    /// 在建图前展开为标准双路分支钻石，确保下游 CFG 与 SSA 语义精确且保留 1:1 指令计数。
    /// </summary>
    private static IReadOnlyList<DecodedInstruction> ExpandConditionalInstructions(
        IReadOnlyList<DecodedInstruction> instructions)
    {
        List<DecodedInstruction>? expanded = null;
        var nextSynth = SyntheticDiamondBase;

        for (var i = 0; i < instructions.Count; i++)
        {
            var ins = instructions[i];
            if (!NeedsDiamondExpansion(ins, out var baseMnemonic, out var cond))
            {
                expanded?.Add(ins);
                continue;
            }

            if (expanded is null)
            {
                expanded = new List<DecodedInstruction>(instructions.Count + 8);
                for (var k = 0; k < i; k++)
                {
                    expanded.Add(instructions[k]);
                }
            }

            var condSuffix = Arm32RegisterModel.ConditionSuffix(cond);
            var synthAddr = nextSynth;
            nextSynth += 0x100UL;

            // Replace original conditional instruction with a conditional branch carrying the original instruction size
            // so NextAddress == ins.NextAddress (fallthrough edge) and AccountedInstructionCount stays exact.
            expanded.Add(new DecodedInstruction(
                ins.Id,
                ins.Address,
                ins.Size,
                ins.Bytes,
                $"b.{condSuffix}",
                [Operand.ImmediateValue((long)synthAddr, $"#0x{synthAddr:x}")],
                cond,
                BranchTarget: synthAddr,
                RawWord: ins.RawWord,
                OperandText: $"#0x{synthAddr:x}")
            {
                Facts = ImmutableDictionary<string, string>.Empty.Add("synthetic-conditional-guard", "true")
            });

            var uncondFacts = (ins.Facts ?? ImmutableDictionary<string, string>.Empty)
                .SetItem("synthetic-zero-size", "true");
            var uncondBody = ins with
            {
                Address = synthAddr,
                Size = 4,
                Mnemonic = baseMnemonic,
                Condition = ConditionCode.None,
                Facts = uncondFacts
            };
            expanded.Add(uncondBody);

            var bodyFlow = Arm32InstructionFlowClassifier.Instance.Classify(uncondBody);
            if (bodyFlow is not (MachineFlowKind.Return or MachineFlowKind.Trap or MachineFlowKind.DirectBranch or MachineFlowKind.IndirectBranch))
            {
                var joinAddr = ins.NextAddress;
                expanded.Add(new DecodedInstruction(
                    0,
                    synthAddr + 4UL,
                    4,
                    [],
                    "b",
                    [Operand.ImmediateValue((long)joinAddr, $"#0x{joinAddr:x}")],
                    ConditionCode.None,
                    BranchTarget: joinAddr,
                    OperandText: $"#0x{joinAddr:x}")
                {
                    Facts = ImmutableDictionary<string, string>.Empty.Add("synthetic-zero-size", "true")
                });
            }
        }

        return expanded ?? instructions;
    }

    private static bool NeedsDiamondExpansion(
        DecodedInstruction ins,
        out string baseMnemonic,
        out ConditionCode cond)
    {
        (baseMnemonic, var parsedCond) = Arm32InstructionFlowClassifier.SplitMnemonic(ins.NormalizedMnemonic);
        cond = ins.Condition != ConditionCode.None ? ins.Condition : parsedCond;
        if (cond is ConditionCode.None or ConditionCode.Al)
        {
            return false;
        }

        // Branch/cbz/cbnz are natively conditional branches
        if (baseMnemonic is "b" or "cbz" or "cbnz" or "it" or "itt" or "ite" or "ittt" or "itte" or "itet" or "itee"
            || baseMnemonic.StartsWith("it", StringComparison.Ordinal))
        {
            return false;
        }

        // Conditional calls, conditional returns/branches, conditional memory ops, conditional compares,
        // flag-setting `S`-suffix ops, and multi-output / pre-post-op instructions require CFG diamonds.
        if (baseMnemonic is "bl" or "blx" or "bx" or "tbb" or "tbh"
            or "push" or "pop" or "ldm" or "ldmia" or "ldmib" or "ldmda" or "ldmdb"
            or "stm" or "stmia" or "stmib" or "stmda" or "stmdb"
            or "vpush" or "vpop" or "vldmia" or "vldmdb" or "vstmia" or "vstmdb"
            or "ldr" or "ldrb" or "ldrh" or "ldrsb" or "ldrsh" or "ldrd" or "ldrex"
            or "str" or "strb" or "strh" or "strd" or "strex"
            or "vldr" or "vstr"
            or "cmp" or "cmn" or "tst" or "teq"
            or "umull" or "smull" or "mla" or "mls" or "vmrs" or "vmsr" or "svc" or "udf"
            || baseMnemonic.StartsWith("vcmp", StringComparison.Ordinal)
            || Arm32LiftSemantics.HasFlagSuffix(baseMnemonic)
            || (baseMnemonic == "vmov" && ins.Operands.Length >= 3))
        {
            return true;
        }

        // Any conditional instruction writing PC (`mov.eq pc, ...`)
        if (ins.Operands.Length > 0 && ins.Operands[0].Register?.Index == 15)
        {
            return true;
        }

        return false;
    }

    private static bool IsZeroSizeSynthetic(DecodedInstruction instruction) =>
        instruction.Facts?.GetValueOrDefault("synthetic-zero-size") == "true";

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

    private static (Dictionary<BlockId, uint> InSFromD, ushort ReadDMask) ComputeCrossBlockVfpState(
        Arm64ControlFlowGraph graph)
    {
        var inS = new Dictionary<BlockId, uint>(graph.Blocks.Length);
        var outS = new Dictionary<BlockId, uint>(graph.Blocks.Length);
        var genS = new Dictionary<BlockId, uint>(graph.Blocks.Length);
        var killS = new Dictionary<BlockId, uint>(graph.Blocks.Length);
        var preds = new Dictionary<BlockId, List<BlockId>>(graph.Blocks.Length);
        var blockMap = new Dictionary<BlockId, Arm64BasicBlock>(graph.Blocks.Length);

        ushort readDMask = 0;
        ushort writtenDMask = 0;
        uint readSMask = 0;

        foreach (var b in graph.Blocks)
        {
            blockMap[b.Id] = b;
            inS[b.Id] = 0;
            outS[b.Id] = 0;
            preds[b.Id] = [];
        }

        foreach (var b in graph.Blocks)
        {
            uint g = 0;
            uint k = 0;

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

            foreach (var ins in b.Instructions)
            {
                var (baseOp, _) = Arm32InstructionFlowClassifier.SplitMnemonic(ins.NormalizedMnemonic);
                var flow = Arm32InstructionFlowClassifier.Instance.Classify(ins);
                if (flow is MachineFlowKind.DirectCall or MachineFlowKind.IndirectCall)
                {
                    k |= 0xFFFCu;
                    g = (g & ~0xFFFFu) | 0x3u;
                    writtenDMask |= 1;
                    continue;
                }

                var isStoreOrCmp = baseOp is "vstr" or "vpush" || baseOp.StartsWith("vstm", StringComparison.Ordinal)
                    || baseOp.StartsWith("vcmp", StringComparison.Ordinal);
                var isRmw = baseOp.StartsWith("vmla", StringComparison.Ordinal)
                    || baseOp.StartsWith("vmls", StringComparison.Ordinal)
                    || baseOp.StartsWith("vnmla", StringComparison.Ordinal)
                    || baseOp.StartsWith("vnmls", StringComparison.Ordinal);
                var isThreeOpVmovToCore = baseOp == "vmov" && ins.Operands.Length >= 3
                    && ins.Operands[0].Register is { Class: RegisterClass.GeneralPurpose };

                for (var oi = 0; oi < ins.Operands.Length; oi++)
                {
                    var op = ins.Operands[oi];
                    if (op.Kind == OperandKind.RegisterList)
                    {
                        foreach (var reg in op.RegisterList)
                        {
                            if (reg.Class != RegisterClass.Vector)
                            {
                                continue;
                            }

                            if (reg.Width == 32 && reg.Index is >= 0 and < 32)
                            {
                                if (isStoreOrCmp)
                                {
                                    readSMask |= 1u << reg.Index;
                                }

                                k |= 1u << reg.Index;
                                g &= ~(1u << reg.Index);
                            }
                            else if (reg.Width == 64 && reg.Index is >= 0 and < 16)
                            {
                                if (isStoreOrCmp)
                                {
                                    readDMask |= (ushort)(1 << reg.Index);
                                }
                                else
                                {
                                    writtenDMask |= (ushort)(1 << reg.Index);
                                    g |= 3u << (2 * reg.Index);
                                    k &= ~(3u << (2 * reg.Index));
                                }
                            }
                        }

                        continue;
                    }

                    if (op.Register is not { Class: RegisterClass.Vector } vreg)
                    {
                        continue;
                    }

                    var isRead = oi > 0 || isStoreOrCmp || isRmw || isThreeOpVmovToCore;
                    var isWrite = oi == 0 && !isStoreOrCmp && !isThreeOpVmovToCore;

                    if (vreg.Width == 32 && vreg.Index is >= 0 and < 32)
                    {
                        if (isRead)
                        {
                            readSMask |= 1u << vreg.Index;
                        }

                        k |= 1u << vreg.Index;
                        g &= ~(1u << vreg.Index);
                    }
                    else if (vreg.Width == 64 && vreg.Index is >= 0 and < 16)
                    {
                        if (isRead)
                        {
                            readDMask |= (ushort)(1 << vreg.Index);
                        }

                        if (isWrite)
                        {
                            writtenDMask |= (ushort)(1 << vreg.Index);
                            g |= 3u << (2 * vreg.Index);
                            k &= ~(3u << (2 * vreg.Index));
                        }
                    }
                }
            }

            genS[b.Id] = g;
            killS[b.Id] = k;
        }

        for (var dIdx = 0; dIdx < 16; dIdx++)
        {
            if ((writtenDMask & (1 << dIdx)) != 0 && (readSMask & (3u << (2 * dIdx))) != 0)
            {
                readDMask |= (ushort)(1 << dIdx);
            }
        }

        // Compute RPO order from EntryBlock for fast convergence
        var rpo = new List<Arm64BasicBlock>(graph.Blocks.Length);
        var visited = new HashSet<BlockId>();
        var stack = new Stack<(BlockId Id, int EdgeIdx)>();
        if (blockMap.ContainsKey(graph.EntryBlock))
        {
            visited.Add(graph.EntryBlock);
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
                        && visited.Add(tgt))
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
            if (visited.Add(b.Id))
            {
                rpo.Add(b);
            }
        }

        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var b in rpo)
            {
                uint inMask = 0;
                foreach (var pred in preds[b.Id])
                {
                    inMask |= outS[pred];
                }

                if (inMask != inS[b.Id])
                {
                    inS[b.Id] = inMask;
                    changed = true;
                }

                var newOut = (inMask & ~killS[b.Id]) | genS[b.Id];
                if (newOut != outS[b.Id])
                {
                    outS[b.Id] = newOut;
                    changed = true;
                }
            }
        }

        return (inS, readDMask);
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
