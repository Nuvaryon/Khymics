using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Disassembly;

public sealed class Arm64Lifter : IArchitectureLifter
{
    private readonly ControlFlowGraphBuilder _graphBuilder;
    private readonly TargetAbi _defaultAbi;

    public Arm64Lifter(ControlFlowGraphBuilder? graphBuilder = null, TargetAbi? defaultAbi = null)
    {
        var effectiveDefault = defaultAbi ?? TargetAbi.Aapcs64;
        if (effectiveDefault.Architecture != TargetArchitecture.Arm64)
        {
            throw new ArgumentException($"Arm64Lifter 不支持架构 {effectiveDefault.Architecture}。", nameof(defaultAbi));
        }

        _graphBuilder = graphBuilder ?? new ControlFlowGraphBuilder();
        _defaultAbi = effectiveDefault;
    }

    public TargetArchitecture Architecture => TargetArchitecture.Arm64;

    MachineMethod IArchitectureLifter.Lift(
        MethodKey method,
        ulong entryAddress,
        InstructionDecodeResult decoded,
        MachineLiftOptions? options)
    {
        return Lift(method, entryAddress, decoded, options ?? new MachineLiftOptions());
    }

    MachineMethod IArchitectureLifter.Lift(
        MethodKey method,
        ulong entryAddress,
        IReadOnlyList<DecodedInstruction> instructions,
        MachineLiftOptions? options)
    {
        return Lift(method, entryAddress, instructions, options ?? new MachineLiftOptions());
    }

    public MachineMethod Lift(
        MethodKey method,
        ulong entryAddress,
        InstructionDecodeResult decoded,
        MachineLiftOptions options)
    {
        ArgumentNullException.ThrowIfNull(decoded);
        ArgumentNullException.ThrowIfNull(options);
        return Lift(
            method,
            entryAddress,
            decoded,
            options.Boundaries,
            options.GraphOptions,
            options.ReadInstruction,
            options.Unmerge,
            options.ClassifyEmptyRet,
            options.Abi);
    }

    public MachineMethod Lift(
        MethodKey method,
        ulong entryAddress,
        IReadOnlyList<DecodedInstruction> instructions,
        MachineLiftOptions options)
    {
        ArgumentNullException.ThrowIfNull(instructions);
        ArgumentNullException.ThrowIfNull(options);
        return Lift(
            method,
            entryAddress,
            instructions,
            options.Boundaries,
            options.GraphOptions,
            options.ReadInstruction,
            options.Unmerge,
            options.ClassifyEmptyRet,
            options.Abi);
    }

    public MachineMethod Lift(
        MethodKey method,
        ulong entryAddress,
        InstructionDecodeResult decoded,
        IMethodBoundaryProvider? boundaryProvider = null,
        ControlFlowGraphOptions? graphOptions = null,
        Func<ulong, uint?>? readInstruction = null,
        ImmutableArray<TailUnmergePlan> unmerge = default,
        Func<ulong, EmptyRetCallKind>? classifyEmptyRet = null,
        TargetAbi? abi = null)
    {
        ArgumentNullException.ThrowIfNull(decoded);
        var result = Lift(
            method,
            entryAddress,
            decoded.Instructions,
            boundaryProvider,
            graphOptions,
            readInstruction,
            unmerge,
            classifyEmptyRet,
            abi);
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
        IMethodBoundaryProvider? boundaryProvider = null,
        ControlFlowGraphOptions? graphOptions = null,
        Func<ulong, uint?>? readInstruction = null,
        ImmutableArray<TailUnmergePlan> unmerge = default,
        Func<ulong, EmptyRetCallKind>? classifyEmptyRet = null,
        TargetAbi? abi = null)
    {
        ArgumentNullException.ThrowIfNull(instructions);
        var effectiveAbi = abi ?? _defaultAbi;
        if (effectiveAbi.Architecture != TargetArchitecture.Arm64)
        {
            throw new ArgumentException($"Arm64Lifter 不支持架构 {effectiveAbi.Architecture}。", nameof(abi));
        }

        IReadOnlyList<DecodedInstruction> methodInstructions = instructions;
        if (boundaryProvider is not null
            && boundaryProvider.TryGetMethod(entryAddress, out var boundary))
        {
            methodInstructions = instructions
                .Where(instruction => boundary.Contains(instruction.Address) || InstructionSubstitutions.IsIslandAddress(instruction.Address))
                .ToArray();
        }

        var machine = new MachineMethod(method, entryAddress, effectiveAbi)
        {
            DecodedInstructionCount = methodInstructions.Sum(Operations)
        };
        if (methodInstructions.Count == 0)
        {
            machine.Diagnostics.Error(
                "ARM64LIFT002",
                "方法边界内没有可提升指令。",
                entryAddress);
            return machine;
        }

        var graph = _graphBuilder.Build(
            methodInstructions,
            entryAddress,
            boundaryProvider,
            graphOptions);
        if (DecidedBranches.Dead(graph) is { Count: > 0 } dead)
        {
            // 判定了的分支断掉的出路上、只经它才到得了的块：这一版里不执行，连指令拿掉再建一次图。
            methodInstructions = [.. methodInstructions.Where(instruction => !dead.Contains(instruction.Address))];
            machine.DecodedInstructionCount = methodInstructions.Sum(Operations);
            graph = _graphBuilder.Build(
                methodInstructions,
                entryAddress,
                boundaryProvider,
                graphOptions);
        }

        // 建图时可能并入指令岛和调用副本。只补计新增地址，原输入的漏记仍由末尾的校验发现。
        if ((graphOptions?.OutlinedThunks is not null || graphOptions?.CallClones is not null)
            && graph.Blocks.Sum(block => block.Instructions.Length) > methodInstructions.Count)
        {
            var known = methodInstructions.Select(instruction => instruction.Address).ToHashSet();
            foreach (var block in graph.Blocks)
            {
                foreach (var instruction in block.Instructions)
                {
                    if (known.Add(instruction.Address))
                    {
                        machine.DecodedInstructionCount += Operations(instruction);
                    }
                }
            }
        }

        // 被合并的尾巴按方案拆回各前驱（方案来自上一次提升建出的 SSA；指令数随拷贝增加，照实记账）。
        if (!unmerge.IsDefaultOrEmpty)
        {
            var before = graph.Blocks.Sum(block => block.Instructions.Sum(Operations));
            graph = TailUnmerging.Apply(graph, unmerge, graphOptions?.JumpTableRegistry);
            machine.DecodedInstructionCount += graph.Blocks.Sum(block => block.Instructions.Sum(Operations)) - before;
        }

        machine.EntryBlock = graph.EntryBlock;
        foreach (var diagnostic in graph.Diagnostics)
        {
            machine.Diagnostics.Add(diagnostic);
        }

        var context = new Arm64LiftContext(machine, readInstruction, classifyEmptyRet, graphOptions?.ReturnsVoid == true);
        foreach (var sourceBlock in graph.Blocks)
        {
            context.BeginBlock();
            var targetBlock = new MachineBasicBlock(sourceBlock.Id, sourceBlock.StartAddress);
            for (var index = 0; index < sourceBlock.Instructions.Length; index++)
            {
                ImmutableArray<Arm64ControlFlowEdge> outgoing =
                    index == sourceBlock.Instructions.Length - 1
                    ? sourceBlock.Successors
                    : [];
                var instruction = sourceBlock.Instructions[index];
                // 展开出来的前置指令：同一个地址上先执行，各出一条运算。
                if (!instruction.Prelude.IsDefaultOrEmpty)
                {
                    foreach (var before in instruction.Prelude)
                    {
                        context.CurrentAddress = instruction.Address;
                        var preOp = Tagged(
                            Arm64LiftSemantics.Lift(context, before with { Address = instruction.Address, Size = instruction.Size }, []),
                            before);
                        foreach (var microOp in context.DrainPreOperations())
                        {
                            targetBlock.Add(microOp);
                        }

                        targetBlock.Add(preOp);
                        foreach (var microOp in context.DrainPostOperations())
                        {
                            targetBlock.Add(microOp);
                        }
                    }
                }

                context.CurrentAddress = instruction.Address;
                var operation = Tagged(
                    Arm64LiftSemantics.Lift(
                        context,
                        instruction,
                        outgoing),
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
                if (operation.Opcode == MachineOpcode.Opaque)
                {
                    machine.Diagnostics.Warn(
                        "ARM64LIFT003",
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
                "ARM64LIFT001",
                $"解码 {machine.DecodedInstructionCount} 条，Machine IR 仅记账 {machine.AccountedInstructionCount} 条。",
                entryAddress);
        }

        return machine;
    }

    /// <summary>一条指令提升出几条运算：它自己一条，前置指令各一条。</summary>
    private static int Operations(DecodedInstruction instruction) =>
        1 + (instruction.Prelude.IsDefaultOrEmpty ? 0 : instruction.Prelude.Length);

    /// <summary>指令带着的、机器码里没有的事实（替换方案里的身份、托管调用目标）抄到运算的属性上。</summary>
    private static MachineOperation Tagged(MachineOperation operation, DecodedInstruction instruction)
    {
        if (instruction.Site == 0 && instruction.Facts is null)
        {
            return operation;
        }

        var attributes = operation.Attributes;
        if (instruction.Site != 0)
        {
            attributes = attributes.SetItem("site", instruction.Site.ToString(System.Globalization.CultureInfo.InvariantCulture));
        }

        if (instruction.Facts is { } facts)
        {
            attributes = attributes.SetItems(facts);
        }

        return operation with { Attributes = attributes };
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
