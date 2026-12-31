using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Disassembly;

public sealed partial class ControlFlowGraphBuilder
{
    /// <summary>
    /// 区分 <c>br &lt;reg&gt;</c> 的两种含义。jump table 的目标一定是"PC 相对表基址 + 变址"
    /// 算出来的，途中必然出现 <c>adr</c>/<c>adrp</c>；而委托、虚调用的尾调用目标是直接从内存
    /// 取出的函数指针。目标寄存器在本块内由一条纯 load 定义、且本块没有取过 PC 相对地址时，
    /// 判为尾调用——它是函数出口，不该留下一条指向未知块的间接边。
    ///
    /// 建图后再由 <see cref="ResolveSharedTailCalls"/> 处理尾合并的跨块定义。
    /// </summary>
    internal static bool BranchesThroughFunctionPointer(
        IReadOnlyList<DecodedInstruction> blockInstructions)
    {
        var branch = blockInstructions[^1];
        if (branch.Operands.Length == 0)
        {
            return false;
        }

        var register = branch.Operands[0].Text;
        if (string.IsNullOrEmpty(register))
        {
            return false;
        }

        for (var index = blockInstructions.Count - 2; index >= 0; index--)
        {
            var instruction = blockInstructions[index];
            if (IsPcRelativeAddress(instruction))
            {
                return false;
            }

            // 块里把返回地址 x30 从栈上装回来了：这是尾声，`br` 是尾调用（虚调用 / 委托的
            // 目标常在几条前驱路上各 ldr 一次再汇到尾声块，本块里看不到定义）。跳转表分发
            // 从不先拆栈帧。AAPCS64 的事实，与 Unity 版本无关。
            if (RestoresLinkRegister(instruction))
            {
                return true;
            }

            if (!DefinesRegister(instruction, register))
            {
                continue;
            }

            // 带索引寄存器的查表加载（ldr x8, [x20, x9, lsl #3]）属于循环外提基址的绝对指针跳转表，不是普通函数指针尾调用。
            if (instruction.Operands.Any(op => op.Memory is { Index: not null }))
            {
                return false;
            }

            return instruction.Mnemonic.StartsWith("ldr", StringComparison.OrdinalIgnoreCase)
                || instruction.Mnemonic.StartsWith("ldp", StringComparison.OrdinalIgnoreCase);
        }

        return false;
    }

    private static void ResolveSharedTailCalls(
        ImmutableArray<Arm64BasicBlock>.Builder blocks,
        BlockId entry,
        IReadOnlyDictionary<ulong, BlockId> addressToBlock,
        ImmutableArray<Binary.LsdaCallSite> regions,
        IInstructionFlowClassifier classifier)
    {
        ILookup<BlockId, Arm64ControlFlowEdge>? predecessors = null;
        for (var index = 0; index < blocks.Count; index++)
        {
            var block = blocks[index];
            if (block.Id == entry || block.Successors is not [{ Kind: Arm64ControlFlowEdgeKind.IndirectBranch, Target: null } edge]
                || block.Instructions[^1].Operands is not [{ Text: { } register }, ..])
            {
                continue;
            }

            predecessors ??= blocks.SelectMany(b => b.Successors).Where(e => e.Target.HasValue)
                .ToLookup(e => e.Target!.Value);
            if (!AllPathsLoadFunctionPointer(block.Id, register))
            {
                continue;
            }

            ImmutableArray<Arm64ControlFlowEdge> tail = [edge with { Kind = Arm64ControlFlowEdgeKind.TailCall }];
            blocks[index] = block with
            {
                Successors = tail.AddRange(ExceptionEdges(block.Id, block.Instructions, tail, regions, addressToBlock, classifier))
            };
        }

        bool AllPathsLoadFunctionPointer(BlockId exit, string register)
        {
            var visited = new HashSet<BlockId>();
            var pending = new Stack<BlockId>();
            pending.Push(exit);
            var found = false;
            while (pending.TryPop(out var id))
            {
                if (!visited.Add(id))
                {
                    continue;
                }

                var instructions = blocks[id.Id].Instructions;
                var defined = false;
                for (var i = instructions.Length - 1; i >= 0; i--)
                {
                    var instruction = instructions[i];
                    if (IsPcRelativeAddress(instruction)
                        || classifier.Classify(instruction) is MachineFlowKind.DirectCall or MachineFlowKind.IndirectCall)
                    {
                        return false;
                    }

                    if (!Arm64JumpTableResolver.WritesRegister(instruction, register))
                    {
                        continue;
                    }

                    // 写 wN 同样覆盖 xN，变址表项和被截短的值均不能证明是函数指针。
                    if (id == exit || instruction.NormalizedMnemonic is not ("ldr" or "ldp" or "ldur")
                        || !instruction.Operands.Any(o => o.Memory is { Base: not null, Index: null, WriteBack: false, PostIndexed: false })
                        || !instruction.Operands.Any(o => o.Text?.Equals(register, StringComparison.OrdinalIgnoreCase) == true))
                    {
                        return false;
                    }

                    defined = found = true;
                    break;
                }

                if (defined)
                {
                    continue;
                }

                if (id == entry || !predecessors!.Contains(id))
                {
                    return false;
                }

                foreach (var incoming in predecessors[id])
                {
                    if (incoming.Kind is not (Arm64ControlFlowEdgeKind.FallThrough or Arm64ControlFlowEdgeKind.DirectBranch
                        or Arm64ControlFlowEdgeKind.True or Arm64ControlFlowEdgeKind.False))
                    {
                        return false;
                    }

                    pending.Push(incoming.Source);
                }
            }

            return found;
        }
    }

    private static bool RestoresLinkRegister(DecodedInstruction instruction) =>
        (instruction.Mnemonic.StartsWith("ldr", StringComparison.OrdinalIgnoreCase)
            || instruction.Mnemonic.StartsWith("ldp", StringComparison.OrdinalIgnoreCase))
        && (DefinesRegister(instruction, "x30") || DefinesRegister(instruction, "lr"));

    private static bool IsPcRelativeAddress(DecodedInstruction instruction) =>
        instruction.Mnemonic.Equals("adr", StringComparison.OrdinalIgnoreCase)
        || instruction.Mnemonic.Equals("adrp", StringComparison.OrdinalIgnoreCase);

    /// <summary>
    /// 目的寄存器就是第一个操作数；<c>ldp</c> / <c>ldnp</c> 一次写两个，所以前两个都算。
    /// 存储、比较、测试、条件/无条件分支、返回、系统写与仅设标志指令不定义目的寄存器。
    /// </summary>
    private static bool DefinesRegister(DecodedInstruction instruction, string register)
    {
        var mnemonic = instruction.NormalizedMnemonic;
        if (mnemonic.StartsWith("st", StringComparison.Ordinal)
            || mnemonic is "cmp" or "cmn" or "tst" or "ccmp" or "ccmn" or "fcmp" or "fcmpe" or "fccmp" or "fccmpe"
            || mnemonic is "cbz" or "cbnz" or "tbz" or "tbnz"
            || mnemonic is "b" or "bl" or "br" or "blr" or "braa" or "brab" or "braaz" or "brabz" or "blraa" or "blrab" or "blraaz" or "blrabz"
            || mnemonic is "ret" or "retaa" or "retab" or "prfm" or "msr" or "dc" or "setf8" or "setf16" or "rmif"
            || mnemonic.StartsWith("b.", StringComparison.Ordinal)
            || mnemonic.StartsWith("bc.", StringComparison.Ordinal))
        {
            return false;
        }

        var written = mnemonic.StartsWith("ldp", StringComparison.Ordinal)
            || mnemonic is "ldnp" or "ldxp" or "ldaxp"
                ? 2
                : 1;
        for (var index = 0; index < written && index < instruction.Operands.Length; index++)
        {
            var operand = instruction.Operands[index];
            if (operand.Register is { } reg
                && (reg.Name.Equals(register, StringComparison.OrdinalIgnoreCase)
                    || reg.CanonicalName.Equals(register, StringComparison.OrdinalIgnoreCase)))
            {
                return true;
            }

            var text = operand.Text;
            if (text is not null
                && !text.StartsWith('[')
                && text.Equals(register, StringComparison.OrdinalIgnoreCase))
            {
                return true;
            }
        }

        return false;
    }

    private static ImmutableArray<Arm64ControlFlowEdge> BuildEdges(
        BlockId source,
        IReadOnlyList<DecodedInstruction> blockInstructions,
        IReadOnlyDictionary<ulong, BlockId> addressToBlock,
        MethodBoundary? currentMethod,
        IMethodBoundaryProvider? boundaryProvider,
        ControlFlowGraphOptions options,
        ImmutableArray<DecompilerDiagnostic>.Builder diagnostics)
    {
        var last = blockInstructions[^1];
        var edges = ImmutableArray.CreateBuilder<Arm64ControlFlowEdge>();
        var classifier = options.FlowClassifier ?? Arm64InstructionFlowClassifier.Instance;
        var kind = classifier.Classify(last);
        var target = classifier.GetTarget(last);
        var hasFallThrough = addressToBlock.TryGetValue(
            last.NextAddress,
            out var fallThroughBlock);

        switch (kind)
        {
            case MachineFlowKind.Conditional:
                var conditionalTail = ResolveBlock(target, addressToBlock) is null
                    && IsTailCall(target, addressToBlock, currentMethod, boundaryProvider, options);
                edges.Add(new Arm64ControlFlowEdge(
                    source,
                    conditionalTail ? null : ResolveBlock(target, addressToBlock),
                    conditionalTail
                        ? Arm64ControlFlowEdgeKind.TailCall
                        : Arm64ControlFlowEdgeKind.True,
                    target));
                edges.Add(new Arm64ControlFlowEdge(
                    source,
                    hasFallThrough ? fallThroughBlock : null,
                    Arm64ControlFlowEdgeKind.False,
                    last.NextAddress));
                WarnForMissingInternalTarget(
                    target, addressToBlock, currentMethod, diagnostics);
                break;

            case MachineFlowKind.DirectBranch:
                var tailCall = IsTailCall(
                    target,
                    addressToBlock,
                    currentMethod,
                    boundaryProvider,
                    options);
                edges.Add(new Arm64ControlFlowEdge(
                    source,
                    tailCall ? null : ResolveBlock(target, addressToBlock),
                    tailCall
                        ? Arm64ControlFlowEdgeKind.TailCall
                        : Arm64ControlFlowEdgeKind.DirectBranch,
                    target));
                WarnForMissingInternalTarget(
                    target, addressToBlock, currentMethod, diagnostics);
                break;

            case MachineFlowKind.IndirectBranch:
                edges.Add(new Arm64ControlFlowEdge(
                    source,
                    null,
                    options.TreatRegisterBranchesAsTailCalls
                        || classifier.IsIndirectTailCall(blockInstructions)
                        ? Arm64ControlFlowEdgeKind.TailCall
                        : Arm64ControlFlowEdgeKind.IndirectBranch,
                    IsIndirect: true));
                break;

            case MachineFlowKind.DirectCall:
                AddCallEdges(
                    edges,
                    source,
                    target,
                    false,
                    IsNoReturn(target, boundaryProvider, options),
                    hasFallThrough,
                    fallThroughBlock,
                    last.NextAddress,
                    addressToBlock);
                break;

            case MachineFlowKind.IndirectCall:
                AddCallEdges(
                    edges,
                    source,
                    null,
                    true,
                    false,
                    hasFallThrough,
                    fallThroughBlock,
                    last.NextAddress,
                    addressToBlock);
                break;

            case MachineFlowKind.Return:
                edges.Add(new Arm64ControlFlowEdge(
                    source,
                    null,
                    Arm64ControlFlowEdgeKind.Return));
                break;

            default:
                if (hasFallThrough)
                {
                    edges.Add(new Arm64ControlFlowEdge(
                        source,
                        fallThroughBlock,
                        Arm64ControlFlowEdgeKind.FallThrough,
                        last.NextAddress));
                }
                break;
        }

        return edges.ToImmutable();
    }

    private static void AddCallEdges(
        ImmutableArray<Arm64ControlFlowEdge>.Builder edges,
        BlockId source,
        ulong? target,
        bool indirect,
        bool noReturn,
        bool hasFallThrough,
        BlockId fallThroughBlock,
        ulong fallThroughAddress,
        IReadOnlyDictionary<ulong, BlockId> addressToBlock)
    {
        edges.Add(new Arm64ControlFlowEdge(
            source,
            ResolveBlock(target, addressToBlock),
            indirect
                ? Arm64ControlFlowEdgeKind.IndirectCall
                : Arm64ControlFlowEdgeKind.DirectCall,
            target,
            indirect,
            noReturn));
        if (!noReturn && hasFallThrough)
        {
            edges.Add(new Arm64ControlFlowEdge(
                source,
                fallThroughBlock,
                Arm64ControlFlowEdgeKind.FallThrough,
                fallThroughAddress));
        }
    }

    private static bool IsTailCall(
        ulong? target,
        IReadOnlyDictionary<ulong, BlockId> addressToBlock,
        MethodBoundary? currentMethod,
        IMethodBoundaryProvider? boundaryProvider,
        ControlFlowGraphOptions options)
    {
        if (target is null)
        {
            return false;
        }

        if (boundaryProvider is not null
            && boundaryProvider.TryGetMethod(target.Value, out var targetMethod)
            && targetMethod.StartAddress == target.Value
            && (currentMethod is null || targetMethod.StartAddress != currentMethod.StartAddress))
        {
            return true;
        }

        // 目标已经作为块纳入本次分析（外联指令岛就是这么并进来的）：控制流还在方法内部，
        // 不是尾调用。放在"目标是别的方法入口"之后判，避免误伤真正的尾调用。
        if (addressToBlock.ContainsKey(target.Value))
        {
            return false;
        }

        if (currentMethod is not null)
        {
            return !currentMethod.Contains(target.Value);
        }

        return options.TreatTargetsOutsideMethodAsTailCalls
            && !addressToBlock.ContainsKey(target.Value);
    }

    private static bool IsNoReturn(
        ulong? target,
        IMethodBoundaryProvider? boundaryProvider,
        ControlFlowGraphOptions options)
    {
        if (target is null)
        {
            return false;
        }

        if (options.NoReturnTargets.Contains(target.Value))
        {
            return true;
        }

        if ((options.Image ?? (options.JumpTables as ImageJumpTableResolver)?.Image) is { } image)
        {
            var canonical = Binary.VeneerResolver.ResolveTarget(image, target.Value);
            if (canonical != target.Value && options.NoReturnTargets.Contains(canonical))
            {
                return true;
            }

            if (canonical != target.Value
                && boundaryProvider is not null
                && boundaryProvider.TryGetMethod(canonical, out var peeledMethod)
                && peeledMethod.StartAddress == canonical
                && peeledMethod.IsNoReturn)
            {
                return true;
            }
        }

        return boundaryProvider is not null
            && boundaryProvider.TryGetMethod(target.Value, out var method)
            && method.StartAddress == target.Value
            && method.IsNoReturn;
    }

    private static BlockId? ResolveBlock(
        ulong? address,
        IReadOnlyDictionary<ulong, BlockId> addressToBlock) =>
        address is not null && addressToBlock.TryGetValue(address.Value, out var block)
            ? block
            : null;

    private static void WarnForMissingInternalTarget(
        ulong? target,
        IReadOnlyDictionary<ulong, BlockId> addressToBlock,
        MethodBoundary? currentMethod,
        ImmutableArray<DecompilerDiagnostic>.Builder diagnostics)
    {
        if (target is not null
            && currentMethod?.Contains(target.Value) == true
            && !addressToBlock.ContainsKey(target.Value))
        {
            diagnostics.Add(new DecompilerDiagnostic(
                "ARM64CFG003",
                DiagnosticSeverity.Warning,
                $"方法内目标 0x{target:X} 没有对应的已解码指令。",
                target));
        }
    }
}
