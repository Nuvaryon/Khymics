using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public static class SsaBuilder
{
    public static SsaBuildResult Build(MachineMethod method) =>
        Build(method, StackSlotAnalyzer.Analyze(method), calleeReads: null);

    public static SsaBuildResult Build(
        MachineMethod method,
        StackSlotAnalysisResult stackAnalysis) =>
        Build(method, stackAnalysis, calleeReads: null);

    public static SsaBuildResult Build(
        MachineMethod method,
        StackSlotAnalysisResult stackAnalysis,
        Func<ulong, string, bool>? calleeReads)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(stackAnalysis);
        var graph = ControlFlowGraph.FromMachine(method);
        var dominance = DominanceAnalysis.Compute(graph);
        var mem2Reg = Mem2RegPromoter.Plan(stackAnalysis);
        var plan = SsaConstructionPlanner.Build(method, mem2Reg);
        var definitions = CollectDefinitionBlocks(method, graph, plan, graph.Reachable, calleeReads);
        var phiPlacement = PlacePhis(definitions, dominance.DominanceFrontiers);
        return new SsaRenamer(method, graph, dominance, mem2Reg, plan, phiPlacement, definitions.Keys, stackAnalysis, calleeReads).Run();
    }

    /// <summary>Cytron 迭代支配边界放置；phi 自身会继续作为定义向外传播。</summary>
    public static ImmutableDictionary<string, ImmutableHashSet<BlockId>> PlacePhis(
        IReadOnlyDictionary<string, ImmutableHashSet<BlockId>> definitions,
        IReadOnlyDictionary<BlockId, ImmutableHashSet<BlockId>> frontiers)
    {
        var result = new Dictionary<string, ImmutableHashSet<BlockId>>(StringComparer.Ordinal);
        foreach (var (variable, blocks) in definitions)
        {
            var placed = new HashSet<BlockId>();
            var work = new Queue<BlockId>(blocks.OrderBy(block => block.Id));
            while (work.Count != 0)
            {
                var block = work.Dequeue();
                if (!frontiers.TryGetValue(block, out var boundaries))
                {
                    continue;
                }

                foreach (var boundary in boundaries.OrderBy(id => id.Id))
                {
                    if (!placed.Add(boundary))
                    {
                        continue;
                    }

                    if (!blocks.Contains(boundary))
                    {
                        work.Enqueue(boundary);
                    }
                }
            }

            if (placed.Count != 0)
            {
                result[variable] = placed.ToImmutableHashSet();
            }
        }

        return result.ToImmutableDictionary(StringComparer.Ordinal);
    }

    private static ImmutableDictionary<string, ImmutableHashSet<BlockId>> CollectDefinitionBlocks(
        MachineMethod method,
        ControlFlowGraph graph,
        IReadOnlyDictionary<BlockId, ImmutableArray<PlannedOperation>> plan,
        ImmutableHashSet<BlockId> reachable,
        Func<ulong, string, bool>? calleeReads)
    {
        var abi = TargetAbiDescriptor.For(method.Abi);
        // 只被 kill（调用破坏 caller-saved）、从未被真正写过的寄存器，每个版本都是未定义，
        // 为它建 φ 只会在汇合点生成成片的 `局部 = Unknown(...)`，不带任何信息。
        // 有过真实写入的变量则照常——它的 kill 也算一次改值，必须参与 φ 放置。
        var placedOperations = plan
            .Where(entry => reachable.Contains(entry.Key))
            .SelectMany(entry => entry.Value)
            .ToArray();
        var written = placedOperations
            .SelectMany(operation => operation.Definitions)
            .Where(definition => !definition.IsKill)
            .Select(definition => definition.Variable)
            .ToHashSet(StringComparer.Ordinal);
        // 例外：调用之后真有指令读它（不是下一次调用 / ret 按 ABI 抄下的整排寄存器快照）。编译器不会去读被破坏的寄存器，
        // 那是多寄存器返回值的后几路——HFA 的 v1–v3、两寄存器聚合的 x1；lifting 时不知道返回类型，只把 x0/v0 记成结果。
        // 不给它立 φ，clang 尾合并出的汇合块（几条臂各调一次返回 Color 的方法，再共用 `str s3, [x19, #0x60]`）读到的
        // 就是支配路径上过期的版本（`未绑定的 SSA live-in v3`），HFA lane 折叠认不出是哪次返回。
        var killed = placedOperations
            .SelectMany(operation => operation.Definitions)
            .Where(definition => definition.IsKill && !written.Contains(definition.Variable))
            .Select(definition => definition.Variable)
            .ToHashSet(StringComparer.Ordinal);
        var defsOrKillsByVar = new Dictionary<string, HashSet<BlockId>>(StringComparer.Ordinal);
        foreach (var (block, operations) in plan)
        {
            if (!reachable.Contains(block))
            {
                continue;
            }

            foreach (var definition in operations.SelectMany(operation => operation.Definitions))
            {
                if (!defsOrKillsByVar.TryGetValue(definition.Variable, out var defBlocks))
                {
                    defBlocks = [];
                    defsOrKillsByVar[definition.Variable] = defBlocks;
                }

                defBlocks.Add(block);
            }
        }

        static bool DefinedOnAllIncomingPaths(
            ControlFlowGraph cfg,
            Dictionary<string, HashSet<BlockId>> defBlocksByVar,
            BlockId joinBlock,
            string variable)
        {
            if (joinBlock == cfg.Entry
                || !cfg.Reachable.Contains(joinBlock)
                || !defBlocksByVar.TryGetValue(variable, out var defBlocks)
                || defBlocks.Count == 0)
            {
                return false;
            }

            var predecessors = cfg.PredecessorsOf(joinBlock)
                .Where(cfg.Reachable.Contains)
                .ToArray();
            if (predecessors.Length < 2)
            {
                return false;
            }

            var visited = new HashSet<BlockId>();
            var pending = new Stack<BlockId>();
            foreach (var pred in predecessors)
            {
                if (visited.Add(pred))
                {
                    pending.Push(pred);
                }
            }

            var sawDef = false;
            while (pending.TryPop(out var blockId))
            {
                if (defBlocks.Contains(blockId))
                {
                    sawDef = true;
                    continue;
                }

                if (blockId == joinBlock)
                {
                    continue;
                }

                var preds = cfg.PredecessorsOf(blockId)
                    .Where(cfg.Reachable.Contains)
                    .ToArray();
                if (blockId == cfg.Entry || preds.Length == 0)
                {
                    return false;
                }

                foreach (var pred in preds)
                {
                    if (visited.Add(pred))
                    {
                        pending.Push(pred);
                    }
                }
            }

            return sawDef;
        }

        foreach (var (block, operations) in plan)
        {
            if (!reachable.Contains(block))
            {
                continue;
            }

            foreach (var operation in operations)
            {
                if (operation.Opcode is not (MachineOpcode.Call or MachineOpcode.TailCall or MachineOpcode.Return or MachineOpcode.IndirectBranch))
                {
                    foreach (var use in operation.Uses)
                    {
                        if (killed.Contains(use.Variable))
                        {
                            written.Add(use.Variable);
                        }
                    }

                    continue;
                }

                ulong? directTarget = null;
                if (operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall
                    && calleeReads is not null
                    && operation.Source.Attributes.GetValueOrDefault("indirect") != "true"
                    && TryParseHexAddress(operation.Source.Attributes.GetValueOrDefault("target"), out var parsedTarget))
                {
                    directTarget = parsedTarget;
                }

                var targetInputIndex = operation.Source.Attributes.TryGetValue("target-input-index", out var targetInputText)
                    && int.TryParse(targetInputText, System.Globalization.NumberStyles.Integer, System.Globalization.CultureInfo.InvariantCulture, out var parsedTargetInputIndex)
                    ? parsedTargetInputIndex
                    : -1;

                for (var useIndex = 0; useIndex < operation.Uses.Length; useIndex++)
                {
                    var use = operation.Uses[useIndex];
                    if (!killed.Contains(use.Variable))
                    {
                        continue;
                    }

                    var isSpeculative = useIndex < 32
                        && (operation.Source.SpeculativeInputMask & (1u << useIndex)) != 0;
                    if (!isSpeculative || useIndex == targetInputIndex || operation.Opcode == MachineOpcode.IndirectBranch)
                    {
                        written.Add(use.Variable);
                        continue;
                    }

                    if (operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall)
                    {
                        if (directTarget is { } target)
                        {
                            var argName = abi.CanonicalArgumentRegister(use.Variable)
                                ?? (useIndex < abi.CallArgumentRegisters.Length
                                    ? abi.CallArgumentRegisters[useIndex]
                                    : null);
                            if (argName is not null && calleeReads!(target, argName))
                            {
                                written.Add(use.Variable);
                            }

                            continue;
                        }

                        if (abi.IsSecondaryReturnRegister(use.Variable)
                            && DefinedOnAllIncomingPaths(graph, defsOrKillsByVar, block, use.Variable))
                        {
                            written.Add(use.Variable);
                        }
                    }
                }
            }
        }

        var result = new Dictionary<string, HashSet<BlockId>>(StringComparer.Ordinal);
        foreach (var (block, operations) in plan)
        {
            if (!reachable.Contains(block))
            {
                continue;
            }

            foreach (var definition in operations.SelectMany(operation => operation.Definitions))
            {
                if (!written.Contains(definition.Variable))
                {
                    continue;
                }

                if (!result.TryGetValue(definition.Variable, out var blocks))
                {
                    blocks = [];
                    result[definition.Variable] = blocks;
                }

                blocks.Add(block);
            }
        }

        // 部分 callee-saved 向量寄存器（如 AAPCS64 v8–v15 低 64 位）的高位被非 empty-ret 调用破坏：
        // SsaRenameTraversal 会发出窄化 Subpiece，若上游写过更宽版本，调用块自身也是该寄存器的定义块。
        var partialRegs = abi.PartialCalleeSavedRegisters;
        var wideCalleeSavedVectors = partialRegs.IsDefaultOrEmpty
            ? []
            : method.Values.Values
                .Where(v => v.Register is { } regName
                    && partialRegs.Any(r =>
                        string.Equals(r.CanonicalName, regName, StringComparison.OrdinalIgnoreCase)
                        && v.Width > (r.PreservedWidthBits > 0 ? r.PreservedWidthBits : 64)))
                .Select(v => v.Register!)
                .Where(written.Contains)
                .ToHashSet(StringComparer.Ordinal);
        if (wideCalleeSavedVectors.Count > 0)
        {
            foreach (var (block, operations) in plan)
            {
                if (!reachable.Contains(block))
                {
                    continue;
                }

                var hasHigh64ClobberCall = operations.Any(op =>
                    op.Opcode == MachineOpcode.Call
                    && op.Source.Attributes.ContainsKey("clobbers-high64")
                    && !op.Source.Attributes.ContainsKey("empty-ret"));
                if (!hasHigh64ClobberCall)
                {
                    continue;
                }

                foreach (var variable in wideCalleeSavedVectors)
                {
                    if (!result.TryGetValue(variable, out var blocks))
                    {
                        blocks = [];
                        result[variable] = blocks;
                    }

                    blocks.Add(block);
                }
            }
        }

        // Itanium ABI 着陆点在 SsaRenameTraversal 入口重定义 x0/x1（异常指针与选择子）及 caller-saved 寄存器：
        // 必须同步登记进 Cytron 支配边界定义块集合，否则着陆点之后与正常路径汇合处会漏放 φ！
        if (Environment.GetEnvironmentVariable("IL2CPP_DISABLE_LANDING_PAD_REGS") != "1")
        {
            var landingPads = method.Blocks.Values
                .SelectMany(b => b.Successors)
                .Where(edge => edge.Kind == ControlFlowEdgeKind.Exception && edge.Target is { })
                .Select(edge => edge.Target!.Value)
                .Where(reachable.Contains)
                .ToHashSet();
            if (landingPads.Count > 0)
            {
                var personality = new HashSet<string>(abi.ExceptionPersonalityRegisters, StringComparer.OrdinalIgnoreCase);
                foreach (var pad in landingPads)
                {
                    foreach (var reg in abi.CallerSavedRegisters)
                    {
                        var variable = reg.CanonicalName;
                        if (!personality.Contains(variable) && !written.Contains(variable))
                        {
                            continue;
                        }

                        if (!result.TryGetValue(variable, out var blocks))
                        {
                            blocks = [];
                            result[variable] = blocks;
                        }

                        blocks.Add(pad);
                    }
                }
            }
        }

        return result.ToImmutableDictionary(
            pair => pair.Key,
            pair => pair.Value.ToImmutableHashSet(),
            StringComparer.Ordinal);
    }

    internal static bool TryParseHexAddress(string? text, out ulong address)
    {
        address = 0;
        if (string.IsNullOrWhiteSpace(text))
        {
            return false;
        }

        var trimmed = text.Trim();
        if (trimmed.StartsWith("0x", StringComparison.OrdinalIgnoreCase))
        {
            trimmed = trimmed[2..];
        }

        return ulong.TryParse(trimmed, System.Globalization.NumberStyles.HexNumber, System.Globalization.CultureInfo.InvariantCulture, out address);
    }
}
