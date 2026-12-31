using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Disassembly;

public sealed partial class ControlFlowGraphBuilder
{
    public Arm64ControlFlowGraph Build(
        ReadOnlySpan<byte> code,
        ulong entryAddress,
        IMethodBoundaryProvider? boundaryProvider = null,
        ControlFlowGraphOptions? options = null)
    {
        var decoder = options?.FallbackDecoder ?? new RawArm64Decoder();
        var decoded = decoder.Decode(code, entryAddress);
        var graph = Build(
            decoded.Instructions,
            entryAddress,
            boundaryProvider,
            options);
        var decoderDiagnostics = decoded.Diagnostics.Select(item =>
            new DecompilerDiagnostic(
                item.Code,
                item.Severity switch
                {
                    DecoderDiagnosticSeverity.Info => DiagnosticSeverity.Info,
                    DecoderDiagnosticSeverity.Warning => DiagnosticSeverity.Warning,
                    _ => DiagnosticSeverity.Error
                },
                item.Message,
                item.Address));
        return graph with
        {
            Diagnostics = decoderDiagnostics.Concat(graph.Diagnostics).ToImmutableArray()
        };
    }

    public Arm64ControlFlowGraph Build(
        IReadOnlyList<DecodedInstruction> instructions,
        ulong? entryAddress = null,
        IMethodBoundaryProvider? boundaryProvider = null,
        ControlFlowGraphOptions? options = null)
    {
        ArgumentNullException.ThrowIfNull(instructions);
        options ??= new ControlFlowGraphOptions();
        var diagnostics = ImmutableArray.CreateBuilder<DecompilerDiagnostic>();
        if (instructions.Count == 0)
        {
            diagnostics.Add(new DecompilerDiagnostic(
                "ARM64CFG001",
                DiagnosticSeverity.Error,
                "无法为零条指令构建控制流图。"));
            return new Arm64ControlFlowGraph(new BlockId(0), [], diagnostics.ToImmutable());
        }

        var ordered = instructions.OrderBy(item => item.Address).ToArray();
        if (!ValidateInstructionRanges(ordered, diagnostics))
        {
            return new Arm64ControlFlowGraph(new BlockId(0), [], diagnostics.ToImmutable());
        }

        var entry = entryAddress ?? ordered[0].Address;
        if (!ordered.Any(item => item.Address == entry))
        {
            diagnostics.Add(new DecompilerDiagnostic(
                "ARM64CFG002",
                DiagnosticSeverity.Warning,
                $"入口 0x{entry:X} 不在指令首地址上，改用 0x{ordered[0].Address:X}。",
                entry));
            entry = ordered[0].Address;
        }

        MethodBoundary? currentMethod = null;
        if (boundaryProvider is not null
            && boundaryProvider.TryGetMethod(entry, out var foundMethod))
        {
            currentMethod = foundMethod;
        }

        ordered = SanitizeOutOfSegmentBranchTargets(ordered, options);
        ordered = SpliceOutlinedThunks(ordered, currentMethod, options, diagnostics);
        ordered = SpliceCallClones(ordered, entry, options, diagnostics);
        var classifier = options.FlowClassifier ?? Arm64InstructionFlowClassifier.Instance;
        var jumpTables = ResolveJumpTables(ordered, entry, currentMethod, options, classifier);
        var byAddress = ordered.ToDictionary(item => item.Address);
        var starts = FindBlockStarts(ordered, byAddress, classifier);

        starts.Add(entry);

        // 跳转表的 case 目标只能从表里得知，没有任何指令直接分支到它们。不立为块首、
        // 不建边，这些块就从入口不可达：SSA 不会给它们造 φ，块里读到的寄存器会落到
        // 函数入口的 live-in（隐藏 MethodInfo* 首当其冲），实参、条件全是错的。
        foreach (var table in jumpTables.Values)
        {
            foreach (var (_, address) in table.Cases)
            {
                if (byAddress.ContainsKey(address))
                {
                    starts.Add(address);
                }
            }
        }

        // 落地点只能靠 LSDA 得知：没有任何指令分支到它，不显式立为块首就会被并进
        // 前一个块，异常边也就无处可指。优先读取未合并的原始调用点表，按真实指令流避开 nounwind 调用/外部尾调用与落地点体块再合并。
        var regions = ImmutableArray<LsdaCallSite>.Empty;
        if (options.ExceptionRegions?.TryGetRawRegions(entry, out var rawFound) == true)
        {
            var rawProtected = rawFound
                .Where(site => site.LandingPad != 0 && byAddress.ContainsKey(site.LandingPad))
                .ToImmutableArray();
            var forbiddenGaps = new HashSet<ulong>();
            foreach (var instruction in ordered)
            {
                var flow = classifier.Classify(instruction);
                var target = classifier.GetTarget(instruction);
                var isCallLike = flow is MachineFlowKind.DirectCall or MachineFlowKind.IndirectCall
                    || (flow is MachineFlowKind.DirectBranch or MachineFlowKind.Conditional
                        && IsPotentialExternalTailCall(target, byAddress, currentMethod, boundaryProvider, options));
                if (isCallLike && !rawProtected.Any(site => site.Covers(instruction.Address)))
                {
                    forbiddenGaps.Add(instruction.Address);
                }
            }

            // 沿着仅从落地点入口出发的直线/分支路径标记落地点非入口体指令，禁止合并跨过落地点体。
            var lpEntries = rawProtected.Select(site => site.LandingPad).ToHashSet();
            var normalReach = CollectNormalReachableAddresses(ordered, byAddress, entry, lpEntries, jumpTables, classifier);
            foreach (var lp in lpEntries)
            {
                MarkLandingPadBodyAddresses(ordered, byAddress, lp, normalReach, forbiddenGaps, jumpTables, classifier);
            }

            regions = EhFrameExceptionRegionProvider.Coalesce(rawFound, forbiddenGaps)
                .Where(site => byAddress.ContainsKey(site.LandingPad))
                .ToImmutableArray();
            foreach (var site in regions)
            {
                starts.Add(site.LandingPad);

                // 再把受保护区间的首尾也立为块首。LSDA 的调用点区间互不重叠，这样切开后
                // 每个块至多落在一个区间内，一个块就只对应一个落地点——try/catch 才写得出来。
                if (byAddress.ContainsKey(site.Start))
                {
                    starts.Add(site.Start);
                }

                if (byAddress.ContainsKey(site.End))
                {
                    starts.Add(site.End);
                }
            }
        }

        var mutableBlocks = Partition(ordered, starts);
        var addressToBlock = new Dictionary<ulong, BlockId>();
        for (var index = 0; index < mutableBlocks.Count; index++)
        {
            foreach (var instruction in mutableBlocks[index])
            {
                addressToBlock[instruction.Address] = new BlockId(index);
            }
        }

        var result = ImmutableArray.CreateBuilder<Arm64BasicBlock>(mutableBlocks.Count);
        for (var index = 0; index < mutableBlocks.Count; index++)
        {
            var blockId = new BlockId(index);
            var blockInstructions = mutableBlocks[index];
            var edges = BuildEdges(
                blockId,
                blockInstructions,
                addressToBlock,
                currentMethod,
                boundaryProvider,
                options,
                diagnostics);
            RegisterJumpTable(
                blockInstructions[^1],
                jumpTables,
                addressToBlock,
                options,
                diagnostics);
            var caseEdges = JumpTableEdges(
                blockId,
                blockInstructions[^1],
                jumpTables,
                addressToBlock,
                mutableBlocks,
                options);
            if (!caseEdges.IsEmpty)
            {
                // 表解出来了，br 的去向就是这几个 case。原来那条"目标未解析"的空边——无论被误标成 IndirectBranch 还是
                // 因表基址外提被 BranchesThroughFunctionPointer 误判成 TailCall——都必须一并清除，否则 CreateBranch
                // 会把整条 switch 错抬成 MachineOpcode.TailCall。
                edges = edges
                    .RemoveAll(edge =>
                        edge.Target is null
                        && edge.Kind is Arm64ControlFlowEdgeKind.IndirectBranch or Arm64ControlFlowEdgeKind.TailCall);
            }

            result.Add(new Arm64BasicBlock(
                blockId,
                blockInstructions[0].Address,
                blockInstructions.ToImmutableArray(),
                edges
                    .AddRange(caseEdges)
                    .AddRange(ExceptionEdges(
                        blockId,
                        blockInstructions,
                        edges,
                        regions,
                        addressToBlock,
                        classifier))));
        }

        if (classifier is Arm64InstructionFlowClassifier)
        {
            ResolveSharedTailCalls(result, addressToBlock[entry], addressToBlock, regions, classifier);
        }

        return new Arm64ControlFlowGraph(
            addressToBlock[entry],
            result.ToImmutable(),
            diagnostics.ToImmutable());
    }

    /// <summary>
    /// <c>br</c> 到各 case 目标的边。
    ///
    /// 表已经整张从镜像读出并自证过（每个目标都落在本方法体内），所以这些边和
    /// <c>b.cond</c> 的边一样是事实。建了边这些块才可达，SSA 才会在汇合处造 φ；
    /// 否则块里读到的寄存器是函数入口的 live-in——<c>Haptic</c> 里就表现为
    /// 隐藏的 <c>MethodInfo*</c> 被当成用户实参传进 <c>AndroidVibrate</c>。
    ///
    /// 结构化层由 <c>JumpTableSwitchProvider</c> 把同一张表还原成 switch，
    /// 两端认的是同一份事实。
    /// </summary>
    private static DecodedInstruction[] SanitizeOutOfSegmentBranchTargets(
        DecodedInstruction[] ordered,
        ControlFlowGraphOptions options)
    {
        var image = options.Image ?? (options.JumpTables as ImageJumpTableResolver)?.Image;
        DecodedInstruction[]? sanitized = null;
        for (var i = 0; i < ordered.Length; i++)
        {
            var insn = ordered[i];
            if (insn.BranchTarget is not { } branchTarget)
            {
                continue;
            }

            // Reject wrapped negative 64-bit offsets from user-space PCs (e.g. 0xFFFFFFFFFA870B7C from inline data words)
            // and targets lying outside all executable segments when the backing binary image is available.
            var underflowed = insn.Address < 0x0001_0000_0000_0000UL && branchTarget >= 0xFFFF_0000_0000_0000UL;
            var outOfExecSegment = image is not null && !VeneerResolver.IsValidExecutableTarget(image, branchTarget);
            if (!underflowed && !outOfExecSegment)
            {
                continue;
            }

            sanitized ??= [.. ordered];
            var rawVal = insn.RawWord ?? 0u;
            sanitized[i] = DecodedInstruction.Create(
                insn.Address,
                insn.Size,
                ".word",
                [Operand.ImmediateValue(rawVal, $"0x{rawVal:X8}")],
                insn.Bytes,
                rawWord: insn.RawWord);
        }

        return sanitized ?? ordered;
    }

    private static ImmutableArray<Arm64ControlFlowEdge> JumpTableEdges(
        BlockId blockId,
        DecodedInstruction last,
        IReadOnlyDictionary<ulong, DecodedJumpTable> jumpTables,
        IReadOnlyDictionary<ulong, BlockId> addressToBlock,
        List<List<DecodedInstruction>> mutableBlocks,
        ControlFlowGraphOptions options)
    {
        if (jumpTables.TryGetValue(last.Address, out var table))
        {
            var seen = new HashSet<ulong>();
            var edges = ImmutableArray.CreateBuilder<Arm64ControlFlowEdge>();
            foreach (var (_, address) in table.Cases)
            {
                // 同一个目标出现在多个 case 上很常见（几个分支共用一段），
                // 边只连一次；重复的边会让后支配与 φ 都算错。
                if (!seen.Add(address) || !addressToBlock.TryGetValue(address, out var target))
                {
                    continue;
                }

                edges.Add(new Arm64ControlFlowEdge(
                    blockId,
                    target,
                    Arm64ControlFlowEdgeKind.IndirectBranch,
                    address));
            }

            return edges.ToImmutable();
        }

        // Fallback: if JumpTableRegistry already holds a pre-registered table for this branch instruction,
        // wire its target blocks into the CFG so Machine SSA constructs predecessor φ-nodes for all switch cases.
        if (options.JumpTableRegistry?.TryGet(last.Address, out var preRegistered) == true)
        {
            var seenBlocks = new HashSet<BlockId>();
            var edges = ImmutableArray.CreateBuilder<Arm64ControlFlowEdge>();
            foreach (var (_, targetBlock) in preRegistered.Cases)
            {
                if (targetBlock.Id < 0
                    || targetBlock.Id >= mutableBlocks.Count
                    || !seenBlocks.Add(targetBlock))
                {
                    continue;
                }

                var targetAddr = mutableBlocks[targetBlock.Id][0].Address;
                edges.Add(new Arm64ControlFlowEdge(
                    blockId,
                    targetBlock,
                    Arm64ControlFlowEdgeKind.IndirectBranch,
                    targetAddr));
            }

            return edges.ToImmutable();
        }

        return [];
    }

    /// <summary>
    /// 登记已解出的跳转表，供结构化层把 <c>br</c> 还原成 switch。
    /// </summary>
    private static void RegisterJumpTable(
        DecodedInstruction last,
        IReadOnlyDictionary<ulong, DecodedJumpTable> jumpTables,
        IReadOnlyDictionary<ulong, BlockId> addressToBlock,
        ControlFlowGraphOptions options,
        ImmutableArray<DecompilerDiagnostic>.Builder diagnostics)
    {
        if (options.JumpTableRegistry is null
            || !jumpTables.TryGetValue(last.Address, out var table))
        {
            return;
        }

        var cases = ImmutableArray.CreateBuilder<(long Case, BlockId Target)>();
        foreach (var (value, address) in table.Cases)
        {
            if (!addressToBlock.TryGetValue(address, out var target))
            {
                return;
            }

            cases.Add((value, target));
        }

        options.JumpTableRegistry.Add(new ResolvedJumpTable(
            table.BranchAddress,
            table.TableAddress,
            cases.ToImmutable(),
            cases[0].Target) { BoundedIndexLoad = table.BoundedIndexLoad });
        diagnostics.Add(new DecompilerDiagnostic(
            "ARM64CFG_JUMPTABLE",
            DiagnosticSeverity.Info,
            $"0x{last.Address:X} 的跳转表已从 0x{table.TableAddress:X} 解出 "
            + $"{cases.Count} 个 case，待结构化层还原为 switch。",
            last.Address));
    }

    /// <summary>
    /// 在分块之前把每条 <c>br</c> 所属的直线指令段拿去试解跳转表。块还没切开，所以用
    /// "上一条控制转移之后到该 br 为止"这段指令代替块——两者范围一致。
    /// </summary>
    private static Dictionary<ulong, DecodedJumpTable> ResolveJumpTables(
        DecodedInstruction[] ordered,
        ulong entry,
        MethodBoundary? currentMethod,
        ControlFlowGraphOptions options,
        IInstructionFlowClassifier classifier)
    {
        var result = new Dictionary<ulong, DecodedJumpTable>();
        if (options.JumpTables is not { } resolver)
        {
            return result;
        }

        var targetMethod = currentMethod;
        HashSet<ulong>? validAddresses = null;
        if (targetMethod is null)
        {
            var local = ordered
                .Where(ins => !InstructionSubstitutions.IsIslandAddress(ins.Address) && ins.Address < (1UL << 45))
                .ToArray();
            if (local.Length == 0)
            {
                return result;
            }

            targetMethod = new MethodBoundary(local[0].Address, local[^1].NextAddress);
            validAddresses = [.. ordered.Select(ins => ins.Address)];
        }

        // 窗口要含上一段：限定索引上界的 `cmp` 在守卫用的 `b.hi` 之前，属于前一个直线段，
        // 只看 br 自己那段就读不到 case 个数。
        var arm64 = (resolver as ImageJumpTableResolver)?.Image;
        var windows = arm64?.Architecture == Binary.BinaryArchitecture.AArch64
            ? new List<DecodedInstruction[]>() : null;
        var runStart = 0;
        var previousRunStart = 0;
        for (var index = 0; index < ordered.Length; index++)
        {
            var instruction = ordered[index];
            var kind = classifier.Classify(instruction);
            if (kind == MachineFlowKind.IndirectBranch && windows is not null)
            {
                windows.Add(ordered[previousRunStart..(index + 1)]);
            }
            else if (kind == MachineFlowKind.IndirectBranch
                && resolver.TryResolve(
                    ordered[previousRunStart..(index + 1)],
                    targetMethod,
                    ordered,
                    options.MaxJumpTableEntries) is { } table
                && (validAddresses is null || table.Cases.All(c => validAddresses.Contains(c.Target))))
            {
                result[instruction.Address] = table;
            }

            if (kind is not (MachineFlowKind.Normal or MachineFlowKind.Trap))
            {
                previousRunStart = runStart;
                runStart = index + 1;
            }
        }

        return windows is { Count: > 0 }
            ? Arm64JumpTableResolver.ResolveMethod(arm64!, ordered, windows, entry, targetMethod, options.MaxJumpTableEntries)
            : result;
    }

    /// <summary>
    /// 把外联指令岛的指令并入本次分析。链接器会把方法里放不下的指令挪到远处，用 <c>b</c>
    /// 跳过去再跳回下一条；不纳进来的话，那条 <c>b</c> 会被当成尾调用，其后整段代码从入口
    /// 不可达而被整体丢弃。岛的指令地址与方法不连续，切块时自然独立成块。
    /// </summary>
    private static DecodedInstruction[] SpliceCallClones(
        DecodedInstruction[] ordered,
        ulong entry,
        ControlFlowGraphOptions options,
        ImmutableArray<DecompilerDiagnostic>.Builder diagnostics)
    {
        if (options.CallClones is not { } resolver)
        {
            return ordered;
        }

        // try 里的调用有异常边：并进来的那段不在 LSDA 区间内，会把 try 切开。那种留着。
        var regions = options.ExceptionRegions?.TryGetRegions(entry, out var found) == true ? found : default;
        var added = new List<DecodedInstruction>();
        var copies = new Dictionary<ulong, int>();
        DecodedInstruction[]? rewritten = null;
        var classifier = options.FlowClassifier ?? Arm64InstructionFlowClassifier.Instance;
        for (var index = 0; index < ordered.Length; index++)
        {
            var instruction = ordered[index];
            if (classifier.Classify(instruction) != MachineFlowKind.DirectCall
                || classifier.GetTarget(instruction) is not { } target
                || !regions.IsDefaultOrEmpty && regions.Any(site => instruction.Address >= site.Start && instruction.Address < site.End)
                || !resolver.TryResolve(instruction, copies.GetValueOrDefault(target), out var branch, out var body))
            {
                continue;
            }

            copies[target] = copies.GetValueOrDefault(target) + 1;
            rewritten ??= [.. ordered];
            rewritten[index] = branch;
            added.AddRange(body);
            diagnostics.Add(new DecompilerDiagnostic(
                "ARM64CFG_CLONE",
                DiagnosticSeverity.Info,
                $"0x{instruction.Address:X} 调用的 0x{target:X} 是不在方法表里的直线副本（{body.Length} 条），已并入本方法分析。",
                instruction.Address));
        }

        return rewritten is null
            ? ordered
            : [.. rewritten.Concat(added).OrderBy(item => item.Address)];
    }

    private static DecodedInstruction[] SpliceOutlinedThunks(
        DecodedInstruction[] ordered,
        MethodBoundary? currentMethod,
        ControlFlowGraphOptions options,
        ImmutableArray<DecompilerDiagnostic>.Builder diagnostics)
    {
        if (options.OutlinedThunks is not { } resolver || currentMethod is null)
        {
            return ordered;
        }

        var known = ordered.Select(item => item.Address).ToHashSet();
        var added = new List<DecodedInstruction>();
        var frontier = new List<DecodedInstruction>(ordered);
        var classifier = options.FlowClassifier ?? Arm64InstructionFlowClassifier.Instance;
        // 多轮迭代（上限 4 轮）以覆盖链式外联跳板（b thunk1 -> b thunk2 -> 方法内）以及条件分支指向的指令岛。
        for (var pass = 0; pass < 4 && frontier.Count > 0; pass++)
        {
            var nextFrontier = new List<DecodedInstruction>();
            foreach (var instruction in frontier)
            {
                var flow = classifier.Classify(instruction);
                if (flow is not (MachineFlowKind.DirectBranch or MachineFlowKind.Conditional)
                    || classifier.GetTarget(instruction) is not { } target
                    || currentMethod.Contains(target)
                    || known.Contains(target)
                    || !resolver.TryResolve(
                        target,
                        currentMethod.StartAddress,
                        currentMethod.EndAddress,
                        out var body))
                {
                    continue;
                }

                foreach (var outlined in body.Where(item => known.Add(item.Address)))
                {
                    added.Add(outlined);
                    nextFrontier.Add(outlined);
                }

                diagnostics.Add(new DecompilerDiagnostic(
                    "ARM64CFG_THUNK",
                    DiagnosticSeverity.Info,
                    $"0x{instruction.Address:X} 跳往外联指令岛 0x{target:X}（{body.Length} 条），"
                    + "已并入本方法分析。",
                    instruction.Address));
            }

            frontier = nextFrontier;
        }

        return added.Count == 0
            ? ordered
            : ordered.Concat(added).OrderBy(item => item.Address).ToArray();
    }

    /// <summary>
    /// 按抛出点建边，而不是按区间里的每一个块建边。
    ///
    /// C++ 异常一律由调用发起（<c>__cxa_throw</c> 以及任何可能抛的被调方），硬件陷阱不进
    /// 落地点。而 <see cref="FindBlockStarts"/> 已经把调用之后的那条指令立为块首，所以"可能
    /// 抛的块"恰好就是以调用收尾的块。
    ///
    /// LSDA 的一个调用点区间往往横跨好几个块（编译器把连续的 invoke 并成一段）。给区间内
    /// 那些不含调用的块也连边，落地点就凭空多出前驱，SSA 不得不为它们造 φ，把调用之后根本
    /// 没执行的搬运结果、甚至被调用破坏掉的 caller-saved 寄存器当成流入落地点的值。
    /// </summary>
    private static ImmutableArray<Arm64ControlFlowEdge> ExceptionEdges(
        BlockId blockId,
        IReadOnlyList<DecodedInstruction> blockInstructions,
        ImmutableArray<Arm64ControlFlowEdge> edges,
        ImmutableArray<LsdaCallSite> regions,
        IReadOnlyDictionary<ulong, BlockId> addressToBlock,
        IInstructionFlowClassifier classifier)
    {
        if (regions.IsEmpty || blockInstructions.Count == 0)
        {
            return [];
        }

        var throwSite = blockInstructions[^1];
        var hasThrowingFlow = classifier.Classify(throwSite)
                is MachineFlowKind.DirectCall or MachineFlowKind.IndirectCall
            || edges.Any(edge => edge.Kind == Arm64ControlFlowEdgeKind.TailCall);
        if (!hasThrowingFlow)
        {
            return [];
        }

        var siteByPad = new SortedDictionary<ulong, LsdaCallSite>();
        foreach (var site in regions.Where(site => site.Covers(throwSite.Address)))
        {
            if (!siteByPad.TryGetValue(site.LandingPad, out var existing) || (existing.IsCleanupOnly && !site.IsCleanupOnly))
            {
                siteByPad[site.LandingPad] = site;
            }
        }

        return siteByPad
            .Where(pair => addressToBlock.ContainsKey(pair.Key))
            .Select(pair => new Arm64ControlFlowEdge(
                blockId,
                addressToBlock[pair.Key],
                Arm64ControlFlowEdgeKind.Exception,
                pair.Key,
                ExceptionSite: pair.Value))
            .ToImmutableArray();
    }

    private static bool IsPotentialExternalTailCall(
        ulong? target,
        IReadOnlyDictionary<ulong, DecodedInstruction> byAddress,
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

        if (byAddress.ContainsKey(target.Value))
        {
            return false;
        }

        if (currentMethod is not null)
        {
            return !currentMethod.Contains(target.Value);
        }

        return options.TreatTargetsOutsideMethodAsTailCalls
            && !byAddress.ContainsKey(target.Value);
    }

    private static HashSet<ulong> CollectNormalReachableAddresses(
        DecodedInstruction[] ordered,
        IReadOnlyDictionary<ulong, DecodedInstruction> byAddress,
        ulong entry,
        IReadOnlySet<ulong> landingPads,
        IReadOnlyDictionary<ulong, DecodedJumpTable> jumpTables,
        IInstructionFlowClassifier classifier)
    {
        var reachable = new HashSet<ulong>();
        var pending = new Stack<ulong>();
        pending.Push(entry);
        while (pending.TryPop(out var address))
        {
            if (landingPads.Contains(address) || !byAddress.TryGetValue(address, out var instruction) || !reachable.Add(address))
            {
                continue;
            }

            var kind = classifier.Classify(instruction);
            var target = classifier.GetTarget(instruction);
            if (target is { } branchTarget && byAddress.ContainsKey(branchTarget)
                && kind is MachineFlowKind.Conditional or MachineFlowKind.DirectBranch)
            {
                pending.Push(branchTarget);
            }

            if (kind == MachineFlowKind.IndirectBranch
                && jumpTables.TryGetValue(address, out var table))
            {
                foreach (var (_, caseTarget) in table.Cases)
                {
                    if (byAddress.ContainsKey(caseTarget))
                    {
                        pending.Push(caseTarget);
                    }
                }
            }

            if (kind is not (MachineFlowKind.DirectBranch or MachineFlowKind.Return or MachineFlowKind.IndirectBranch)
                && byAddress.ContainsKey(instruction.NextAddress))
            {
                pending.Push(instruction.NextAddress);
            }
        }

        return reachable;
    }

    private static void MarkLandingPadBodyAddresses(
        DecodedInstruction[] ordered,
        IReadOnlyDictionary<ulong, DecodedInstruction> byAddress,
        ulong landingPad,
        IReadOnlySet<ulong> normalReachable,
        HashSet<ulong> forbiddenGaps,
        IReadOnlyDictionary<ulong, DecodedJumpTable> jumpTables,
        IInstructionFlowClassifier classifier)
    {
        var visited = new HashSet<ulong>();
        var pending = new Stack<ulong>();
        pending.Push(landingPad);
        while (pending.TryPop(out var address))
        {
            if (normalReachable.Contains(address) || !byAddress.TryGetValue(address, out var instruction) || !visited.Add(address))
            {
                continue;
            }

            forbiddenGaps.Add(address);
            var kind = classifier.Classify(instruction);
            var target = classifier.GetTarget(instruction);
            if (target is { } branchTarget && byAddress.ContainsKey(branchTarget)
                && kind is MachineFlowKind.Conditional or MachineFlowKind.DirectBranch)
            {
                pending.Push(branchTarget);
            }

            if (kind == MachineFlowKind.IndirectBranch
                && jumpTables.TryGetValue(address, out var table))
            {
                foreach (var (_, caseTarget) in table.Cases)
                {
                    if (byAddress.ContainsKey(caseTarget))
                    {
                        pending.Push(caseTarget);
                    }
                }
            }

            if (kind is not (MachineFlowKind.DirectBranch or MachineFlowKind.Return or MachineFlowKind.IndirectBranch)
                && byAddress.ContainsKey(instruction.NextAddress))
            {
                pending.Push(instruction.NextAddress);
            }
        }
    }

    private static HashSet<ulong> FindBlockStarts(
        IReadOnlyList<DecodedInstruction> instructions,
        IReadOnlyDictionary<ulong, DecodedInstruction> byAddress,
        IInstructionFlowClassifier classifier)
    {
        var starts = new HashSet<ulong> { instructions[0].Address };
        for (var index = 0; index < instructions.Count; index++)
        {
            var instruction = instructions[index];
            if (index > 0 && instructions[index - 1].NextAddress != instruction.Address)
            {
                starts.Add(instruction.Address);
            }

            var flowKind = classifier.Classify(instruction);
            var target = classifier.GetTarget(instruction);
            if (target is not null && byAddress.ContainsKey(target.Value))
            {
                starts.Add(target.Value);
            }

            if (flowKind is not (MachineFlowKind.Normal or MachineFlowKind.Trap)
                && index + 1 < instructions.Count)
            {
                starts.Add(instructions[index + 1].Address);
            }
        }

        return starts;
    }

    private static List<List<DecodedInstruction>> Partition(
        IEnumerable<DecodedInstruction> instructions,
        ISet<ulong> starts)
    {
        var blocks = new List<List<DecodedInstruction>>();
        List<DecodedInstruction>? current = null;
        foreach (var instruction in instructions)
        {
            if (current is null || starts.Contains(instruction.Address))
            {
                current = [];
                blocks.Add(current);
            }

            current.Add(instruction);
        }

        return blocks;
    }

    private static bool ValidateInstructionRanges(
        IReadOnlyList<DecodedInstruction> instructions,
        ImmutableArray<DecompilerDiagnostic>.Builder diagnostics)
    {
        for (var index = 0; index < instructions.Count; index++)
        {
            var current = instructions[index];
            if (current.Size <= 0)
            {
                diagnostics.Add(new DecompilerDiagnostic(
                    "ARM64CFG004",
                    DiagnosticSeverity.Error,
                    "指令大小必须大于零。",
                    current.Address));
                return false;
            }

            if (index > 0 && instructions[index - 1].NextAddress > current.Address)
            {
                diagnostics.Add(new DecompilerDiagnostic(
                    "ARM64CFG005",
                    DiagnosticSeverity.Error,
                    "指令地址重复或范围重叠。",
                    current.Address));
                return false;
            }
        }

        return true;
    }
}
