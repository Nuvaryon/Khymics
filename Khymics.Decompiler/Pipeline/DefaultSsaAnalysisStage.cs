using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Pipeline;

public sealed record SsaPipelineResult(
    SsaMethod Method,
    MemorySsaResult Memory,
    SsaLivenessResult Liveness,
    SsaPassRunReport Passes,
    VerificationResult ScalarVerification,
    VerificationResult MemoryVerification);

public sealed class DefaultSsaAnalysisStage(
    SsaPassManager? passManager = null,
    Func<MachineOperation, CallMemoryEffect?>? callEffects = null,
    Func<SsaMethod, IReadOnlyDictionary<string, TypeConstraint>>? metadataConstraints = null,
    Semantics.IEntryRegisterUse? entryUses = null,
    Func<ulong, string, PointerExtent?>? pointerExtents = null)
    : ISpecializableSsaStage
{
    /// <summary>直接调用的被调方经某个传参寄存器收到的指针碰得到多远（栈槽分析给交出去的帧对象定逃逸区间用）；null 时一律算到下一个边界。</summary>
    private readonly Func<ulong, string, PointerExtent?>? _calleeExtent =
        Environment.GetEnvironmentVariable("IL2CPP_NO_CALLEE_EXTENT") == "1" ? null : pointerExtents;

    /// <summary>直接调用的被调方入口读不读某个传参寄存器（栈槽分析判「帧地址交出去没有」用）；没有机器码事实时一律算读。</summary>
    private readonly Func<ulong, string, bool>? _calleeReads = entryUses is null || Environment.GetEnvironmentVariable("IL2CPP_NO_CALLEE_ENTRY_ESCAPE") == "1"
        ? null
        : (target, register) => entryUses.EntryUse(target)?.Reads(register) ?? true;

    private readonly SsaPassManager _passManager = passManager ?? new SsaPassManager();
    private readonly Func<MachineOperation, CallMemoryEffect?>? _callEffects = callEffects;
    private readonly Func<SsaMethod, IReadOnlyDictionary<string, TypeConstraint>>?
        _metadataConstraints = metadataConstraints;

    public SsaMethod Build(MachineMethod machine, CancellationToken cancellationToken) =>
        BuildDetailed(
            machine,
            cancellationToken,
            tombstoneForwarded: true,
            includeAuxiliaryAnalyses: Environment.GetEnvironmentVariable("IL2CPP_VERIFY_MEMORY_SSA") == "1").Method;

    /// <summary>
    /// 特化循环期间构造 SSA：<paramref name="tombstoneForwarded"/> 为假时仍转发读回的使用，但不置空任何栈读写，
    /// 保证 <see cref="Analysis.Specialization.FrameCellPromotion"/> 看到机器码上的全部原始帧访存、不会漏掉复写同一格的存储。
    /// </summary>
    public SsaMethod Build(MachineMethod machine, CancellationToken cancellationToken, bool tombstoneForwarded) =>
        Build(machine, cancellationToken, tombstoneForwarded, includePartitionedMemory: true);

    public SsaMethod Build(
        MachineMethod machine,
        CancellationToken cancellationToken,
        bool tombstoneForwarded,
        bool includePartitionedMemory) =>
        BuildDetailed(
            machine,
            cancellationToken,
            tombstoneForwarded,
            includeAuxiliaryAnalyses: Environment.GetEnvironmentVariable("IL2CPP_VERIFY_MEMORY_SSA") == "1",
            includePartitionedMemory: includePartitionedMemory).Method;

    public SsaPipelineResult BuildDetailed(
        MachineMethod machine,
        CancellationToken cancellationToken = default) =>
        BuildDetailed(machine, cancellationToken, tombstoneForwarded: true, includeAuxiliaryAnalyses: true, includePartitionedMemory: true);

    internal SsaPipelineResult BuildDetailed(
        MachineMethod machine,
        CancellationToken cancellationToken,
        bool tombstoneForwarded,
        bool includeAuxiliaryAnalyses = true,
        bool includePartitionedMemory = true)
    {
        ArgumentNullException.ThrowIfNull(machine);
        cancellationToken.ThrowIfCancellationRequested();
        // 按寄存器下标访问的帧对象先假设只碰得到它自己被访问的那几格（乐观），建好 SSA 后用常量下标验证
        // （StackSlotAnalyzer.CheckIndexedExtents）；不成立就按验证出的落点重建一次，再不成立整组退回保守区间。
        // 作废的那几轮在机器方法上留下的诊断撤掉。
        const int MaxRounds = 3;
        var diagnostics = machine.Diagnostics.Count;
        var stack = StackSlotAnalyzer.Analyze(machine, IndexedStackExtents.Optimistic, _calleeReads, _calleeExtent);
        for (var round = 0; ; ++round)
        {
            cancellationToken.ThrowIfCancellationRequested();
            var (scalar, context, report, forwardedSlots) = BuildFrom(machine, stack, cancellationToken, tombstoneForwarded);
            var (holds, refined) = StackSlotAnalyzer.CheckIndexedExtents(stack, context.Method, context.Constants, forwardedSlots);
            if (stack.AssumedIndexedAccesses.Length != 0
                && Environment.GetEnvironmentVariable("IL2CPP_TRACE_STACKSLOT") is { Length: > 0 } trace && trace != "0")
            {
                Console.Error.WriteLine(
                    $"[ssx] {machine.Method}\tround={round}\tholds={holds}"
                    + (refined is null ? string.Empty : $"\tconservative=[{string.Join(",", refined.Conservative.Order())}]\tproven=[{string.Join(" ", refined.Proven.OrderBy(pair => pair.Key).Select(pair => $"{pair.Key}:{string.Join("/", pair.Value.Select(range => $"{range.Start}..{range.End}"))}"))}]"));
            }

            if (holds)
            {
                if (round == MaxRounds)
                    context.Method.Diagnostics.Warn("SSA_STACKSLOT_BOUNDED", $"栈槽下标区间验证在 {MaxRounds} 轮内未收敛，已回退保守区间。");

                return Finish(machine, scalar, context, report, cancellationToken, includeAuxiliaryAnalyses, includePartitionedMemory);
            }

            // null 关闭乐观提升，此时 CheckIndexedExtents 无假设可验证，必然成立。
            machine.Diagnostics.RollBackTo(diagnostics);
            stack = StackSlotAnalyzer.Analyze(machine, round + 1 >= MaxRounds ? null : refined, _calleeReads, _calleeExtent);
        }
    }

    private (SsaBuildResult Scalar, SsaPassContext Context, SsaPassRunReport Report,
        IReadOnlyCollection<StackSlot> ForwardedSlots) BuildFrom(
        MachineMethod machine,
        StackSlotAnalysisResult stack,
        CancellationToken cancellationToken,
        bool tombstoneForwarded)
    {
        var scalar = SsaBuilder.Build(machine, stack);
        cancellationToken.ThrowIfCancellationRequested();
        var context = SsaPassContext.FromBuild(scalar);
        // 整格没提升（成对访问与邻格重叠、栈着色复用了同一格）的栈格上，到达的写都是同一个值的读回就是那个值。
        // 关键不变量：在特化循环期间（tombstoneForwarded == false），绝不能执行「只替换读的使用而不删写」的半程转发！
        // 否则紧随其后的 _passManager DCE 会把已转发的 MachineOpcode.Load 从 SSA 中删掉而保留其 MachineOpcode.Store，
        // FrameCellPromotion 就会误把活存储判成「1 写 0 读」并在机器码里抹除（导致下一轮机器码中的 Load 变成读 Entry 垃圾，
        // 破坏全部 stp 溢出 FGS 方法并触发几十次 SpecWithdrawn）。特化收敛后再在最终 SSA 构造（tombstoneForwarded == true）
        // 统一执行完整转发与同步置空。
        IReadOnlyCollection<StackSlot> forwardedSlots;
        bool hasUntombstonedReloadCandidates;
        if (tombstoneForwarded)
        {
            (_, forwardedSlots) = StackReloadForwarding.Apply(context, stack, tombstone: true);
            hasUntombstonedReloadCandidates = false;
        }
        else
        {
            forwardedSlots = [];
            hasUntombstonedReloadCandidates = HasOverlappingNonPromotableReload(stack);
        }
        var constraints = _metadataConstraints?.Invoke(context.Method);
        if (constraints is not null)
        {
            MetadataTypeConstraints.Apply(context, constraints);
        }

        var report = _passManager.RunToFixedPoint(context, cancellationToken: cancellationToken);
        if (constraints is not null)
        {
            MetadataTypeConstraints.Apply(context, constraints);
        }

        context.Method.HasUntombstonedForwardedSlots = hasUntombstonedReloadCandidates;
        return (scalar, context, report, forwardedSlots);
    }

    // 只有验证通过的栈槽方案才需要内存 SSA、活性和最终不变量检查。
    private SsaPipelineResult Finish(
        MachineMethod machine,
        SsaBuildResult scalar,
        SsaPassContext context,
        SsaPassRunReport report,
        CancellationToken cancellationToken,
        bool includeAuxiliaryAnalyses,
        bool includePartitionedMemory)
    {
        cancellationToken.ThrowIfCancellationRequested();
        var memory = includeAuxiliaryAnalyses ? MemorySsaBuilder.Build(machine, scalar, _callEffects) : null!;
        // 仅在需要进入语义层或独立调用时构造实时 7 分区字节精确 MemorySSA；特化与拆尾中间轮次不需要它，避免重复构造 3–4 遍。
        if (includePartitionedMemory)
        {
            context.Method.PartitionedMemory = BytePartitionedMemorySsa.Build(
                context.Method,
                scalar.ControlFlow,
                scalar.Dominance);
        }

        cancellationToken.ThrowIfCancellationRequested();
        var scalarVerification = InvariantVerifier.Verify(context);
        var memoryVerification = includeAuxiliaryAnalyses
            ? InvariantVerifier.Verify(memory, scalar.ControlFlow)
            : new VerificationResult([]);
        var liveness = includeAuxiliaryAnalyses ? SsaLivenessAnalysis.Compute(context.Method) : null!;
        ReportViolations(context.Method, scalarVerification, "SSA");
        if (includeAuxiliaryAnalyses)
        {
            ReportViolations(context.Method, memoryVerification, "Memory SSA");
        }

        return new SsaPipelineResult(
            context.Method,
            memory,
            liveness,
            report,
            scalarVerification,
            memoryVerification);
    }

    private static bool HasOverlappingNonPromotableReload(StackSlotAnalysisResult stack)
    {
        if (stack.HasUnknownStackAccess)
        {
            return false;
        }

        List<StackSlot>? storeSlots = null;
        foreach (var (slot, info) in stack.Slots)
        {
            if (info.IsPromotable)
            {
                continue;
            }

            if (info.Accesses.Any(access => access.Kind == StackAccessKind.Store))
            {
                (storeSlots ??= []).Add(slot);
            }
        }

        if (storeSlots is null)
        {
            return false;
        }

        foreach (var (slot, info) in stack.Slots)
        {
            if (info.IsPromotable || !info.Accesses.Any(access => access.Kind == StackAccessKind.Load))
            {
                continue;
            }

            var loadStart = slot.Offset;
            var loadEnd = slot.Offset + slot.Size;
            foreach (var store in storeSlots)
            {
                if (store.Base == slot.Base
                    && store.Offset < loadEnd
                    && loadStart < store.Offset + store.Size)
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static void ReportViolations(
        SsaMethod method,
        VerificationResult verification,
        string layer)
    {
        foreach (var violation in verification.Violations)
        {
            method.Diagnostics.Error(
                violation.Code,
                $"{layer} 不变量失败：{violation.Message}");
        }
    }
}
