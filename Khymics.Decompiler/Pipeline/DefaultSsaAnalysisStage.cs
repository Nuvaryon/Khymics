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
    : ISsaAnalysisStage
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
    internal SsaMethod Build(MachineMethod machine, CancellationToken cancellationToken, bool tombstoneForwarded) =>
        BuildDetailed(
            machine,
            cancellationToken,
            tombstoneForwarded,
            includeAuxiliaryAnalyses: Environment.GetEnvironmentVariable("IL2CPP_VERIFY_MEMORY_SSA") == "1").Method;

    public SsaPipelineResult BuildDetailed(
        MachineMethod machine,
        CancellationToken cancellationToken = default) =>
        BuildDetailed(machine, cancellationToken, tombstoneForwarded: true, includeAuxiliaryAnalyses: true);

    internal SsaPipelineResult BuildDetailed(
        MachineMethod machine,
        CancellationToken cancellationToken,
        bool tombstoneForwarded,
        bool includeAuxiliaryAnalyses = true)
    {
        ArgumentNullException.ThrowIfNull(machine);
        cancellationToken.ThrowIfCancellationRequested();
        // 按寄存器下标访问的帧对象先假设只碰得到它自己被访问的那几格（乐观），建好 SSA 后用常量下标验证
        // （StackSlotAnalyzer.CheckIndexedExtents）；不成立就按验证出的落点重建一次，再不成立整组退回保守区间。
        // 作废的那几轮在机器方法上留下的诊断撤掉。
        var diagnostics = machine.Diagnostics.Count;
        var stack = StackSlotAnalyzer.Analyze(machine, IndexedStackExtents.Optimistic, _calleeReads, _calleeExtent);
        for (var round = 0; ; ++round)
        {
            var (result, constants, forwardedSlots) = BuildFrom(machine, stack, cancellationToken, tombstoneForwarded, includeAuxiliaryAnalyses);
            if (stack.IndexedExtents is null || stack.AssumedIndexedAccesses.IsEmpty)
            {
                return result;
            }

            var (holds, refined) = StackSlotAnalyzer.CheckIndexedExtents(stack, result.Method, constants, forwardedSlots);
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STACKSLOT") is { Length: > 0 } trace && trace != "0")
            {
                Console.Error.WriteLine(
                    $"[ssx] {machine.Method}\tround={round}\tholds={holds}"
                    + (refined is null ? string.Empty : $"\tconservative=[{string.Join(",", refined.Conservative.Order())}]\tproven=[{string.Join(" ", refined.Proven.OrderBy(pair => pair.Key).Select(pair => $"{pair.Key}:{string.Join("/", pair.Value.Select(range => $"{range.Start}..{range.End}"))}"))}]"));
            }

            if (holds)
            {
                return result;
            }

            machine.Diagnostics.RollBackTo(diagnostics);
            stack = StackSlotAnalyzer.Analyze(machine, round == 0 ? refined : null, _calleeReads, _calleeExtent);
        }
    }

    private (SsaPipelineResult Result, IReadOnlyDictionary<SsaValueId, ulong> Constants, IReadOnlyCollection<StackSlot> ForwardedSlots) BuildFrom(
        MachineMethod machine,
        StackSlotAnalysisResult stack,
        CancellationToken cancellationToken,
        bool tombstoneForwarded,
        bool includeAuxiliaryAnalyses)
    {
        var scalar = SsaBuilder.Build(machine, stack);
        cancellationToken.ThrowIfCancellationRequested();
        var memory = includeAuxiliaryAnalyses ? MemorySsaBuilder.Build(machine, scalar, _callEffects) : null!;
        var context = SsaPassContext.FromBuild(scalar);
        // 整格没提升（成对访问与邻格重叠、栈着色复用了同一格）的栈格上，到达的写都是同一个值的读回就是那个值。
        var (_, forwardedSlots) = StackReloadForwarding.Apply(context, stack, tombstoneForwarded);
        var constraints = _metadataConstraints?.Invoke(context.Method);
        if (constraints is not null)
        {
            MetadataTypeConstraints.Apply(context, constraints);
        }

        var report = _passManager.RunToFixedPoint(context);
        if (constraints is not null)
        {
            MetadataTypeConstraints.Apply(context, constraints);
        }

        // 无条件构造实时 7 分区字节精确 MemorySSA（无 3M 格上限、无 alloca 整方法放弃）并挂到 SsaMethod 上。
        context.Method.PartitionedMemory = BytePartitionedMemorySsa.Build(
            context.Method,
            scalar.ControlFlow,
            scalar.Dominance);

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

        return (new SsaPipelineResult(
            context.Method,
            memory,
            liveness,
            report,
            scalarVerification,
            memoryVerification), context.Constants, forwardedSlots);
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
