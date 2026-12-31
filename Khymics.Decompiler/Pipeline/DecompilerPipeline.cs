using System.Diagnostics;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Pipeline;

public sealed class DecompilerPipeline(
    IMachineAnalysisStage machine,
    ISsaAnalysisStage ssa,
    ISemanticAnalysisStage semantic,
    IStructuringStage structuring,
    CSharpEmitter emitter,
    System.Collections.Concurrent.ConcurrentQueue<(MethodKey Method, int Specialized, int Plain)>? specializationWithdrawals = null)
{
    private readonly System.Collections.Concurrent.ConcurrentQueue<(MethodKey Method, int Specialized, int Plain)> _withdrawals =
        specializationWithdrawals ?? new System.Collections.Concurrent.ConcurrentQueue<(MethodKey Method, int Specialized, int Plain)>();

    public System.Collections.Concurrent.ConcurrentQueue<(MethodKey Method, int Specialized, int Plain)> Withdrawals => _withdrawals;
    public MethodAnalysisResult Analyze(
        MethodAnalysisRequest request,
        CancellationToken cancellationToken = default,
        bool structure = true,
        bool specialize = true)
    {
        // 类型形参的键只有名字：各趟按「当前方法」找它的声明与约束（嵌套分析被调方模板时各自进出）。
        var outer = Semantics.SemanticMethodContext.Enter(request.Method);
        // 「是不是委托、Invoke 几个形参」按元数据答（各趟里的静态辅助函数经线程上下文问）。
        var delegates = Semantics.DelegateTypes.Enter((semantic as ISemanticPlanningStage)?.DelegateFacts);
        try
        {
            return AnalyzeCore(request, cancellationToken, structure, specialize);
        }
        finally
        {
            Semantics.DelegateTypes.Leave(delegates);
            Semantics.SemanticMethodContext.Leave(outer);
        }
    }

    internal Structuring.StructuredMethod StructureSemantic(
        Ir.SemanticMethod semanticMethod,
        CancellationToken cancellationToken = default)
    {
        var outer = Semantics.SemanticMethodContext.Enter(semanticMethod.Method);
        var delegates = Semantics.DelegateTypes.Enter((semantic as ISemanticPlanningStage)?.DelegateFacts);
        using var cancellationScope = DecompilerCancellation.Enter(cancellationToken);
        try
        {
            cancellationToken.ThrowIfCancellationRequested();
            return structuring.Structure(semanticMethod, cancellationToken);
        }
        finally
        {
            Semantics.DelegateTypes.Leave(delegates);
            Semantics.SemanticMethodContext.Leave(outer);
        }
    }

    private const int MaxSpecializationWithdrawalLog = 4096;

    private static readonly bool WithdrawDisabled = Environment.GetEnvironmentVariable("IL2CPP_NO_SPECIALIZE_WITHDRAW") == "1";

    /// <summary>
    /// 按运行时事实特化（机器层部分求值）还没覆盖全部运行时协议（约束调用、接口派发经 invoker……）：特化过的代码里剩下的那些协议，
    /// 后面按未特化形状认的旧层也认不出，残留反而比不特化时多。特化版有残留时再按不特化做一遍，哪一版残留少出哪一版（一样多出特化版），
    /// 改出不特化版的方法记进 <see cref="Withdrawals"/>。
    /// </summary>
    private MethodAnalysisResult AnalyzeCore(
        MethodAnalysisRequest request,
        CancellationToken cancellationToken,
        bool structure,
        bool specialize = true)
    {
        using var cancellationScope = DecompilerCancellation.Enter(cancellationToken);
        if (!specialize)
        {
            return AnalyzeVariant(request, cancellationToken, structure, specialize: false, out _);
        }
        MethodAnalysisResult specialized;
        bool applied;
        try
        {
            specialized = AnalyzeVariant(request, cancellationToken, structure, specialize: true, out applied);
        }
        catch (Exception exception) when (exception is not OperationCanceledException)
        {
            var fallback = AnalyzeVariant(request, cancellationToken, structure, specialize: false, out _);
            fallback.Unit.Diagnostics.Warn(
                "SPEC_FAULT_FALLBACK",
                $"特化流水线异常（{exception.GetType().Name}: {exception.Message}），已回退未特化流水线完成反编译。");
            return fallback;
        }
        if (!applied || WithdrawDisabled)
        {
            return specialized;
        }

        var left = structure ? Residue(specialized) : SemanticResidue(specialized.Unit.Semantic);
        if (left <= 0)
        {
            return specialized;
        }

        MethodAnalysisResult plain;
        try
        {
            // 若特化版已经成功结构化，先仅跑不特化版的语义层并比较语义残留；
            // 仅当不特化版的语义残留不高于特化版（或特化版未能 Structured）时，才为其付出昂贵的 Structure + Emit 代价。
            if (structure && specialized.Unit.Structured is { Fallback: Structuring.StructuringFallback.Structured })
            {
                var plainSemantic = AnalyzeVariant(request, cancellationToken, structure: false, specialize: false, out _);
                if (SemanticResidue(plainSemantic.Unit.Semantic) > SemanticResidue(specialized.Unit.Semantic))
                {
                    return specialized;
                }

                plain = FinishStructureAndEmit(plainSemantic, request, cancellationToken);
            }
            else
            {
                plain = AnalyzeVariant(request, cancellationToken, structure, specialize: false, out _);
            }
        }
        catch (Exception)
        {
            // 特化版已经完整反编译成功；试探性重跑未特化版若超时（OperationCanceledException）或异常，直接保留特化版结果，绝不白白丢弃。
            return specialized;
        }

        var unspecialized = structure ? Residue(plain) : SemanticResidue(plain.Unit.Semantic);
        if (unspecialized >= left)
        {
            return specialized;
        }

        if (_withdrawals.Count < MaxSpecializationWithdrawalLog)
        {
            _withdrawals.Enqueue((request.Method, left, unspecialized));
        }
        plain.Unit.Diagnostics.Info("SPEC_WITHDRAWN", $"特化版残留 {left} 处，不特化 {unspecialized} 处：按不特化的出");
        return plain;
    }

    internal static int SemanticResidue(Ir.SemanticMethod? method)
    {
        if (method is null)
        {
            return 0;
        }

        var count = 0;
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is Ir.SemanticStatement.StoreIntrinsic store
                    && (Ir.SemanticIntrinsicClassifier.IsResidue(store.Kind)
                        || store.Kind == Ir.SemanticIntrinsicKind.Unknown))
                {
                    count++;
                }

                foreach (var expression in Ir.SemanticExpressionWalk.All(statement))
                {
                    if (expression is Ir.SemanticExpression.Unknown
                        || expression is Ir.SemanticExpression.RuntimeIntrinsic intrinsic
                            && (Ir.SemanticIntrinsicClassifier.IsResidue(intrinsic.Kind)
                                || intrinsic.Name is "sp#0"))
                    {
                        count++;
                    }
                }
            }
        }

        return count;
    }

    internal static int Residue(MethodAnalysisResult result)
    {
        var source = result.Emission.Source;
        var count = 0;
        count += CountOccurrences(source, "Il2CppIntrinsics.");
        count += CountOccurrences(source, "= default(");
        count += CountGotoBlockLabels(source);
        if (result.Unit.Structured is { Fallback: not Structuring.StructuringFallback.Structured })
        {
            count++;
        }

        count += result.Unit.Diagnostics.Items.Count(d => d.Severity == DiagnosticSeverity.Error);
        return count;
    }

    private static int CountOccurrences(string text, string needle)
    {
        var count = 0;
        for (var at = text.IndexOf(needle, StringComparison.Ordinal);
             at >= 0;
             at = text.IndexOf(needle, at + needle.Length, StringComparison.Ordinal))
        {
            count++;
        }

        return count;
    }

    private static int CountGotoBlockLabels(string source)
    {
        var count = 0;
        const string prefix = "goto B";
        for (var at = source.IndexOf(prefix, StringComparison.Ordinal);
             at >= 0;
             at = source.IndexOf(prefix, at + prefix.Length, StringComparison.Ordinal))
        {
            var digit = at + prefix.Length;
            if (digit < source.Length && char.IsAsciiDigit(source[digit]))
            {
                count++;
            }
        }

        return count;
    }

    private MethodAnalysisResult AnalyzeVariant(
        MethodAnalysisRequest request,
        CancellationToken cancellationToken,
        bool structure,
        bool specialize,
        out bool specialized)
    {
        var unit = new MethodUnit(request.Method, request.EntryAddress);
        // 这一次分析的来源事实归它自己带着（拆尾与语义阶段共用），分析完随请求一起弃掉。
        request = request with { Origins = new Analysis.Origins.MethodOriginState() };
        var trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_PHASES") == "1";
        var clock = Stopwatch.StartNew();

        cancellationToken.ThrowIfCancellationRequested();
        unit.Machine = machine.Analyze(request, cancellationToken);
        TracePhase(trace, request.EntryAddress, "machine", clock);

        cancellationToken.ThrowIfCancellationRequested();
        var willSpecialize = specialize
            && !SpecializeDisabled
            && semantic is ISemanticPlanningStage
            && request.FactContext is MachineAnalysisContext
            && request.Abi.Architecture is TargetArchitecture.Arm64 or TargetArchitecture.X64 or TargetArchitecture.Arm32
            && !(unit.Machine is { AccountedInstructionCount: > 20_000 }
                && !request.Method.IsConstructed
                && !request.Method.DeclaringType.IsConstructed);
        unit.Ssa = willSpecialize && ssa is ISpecializableSsaStage specializableSsa
            ? specializableSsa.Build(unit.Machine, cancellationToken, tombstoneForwarded: false, includePartitionedMemory: false)
            : ssa is ISpecializableSsaStage nonSpecSsa
                ? nonSpecSsa.Build(unit.Machine, cancellationToken, tombstoneForwarded: true, includePartitionedMemory: false)
                : ssa.Build(unit.Machine, cancellationToken);
        TracePhase(trace, request.EntryAddress, "ssa", clock);
        if (willSpecialize)
        {
            request = Specialize(unit, request, cancellationToken);
            if (ssa is ISpecializableSsaStage finalSsa
                && unit.Machine is not null
                && unit.Ssa is { HasUntombstonedForwardedSlots: true })
            {
                // 仅当本次确实存在未置空的栈槽转发时重跑最终 SSA，避免 95% 未转发方法白白重建整套 SSA 与 Origin 缓存。
                unit.Ssa = finalSsa.Build(unit.Machine, cancellationToken, tombstoneForwarded: true, includePartitionedMemory: false);
            }
        }

        specialized = HasActiveSubstitutions(request.FactContext as MachineAnalysisContext);
        TracePhase(trace, request.EntryAddress, "specialize", clock);
        request = Unmerge(unit, request, cancellationToken);
        if (unit.Machine is not null)
        {
            CopyDiagnostics(unit.Machine.Diagnostics, unit.Diagnostics);
        }

        if (unit.Ssa is not null)
        {
            CopyDiagnostics(unit.Ssa.Diagnostics, unit.Diagnostics);
        }

        TracePhase(trace, request.EntryAddress, "unmerge", clock);

        if (unit.Ssa is null)
        {
            return new MethodAnalysisResult(
                unit,
                new CSharpEmission(string.Empty, string.Empty, "{}", "[]"));
        }

        cancellationToken.ThrowIfCancellationRequested();
        if (unit.Ssa.PartitionedMemory is null)
        {
            var ssaCfg = Analysis.ControlFlowGraph.FromSsa(unit.Ssa);
            unit.Ssa.PartitionedMemory = Analysis.BytePartitionedMemorySsa.Build(
                unit.Ssa,
                ssaCfg,
                Analysis.DominanceAnalysis.Compute(ssaCfg),
                unit.Ssa.StackAnalysis);
        }

        unit.Semantic = semantic.Lower(unit.Ssa, request, cancellationToken);
        CopyDiagnostics(unit.Semantic.Diagnostics, unit.Diagnostics);
        TracePhase(trace, request.EntryAddress, "semantic", clock);

        if (!structure)
        {
            return new MethodAnalysisResult(
                unit,
                new CSharpEmission(string.Empty, string.Empty, "{}", "[]"));
        }

        return FinishStructureAndEmit(
            new MethodAnalysisResult(unit, new CSharpEmission(string.Empty, string.Empty, "{}", "[]")),
            request,
            cancellationToken,
            trace,
            clock);
    }

    private MethodAnalysisResult FinishStructureAndEmit(
        MethodAnalysisResult semanticOnly,
        MethodAnalysisRequest request,
        CancellationToken cancellationToken,
        bool? traceOverride = null,
        Stopwatch? clock = null)
    {
        var unit = semanticOnly.Unit;
        if (unit.Semantic is null)
        {
            return semanticOnly;
        }

        var trace = traceOverride ?? Environment.GetEnvironmentVariable("IL2CPP_TRACE_PHASES") == "1";
        clock ??= Stopwatch.StartNew();

        cancellationToken.ThrowIfCancellationRequested();
        unit.Structured = structuring.Structure(unit.Semantic, cancellationToken);
        foreach (var diagnostic in unit.Structured.Diagnostics)
        {
            unit.Diagnostics.Add(diagnostic);
        }

        TracePhase(trace, request.EntryAddress, "structure", clock);

        cancellationToken.ThrowIfCancellationRequested();
        var emission = emitter.Emit(unit.Structured);

        // 诊断（默认关，IL2CPP_DUMP_EMIT=1）：同一棵树、两个发射入口的文本对照。
        // 导出走 EmitBody，native-decompile 走 Emit(...).Source；两者若不同，差异点就是
        // 导出残差的成因（跨游戏生效）。
        if (Environment.GetEnvironmentVariable("IL2CPP_DUMP_EMIT") == "1")
        {
            Console.Error.WriteLine(
                "[emitbody " + unit.Method + "]\n"
                + CSharpEmitter.EmitBody(unit.Structured).Body.ToFullString());
            Console.Error.WriteLine("[emitsrc]\n" + emission.Source);
        }
        TracePhase(trace, request.EntryAddress, "emit", clock);
        return new MethodAnalysisResult(unit, emission);
    }

    /// <summary>
    /// 轮数只是兜底：每一轮必须真的多出块（否则停），总量由指令 / 块数预算管。多层合并（Entities 生成的八百个 case 的注册表：
    /// 尾巴按结构体大小、按类、按是否判空一层层并）一轮只能拆互不相干的几处，要十几轮才拆到底——以前封顶 12 轮，差一轮时最后一层就留成一句写错的共用尾巴。
    /// </summary>
    private const int MaximumUnmergeRounds = 64;

    private static readonly bool UnmergeDisabled = Environment.GetEnvironmentVariable("IL2CPP_NO_UNMERGE") == "1";

    private static readonly bool UnmergeTraced = Environment.GetEnvironmentVariable("IL2CPP_TRACE_UNMERGE") is "1" or "2";

    /// <summary>
    /// 被编译器合并掉的尾巴拆回各前驱（docs/ORIGIN_ENGINE.md §9）：在刚建出的 SSA 上找「各路是不同的类 / 方法常量」的汇合，
    /// 带着方案重新提升、重建 SSA，一层一层拆到没有为止。之后的所有阶段看到的就是没合并过的代码。
    /// 新增的指令总量有上限（原方法的若干倍，另有绝对上限）；一轮什么都没拆动就停。
    /// </summary>
    private const int MaximumSpecializeRounds = 24;

    private static readonly bool SpecializeDisabled = Environment.GetEnvironmentVariable("IL2CPP_NO_SPECIALIZE") == "1";

    private static readonly bool SpecializeTraced = Environment.GetEnvironmentVariable("IL2CPP_TRACE_SPECIALIZE") == "1";

    /// <summary>
    /// 按运行时事实特化（<see cref="Analysis.Specialization.RuntimeSpecializer"/>）：在刚建出的 SSA 上找「读到的是常数」「条件有定论」
    /// 「定长的块拷贝」的指令，带着替换重新提升、重建 SSA，一轮一轮到没有新的为止（一轮的常数让下一轮的条件、长度变成已知）。
    /// 之后的所有阶段看到的就是特化过的代码。
    /// </summary>
    /// <summary>
    /// 试着并进来的体里还有定不下来的分支 / 间接调用（<paramref name="unsettled"/>）：那个函数的行为不只由运行时结构的内容决定，
    /// 那次并入收回（连同它下面的全部替换），调用点记下「试过了」。没有要收回的就返回原方案本身。
    /// </summary>
    /// <summary>收回并入之后从头再定，最多这么多次；再多就不重新计轮，轮数用完为止。</summary>
    private const int MaximumSpecializeRestarts = 8;

    private static System.Collections.Immutable.ImmutableDictionary<ulong, Disassembly.InstructionSubstitution> WithoutUnsettledFlows(
        System.Collections.Immutable.ImmutableDictionary<ulong, Disassembly.InstructionSubstitution> plan,
        HashSet<ulong> unsettled,
        string method)
    {
        var withdrawn = new HashSet<ulong>();
        foreach (var site in unsettled)
        {
            for (ulong? at = site; at is { } current; at = Disassembly.InstructionSubstitutions.ParentSite(current))
            {
                if (plan.TryGetValue(current, out var holder) && holder is Disassembly.InstructionSubstitution.InlinedFlow)
                {
                    withdrawn.Add(current);
                    break;
                }
            }
        }

        // 并入带控制流的体后，体内部一条指令也没特化（一个元数据分支 / 常量读也没定出来）：并入没有收益，同样收回。
        foreach (var (site, holder) in plan)
        {
            if (holder is Disassembly.InstructionSubstitution.InlinedFlow
                && !plan.Keys.Any(key => key != site && Disassembly.InstructionSubstitutions.IsWithin(key, site)))
            {
                withdrawn.Add(site);
            }
        }

        foreach (var site in withdrawn)
        {
            if (!plan.TryGetValue(site, out var holder) || holder is not Disassembly.InstructionSubstitution.InlinedFlow flow)
            {
                continue;
            }

            plan = plan
                .RemoveRange(plan.Keys.Where(key => Disassembly.InstructionSubstitutions.IsWithin(key, site)).ToArray())
                .Add(site, new Disassembly.InstructionSubstitution.Declined(flow.Target));
            if (SpecializeTraced)
            {
                Console.Error.WriteLine($"[specialize] {method}：收回 0x{site:X} 处对 0x{flow.Target:X} 的并入");
            }
        }

        return plan;
    }

    private static bool HasActiveSubstitutions(MachineAnalysisContext? context) =>
        context is not null
        && context.Substitutions.Values.Any(substitution => substitution is not Disassembly.InstructionSubstitution.Declined);

    private MethodAnalysisRequest Specialize(MethodUnit unit, MethodAnalysisRequest request, CancellationToken cancellationToken)
    {
        if (SpecializeDisabled
            || semantic is not ISemanticPlanningStage planner
            || request.FactContext is not MachineAnalysisContext context
            || unit.Machine is null
            || unit.Ssa is null)
        {
            return request;
        }

        var baselineMachine = unit.Machine;
        var baselineSsa = unit.Ssa;
        var baselineContext = context;
        var alignment = (ulong)Math.Max(1, request.Abi.InstructionAlignment);
        var restarts = 0;
        // 换不成寄存器搬运的访存（替换时才知道）：规划方据此把它们所在的组留在内存里。这是指令本身的事，重来时也留着。
        var keptInMemory = new HashSet<ulong>();
        for (var round = 0; round < MaximumSpecializeRounds + 4; round++)
        {
            cancellationToken.ThrowIfCancellationRequested();
            var addresses = new Dictionary<Ir.OperationId, ulong>();
            foreach (var block in unit.Machine.Blocks.Values)
            {
                foreach (var operation in block.Operations)
                {
                    // 方案的键是指令的身份：展开出来的指令用它在展开树上的身份，解码出来的用地址。
                    if (operation.Attributes.TryGetValue("site", out var site)
                        && ulong.TryParse(site, System.Globalization.NumberStyles.None, System.Globalization.CultureInfo.InvariantCulture, out var identity))
                    {
                        addresses[operation.Id] = identity;
                    }
                    else if (Disassembly.InstructionSubstitutions.IsSiteAddress(operation.Address) && operation.Address % alignment == 0)
                    {
                        addresses[operation.Id] = operation.Address;
                    }
                }
            }

            // 帧格提升用的伪寄存器接着已有方案用到的最大号往后排：不同轮提升的两组读写不共用一颗。
            var cellRegister = Analysis.Specialization.FrameCellPromotion.FirstRegister;
            foreach (var substitution in context.Substitutions.Values)
            {
                if (substitution is Disassembly.InstructionSubstitution.PromotedAccess promoted)
                {
                    foreach (var register in promoted.Registers)
                    {
                        cellRegister = Math.Max(cellRegister, register + 1);
                    }
                }
            }

            var unsettled = new HashSet<ulong>();
            var found = planner.PlanSpecialization(
                unit.Ssa,
                operation => addresses.TryGetValue(operation.SourceOperation, out var address) ? address : null,
                HasActiveSubstitutions(context),
                request.Origins,
                cellRegister,
                unsettled,
                keptInMemory);
            var merged = context.Substitutions;
            if (round >= MaximumSpecializeRounds)
            {
                // 轮数用完了还没收敛：不再加新的，只把还没定下来的并入收回。
                found = System.Collections.Immutable.ImmutableDictionary<ulong, Disassembly.InstructionSubstitution>.Empty;
            }

            foreach (var (address, substitution) in found)
            {
                if (!merged.ContainsKey(address)
                    && (!Disassembly.InstructionSubstitutions.IsSiteAddress(address) || address % alignment == 0))
                {
                    merged = merged.Add(address, substitution);
                }
            }

            if (merged.Count == context.Substitutions.Count)
            {
                // 收敛了。试着并进来的体里还有定不下来的分支 / 间接调用：那个函数的行为不只由运行时结构的内容决定，这次并入收回
                // （连同它下面的全部替换），调用点记下「试过了」，再来一轮。
                var kept = WithoutUnsettledFlows(merged, unsettled, request.Method.Name);
                if (ReferenceEquals(kept, merged))
                {
                    break;
                }

                // 别处的结论（提升的帧格、判定的分支、读出的常量）可能正是靠并进来的体得出的：体收回了，它们的依据也没了。
                // 全部作废，只留「这个调用点试过了」的记号，从头再定一遍（轮数重新计，重来的次数有上限）。
                merged = kept.RemoveRange(kept
                    .Where(pair => pair.Value is not Disassembly.InstructionSubstitution.Declined)
                    .Select(pair => pair.Key)
                    .ToArray());
                if (restarts++ < MaximumSpecializeRestarts)
                {
                    round = -1;
                    // 若只剩 Declined 标记（无生效替换），直接恢复进入特化前的基线 Machine/SSA，避免无意义的重提升与重构 SSA。
                    if (!merged.Values.Any(substitution => substitution is not Disassembly.InstructionSubstitution.Declined))
                    {
                        context = context with { Substitutions = merged };
                        request = request with { FactContext = context };
                        unit.Machine = baselineMachine;
                        unit.Ssa = baselineSsa;
                        continue;
                    }
                }
                else
                {
                    // 重启次数耗尽：直接回退基线 Machine/SSA 并保留 Declined/基线上下文，不再冗余执行 machine.Analyze / ssa.Build。
                    unit.Machine = baselineMachine;
                    unit.Ssa = baselineSsa;
                    request = request with { FactContext = baselineContext with { Substitutions = merged } };
                    unit.Diagnostics.Info("SPEC_RESTART_LIMIT", $"特化重启达到上限（{MaximumSpecializeRestarts} 次），已终止并回退基线。");
                    break;
                }
            }

            if (SpecializeTraced)
            {
                Console.Error.WriteLine($"[specialize] {request.Method.Name} 第 {round + 1} 轮：新增 {merged.Count - context.Substitutions.Count} 处，共 {merged.Count} 处");
            }

            context = context with { Substitutions = merged };
            request = request with { FactContext = context };
            unit.Machine = machine.Analyze(request, cancellationToken);
            if (unit.Machine.UnappliedPromotionSites.Count > 0)
            {
                // 方案里有没生效的帧格提升（这份机器码里它们还是访存）：从方案里收回，方案说的就是机器码里有的；
                // 换不成的那几条记下来，下一轮规划时它们所在的组留在内存里，同组之外被连带的可以重新提。
                keptInMemory.UnionWith(unit.Machine.UnpromotableSites);
                context = context with { Substitutions = context.Substitutions.RemoveRange(unit.Machine.UnappliedPromotionSites) };
                request = request with { FactContext = context };
            }

            unit.Ssa = ssa is ISpecializableSsaStage specializingSsa
                ? specializingSsa.Build(unit.Machine, cancellationToken, tombstoneForwarded: false, includePartitionedMemory: false)
                : ssa.Build(unit.Machine, cancellationToken);
        }

        return request;
    }

    private MethodAnalysisRequest Unmerge(MethodUnit unit, MethodAnalysisRequest request, CancellationToken cancellationToken)
    {
        if (UnmergeDisabled
            || semantic is not ISemanticPlanningStage planner
            || request.FactContext is not MachineAnalysisContext context
            || unit.Machine is null
            || unit.Ssa is null)
        {
            return request;
        }

        var original = unit.Machine.AccountedInstructionCount;
        var ceiling = Math.Min(Math.Max(4096, original * 8), 400_000);
        for (var round = 0; round < MaximumUnmergeRounds; round++)
        {
            cancellationToken.ThrowIfCancellationRequested();
            var size = unit.Machine.AccountedInstructionCount;
            var blocks = unit.Machine.Blocks.Count;
            if (planner.PlanUnmerge(unit.Ssa, ceiling - size, Disassembly.TailUnmerging.MaximumOrdinal - blocks, request.Origins) is not { } plan)
            {
                break;
            }

            var next = request with { FactContext = context with { Unmerge = context.Unmerge.Add(plan) } };
            var lifted = machine.Analyze(next, cancellationToken);
            if (UnmergeTraced)
            {
                Console.Error.WriteLine($"[unmerge] {request.Method.Name} 第 {round + 1} 轮：{plan.Splits.Length} 处，块 {blocks} → {lifted.Blocks.Count}，指令 {size} → {lifted.AccountedInstructionCount}（上限 {ceiling}）");
            }

            if (lifted.Blocks.Count == blocks)
            {
                // 方案对不上图（一处都没拆动）：留着上一份。
                break;
            }

            request = next;
            context = (MachineAnalysisContext)next.FactContext!;
            unit.Machine = lifted;
            unit.Ssa = ssa is ISpecializableSsaStage unmergeSsa
                ? unmergeSsa.Build(lifted, cancellationToken, tombstoneForwarded: true, includePartitionedMemory: false)
                : ssa.Build(lifted, cancellationToken);
        }

        return request;
    }

    private static void TracePhase(bool enabled, ulong address, string phase, Stopwatch clock)
    {
        if (!enabled)
        {
            return;
        }

        Console.Error.WriteLine(
            $"[phase {phase} 0x{address:X}] {clock.ElapsedMilliseconds}ms");
        Console.Error.Flush();
        clock.Restart();
    }

    private static void CopyDiagnostics(DiagnosticBag source, DiagnosticBag target)
    {
        foreach (var diagnostic in source.Items)
        {
            target.Add(diagnostic);
        }
    }
}
