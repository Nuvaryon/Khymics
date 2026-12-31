using System.Diagnostics;
using System.Runtime.CompilerServices;
using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using Khymics.Decompiler.Semantics.JointSolver;

namespace Khymics.Decompiler.Pipeline.Stages;

/// <summary>
/// 阶段化语义分析管线显式上下文（零 <c>[ThreadStatic]</c>）：
/// 承载单次方法分析期间的解析器集合、实时 <see cref="BytePartitionedMemorySsa"/>、贯穿全管线的共享
/// <see cref="IncrementalJointWorklist"/> 与调试追踪钩子，供 5 个声明式收敛阶段共享。
/// </summary>
internal sealed class SemanticPipelineContext
{
    public const int MaxExpressionDepth = UnifiedJointSolver.MaxExpressionDepth;

    private static readonly HashSet<string> SkippedEngines =
        (Environment.GetEnvironmentVariable("IL2CPP_ENGINE_SKIP") ?? string.Empty)
            .Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries)
            .ToHashSet(StringComparer.OrdinalIgnoreCase);

    public static readonly bool EnginesEnabled =
        !string.Equals(Environment.GetEnvironmentVariable("IL2CPP_ENGINES"), "off", StringComparison.OrdinalIgnoreCase);

    private readonly Stopwatch _clock = Stopwatch.StartNew();
    private readonly bool _tracePhases = Environment.GetEnvironmentVariable("IL2CPP_TRACE_PHASES") == "1";
    private readonly int? _tracedLocal = int.TryParse(Environment.GetEnvironmentVariable("IL2CPP_TRACE_LOCAL"), out var id) ? id : null;
    private readonly HashSet<string>? _dumpStages;
    private readonly bool _traceDefUse = Environment.GetEnvironmentVariable("IL2CPP_TRACE_DEFUSE") == "1";
    private readonly MovedReadAudit? _movedReads = Environment.GetEnvironmentVariable("IL2CPP_TRACE_MOVEDREADS") == "1" ? new MovedReadAudit() : null;
    private readonly string? _callSignature = Environment.GetEnvironmentVariable("IL2CPP_TRACE_CALLSIG") is { Length: > 0 } sig ? sig : null;
    private readonly Dictionary<string, string> _lastSignatures = new(StringComparer.Ordinal);
    private HashSet<int>? _undefinedBefore;
    private string? _renderedBefore;
    private SemanticMethod? _latest;
    private IncrementalJointWorklist? _sharedWorklist;
    private List<DecompilerDiagnostic>? _jointDiagnostics;

    public SemanticPipelineContext(
        SsaMethod ssa,
        MethodAnalysisRequest request,
        IInstanceFieldLookup? fieldLookup,
        IInlinedGetterLookup? getters,
        IAbiLayoutClassifier? abi,
        IConstantMemoryReader? constants,
        IVirtualDispatchResolver? dispatchResolver,
        IClosureMethodResolver? closures,
        IDelegateSignatureLookup? delegateSignatures,
        JumpTableRegistry? jumpTables,
        ICalleeOutliningFacts? callees,
        CancellationToken cancellationToken)
    {
        Ssa = ssa;
        Request = request;
        FieldLookup = fieldLookup;
        Getters = getters;
        Abi = abi;
        Constants = constants;
        DispatchResolver = dispatchResolver;
        Closures = closures;
        DelegateSignatures = delegateSignatures;
        JumpTables = jumpTables;
        Callees = callees;
        MemorySsa = ssa.PartitionedMemory;
        CancellationToken = cancellationToken;

        var dumpStage = Environment.GetEnvironmentVariable("IL2CPP_TRACE_SEMANTIC");
        _dumpStages = dumpStage is { Length: > 0 }
            ? dumpStage.Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries).ToHashSet(StringComparer.Ordinal)
            : null;
    }

    public SsaMethod Ssa { get; }

    public MethodAnalysisRequest Request { get; }

    public IInstanceFieldLookup? FieldLookup { get; }

    public IInlinedGetterLookup? Getters { get; }

    public IAbiLayoutClassifier? Abi { get; }

    public IConstantMemoryReader? Constants { get; }

    public IVirtualDispatchResolver? DispatchResolver { get; }

    public IClosureMethodResolver? Closures { get; }

    public IDelegateSignatureLookup? DelegateSignatures { get; }

    public JumpTableRegistry? JumpTables { get; }

    public ICalleeOutliningFacts? Callees { get; }

    public BytePartitionedMemorySsa? MemorySsa { get; }

    public CancellationToken CancellationToken { get; }

    public IReadOnlyDictionary<int, long> OwnFrameReads { get; set; } = new Dictionary<int, long>();

    public IReadOnlySet<int> PendingCallArguments { get; set; } = new HashSet<int>();

    public int InterfaceFastPathsFolded { get; set; }

    public static bool Engine(string name) => EnginesEnabled && !SkippedEngines.Contains(name);

    public JointConvergenceOptions CreateConvergenceOptions(
        int maxRounds = UnifiedJointSolver.DefaultMaxRounds,
        bool includeFirstWord = false,
        bool finalizeLateReturns = false,
        bool includeHfaPacking = true,
        bool projectCompoundParts = true,
        bool includeHfaReturnUses = false,
        bool includeRegisterValueReconstruction = false,
        bool includeTypeAndAccess = true,
        bool includeCursorSubstitution = false,
        bool includeDispatchAndFgs = true,
        bool includeRuntimeStructures = false,
        bool includeUndefinedMethodInfoArgs = false,
        bool includeExactTypeTests = false,
        bool includeOccurrenceTypeFlow = false,
        bool includeStackForwarding = true,
        bool includeFrameRecovery = false,
        bool includeTypeHandlesAndBoxes = true,
        bool useCatchFact = false,
        bool exactLoads = true) =>
        new(
            Fields: FieldLookup,
            Abi: Abi,
            DispatchResolver: DispatchResolver,
            DelegateSignatures: DelegateSignatures,
            Constants: Constants,
            MemorySsa: MemorySsa,
            OwnFrameReads: OwnFrameReads,
            JumpTables: JumpTables,
            MaxRounds: maxRounds,
            IncludeFirstWord: includeFirstWord,
            FinalizeLateReturns: finalizeLateReturns,
            IncludeHfaPacking: includeHfaPacking,
            ProjectCompoundParts: projectCompoundParts,
            IncludeHfaReturnUses: includeHfaReturnUses,
            IncludeRegisterValueReconstruction: includeRegisterValueReconstruction,
            IncludeTypeAndAccess: includeTypeAndAccess,
            IncludeCursorSubstitution: includeCursorSubstitution,
            IncludeDispatchAndFgs: includeDispatchAndFgs,
            IncludeRuntimeStructures: includeRuntimeStructures && Engine("runtime"),
            IncludeUndefinedMethodInfoArgs: includeUndefinedMethodInfoArgs,
            IncludeExactTypeTests: includeExactTypeTests,
            IncludeOccurrenceTypeFlow: includeOccurrenceTypeFlow,
            IncludeStackForwarding: includeStackForwarding,
            IncludeFrameRecovery: includeFrameRecovery,
            IncludeTypeHandlesAndBoxes: includeTypeHandlesAndBoxes,
            UseCatchFact: useCatchFact,
            ExactLoads: exactLoads,
            CancellationToken: CancellationToken);

    public void TraceBanner(SemanticMethod raw)
    {
        if (!_tracePhases)
        {
            return;
        }

        Console.Error.WriteLine(
            $"[semantic lower 0x{Request.EntryAddress:X}] {_clock.ElapsedMilliseconds}ms blocks={raw.Blocks.Count}");
        Console.Error.Flush();
        _clock.Restart();
    }

    public void Trace(string name, SemanticMethod? current = null)
    {
        CancellationToken.ThrowIfCancellationRequested();
        if (_callSignature is not null && current is not null)
        {
            var index = 0;
            foreach (var node in current.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
            {
                if (node is not (SemanticExpression.Call or SemanticExpression.NewObject))
                {
                    continue;
                }

                var text = SemanticDump.Expression(node);
                if (!text.Contains(_callSignature, StringComparison.Ordinal))
                {
                    continue;
                }

                var types = node switch
                {
                    SemanticExpression.Call call => call.ParameterTypes,
                    SemanticExpression.NewObject created => created.ParameterTypes,
                    _ => default
                };
                var signature = types.IsDefault ? "（无形参类型）" : string.Join(", ", types.Select(SemanticDump.Type));
                var key = $"#{index++}";
                if (!_lastSignatures.TryGetValue(key, out var previous) || previous != signature)
                {
                    _lastSignatures[key] = signature;
                    Console.Error.WriteLine($"[callsig {name}] {key} ({signature}) :: {(text.Length > 200 ? text[..200] : text)}");
                }
            }
        }

        if (StageHits.Enabled && current is not null)
        {
            var rendered = SemanticDump.Render(current);
            StageHits.Note(name, _renderedBefore is not null && rendered != _renderedBefore);
            _renderedBefore = rendered;
        }

        _latest = current ?? _latest;
        if (_traceDefUse && current is not null)
        {
            var undefined = SemanticDefUse.UndefinedReads(current);
            if (_undefinedBefore is not null)
            {
                var introduced = undefined.Except(_undefinedBefore).Order().ToArray();
                if (introduced.Length > 0)
                {
                    Console.Error.WriteLine(
                        $"[defuse] {current.Method} stage={name} introduced=[{string.Join(",", introduced.Take(8))}]");
                }
            }

            _undefinedBefore = undefined;
        }

        if (_movedReads is not null && current is not null)
        {
            foreach (var finding in _movedReads.Check(name, current))
            {
                Console.Error.WriteLine(finding);
            }
        }

        if (_dumpStages is not null && _latest is not null
            && (_dumpStages.Contains("all") || _dumpStages.Contains(name)))
        {
            Console.Error.WriteLine($"[semantic-dump {name}]\n{SemanticDump.Render(_latest)}");
        }

        if (current is not null)
        {
            GuardExpressionDepth(name, current);
        }

        if (_tracedLocal is { } id && _latest is not null)
        {
            var statements = _latest.Blocks.SelectMany(block => block.Statements).ToArray();
            var type = statements
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>()
                .FirstOrDefault(local => local.Id == id)?.Type;
            var definitions = statements
                .OfType<SemanticStatement.Assign>()
                .Where(assign => assign.Target is SemanticExpression.Local local && local.Id == id)
                .Select(assign => string.Join(
                    " ",
                    SemanticExpressionWalk.All(assign.Value).Select(item => item switch
                    {
                        SemanticExpression.Field field => "Field:" + field.Key.Name,
                        SemanticExpression.Call call => "Call:" + call.DisplayName,
                        SemanticExpression.RuntimeIntrinsic intrinsic => "Intrinsic:" + intrinsic.Name,
                        SemanticExpression.Local local => "Local#" + local.Id,
                        SemanticExpression.Constant constant => "Const=" + constant.Value,
                        _ => item.GetType().Name
                    })));
            Console.Error.WriteLine(
                $"[semantic {name}] local#{id} : {(type is null ? "-" : SemanticDump.Type(type))} = {string.Join(" | ", definitions)}");
        }

        if (!_tracePhases)
        {
            return;
        }

        Console.Error.WriteLine($"[semantic {name} 0x{Request.EntryAddress:X}] {_clock.ElapsedMilliseconds}ms");
        Console.Error.Flush();
        _clock.Restart();
    }

    public static void TraceStage(string name, SemanticMethod method)
    {
        var filter = Environment.GetEnvironmentVariable("IL2CPP_TRACE_SEMANTIC");
        if (filter is not { Length: > 0 })
        {
            return;
        }

        var names = filter.Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries);
        if (!names.Contains("all", StringComparer.Ordinal) && !names.Contains(name, StringComparer.Ordinal))
        {
            return;
        }

        Console.Error.WriteLine($"[semantic-dump {name}]\n{SemanticDump.Render(method)}");
    }

    public static void GuardExpressionDepth(string stage, SemanticMethod method)
    {
        var depth = SemanticExpressionWalk.MaxDepth(method);
        if (depth > MaxExpressionDepth)
        {
            throw new InvalidOperationException(
                $"表达式嵌套深度失控：{stage} 之后最深 {depth} 层（上限 {MaxExpressionDepth}）");
        }
    }

    public IncrementalJointWorklist AcquireWorklist(SemanticMethod method)
    {
        if (_sharedWorklist is null)
        {
            _sharedWorklist = new IncrementalJointWorklist(method);
            return _sharedWorklist;
        }

        // 即使方法引用相同，符号表和异常落点也可能已更新。
        _sharedWorklist.Commit(method);
        return _sharedWorklist;
    }

    public void CaptureOwnFrameReadFloors(SemanticMethod method) =>
        OwnFrameReads = JointFrameSlotSolver.CaptureOwnFrameReadFloors(method);

    public static SemanticMethod RemoveStackProtector(SemanticMethod method) =>
        JointFrameSlotSolver.RemoveStackProtector(method);

    public SemanticMethod SolveEarlyWideAndCapturedFrameSlots(SemanticMethod method)
    {
        var worklist = AcquireWorklist(method);
        JointFrameSlotSolver.ApplyEarlyWideAndCapturedArguments(worklist, FieldLookup, OwnFrameReads);
        return worklist.Current;
    }

    private IncrementalJointWorklist WorklistForSolve(SemanticMethod method) =>
        _sharedWorklist ??= new IncrementalJointWorklist(method);

    public SemanticMethod SolveDomains(SemanticMethod method, JointDomain domains,
        JointConvergenceOptions options, [CallerFilePath] string stageFile = "") =>
        ReportTermination(UnifiedJointSolver.SolveDomains(method, options, WorklistForSolve(method), domains),
            stageFile, domains.ToString()).Method;

    public SemanticMethod SolveChecks(SemanticMethod method, bool includeStores = false,
        [CallerFilePath] string stageFile = "") =>
        SolveDomains(method, includeStores ? JointDomain.Checks : JointDomain.ImplicitChecks,
            CreateConvergenceOptions(), stageFile);

    public SemanticMethod SolveCollections(SemanticMethod method) =>
        SolveDomains(method, JointDomain.Collections, CreateConvergenceOptions());

    public SemanticMethod SolveReceiverSignatures(SemanticMethod method, bool recordedOnly = false,
        [CallerFilePath] string stageFile = "") =>
        SolveDomains(method, recordedOnly ? JointDomain.RecordedInstances : JointDomain.ReceiverSignatures,
            CreateConvergenceOptions(), stageFile);

    public SemanticMethod NormalizeEarlyDispatchGuardsAndRectArrays(SemanticMethod method)
    {
        var worklist = AcquireWorklist(method);
        JointDispatchProtocolSolver.NormalizeRectangularAllocationsAndGuards(
            worklist,
            FieldLookup as IStaticFieldLookup,
            out var fastPathsFolded);
        if (fastPathsFolded > 0)
        {
            InterfaceFastPathsFolded += fastPathsFolded;
        }

        return worklist.Current;
    }

    public SemanticMethod SolveDispatchProtocolStep(
        SemanticMethod method,
        bool includeTypeHandlesAndBoxes = false,
        bool includeFgsValues = false,
        bool includeRuntimeStructures = false,
        bool includeUndefinedMethodInfoArgs = false,
        bool includeExactTypeTests = false,
        bool includeOccurrenceTypeFlow = false)
    {
        var options = CreateConvergenceOptions(includeTypeHandlesAndBoxes: includeTypeHandlesAndBoxes,
            includeRuntimeStructures: includeRuntimeStructures,
            includeUndefinedMethodInfoArgs: includeUndefinedMethodInfoArgs,
            includeExactTypeTests: includeExactTypeTests, includeOccurrenceTypeFlow: includeOccurrenceTypeFlow)
            with { IncludeFgsValues = includeFgsValues };
        return SolveDomains(method, UnifiedJointSolver.DispatchDomains(options), options);
    }

    public UnifiedJointSolveResult SolveJointConvergence(
        SemanticMethod method,
        JointConvergenceOptions options,
        [CallerFilePath] string stageFile = "") =>
        ReportTermination(
            UnifiedJointSolver.SolveFullConvergence(method, options, WorklistForSolve(method)),
            stageFile, "全域");

    public UnifiedJointSolveResult SolveCoreFourDomain(
        SemanticMethod method,
        bool includeFirstWord = true,
        bool finalizeLateReturns = false,
        [CallerFilePath] string stageFile = "") =>
        ReportTermination(
            UnifiedJointSolver.Solve(
                method,
                FieldLookup,
                Abi,
                MemorySsa,
                includeFirstWord,
                finalizeLateReturns,
                WorklistForSolve(method),
                CancellationToken),
            stageFile, "核心四域");

    public SemanticMethod SolveRewrite(
        SemanticMethod method,
        Func<SemanticMethod, SemanticMethod> rewrite,
        string scope,
        [CallerFilePath] string stageFile = "") =>
        ReportTermination(UnifiedJointSolver.SolveRewrite(method, rewrite, WorklistForSolve(method),
            CancellationToken), stageFile, scope).Method;

    private UnifiedJointSolveResult ReportTermination(UnifiedJointSolveResult result, string stageFile, string scope)
    {
        if (result.Termination == JointSolveTermination.FixedPoint)
        {
            return result;
        }

        var reason = result.Termination switch
        {
            JointSolveTermination.RoundLimit => "已达轮次上限",
            JointSolveTermination.ExpressionDepthLimit => $"表达式深度超过 {MaxExpressionDepth} 层",
            JointSolveTermination.RewriteCycle => $"发现周期为 {result.CycleLength} 轮的重复改写",
            _ => throw new ArgumentOutOfRangeException(nameof(result))
        };
        var stage = Path.GetFileNameWithoutExtension(stageFile);
        var phase = result.Rounds == 0 ? "输入" : $"第 {result.Rounds} 轮";
        var diagnostic = new DecompilerDiagnostic(
            result.DiagnosticCode, DiagnosticSeverity.Warning,
            $"{stage} 的{scope}联立求解{phase}{reason}，尚未达到不动点。", Request.EntryAddress);
        (_jointDiagnostics ??= []).Add(diagnostic);
        result.Method.Diagnostics.Add(diagnostic);
        return result;
    }

    // 后续阶段可能重建方法或回滚到之前的实例，按诊断实例补回未随方法传递的记录。
    public void AttachJointDiagnostics(SemanticMethod method)
    {
        if (_jointDiagnostics is null)
        {
            return;
        }

        var existing = method.Diagnostics.Items;
        foreach (var diagnostic in _jointDiagnostics)
        {
            if (!existing.Contains(diagnostic, ReferenceEqualityComparer.Instance))
            {
                method.Diagnostics.Add(diagnostic);
            }
        }
    }

    public SemanticMethod SolveFrameSlots(
        SemanticMethod method,
        bool includeStackForwarding = true,
        bool includeFrameRecovery = false,
        bool includeFrameCopies = false,
        bool forwardOnlyFrameCopies = false,
        bool dropDeadFrameCopyStores = false,
        bool includePassedByValueRecovery = false,
        bool includeDeadFrameStoreClean = false,
        bool includeFramePromotion = false,
        bool boundHandedOutReads = false)
    {
        var domains = JointDomain.None;
        if (includeFrameCopies && Engine("framebytes")) domains |= JointDomain.FrameCopies;
        if (includeStackForwarding) domains |= JointDomain.Forward;
        if (includeFrameRecovery) domains |= JointDomain.Recover;
        if (includePassedByValueRecovery) domains |= JointDomain.ByValue;
        if (includeDeadFrameStoreClean) domains |= JointDomain.DeadStores;
        if (includeFramePromotion && Engine("frame")) domains |= JointDomain.Promote;
        return SolveDomains(method, domains, CreateConvergenceOptions() with
        {
            BoundHandedOutReads = boundHandedOutReads,
            ForwardOnlyFrameCopies = forwardOnlyFrameCopies,
            DropDeadFrameCopyStores = dropDeadFrameCopyStores
        });
    }

    public SemanticMethod FoldLeftoverHfaLanes(SemanticMethod method, out int retypedFrameSpills)
    {
        var worklist = AcquireWorklist(method);
        JointBitSliceAndHfaSolver.FoldLeftoverHfaLanes(
            worklist,
            Abi,
            FieldLookup as IValueTypePartLookup,
            out retypedFrameSpills);
        return worklist.Current;
    }

    public SemanticMethod SweepDeadCodeIncremental(SemanticMethod method)
    {
        var worklist = AcquireWorklist(method);
        JointDeadCodeSolver.SweepIncremental(worklist);
        return worklist.Current;
    }

    // Dead landing-pad copies can expose equivalent handlers. Removing a guard in
    // turn may invalidate liveness, so both domains use the same worklist.
    public SemanticMethod SweepDeadCodeFinal(SemanticMethod method) =>
        SolveDomains(method, JointDomain.FinalCleanup, CreateConvergenceOptions());

    public static SemanticMethod PrunePureIfChanged(SemanticMethod before, SemanticMethod after) =>
        ReferenceEquals(before, after)
            ? after
            : IncrementalJointWorklist.PruneDeadPureLocalsIncremental(after).Method;

    public SemanticMethod RecoverIncomingStackArguments(SemanticMethod method)
    {
        var incoming = IncomingStackArgumentFolding.Apply(method, Abi, FieldLookup);
        return incoming.Folded == 0
            ? method
            : IdentityCopyFolding.Apply(incoming.Method).Method;
    }

    public SemanticMethod RefineLocalTypes(SemanticMethod method, bool infer = true, bool unify = true)
    {
        return SolveDomains(method, JointDomain.Locals, CreateConvergenceOptions() with
        {
            InferLocals = infer && Engine("solver"),
            UnifyLocals = unify && Engine("unify")
        });
    }

    public SemanticMethod SolveAccessPaths(
        SemanticMethod method,
        bool includeStores = true,
        bool includeLoads = true,
        bool runSolver = true,
        bool includeCursorSubstitution = false,
        bool exactLoads = true)
    {
        if (FieldLookup is null || !Engine("access"))
        {
            return method;
        }

        var domains = JointDomain.Access | (runSolver ? JointDomain.Locals : JointDomain.None);
        return SolveDomains(method, domains, CreateConvergenceOptions(
            exactLoads: exactLoads,
            includeCursorSubstitution: includeCursorSubstitution && Engine("cursor")) with
        {
            IncludeStores = includeStores,
            IncludeLoads = includeLoads,
            IncludeStackValueCtors = false,
            InferLocals = Engine("solver"),
            UnifyLocals = Engine("unify")
        });
    }

    public (SemanticMethod Method, int SlicedStores, int ResolvedLanes) FoldResidualAccessPaths(
        SemanticMethod method,
        bool sliceLeftoverStores = true,
        bool coalesceCompleteValues = false,
        bool resolveLeftoverLanes = false,
        bool normalizeValueBlockCopies = false,
        bool eliminatePaddingStores = false,
        bool foldPaddingZeroStores = false)
    {
        var worklist = AcquireWorklist(method);
        var (_, slicedStores, resolvedLanes) = JointAccessPathSolver.ApplyFinalResidualCleanup(
            worklist,
            FieldLookup,
            Constants,
            sliceLeftoverStores: sliceLeftoverStores,
            coalesceCompleteValues: coalesceCompleteValues,
            resolveLeftoverLanes: resolveLeftoverLanes,
            normalizeValueBlockCopies: normalizeValueBlockCopies,
            eliminatePaddingStores: eliminatePaddingStores,
            foldPaddingZeroStores: foldPaddingZeroStores);
        return (worklist.Current, slicedStores, resolvedLanes);
    }

    public SemanticMethod DropDeadFrameStoresAndPromote(SemanticMethod method) =>
        SolveFrameSlots(
            method,
            includeStackForwarding: false,
            includeFrameRecovery: false,
            includeDeadFrameStoreClean: true,
            includeFramePromotion: true);
}
