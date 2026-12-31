using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics.JointSolver;

public enum JointSolveTermination
{
    FixedPoint,
    RoundLimit,
    ExpressionDepthLimit,
    RewriteCycle
}

public sealed record UnifiedJointSolveResult(
    SemanticMethod Method,
    int Folded,
    int Rounds)
{
    public JointSolveTermination Termination { get; init; }
    public int CycleLength { get; init; }

    public int Split => Folded;
    public int Promoted => Folded;
    public int Landed => Folded;
    public int Retyped => Folded;
    public int Removed => Folded;
    public int Typed => Folded;

    public void Deconstruct(out SemanticMethod method, out int folded)
    {
        method = Method;
        folded = Folded;
    }

    internal string DiagnosticCode => Termination switch
    {
        JointSolveTermination.RoundLimit => "SEM_JOINT_ROUND_LIMIT",
        JointSolveTermination.ExpressionDepthLimit => "SEM_JOINT_DEPTH_LIMIT",
        JointSolveTermination.RewriteCycle => "SEM_JOINT_REWRITE_CYCLE",
        _ => throw new InvalidOperationException("A fixed point has no failure diagnostic.")
    };
}

/// <summary>
/// 全域联立收敛配置：控制 <see cref="UnifiedJointSolver.SolveFullConvergence"/> 在当前阶段参与联立不动点的抽象子域。
/// </summary>
public sealed record JointConvergenceOptions(
    IInstanceFieldLookup? Fields = null,
    IAbiLayoutClassifier? Abi = null,
    IVirtualDispatchResolver? DispatchResolver = null,
    IDelegateSignatureLookup? DelegateSignatures = null,
    IConstantMemoryReader? Constants = null,
    BytePartitionedMemorySsa? MemorySsa = null,
    IReadOnlyDictionary<int, long>? OwnFrameReads = null,
    JumpTableRegistry? JumpTables = null,
    int MaxRounds = UnifiedJointSolver.DefaultMaxRounds,
    bool IncludeFirstWord = false,
    bool FinalizeLateReturns = false,
    bool IncludeHfaPacking = true,
    bool ProjectCompoundParts = true,
    bool IncludeHfaReturnUses = false,
    bool IncludeRegisterValueReconstruction = false,
    bool IncludeTypeAndAccess = true,
    bool IncludeCursorSubstitution = false,
    bool IncludeDispatchAndFgs = true,
    bool IncludeRuntimeStructures = false,
    bool IncludeUndefinedMethodInfoArgs = false,
    bool IncludeExactTypeTests = false,
    bool IncludeOccurrenceTypeFlow = false,
    bool IncludeStackForwarding = true,
    bool IncludeFrameRecovery = false,
    bool IncludeTypeHandlesAndBoxes = true,
    bool UseCatchFact = false,
    bool ExactLoads = true,
    CancellationToken CancellationToken = default)
{
    public bool IncludeImplicitChecks { get; init; }
    public bool IncludeDeadCode { get; init; } = true;
    internal bool IncludeCollections { get; init; }
    internal bool InferLocals { get; init; } = true;
    internal bool UnifyLocals { get; init; } = true;
    internal bool IncludeFgsValues { get; init; } = true;
    internal bool IncludeStores { get; init; } = true;
    internal bool IncludeLoads { get; init; } = true;
    internal bool IncludeStackValueCtors { get; init; } = true;
    internal bool BoundHandedOutReads { get; init; }
    internal bool ForwardOnlyFrameCopies { get; init; }
    internal bool DropDeadFrameCopyStores { get; init; }
}

/// <summary>
/// 统一 <c>(Base, ByteSpan, BitExpr, TypeLattice)</c> 四域增量脏标记联立不动点求解引擎：
/// 全程共享 <see cref="IncrementalJointWorklist"/> 块级摘要与纪元游标，将栈帧槽、帧拷贝、帧变量恢复、访问路径、
/// 虚派发、运行时协议、位切片、HFA 组装与死代码消除统一收敛于单一不动点引擎。
/// </summary>
public static partial class UnifiedJointSolver
{
    internal const int MaxExpressionDepth = 1024;
    internal const int DefaultMaxRounds = 24;
    private const string MemoryDomainKey = "joint.memory_domain";
    private const string BitSliceDomainKey = "joint.bitslice_domain";

    public static UnifiedJointSolveResult Solve(
        SemanticMethod method,
        IInstanceFieldLookup? fields,
        IAbiLayoutClassifier? abi,
        BytePartitionedMemorySsa? memorySsa = null,
        bool includeFirstWord = true,
        bool finalizeLateReturns = false,
        bool includeDeadCode = true) =>
        Solve(method, fields, abi, memorySsa, includeFirstWord, finalizeLateReturns, sharedWorklist: null, includeDeadCode: includeDeadCode);

    internal static UnifiedJointSolveResult Solve(
        SemanticMethod method,
        IInstanceFieldLookup? fields,
        IAbiLayoutClassifier? abi,
        BytePartitionedMemorySsa? memorySsa,
        bool includeFirstWord,
        bool finalizeLateReturns,
        IncrementalJointWorklist? sharedWorklist,
        CancellationToken cancellationToken = default,
        bool includeDeadCode = true) =>
        Run(
            method,
            new JointConvergenceOptions(
                Fields: fields,
                Abi: abi,
                MemorySsa: memorySsa,
                IncludeFirstWord: includeFirstWord,
                FinalizeLateReturns: finalizeLateReturns,
                IncludeHfaPacking: false,
                IncludeTypeAndAccess: false,
                IncludeStackForwarding: false,
                IncludeDispatchAndFgs: false,
                CancellationToken: cancellationToken)
            {
                IncludeDeadCode = includeDeadCode
            },
            sharedWorklist,
            coreOnly: true);

    public static UnifiedJointSolveResult SolveFullConvergence(
        SemanticMethod method,
        JointConvergenceOptions options) =>
        SolveFullConvergence(method, options, sharedWorklist: null);

    internal static UnifiedJointSolveResult SolveFullConvergence(
        SemanticMethod method,
        JointConvergenceOptions options,
        IncrementalJointWorklist? sharedWorklist) =>
        Run(method, options, sharedWorklist, coreOnly: false);

    internal static UnifiedJointSolveResult SolveFragment(
        SemanticMethod method,
        IInstanceFieldLookup fields,
        FragmentAccessFacts fragment) =>
        Run(method, new JointConvergenceOptions(
            Fields: fields, ExactLoads: false, CancellationToken: DecompilerCancellation.Current),
            sharedWorklist: null, coreOnly: false, fragment: fragment);

    internal static UnifiedJointSolveResult SolveRewrite(
        SemanticMethod method,
        Func<SemanticMethod, SemanticMethod> rewrite,
        IncrementalJointWorklist? sharedWorklist,
        CancellationToken cancellationToken,
        int maxRounds = DefaultMaxRounds,
        bool sweep = false,
        int maxDepth = MaxExpressionDepth) =>
        Run(method, new JointConvergenceOptions(MaxRounds: maxRounds, CancellationToken: cancellationToken),
            sharedWorklist, coreOnly: false, rewrite: rewrite, sweep: sweep, maxDepth: maxDepth);

    private static UnifiedJointSolveResult Run(
        SemanticMethod method,
        JointConvergenceOptions options,
        IncrementalJointWorklist? sharedWorklist,
        bool coreOnly,
        FragmentAccessFacts? fragment = null,
        Func<SemanticMethod, SemanticMethod>? rewrite = null,
        bool sweep = false,
        int maxDepth = MaxExpressionDepth,
        JointDomain? selection = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(options);
        options.CancellationToken.ThrowIfCancellationRequested();

        var inputHadSuppression = method.SuppressDeadCodePruning;
        using var suppressionScope = IncrementalJointWorklist.EnterDeadCodeSuppression(!options.IncludeDeadCode);
        if (!options.IncludeDeadCode)
        {
            method.SuppressDeadCodePruning = true;
        }

        try
        {
        var worklist = AcquireOrSyncWorklist(method, sharedWorklist, out var baselineRewrites);
        bool TooDeep() => worklist.ExceedsDepthLimit || maxDepth is > 0 and < MaxExpressionDepth
            && worklist.BlockSummaries.Any(block => block.MaxExpressionDepth > maxDepth);
        if (TooDeep())
        {
            return new UnifiedJointSolveResult(worklist.Current, 0, 0)
            {
                Termination = JointSolveTermination.ExpressionDepthLimit
            };
        }

        var maxRounds = Math.Max(1, options.MaxRounds);
        var rounds = 0;
        var termination = JointSolveTermination.RoundLimit;
        var finalizePending = options.FinalizeLateReturns;
        var syncedMethod = method;
        var cycle = new JointCycleDetector();
        var cycleLength = 0;
        var enabled = selection ?? (fragment is not null ? JointDomain.Fragment
            : rewrite is not null ? JointDomain.Rewrite : DomainsFor(options, coreOnly));
        if (!options.IncludeDeadCode)
        {
            enabled &= ~(JointDomain.DeadCode | JointDomain.DeadStores | JointDomain.FinalLiveness);
        }

        if (rewrite is null)
        {
            worklist.BindInputs(options);
        }

        if (!options.IncludeDeadCode)
        {
            SuppressWorklistDeadCode(worklist);
        }

        var traceSteps = Environment.GetEnvironmentVariable("IL2CPP_TRACE_JOINT_STEPS") == "1";
        System.Diagnostics.Stopwatch? stepWatch = traceSteps ? new System.Diagnostics.Stopwatch() : null;
        var pending = enabled;

        while (rounds < maxRounds)
        {
            options.CancellationToken.ThrowIfCancellationRequested();
            rounds++;
            worklist.ClearDirty();
            var previous = worklist.Current;

            var active = pending;
            pending = JointDomain.None;
            while (active != JointDomain.None)
            {
                options.CancellationToken.ThrowIfCancellationRequested();
                var step = active & (JointDomain)(-(long)active);
                active &= ~step;
                var input = worklist.CurrentEpoch;
                stepWatch?.Restart();
                if (step == JointDomain.Rewrite)
                {
                    if (worklist.Commit(rewrite!(worklist.Current)) && sweep && !TooDeep())
                    {
                        JointDeadCodeSolver.SweepFinal(worklist);
                    }
                }
                else
                {
                    Step(step, worklist, options, coreOnly, fragment);
                }

                if (stepWatch is not null && stepWatch.ElapsedMilliseconds >= 200)
                {
                    Console.Error.WriteLine($"[joint.step {step} r={rounds}] {stepWatch.ElapsedMilliseconds}ms");
                }

                if (TooDeep())
                {
                    break;
                }

                if (worklist.CurrentEpoch != input)
                {
                    // 只有结构化返回值已获得确切类型，才在当前求解中启用完整的接收者签名传播。
                    if (step == JointDomain.CopiedReturns)
                    {
                        enabled |= JointDomain.ReceiverSignatures;
                    }
                    var consumers = Consumers(worklist, input, enabled, options, coreOnly);
                    // 后续步骤本轮消费新事实，已经执行过的步骤留到下一轮。
                    var visited = (JointDomain)(((long)step << 1) - 1);
                    active |= consumers & ~visited;
                    pending |= consumers & visited;
                }
            }

            if (TooDeep())
            {
                // 避免向下游递归改写器传递本轮产生的超深表达式。
                worklist.Commit(previous);
                termination = JointSolveTermination.ExpressionDepthLimit;
                break;
            }

            if (fragment is null && !ReferenceEquals(worklist.Current, syncedMethod)
                && (pending == JointDomain.None || rounds == maxRounds))
            {
                syncedMethod = worklist.Current;
                if (HasMeaningfulMethodChange(method, syncedMethod))
                {
                    syncedMethod.Locals.SyncFromBlocks(syncedMethod.Blocks);
                    if (worklist.Commit(syncedMethod))
                    {
                        pending |= enabled;
                    }
                }
            }

            // 在真正的静止点执行终结操作。若产生新事实，剩余预算仍由同一个循环消费。
            if (finalizePending && pending == JointDomain.None)
            {
                var late = LateSecondReturnLaneFolding.Apply(worklist.Current, options.Abi, final: true);
                if (worklist.Commit(late.Method, Math.Max(1, late.Folded)))
                {
                    pending |= enabled;
                }
                finalizePending = false;
            }

            if (pending == JointDomain.None)
            {
                termination = JointSolveTermination.FixedPoint;
                break;
            }
            if (rounds < maxRounds && cycle.Observe(worklist, rounds, (long)pending, finalizePending,
                ReferenceEquals(worklist.Current, syncedMethod), out cycleLength))
            {
                termination = JointSolveTermination.RewriteCycle;
                break;
            }
        }

        var finalMethod = worklist.Current;
        UnifiedSemanticEngine.PreserveDeclaredLocalMetadata(method, finalMethod);
        var deltaRewrites = worklist.TotalRewrites - baselineRewrites;
        if (!HasMeaningfulMethodChange(method, finalMethod))
        {
            return new UnifiedJointSolveResult(method, 0, rounds)
            {
                Termination = termination,
                CycleLength = cycleLength
            };
        }

        if (!inputHadSuppression)
        {
            finalMethod.SuppressDeadCodePruning = false;
        }

        return new UnifiedJointSolveResult(finalMethod, Math.Max(1, deltaRewrites), rounds)
        {
            Termination = termination,
            CycleLength = cycleLength
        };
        }
        finally
        {
            if (!inputHadSuppression)
            {
                method.SuppressDeadCodePruning = false;
            }
        }
    }

    public static void SuppressWorklistDeadCode(IncrementalJointWorklist worklist)
    {
        ArgumentNullException.ThrowIfNull(worklist);
        worklist.Current.SuppressDeadCodePruning = true;
        worklist.CompleteStep(new IncrementalJointWorklist.SolverWindow("joint.dead_code", 0UL, ulong.MaxValue));
        worklist.CompleteStep(new IncrementalJointWorklist.SolverWindow("joint.dead_code:acyclic", 0UL, ulong.MaxValue));
    }

    internal static bool HasMeaningfulMethodChange(SemanticMethod before, SemanticMethod after)
    {
        if (ReferenceEquals(before, after))
        {
            return false;
        }

        if (HasDirtyBlocks(before, after)
            || before.EntryBlockId != after.EntryBlockId
            || before.Abi != after.Abi
            || before.IsStatic != after.IsStatic
            || before.IsFullySharedGeneric != after.IsFullySharedGeneric
            || before.Method != after.Method
            || !JointBlockEquality.SameType(before.ReturnType, after.ReturnType)
            || before.Parameters.Length != after.Parameters.Length
            || before.LandingPads.Count != after.LandingPads.Count)
        {
            return true;
        }

        for (var i = 0; i < before.Parameters.Length; i++)
        {
            var p0 = before.Parameters[i];
            var p1 = after.Parameters[i];
            if (!ReferenceEquals(p0, p1)
                && (p0.Index != p1.Index
                    || p0.Name != p1.Name
                    || p0.Evidence != p1.Evidence
                    || !JointBlockEquality.SameType(p0.Type, p1.Type)))
            {
                return true;
            }
        }

        foreach (var (id, pad) in before.LandingPads)
        {
            if (!after.LandingPads.TryGetValue(id, out var afterPad) || afterPad != pad)
            {
                return true;
            }
        }

        foreach (var (id, sym) in before.Locals.Symbols)
        {
            if (!after.Locals.TryGet(id, out var cur)
                || (!ReferenceEquals(cur, sym)
                    && (cur.PreferredName != sym.PreferredName
                        || cur.ScopeBucket != sym.ScopeBucket
                        || cur.IsRefLocal != sym.IsRefLocal
                        || cur.IsCaptured != sym.IsCaptured
                        || !JointBlockEquality.SameType(cur.DeclaredType, sym.DeclaredType))))
            {
                return true;
            }
        }

        foreach (var (id, cur) in after.Locals.Symbols)
        {
            if (!before.Locals.TryGet(id, out _) && (cur.IsCaptured || cur.IsRefLocal))
            {
                return true;
            }
        }

        return false;
    }

    internal static void StepCollections(IncrementalJointWorklist worklist, IInstanceFieldLookup? fields)
    {
        if (!worklist.HasFeature(SemanticFeatureMask.HasArraysOrCollections)
            || !worklist.TryBeginStep("joint.collections", out var window))
        {
            return;
        }
        var counts = CollectionCountFolding.Apply(worklist.Current, fields);
        worklist.Commit(counts.Method, Math.Max(1, counts.Folded));
        var adds = CollectionAddFolding.Apply(worklist.Current, fields);
        if (worklist.Commit(adds.Method, Math.Max(1, adds.Folded)))
        {
            var postCounts = CollectionCountFolding.Apply(worklist.Current, fields);
            worklist.Commit(postCounts.Method, Math.Max(1, postCounts.Folded));
        }
        var indexers = CollectionIndexerFolding.Apply(worklist.Current, fields);
        worklist.Commit(indexers.Method, Math.Max(1, indexers.Folded));
        worklist.CompleteStep(window);
    }

    private static void StepMemory(IncrementalJointWorklist worklist, JointConvergenceOptions options)
    {
        if (!worklist.HasAnyBlockWithFrameOp
            && !worklist.HasAnyBlockWithUnresolvedLoad
            && !worklist.HasAnyBlockWithUnresolvedStore
            && options.MemorySsa is null)
        {
            return;
        }

        var key = options.MemorySsa is null ? MemoryDomainKey : MemoryDomainKey + ":ssa";
        if (!worklist.TryBeginStep(key, out var window))
        {
            return;
        }

        var (method, folded) = JointMemoryAndFrameSolver.Apply(
            worklist.Current, options.Fields, options.Abi, options.MemorySsa);
        worklist.Commit(method, folded);

        worklist.CompleteStep(window);
    }

    private static void StepRegisters(
        IncrementalJointWorklist worklist,
        JointConvergenceOptions options,
        bool coreOnly)
    {
        var hasVectorFeatures = worklist.HasFeature(
            SemanticFeatureMask.HasFloatOrSimd | SemanticFeatureMask.HasCompoundOrLane | SemanticFeatureMask.HasUnityMathTypes);
        if (!coreOnly && !options.IncludeFirstWord && !options.IncludeRegisterValueReconstruction
            && !options.IncludeHfaReturnUses && !worklist.HasAnyBlockWithCompoundOrLane
            && !worklist.HasAnyBlockWithUnresolvedLoad && !hasVectorFeatures)
        {
            return;
        }

        var packHfa = options.IncludeHfaPacking && hasVectorFeatures;
        var key = $"{BitSliceDomainKey}:{(packHfa ? 'H' : '-')}{(options.IncludeFirstWord ? 'F' : '-')}{(options.IncludeHfaReturnUses ? 'U' : '-')}{(options.IncludeRegisterValueReconstruction ? 'R' : '-')}{(options.ProjectCompoundParts ? 'P' : '-')}";
        if (!worklist.TryBeginStep(key, out var window))
        {
            return;
        }

        if (options.ProjectCompoundParts && worklist.HasAnyBlockWithCompoundOrLane)
        {
            var registers = JointBitSliceAndHfaSolver.RevisitRegisterValues(worklist);
            if (registers.Split > 0)
                worklist.Commit(registers.Method, registers.Split);
        }
        var boundReturnWords = JointBitSliceAndHfaSolver.BindReturnWords(worklist, options.Abi);
        var (method, folded) = JointBitSliceAndHfaSolver.Apply(
            worklist.Current,
            options.Fields,
            options.Abi,
            includeFirstWord: options.IncludeFirstWord,
            includeHfaPacking: packHfa,
            projectCompoundParts: options.ProjectCompoundParts,
            includeHfaReturnUses: options.IncludeHfaReturnUses,
            includeRegisterValueReconstruction: options.IncludeRegisterValueReconstruction,
            hasBoundReturnWords: boundReturnWords > 0,
            includeDeadCode: options.IncludeDeadCode);
        worklist.Commit(method, folded);

        worklist.CompleteStep(window);
    }

    private static IncrementalJointWorklist AcquireOrSyncWorklist(
        SemanticMethod method,
        IncrementalJointWorklist? sharedWorklist,
        out int baselineRewrites)
    {
        if (sharedWorklist is null)
        {
            var created = new IncrementalJointWorklist(method);
            baselineRewrites = 0;
            return created;
        }

        sharedWorklist.Commit(method);

        baselineRewrites = sharedWorklist.TotalRewrites;
        return sharedWorklist;
    }

    internal static bool HasDirtyBlocks(SemanticMethod before, SemanticMethod after)
    {
        if (ReferenceEquals(before, after))
        {
            return false;
        }

        if (before.Blocks.Count != after.Blocks.Count)
        {
            return true;
        }

        for (var i = 0; i < before.Blocks.Count; i++)
        {
            if (!JointBlockEquality.Same(before.Blocks[i], after.Blocks[i]))
            {
                return true;
            }
        }

        return false;
    }
}
