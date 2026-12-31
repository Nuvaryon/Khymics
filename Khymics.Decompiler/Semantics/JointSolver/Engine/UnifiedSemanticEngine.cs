using System.Collections.Immutable;
using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Pipeline;
using Khymics.Decompiler.Pipeline.Stages;
using Khymics.Decompiler.Semantics.Simd;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>
/// 统一不动点语义分析引擎（<c>SPEC.md §3.1, §4.3, §4.4</c>）：
/// 围绕共享 <see cref="IncrementalJointWorklist"/> 与联立四域求解器（<see cref="UnifiedJointSolver"/> + <see cref="UnifiedStateMachineReducer"/>）
/// 执行规范化提升、域内联立不动点收敛、跨过程闭包/状态机归约以及后置高层语义投影，彻底取代旧串行阶段墙封装。
/// </summary>
public static class UnifiedSemanticEngine
{
    public const int DefaultMaxExpressionDepth = UnifiedJointSolver.MaxExpressionDepth;

    internal static bool StrictModeFromEnvironment =>
        Environment.GetEnvironmentVariable("IL2CPP_STRICT_SEMANTIC") == "1";

    internal static SemanticMethod Run(SemanticMethod raw, SemanticPipelineContext ctx, bool includeDeadCode = true)
    {
        ArgumentNullException.ThrowIfNull(raw);
        ArgumentNullException.ThrowIfNull(ctx);

        if (!includeDeadCode)
        {
            var initialWorklist = ctx.AcquireWorklist(raw);
            initialWorklist.BindInputs(ctx.CreateConvergenceOptions());
            UnifiedJointSolver.SuppressWorklistDeadCode(initialWorklist);
        }

        var lowered = RunVerified(
            raw,
            "unified_core",
            input => ExecuteCorePipeline(input, ctx, includeDeadCode),
            strict: ctx.Request.StrictVerification);

        var finalMethod = ExecutePostLoweringAndFinalProjection(lowered, ctx, includeDeadCode);
        PreserveDeclaredLocalMetadata(raw, finalMethod);
        return finalMethod;
    }

    internal static void PreserveDeclaredLocalMetadata(SemanticMethod source, SemanticMethod target)
    {
        if (ReferenceEquals(source, target) || source.Locals.Count == 0)
        {
            return;
        }

        if (target.Locals.Count == 0)
        {
            target.Locals.CopyFrom(source.Locals);
            target.Locals.SyncFromBlocks(target.Blocks);
            return;
        }

        foreach (var (id, srcSym) in source.Locals.Symbols)
        {
            if (srcSym.IsCaptured)
            {
                if (!target.Locals.TryGet(id, out var dstSym))
                {
                    target.Locals.Declare(srcSym);
                }
                else if (!dstSym.IsCaptured)
                {
                    target.Locals.Declare(dstSym with { IsCaptured = true });
                }
            }
        }
    }

    private static SemanticMethod SweepIncrementalIf(SemanticPipelineContext ctx, SemanticMethod method, bool includeDeadCode) =>
        includeDeadCode ? ctx.SweepDeadCodeIncremental(method) : method;

    private static SemanticMethod PrunePureIf(SemanticMethod before, SemanticMethod after, bool includeDeadCode) =>
        includeDeadCode ? SemanticPipelineContext.PrunePureIfChanged(before, after) : after;

    internal static (SemanticMethod Method, int Rewrites, int Rounds) RunStandalone(
        SemanticMethod method,
        IInstanceFieldLookup? fields,
        IInlinedGetterLookup? getters,
        IAbiLayoutClassifier? abi,
        IConstantMemoryReader? constants,
        IVirtualDispatchResolver? dispatchResolver,
        IClosureMethodResolver? closures,
        IDelegateSignatureLookup? delegateSignatures,
        JumpTableRegistry? jumpTables,
        ICalleeOutliningFacts? callees,
        BytePartitionedMemorySsa? memorySsa,
        CancellationToken cancellationToken,
        bool includeDeadCode = true)
    {
        var dummySsa = new SsaMethod(method.Method, new BlockId(method.EntryBlockId))
        {
            Abi = method.Abi,
            PartitionedMemory = memorySsa
        };
        var request = new MethodAnalysisRequest(method.Method, 0, ReadOnlyMemory<byte>.Empty, method.Abi, Export: false);
        var ctx = new SemanticPipelineContext(
            dummySsa,
            request,
            fields,
            getters,
            abi,
            constants,
            dispatchResolver,
            closures,
            delegateSignatures,
            jumpTables,
            callees,
            cancellationToken);

        var result = Run(method, ctx, includeDeadCode);
        if (!UnifiedJointSolver.HasMeaningfulMethodChange(method, result)
            || IsPureWebSplitAlphaEquivalent(method, result))
        {
            return (method, 0, 1);
        }

        var worklist = ctx.AcquireWorklist(result);
        return (result, Math.Max(1, worklist.TotalRewrites), 1);
    }

    private static bool IsPureWebSplitAlphaEquivalent(SemanticMethod before, SemanticMethod after)
    {
        if (before.Blocks.Count != after.Blocks.Count
            || before.EntryBlockId != after.EntryBlockId
            || before.IsFullySharedGeneric != after.IsFullySharedGeneric
            || !JointBlockEquality.SameType(before.ReturnType, after.ReturnType)
            || before.Parameters.Length != after.Parameters.Length
            || before.LandingPads.Count != after.LandingPads.Count)
        {
            return false;
        }

        var splitToOriginal = new Dictionary<int, SemanticExpression.Local>();
        for (var b = 0; b < before.Blocks.Count; b++)
        {
            var blk0 = before.Blocks[b];
            var blk1 = after.Blocks[b];
            if (blk0.Id != blk1.Id || blk0.Statements.Length != blk1.Statements.Length)
            {
                return false;
            }

            for (var s = 0; s < blk0.Statements.Length; s++)
            {
                using var e0 = SemanticExpressionWalk.All(blk0.Statements[s]).GetEnumerator();
                using var e1 = SemanticExpressionWalk.All(blk1.Statements[s]).GetEnumerator();
                while (true)
                {
                    var m0 = e0.MoveNext();
                    var m1 = e1.MoveNext();
                    if (m0 != m1)
                    {
                        return false;
                    }

                    if (!m0)
                    {
                        break;
                    }

                    if (e0.Current is SemanticExpression.Local l0 && e1.Current is SemanticExpression.Local l1)
                    {
                        if (!string.Equals(l0.PreferredName, l1.PreferredName, StringComparison.Ordinal)
                            || !JointBlockEquality.SameType(l0.Type, l1.Type))
                        {
                            return false;
                        }

                        if (l1.Id != l0.Id)
                        {
                            if (splitToOriginal.TryGetValue(l1.Id, out var prevOrig) && prevOrig.Id != l0.Id)
                            {
                                return false;
                            }

                            splitToOriginal[l1.Id] = l0;
                        }
                    }
                }
            }
        }

        if (splitToOriginal.Count == 0)
        {
            return false;
        }

        var unsplitBlocks = after.Blocks.Select(blk => blk with
        {
            Statements = [.. blk.Statements.Select(st => SemanticExpressionRewrite.Statement(
                st,
                expr => expr is SemanticExpression.Local loc && splitToOriginal.TryGetValue(loc.Id, out var origLoc)
                    ? origLoc with { Evidence = loc.Evidence }
                    : expr))]
        }).ToList();
        var unsplit = SemanticReachability.WithBlocks(after, unsplitBlocks);
        return !UnifiedJointSolver.HasMeaningfulMethodChange(before, unsplit);
    }

    private static SemanticMethod ExecuteCorePipeline(SemanticMethod raw, SemanticPipelineContext ctx, bool includeDeadCode)
    {
        // Phase 0: Canonical Lift, Origin Landing & Early Register/Condition Normalization
        var lifted = ExecutePreConvergenceCanonicalLift(raw, ctx, includeDeadCode);

        // Phase 1: Intra-Procedural Simultaneous Convergence (Domains 1 ⊗ 2 ⊗ 3 + ImplicitCheckFolding)
        var (converged, changedAfterMainDispatch) = ExecuteSimultaneousConvergence(lifted, ctx, includeDeadCode);

        // Phase 2: Cross-Procedural Closure, Iterator & Async State-Machine Fixpoint Reduction (Domain 4)
        var switchProvider = ctx.JumpTables is null
            ? null
            : new Structuring.JumpTableSwitchProvider(ctx.JumpTables);
        var hostOptions = ctx.CreateConvergenceOptions(
            includeFirstWord: false,
            finalizeLateReturns: false,
            includeHfaPacking: true,
            projectCompoundParts: true,
            includeTypeAndAccess: true,
            includeDispatchAndFgs: true,
            includeStackForwarding: true,
            includeFrameRecovery: false,
            includeTypeHandlesAndBoxes: true) with { IncludeDeadCode = includeDeadCode };

        var smResult = UnifiedStateMachineReducer.Reduce(
            converged,
            ctx.Closures,
            ctx.FieldLookup,
            switchProvider,
            hostOptions,
            ctx.AcquireWorklist(converged),
            allowStandaloneIteratorMoveNext: !ctx.Request.Export || ctx.Request.ForClosureInlining,
            forClosureInlining: ctx.Request.ForClosureInlining);

        var afterDomain4 = ReferenceEquals(smResult.Method, converged) && !smResult.StateMachineInlined
            ? (changedAfterMainDispatch
                ? ctx.SolveDispatchProtocolStep(converged, includeTypeHandlesAndBoxes: false, includeFgsValues: false)
                : converged)
            : smResult.Method;
        ctx.Trace("iterators", afterDomain4);

        // Phase 3A: Canonical High-Level Accessor, Math & Collection Projections
        var alreadyAtMainFixpoint = !changedAfterMainDispatch && ReferenceEquals(afterDomain4, converged);
        var projected = ExecuteHighLevelProjections(afterDomain4, ctx, includeDeadCode, alreadyAtMainFixpoint);

        // Phase 3B: Final Intra-Procedural Convergence & Residue Cleanup
        return RunVerified(
            projected,
            "finish",
            current => ExecutePreOutlineConvergence(current, ctx, includeDeadCode),
            strict: ctx.Request.StrictVerification);
    }

    private static SemanticMethod ExecutePreConvergenceCanonicalLift(SemanticMethod raw, SemanticPipelineContext ctx, bool includeDeadCode)
    {
        ctx.TraceBanner(raw);
        ctx.Trace("lowered", raw);

        raw = FrameAndByteIntervalLattice.LandOriginMaterializations(raw, ctx.FieldLookup);
        raw = FrameAndByteIntervalLattice.LandOutgoingStackArguments(raw).Method;
        if (Environment.GetEnvironmentVariable("IL2CPP_NO_RELOAD_LANDING") != "1")
        {
            raw = FrameAndByteIntervalLattice.LandSpillReloads(raw).Method;
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_NO_PIECE_LANDING") != "1")
        {
            raw = FrameAndByteIntervalLattice.LandRegisterPieces(raw, ctx.FieldLookup, ctx.Constants).Method;
        }

        ctx.Trace("originLanded", raw);
        raw = JointBitSliceAndHfaSolver.FoldFloatBitViews(raw, ctx.FieldLookup as IMethodDeclarationLookup);

        var pruned = ctx.SolveReceiverSignatures(raw, recordedOnly: true);
        pruned = SweepIncrementalIf(ctx, pruned, includeDeadCode);
        pruned = WritebackFolding.RebaseAccesses(pruned);
        if (ctx.Request.ForClosureInlining)
        {
            pruned = IteratorStateMachineFolding.SplitMergedYields(pruned);
        }

        var beforeWebs = pruned;
        pruned = Structuring.LocalWebSplitting.Apply(
            pruned,
            Structuring.ControlFlowGraph.Build(
                pruned,
                ctx.JumpTables is null ? null : new Structuring.JumpTableSwitchProvider(ctx.JumpTables)),
            dropDeadPureDefinitions: includeDeadCode);
        pruned = UnifiedTypeConstraintSolver.RetypeSplitWebs(beforeWebs, pruned, ctx.FieldLookup);
        ctx.Trace("webs", pruned);

        if (SemanticPipelineContext.Engine("lanes"))
        {
            pruned = FoldConstantIntegerSplatCompoundParts(pruned);
            pruned = JointBitSliceAndHfaSolver.ScalarizePackedLaneWebs(pruned, ctx.FieldLookup).Method;
        }

        ctx.Trace("lanes", pruned);
        ctx.CaptureOwnFrameReadFloors(pruned);
        if (!includeDeadCode)
        {
            var wl = ctx.AcquireWorklist(pruned);
            wl.BindInputs(ctx.CreateConvergenceOptions());
            UnifiedJointSolver.SuppressWorklistDeadCode(wl);
        }

        if (SemanticPipelineContext.EnginesEnabled)
        {
            if (SemanticPipelineContext.Engine("slot"))
            {
                pruned = SymbolicAddressLattice.DereferenceMetadataSlotAddresses(pruned).Method;
            }

            if (SemanticPipelineContext.Engine("framebytes"))
            {
                pruned = StackArgumentBinding.Apply(pruned, ctx.FieldLookup).Method;
                pruned = ctx.SolveFrameSlots(
                    pruned,
                    includeStackForwarding: false,
                    includeFrameCopies: true,
                    forwardOnlyFrameCopies: true);
                pruned = StackArgumentBinding.Apply(pruned, ctx.FieldLookup).Method;
            }
        }

        pruned = BoundHelperFolding.ApplyEarly(pruned, ctx.FieldLookup).Method;
        ctx.Trace("boundHelpers", pruned);

        if (SemanticPipelineContext.EnginesEnabled)
        {
            pruned = ctx.SolveDispatchProtocolStep(
                pruned,
                includeTypeHandlesAndBoxes: false,
                includeFgsValues: false,
                includeRuntimeStructures: true);
            pruned = StackArgumentBinding.BindStackPassedInstances(pruned).Method;
            if (SemanticPipelineContext.Engine("solver"))
            {
                pruned = ctx.RefineLocalTypes(pruned, unify: false);
            }
        }

        ctx.Trace("abi", pruned);
        var lowered = SweepIncrementalIf(ctx, pruned, includeDeadCode);
        lowered = FrameAndByteIntervalLattice.LandOriginMaterializations(lowered, ctx.FieldLookup);
        lowered = UnifiedTypeConstraintSolver.SolveBoxedInstanceCalls(lowered).Method;

        var pooledRaw = ConstantPoolFolding.Apply(lowered, ctx.Constants, ctx.Abi, ctx.FieldLookup, accountLoweredLiterals: true);
        var pooled = FrameRootCopies.Restore(IdentityCopyFolding.Apply(pooledRaw.Method).Method);
        ctx.Trace("pooled", pooled);

        var folded = ConditionCodeFolding.Apply(FloatBitPatternFolding.MarkBitReads(pooled, ctx.Abi)).Method;
        folded = FloatBitPatternFolding.Apply(folded, ctx.FieldLookup as IMethodDeclarationLookup, spellLeftovers: false, ctx.Abi).Method;
        folded = SemanticPipelineContext.RemoveStackProtector(folded);
        ctx.Trace("conditions", folded);

        var preWide = FrameAndByteIntervalLattice.LowerSinCosOutPointers(folded);
        var spilledEarly = ctx.SolveEarlyWideAndCapturedFrameSlots(preWide);
        spilledEarly = ctx.SolveDispatchProtocolStep(
            spilledEarly,
            includeTypeHandlesAndBoxes: false,
            includeFgsValues: false,
            includeRuntimeStructures: true);
        ctx.Trace("spilledEarly", spilledEarly);

        var guarded = ctx.NormalizeEarlyDispatchGuardsAndRectArrays(spilledEarly);
        guarded = StackArgumentBinding.BindStackPassedInstances(guarded, last: true).Method;
        if (!ReferenceEquals(guarded, spilledEarly))
        {
            guarded = ctx.SolveDispatchProtocolStep(
                guarded,
                includeTypeHandlesAndBoxes: false,
                includeFgsValues: false,
                includeRuntimeStructures: true);
        }

        var current = ArrayEmptyFolding.Apply(guarded, ctx.FieldLookup as IStaticFieldLookup).Method;
        current = DeadReceiverFolding.Apply(current, ctx.FieldLookup, nullChecksIntact: true).Method;
        if (new SemanticFeatureTracker(current).HasAny(SemanticFeatureMask.HasExceptions))
        {
            current = FinallyHandlerFolding.Apply(current).Method;
            current = CxxLandingPadFolding.Apply(current).Method;
        }
        current = ctx.SolveChecks(current);
        ctx.Trace("elide", current);
        return current;
    }

    private static (SemanticMethod Method, bool ChangedAfterMainDispatch) ExecuteSimultaneousConvergence(SemanticMethod current, SemanticPipelineContext ctx, bool includeDeadCode)
    {
        current = BaseConstructorFolding.Apply(current).Method;
        current = ctx.SolveJointConvergence(
            current,
            ctx.CreateConvergenceOptions(
                includeTypeAndAccess: false,
                includeDispatchAndFgs: true,
                includeUndefinedMethodInfoArgs: true,
                includeStackForwarding: false,
                includeHfaPacking: false,
                includeTypeHandlesAndBoxes: false) with { IncludeDeadCode = includeDeadCode }).Method;

        var afterFirstDispatch = current;
        current = ctx.InterfaceFastPathsFolded > 0
            ? ThrowFreeBlockEdges.Apply(SweepIncrementalIf(ctx, current, includeDeadCode))
            : ThrowFreeBlockEdges.Apply(current);
        if (includeDeadCode)
        {
            current = JointSharedGenericsSolver.DropDeadFakeBoxBuffers(current, ctx.FieldLookup as IStaticFieldLookup);
        }
        current = StackValueTypeCtorFolding.Apply(current, ctx.FieldLookup).Method;
        if (!ReferenceEquals(current, afterFirstDispatch))
        {
            current = ctx.SolveDispatchProtocolStep(current, includeTypeHandlesAndBoxes: false, includeFgsValues: false);
        }
        ctx.Trace("grouped", current);

        current = ctx.SolveJointConvergence(
            current,
            ctx.CreateConvergenceOptions(
                includeHfaPacking: true,
                includeHfaReturnUses: true,
                includeTypeAndAccess: false,
                includeDispatchAndFgs: false,
                includeStackForwarding: true,
                includeFrameRecovery: false,
                includeTypeHandlesAndBoxes: false) with { IncludeCollections = true, IncludeDeadCode = includeDeadCode }).Method;

        // Native helper inlining & frame/stack-arg lifting prior to full four-domain fixpoint
        var nativeInlined = NativeCalleeInlining.Apply(current, ctx.Closures, ctx.FieldLookup);
        current = nativeInlined.Folded > 0
            ? CallResultRegisterBinding.Apply(nativeInlined.Method, ctx.Abi, ctx.FieldLookup).Method
            : nativeInlined.Method;
        current = FrameAndByteIntervalLattice.LandFrameReadsAfterInlining(current, nativeInlined.InlinedAt).Method;
        if (nativeInlined.Folded > 0)
        {
            current = StackArgumentBinding.Apply(current, ctx.FieldLookup).Method;
            current = DeadReceiverFolding.Apply(current, ctx.FieldLookup).Method;
        }

        ctx.Trace("nativeInlined", current);
        current = DelegateBeginInvoke.RecoverArguments(current, ctx.FieldLookup);
        current = FrameAndByteIntervalLattice.PromoteOriginResultBuffers(current, ctx.FieldLookup).Method;
        current = IncomingStackArgumentFolding.Apply(current, ctx.Abi, ctx.FieldLookup).Method;
        current = ctx.SolveFrameSlots(current, includeStackForwarding: false, includeFrameRecovery: true);
        current = UnmanagedPointerTyping.Apply(ctx.RecoverIncomingStackArguments(current), ctx.FieldLookup);
        ctx.Trace("incomingArgs", current);

        var features = new SemanticFeatureTracker(current);
        if (features.HasAny(SemanticFeatureMask.HasExceptions | SemanticFeatureMask.HasStateMachineOrEnumerator))
        {
            features.Update(UnifiedStateMachineReducer.StripCompilerCatchAllEdges(features.Current).Method);
        }

        if (features.HasAny(SemanticFeatureMask.HasExceptions))
        {
            features.Update(FinallyHandlerFolding.Apply(features.Current).Method);
            features.Update(CxxLandingPadFolding.Apply(features.Current).Method);
        }

        if (features.HasAny(SemanticFeatureMask.HasFloatOrSimd))
        {
            features.Update(FrameAndByteIntervalLattice.FoldSinCosOutCalls(features.Current, dropResolvedCalls: false).Method);
        }

        current = RegisterLanes.KeepRegisterWordReads(features.Current, ctx.FieldLookup);
        current = ctx.SolveAccessPaths(current, includeStores: true, includeLoads: false, runSolver: true);
        features.Update(current);
        if (features.HasAny(SemanticFeatureMask.HasFloatOrSimd | SemanticFeatureMask.HasCompoundOrLane))
        {
            features.Update(FloatBitPatternFolding.FoldFloatBitPatternLocals(features.Current, ctx.FieldLookup).Method);
        }

        // Main simultaneous fixpoint convergence across Domains 1, 2, 3 & ImplicitCheckFolding
        current = ctx.SolveJointConvergence(
            features.Current,
            ctx.CreateConvergenceOptions(
                includeFirstWord: false,
                finalizeLateReturns: false,
                includeHfaPacking: true,
                projectCompoundParts: true,
                includeTypeAndAccess: true,
                includeDispatchAndFgs: true,
                includeStackForwarding: true,
                includeFrameRecovery: false,
                includeTypeHandlesAndBoxes: true) with { IncludeImplicitChecks = true, IncludeDeadCode = includeDeadCode }).Method;
        var mainConverged = current;

        current = JointBitSliceAndHfaSolver.FoldFloatBitViews(current, ctx.FieldLookup as IMethodDeclarationLookup);
        features.Update(current);

        // Post-FGS async catch-all stripping + immediate landing-pad & control-flow cleanup (preserving LandingPads)
        if (features.HasAny(SemanticFeatureMask.HasExceptions)
            && features.HasAny(SemanticFeatureMask.HasStateMachineOrEnumerator))
        {
            var strippedPostFgs = UnifiedStateMachineReducer.StripCompilerCatchAllEdges(features.Current);
            if (strippedPostFgs.Folded > 0)
            {
                var afterEh = CxxLandingPadFolding.Apply(FinallyHandlerFolding.Apply(strippedPostFgs.Method).Method).Method;
                features.Update(ctx.SolveDomains(
                    afterEh,
                    JointDomain.ControlFlow,
                    ctx.CreateConvergenceOptions()));
            }
        }

        if (features.HasAny(SemanticFeatureMask.HasUnityMathTypes))
        {
            features.Update(Vector3MagnitudeFolding.Apply(features.Current, ctx.FieldLookup as IMethodDeclarationLookup).Method);
        }

        features.Update(IntegerStrengthFolding.Apply(features.Current).Method);
        if (features.HasAny(SemanticFeatureMask.HasFloatOrSimd))
        {
            features.Update(FloatClampFolding.Apply(features.Current).Method);
            features.Update(Arm64IeeeFloatFolding.Apply(features.Current).Method);
        }

        if (features.HasAny(SemanticFeatureMask.HasArraysOrCollections))
        {
            features.Update(ArrayLocalRetyping.Apply(features.Current, ctx.FieldLookup).Method);
        }

        current = ConstantPoolFolding.Apply(features.Current, ctx.Constants, ctx.Abi, ctx.FieldLookup).Method;
        ctx.Trace("spilledAfterArrays", current);
        return (current, !ReferenceEquals(current, mainConverged));
    }

    private static SemanticMethod ExecuteHighLevelProjections(
        SemanticMethod current,
        SemanticPipelineContext ctx,
        bool includeDeadCode,
        bool alreadyAtMainFixpoint = false)
    {
        var entryMethod = current;
        current = CalleeOutliningFolding.DropInlinedConstructors(current, ctx.Callees);
        current = ctx.SolveFrameSlots(current, includeStackForwarding: false, includeDeadFrameStoreClean: includeDeadCode);
        current = InlinedGetterFolding.Apply(current, ctx.Getters).Method;
        current = InlinedSetterFolding.Apply(current, ctx.Getters).Method;
        current = InlinedForwarderFolding.Apply(current, ctx.Getters).Method;

        var cleaned = UnifiedTypeConstraintSolver.RetypeConstantReferences(SweepIncrementalIf(ctx, current, includeDeadCode)).Method;
        ctx.Trace("dce2", cleaned);
        var compared = ConditionCodeFolding.Apply(cleaned).Method;
        current = ctx.SolveChecks(compared);

        if (!alreadyAtMainFixpoint || !ReferenceEquals(current, entryMethod))
        {
            current = ctx.SolveJointConvergence(
                current,
                ctx.CreateConvergenceOptions(
                    includeHfaPacking: true,
                    projectCompoundParts: true,
                    includeTypeAndAccess: true,
                    includeDispatchAndFgs: true,
                    includeStackForwarding: true,
                    includeFrameRecovery: false,
                    includeTypeHandlesAndBoxes: true) with { IncludeImplicitChecks = true, IncludeDeadCode = includeDeadCode }).Method;
        }

        var afterConv2 = current;
        var writebacksLate = WritebackFolding.Apply(current, ctx.FieldLookup);
        var barriersLate = BoundHelperFolding.ApplyLate(writebacksLate.Method);
        var atomicsLate = BoundHelperFolding.FoldAtomics(barriersLate.Method, ctx.FieldLookup);
        current = atomicsLate.Method;
        if (atomicsLate.Folded > 0)
        {
            var refinedAfterAtomics = DelegateInvokeFolding.Apply(current, ctx.DispatchResolver, ctx.DelegateSignatures, ctx.FieldLookup);
            var boundAfterAtomics = CallResultRegisterBinding.Apply(refinedAfterAtomics.Method, ctx.Abi, ctx.FieldLookup);
            current = LateSecondReturnLaneFolding.Apply(boundAfterAtomics.Method, ctx.Abi).Method;
        }

        var features = new SemanticFeatureTracker(current);
        if (!ReferenceEquals(current, afterConv2)
            && features.HasAny(SemanticFeatureMask.HasUnresolvedLoad | SemanticFeatureMask.HasUnresolvedStore | SemanticFeatureMask.HasFrameAddress))
        {
            features.Update(ctx.SolveAccessPaths(features.Current));
        }

        if (features.HasAny(SemanticFeatureMask.HasClosuresOrDelegates))
        {
            features.Update(DisplayClassLambdaFolding.Apply(features.Current, ctx.Closures).Method);
        }

        features.Update(ConditionCodeFolding.Apply(features.Current).Method);
        if (features.HasAny(SemanticFeatureMask.HasArraysOrCollections))
        {
            features.Update(ArrayLocalRetyping.Apply(features.Current, ctx.FieldLookup).Method);
        }

        features.Update(UnifiedTypeConstraintSolver.RetypeWebs(features.Current, ctx.FieldLookup).Method);
        features.Update(ctx.SolveChecks(features.Current, includeStores: true));

        if (features.HasAny(SemanticFeatureMask.HasStateMachineOrEnumerator))
        {
            features.Update(IteratorStateMachineFolding.Refine(features.Current));
            features.Update(EnumeratorUseFolding.Apply(features.Current, ctx.FieldLookup).Method);
        }

        features.Update(IdentityCopyFolding.Apply(features.Current).Method);
        var gettersLate = InlinedGetterFolding.Apply(features.Current, ctx.Getters);
        current = gettersLate.Folded > 0
            ? ctx.SolveAccessPaths(
                ConditionCodeFolding.Apply(gettersLate.Method).Method,
                includeStores: false,
                includeLoads: true,
                runSolver: true)
            : gettersLate.Method;

        features.Update(current);
        if (features.HasAny(SemanticFeatureMask.HasFrameAddress | SemanticFeatureMask.HasUnresolvedLoad | SemanticFeatureMask.HasUnresolvedStore))
        {
            current = ctx.SolveFrameSlots(current, includeStackForwarding: true, includeFrameRecovery: false, boundHandedOutReads: true);
        }
        current = FrameAndByteIntervalLattice.FoldSinCosOutCalls(current).Method;
        current = IntegerStrengthFolding.Apply(current).Method;
        var cse = PureGetterCseFolding.Apply(current);
        current = IdentityCopyFolding.Apply(cse.Method).Method;
        if (cse.Folded > 0)
        {
            var cse2 = PureGetterCseFolding.Apply(current);
            if (cse2.Folded > 0)
            {
                current = IdentityCopyFolding.Apply(cse2.Method).Method;
            }
        }
        ctx.Trace("gettersCse", current);

        current = ctx.SolveJointConvergence(
            current,
            ctx.CreateConvergenceOptions(
                includeHfaPacking: true,
                projectCompoundParts: true,
                includeRegisterValueReconstruction: true,
                includeTypeAndAccess: true,
                includeDispatchAndFgs: true,
                includeExactTypeTests: true,
                includeStackForwarding: true,
                includeFrameRecovery: false,
                includeTypeHandlesAndBoxes: true) with { IncludeImplicitChecks = true, IncludeDeadCode = includeDeadCode }).Method;
        var afterDce3 = current;
        ctx.Trace("dce3", current);

        features.Update(current);
        if (features.HasAny(SemanticFeatureMask.HasFloatOrSimd))
        {
            features.Update(MathfApproximatelyFolding.Apply(features.Current).Method);
            features.Update(MathFToMathfFolding.Apply(features.Current, ctx.FieldLookup as IMethodDeclarationLookup).Method);
        }

        if (features.HasAny(SemanticFeatureMask.HasUnityMathTypes))
        {
            features.Update(QuaternionEulerFolding.Apply(features.Current, ctx.FieldLookup as IMethodDeclarationLookup).Method);
            features.Update(QuaternionMultiplyFolding.Apply(features.Current).Method);
            features.Update(Vector3MagnitudeFolding.Apply(features.Current, ctx.FieldLookup as IMethodDeclarationLookup).Method);
            var beforeArith = features.Current;
            var afterArith = Vector3ArithmeticFolding.Apply(beforeArith);
            if (afterArith.Folded > 0)
            {
                var prunedArith = PrunePureIf(beforeArith, afterArith.Method, includeDeadCode);
                features.Update(Vector3ArithmeticFolding.FoldRayGetPoints(prunedArith).Method);
            }
            else
            {
                features.Update(Vector3ArithmeticFolding.FoldRayGetPoints(beforeArith).Method);
            }

            features.Update(Vector3NormalizedFolding.Apply(features.Current).Method);
            features.Update(Vector3DotFolding.Apply(features.Current, ctx.Abi).Method);
        }

        if (features.HasAny(SemanticFeatureMask.HasIndirectOrUnknownCall | SemanticFeatureMask.HasFloatOrSimd))
        {
            features.Update(SemanticExpressionMap.Map(
                features.Current,
                expression => expression is SemanticExpression.RuntimeIntrinsic { FloatRegisters.IsDefaultOrEmpty: false } intrinsic
                    ? intrinsic with { FloatRegisters = default }
                    : expression));
        }

        if (features.HasAny(SemanticFeatureMask.HasSharedOrFgsGeneric))
        {
            features.Update(UnifiedTypeConstraintSolver.SolveSharedGenericReturns(features.Current, ctx.FieldLookup).Method);
            features.Update(JointSharedGenericsSolver.SolveSharedSlots(features.Current, ctx.FieldLookup as IStaticFieldLookup).Method);
        }

        if (features.HasAny(SemanticFeatureMask.HasExceptions))
        {
            features.Update(ctx.SolveDomains(features.Current, JointDomain.ControlFlow, ctx.CreateConvergenceOptions()));
            features.Update(CxxLandingPadFolding.Apply(features.Current).Method);
        }

        current = BoundHelperFolding.FoldAtomics(features.Current, ctx.FieldLookup).Method;
        features.Update(current);
        if (features.HasAny(SemanticFeatureMask.HasClosuresOrDelegates))
        {
            features.Update(DisplayClassLambdaFolding.Apply(features.Current, ctx.Closures).Method);
            features.Update(LambdaCacheCellFolding.Apply(features.Current).Method);
            features.Update(NonNullFlow.FoldProvenNullTests(features.Current));
        }

        current = UnifiedTypeConstraintSolver.SolveGenericTypeofCalls(features.Current, ctx.DispatchResolver as INamedMethodResolver).Method;
        current = DeadReceiverFolding.Apply(current, ctx.FieldLookup).Method;
        current = WritebackFolding.LowerSurvivingPositiveStoreWritebacks(current);
        current = ctx.SolveChecks(current, includeStores: true);

        if (ctx.FieldLookup is not null)
        {
            current = ctx.SolveFrameSlots(
                current,
                includeStackForwarding: false,
                includeFrameRecovery: true,
                includePassedByValueRecovery: true);
        }

        if (features.HasAny(SemanticFeatureMask.HasStateMachineOrEnumerator))
        {
            current = EnumeratorUseFolding.Apply(current, ctx.FieldLookup).Method;
        }

        current = ctx.RecoverIncomingStackArguments(current);
        current = ctx.SolveDomains(current, JointDomain.ControlFlow, ctx.CreateConvergenceOptions());
        current = StackValueTypeCtorFolding.Apply(current, ctx.FieldLookup).Method;
        if (!ReferenceEquals(current, afterDce3))
        {
            current = ctx.SolveJointConvergence(
                current,
                ctx.CreateConvergenceOptions(
                    includeHfaPacking: true,
                    includeRegisterValueReconstruction: true,
                    includeTypeAndAccess: true,
                    includeDispatchAndFgs: true,
                    includeStackForwarding: false,
                    includeFrameRecovery: false,
                    includeTypeHandlesAndBoxes: true) with { IncludeImplicitChecks = true, IncludeDeadCode = includeDeadCode }).Method;
        }

        features.Update(current);
        if (features.HasAny(SemanticFeatureMask.HasFloatOrSimd))
        {
            features.Update(Arm64IeeeFloatFolding.Apply(features.Current).Method);
            features.Update(FloatClampFolding.Apply(features.Current, exactMinMax: true).Method);
            features.Update(MathFToMathfFolding.Apply(features.Current, ctx.FieldLookup as IMethodDeclarationLookup).Method);
            features.Update(ConstantPoolFolding.Apply(features.Current, ctx.Constants, ctx.Abi, ctx.FieldLookup).Method);
        }

        current = includeDeadCode ? UnreadValueLocalStores.Apply(features.Current) : features.Current;
        if (features.HasAny(SemanticFeatureMask.HasArraysOrCollections))
        {
            current = ctx.SolveCollections(current);
        }

        current = ctx.FoldLeftoverHfaLanes(current, out var retypedFrameSpills);
        var productsAfterLanes = QuaternionMultiplyFolding.Apply(current);
        if (ctx.FieldLookup is null || retypedFrameSpills == 0)
        {
            return productsAfterLanes.Method;
        }

        var afterFrame = ctx.SolveFrameSlots(productsAfterLanes.Method, includeStackForwarding: false, includeFrameRecovery: true);
        return ReferenceEquals(afterFrame, productsAfterLanes.Method)
            ? productsAfterLanes.Method
            : IdentityCopyFolding.Apply(afterFrame).Method;
    }

    private static SemanticMethod ExecutePreOutlineConvergence(SemanticMethod method, SemanticPipelineContext ctx, bool includeDeadCode)
    {
        ctx.CancellationToken.ThrowIfCancellationRequested();
        var finishFeatures = new SemanticFeatureTracker(method);

        if (SemanticPipelineContext.EnginesEnabled)
        {
            if (finishFeatures.HasAny(SemanticFeatureMask.HasSharedOrFgsGeneric))
            {
                method = finishFeatures.Update(ctx.SolveReceiverSignatures(method));
            }

            method = finishFeatures.Update(UnifiedTypeConstraintSolver.SolveReachingCallReturns(method, ctx.FieldLookup));
            if (SemanticPipelineContext.Engine("unify"))
            {
                method = finishFeatures.Update(ctx.RefineLocalTypes(method, infer: false));
            }

            if (SemanticPipelineContext.Engine("access"))
            {
                if (finishFeatures.HasAny(SemanticFeatureMask.HasFrameAddress | SemanticFeatureMask.HasUnresolvedLoad | SemanticFeatureMask.HasUnresolvedStore))
                {
                    method = finishFeatures.Update(ByRefParameterAccessFolding.Apply(method, ctx.FieldLookup).Method);
                }

                if (finishFeatures.HasAny(SemanticFeatureMask.HasUnresolvedLoad | SemanticFeatureMask.HasUnresolvedStore | SemanticFeatureMask.HasFrameAddress | SemanticFeatureMask.HasCompoundOrLane))
                {
                    method = finishFeatures.Update(ctx.SolveAccessPaths(method, runSolver: false));
                }

                if (finishFeatures.HasAny(SemanticFeatureMask.HasUnresolvedLoad))
                {
                    method = finishFeatures.Update(ctx.SolveAccessPaths(method, includeStores: false, includeLoads: true, runSolver: false, exactLoads: false));
                }

                var finishGetters = InlinedGetterFolding.Apply(method, ctx.Getters);
                method = finishFeatures.Update(finishGetters.Folded > 0
                    ? ConditionCodeFolding.Apply(finishGetters.Method).Method
                    : finishGetters.Method);
                method = finishFeatures.Update(InlinedSetterFolding.Apply(method, ctx.Getters).Method);
            }
        }

        method = JointBitSliceAndHfaSolver.FoldIntegerBits(IntegerStrengthFolding.Apply(method).Method);
        var addressed = ByRefFieldAddressFolding.FoldScalarCursorValueReceivers(method, ctx.FieldLookup).Method;
        var constructed = AllocationCtorFolding.FoldStringConstructors(addressed);
        var temporaries = SweepIncrementalIf(ctx, constructed, includeDeadCode);
        if (!SemanticPipelineContext.EnginesEnabled)
        {
            return temporaries;
        }

        temporaries = ctx.SolveJointConvergence(
            temporaries,
            ctx.CreateConvergenceOptions(
                includeHfaPacking: false,
                includeTypeAndAccess: true,
                includeCursorSubstitution: true,
                includeDispatchAndFgs: false,
                includeStackForwarding: false,
                includeFrameRecovery: false,
                includeTypeHandlesAndBoxes: false,
                useCatchFact: true) with { IncludeDeadCode = includeDeadCode }).Method;

        if (ctx.Constants is not null && ctx.AcquireWorklist(temporaries).HasAnyBlockWithUnresolvedLoad)
        {
            var latePool = ConstantPoolFolding.Apply(temporaries, ctx.Constants, ctx.Abi, ctx.FieldLookup);
            if (latePool.Folded > 0)
            {
                temporaries = SweepIncrementalIf(ctx, latePool.Method, includeDeadCode);
            }
        }

        temporaries = JointBitSliceAndHfaSolver.FoldByteOrder(temporaries);
        temporaries = JointBitSliceAndHfaSolver.FoldDivisibilityTests(temporaries).Method;
        temporaries = JointBitSliceAndHfaSolver.FoldBitRotations(temporaries);

        var finished = ctx.SolveFrameSlots(
            temporaries,
            includeStackForwarding: false,
            includeFrameRecovery: false,
            includeDeadFrameStoreClean: includeDeadCode,
            includeFramePromotion: true);
        finishFeatures.Update(finished);

        if (finishFeatures.HasAny(SemanticFeatureMask.HasExceptions | SemanticFeatureMask.HasFrameAddress | SemanticFeatureMask.HasUnresolvedStore))
        {
            var activeExceptionsLate = CxxLandingPadFolding.FoldActiveExceptionStacks(finished);
            if (activeExceptionsLate.Folded > 0)
            {
                finished = finishFeatures.Update(SweepIncrementalIf(ctx, activeExceptionsLate.Method, includeDeadCode));
                finished = finishFeatures.Update(ctx.SolveFrameSlots(
                    finished,
                    includeStackForwarding: false,
                    includeFrameRecovery: false,
                    includeDeadFrameStoreClean: includeDeadCode,
                    includeFramePromotion: true));
            }
        }

        if (finishFeatures.HasAny(SemanticFeatureMask.HasSharedOrFgsGeneric))
        {
            finished = finishFeatures.Update(ctx.SolveReceiverSignatures(finished));
        }

        if (finishFeatures.HasAny(
                SemanticFeatureMask.HasUnresolvedLoad
                | SemanticFeatureMask.HasUnresolvedStore
                | SemanticFeatureMask.HasIndirectOrUnknownCall
                | SemanticFeatureMask.HasFrameAddress))
        {
            var receiverTyped = UnifiedTypeConstraintSolver.SolveLateReceiverTypes(
                finished,
                ctx.FieldLookup,
                staticLookup: ctx.FieldLookup as IStaticFieldLookup);
            finished = finishFeatures.Update(receiverTyped.Method);
        }

        var beforeLateJoint = finished;
        finished = finishFeatures.Update(ctx.SolveJointConvergence(
            finished,
            ctx.CreateConvergenceOptions(
                includeHfaPacking: false,
                includeTypeAndAccess: true,
                includeDispatchAndFgs: true,
                includeExactTypeTests: true,
                includeOccurrenceTypeFlow: true,
                includeStackForwarding: true,
                includeFrameRecovery: true,
                includeTypeHandlesAndBoxes: false) with { IncludeImplicitChecks = true, IncludeDeadCode = includeDeadCode }).Method);

        if (finishFeatures.HasAny(SemanticFeatureMask.HasArraysOrCollections))
        {
            finished = finishFeatures.Update(ctx.SolveCollections(finished));
        }

        if (!ReferenceEquals(finished, beforeLateJoint)
            && ctx.Constants is not null
            && ctx.AcquireWorklist(finished).HasAnyBlockWithUnresolvedLoad)
        {
            finished = finishFeatures.Update(PrunePureIf(
                finished,
                ConstantPoolFolding.Apply(finished, ctx.Constants, ctx.Abi, ctx.FieldLookup).Method,
                includeDeadCode));
        }

        finished = finishFeatures.Update(GateAndFoldUndefinedReads(finished, includeDeadCode));

        if (includeDeadCode && finishFeatures.HasAny(SemanticFeatureMask.HasUnresolvedStore))
        {
            finished = finishFeatures.Update(PrunePureIf(
                finished,
                DeadFrameStoreElimination.DropRawStores(finished, out _),
                includeDeadCode));
        }

        if (finishFeatures.HasAny(SemanticFeatureMask.HasUnresolvedStore) && ctx.AcquireWorklist(finished).HasAnyBlockWithUnresolvedStore)
        {
            var beforePadding = finished;
            finished = finishFeatures.Update(
                ctx.FoldResidualAccessPaths(
                    finished,
                    sliceLeftoverStores: false,
                    eliminatePaddingStores: includeDeadCode).Method);
            if (!ReferenceEquals(finished, beforePadding))
            {
                if (includeDeadCode)
                {
                    finished = finishFeatures.Update(PrunePureIf(
                        finished,
                        DeadFrameStoreElimination.DropRawStores(finished, out _),
                        includeDeadCode));
                }
                finished = finishFeatures.Update(ctx.SolveFrameSlots(
                    finished,
                    includeStackForwarding: false,
                    includeFramePromotion: true));
            }
        }

        if (finishFeatures.HasAny(SemanticFeatureMask.HasSharedOrFgsGeneric))
        {
            finished = finishFeatures.Update(UnifiedTypeConstraintSolver.SolveSharedGenericReturns(finished, ctx.FieldLookup).Method);
        }

        if (includeDeadCode && finishFeatures.HasAny(SemanticFeatureMask.HasClosuresOrDelegates))
        {
            finished = finishFeatures.Update(DisplayClassLambdaFolding.DropUnreadDisplayObjects(finished));
        }

        finished = finishFeatures.Update(UnifiedTypeConstraintSolver.StaleByRefLocals(finished));
        if (finishFeatures.HasAny(SemanticFeatureMask.HasFloatOrSimd))
        {
            finished = finishFeatures.Update(Arm64IeeeFloatFolding.FoldLeftoverMaskSelects(finished));
            finished = finishFeatures.Update(
                Arm64IeeeFloatFolding.Apply(
                    HfaValuePacking.FoldScalarViewOfWholeValues(
                        HfaValuePacking.FoldSingleLaneHfa(finished, ctx.FieldLookup).Method,
                        ctx.FieldLookup)).Method);
        }
        else
        {
            finished = finishFeatures.Update(HfaValuePacking.FoldScalarViewOfWholeValues(finished, ctx.FieldLookup));
        }

        if (finishFeatures.HasAny(SemanticFeatureMask.HasBoxOrTypeHandle | SemanticFeatureMask.HasIndirectOrUnknownCall))
        {
            finished = finishFeatures.Update(BoxingFacts.FoldRecoveredPayloads(finished, ctx.FieldLookup).Method);
        }

        var lateSimd = UnifiedSimdScalarizer.Apply(finished, ctx.FieldLookup, projectCompoundParts: false);
        if (lateSimd.Folded > 0)
        {
            finished = finishFeatures.Update(SweepIncrementalIf(ctx, lateSimd.Method, includeDeadCode));
        }

        if (finishFeatures.HasAny(SemanticFeatureMask.HasCompoundOrLane | SemanticFeatureMask.HasUnresolvedLoad))
        {
            finished = finishFeatures.Update(PrunePureIf(
                finished,
                JoinedRegisterLaneFolding.Apply(
                    RegisterLanes.KeepRegisterWordReads(finished, ctx.FieldLookup),
                    ctx.FieldLookup,
                    ctx.Abi).Method,
                includeDeadCode));
        }

        var constructedFields = RegisterValueConstructionFolding.Apply(finished, ctx.FieldLookup);
        if (constructedFields.Folded > 0)
        {
            var unboxedConstructed = BoxingFacts.FoldRecoveredPayloads(constructedFields.Method, ctx.FieldLookup).Method;
            finished = finishFeatures.Update(SweepIncrementalIf(ctx, unboxedConstructed, includeDeadCode));
        }

        if (finishFeatures.HasAny(SemanticFeatureMask.HasUnresolvedStore))
        {
            finished = finishFeatures.Update(
                ctx.FoldResidualAccessPaths(
                    finished,
                    sliceLeftoverStores: false,
                    foldPaddingZeroStores: true).Method);
        }

        finished = finishFeatures.Update(FrameAndByteIntervalLattice.ProjectSingleFieldWrapperConversions(finished, ctx.FieldLookup).Method);
        finished = finishFeatures.Update(PrunePureIf(
            finished,
            JointBitSliceAndHfaSolver.FoldIntegerBits(finished),
            includeDeadCode));

        var (afterResiduals, slicedStoreCount, _) = ctx.FoldResidualAccessPaths(
            finished,
            sliceLeftoverStores: true,
            coalesceCompleteValues: true,
            resolveLeftoverLanes: true,
            normalizeValueBlockCopies: false);
        finished = finishFeatures.Update(afterResiduals);

        if (slicedStoreCount > 0 || ctx.AcquireWorklist(finished).HasAnyBlockWithUnresolvedLoad)
        {
            finished = finishFeatures.Update(PrunePureIf(
                finished,
                ConstantPoolFolding.Apply(finished, ctx.Constants, ctx.Abi, ctx.FieldLookup).Method,
                includeDeadCode));
        }

        if (finishFeatures.HasAny(SemanticFeatureMask.HasCompoundOrLane))
        {
            var (afterBitAlgebra, algebraFolded) = JointBitSliceAndHfaSolver.ReduceAlgebraicBitSlices(
                finished,
                ctx.FieldLookup,
                ctx.Abi,
                projectCompoundParts: true);
            if (algebraFolded > 0)
            {
                finished = finishFeatures.Update(SweepIncrementalIf(ctx, afterBitAlgebra, includeDeadCode));
            }

            var leftoverParts = UnifiedSimdScalarizer.Apply(finished, ctx.FieldLookup, projectCompoundParts: true);
            if (leftoverParts.Folded > 0)
            {
                finished = finishFeatures.Update(SweepIncrementalIf(ctx, leftoverParts.Method, includeDeadCode));
            }
        }

        if (finishFeatures.HasAny(SemanticFeatureMask.HasUnityMathTypes))
        {
            finished = finishFeatures.Update(PrunePureIf(
                finished,
                QuaternionMultiplyFolding.Apply(finished).Method,
                includeDeadCode));
        }

        var leftovers = IsStateMachineBody(finished)
            || !finishFeatures.HasAny(SemanticFeatureMask.HasUnresolvedLoad | SemanticFeatureMask.HasUnresolvedStore)
            ? new LeftoverSiteChoiceResult(finished, 0)
            : LeftoverSiteChoice.Apply(finished, ctx.FieldLookup, ctx.DispatchResolver as INamedMethodResolver);
        if (leftovers.Folded > 0)
        {
            finished = finishFeatures.Update(leftovers.Method);
        }

        if (finishFeatures.HasAny(SemanticFeatureMask.HasMultiBlock)
            && finishFeatures.HasAny(SemanticFeatureMask.HasFrameAddress | SemanticFeatureMask.HasUnresolvedStore))
        {
            var deadStackPhis = StackValueTypeCtorFolding.PromoteDeadOverwriteStackPhis(finished, ctx.FieldLookup);
            if (deadStackPhis.Folded > 0)
            {
                finished = finishFeatures.Update(SweepIncrementalIf(ctx, deadStackPhis.Method, includeDeadCode));
            }
        }

        if (finishFeatures.HasAny(SemanticFeatureMask.HasFrameAddress | SemanticFeatureMask.HasUnresolvedStore))
        {
            finished = finishFeatures.Update(includeDeadCode
                ? ctx.DropDeadFrameStoresAndPromote(finished)
                : ctx.SolveFrameSlots(finished, includeStackForwarding: false, includeFrameRecovery: false, includeDeadFrameStoreClean: false, includeFramePromotion: true));
        }

        var lateImplicitChecks = ctx.SolveChecks(finished, includeStores: true);
        if (!ReferenceEquals(lateImplicitChecks, finished))
        {
            finished = StraightLineMerge.Apply(
                SweepIncrementalIf(ctx, lateImplicitChecks, includeDeadCode),
                ctx.JumpTables);
        }

        finished = ConditionCodeFolding.TypeReferenceSelects(finished, ctx.FieldLookup);
        finished = UnmanagedPointerTyping.Apply(finished, ctx.FieldLookup);
        finished = FloatBitPatternFolding.Apply(
            finished,
            ctx.FieldLookup as IMethodDeclarationLookup,
            spellLeftovers: true,
            ctx.Abi).Method;
        finished = DelegateEndInvoke.FoldUnbox(finished, ctx.FieldLookup);
        finished = FloatBitPatternFolding.FoldFloatBitPatternLocals(finished, ctx.FieldLookup).Method;
        finished = ComparisonConstantSignedness.Apply(finished);

        ctx.CancellationToken.ThrowIfCancellationRequested();
        SemanticPipelineContext.GuardExpressionDepth("f15_finished", finished);
        SemanticPipelineContext.TraceStage("f15_finished", finished);
        ctx.Trace("f15_finished", finished);
        return finished;
    }

    private static SemanticMethod FoldConstantIntegerSplatCompoundParts(SemanticMethod method)
    {
        var singleDefs = SemanticDefinitions.Collect(method);
        var changed = false;
        var blocks = new List<SemanticBlock>(method.Blocks.Count);

        foreach (var blk in method.Blocks)
        {
            var blkChanged = false;
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
            foreach (var st in blk.Statements)
            {
                var next = SemanticExpressionRewrite.Statement(st, expr =>
                {
                    if (expr is not SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part",
                            Arguments: [var src, var laneArg, ..],
                            Type: TypeConstraint.Integer { Width: (8 or 16 or 32 or 64) and var laneBits } intLaneType
                        } partLoad
                        || !SemanticConstants.TryInt64(laneArg, out var laneIdx)
                        || laneIdx < 0)
                    {
                        return expr;
                    }

                    var deref = src is SemanticExpression.Local loc && singleDefs.TryGetValue(loc.Id, out var def) ? def : src;
                    if (deref is not SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "arm64.lane_splat" or "arm64.dup",
                            Arguments: [SemanticExpression.Constant splatConst, ..]
                        }
                        || !SemanticConstants.TryInt64(splatConst, out var rawBits))
                    {
                        return expr;
                    }

                    var laneBytes = laneBits / 8;
                    var laneMask = laneBytes == 8 ? ulong.MaxValue : (1UL << laneBits) - 1UL;
                    if (!BitSliceAlgebra.TryMaterializeConstantBits(unchecked((ulong)rawBits) & laneMask, laneBytes, intLaneType, partLoad.Evidence, out var matConst))
                    {
                        return expr;
                    }

                    blkChanged = true;
                    return matConst;
                });

                builder.Add(next);
            }

            if (blkChanged)
            {
                changed = true;
                blocks.Add(blk with { Statements = builder.ToImmutable() });
            }
            else
            {
                blocks.Add(blk);
            }
        }

        return changed ? SemanticReachability.WithBlocks(method, blocks) : method;
    }

    private static SemanticMethod ExecutePostLoweringAndFinalProjection(SemanticMethod lowered, SemanticPipelineContext ctx, bool includeDeadCode)
    {
        ctx.CancellationToken.ThrowIfCancellationRequested();

        lowered = RunVerified(
            lowered,
            "lower_generic_phi",
            current =>
            {
                var typed = ctx.SolveReceiverSignatures(current);
                return JointBitSliceAndHfaSolver.ReassemblePerFieldStructPhis(typed, ctx.FieldLookup).Method;
            },
            strict: ctx.Request.StrictVerification);

        SemanticMethod afterOutline;
        if (ctx.Callees is null)
        {
            var leftover = AllocationCtorFolding.ApplyLeftoverAllocations(lowered, ctx.FieldLookup);
            var postLeftoverCtors = AllocationCtorFolding.Apply(leftover, ctx.DispatchResolver as INamedMethodResolver, ctx.FieldLookup);
            afterOutline = postLeftoverCtors.Folded > 0
                ? SweepIncrementalIf(ctx, postLeftoverCtors.Method, includeDeadCode)
                : leftover;
        }
        else
        {
            afterOutline = RunVerified(
                lowered,
                "lower_outlining",
                current =>
                {
                    var outlined = CalleeOutliningFolding.Apply(current, ctx.Callees, ctx.CancellationToken);
                    SemanticPipelineContext.TraceStage("o01_outlined", outlined.Method);
                    ctx.Trace("o01_outlined", outlined.Method);
                    var result = outlined.Method;
                    if (outlined.Folded > 0)
                    {
                        var outlinedSetters = InlinedSetterFolding.Apply(result, ctx.Getters);
                        if (outlinedSetters.Folded > 0)
                        {
                            result = SweepIncrementalIf(ctx, outlinedSetters.Method, includeDeadCode);
                        }

                        var outlinedCtors = AllocationCtorFolding.Apply(
                            result,
                            ctx.DispatchResolver as INamedMethodResolver,
                            ctx.FieldLookup);
                        if (outlinedCtors.Folded > 0)
                        {
                            result = SweepIncrementalIf(ctx, outlinedCtors.Method, includeDeadCode);
                        }
                    }

                    var withLeftovers = AllocationCtorFolding.ApplyLeftoverAllocations(result, ctx.FieldLookup);
                    var mergedCtors = AllocationCtorFolding.Apply(
                        withLeftovers,
                        ctx.DispatchResolver as INamedMethodResolver,
                        ctx.FieldLookup);
                    return mergedCtors.Folded > 0
                        ? SweepIncrementalIf(ctx, mergedCtors.Method, includeDeadCode)
                        : withLeftovers;
                },
                strict: ctx.Request.StrictVerification);
        }

        return RunVerified(
            afterOutline,
            "analyse",
            current => FinalizeUnifiedMethod(current, ctx, includeDeadCode),
            strict: ctx.Request.StrictVerification);
    }

    private static SemanticMethod FinalizeUnifiedMethod(SemanticMethod method, SemanticPipelineContext ctx, bool includeDeadCode)
    {
        ctx.CancellationToken.ThrowIfCancellationRequested();
        method = JointBitSliceAndHfaSolver.FoldDivisibilityTests(method).Method;
        method = ctx.SolveDispatchProtocolStep(
            method,
            includeTypeHandlesAndBoxes: false,
            includeFgsValues: false,
            includeRuntimeStructures: true);

        if (SemanticPipelineContext.Engine("framebytes"))
        {
            var beforeFrameForward = method;
            method = ctx.SolveFrameSlots(
                method,
                includeStackForwarding: false,
                includeFrameCopies: true,
                forwardOnlyFrameCopies: true,
                dropDeadFrameCopyStores: includeDeadCode);
            if (!ReferenceEquals(method, beforeFrameForward))
            {
                method = ctx.FoldResidualAccessPaths(method, sliceLeftoverStores: true).Method;
                var builtForwarded = RegisterValueConstructionFolding.Apply(method, ctx.FieldLookup);
                if (builtForwarded.Folded > 0)
                {
                    method = SweepIncrementalIf(ctx, builtForwarded.Method, includeDeadCode);
                }
            }
        }

        ctx.CancellationToken.ThrowIfCancellationRequested();
        SemanticMethod? afterFirstCore = null;
        if (SemanticPipelineContext.Engine("precise"))
        {
            method = includeDeadCode
                ? ctx.SolveCoreFourDomain(method, includeFirstWord: true, finalizeLateReturns: false).Method
                : UnifiedJointSolver.Solve(method, ctx.FieldLookup, ctx.Abi, ctx.MemorySsa, includeFirstWord: true, finalizeLateReturns: false, ctx.AcquireWorklist(method), ctx.CancellationToken, includeDeadCode: false).Method;
            afterFirstCore = method;
        }

        method = ctx.FoldResidualAccessPaths(method, sliceLeftoverStores: false, normalizeValueBlockCopies: true).Method;
        var stackArguments = FrameAndByteIntervalLattice.LandEntryStackArguments(method, ctx.FieldLookup);
        if (stackArguments.Landed > 0)
        {
            method = SweepIncrementalIf(ctx, stackArguments.Method, includeDeadCode);
        }

        method = UnifiedTypeConstraintSolver.TypeValueContextConstants(method, ctx.FieldLookup).Method;
        method = GenericReceiverSignatureTyping.RestoreDeclaredObjectReturns(method, ctx.FieldLookup as IMethodReturnTypeLookup);
        method = UnifiedTypeConstraintSolver.FoldReceiverDowncasts(method, ctx.FieldLookup);
        method = CalleeOutliningFolding.DropInlinedConstructors(method, ctx.Callees);

        var skipSecondCore = ReferenceEquals(method, afterFirstCore);
        if (skipSecondCore)
        {
            var lateRet = LateSecondReturnLaneFolding.Apply(method, ctx.Abi, final: true);
            if (lateRet.Folded > 0)
            {
                method = lateRet.Method;
                skipSecondCore = false;
            }
        }

        if (!skipSecondCore)
        {
            method = includeDeadCode
                ? ctx.SolveCoreFourDomain(method, includeFirstWord: false, finalizeLateReturns: true).Method
                : UnifiedJointSolver.Solve(method, ctx.FieldLookup, ctx.Abi, ctx.MemorySsa, includeFirstWord: false, finalizeLateReturns: true, ctx.AcquireWorklist(method), ctx.CancellationToken, includeDeadCode: false).Method;
        }

        method = JointAccessPathSolver.LowerLocAlloc(method, out var locAllocFolded);
        if (locAllocFolded > 0)
        {
            method = SweepIncrementalIf(ctx, method, includeDeadCode);
        }

        method = JointAccessPathSolver.MaterializePinnedDataPointers(method, ctx.FieldLookup, ctx.Abi);
        method = UnmanagedPointerTyping.Apply(method, ctx.FieldLookup);
        method = JointAccessPathSolver.LowerUnmanagedMemoryAccesses(method, ctx.FieldLookup, ctx.Abi);
        method = JointAccessPathSolver.LowerDynamicBlockMemoryCalls(method, out var loweredBlockCalls, ctx.FieldLookup);
        if (loweredBlockCalls > 0)
        {
            var (forwardedAfterBlockLower, blockForwarded) = JointMemoryAndFrameSolver.Apply(
                method,
                ctx.FieldLookup,
                ctx.Abi);
            if (blockForwarded > 0)
            {
                method = SweepIncrementalIf(ctx, forwardedAfterBlockLower, includeDeadCode);
            }
        }

        method = ConcurrencyAndPInvokeFolding.Apply(method, out _, ctx.FieldLookup, ctx.FieldLookup as IMethodDeclarationLookup);

        if (ctx.Getters is not null)
        {
            var getters = InlinedGetterFolding.Apply(method, ctx.Getters);
            if (getters.Folded > 0)
            {
                method = SweepIncrementalIf(ctx, ConditionCodeFolding.Apply(getters.Method).Method, includeDeadCode);
            }
        }

        var simdScalarized = UnifiedSimdScalarizer.Apply(method, ctx.FieldLookup, projectCompoundParts: true);
        if (simdScalarized.Folded > 0)
        {
            method = SweepIncrementalIf(ctx, simdScalarized.Method, includeDeadCode);
        }

        method = FrameAndByteIntervalLattice.NormalizePrimitiveMValueFieldWrites(method, ctx.FieldLookup);
        method = FrameAndByteIntervalLattice.ForwardInteriorStructSlots(method, ctx.FieldLookup);
        if (includeDeadCode)
        {
            method = DeadFrameStoreElimination.Apply(method, includeRawFrameStores: true);
        }
        if (new SemanticFeatureTracker(method).HasAny(SemanticFeatureMask.HasFrameAddress | SemanticFeatureMask.HasUnresolvedLoad | SemanticFeatureMask.HasUnresolvedStore))
        {
            var latePromoted = 0;
            method = FrameAndByteIntervalLattice.PromoteScalarAndStructFrameSlots(method, ref latePromoted, ctx.FieldLookup, ctx.Abi);
            if (latePromoted > 0)
            {
                method = FrameAndByteIntervalLattice.NormalizePrimitiveMValueFieldWrites(method, ctx.FieldLookup);
                method = FrameAndByteIntervalLattice.ForwardInteriorStructSlots(method, ctx.FieldLookup);
                if (includeDeadCode)
                {
                    method = DeadFrameStoreElimination.Apply(method, includeRawFrameStores: true);
                }
            }
        }
        method = includeDeadCode ? ctx.SweepDeadCodeFinal(method) : ctx.SolveChecks(method);
        method = ComparisonConstantSignedness.Apply(method);

        ctx.CancellationToken.ThrowIfCancellationRequested();
        SemanticPipelineContext.GuardExpressionDepth("z1_analysed", method);
        ctx.Trace("z1_analysed", method);
        var undefinedLocals = SemanticDefUse.UndefinedReads(method);
        if (undefinedLocals.Count > 0)
        {
            method.Diagnostics.Warn(
                "SEMANTIC_DEFUSE_UNDEF",
                $"语义分析终态存在 {undefinedLocals.Count} 个被读但未定义的局部：{string.Join(", ", undefinedLocals.OrderBy(id => id).Take(8))}");
        }

        SemanticPipelineContext.TraceStage("z1_analysed", method);
        return ResidueCensus.Report(method);
    }

    public static SemanticMethod GateAndFoldUndefinedReads(SemanticMethod method, bool includeDeadCode = true)
    {
        ArgumentNullException.ThrowIfNull(method);
        var undefinedLocals = SemanticDefUse.UndefinedReads(method);
        if (undefinedLocals.Count > 0)
        {
            RemoveStoredIntoExemptions(method, undefinedLocals);
        }

        if (undefinedLocals.Count > 0)
        {
            var definitions = SemanticDefinitions.CollectSeeingThroughCopies(method);
            var gatedCount = 0;
            var rewritten = new Dictionary<int, SemanticBlock>();
            foreach (var block in method.Blocks)
            {
                var changed = false;
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                foreach (var statement in block.Statements)
                {
                    var next = SemanticExpressionRewrite.StatementReads(
                        statement,
                        node =>
                        {
                            if (node is SemanticExpression.RuntimeIntrinsic
                                {
                                    Name: "load.unknown" or "load.compound" or "load.compound_part" or "load.writeback",
                                    Arguments.Length: > 0
                                } read
                                && TryFindNeverAssignedBaseLocal(read.Arguments[0], undefinedLocals, definitions, out var undefId))
                            {
                                gatedCount++;
                                method.Diagnostics.Warn(
                                    "UNDEF_READ",
                                    $"未恢复的未定义局部 local#{undefId} 上的原始读取 {read.Name}，已保留为 Unknown。");
                                return new SemanticExpression.Unknown(
                                    $"未恢复的未定义读取 {read.Name}(local#{undefId})",
                                    null,
                                    read.Type,
                                    read.Evidence);
                            }

                            return node;
                        },
                        descendIntoLambdas: true);
                    if (!ReferenceEquals(next, statement))
                    {
                        changed = true;
                    }

                    statements.Add(next);
                }

                if (changed)
                {
                    rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
                }
            }

            if (gatedCount > 0)
            {
                method = SemanticReachability.KeepReachable(method, rewritten);
            }
        }

        var foldedUndef = UndefinedReadFolding.Apply(method).Method;
        return includeDeadCode ? DceIfChanged(method, foldedUndef) : foldedUndef;
    }

    private static void RemoveStoredIntoExemptions(SemanticMethod method, HashSet<int> undefinedLocals)
    {
        foreach (var statement in SemanticMethodWalk.AllStatements(method))
        {
            ExemptStoreStatement(statement, undefinedLocals);
            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (expr is SemanticExpression.Lambda { Graph: { } graph })
                {
                    foreach (var graphStatement in graph.Blocks.SelectMany(block => block.Statements))
                    {
                        ExemptStoreStatement(graphStatement, undefinedLocals);
                    }
                }
            }
        }

        static void ExemptStoreStatement(SemanticStatement statement, HashSet<int> undefinedLocals)
        {
            if (statement is not SemanticStatement.StoreIntrinsic store || store.Arguments.Length < 2)
            {
                return;
            }

            var valueCount = FrameByteIntervals.ValueOperandCount(store);
            var addrStart = valueCount > 0 && valueCount < store.Arguments.Length ? valueCount : 1;
            for (var i = addrStart; i < store.Arguments.Length; i++)
            {
                if (store.Arguments[i] is SemanticExpression.Local local)
                {
                    undefinedLocals.Remove(local.Id);
                }
            }
        }
    }

    private static bool TryFindNeverAssignedBaseLocal(
        SemanticExpression expression,
        IReadOnlySet<int> undefinedLocals,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int localId)
    {
        localId = -1;
        for (var depth = 0; depth < 6; depth++)
        {
            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" })
            {
                return false;
            }

            if (expression is not SemanticExpression.Local local)
            {
                return false;
            }

            if (undefinedLocals.Contains(local.Id))
            {
                localId = local.Id;
                return true;
            }

            if (!definitions.TryGetValue(local.Id, out var definition) || ReferenceEquals(definition, expression))
            {
                return false;
            }

            expression = definition;
        }

        return false;
    }

    public static SemanticMethod RunFixpoint(
        SemanticMethod method,
        int maxRounds,
        Func<SemanticMethod, SemanticMethod> roundBody,
        bool dceOnChange = false,
        CancellationToken cancellationToken = default,
        string? stageName = null,
        int maxExpressionDepth = DefaultMaxExpressionDepth)
    {
        if (maxRounds <= 0)
        {
            return method;
        }

        var result = UnifiedJointSolver.SolveRewrite(
            method,
            roundBody,
            null,
            cancellationToken,
            maxRounds,
            dceOnChange,
            maxExpressionDepth);
        if (result.Termination != JointSolveTermination.FixedPoint)
        {
            result.Method.Diagnostics.Warn(
                result.Termination == JointSolveTermination.ExpressionDepthLimit ? "PHASE_DEPTH_STOP" : result.DiagnosticCode,
                $"{stageName ?? "fixpoint"} 第 {result.Rounds} 轮未收敛，原因 {result.Termination}。");
        }

        return result.Method;
    }

    public static SemanticMethod SyncAndAudit(SemanticMethod method, bool? strict = null)
    {
        method.Locals.SyncFromBlocks(method.Blocks);
        var mode = Environment.GetEnvironmentVariable("IL2CPP_VERIFY_SEMANTIC");
        var effectiveStrict = strict ?? StrictModeFromEnvironment;
        if (mode == "0" && !effectiveStrict)
        {
            return method;
        }

        var report = SemanticInvariantVerifier.Verify(method, DefaultMaxExpressionDepth);
        var includeAllWarnings = mode == "1";
        foreach (var issue in report.Issues)
        {
            if (issue.Severity == DiagnosticSeverity.Error)
            {
                method.Diagnostics.Error(issue.Code, issue.Message);
            }
            else if (issue.Severity == DiagnosticSeverity.Warning
                && (includeAllWarnings || string.Equals(issue.Code, "SEM002", StringComparison.Ordinal)))
            {
                method.Diagnostics.Warn(issue.Code, issue.Message);
            }
        }

        if (effectiveStrict && !report.IsValid)
        {
            var first = report.Issues.First(i => i.Severity == DiagnosticSeverity.Error);
            throw new InvalidOperationException(
                $"严格语义校验失败：{first.Code}（{first.Message}）。");
        }

        return method;
    }

    public static SemanticMethod RunVerified(
        SemanticMethod method,
        string phaseName,
        Func<SemanticMethod, SemanticMethod> transform,
        int maxExpressionDepth = DefaultMaxExpressionDepth,
        bool? strict = null)
    {
        var effectiveStrict = strict ?? StrictModeFromEnvironment;
        SemanticMethod candidate;
        try
        {
            candidate = transform(method);
        }
        catch (Exception exception) when (exception is not OperationCanceledException)
        {
            if (effectiveStrict)
            {
                method.Diagnostics.Error(
                    "PHASE_FAULT",
                    $"阶段 {phaseName} 在严格模式下抛出异常 {exception.GetType().Name}：{exception.Message}");
                throw;
            }

            method.Diagnostics.Warn(
                "PHASE_FAULT_ROLLBACK",
                $"阶段 {phaseName} 抛出异常 {exception.GetType().Name}（{exception.Message}），已自动回滚保持等价 IR。");
            return method;
        }

        if (ReferenceEquals(candidate, method))
        {
            return method;
        }

        var report = SemanticInvariantVerifier.Verify(candidate, maxExpressionDepth);
        if (!report.IsValid)
        {
            var first = report.Issues.First(i => i.Severity == DiagnosticSeverity.Error);
            if (effectiveStrict)
            {
                candidate.Diagnostics.Error(
                    "PHASE_INVARIANT",
                    $"阶段 {phaseName} 在严格模式下触发不变量违例 {first.Code}（{first.Message}）。");
                throw new InvalidOperationException(
                    $"阶段 {phaseName} 触发语义不变量违例 {first.Code}：{first.Message}");
            }

            method.Diagnostics.Warn(
                "PHASE_ROLLBACK",
                $"阶段 {phaseName} 触发不变量违例 {first.Code}（{first.Message}），已自动回滚保持等价 IR。");
            return method;
        }

        candidate.IsFullySharedGeneric |= method.IsFullySharedGeneric;
        return candidate;
    }

    public static SemanticMethod DceIfChanged(SemanticMethod before, SemanticMethod after)
    {
        if (ReferenceEquals(before, after))
        {
            return after;
        }

        var worklist = new IncrementalJointWorklist(after);
        JointDeadCodeSolver.SweepFinal(worklist);
        return worklist.Current;
    }

    public static bool HasUnresolvedMemoryOps(SemanticMethod method, bool includeStores, bool includeLoads)
    {
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (includeStores)
                {
                    if (statement is SemanticStatement.StoreIntrinsic store
                        && SemanticIntrinsicClassifier.IsUnresolvedStore(store.Kind))
                    {
                        return true;
                    }

                    if (statement is SemanticStatement.Expression
                        {
                            Value: SemanticExpression.RuntimeIntrinsic
                            {
                                Kind: SemanticIntrinsicKind.CallUnknown or SemanticIntrinsicKind.CallIndirect
                            }
                        })
                    {
                        return true;
                    }
                }

                if (includeLoads)
                {
                    foreach (var expression in SemanticExpressionWalk.All(statement))
                    {
                        if (expression is SemanticExpression.RuntimeIntrinsic intrinsic
                            && SemanticIntrinsicClassifier.IsUnresolvedLoad(intrinsic.Kind))
                        {
                            return true;
                        }
                    }
                }
            }
        }

        return false;
    }

    public static bool HasUnresolvedLoads(SemanticMethod method) =>
        HasUnresolvedMemoryOps(method, includeStores: false, includeLoads: true);

    public static bool HasUnresolvedStores(SemanticMethod method) =>
        HasUnresolvedMemoryOps(method, includeStores: true, includeLoads: false);

    private static bool IsStateMachineBody(SemanticMethod method) =>
        DisplayClassLambdaFolding.IsStateMachineName(method.Method.DeclaringType.Name)
        && (string.Equals(method.Method.Name, "MoveNext", StringComparison.Ordinal)
            || method.Method.Name.EndsWith(".MoveNext", StringComparison.Ordinal));
}
