using System.Collections.Immutable;
using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Simd;

namespace Khymics.Decompiler.Semantics.JointSolver;

public static partial class UnifiedJointSolver
{
    /// <summary>
    /// Domain 1（符号地址、归纳游标、数组/Span/非托管指针、.rodata 常量表、元数据槽解引用）便捷入口。
    /// </summary>
    public static UnifiedJointSolveResult SolveAccessPaths(
        SemanticMethod method,
        IInstanceFieldLookup? fields = null,
        IAbiLayoutClassifier? abi = null,
        IStaticFieldLookup? statics = null,
        IConstantMemoryReader? constants = null,
        JumpTableRegistry? jumpTables = null,
        BytePartitionedMemorySsa? memorySsa = null,
        bool includeCursorSubstitution = true,
        bool includeUnmanagedPointers = true,
        bool includeDeadCode = true)
    {
        ArgumentNullException.ThrowIfNull(method);
        var inputHadSuppression = method.SuppressDeadCodePruning;
        using var suppressionScope = IncrementalJointWorklist.EnterDeadCodeSuppression(!includeDeadCode);
        if (!includeDeadCode)
        {
            method.SuppressDeadCodePruning = true;
        }

        try
        {
        var effectiveFields = ComposeFieldLookup(fields, statics);
        var effectiveAbi = abi ?? fields as IAbiLayoutClassifier;
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, effectiveFields, effectiveAbi);

        var worklist = new IncrementalJointWorklist(method);
        if (!includeDeadCode)
        {
            SuppressWorklistDeadCode(worklist);
        }
        var slotDeref = SymbolicAddressLattice.DereferenceMetadataSlotAddresses(worklist.Current);
        worklist.Commit(slotDeref.Method, slotDeref.Folded);

        if (constants is not null && worklist.HasAnyBlockWithUnresolvedLoad)
        {
            var splitPages = SymbolicAddressLattice.RecoverSplitAdrpPageLoads(worklist.Current, constants, pointerSize);
            worklist.Commit(splitPages.Method, splitPages.Folded);
            var rodata = SymbolicAddressLattice.LiftRodataConstantLoads(worklist.Current, constants, pointerSize);
            worklist.Commit(rodata.Method, rodata.Folded);
            var pooled = ConstantPoolFolding.Apply(worklist.Current, constants, effectiveAbi, effectiveFields, accountLoweredLiterals: true);
            worklist.Commit(pooled.Method, pooled.Folded);
        }

        var options = new JointConvergenceOptions(
            Fields: effectiveFields,
            Abi: effectiveAbi,
            Constants: constants,
            MemorySsa: memorySsa,
            JumpTables: jumpTables,
            IncludeFirstWord: false,
            IncludeHfaPacking: false,
            ProjectCompoundParts: true,
            IncludeTypeAndAccess: effectiveFields is not null,
            IncludeCursorSubstitution: includeCursorSubstitution,
            IncludeDispatchAndFgs: false,
            IncludeStackForwarding: true,
            IncludeFrameRecovery: false,
            IncludeTypeHandlesAndBoxes: false,
            CancellationToken: DecompilerCancellation.Current)
        {
            IncludeCollections = effectiveFields is not null,
            IncludeDeadCode = includeDeadCode
        };

        var domains = JointDomain.Memory | JointDomain.Forward | JointDomain.Copies;
        if (includeDeadCode)
        {
            domains |= JointDomain.DeadCode;
        }

        if (effectiveFields is not null)
        {
            domains |= JointDomain.Types | JointDomain.Access | JointDomain.Collections | JointDomain.ImplicitChecks;
        }

        var solved = SolveDomains(worklist.Current, options, worklist, domains);

        if (effectiveFields is not null)
        {
            var lateReceivers = UnifiedTypeConstraintSolver.SolveLateReceiverTypes(worklist.Current, effectiveFields, staticLookup: statics);
            if (lateReceivers.Typed > 0 && worklist.Commit(lateReceivers.Method, lateReceivers.Typed))
            {
                JointAccessPathSolver.ApplyIncremental(worklist, effectiveFields, effectiveAbi, constants, exactLoads: true, includeCursorSubstitution: includeCursorSubstitution);
            }

            JointAccessPathSolver.ApplyFinalResidualCleanup(
                worklist,
                effectiveFields,
                constants,
                sliceLeftoverStores: true,
                coalesceCompleteValues: true,
                resolveLeftoverLanes: true,
                normalizeValueBlockCopies: true,
                eliminatePaddingStores: true,
                foldPaddingZeroStores: true);
        }

        if (includeUnmanagedPointers)
        {
            var afterLocAlloc = JointAccessPathSolver.LowerLocAlloc(worklist.Current, out var locAllocFolded);
            if (locAllocFolded > 0)
            {
                worklist.Commit(afterLocAlloc, locAllocFolded);
                if (includeDeadCode)
                {
                    JointDeadCodeSolver.SweepIncremental(worklist);
                }
            }

            var pinned = JointAccessPathSolver.MaterializePinnedDataPointers(worklist.Current, effectiveFields, effectiveAbi);
            worklist.Commit(pinned);
            var typedPtrs = UnmanagedPointerTyping.Apply(worklist.Current, effectiveFields);
            worklist.Commit(typedPtrs);
            var loweredMem = JointAccessPathSolver.LowerUnmanagedMemoryAccesses(worklist.Current, effectiveFields, effectiveAbi);
            worklist.Commit(loweredMem);
            var loweredBlk = JointAccessPathSolver.LowerDynamicBlockMemoryCalls(worklist.Current, out var blkFolded, effectiveFields);
            worklist.Commit(loweredBlk, blkFolded);
        }

        return FinalizeEntrypointResult(
            method,
            worklist.Current,
            worklist.TotalRewrites,
            Math.Max(1, solved.Rounds),
            inputHadSuppression,
            solved.Termination,
            solved.CycleLength);
        }
        finally
        {
            if (!inputHadSuppression)
            {
                method.SuppressDeadCodePruning = false;
            }
        }
    }

    /// <summary>
    /// Domain 2（规范栈帧坐标、Origin 落地、异常辅助栈、字节精确区间前递、栈槽提升、打包通道标量化与位/三角代数）便捷入口。
    /// </summary>
    public static UnifiedJointSolveResult SolveMemoryAndFrame(
        SemanticMethod method,
        IInstanceFieldLookup? fields = null,
        IAbiLayoutClassifier? abi = null,
        BytePartitionedMemorySsa? memorySsa = null,
        IConstantMemoryReader? constants = null,
        IStaticFieldLookup? statics = null,
        IReadOnlyDictionary<int, SsaOperation>? inlinedAt = null,
        bool includeFramePromotion = true,
        bool includeDeadFrameStores = true,
        bool includeBitAndSimdAlgebra = true,
        bool includeDeadCode = true)
    {
        ArgumentNullException.ThrowIfNull(method);
        var inputHadSuppression = method.SuppressDeadCodePruning;
        using var suppressionScope = IncrementalJointWorklist.EnterDeadCodeSuppression(!includeDeadCode);
        if (!includeDeadCode)
        {
            method.SuppressDeadCodePruning = true;
        }

        try
        {
        var effectiveFields = ComposeFieldLookup(fields, statics);
        var effectiveAbi = abi ?? fields as IAbiLayoutClassifier;
        var effectiveDeadFrameStores = includeDeadFrameStores && includeDeadCode;
        var worklist = new IncrementalJointWorklist(method);
        if (!includeDeadCode)
        {
            SuppressWorklistDeadCode(worklist);
        }

        var mat = FrameAndByteIntervalLattice.LandOriginMaterializations(worklist.Current, effectiveFields);
        worklist.Commit(mat);
        var outgoing = FrameAndByteIntervalLattice.LandOutgoingStackArguments(worklist.Current);
        worklist.Commit(outgoing.Method, outgoing.Landed);
        var reloads = FrameAndByteIntervalLattice.LandSpillReloads(worklist.Current);
        worklist.Commit(reloads.Method, reloads.Landed);
        var pieces = FrameAndByteIntervalLattice.LandRegisterPieces(worklist.Current, effectiveFields, constants);
        worklist.Commit(pieces.Method, pieces.Landed);
        var inlinedReads = FrameAndByteIntervalLattice.LandFrameReadsAfterInlining(worklist.Current, inlinedAt);
        worklist.Commit(inlinedReads.Method, inlinedReads.Landed);
        var sretPromoted = FrameAndByteIntervalLattice.PromoteOriginResultBuffers(worklist.Current, effectiveFields);
        worklist.Commit(sretPromoted.Method, sretPromoted.Promoted);

        if (includeBitAndSimdAlgebra)
        {
            var packedLanes = JointBitSliceAndHfaSolver.ScalarizePackedLaneWebs(worklist.Current, effectiveFields);
            worklist.Commit(packedLanes.Method, packedLanes.Split);
            var sinCosPtr = FrameAndByteIntervalLattice.LowerSinCosOutPointers(worklist.Current);
            worklist.Commit(sinCosPtr);
            var sinCos = FrameAndByteIntervalLattice.FoldSinCosOutCalls(worklist.Current);
            worklist.Commit(sinCos.Method, sinCos.Folded);
        }

        var stackArgs = StackArgumentBinding.Apply(worklist.Current, effectiveFields);
        worklist.Commit(stackArgs.Method, stackArgs.Folded);
        var incoming = IncomingStackArgumentFolding.Apply(worklist.Current, effectiveAbi, effectiveFields);
        worklist.Commit(incoming.Method, incoming.Folded);
        var canaryRemoved = JointFrameSlotSolver.RemoveStackProtector(worklist.Current);
        worklist.Commit(canaryRemoved);

        var ownFloors = JointFrameSlotSolver.CaptureOwnFrameReadFloors(worklist.Current);
        JointFrameSlotSolver.ApplyEarlyWideAndCapturedArguments(worklist, effectiveFields, ownFloors);

        var options = new JointConvergenceOptions(
            Fields: effectiveFields,
            Abi: effectiveAbi,
            Constants: constants,
            MemorySsa: memorySsa,
            OwnFrameReads: ownFloors,
            IncludeFirstWord: true,
            IncludeHfaPacking: includeBitAndSimdAlgebra,
            ProjectCompoundParts: true,
            IncludeHfaReturnUses: includeBitAndSimdAlgebra,
            IncludeRegisterValueReconstruction: includeBitAndSimdAlgebra,
            IncludeTypeAndAccess: effectiveFields is not null,
            IncludeDispatchAndFgs: false,
            IncludeStackForwarding: true,
            IncludeFrameRecovery: true,
            IncludeTypeHandlesAndBoxes: false,
            CancellationToken: DecompilerCancellation.Current)
        {
            IncludeDeadCode = includeDeadCode
        };

        var domains = JointDomain.Memory | JointDomain.FrameCopies | JointDomain.Forward | JointDomain.Recover
            | JointDomain.ByValue | JointDomain.Copies;
        if (includeDeadCode)
        {
            domains |= JointDomain.DeadCode;
        }

        if (includeBitAndSimdAlgebra)
        {
            domains |= JointDomain.Registers;
        }
        if (effectiveFields is not null)
        {
            domains |= JointDomain.Locals | JointDomain.Access;
        }
        if (effectiveDeadFrameStores)
        {
            domains |= JointDomain.DeadStores;
        }
        if (includeFramePromotion)
        {
            domains |= JointDomain.Promote;
        }

        var solved = SolveDomains(worklist.Current, options, worklist, domains);

        var entryStack = FrameAndByteIntervalLattice.LandEntryStackArguments(worklist.Current, effectiveFields);
        worklist.Commit(entryStack.Method, entryStack.Landed);

        if (includeBitAndSimdAlgebra)
        {
            var bitAlg = JointBitSliceAndHfaSolver.ReduceBitAndModularAlgebra(
                worklist.Current,
                effectiveFields as IMethodDeclarationLookup);
            worklist.Commit(bitAlg.Method, bitAlg.Folded);
            if (effectiveFields is not null)
            {
                var reassembled = JointBitSliceAndHfaSolver.ReassemblePerFieldStructPhis(worklist.Current, effectiveFields);
                worklist.Commit(reassembled.Method, reassembled.Folded);
            }
        }

        if (effectiveDeadFrameStores)
        {
            var rawCleaned = DeadFrameStoreElimination.Apply(worklist.Current, includeRawFrameStores: true);
            worklist.Commit(rawCleaned);
            if (includeDeadCode)
            {
                JointDeadCodeSolver.SweepIncremental(worklist);
            }
        }

        return FinalizeEntrypointResult(
            method,
            worklist.Current,
            worklist.TotalRewrites,
            Math.Max(1, solved.Rounds),
            inputHadSuppression,
            solved.Termination,
            solved.CycleLength);
        }
        finally
        {
            if (!inputHadSuppression)
            {
                method.SuppressDeadCodePruning = false;
            }
        }
    }

    /// <summary>
    /// Domain 3（双向 HM 类型推断、Web 重定型、FGS 协议、RGCTX / 惰性虚表、装箱拆箱与符号元数据槽统一）便捷入口。
    /// </summary>
    public static UnifiedJointSolveResult SolveProtocolsAndTypes(
        SemanticMethod method,
        IInstanceFieldLookup? fields = null,
        IAbiLayoutClassifier? abi = null,
        IStaticFieldLookup? statics = null,
        IVirtualDispatchResolver? dispatchResolver = null,
        INamedMethodResolver? namedResolver = null,
        IDelegateSignatureLookup? delegateSignatures = null,
        IConstantMemoryReader? constants = null,
        JumpTableRegistry? jumpTables = null,
        bool useCatchFact = true,
        bool includeRuntimeStructures = true,
        bool includeDeadCode = true)
    {
        ArgumentNullException.ThrowIfNull(method);
        var effectiveFields = ComposeFieldLookup(fields, statics);
        var effectiveAbi = abi ?? fields as IAbiLayoutClassifier;
        var effectiveDispatch = ComposeDispatchResolver(dispatchResolver, namedResolver, effectiveFields);
        var hasSp0 = SemanticMethodWalk.AllExpressions(method).Any(e =>
            e is SemanticExpression.Unknown { Reason: var r } && r.Contains("sp#0", StringComparison.Ordinal)
            || e is SemanticExpression.RuntimeIntrinsic { Name: "sp#0" });
        var hasMetadataContext = effectiveFields is not null
            || dispatchResolver is not null
            || namedResolver is not null
            || delegateSignatures is not null
            || constants is not null
            || jumpTables is not null
            || hasSp0;
        var effectiveDeadCode = includeDeadCode && hasMetadataContext;

        var inputHadSuppression = method.SuppressDeadCodePruning;
        using var suppressionScope = IncrementalJointWorklist.EnterDeadCodeSuppression(!effectiveDeadCode);
        if (!effectiveDeadCode)
        {
            method.SuppressDeadCodePruning = true;
        }

        try
        {
        if (method.Locals.Count == 0 && method.Blocks.Count > 0)
        {
            method.Locals.SyncFromBlocks(method.Blocks);
        }

        var worklist = new IncrementalJointWorklist(method);
        if (!effectiveDeadCode)
        {
            SuppressWorklistDeadCode(worklist);
        }
        var earlyHelpers = BoundHelperFolding.ApplyEarly(worklist.Current, effectiveFields);
        worklist.Commit(earlyHelpers.Method, earlyHelpers.Folded);
        var slotDerefs = SymbolicAddressLattice.DereferenceMetadataSlotAddresses(worklist.Current);
        worklist.Commit(slotDerefs.Method, slotDerefs.Folded);

        JointDispatchProtocolSolver.NormalizeRectangularAllocationsAndGuards(
            worklist,
            effectiveFields as IStaticFieldLookup,
            out var fastPaths);

        var options = new JointConvergenceOptions(
            Fields: effectiveFields,
            Abi: effectiveAbi,
            DispatchResolver: effectiveDispatch,
            DelegateSignatures: delegateSignatures,
            Constants: constants,
            JumpTables: jumpTables,
            IncludeFirstWord: false,
            IncludeHfaPacking: false,
            ProjectCompoundParts: true,
            IncludeTypeAndAccess: effectiveFields is not null,
            IncludeDispatchAndFgs: true,
            IncludeRuntimeStructures: includeRuntimeStructures && (effectiveFields is IRuntimeStructureFacts or IStaticFieldLookup),
            IncludeUndefinedMethodInfoArgs: true,
            IncludeExactTypeTests: true,
            IncludeOccurrenceTypeFlow: true,
            IncludeStackForwarding: includeDeadCode && hasSp0,
            IncludeFrameRecovery: false,
            IncludeTypeHandlesAndBoxes: true,
            UseCatchFact: useCatchFact,
            CancellationToken: DecompilerCancellation.Current)
        {
            IncludeDeadCode = effectiveDeadCode
        };

        var domains = JointDomain.Memory | JointDomain.Registers | DispatchDomains(options) | JointDomain.ArrayStores;
        if (effectiveDeadCode)
        {
            domains |= JointDomain.DeadCode;
        }

        if (includeDeadCode && hasMetadataContext)
        {
            domains |= JointDomain.Copies;
        }

        if (options.IncludeStackForwarding)
        {
            domains |= JointDomain.Forward;
        }

        if (effectiveFields is not null)
        {
            domains |= JointDomain.Types | JointDomain.Access | JointDomain.ImplicitChecks;
        }

        var solved = SolveDomains(worklist.Current, options, worklist, domains);

        if (hasMetadataContext || method.ReturnType is not TypeConstraint.Unknown || FullySharedGenericAbi.IsFullySharedGeneric(method))
        {
            var webRetyped = UnifiedTypeConstraintSolver.RetypeWebs(worklist.Current, effectiveFields, effectiveAbi);
            worklist.Commit(webRetyped.Method, webRetyped.Folded);
        }
        var lateRecv = UnifiedTypeConstraintSolver.SolveLateReceiverTypes(worklist.Current, effectiveFields, staticLookup: statics);
        worklist.Commit(lateRecv.Method, lateRecv.Typed);
        var valConsts = UnifiedTypeConstraintSolver.TypeValueContextConstants(worklist.Current, effectiveFields, effectiveAbi);
        worklist.Commit(valConsts.Method, valConsts.Folded);
        var downcasts = UnifiedTypeConstraintSolver.FoldReceiverDowncasts(worklist.Current, effectiveFields);
        worklist.Commit(downcasts);
        var staleByRef = UnifiedTypeConstraintSolver.StaleByRefLocals(worklist.Current);
        worklist.Commit(staleByRef);
        var payloads = BoxingFacts.FoldRecoveredPayloads(worklist.Current, effectiveFields);
        worklist.Commit(payloads.Method, payloads.Folded);

        if (fastPaths > 0)
        {
            worklist.Commit(ThrowFreeBlockEdges.Apply(worklist.Current), fastPaths);
        }

        var finalCandidate = JointDispatchProtocolSolver.ClearUnsplitNonStackHiddenMethodInfo(worklist.Current);
        var finalRewrites = worklist.TotalRewrites;
        return FinalizeEntrypointResult(
            method,
            finalCandidate,
            finalRewrites,
            Math.Max(1, solved.Rounds),
            inputHadSuppression,
            solved.Termination,
            solved.CycleLength);
        }
        finally
        {
            if (!inputHadSuppression)
            {
                method.SuppressDeadCodePruning = false;
            }
        }
    }

    /// <summary>
    /// 全域（Domains 1 ⊗ 2 ⊗ 3，可选含 Domain 4 闭包/状态机归约与后置规范化投影）一体化便捷入口。
    /// </summary>
    public static UnifiedJointSolveResult SolveAll(
        SemanticMethod method,
        IInstanceFieldLookup? fields = null,
        IAbiLayoutClassifier? abi = null,
        IStaticFieldLookup? statics = null,
        IConstantMemoryReader? constants = null,
        INamedMethodResolver? namedResolver = null,
        IVirtualDispatchResolver? dispatchResolver = null,
        IDelegateSignatureLookup? delegateSignatures = null,
        BytePartitionedMemorySsa? memorySsa = null,
        JumpTableRegistry? jumpTables = null,
        IInlinedGetterLookup? getters = null,
        IClosureMethodResolver? closures = null,
        ICalleeOutliningFacts? callees = null,
        CancellationToken cancellationToken = default,
        bool includeDeadCode = true)
    {
        ArgumentNullException.ThrowIfNull(method);
        var inputHadSuppression = method.SuppressDeadCodePruning;
        using var suppressionScope = IncrementalJointWorklist.EnterDeadCodeSuppression(!includeDeadCode);
        if (!includeDeadCode)
        {
            method.SuppressDeadCodePruning = true;
        }

        try
        {
        var effectiveFields = ComposeFieldLookup(fields, statics);
        var effectiveAbi = abi ?? fields as IAbiLayoutClassifier;
        var effectiveDispatch = ComposeDispatchResolver(dispatchResolver, namedResolver, effectiveFields);
        var effectiveGetters = getters ?? effectiveFields as IInlinedGetterLookup;

        var preAnchored = UnifiedStateMachineReducer.AnchorStandaloneStateMachineMoveNext(method, effectiveFields);
        var result = UnifiedSemanticEngine.RunStandalone(
            preAnchored,
            effectiveFields,
            effectiveGetters,
            effectiveAbi,
            constants,
            effectiveDispatch,
            closures,
            delegateSignatures,
            jumpTables,
            callees,
            memorySsa,
            cancellationToken,
            includeDeadCode);

        return FinalizeEntrypointResult(
            method,
            result.Method,
            result.Rewrites,
            Math.Max(1, result.Rounds),
            inputHadSuppression);
        }
        finally
        {
            if (!inputHadSuppression)
            {
                method.SuppressDeadCodePruning = false;
            }
        }
    }

    private static UnifiedJointSolveResult FinalizeEntrypointResult(
        SemanticMethod inputMethod,
        SemanticMethod candidateMethod,
        int recordedRewrites,
        int rounds,
        bool inputHadSuppression,
        JointSolveTermination termination = JointSolveTermination.FixedPoint,
        int cycleLength = 0)
    {
        UnifiedSemanticEngine.PreserveDeclaredLocalMetadata(inputMethod, candidateMethod);
        if (!HasMeaningfulMethodChange(inputMethod, candidateMethod))
        {
            return new UnifiedJointSolveResult(inputMethod, 0, rounds)
            {
                Termination = termination,
                CycleLength = cycleLength
            };
        }

        if (!inputHadSuppression)
        {
            candidateMethod.SuppressDeadCodePruning = false;
        }

        return new UnifiedJointSolveResult(candidateMethod, Math.Max(1, recordedRewrites), rounds)
        {
            Termination = termination,
            CycleLength = cycleLength
        };
    }

    internal static IInstanceFieldLookup? ComposeFieldLookup(
        IInstanceFieldLookup? fields,
        IStaticFieldLookup? statics)
    {
        if (statics is null || ReferenceEquals(fields, statics) || fields is IStaticFieldLookup)
        {
            return fields ?? statics as IInstanceFieldLookup;
        }

        return new StaticAndInstanceLookupBridge(fields, statics);
    }

    internal static IVirtualDispatchResolver? ComposeDispatchResolver(
        IVirtualDispatchResolver? dispatchResolver,
        INamedMethodResolver? namedResolver,
        IInstanceFieldLookup? fields)
    {
        if (namedResolver is null || ReferenceEquals(dispatchResolver, namedResolver) || dispatchResolver is INamedMethodResolver)
        {
            return dispatchResolver ?? namedResolver as IVirtualDispatchResolver;
        }

        return new NamedAndDispatchResolverBridge(dispatchResolver, namedResolver, fields);
    }

    private sealed class StaticAndInstanceLookupBridge(
        IInstanceFieldLookup? instanceLookup,
        IStaticFieldLookup staticLookup) : IInstanceFieldLookup, IStaticFieldLookup
    {
        public InstanceFieldBinding? FindInstanceField(TypeKey owner, long offset, TypeKey? contextDeclaringType = null) =>
            instanceLookup?.FindInstanceField(owner, offset, contextDeclaringType);

        public IReadOnlyList<InstanceFieldBinding> InstanceFieldsAt(TypeKey owner, long offset, TypeKey? contextDeclaringType = null) =>
            instanceLookup?.InstanceFieldsAt(owner, offset, contextDeclaringType) ?? [];

        public long? InstanceFieldOffset(FieldKey field) => instanceLookup?.InstanceFieldOffset(field);

        public long? InstanceFieldOffset(TypeKey owner, FieldKey field, TypeKey? contextDeclaringType = null) =>
            instanceLookup?.InstanceFieldOffset(owner, field, contextDeclaringType);

        public InstanceFieldBinding? FindAdjacentInstanceField(TypeKey owner, string fieldName, int delta, TypeKey? contextDeclaringType = null) =>
            instanceLookup?.FindAdjacentInstanceField(owner, fieldName, delta, contextDeclaringType);

        public TypeConstraint? ContainerElementTypeOf(FieldKey container) => instanceLookup?.ContainerElementTypeOf(container);

        public InstanceFieldBinding? FindInstanceFieldUsedAs(TypeKey owner, long offset, TypeKey usedAs, TypeKey? contextDeclaringType = null) =>
            instanceLookup?.FindInstanceFieldUsedAs(owner, offset, usedAs, contextDeclaringType);

        public InstanceFieldBinding? FindInstanceFieldByName(TypeKey owner, string fieldName, TypeKey? contextDeclaringType = null) =>
            instanceLookup?.FindInstanceFieldByName(owner, fieldName, contextDeclaringType);

        public TypeKey? DirectBaseType(TypeKey type) => instanceLookup?.DirectBaseType(type);

        public InstanceFieldBinding? FindClassFieldByIndex(TypeKey owner, int index, TypeKey? contextDeclaringType = null) =>
            instanceLookup?.FindClassFieldByIndex(owner, index, contextDeclaringType);

        public InstanceFieldBinding? FindClassStaticFieldByIndex(TypeKey owner, int index, TypeKey? contextDeclaringType = null) =>
            instanceLookup?.FindClassStaticFieldByIndex(owner, index, contextDeclaringType);

        public IReadOnlyList<(long Offset, InstanceFieldBinding Field)>? CompleteUnboxedInstanceFields(TypeKey owner, TypeKey? contextDeclaringType = null) =>
            instanceLookup?.CompleteUnboxedInstanceFields(owner, contextDeclaringType);

        public int? UnboxedInstanceSize(TypeKey owner, TypeKey? contextDeclaringType = null) =>
            instanceLookup?.UnboxedInstanceSize(owner, contextDeclaringType);

        public bool? IsValueType(TypeKey owner, TypeKey? contextDeclaringType = null) =>
            instanceLookup?.IsValueType(owner, contextDeclaringType);

        public ImmutableArray<ValueTypeField>? ValueTypeInstanceFields(TypeKey owner, TypeKey? contextDeclaringType = null) =>
            instanceLookup?.ValueTypeInstanceFields(owner, contextDeclaringType);

        public bool? IsAssignableTo(TypeKey type, TypeKey target, TypeKey? contextDeclaringType = null) =>
            instanceLookup?.IsAssignableTo(type, target, contextDeclaringType);

        public TypeKey? CommonSupertype(IReadOnlyList<TypeKey> types, TypeKey? contextDeclaringType = null) =>
            instanceLookup?.CommonSupertype(types, contextDeclaringType);

        public TypeKey? CommonSupertype(IReadOnlyList<TypeKey> types, TypeKey? contextDeclaringType, IReadOnlyList<TypeKey>? requiredUpperBounds) =>
            instanceLookup?.CommonSupertype(types, contextDeclaringType, requiredUpperBounds);

        public TypeKey? ConstraintClassOf(TypeKey parameter) => instanceLookup?.ConstraintClassOf(parameter);

        public bool HasValueTypeConstraint(TypeKey parameter) => instanceLookup?.HasValueTypeConstraint(parameter) ?? false;

        public bool? IsInterface(TypeKey type, TypeKey? contextDeclaringType = null) => instanceLookup?.IsInterface(type, contextDeclaringType);

        public bool? IsAbstractType(TypeKey type, TypeKey? contextDeclaringType = null) => instanceLookup?.IsAbstractType(type, contextDeclaringType);

        public bool? LayoutVariesWithGenericParameter(TypeKey type, TypeKey? contextDeclaringType = null) =>
            instanceLookup?.LayoutVariesWithGenericParameter(type, contextDeclaringType);

        public long? StaticFieldsDisplacement => staticLookup.StaticFieldsDisplacement;
        public long? DefaultsStringClassDisplacement => staticLookup.DefaultsStringClassDisplacement;
        public TypeKey? DefaultsClassAt(long offset) => staticLookup.DefaultsClassAt(offset);
        public long? CastClassDisplacement => staticLookup.CastClassDisplacement;
        public long? TypeHierarchyDisplacement => staticLookup.TypeHierarchyDisplacement;
        public long? TypeHierarchyDepthDisplacement => staticLookup.TypeHierarchyDepthDisplacement;
        public long? MethodInfoKlassDisplacement => staticLookup.MethodInfoKlassDisplacement;
        public long? ClassRgctxDataDisplacement => staticLookup.ClassRgctxDataDisplacement;
        public long? MethodInfoRgctxDataDisplacement => staticLookup.MethodInfoRgctxDataDisplacement;
        public long? MethodInfoMethodPointerDisplacement => staticLookup.MethodInfoMethodPointerDisplacement;
        public long? MethodInfoInvokerMethodDisplacement => staticLookup.MethodInfoInvokerMethodDisplacement;
        public long? MethodInfoVirtualMethodPointerDisplacement => staticLookup.MethodInfoVirtualMethodPointerDisplacement;
        public bool? MethodInfoInvokerHasReturnPointer => staticLookup.MethodInfoInvokerHasReturnPointer;
        public long? PointerSize => staticLookup.PointerSize;
        public long? InterfaceOffsetsCountDisplacement => staticLookup.InterfaceOffsetsCountDisplacement;
        public long? InterfaceOffsetsDisplacement => staticLookup.InterfaceOffsetsDisplacement;
        public long? VtableDisplacement => staticLookup.VtableDisplacement;
        public long? ClassStackSlotSizeDisplacement => staticLookup.ClassStackSlotSizeDisplacement;
        public long? ClassInstanceSizeDisplacement => staticLookup.ClassInstanceSizeDisplacement;
        public long? ClassFieldsDisplacement => staticLookup.ClassFieldsDisplacement;
        public long? ClassParentDisplacement => staticLookup.ClassParentDisplacement;
        public long? ClassNameDisplacement => staticLookup.ClassNameDisplacement;
        public long? ClassNamespaceDisplacement => staticLookup.ClassNamespaceDisplacement;
        public long? ClassElementClassDisplacement => staticLookup.ClassElementClassDisplacement;
        public long? ClassElementSizeDisplacement => staticLookup.ClassElementSizeDisplacement;
        public InstanceFieldBinding? UniqueLiteralField(TypeKey owner, TypeKey valueType) => staticLookup.UniqueLiteralField(owner, valueType);
        public long? FieldInfoSize => staticLookup.FieldInfoSize;
        public long? FieldInfoOffsetDisplacement => staticLookup.FieldInfoOffsetDisplacement;
        public long? FieldInfoParentDisplacement => staticLookup.FieldInfoParentDisplacement;
        public long? ClassByvalArgDisplacement => staticLookup.ClassByvalArgDisplacement;
        public long? TypeValuetypeDisplacement => staticLookup.TypeValuetypeDisplacement;
        public long? ClassValueTypeWordDisplacement => staticLookup.ClassValueTypeWordDisplacement;
        public long? DelegateTargetDisplacement => staticLookup.DelegateTargetDisplacement;
        public MetadataUsageBinding? FindRgctxSlot(MethodKey method, int slotIndex) => staticLookup.FindRgctxSlot(method, slotIndex);
        public int RgctxSlotCount(MethodKey method) => staticLookup.RgctxSlotCount(method);
        public MetadataUsageBinding? FindClassRgctxSlot(TypeKey owner, int slotIndex) => staticLookup.FindClassRgctxSlot(owner, slotIndex);
        public int ClassRgctxSlotCount(TypeKey owner) => staticLookup.ClassRgctxSlotCount(owner);
        public long? ObjectHeaderSize => staticLookup.ObjectHeaderSize;
        public InstanceFieldBinding? FindStaticField(TypeKey owner, long offset) => staticLookup.FindStaticField(owner, offset);
        public long? StaticFieldOffset(FieldKey field) => staticLookup.StaticFieldOffset(field);
        public ImmutableArray<ValueTypeField>? CompleteStaticFields(TypeKey owner) => staticLookup.CompleteStaticFields(owner);
        public InstanceFieldBinding? FindStaticField(TypeKey owner, long offset, TypeKey? contextDeclaringType) =>
            staticLookup.FindStaticField(owner, offset, contextDeclaringType);
        public InstanceFieldBinding? FindThreadStaticField(TypeKey owner, long offset, TypeKey? contextDeclaringType = null) =>
            staticLookup.FindThreadStaticField(owner, offset, contextDeclaringType);
        public bool HasThreadStaticFields(TypeKey owner, TypeKey? contextDeclaringType = null) =>
            staticLookup.HasThreadStaticFields(owner, contextDeclaringType);
        public InstanceFieldBinding? FindAdjacentStaticField(TypeKey owner, string fieldName, int delta, TypeKey? contextDeclaringType = null) =>
            staticLookup.FindAdjacentStaticField(owner, fieldName, delta, contextDeclaringType);
    }

    private sealed class NamedAndDispatchResolverBridge(
        IVirtualDispatchResolver? dispatch,
        INamedMethodResolver named,
        IInstanceFieldLookup? fields) : IVirtualDispatchResolver, INamedMethodResolver
    {
        public DispatchMethodInfo? ResolveInterfaceMethod(string interfaceFullName, int slot) =>
            dispatch?.ResolveInterfaceMethod(interfaceFullName, slot);

        public DispatchMethodInfo? ResolveInterfaceMethod(TypeKey interfaceType, int slot) =>
            dispatch?.ResolveInterfaceMethod(interfaceType, slot);

        public DispatchMethodInfo? ResolveInterfaceMethod(string interfaceFullName, int slot, TypeKey? contextDeclaringType) =>
            dispatch?.ResolveInterfaceMethod(interfaceFullName, slot, contextDeclaringType);

        public DispatchMethodInfo? ResolveInterfaceMethod(string interfaceFullName, int slot, TypeKey? contextDeclaringType, string? assembly) =>
            dispatch?.ResolveInterfaceMethod(interfaceFullName, slot, contextDeclaringType, assembly);

        public DispatchMethodInfo? ResolveInterfaceMethodOnType(TypeKey receiverType, TypeKey interfaceType, int interfaceSlot) =>
            dispatch?.ResolveInterfaceMethodOnType(receiverType, interfaceType, interfaceSlot);

        public InterfaceDispatchFacts? DispatchLayout => dispatch?.DispatchLayout;
        public DelegateInvokeFacts? DelegateLayout => dispatch?.DelegateLayout;
        public IInstanceFieldLookup? InstanceFields => dispatch?.InstanceFields ?? fields;

        public DispatchMethodInfo? ResolveVirtualMethod(TypeKey receiverType, int vtableSlot) =>
            dispatch?.ResolveVirtualMethod(receiverType, vtableSlot);

        public DispatchMethodInfo? ResolveVirtualMethodAlongChain(TypeKey receiverType, int vtableSlot) =>
            dispatch?.ResolveVirtualMethodAlongChain(receiverType, vtableSlot);

        public DispatchMethodInfo? ResolveVirtualMethodOnOwnChain(TypeKey receiverType, int vtableSlot) =>
            dispatch?.ResolveVirtualMethodOnOwnChain(receiverType, vtableSlot);

        public bool TypeDeclaresInstanceMethod(TypeKey type, string name) =>
            dispatch?.TypeDeclaresInstanceMethod(type, name) ?? false;

        public bool? IsDeclaredOnBase(MethodKey caller, MethodKey callee) =>
            dispatch?.IsDeclaredOnBase(caller, callee);

        public bool IsVirtualInstanceMethod(TypeKey type, string name) =>
            dispatch?.IsVirtualInstanceMethod(type, name) ?? false;

        public IReadOnlyList<DispatchMethodInfo> ResolveNamedMethods(string metadataMethodName) =>
            named.ResolveNamedMethods(metadataMethodName);

        public IReadOnlyList<DispatchMethodInfo> ResolveSimple(string typeName, string methodName) =>
            named.ResolveSimple(typeName, methodName);

        public DispatchMethodInfo? MethodAt(ulong nativeAddress) =>
            named.MethodAt(nativeAddress);
    }
}
