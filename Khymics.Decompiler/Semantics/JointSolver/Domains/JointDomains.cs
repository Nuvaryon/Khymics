using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics.JointSolver;

[Flags]
internal enum JointDomain : long
{
    None = 0,
    SharedSpills = 1 << 0,
    SharedProtocol = 1 << 1,
    SharedCleanup = 1 << 2,
    Memory = 1 << 3,
    Signatures = 1 << 4,
    Locals = 1 << 5,
    SharedFields = 1 << 6,
    FrameCopies = 1 << 7,
    Forward = 1 << 8,
    Recover = 1 << 9,
    ByValue = 1 << 10,
    DeadStores = 1 << 11,
    Promote = 1 << 12,
    Access = 1 << 13,
    // Validate the object identity before dispatch can replace a box with its scalar payload.
    ArrayStores = 1 << 14,
    Dispatch = 1 << 15,
    SharedUses = 1 << 16,
    SharedValues = 1 << 17,
    CopiedReturns = 1 << 18,
    ReceiverSignatures = 1 << 19,
    PointerArguments = 1 << 20,
    ReturnBuffers = 1 << 21,
    Registers = 1 << 22,
    ImplicitChecks = 1 << 23,
    Collections = 1 << 24,
    Copies = 1 << 25,
    DeadCode = 1 << 26,
    Fragment = 1 << 27,
    Rewrite = 1 << 28,
    RecordedInstances = 1 << 29,
    TrivialBranches = 1 << 30,
    EmptyBlocks = 1L << 31,
    StraightLines = 1L << 32,
    FinalLiveness = 1L << 33,
    FinalCleanup = FinalLiveness | ImplicitChecks,
    ControlFlow = TrivialBranches | EmptyBlocks | StraightLines,
    Checks = ArrayStores | ImplicitChecks | TrivialBranches,
    Caller = CopiedReturns | PointerArguments | ReturnBuffers,
    Fgs = SharedSpills | SharedProtocol | SharedCleanup | SharedValues,
    Shared = SharedUses | Fgs | Caller,
    Types = Signatures | Locals | SharedFields,
    Frame = FrameCopies | Forward | Recover | ByValue | DeadStores | Promote
}

public static partial class UnifiedJointSolver
{
    internal static UnifiedJointSolveResult SolveDomains(
        SemanticMethod method, JointConvergenceOptions options, IncrementalJointWorklist worklist,
        JointDomain domains) =>
        Run(method, options, worklist, coreOnly: false, selection: domains);

    private static JointDomain DomainsFor(JointConvergenceOptions o, bool coreOnly)
    {
        var domains = JointDomain.Memory | JointDomain.Registers | JointDomain.DeadCode;
        if (coreOnly)
        {
            return o.Fields is null ? domains : domains | JointDomain.Locals | JointDomain.Access;
        }

        domains |= JointDomain.Copies;
        if (o.IncludeTypeAndAccess && o.Fields is not null) domains |= JointDomain.Types | JointDomain.Access;
        if (o.IncludeStackForwarding) domains |= JointDomain.Forward;
        if (o.IncludeFrameRecovery) domains |= JointDomain.Recover;
        if (o.IncludeDispatchAndFgs)
        {
            domains |= DispatchDomains(o);
            if (o.IncludeTypeHandlesAndBoxes) domains |= JointDomain.ArrayStores;
        }
        if (o.IncludeCollections) domains |= JointDomain.ImplicitChecks | JointDomain.Collections;
        if (o.IncludeImplicitChecks || (o.IncludeTypeAndAccess && o.IncludeDispatchAndFgs && o.IncludeTypeHandlesAndBoxes))
            domains |= JointDomain.ImplicitChecks;
        return domains;
    }

    // 先按当前目标筛掉不可能工作的消费者。保留跨块依赖，定义变化和删障
    // 都能影响未被改写的块，不能只检查产生新语句的那个块。
    internal static JointDomain Consumers(IncrementalJointWorklist w, ulong since,
        JointDomain enabled, JointConvergenceOptions o, bool coreOnly)
    {
        if (w.FullInvalidationSince(since) || (enabled & (JointDomain.Fragment | JointDomain.Rewrite)) != 0)
        {
            return enabled;
        }

        var result = enabled;
        if (!SignatureInputsChanged(w, since))
        {
            result &= ~(JointDomain.Signatures | JointDomain.SharedFields
                | JointDomain.RecordedInstances | JointDomain.ReceiverSignatures);
        }
        var memory = w.HasAnyBlockWithFrameOp || w.HasAnyBlockWithUnresolvedLoad || w.HasAnyBlockWithUnresolvedStore;
        if (!memory)
        {
            if (o.MemorySsa is null) result &= ~JointDomain.Memory;
            if (!w.HasFeature(SemanticFeatureMask.HasFrameAddress | SemanticFeatureMask.HasUnresolvedLoad
                | SemanticFeatureMask.HasUnresolvedStore))
            {
                result &= ~JointDomain.Frame;
            }
            if (!o.IncludeCursorSubstitution && !w.HasAnyBlockWithCompoundOrLane &&
                !w.HasFeature(SemanticFeatureMask.HasFrameAddress | SemanticFeatureMask.HasIndirectOrUnknownCall))
            {
                result &= ~JointDomain.Access;
            }
        }
        if (!coreOnly && !o.IncludeFirstWord && !o.IncludeHfaReturnUses && !o.IncludeRegisterValueReconstruction
            && !w.HasAnyBlockWithCompoundOrLane && !w.HasAnyBlockWithUnresolvedLoad
            && !w.HasFeature(VectorFeatures))
        {
            result &= ~JointDomain.Registers;
        }
        if (!w.HasFeature(SemanticFeatureMask.HasMultiBlock))
            result &= ~JointDomain.ImplicitChecks;
        if (!w.HasFeature(SemanticFeatureMask.HasArraysOrCollections))
            result &= ~(JointDomain.Collections | JointDomain.ArrayStores);
        if (!w.HasFeature(SemanticFeatureMask.HasSharedOrFgsGeneric))
            result &= ~(JointDomain.SharedFields | JointDomain.SharedUses | JointDomain.Fgs
                | JointDomain.CopiedReturns | JointDomain.PointerArguments);
        return result;
    }

    // 删除定义、改变任意读取处类型或撤销捕获也会让另一个块中的接收者需要重算。
    private static bool SignatureInputsChanged(IncrementalJointWorklist w, ulong since) =>
        since == 0 || w.FullInvalidationSince(since) || w.LastDefinitionChangeEpoch > since
        || w.LastLocalUseChangeEpoch > since
        || w.HasAnyDirtyBlockWithMaskSince(since, BlockMemoryMask.HasSignatureUse
            | BlockMemoryMask.HasLambda | BlockMemoryMask.HasCompilerFieldStore | BlockMemoryMask.HasCall);

    private static bool BeginSignatureStep(IncrementalJointWorklist w, string key,
        out IncrementalJointWorklist.SolverWindow window)
    {
        if (!w.TryBeginStep(key, out window)) return false;
        if (SignatureInputsChanged(w, window.SinceEpoch)) return true;
        w.CompleteStep(window);
        return false;
    }

    private const SemanticFeatureMask VectorFeatures = SemanticFeatureMask.HasFloatOrSimd
        | SemanticFeatureMask.HasCompoundOrLane | SemanticFeatureMask.HasUnityMathTypes;

    private static void Step(JointDomain domain, IncrementalJointWorklist w, JointConvergenceOptions o,
        bool coreOnly, FragmentAccessFacts? fragment)
    {
        switch (domain)
        {
            case JointDomain.Memory:
                StepMemory(w, o);
                break;
            case JointDomain.Signatures:
            case JointDomain.RecordedInstances:
            case JointDomain.ReceiverSignatures:
                var name = domain switch
                {
                    JointDomain.RecordedInstances => "joint.recorded_instances",
                    JointDomain.ReceiverSignatures => "joint.receiver_signatures",
                    _ => o.IncludeCursorSubstitution ? "joint.signatures.constants" : "joint.signatures"
                };
                if (!BeginSignatureStep(w, name, out var signatures)) break;
                if (domain != JointDomain.Signatures)
                {
                    w.Commit(GenericReceiverSignatureTyping.Step(w.Current, o.Fields as IMethodReturnTypeLookup,
                        domain == JointDomain.RecordedInstances));
                    w.CompleteStep(signatures);
                    break;
                }
                if (o.IncludeCursorSubstitution)
                {
                    var constants = UnifiedTypeConstraintSolver.RetypeConstantReferences(w.Current);
                    w.Commit(constants.Method, constants.Retyped);
                }
                if (w.HasFeature(SemanticFeatureMask.HasSharedOrFgsGeneric)
                    || w.HasAnyDirtyBlockWithMaskSince(signatures.SinceEpoch, BlockMemoryMask.HasCall | BlockMemoryMask.HasSignatureUse))
                {
                    w.Commit(GenericReceiverSignatureTyping.Step(w.Current, o.Fields as IMethodReturnTypeLookup));
                }
                w.Commit(UnifiedTypeConstraintSolver.SolveReachingCallReturns(w.Current, o.Fields));
                w.Commit(UnifiedTypeConstraintSolver.SynchronizeByRefDirections(w.Current, o.Fields));
                w.CompleteStep(signatures);
                break;
            case JointDomain.Locals:
                JointLocalTypes.Refine(w, o.Fields, o.UseCatchFact, o.InferLocals, o.UnifyLocals);
                break;
            case JointDomain.SharedFields:
                if (o.Fields is not null && w.HasFeature(SemanticFeatureMask.HasSharedOrFgsGeneric)
                    && BeginSignatureStep(w, "joint.shared_fields", out var fieldWindow))
                {
                    var fields = UnifiedTypeConstraintSolver.SolveSharedGenericFields(w.Current, o.Fields);
                    var resolved = fields.Folded > 0
                        ? IteratorStateMachineFolding.RebindRecoveredStorage(fields.Method)
                        : fields.Method;
                    w.Commit(resolved, fields.Folded);
                    w.CompleteStep(fieldWindow);
                }
                break;
            case JointDomain.FrameCopies:
            case JointDomain.Forward:
            case JointDomain.Recover:
            case JointDomain.ByValue:
            case JointDomain.DeadStores:
            case JointDomain.Promote:
                JointFrameSlotSolver.Step(w, domain, o);
                break;
            case JointDomain.Access:
                JointAccessPathSolver.ApplyIncremental(w, o.Fields, o.Abi, o.Constants, o.ExactLoads,
                    o.IncludeStores, o.IncludeLoads, !coreOnly && o.IncludeStackValueCtors, o.IncludeCursorSubstitution);
                break;
            case JointDomain.Dispatch:
                JointDispatchProtocolSolver.ApplyStep(w, o.Fields, o.Abi, o.DispatchResolver, o.DelegateSignatures,
                    o.JumpTables, o.IncludeTypeHandlesAndBoxes, o.IncludeRuntimeStructures,
                    o.IncludeUndefinedMethodInfoArgs, o.IncludeExactTypeTests, o.IncludeOccurrenceTypeFlow);
                break;
            case JointDomain.SharedUses:
            case JointDomain.SharedSpills:
            case JointDomain.SharedProtocol:
            case JointDomain.SharedCleanup:
            case JointDomain.SharedValues:
            case JointDomain.CopiedReturns:
            case JointDomain.PointerArguments:
            case JointDomain.ReturnBuffers:
                StepShared(domain, w, o);
                break;
            case JointDomain.Registers:
                StepRegisters(w, o, coreOnly);
                break;
            case JointDomain.Collections:
                // Collection projection consumes the field/length loads that prove
                // the receiver checks. Resolve those guards while the accesses exist.
                if (w.HasFeature(SemanticFeatureMask.HasArraysOrCollections))
                    StepChecks(JointDomain.ImplicitChecks, w, o);
                StepCollections(w, o.Fields);
                break;
            case JointDomain.Copies:
                if (w.TryBeginStep("joint.identity_copies", out var window))
                {
                    var copies = IdentityCopyFolding.Apply(w.Current);
                    w.Commit(copies.Method, copies.Folded);
                    w.CompleteStep(window);
                }
                break;
            case JointDomain.DeadCode:
                JointDeadCodeSolver.SweepIncremental(w);
                break;
            case JointDomain.FinalLiveness:
                JointDeadCodeSolver.SweepFinal(w);
                break;
            case JointDomain.ArrayStores:
            case JointDomain.ImplicitChecks:
            case JointDomain.TrivialBranches:
            case JointDomain.EmptyBlocks:
            case JointDomain.StraightLines:
                StepChecks(domain, w, o);
                break;
            case JointDomain.Fragment:
                // 片段没有完整后继，不能进行整方法活跃性剪枝。
                JointAccessPathSolver.ApplyIncremental(w, o.Fields, exactLoads: o.ExactLoads,
                    includeStackValueCtors: false, fragment: fragment);
                break;
            default:
                throw new ArgumentOutOfRangeException(nameof(domain));
        }
    }
}
