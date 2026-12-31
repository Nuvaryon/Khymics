using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>
/// 统一第二域帧槽转换子引擎：各自消费独立的输入纪元，全部委派至一等 <see cref="FrameAndByteIntervalLattice"/> 与保留基础布局原语（零旧趟依赖）。
/// </summary>
internal static class JointFrameSlotSolver
{
    private const string ForwardingSolverKey = "joint.frame_forwarding";
    private const string RecoverySolverKey = "joint.frame_recovery";
    private const string CopyPropSolverKey = "joint.frame_copy_prop";

    public static IReadOnlyDictionary<int, long> CaptureOwnFrameReadFloors(SemanticMethod method) =>
        FrameAndByteIntervalLattice.CaptureOwnFrameReadFloors(method);

    public static SemanticMethod RemoveStackProtector(SemanticMethod method) =>
        FrameAndByteIntervalLattice.RemoveStackProtector(method);

    /// <summary>
    /// 规范化降层期一次性的宽帧拷贝、捕获形参槽与早期栈溢出槽联合收敛。
    /// </summary>
    public static int ApplyEarlyWideAndCapturedArguments(
        IncrementalJointWorklist worklist,
        IInstanceFieldLookup? fields,
        IReadOnlyDictionary<int, long>? ownFrameReads)
    {
        ArgumentNullException.ThrowIfNull(worklist);
        var folded = 0;
        var traceEarly = Environment.GetEnvironmentVariable("IL2CPP_TRACE_JOINT_STEPS") == "1";
        var earlySw = traceEarly ? System.Diagnostics.Stopwatch.StartNew() : null;
        void LogEarly(string label)
        {
            if (earlySw is not null)
            {
                if (earlySw.ElapsedMilliseconds >= 50)
                {
                    Console.Error.WriteLine($"  [frame.early {label}] {earlySw.ElapsedMilliseconds}ms");
                }

                earlySw.Restart();
            }
        }

        if (fields is not null)
        {
            var wide = FrameAndByteIntervalLattice.FoldValueTypeBlockCopies(worklist.Current, fields);
            if (wide.Folded > 0 && worklist.Commit(wide.Method, wide.Folded))
            {
                folded += wide.Folded;
            }
            LogEarly("FoldValueTypeBlockCopies");
        }

        var captured = FrameAndByteIntervalLattice.FoldCapturedFrameAddressSlots(worklist.Current, fields);
        if (captured.Folded > 0 && worklist.Commit(captured.Method, captured.Folded))
        {
            folded += captured.Folded;
        }
        LogEarly("FoldCapturedFrameAddressSlots");

        if (worklist.HasAnyBlockWithFrameOp
            || worklist.HasAnyBlockWithUnresolvedLoad
            || worklist.HasAnyBlockWithUnresolvedStore
            || worklist.HasFeature(SemanticFeatureMask.HasFrameAddress))
        {
            var spilled = FrameAndByteIntervalLattice.ForwardStackSlots(worklist.Current, fields, ownReadFloors: ownFrameReads);
            if (spilled.Folded > 0 && worklist.Commit(spilled.Method, spilled.Folded))
            {
                folded += spilled.Folded;
            }
            LogEarly("ForwardStackSlots");
        }

        if (folded > 0)
        {
            JointDeadCodeSolver.SweepIncremental(worklist, includeCyclePruning: false);
        }

        return folded;
    }

    internal static void Step(IncrementalJointWorklist w, JointDomain step, JointConvergenceOptions o)
    {
        var memory = w.HasAnyBlockWithFrameOp || w.HasAnyBlockWithUnresolvedLoad || w.HasAnyBlockWithUnresolvedStore;
        if (!memory && !w.HasFeature(SemanticFeatureMask.HasFrameAddress
            | SemanticFeatureMask.HasUnresolvedLoad | SemanticFeatureMask.HasUnresolvedStore))
        {
            return;
        }

        var fields = o.Fields;
        var key = step switch
        {
            JointDomain.FrameCopies => $"{CopyPropSolverKey}:{o.ForwardOnlyFrameCopies}:{o.DropDeadFrameCopyStores}",
            JointDomain.Forward => o.BoundHandedOutReads ? ForwardingSolverKey + ":bound" : ForwardingSolverKey + ":open",
            JointDomain.Recover => RecoverySolverKey,
            JointDomain.ByValue => "joint.by_value",
            JointDomain.DeadStores => "joint.dead_frame",
            JointDomain.Promote => "joint.promote_frame",
            _ => throw new ArgumentOutOfRangeException(nameof(step))
        };
        if (!w.TryBeginStep(key, out var window))
        {
            return;
        }

        var traceSub = Environment.GetEnvironmentVariable("IL2CPP_TRACE_JOINT_STEPS") == "1";
        var subSw = traceSub ? System.Diagnostics.Stopwatch.StartNew() : null;
        void LogSub(string label)
        {
            if (subSw is not null)
            {
                if (subSw.ElapsedMilliseconds >= 50)
                {
                    Console.Error.WriteLine($"  [frame.sub {step}.{label}] {subSw.ElapsedMilliseconds}ms");
                }

                subSw.Restart();
            }
        }

        if (step is JointDomain.Forward or JointDomain.Recover && fields is not null
            && w.TryBeginStep("joint.frame_inputs", out var inputs))
        {
            subSw?.Restart();
            var incoming = FrameSpillForwarding.ForwardIncoming(
                w.Current,
                SemanticLayoutHelper.ResolvePointerSize(w.Current, fields),
                (fields as IStaticFieldLookup)?.ClassStackSlotSizeDisplacement);
            w.Commit(incoming.Method, incoming.Folded);
            w.CompleteStep(inputs);
            LogSub("ForwardIncoming");
        }

        if (step is JointDomain.Forward or JointDomain.Recover or JointDomain.Promote
            && w.HasFeature(SemanticFeatureMask.HasMultiBlock)
            && (w.HasAnyBlockWithUnresolvedLoad || w.HasFeature(SemanticFeatureMask.HasUnresolvedLoad)))
        {
            subSw?.Restart();
            var phiFrameSplit = FrameAndByteIntervalLattice.SplitPhiFrameAddressLoads(w.Current);
            if (phiFrameSplit.Split > 0)
            {
                w.Commit(phiFrameSplit.Method, phiFrameSplit.Split);
            }
            LogSub("SplitPhiFrameAddressLoads");
        }

        switch (step)
        {
            case JointDomain.FrameCopies:
                subSw?.Restart();
                var copy = FrameAndByteIntervalLattice.PropagateFrameCopies(
                    w.Current,
                    fields,
                    forwardOnly: o.ForwardOnlyFrameCopies,
                    dropDeadStores: o.DropDeadFrameCopyStores);
                w.Commit(copy.Method, copy.Folded);
                LogSub("PropagateFrameCopies");
                break;

            case JointDomain.Forward when fields is not null:
                subSw?.Restart();
                var refs = StackByRefFolding.Apply(w.Current, fields);
                w.Commit(refs.Method, refs.Folded);
                LogSub("StackByRefFolding");
                if (w.HasAnyBlockWithFrameOp || w.HasFeature(SemanticFeatureMask.HasFrameAddress))
                {
                    var addresses = FramePointerAddressFolding.Apply(w.Current);
                    w.Commit(addresses.Method, addresses.Folded);
                    LogSub("FramePointerAddressFolding");
                }

                var byrefs = ByRefFieldAddressFolding.Apply(w.Current, fields);
                w.Commit(byrefs.Method, byrefs.Folded);
                LogSub("ByRefFieldAddressFolding");
                var values = FrameAndByteIntervalLattice.FoldValueTypeBlockCopies(w.Current, fields);
                w.Commit(values.Method, values.Folded);
                LogSub("FoldValueTypeBlockCopies");
                if (w.HasAnyBlockWithFrameOp || w.HasAnyBlockWithUnresolvedLoad || w.HasAnyBlockWithUnresolvedStore)
                {
                    var forward = FrameAndByteIntervalLattice.ForwardStackSlots(
                        w.Current,
                        fields,
                        boundHandedOutReads: o.BoundHandedOutReads,
                        ownReadFloors: o.OwnFrameReads);
                    w.Commit(forward.Method, forward.Folded);
                    LogSub("ForwardStackSlots");
                    w.Commit(FrameAndByteIntervalLattice.ForwardInteriorStructSlots(w.Current, fields));
                    LogSub("ForwardInteriorStructSlots");
                }
                break;

            case JointDomain.Recover when fields is not null &&
                Environment.GetEnvironmentVariable("IL2CPP_DISABLE_FRAME_RECOVERY") != "1":
                subSw?.Restart();
                var cap = FrameAndByteIntervalLattice.FoldCapturedFrameAddressSlots(w.Current, fields);
                LogSub("FoldCapturedFrameAddressSlots");
                if (cap.Folded > 0)
                {
                    w.Commit(cap.Method, cap.Folded);
                    if (w.HasFeature(SemanticFeatureMask.HasMultiBlock)
                        && (w.HasAnyBlockWithUnresolvedLoad || w.HasFeature(SemanticFeatureMask.HasUnresolvedLoad)))
                    {
                        var postCapSplit = FrameAndByteIntervalLattice.SplitPhiFrameAddressLoads(w.Current);
                        if (postCapSplit.Split > 0)
                        {
                            w.Commit(postCapSplit.Method, postCapSplit.Split);
                        }
                    }
                    subSw?.Restart();
                }

                var recovered = FrameAndByteIntervalLattice.RecoverFrameVariables(w.Current, fields, passedByValueOnly: false);
                w.Commit(recovered.Method, recovered.Folded);
                LogSub("RecoverFrameVariables");
                break;

            case JointDomain.ByValue when fields is not null && memory:
                subSw?.Restart();
                var passed = FrameAndByteIntervalLattice.RecoverFrameVariables(w.Current, fields, passedByValueOnly: true);
                w.Commit(passed.Method, passed.Folded);
                LogSub("RecoverByValue");
                break;

            case JointDomain.DeadStores:
                subSw?.Restart();
                w.Commit(DeadFrameStoreElimination.Apply(
                    w.Current,
                    includeRawFrameStores: Analysis.Origins.OriginScope.Current is null));
                LogSub("DeadFrameStoreElimination");
                break;

            case JointDomain.Promote when memory:
                subSw?.Restart();
                var promoted = 0;
                var method = FrameAndByteIntervalLattice.PromoteScalarAndStructFrameSlots(w.Current, ref promoted, fields);
                w.Commit(method, promoted);
                LogSub("PromoteScalarAndStructFrameSlots");
                break;
        }

        w.CompleteStep(window);
    }
}
