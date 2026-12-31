using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Analyst;
using Khymics.Decompiler.Semantics.Fgs;
using TransferArm = Khymics.Decompiler.Semantics.JointSolver.ParallelAssignmentFacts.Arm;
using CopyPlan = Khymics.Decompiler.Semantics.JointSolver.ExclusiveCopyFacts.Plan;

namespace Khymics.Decompiler.Semantics.JointSolver;

public static partial class UnifiedJointSolver
{
    internal static JointDomain DispatchDomains(JointConvergenceOptions options) =>
        JointDomain.Dispatch | JointDomain.SharedUses | JointDomain.Caller |
        (options.IncludeFgsValues ? JointDomain.Fgs : JointDomain.None);

    private static void StepShared(JointDomain domain, IncrementalJointWorklist w, JointConvergenceOptions o)
    {
        if (!w.HasFeature(SemanticFeatureMask.HasSharedOrFgsGeneric)
            && (domain is not (JointDomain.ReturnBuffers or JointDomain.PointerArguments)
                || !w.HasFeature(SemanticFeatureMask.HasFrameAddress)))
            return;
        if ((domain & (JointDomain.Fgs | JointDomain.CopiedReturns)) != 0
            && !FullySharedGenericAbi.IsFullySharedGeneric(w.Current))
            return;

        var key = domain switch
        {
            JointDomain.SharedUses => "joint.shared_uses",
            JointDomain.SharedSpills => "joint.shared_spills",
            JointDomain.SharedProtocol => "joint.shared_protocol",
            JointDomain.SharedCleanup => "joint.shared_cleanup",
            JointDomain.SharedValues => "joint.shared_values",
            JointDomain.CopiedReturns => "joint.copied_returns",
            JointDomain.PointerArguments => "joint.pointer_arguments",
            JointDomain.ReturnBuffers => "joint.return_buffers",
            _ => throw new ArgumentOutOfRangeException(nameof(domain))
        };
        if (!w.TryBeginStep(key, out var window)) return;

        var fields = o.Fields as IStaticFieldLookup;
        var pointerSize = (int)(fields?.PointerSize ?? o.Abi?.PointerSize ?? TargetAbiDescriptor.For(w.Current.Abi).PointerSize);
        bool changed;
        switch (domain)
        {
            case JointDomain.SharedUses:
                var uses = SharedGenericUseFolding.Apply(w.Current);
                changed = w.Commit(uses.Method, uses.Folded);
                break;
            case JointDomain.SharedSpills:
                var spills = JointSharedGenericsSolver.ForwardSpilledAllocationsWithCount(
                    w.Current,
                    fields?.ClassStackSlotSizeDisplacement);
                changed = w.Commit(spills.Method, spills.Folded);
                var info = FgsProtocolLifter.ForwardSpilledMethodInfo(w.Current, pointerSize);
                changed |= w.Commit(info.Method, info.Folded);
                break;
            case JointDomain.SharedCleanup:
                var cleaned = DeadFrameStoreElimination.DropRawStores(w.Current, out var removed);
                changed = w.Commit(cleaned, removed);
                break;
            case JointDomain.SharedProtocol:
                var slots = IncomingStackArgumentFolding.StackParameterSlots(w.Current, o.Abi, o.Fields);
                var protocol = FgsProtocolLifter.Lift(w.Current, fields, pointerSize, slots,
                    typedContext: fields?.ClassStackSlotSizeDisplacement is > 0);
                changed = w.Commit(protocol.Method, protocol.Folded);
                break;
            case JointDomain.SharedValues:
                var values = JointSharedGenericsSolver.SolveSharedValues(w.Current, fields);
                changed = w.Commit(values.Method, values.Folded);
                break;
            default:
                var caller = JointSharedGenericsSolver.SolveCallerStep(w.Current, o.Fields, domain);
                changed = w.Commit(caller.Method, caller.Folded);
                if (changed) w.SharedCallerFolds += caller.Folded;
                break;
        }
        if (changed && o.IncludeDispatchAndFgs) w.PruneDeadPureLocalsIfDirty();
        w.CompleteStep(window);
    }
}

internal static partial class JointSharedGenericsSolver
{
    internal static (SemanticMethod Method, int Folded) SolveSharedValues(
        SemanticMethod method,
        IStaticFieldLookup? layout,
        IReadOnlyDictionary<long, SemanticExpression.Parameter>? stackParameters = null,
        bool standalone = false) =>
        SharedValueSolver.ApplyCore(method, layout, stackParameters, standalone);

    internal static SemanticMethod ForwardSpilledAllocations(SemanticMethod method, long? sizeOffset = null) =>
        ForwardSpilledAllocationsWithCount(method, sizeOffset).Method;

    internal static (SemanticMethod Method, int Folded) ForwardSpilledAllocationsWithCount(
        SemanticMethod method,
        long? sizeOffset) =>
        SharedValueSolver.ForwardSpilledAllocationsCore(method, sizeOffset);

    internal static (SemanticMethod Method, int Folded) SolveCallerStep(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        JointDomain domain) =>
        SharedCallerSolver.Step(method, lookup, domain);

    internal static (SemanticMethod Method, int Folded) SolveSharedSlots(
        SemanticMethod method,
        IStaticFieldLookup? lookup) =>
        SharedSlotSolver.Apply(method, lookup);

    internal static (SemanticMethod Method, int Folded) SolveSharedReturns(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null) =>
        SharedReturnSolver.Apply(method, lookup);

    internal static SemanticMethod DropDeadFakeBoxBuffers(
        SemanticMethod method,
        IStaticFieldLookup? layout) =>
        SharedValueSolver.DropDeadFakeBoxBuffers(method, layout);

    private static SemanticMethod ReplaceMethodBlocks(SemanticMethod method, IEnumerable<SemanticBlock> blocks)
    {
        var updated = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in blocks)
        {
            updated.AddBlock(block);
        }
        updated.CopyMetadataFrom(method, copyDiagnostics: true);
        return updated;
    }

    private static partial class SharedValueSolver
    {
    // IL2CPP_TRACE_SHARED_VALUES=1：每轮报出认出的栈槽、因用法认不出而放弃的槽 / φ，以及是哪条语句。
    private static readonly bool Tracing = Environment.GetEnvironmentVariable("IL2CPP_TRACE_SHARED_VALUES") == "1";

    /// <param name="stackParameters">落在入口栈上的形参（相对入口 sp 的位移，见 <see cref="IncomingStackArgumentFolding.StackParameterSlots"/>）。</param>
    public static (SemanticMethod Method, int Folded) Apply(
        SemanticMethod method,
        IStaticFieldLookup? layout,
        IReadOnlyDictionary<long, SemanticExpression.Parameter>? stackParameters = null) =>
        ApplyCore(method, layout, stackParameters, standalone: true);

    internal static (SemanticMethod Method, int Folded) ApplyCore(
        SemanticMethod method, IStaticFieldLookup? layout,
        IReadOnlyDictionary<long, SemanticExpression.Parameter>? stackParameters = null, bool standalone = false)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (layout?.ClassStackSlotSizeDisplacement is not { } sizeOffset
            || sizeOffset <= 0)
        {
            return (method, 0);
        }

        if (!FullySharedGenericAbi.IsFullySharedGeneric(method))
        {
            // 非完全共享或闭合泛型实例化（例如 Unity 6000.3/6000.4 的 AsyncTaskMethodBuilder.Start<Foo_d__N>）
            // 在调用 il2cpp_codegen_runtime_constrained_call 时仍会分配 Il2CppFakeBoxBuffer；
            // 一旦受限调用已折成托管调用，这里必须清掉残留的死 FakeBoxBuffer 分配及尺寸计算。
            var cleaned = DropDeadFakeBoxAllocations(method, layout, sizeOffset, out var droppedFakeBoxes);
            return (cleaned, droppedFakeBoxes);
        }

        var input = method;
        var prepared = 0;
        if (standalone)
        {
            (method, prepared) = ForwardSpilledAllocationsWithCount(method, sizeOffset);
            var protocol = FgsProtocolLifter.Lift(method, layout, TargetAbiDescriptor.For(method.Abi).PointerSize,
                stackParameters, typedContext: true);
            prepared += protocol.Folded;
            method = protocol.Method;
            var postLiftSpills = ForwardSpilledAllocationsWithCount(method, sizeOffset);
            prepared += postLiftSpills.Folded;
            method = postLiftSpills.Method;
        }
        else
        {
            var inlineSpills = ForwardSpilledAllocationsWithCount(method, sizeOffset);
            prepared += inlineSpills.Folded;
            method = inlineSpills.Method;
        }
        method = ForwardBranchPassedSlots(method, layout, out var forwarded);
        method = LowerJoinValueTypeSelects(method, layout, out var loweredSelects);
        prepared += loweredSelects;
        method = NameAllocations(method, layout, sizeOffset, out var named);
        if (Tracing && Environment.GetEnvironmentVariable("IL2CPP_TRACE_SHARED_VALUES_IR") == "1")
        {
            Console.Error.WriteLine("[shared-values-ir]\n" + SemanticDump.Render(method));
        }

        var shape = new Shape(method, layout, sizeOffset);
        shape.RegisterFixedResults();
        var excluded = new HashSet<int>();
        while (true)
        {
            DecompilerCancellation.Current.ThrowIfCancellationRequested();
            var plan = shape.Plan(excluded);
            if (plan.Leaked.Count == 0)
            {
                var resultMethod = plan.Folded == 0
                    ? method
                    : SemanticReachability.KeepReachable(method, plan.Rewritten);
                resultMethod = DropDeadFakeBoxAllocations(resultMethod, layout, sizeOffset, out var droppedFakeBoxes);
                var guarded = SemanticDefUse.Guard(input, resultMethod, "JointSharedValues");
                var changes = prepared + forwarded + named + plan.Folded + droppedFakeBoxes;
                return (guarded, ReferenceEquals(guarded, input) ? 0 : changes);
            }

            var previous = excluded.Count;
            excluded.UnionWith(plan.Leaked);
            if (excluded.Count == previous) break;
        }

        var fallbackCleaned = DropDeadFakeBoxAllocations(input, layout, sizeOffset, out var fallbackDropped);
        return (fallbackCleaned, fallbackDropped);
    }

    /// <summary>
    /// 仅清理已失去活使用点的 <c>Il2CppFakeBoxBuffer</c> 动态栈分配（不触碰活跃 FGS 槽），
    /// 供早趟 <see cref="MethodInfoCallFolding"/> 刚折完受限调用后立即执行，以免残留死 <c>alloca</c> 干扰早趟帧恢复。
    /// </summary>
    public static SemanticMethod DropDeadFakeBoxBuffers(SemanticMethod method, IStaticFieldLookup? layout)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (layout?.ClassStackSlotSizeDisplacement is not { } sizeOffset || sizeOffset <= 0)
        {
            return method;
        }

        return DropDeadFakeBoxAllocations(method, layout, sizeOffset, out _);
    }

    /// <summary>
    /// alloca 出来的数据指针溢出到帧上又读回：运行期大小的块一多寄存器就不够（UniTask 的 <c>GetAwaiter&lt;T1, …&gt;</c> / <c>WhenAll</c>：
    /// <c>str x8, [x29, #-216]</c> … <c>ldr x9, [x29, #-216]</c>）。那一格只被这一个指针写过（8 字节一次写）、地址没交给调用也没被存走、
    /// 写支配每一次读时，读回的就是那个指针：读换回指针、删掉那次写。不然每一块都因为「地址存进了内存」整块放弃。
    /// </summary>
    internal static (SemanticMethod Method, int Folded) ForwardSpilledAllocationsCore(
        SemanticMethod method,
        long? sizeOffset)
    {
        if (!method.Blocks.Any(b => b.Statements.Any(s => s is SemanticStatement.StoreIntrinsic)))
        {
            return (method, 0);
        }

        var total = 0;
        var (afterWords, wordsFolded) = ForwardFixedWordsWithSizeOffset(method, sizeOffset);
        if (wordsFolded > 0)
        {
            method = afterWords;
            total += wordsFolded;
        }

        if (sizeOffset is > 0)
        {
            var (afterPtrs, ptrsFolded) = ForwardSingleWriteDynamicPointers(method, sizeOffset.Value);
            if (ptrsFolded > 0)
            {
                method = afterPtrs;
                total += ptrsFolded;
            }

            if (FullySharedGenericAbi.IsFullySharedGeneric(method))
            {
                var (afterIntra, intraFolded) = ForwardIntraBlockFrameWordReads(method, sizeOffset.Value);
                if (intraFolded > 0)
                {
                    method = afterIntra;
                    total += intraFolded;
                }
            }
        }

        return (method, total);
    }

    private static (SemanticMethod Method, int Folded) ForwardIntraBlockFrameWordReads(
        SemanticMethod method,
        long sizeOffset)
    {
        var bytes = TargetAbiDescriptor.For(method.Abi).PointerSize;
        if (bytes != 8)
        {
            return (method, 0);
        }

        var facts = new FrameSlotFacts(method, bytes, sizeOffset);
        if (facts.Cfg.HasUnresolvedIndirectBranch)
        {
            return (method, 0);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var totalFolded = 0;

        foreach (var block in method.Blocks)
        {
            if (!facts.Reachable(block.Id))
            {
                continue;
            }

            var liveWords = new Dictionary<long, SemanticExpression>();
            ImmutableArray<SemanticStatement>.Builder? builder = null;

            for (var i = 0; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                var stmtFolded = 0;
                var nextStmt = liveWords.Count == 0
                    ? stmt
                    : SemanticExpressionRewrite.StatementReads(stmt, node =>
                    {
                        if (node is SemanticExpression.RuntimeIntrinsic load
                            && load.Name == "load.unknown"
                            && facts.IsWordRead(load)
                            && load.Access is null
                            && load.FloatRegisters.IsDefaultOrEmpty
                            && !FrameByteIntervals.IsVolatileOrAcquireLoad(load)
                            && facts.TryInterval(load.Arguments, 0, bytes, out var readRange)
                            && readRange.End - readRange.Start == bytes
                            && liveWords.TryGetValue(readRange.Start, out var forwarded))
                        {
                            stmtFolded++;
                            return forwarded;
                        }

                        return node;
                    });

                if (stmtFolded > 0)
                {
                    if (builder is null)
                    {
                        builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                        for (var k = 0; k < i; k++)
                        {
                            builder.Add(block.Statements[k]);
                        }
                    }

                    totalFolded += stmtFolded;
                }

                builder?.Add(nextStmt);

                if (nextStmt is SemanticStatement.Assign { Target: SemanticExpression.Local assignedLocal })
                {
                    foreach (var key in liveWords.Keys.ToArray())
                    {
                        if (SemanticExpressionWalk.All(liveWords[key]).Any(n => n is SemanticExpression.Local l && l.Id == assignedLocal.Id))
                        {
                            liveWords.Remove(key);
                        }
                    }
                }
                else if (nextStmt is SemanticStatement.Assign { Target: SemanticExpression.Parameter assignedParam })
                {
                    foreach (var key in liveWords.Keys.ToArray())
                    {
                        if (SemanticExpressionWalk.All(liveWords[key]).Any(n => n is SemanticExpression.Parameter p && p.Index == assignedParam.Index))
                        {
                            liveWords.Remove(key);
                        }
                    }
                }

                if (nextStmt is SemanticStatement.StoreIntrinsic store)
                {
                    var count = store.KnownAddressStart ?? (store.Name == "store.unknown" ? 1 : FrameByteIntervals.ValueOperandCount(store));
                    var width = FrameByteIntervals.ConservativeStoreWidth(store, pointerSize: bytes);
                    if (store.Name is not ("store.unknown" or "store.compound")
                        || count <= 0
                        || count >= store.Arguments.Length
                        || !facts.TryInterval(store.Arguments, count, width, out var writeRange))
                    {
                        liveWords.Clear();
                        continue;
                    }

                    foreach (var key in liveWords.Keys.ToArray())
                    {
                        if (writeRange.Overlaps(key, key + bytes))
                        {
                            liveWords.Remove(key);
                        }
                    }

                    if (store.ZeroFrom == 0 && width == count * bytes && count <= 2 && !FrameByteIntervals.IsVolatileOrReleaseStore(store))
                    {
                        for (var lane = 0; lane < count; lane++)
                        {
                            var laneOff = writeRange.Start + lane * bytes;
                            var val = store.Arguments[lane];
                            if (!facts.AddressSaved(laneOff)
                                && val is SemanticExpression.Local or SemanticExpression.Parameter
                                && val.Type is TypeConstraint.Integer { Width: 64 } or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef or TypeConstraint.Unknown)
                            {
                                liveWords[laneOff] = val;
                            }
                        }
                    }

                    continue;
                }

                if (nextStmt is SemanticStatement.MemoryFence or SemanticStatement.Throw
                    || SemanticExpressionWalk.Evaluated(nextStmt).Any(n =>
                        EvaluationEffects.WritesMemory(n)
                        || n is SemanticExpression.Call or SemanticExpression.NewObject
                        || n is SemanticExpression.RuntimeIntrinsic { Operation: not null }
                        || n is SemanticExpression.RuntimeIntrinsic { StructureReturn: not null }
                        || n is SemanticExpression.RuntimeIntrinsic { Name: var rn } && rn.StartsWith("call.", StringComparison.Ordinal)))
                {
                    liveWords.Clear();
                }
            }

            if (builder is not null)
            {
                rewritten[block.Id] = block with { Statements = builder.MoveToImmutable() };
            }
        }

        if (totalFolded == 0 || rewritten.Count == 0)
        {
            return (method, 0);
        }

        var candidate = IncrementalJointWorklist.ReplaceBlocksPreservingMetadata(method, rewritten);
        var guarded = SemanticDefUse.Guard(method, candidate, nameof(ForwardIntraBlockFrameWordReads));
        return ReferenceEquals(guarded, method) ? (method, 0) : (guarded, totalFolded);
    }

    private static (SemanticMethod Method, int Folded) ForwardFixedWordsWithSizeOffset(
        SemanticMethod method,
        long? sizeOffset)
    {
        var bytes = TargetAbiDescriptor.For(method.Abi).PointerSize;
        var facts = new FrameSlotFacts(method, bytes, sizeOffset);
        var candidates = facts.Words.Where(w => w.Single && !facts.AddressSaved(w.Offset) && facts.CanForward(w))
            .ToDictionary(w => w.Offset);
        if (candidates.Count == 0)
        {
            return (method, 0);
        }

        var offsets = candidates.Keys.Order().ToArray();
        var used = new HashSet<long>();
        var blocked = new HashSet<long>();
        var pairs = new Dictionary<int, long>();
        var adjacent = new Dictionary<long, HashSet<long>>();
        var loads = new Dictionary<SemanticExpression, long>(ReferenceEqualityComparer.Instance);
        foreach (var block in method.Blocks.Where(b => facts.Reachable(b.Id)))
        for (var i = 0; i < block.Statements.Length; ++i)
        {
            var statement = block.Statements[i];
            if (statement is SemanticStatement.Return { Value: { } returned } && facts.MayReferToFrame(returned))
            {
                return (method, 0);
            }

            foreach (var node in SemanticExpressionWalk.Evaluated(statement))
            {
                if (FrameByteIntervals.CallMayUseOutgoingStackArea(node)
                    || node is SemanticExpression.Call call && StackArgumentBinding.HasPendingStackArguments(call)
                    || node is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box } box
                        && box.Arguments.Any(facts.MayReferToFrame)
                    || node is SemanticExpression.Dereference or SemanticExpression.AddressOf
                        or SemanticExpression.Field or SemanticExpression.ArrayElement && facts.MayReferToFrame(node))
                {
                    return (method, 0);
                }

                if (node is not SemanticExpression.RuntimeIntrinsic load) continue;
                if (load.Name == "load.compound_part") continue;
                if (!load.Name.StartsWith("load.", StringComparison.Ordinal)) continue;
                var width = FrameByteIntervals.ConservativeLoadWidth(load, pointerSize: bytes);
                if (!facts.TryInterval(load.Arguments, 0, width, out var range))
                {
                    if (sizeOffset is > 0
                        && load is { Arguments: [var dynAddr] }
                        && facts.IsWordRead(load)
                        && facts.DynamicAddressRegionTop(dynAddr) is not null)
                    {
                        continue;
                    }

                    if (load.Arguments.Any(facts.MayReferToFrame))
                    {
                        return (method, 0);
                    }

                    continue;
                }

                if (candidates.TryGetValue(range.Start, out var low) && facts.Available(low, block.Id, i))
                {
                    if (facts.IsWordRead(load) && facts.StableAtRead(low, block.Id))
                    {
                        loads[load] = range.Start;
                        used.Add(range.Start);
                        continue;
                    }

                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                        && ReferenceEquals(value, load) && facts.IsWordPair(load, target)
                        && candidates.TryGetValue(range.Start + bytes, out var high) && facts.Available(high, block.Id, i)
                        && facts.Stable(low.Value) && facts.Stable(high.Value))
                    {
                        pairs[target.Id] = range.Start;
                        loads[load] = range.Start;
                        Link(low.Offset, high.Offset);
                        Link(high.Offset, low.Offset);
                        continue;
                    }
                }

                var first = Array.BinarySearch(offsets, range.Start);
                if (first < 0) first = Math.Max(0, ~first - 1);
                for (var j = first; j < offsets.Length && offsets[j] < range.End; ++j)
                {
                    if (offsets[j] + bytes > range.Start) blocked.Add(offsets[j]);
                }
            }
        }

        var queue = new Queue<long>(blocked);
        while (queue.TryDequeue(out var offset))
        {
            if (adjacent.TryGetValue(offset, out var siblings))
            {
                foreach (var sibling in siblings)
                {
                    if (blocked.Add(sibling)) queue.Enqueue(sibling);
                }
            }
        }

        used.ExceptWith(blocked);
        if (used.Count == 0)
        {
            return (method, 0);
        }

        var stores = used.Select(o => (candidates[o].Block, candidates[o].Index)).ToHashSet();
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks.Where(b => facts.Reachable(b.Id)))
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var i = 0; i < block.Statements.Length; ++i)
            {
                if (stores.Contains((block.Id, i)))
                {
                    changed = true;
                    continue;
                }

                var next = SemanticExpressionRewrite.StatementReads(block.Statements[i], Replace);
                changed |= !ReferenceEquals(next, block.Statements[i]);
                statements.Add(next);
            }

            if (changed) rewritten.Add(block.Id, block with { Statements = statements.ToImmutable() });
        }

        var result = SemanticDefUse.Guard(method, SemanticReachability.KeepReachable(method, rewritten), nameof(ForwardFixedWordsWithSizeOffset));
        return (result, ReferenceEquals(method, result) ? 0 : used.Count);

        void Link(long offset, long other)
        {
            used.Add(offset);
            if (!adjacent.TryGetValue(offset, out var set)) adjacent[offset] = set = [];
            set.Add(other);
        }

        SemanticExpression Replace(SemanticExpression node)
        {
            if (loads.TryGetValue(node, out var start) && used.Contains(start)) return candidates[start].Value;
            if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local pair, var part] }
                && pairs.TryGetValue(pair.Id, out var low) && used.Contains(low)
                && SemanticConstants.TryInt64(part, out var lane))
            {
                return candidates[low + lane * bytes].Value;
            }

            return node;
        }
    }

    private static (SemanticMethod Method, int Folded) ForwardSingleWriteDynamicPointers(
        SemanticMethod method,
        long sizeOffset)
    {
        var bytes = TargetAbiDescriptor.For(method.Abi).PointerSize;
        var alignment = TargetAbiSpec.From(method.Abi).StackAlignmentBytes;
        var facts = new FrameSlotFacts(method, bytes, sizeOffset);
        if (!facts.IsComplete)
        {
            return (method, 0);
        }

        var writes = new List<FrameByteInterval>();
        var pointerCandidates = new Dictionary<long, (int Block, int Index, int Lane, int TotalLanes, SemanticExpression.Local Pointer)>();
        var duplicateOffsets = new HashSet<long>();
        var reachable = method.Blocks.Where(b => facts.Reachable(b.Id)).ToArray();

        foreach (var block in reachable)
        for (var i = 0; i < block.Statements.Length; ++i)
        {
            if (block.Statements[i] is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store)
            {
                continue;
            }

            var count = store.KnownAddressStart ?? (store.Name == "store.unknown" ? 1 : FrameByteIntervals.ValueOperandCount(store));
            var width = FrameByteIntervals.ConservativeStoreWidth(store, pointerSize: bytes);
            if (count <= 0 || count >= store.Arguments.Length || !facts.TryInterval(store.Arguments, count, width, out var range))
            {
                continue;
            }

            writes.Add(range);
            if (store.ZeroFrom != 0 || width != count * bytes || count > 2)
            {
                continue;
            }

            for (var lane = 0; lane < count; ++lane)
            {
                if (store.Arguments[lane] is not SemanticExpression.Local ptr
                    || !facts.DefinedOnce(ptr.Id)
                    || !TryDynamicSlot(facts, ptr, sizeOffset, alignment, out _, out var top))
                {
                    continue;
                }

                var laneOff = range.Start + lane * bytes;
                if (laneOff < Math.Max(facts.DynamicTop, top) || facts.AddressSaved(laneOff))
                {
                    duplicateOffsets.Add(laneOff);
                    continue;
                }

                if (!pointerCandidates.TryAdd(laneOff, (block.Id, i, lane, count, ptr)))
                {
                    duplicateOffsets.Add(laneOff);
                }
            }
        }

        foreach (var dup in duplicateOffsets)
        {
            pointerCandidates.Remove(dup);
        }

        foreach (var offset in pointerCandidates.Keys.ToArray())
        {
            if (writes.Count(w => w.Overlaps(offset, offset + bytes)) != 1)
            {
                pointerCandidates.Remove(offset);
            }
        }

        if (pointerCandidates.Count == 0)
        {
            return (method, 0);
        }

        var offsets = pointerCandidates.Keys.Order().ToArray();
        var used = new HashSet<long>();
        var blocked = new HashSet<long>();
        var loads = new Dictionary<SemanticExpression, long>(ReferenceEqualityComparer.Instance);
        var pairLoads = new Dictionary<int, (long Start, SemanticExpression.RuntimeIntrinsic Load)>();

        foreach (var block in reachable)
        for (var i = 0; i < block.Statements.Length; ++i)
        {
            var stmt = block.Statements[i];
            if (stmt is SemanticStatement.Return { Value: { } returned } && facts.MayReferToFrame(returned))
            {
                return (method, 0);
            }

            foreach (var node in SemanticExpressionWalk.Evaluated(stmt))
            {
                if (FrameByteIntervals.CallMayUseOutgoingStackArea(node)
                    || node is SemanticExpression.Call call && StackArgumentBinding.HasPendingStackArguments(call)
                    || node is SemanticExpression.Dereference or SemanticExpression.AddressOf
                        or SemanticExpression.Field or SemanticExpression.ArrayElement && facts.MayReferToFrame(node))
                {
                    return (method, 0);
                }

                if (node is not SemanticExpression.RuntimeIntrinsic load
                    || load.Name == "load.compound_part"
                    || !load.Name.StartsWith("load.", StringComparison.Ordinal))
                {
                    continue;
                }

                var width = FrameByteIntervals.ConservativeLoadWidth(load, pointerSize: bytes);
                if (!facts.TryInterval(load.Arguments, 0, width, out var range))
                {
                    if (load is { Arguments: [var dynAddr] } && facts.IsWordRead(load) && facts.DynamicAddressRegionTop(dynAddr) is not null)
                    {
                        continue;
                    }

                    if (load.Arguments.Any(facts.MayReferToFrame))
                    {
                        return (method, 0);
                    }

                    continue;
                }

                if (pointerCandidates.TryGetValue(range.Start, out var cand)
                    && facts.Available(cand.Block, cand.Index, block.Id, i)
                    && facts.IsWordRead(load))
                {
                    loads[load] = range.Start;
                    used.Add(range.Start);
                    continue;
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local pairTarget, Value: var pairVal }
                    && ReferenceEquals(pairVal, load)
                    && facts.IsWordPair(load, pairTarget)
                    && (load.Arguments.Length == 1
                        || SemanticConstants.TryInt64(load.Arguments[1], out var pairDelta) && pairDelta <= long.MaxValue - bytes))
                {
                    var loMatch = pointerCandidates.TryGetValue(range.Start, out var loCand);
                    var hiMatch = pointerCandidates.TryGetValue(range.Start + bytes, out var hiCand);
                    if ((loMatch || hiMatch)
                        && (!loMatch || facts.Available(loCand.Block, loCand.Index, block.Id, i))
                        && (!hiMatch || facts.Available(hiCand.Block, hiCand.Index, block.Id, i)))
                    {
                        pairLoads[pairTarget.Id] = (range.Start, load);
                        if (loMatch) used.Add(range.Start);
                        if (hiMatch) used.Add(range.Start + bytes);
                        continue;
                    }
                }

                var first = Array.BinarySearch(offsets, range.Start);
                if (first < 0) first = Math.Max(0, ~first - 1);
                for (var j = first; j < offsets.Length && offsets[j] < range.End; ++j)
                {
                    if (offsets[j] + bytes > range.Start) blocked.Add(offsets[j]);
                }
            }
        }

        used.ExceptWith(blocked);
        if (used.Count == 0)
        {
            return (method, 0);
        }

        var nextLocalId = method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>().Select(l => l.Id).DefaultIfEmpty(-1).Max() + 1;
        var highLocals = new Dictionary<int, SemanticExpression.Local>();
        foreach (var (pairId, pair) in pairLoads)
        {
            if (!used.Contains(pair.Start) && !used.Contains(pair.Start + bytes)) continue;
            if (facts.HighPart(pairId) is { } part)
            {
                highLocals[pairId] = new SemanticExpression.Local(nextLocalId++, null, part.Type, part.Evidence);
            }
        }

        var storeEdits = new Dictionary<(int Block, int Index), List<int>>();
        foreach (var offset in used)
        {
            var c = pointerCandidates[offset];
            if (!storeEdits.TryGetValue((c.Block, c.Index), out var lanes))
            {
                storeEdits[(c.Block, c.Index)] = lanes = [];
            }

            lanes.Add(c.Lane);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in reachable)
        {
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var i = 0; i < block.Statements.Length; ++i)
            {
                var orig = block.Statements[i];
                if (orig is SemanticStatement.StoreIntrinsic store && storeEdits.TryGetValue((block.Id, i), out var droppedLanes))
                {
                    var count = store.KnownAddressStart ?? (store.Name == "store.unknown" ? 1 : FrameByteIntervals.ValueOperandCount(store));
                    changed = true;
                    if (droppedLanes.Count < count && count == 2)
                    {
                        var keptLane = droppedLanes[0] == 0 ? 1 : 0;
                        var baseArg = store.Arguments[2];
                        long disp = 0;
                        if (store.Arguments.Length > 3) SemanticConstants.TryInt64(store.Arguments[3], out disp);
                        var newDisp = disp + keptLane * bytes;
                        ImmutableArray<SemanticExpression> singleArgs = newDisp == 0 && store.Arguments.Length == 3
                            ? [store.Arguments[keptLane], baseArg]
                            : [store.Arguments[keptLane], baseArg, new SemanticExpression.Constant(newDisp, new TypeConstraint.Integer(64, Signedness.Signed, store.Evidence), store.Evidence)];
                        builder.Add(new SemanticStatement.StoreIntrinsic("store.unknown", singleArgs, store.Evidence) { AccessWidth = bytes });
                    }

                    continue;
                }

                if (orig is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                    && pairLoads.TryGetValue(target.Id, out var pair)
                    && (used.Contains(pair.Start) || used.Contains(pair.Start + bytes)))
                {
                    SemanticExpression ResolvePairLane(int lane, TypeConstraint type)
                    {
                        if (used.Contains(pair.Start + lane * bytes))
                        {
                            return pointerCandidates[pair.Start + lane * bytes].Pointer;
                        }

                        var args = pair.Load.Arguments;
                        if (lane != 0)
                        {
                            long delta = 0;
                            if (args.Length > 1) SemanticConstants.TryInt64(args[1], out delta);
                            var ev = pair.Load.Evidence;
                            args = [args[0], new SemanticExpression.Constant(delta + bytes, new TypeConstraint.Integer(64, Signedness.Signed, ev), ev)];
                        }

                        return pair.Load with { Name = "load.unknown", Arguments = args, AccessWidth = bytes, Type = type };
                    }

                    builder.Add(assign with { Value = ResolvePairLane(0, target.Type) });
                    if (highLocals.TryGetValue(target.Id, out var upper))
                    {
                        builder.Add(new SemanticStatement.Assign(upper, ResolvePairLane(1, upper.Type), assign.Evidence));
                    }

                    changed = true;
                    continue;
                }

                var nextStmt = SemanticExpressionRewrite.StatementReads(orig, ReplacePtrRead);
                changed |= !ReferenceEquals(nextStmt, orig);
                builder.Add(nextStmt);
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = builder.ToImmutable() };
            }
        }

        var guarded = SemanticDefUse.Guard(method, SemanticReachability.KeepReachable(method, rewritten), nameof(ForwardSingleWriteDynamicPointers));
        return (guarded, ReferenceEquals(guarded, method) ? 0 : used.Count);

        SemanticExpression ReplacePtrRead(SemanticExpression node)
        {
            if (loads.TryGetValue(node, out var off) && used.Contains(off))
            {
                return pointerCandidates[off].Pointer;
            }

            if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local pairLoc, var part] }
                && pairLoads.TryGetValue(pairLoc.Id, out var pair)
                && (used.Contains(pair.Start) || used.Contains(pair.Start + bytes))
                && SemanticConstants.TryInt64(part, out var lane))
            {
                return lane == 0 ? pairLoc : highLocals[pairLoc.Id];
            }

            return node;
        }
    }

    /// <summary>
    /// 将完整共享的按值传参槽换成局部。保留 P 和 *V 的原始求值位置，memcpy(P, V, sizeof(T))
    /// 仍在值类型臂，由 <see cref="Shape"/> 在能够还原托管值后处理。
    /// </summary>
    internal static SemanticMethod ForwardBranchPassedSlots(SemanticMethod method, IStaticFieldLookup layout, out int forwarded)
    {
        forwarded = 0;
        if (layout.ClassValueTypeWordDisplacement is not { } typeOffset
            || layout.ClassStackSlotSizeDisplacement is not { } sizeOffset
            || !method.Blocks.Any(b => b.Statements.Any(s => s is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" })))
            return method;

        var bytes = TargetAbiDescriptor.For(method.Abi).PointerSize;
        var alignment = TargetAbiSpec.From(method.Abi).StackAlignmentBytes;
        var facts = new FrameSlotFacts(method, bytes, sizeOffset);
        var cfg = facts.Cfg;
        if (cfg.HasUnresolvedIndirectBranch) return method;
        var definitions = facts.Definitions;
        var writes = new List<FrameByteInterval>();
        var stores = new Dictionary<long, List<(FrameSlotFacts.Word Word, int Lane, int TotalLanes)>>();
        var allocations = new Dictionary<int, SemanticExpression>();
        var saved = new Dictionary<int, int>();
        var lowestSlot = long.MinValue;

        // 已知长度的动态栈块只触及其基址以下的区域。固定格必须在所有这些块的上方。
        bool Allocation(SemanticExpression expression, out SemanticExpression token)
        {
            token = null!;
            if (expression is not SemanticExpression.Local local) return false;
            if (allocations.TryGetValue(local.Id, out var known))
            {
                token = known;
                return true;
            }
            if (!TryDynamicSlot(facts, expression, sizeOffset, alignment, out token, out var top)) return false;
            lowestSlot = Math.Max(lowestSlot, top);
            allocations[local.Id] = token;
            return true;
        }

        SemanticExpression? SizeToken(SemanticExpression size) =>
            FgsProtocolLifter.SizeToken(size, definitions, sizeOffset);

        bool RecordStore(SemanticStatement.StoreIntrinsic store, int block, int index)
        {
            var args = store.Arguments;
            if (store.Name is not ("store.unknown" or "store.compound")) return !args.Any(facts.MayReferToFrame);
            var count = store.KnownAddressStart ?? (store.Name == "store.unknown" ? 1 : FrameByteIntervals.ValueOperandCount(store));
            if (count <= 0 || count >= args.Length) return false;
            var width = FrameByteIntervals.ConservativeStoreWidth(store, pointerSize: bytes);
            if (!facts.TryInterval(args, count, width, out var range))
            {
                if (!facts.TryNestedStore(store, out var top)) return !args.Any(facts.MayReferToFrame);
                lowestSlot = Math.Max(lowestSlot, top);
                return true;
            }
            writes.Add(range);
            var completeWords = store.ZeroFrom == 0 && width == count * bytes && count <= 2;
            for (var lane = 0; lane < count; ++lane)
            {
                if (facts.MayReferToFixedFrame(args[lane]))
                {
                    if (!completeWords || args[lane] is not SemanticExpression.Local pointer || !Allocation(pointer, out _)) return false;
                    saved[pointer.Id] = saved.GetValueOrDefault(pointer.Id) + 1;
                }
                if (completeWords)
                {
                    var laneStart = range.Start + lane * bytes;
                    if (!stores.TryGetValue(laneStart, out var list)) stores[laneStart] = list = [];
                    list.Add((new(laneStart, block, index, args[lane], count == 1), lane, count));
                }
            }
            return true;
        }

        var reachable = method.Blocks.Where(b => facts.Reachable(b.Id)).ToArray();
        foreach (var block in reachable)
        for (var i = 0; i < block.Statements.Length; ++i)
            if (block.Statements[i] is SemanticStatement.StoreIntrinsic store && !RecordStore(store, block.Id, i))
            {
                if (Tracing) Console.Error.WriteLine($"[shared-frame] B{block.Id} store {SemanticDump.Statement(store)}");
                return method;
            }

        var plans = new Dictionary<long, ((FrameSlotFacts.Word Word, int Lane, int TotalLanes) First, (FrameSlotFacts.Word Word, int Lane, int TotalLanes) Second, int Join)>();
        foreach (var (offset, list) in stores)
        {
            if (list.Count != 2 || offset < lowestSlot || writes.Count(w => w.Overlaps(offset, offset + bytes)) != 2) continue;
            var (allocationEntry, referenceEntry) = list[0].Word.Value is SemanticExpression.Local loc0 && Allocation(loc0, out _) ? (list[0], list[1]) : (list[1], list[0]);
            var allocation = allocationEntry.Word;
            var reference = referenceEntry.Word;
            if (allocation.Value is not SemanticExpression.Local pointer || saved.GetValueOrDefault(pointer.Id) != 1
                || !Allocation(pointer, out var allocatedType)
                || !TryUnwrapReferenceArmLoad(facts, cfg, reference, out var load, out var source)
                || !facts.IsWordRead(load) || !load.FloatRegisters.IsDefaultOrEmpty
                || !((source is SemanticExpression.Parameter parameter && ManagedArrayType.KeyOf(parameter.Type) is { } key
                        && key == ManagedArrayType.KeyOf(allocatedType.Type))
                    || Allocation(source, out var sourceType) && SameToken(sourceType, allocatedType)
                        && !facts.Form(source).SameAs(facts.Form(pointer)))
                || cfg.PredecessorsOf(reference.Block) is not [var forkId]
                || cfg.Blocks[forkId] is not { Statements: [.., SemanticStatement.ConditionalBranch branch] } fork
                || !facts.Available(allocation, fork.Id, fork.Statements.Length - 1)
                || !TrySharedValueTypeTest(branch.Condition, definitions, typeOffset, out var positive, out var tested, typedContext: true)
                || tested.IsSlotAddress || !SameToken(allocatedType, tested)
                || (positive ? branch.FalseBlock : branch.TrueBlock) != reference.Block)
                continue;

            var valueId = positive ? branch.TrueBlock : branch.FalseBlock;
            if (valueId == reference.Block || !cfg.Blocks.TryGetValue(valueId, out var valueArm)
                || cfg.PredecessorsOf(valueId) is not [var parent] || parent != forkId
                || cfg.Blocks[reference.Block] is not { Statements: [.., SemanticStatement.Branch toJoin] } referenceArm
                || valueArm.Statements is not [.., SemanticStatement.Branch valueJump]
                || cfg.SkipEmptyEdges(toJoin.TargetBlock) is var join && (join != cfg.SkipEmptyEdges(valueJump.TargetBlock)
                    || cfg.PredecessorsOf(join).Length != 2)
                || !(referenceArm.ExceptionSuccessors.IsDefaultOrEmpty || ExceptionPathFacts.SameHandlers(fork, referenceArm, cfg.Blocks))
                || !(valueArm.ExceptionSuccessors.IsDefaultOrEmpty || ExceptionPathFacts.SameHandlers(fork, valueArm, cfg.Blocks))
                || !facts.Dominates(fork.Id, join)
                || cfg.ReachableFrom(forkId, includeSelf: false).Contains(forkId)) continue;

            // 同一局部或形参可在两臂读取。展开到相同的调用表达式不能证明两次求值得到同一个地址。
            if (valueArm.Statements.Count(s => s is SemanticStatement.Expression { Value: var expr }
                && FrameSlotFacts.TryRawBlockTransfer(expr, out var to, out var from, out var size, out var isCopy)
                && isCopy
                && SemanticDefinitions.StructurallyEqual(to, allocation.Value)
                && SemanticDefinitions.StructurallyEqual(from, source)
                && SizeToken(size) is { } copied && SameToken(copied, tested)) == 1)
                plans[offset] = (allocationEntry, referenceEntry, join);
        }
        if (plans.Count == 0) return method;

        var used = new HashSet<long>();
        var reads = new Dictionary<SemanticExpression, long>(ReferenceEqualityComparer.Instance);
        var pairs = new Dictionary<int, (long Start, SemanticExpression.RuntimeIntrinsic Load)>();
        var consumers = new List<SemanticExpression>();
        var projections = new List<SemanticExpression.RuntimeIntrinsic>();
        foreach (var block in reachable)
        for (var index = 0; index < block.Statements.Length; ++index)
        {
            var statement = block.Statements[index];
            if (statement is SemanticStatement.Return or SemanticStatement.Throw or SemanticStatement.Assign { Target: not SemanticExpression.Local }
                && SemanticExpressionWalk.Roots(statement).Any(facts.MayReferToFixedFrame)) return method;

            foreach (var node in SemanticExpressionWalk.Evaluated(statement))
            {
                if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" } projection)
                {
                    projections.Add(projection);
                    continue;
                }
                if (FrameSlotFacts.TryRawBlockTransfer(node, out var destination, out var input, out var length, out var isCopy)
                    && SizeToken(length) is { } type
                    && (!facts.MayReferToFrame(destination) || Allocation(destination, out var into) && SameToken(into, type))
                    && (!isCopy || !facts.MayReferToFrame(input) || Allocation(input, out var from) && SameToken(from, type)))
                    continue;
                if (node is SemanticExpression.RuntimeIntrinsic ubIntr
                    && RuntimeOperandFacts.TryBufferedUnbox(ubIntr, out var ubObj, out var ubType, out var ubScratch, definitions)
                    && !facts.MayReferToFrame(ubObj) && !facts.MayReferToFrame(ubType)
                    && FgsProtocolLifter.TryTypeToken(ubType, definitions) is { } ubTok
                    && (!facts.MayReferToFrame(ubScratch) || Allocation(ubScratch, out var ubInto) && SameToken(ubInto, ubTok)))
                    continue;
                var outgoing = FrameByteIntervals.CallMayUseOutgoingStackArea(node);
                if (!outgoing && facts.TryFixedReturnWrite(node, out var write))
                {
                    foreach (var offset in plans.Keys.Where(o => write.Overlaps(o, o + bytes)).ToArray())
                        plans.Remove(offset);
                    continue;
                }
                if (!outgoing && node is SemanticExpression.Call { Method: not null } or SemanticExpression.NewObject)
                {
                    consumers.Add(node);
                    continue;
                }
                if (outgoing
                    || node is SemanticExpression.Call call && StackArgumentBinding.HasPendingStackArguments(call)
                    || node is SemanticExpression.Lambda lambda && SemanticExpressionWalk.All(lambda).Any(facts.MayReferToFrame)
                    || node is SemanticExpression.Dereference or SemanticExpression.AddressOf or SemanticExpression.Field
                        or SemanticExpression.ArrayElement && facts.MayReferToFrame(node)
                    || (EvaluationEffects.WritesMemory(node) || node is SemanticExpression.Call or SemanticExpression.NewObject
                        or SemanticExpression.RuntimeIntrinsic { Operation: not null } or SemanticExpression.RuntimeIntrinsic { StructureReturn: not null })
                        && SemanticExpressionWalk.Children(node).Any(facts.MayReferToFrame))
                {
                    if (Tracing) Console.Error.WriteLine($"[shared-frame] B{block.Id} effect {SemanticDump.Expression(node)}");
                    return method;
                }

                if (node is not SemanticExpression.RuntimeIntrinsic load || !load.Name.StartsWith("load.", StringComparison.Ordinal)) continue;
                var width = FrameByteIntervals.ConservativeLoadWidth(load, pointerSize: bytes);
                if (!facts.TryInterval(load.Arguments, 0, width, out var read))
                {
                    if (load is { Arguments: [var address] } && facts.IsWordRead(load) && Allocation(address, out _)) continue;
                    if (load.Arguments.Any(facts.MayReferToFrame)) return method;
                    continue;
                }

                foreach (var offset in plans.Keys.Where(o => read.Overlaps(o, o + bytes)).ToArray())
                {
                    var join = plans[offset].Join;
                    if (facts.Dominates(join, block.Id) && load.Access is null && load.FloatRegisters.IsDefaultOrEmpty)
                    {
                        if (read.Start == offset && facts.IsWordRead(load))
                        {
                            reads[load] = offset;
                            used.Add(offset);
                            continue;
                        }
                        if ((offset == read.Start || offset == read.Start + bytes)
                            && statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                            && ReferenceEquals(value, load) && facts.IsWordPair(load, target)
                            && (load.Arguments.Length == 1
                                || SemanticConstants.TryInt64(load.Arguments[1], out var delta) && delta <= long.MaxValue - bytes))
                        {
                            pairs[target.Id] = (read.Start, load);
                            used.Add(offset);
                            continue;
                        }
                    }
                    plans.Remove(offset);
                }
            }
        }

        // Resolve consumers after checking all reads. An overlapping access later
        // in block order can invalidate a previously seen projection.
        var proven = new Dictionary<SemanticExpression, TypeKey>(ReferenceEqualityComparer.Instance);
        var required = new HashSet<long>();
        void Bind(SemanticExpression read, long offset)
        {
            if (plans.TryGetValue(offset, out var plan) && plan.First.Word.Value is SemanticExpression.Local local
                && ManagedArrayType.KeyOf(allocations[local.Id].Type) is { } key)
            {
                proven[read] = key;
                required.Add(offset);
            }
        }
        foreach (var (read, offset) in reads) Bind(read, offset);
        foreach (var part in projections)
            if (part.Arguments is [SemanticExpression.Local producer, var index] && pairs.TryGetValue(producer.Id, out var pair)
                && SemanticConstants.TryInt64(index, out var lane) && lane is 0 or 1)
                Bind(part, pair.Start + lane * bytes);
        foreach (var consumer in consumers)
        {
            if (!facts.TryIsolateCall(consumer, out var bound, proven))
            {
                if (Tracing) Console.Error.WriteLine($"[shared-frame] unproven {SemanticDump.Expression(consumer)} reads={proven.Count} pairs={pairs.Count}");
                return method;
            }
            lowestSlot = Math.Max(lowestSlot, bound);
        }
        if (required.Any(o => o < lowestSlot)) return method;
        used.RemoveWhere(o => o < lowestSlot || !plans.ContainsKey(o));
        if (used.Count == 0) return method;

        var next = method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>().Select(l => l.Id).DefaultIfEmpty(-1).Max() + 1;
        var passed = new Dictionary<long, SemanticExpression.Local>();
        var replacements = new Dictionary<(int Block, int Index, int Lane), SemanticExpression.Local>();
        var touchedStores = new HashSet<(int Block, int Index)>();
        foreach (var offset in used.Order())
        {
            var (first, second, _) = plans[offset];
            var evidence = first.Word.Value.Evidence;
            var local = new SemanticExpression.Local(next++, null, new TypeConstraint.Unknown(evidence), evidence);
            passed[offset] = replacements[(first.Word.Block, first.Word.Index, first.Lane)] = replacements[(second.Word.Block, second.Word.Index, second.Lane)] = local;
            touchedStores.Add((first.Word.Block, first.Word.Index));
            touchedStores.Add((second.Word.Block, second.Word.Index));
        }

        // 低位留在原寄存器。另一半必须在 ldp 的位置取快照，不能在稍后的提取点重读内存。
        var high = new Dictionary<int, SemanticExpression.Local>();
        foreach (var (id, pair) in pairs)
        {
            if (!passed.ContainsKey(pair.Start) && !passed.ContainsKey(pair.Start + bytes)) continue;
            if (facts.HighPart(id) is { } part)
                high[id] = new SemanticExpression.Local(next++, null, part.Type, part.Evidence);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in reachable)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            for (var index = 0; index < block.Statements.Length; ++index)
            {
                var original = block.Statements[index];
                if (original is SemanticStatement.StoreIntrinsic store && touchedStores.Contains((block.Id, index)))
                {
                    var count = store.KnownAddressStart ?? (store.Name == "store.unknown" ? 1 : FrameByteIntervals.ValueOperandCount(store));
                    for (var lane = 0; lane < count; ++lane)
                    {
                        if (replacements.TryGetValue((block.Id, index, lane), out var local))
                        {
                            statements.Add(new SemanticStatement.Assign(local, store.Arguments[lane], store.Evidence));
                        }
                        else
                        {
                            var baseArg = store.Arguments[count];
                            long disp = 0;
                            if (store.Arguments.Length > count + 1) SemanticConstants.TryInt64(store.Arguments[count + 1], out disp);
                            var newDisp = disp + lane * bytes;
                            ImmutableArray<SemanticExpression> singleArgs = newDisp == 0 && store.Arguments.Length == count + 1
                                ? [store.Arguments[lane], baseArg]
                                : [store.Arguments[lane], baseArg, new SemanticExpression.Constant(newDisp, new TypeConstraint.Integer(64, Signedness.Signed, store.Evidence), store.Evidence)];
                            statements.Add(new SemanticStatement.StoreIntrinsic("store.unknown", singleArgs, store.Evidence) { AccessWidth = bytes });
                        }
                    }
                    changed = true;
                    continue;
                }
                if (original is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                    && pairs.TryGetValue(target.Id, out var pair)
                    && (passed.ContainsKey(pair.Start) || passed.ContainsKey(pair.Start + bytes)))
                {
                    SemanticExpression Lane(int lane, TypeConstraint type)
                    {
                        if (passed.TryGetValue(pair.Start + lane * bytes, out var value)) return value;
                        var args = pair.Load.Arguments;
                        if (lane != 0)
                        {
                            long delta = 0;
                            if (args.Length > 1) SemanticConstants.TryInt64(args[1], out delta);
                            var evidence = pair.Load.Evidence;
                            args = [args[0], new SemanticExpression.Constant(delta + bytes,
                                new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence)];
                        }
                        return pair.Load with { Name = "load.unknown", Arguments = args, AccessWidth = bytes, Type = type };
                    }

                    statements.Add(assign with { Value = Lane(0, target.Type) });
                    if (high.TryGetValue(target.Id, out var upper))
                        statements.Add(new SemanticStatement.Assign(upper, Lane(1, upper.Type), assign.Evidence));
                    changed = true;
                    continue;
                }
                var result = SemanticExpressionRewrite.StatementReads(original, Replace);
                statements.Add(result);
                changed |= !ReferenceEquals(original, result);
            }
            if (changed) rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
        }
        var candidate = IncrementalJointWorklist.ReplaceBlocksPreservingMetadata(method, rewritten);
        var guarded = SemanticDefUse.Guard(method, candidate, nameof(ForwardBranchPassedSlots));
        if (!ReferenceEquals(guarded, method)) forwarded = used.Count;
        return guarded;

        SemanticExpression Replace(SemanticExpression node)
        {
            if (reads.TryGetValue(node, out var offset) && passed.TryGetValue(offset, out var value)) return value;
            if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local local, var part] }
                && pairs.TryGetValue(local.Id, out var pair) && (passed.ContainsKey(pair.Start) || passed.ContainsKey(pair.Start + bytes))
                && SemanticConstants.TryInt64(part, out var lane))
                return lane == 0 ? local : high[local.Id];
            return node;
        }
    }

    /// <summary>
    /// <c>base - ((x + 15) &amp; ~15)</c>，x 不是常数：<c>alloca</c> 按 16 对齐开出来的一块栈。装箱的载荷若是它，
    /// 装进去的是这块里的值，不是这个地址（更不是一个整数）。
    /// </summary>
    internal static bool TrySharedValueTypeTest(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long valueTypeWordOffset,
        out bool positive,
        out SemanticExpression.RuntimeIntrinsic token,
        bool typedContext = false)
    {
        if (FgsProtocolLifter.TryValueTypeTest(condition, definitions, valueTypeWordOffset, out positive, out token, typedContext))
        {
            return true;
        }

        token = default!;
        positive = false;
        if (valueTypeWordOffset <= 0)
        {
            return false;
        }

        var peeled = SemanticDefinitions.Deref(condition, definitions);
        if (peeled is not SemanticExpression.Binary { Operator: "!=" or "==" } eq
            || !SemanticConstants.TryInt64(eq.Right, out var zeroVal)
            || zeroVal != 0)
        {
            return false;
        }

        var left = SemanticDefinitions.Deref(eq.Left, definitions);
        if (left is SemanticExpression.Binary { Operator: "&" or "and" } bitAnd
            && ((SemanticConstants.TryInt64(bitAnd.Right, out var m) && m == 1) ? bitAnd.Left
                : (SemanticConstants.TryInt64(bitAnd.Left, out m) && m == 1) ? bitAnd.Right : null) is { } unmasked)
        {
            left = SemanticDefinitions.Deref(unmasked, definitions);
        }

        if (left is not SemanticExpression.Binary { Operator: ">>u" or ">>" or "lshr" or "ashr" } shift
            || !SemanticConstants.TryInt64(shift.Right, out var shiftBits)
            || shiftBits != 31)
        {
            return false;
        }

        var word = SemanticDefinitions.Deref(shift.Left, definitions);
        while (word is SemanticExpression.Unary
            {
                Operator: "cast" or "truncate" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "copy",
                Operand: var innerWord
            })
        {
            word = SemanticDefinitions.Deref(innerWord, definitions);
        }

        if (word is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [var address, var delta],
                AccessWidth: 0 or 4,
                FloatRegisters.IsDefaultOrEmpty: true,
                Operation: null,
                StructureReturn: null
            } load
            || !FgsProtocolLifter.IsPlain(load)
            || FrameByteIntervals.IsVolatileOrAcquireLoad(load)
            || !SemanticConstants.TryInt64(delta, out var offset)
            || offset != valueTypeWordOffset
            || FgsProtocolLifter.TryTypeToken(address, definitions) is not { } typeTok)
        {
            return false;
        }

        token = typeTok;
        positive = eq.Operator == "!=";
        return true;
    }

    internal static bool IsDynamicStackAllocation(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = Peel(expression, definitions);
        return current is SemanticExpression.Binary { Operator: "-" or "sub" } subtract
            && AlignedDynamicAmount(subtract.Right, definitions) is not null;
    }

    private abstract record Pointer;

    /// <summary>alloca 开出来的一块 T。</summary>
    private sealed record SlotPointer(int Slot) : Pointer;

    /// <summary>形参的数据指针：值就是形参本身。</summary>
    private sealed record ParameterPointer(SemanticExpression.Parameter Parameter) : Pointer;

    private sealed record ElementPointer(
        SemanticExpression Array,
        SemanticExpression Index,
        TypeConstraint Element,
        SemanticExpression? Second = null,
        ImmutableArray<SemanticExpression> ExtraIndices = default) : Pointer
    {
        public SemanticExpression.ArrayElement ToArrayElement(TypeConstraint type, EvidenceSet evidence) =>
            ExtraIndices.IsDefaultOrEmpty
                ? new(Array, Index, type, evidence, Second)
                : new(Array, Index, type, evidence, Second) { ExtraIndices = ExtraIndices };
    }

    /// <summary>
    /// 拆出来的值：<c>(T)obj</c> 的数据指针是 <c>UnBox(obj, T)</c>，ValueBoxFolding 按 C# 隐式拆箱的约定把它写成了 obj 本身。
    /// memcpy 的源是一个对象引用只能是这个来历——完整共享里 T 的数据指针指向的是槽（槽里才是引用），不会是对象。
    /// </summary>
    private sealed record UnboxedPointer(SemanticExpression Boxed) : Pointer;

    /// <summary>T 型实例字段的数据指针（SharedGenericFieldFolding 已经把 <c>get_instance_field_data_pointer</c> 收成字段）。</summary>
    private sealed record FieldPointer(SemanticExpression.Field Field) : Pointer;

    private sealed record ReturnPointer : Pointer;

    /// <summary>几种数据指针汇合的局部。</summary>
    private sealed record PhiPointer(int Local) : Pointer;

    /// <summary>
    /// 别的趟已经把一块 alloca 换成了值类型局部（AsyncLazy 构造里的 <c>awaiter</c>），memcpy 的一端还写着那个局部：它代表自己的存储。
    /// 只在 memcpy 两端、类型与 sizeof 令牌是同一个值类型时认。
    /// </summary>
    private sealed record ValuePointer(SemanticExpression.Local Variable) : Pointer;

    /// <summary>
    /// 前序语义趟（如 <see cref="SharedGenericFieldFolding"/> + <see cref="InlinedGetterFolding"/>）已将 <c>memcpy</c> 的源操作数
    /// 从字段数据指针还原为类型 <c>T</c> 的纯托管值表达式（如 <c>current.get_Value():T</c>）。
    /// </summary>
    private sealed record MaterializedSourcePointer(SemanticExpression Expression) : Pointer;

    /// <summary>非托管裸指针（如 C# <c>stackalloc</c> / <c>void*</c> 缓冲区），经 <c>ldobj !!T</c> / <c>stobj !!T</c> 读写 T 值。</summary>
    private sealed record RawPointer(SemanticExpression Address) : Pointer;

    private sealed record PlanResult(Dictionary<int, SemanticBlock> Rewritten, int Folded, HashSet<int> Leaked);

    /// <summary><see cref="Shape"/> 改写时「这条语句删掉」的记号。</summary>
    private static readonly SemanticStatement Dropped = new SemanticStatement.Branch(-1, EvidenceSet.Empty);

    private sealed partial class Shape
    {
        private readonly SemanticMethod _method;
        private readonly IStaticFieldLookup _layout;
        private readonly SharedStorageFacts _storage;
        private readonly SharedArgumentFacts _arguments;
        private readonly LocalCopyFacts.ReferenceWrites _references;
        private readonly TargetAbiDescriptor _abi;
        private readonly string _coreLib;
        private readonly long _sizeOffset;
        private readonly Dictionary<int, SemanticExpression> _definitions;
        private readonly Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>> _writes = [];
        private readonly Dictionary<int, int> _reads = [];
        private readonly Dictionary<int, SemanticExpression> _slots = [];
        private readonly HashSet<int> _allocations = [];
        private readonly int _firstLocal;
        private readonly Lazy<FrameSlotFacts> _frame;
        private HashSet<int> _excluded = [];

        private TypeKey UnsafeTypeKey => new(_coreLib, "System.Runtime.CompilerServices", "Unsafe");

        public Shape(SemanticMethod method, IStaticFieldLookup layout, long sizeOffset)
        {
            _method = method;
            _layout = layout;
            _storage = new(method.Method, layout);
            _arguments = new(layout, _storage);
            _abi = TargetAbiDescriptor.For(method.Abi);
            _coreLib = ResolveCoreLibAssembly(method, layout);
            _sizeOffset = sizeOffset;
            _references = new(method, _arguments);
            _definitions = SemanticDefinitions.Collect(method, null, _references.All);
            _frame = new(() => new FrameSlotFacts(method, _abi.PointerSize, _sizeOffset));
            var maxLocal = -1;
            foreach (var block in method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                    {
                        if (!_writes.TryGetValue(target.Id, out var list))
                        {
                            list = [];
                            _writes[target.Id] = list;
                        }

                        list.Add((block.Id, index, value));
                    }

                    foreach (var expression in SemanticExpressionWalk.All(statement))
                    {
                        if (expression is SemanticExpression.Local local)
                        {
                            maxLocal = Math.Max(maxLocal, local.Id);
                        }
                    }

                    var reads = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                        ? SemanticExpressionWalk.All(assign.Value)
                        : SemanticExpressionWalk.All(statement);
                    foreach (var expression in reads)
                    {
                        if (expression is SemanticExpression.Local read)
                        {
                            _reads[read.Id] = _reads.GetValueOrDefault(read.Id) + 1;
                        }
                    }
                }
            }

            _firstLocal = maxLocal + 1;
            foreach (var (id, writes) in _writes)
            {
                if (writes.Count == 1
                    && TryAllocation(writes[0].Value, out var token, out var boxBuffer, allowOpenGenericType: true))
                {
                    _allocations.Add(id);
                    if (!boxBuffer)
                    {
                        _slots[id] = token;
                    }
                }
                else if (writes.Count >= 2)
                {
                    var allocMatches = writes
                        .Where(w => TryAllocation(w.Value, out _, out var isBox, allowOpenGenericType: true) && !isBox)
                        .ToArray();
                    if (allocMatches is [var singleAlloc]
                        && TryAllocation(singleAlloc.Value, out var coalescedToken, out _, allowOpenGenericType: true))
                    {
                        _coalescedSlots[id] = (singleAlloc.Block, singleAlloc.Index, coalescedToken);
                    }
                }
            }
        }

        private readonly Dictionary<int, (int Block, int Index, SemanticExpression Token)> _coalescedSlots = [];

        public PlanResult Plan(HashSet<int> excluded)
        {
            _excluded = excluded;
            _pointers.Clear();
            var phis = new Dictionary<int, SemanticExpression.Local>();
            var homes = new Dictionary<int, SemanticExpression.Local>();
            var nextLocal = _firstLocal;
            foreach (var (slot, token) in _slots.OrderBy(pair => pair.Key))
            {
                if (!excluded.Contains(slot))
                {
                    homes[slot] = new SemanticExpression.Local(nextLocal++, null, TokenType(token), token.Evidence);
                }
            }

            var leaked = new HashSet<int>();
            var rewritten = new Dictionary<int, SemanticBlock>();
            var folded = 0;
            var statementIndexMap = new Dictionary<(int BlockId, int OldIndex), int>();
            SolveTransfers(homes);
            foreach (var block in _method.Blocks)
            {
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                var changed = false;
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    var next = _transfers.TryGetValue((block.Id, index), out var transfer)
                        ? transfer : Rewrite(block, index, statement, homes, phis, ref nextLocal);
                    if (_transferred.Count != 0 && !ReferenceEquals(next, Dropped))
                    {
                        next = Map(next, e => e is SemanticExpression.Local local
                            && _transferred.TryGetValue(local.Id, out var type) && local.Type != type
                                ? local with { Type = type } : null);
                        if (next is SemanticStatement.Assign { Target: SemanticExpression.Local target } assignment
                            && _transferred.TryGetValue(target.Id, out var assigned) && assigned != target.Type)
                            next = assignment with { Target = target with { Type = assigned } };
                    }
                    if (!ReferenceEquals(next, statement))
                    {
                        changed = true;
                        folded++;
                    }

                    if (ReferenceEquals(next, Dropped))
                    {
                        continue;
                    }

                    statementIndexMap[(block.Id, index)] = statements.Count;
                    statements.Add(next);
                    if (next is SemanticStatement.Return && statement is not SemanticStatement.Return)
                    {
                        // memcpy(il2cppRetVal, …) 换成了 return：块里后面只剩跳到空 return 的那一跳。
                        break;
                    }
                }

                if (changed)
                {
                    rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
                }
            }

            // φ 的定义点：换成值之后再看一遍，用处之外没有别的读、定义到用处之间没有写内存才算数。
            foreach (var (local, home) in phis)
            {
                if (!JoinedReadFacts.StableAtAllReads(Graph, local,
                    use => Resolve(use) is PhiPointer address && address.Local == local))
                {
                    leaked.Add(local);
                    if (Tracing)
                    {
                        Console.Error.WriteLine($"[shared-values] {_method.Method.Name} φ {local} 定义到用处之间写了内存");
                    }

                    continue;
                }

                foreach (var (blockId, index, value) in _writes[local])
                {
                    var resolvedArm = Resolve(value) ?? FieldAddress(value, (blockId, index));
                    if (resolvedArm is PhiPointer && Unboxed(value) is { } boxedArm)
                    {
                        resolvedArm = boxedArm;
                    }

                    if ((resolvedArm ?? Unboxed(value)) is not { } pointer
                        || pointer is not UnboxedPointer
                            && (KeyOf(home.Type) is not { } requested || !Matches(pointer, requested, homes))
                        || Read(pointer, homes, phis, home.Type, home.Evidence) is not { } read)
                    {
                        leaked.Add(local);
                        break;
                    }

                    var block = rewritten.TryGetValue(blockId, out var already)
                        ? already
                        : _method.Blocks.First(candidate => candidate.Id == blockId);
                    var statements = block.Statements.ToBuilder();
                    var mappedIndex = statementIndexMap.TryGetValue((blockId, index), out var remapped) ? remapped : index;
                    if (mappedIndex < 0
                        || mappedIndex >= statements.Count
                        || statements[mappedIndex] is not SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target } } original
                        || target != local)
                    {
                        leaked.Add(local);
                        break;
                    }

                    statements[mappedIndex] = new SemanticStatement.Assign(home, read, original.Evidence);
                    rewritten[blockId] = block with { Statements = statements.ToImmutable() };
                    folded++;
                }
            }

            folded += PruneDeadSpilledParameterSelects(rewritten);

            // 改写之后还提到栈槽 / φ 的语句：定义自己（以及以它为基址的下一块 alloca、不重叠固定负偏移子栈区、原样的别名拷贝）之外都是认不出的用法。
            var postRewriteUnread = ComputeUnreadArithmetic(rewritten);
            var disjointSubFrames = ComputeDisjointFixedSubFrames(rewritten, postRewriteUnread);
            foreach (var block in _method.Blocks)
            {
                var statements = rewritten.TryGetValue(block.Id, out var changedBlock) ? changedBlock.Statements : block.Statements;
                foreach (var statement in statements)
                {
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } definition
                        && (_allocations.Contains(target.Id)
                            || phis.ContainsKey(target.Id)
                            || IsPointerAlias(target.Id)
                            || IsUnreadArithmetic(definition)
                            || postRewriteUnread.Contains(target.Id)
                            || disjointSubFrames.Contains(target.Id)))
                    {
                        continue;
                    }

                    // AArch64 上动态栈分配（如 IL localloc：`sp' = prevSp - ((n + 15) & ~15)` 或其条件选择）在 prevSp 下方开辟互不相交的新栈区，
                    // 绝不读写或别名 prevSp 上方的 T 槽；仅检查偏移量本身不泄漏槽，不把 prevSp 基址算作槽泄漏。
                    if (statement is SemanticStatement.Assign { Value: var rhs }
                        && TryDisjointSubAllocationAmount(rhs, out var subAmount))
                    {
                        foreach (var expression in SemanticExpressionWalk.All(subAmount))
                        {
                            if (expression is SemanticExpression.Local amountLocal)
                            {
                                if (phis.ContainsKey(amountLocal.Id))
                                {
                                    leaked.Add(amountLocal.Id);
                                    Trace(amountLocal.Id, statement);
                                }

                                if (Resolve(amountLocal) is PhiPointer amountPhi && phis.ContainsKey(amountPhi.Local))
                                {
                                    leaked.Add(amountPhi.Local);
                                    Trace(amountPhi.Local, statement);
                                }

                                foreach (var slot in SlotsBehind(amountLocal))
                                {
                                    leaked.Add(slot);
                                    Trace(slot, statement);
                                }
                            }
                        }

                        continue;
                    }

                    foreach (var expression in SemanticExpressionWalk.All(statement))
                    {
                        if (expression is not SemanticExpression.Local local)
                        {
                            continue;
                        }

                        if (phis.ContainsKey(local.Id))
                        {
                            leaked.Add(local.Id);
                            Trace(local.Id, statement);
                        }

                        if (Resolve(local) is PhiPointer behindPhi && phis.ContainsKey(behindPhi.Local))
                        {
                            leaked.Add(behindPhi.Local);
                            Trace(behindPhi.Local, statement);
                        }

                        foreach (var slot in SlotsBehind(local))
                        {
                            leaked.Add(slot);
                            Trace(slot, statement);
                        }
                    }
                }
            }

            if (leaked.Count == 0 && folded > 0 && (homes.Count != 0 || phis.Count != 0))
            {
                // Test the actual candidate, including rewritten edges and any newly introduced
                // reads. A write to the address of a stack slot never initializes its contents.
                var candidate = SemanticReachability.KeepReachable(_method, rewritten);
                var owners = homes.Concat(phis).ToDictionary(pair => pair.Value.Id, pair => pair.Key);
                foreach (var missing in SemanticDefUse.ReadBeforeDefinition(candidate, owners.Keys.ToHashSet()))
                    leaked.Add(owners[missing]);
            }
            return new PlanResult(rewritten, folded, leaked);
        }

        private SemanticStatement Rewrite(
            SemanticBlock block, int index, SemanticStatement statement,
            Dictionary<int, SemanticExpression.Local> homes,
            Dictionary<int, SemanticExpression.Local> phis,
            ref int nextLocal)
        {
            var evidence = statement.Evidence;
            bool CanReturn(TypeConstraint type) =>
                (KeyOf(_method.ReturnType) is not { } expected || KeyOf(type) is not { } actual || expected == actual
                    || !expected.IsConstructed && expected.Name == FullySharedGenericAbi.StructTypeName
                        && _layout is IMethodReturnTypeLookup lookup
                        && lookup.DeclaredReturnParameter(_method.Method) == actual)
                && (statement is SemanticStatement.Return
                    || SharedReturnSolver.EndsWithVoidReturn(block, index, Graph.Blocks));

            // 往 T 的存储里 memcpy 之后的 GC 写屏障（`Il2CppCodeGenWriteBarrierForClass(T, dst, src)`，src 是装值的那一块）：运行期簿记，
            // C# 里没有对应的语句。拷贝本身改写成赋值之后它还提到那一块，整块会被当成泄漏放弃（StylePropertyAnimationSystem 的
            // `timing[i] = timingData`、BetterList.Insert 的 `Buffer[i] = item`）。同时支持顶层 Expression 与结果无人读取的 Assign 形式。
            var barrierIntrinsic = statement switch
            {
                SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic exprBarrier }
                    when exprBarrier.Operation == RuntimeOperation.WriteBarrier || exprBarrier.Name == "il2cpp.write_barrier" => exprBarrier,
                SemanticStatement.Assign { Target: SemanticExpression.Local wbTarget, Value: SemanticExpression.RuntimeIntrinsic assignBarrier }
                    when (assignBarrier.Operation == RuntimeOperation.WriteBarrier || assignBarrier.Name == "il2cpp.write_barrier")
                        && !IsLocalReadAnywhere(wbTarget.Id) => assignBarrier,
                _ => null
            };
            if (barrierIntrinsic is not null
                && SemanticExpressionWalk.All(barrierIntrinsic).OfType<SemanticExpression.Local>().Any(local => phis.ContainsKey(local.Id) || SlotsBehind(local).Any()))
            {
                return Dropped;
            }

            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: [SemanticExpression.Local pointer, ..] }
                && Resolve(pointer) is SlotPointer && _frame.Value.Words.Any(word => word.Block == block.Id && word.Index == index
                    && word.Single && _frame.Value.Unobserved(_method, word)))
                return Dropped;

            if ((TryCopy(statement, "memcpy", out var copy) || TryCopy(statement, "memmove", out copy)) && TryTypeOfSize(copy.Arguments[2]) is { } copied)
            {
                var type = TokenType(copied);
                Pointer? Storage(SemanticExpression operand) => Resolve(operand) ?? FieldAddress(operand, (block.Id, index));
                var knownDestination = Storage(copy.Arguments[0]) ?? WrittenParameter(copy.Arguments[0]) ?? ValueStorage(copy.Arguments[0], type);
                var knownSource = Storage(copy.Arguments[1]) ?? Unboxed(copy.Arguments[1]) ?? ValueStorage(copy.Arguments[1], type) ?? MaterializedSource(copy.Arguments[1], type);
                if (knownDestination is ReturnPointer && !CanReturn(type)
                    || !CompatibleSize(knownDestination, copied, homes) || !CompatibleSize(knownSource, copied, homes))
                    return statement;
                if (knownDestination is { } destination
                    && knownSource is { } source
                    && destination is not PhiPointer)
                {
                    var value = Read(source, homes, EnsurePhi(source, phis, type, evidence, ref nextLocal), type, evidence);
                    if (value is not null)
                    {
                        if (destination is ReturnPointer)
                        {
                            return new SemanticStatement.Return(value, evidence);
                        }

                        if (Write(destination, homes, type, evidence) is { } target)
                        {
                            return new SemanticStatement.Assign(target, value, evidence);
                        }
                    }
                }
                else if (knownDestination is { } rawReadDest
                    && knownSource is null
                    && rawReadDest is not PhiPointer
                    && KeyOf(type) is { } readTypeKey
                    && UnmanagedRawPointer(copy.Arguments[1], phis) is { } rawSrc)
                {
                    // ECMA-335 ldobj !!T：从非托管裸指针（如 stackalloc 缓冲区）拷贝 sizeof(T) 到 T 槽/返回槽 → Unsafe.ReadUnaligned<T>((void*)src)。
                    var readValue = MakeUnsafeReadUnaligned(rawSrc.Address, readTypeKey, type, evidence);
                    if (rawReadDest is ReturnPointer)
                    {
                        return new SemanticStatement.Return(readValue, evidence);
                    }

                    if (Write(rawReadDest, homes, type, evidence) is { } readTarget)
                    {
                        return new SemanticStatement.Assign(readTarget, readValue, evidence);
                    }
                }
                else if (knownDestination is null
                    && knownSource is { } rawWriteSrc
                    && rawWriteSrc is not ReturnPointer
                    && KeyOf(type) is { } writeTypeKey
                    && UnmanagedRawPointer(copy.Arguments[0], phis) is { } rawDest)
                {
                    // ECMA-335 stobj !!T：把 T 值拷贝到非托管裸指针（如 stackalloc 缓冲区）→ Unsafe.WriteUnaligned<T>((void*)dst, val)。
                    var writtenValue = Read(rawWriteSrc, homes, EnsurePhi(rawWriteSrc, phis, type, evidence, ref nextLocal), type, evidence);
                    if (writtenValue is not null)
                    {
                        return MakeUnsafeWriteUnaligned(rawDest.Address, writtenValue, writeTypeKey, type, evidence);
                    }
                }
            }

            if (TryCopy(statement, "memset", out var clear)
                && SemanticConstants.TryInt64(clear.Arguments[1], out var fill)
                && fill == 0
                && TryTypeOfSize(clear.Arguments[2]) is { } cleared
                && Resolve(clear.Arguments[0]) is { } zeroed
                && CompatibleSize(zeroed, cleared, homes))
            {
                var type = TokenType(cleared);
                var initial = new SemanticExpression.RuntimeIntrinsic("Default", [], type, evidence);
                if (zeroed is ReturnPointer)
                {
                    return CanReturn(type) ? new SemanticStatement.Return(initial, evidence) : statement;
                }

                if (Write(zeroed, homes, type, evidence) is { } target)
                {
                    return new SemanticStatement.Assign(target, initial, evidence);
                }
            }

            // 在栈块上就地调结构体构造（完全共享里 `new UniTask<(T1, T2)>(promise, 0)`：先 memset 清零，再对块调 .ctor）：块的局部就是 `new T(args)`。
            // 实参里的数据指针按形参换成值（见 RewriteUse 的 NewObject）。
            if (Tracing && statement is SemanticStatement.Expression { Value: SemanticExpression.Call { Method: { Name: ".ctor" } traceConstructor, Receiver: { } traceReceiver } })
            {
                var tracedPointer = Resolve(traceReceiver);
                var tracedTarget = tracedPointer is null or PhiPointer or ReturnPointer ? null : Write(tracedPointer, homes, TestedType(tracedPointer, homes), evidence);
                Console.Error.WriteLine($"[shared-values] {_method.Method.Name} 块上构造 {traceConstructor}：接收者 {tracedPointer?.GetType().Name ?? "认不出"}，写到 {(tracedTarget is null ? "-" : SharedArgumentFacts.DescribeParameter(tracedTarget.Type))}");
            }

            if (statement is SemanticStatement.Expression { Value: SemanticExpression.Call { Method: { Name: ".ctor" } constructor, Receiver: { } constructed } construct }
                && Resolve(constructed) is { } built and not (PhiPointer or ReturnPointer)
                && Write(built, homes, TestedType(built, homes), evidence) is { } builtTarget
                && KeyOf(builtTarget.Type) is { } builtType
                && _arguments.TryReceiver(construct, builtType, out var constructorParameters))
            {
                var creation = new SemanticExpression.NewObject(builtType, construct.Arguments, builtTarget.Type, construct.Evidence,
                    constructorParameters)
                    { StackArgumentsBound = construct.StackArgumentsBound };
                var builtLocal = nextLocal;
                var assignedCreation = Map(
                    new SemanticStatement.Assign(builtTarget, creation, evidence),
                    expression => RewriteUse(expression, homes, phis, ref builtLocal));
                nextLocal = builtLocal;
                return assignedCreation;
            }

            // 返回 T 的被调方把结果直接写进调用方给的 il2cppRetVal（零拷贝尾转发，如泛型闭包体 `return action(t);`）
            // 或写进本地数据指针槽。
            if (StructureReturnCall(statement) is { StructureReturn: { } written } call
                && Resolve(written) is { } result and not PhiPointer)
            {
                var returnedLocal = nextLocal;
                if (result is ReturnPointer)
                {
                    if (!CanReturn(call.Type)) return statement;
                    var returnedCall = Map(
                        new SemanticStatement.Return(call with { StructureReturn = null }, evidence),
                        expression => RewriteUse(expression, homes, phis, ref returnedLocal));
                    nextLocal = returnedLocal;
                    return returnedCall;
                }

                var destinationType = TestedType(result, homes);
                var exactMatch = KeyOf(call.Type) is { } returned && Matches(result, returned, homes);
                var instantiationMatch = !exactMatch
                    && KeyOf(call.Type) is { } openReturned
                    && KeyOf(destinationType) is { } held
                    && _storage.AcceptsInstantiation(openReturned, held);
                if ((exactMatch || instantiationMatch)
                    && Write(result, homes, exactMatch ? call.Type : destinationType, evidence) is { } resultTarget)
                {
                    // 调用本身还可能拿着别的槽（`uniTask.GetAwaiter()` 的接收者是 UniTask<T> 的那块）：照常换一遍。
                    var specializedCall = call with { StructureReturn = null, Type = resultTarget.Type };
                    var assigned = Map(
                        new SemanticStatement.Assign(resultTarget, specializedCall, evidence),
                        expression => RewriteUse(expression, homes, phis, ref returnedLocal));
                    nextLocal = returnedLocal;
                    return assigned;
                }
            }

            // il2cpp_codegen_write_instance_field_data(obj, field, src, sizeof(T))：SharedGenericFieldFolding 收成了 `obj.field = src`，
            // src 仍是 T 的数据指针（迭代器把 get_Result 的结果槽写进 `<>2__current`）。
            // 幂等性守卫：若 stored 是已折叠好的普通值局部（其定义已是 Field/Parameter，而非真正的数据指针 Slot/Element/Phi），
            // 绝不能跳过该局部把 `other.field` 跨写代换进来。
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field field, Value: var stored }
                && (SharedValueType(field.Type) ?? StoredSlotType(field.Type, stored)) is { } fieldType
                && Resolve(stored) is { } storedPointer and not ReturnPointer
                && (storedPointer is PhiPointer || KeyOf(fieldType) is { } expected && Matches(storedPointer, expected, homes))
                && !(stored is SemanticExpression.Local storedLocal && storedPointer is FieldPointer or ParameterPointer && !IsSpilledParameterSelectOrigin(storedLocal.Id))
                && Read(storedPointer, homes, EnsurePhi(storedPointer, phis, fieldType, evidence, ref nextLocal), fieldType, evidence) is { } storedValue
                && !ReferenceEquals(storedValue, stored))
            {
                // 写进的字段本身也可以在一块栈槽上（布局随 T 变的结构体局部：Mirror SyncList.AddOperation 的 `change.item = newItem`）：
                // 接收者照常换成槽的局部，否则这块整个因「还提到槽」放弃。
                var fieldLocal = nextLocal;
                var fieldTarget = TopDown(field, expression => RewriteUse(expression, homes, phis, ref fieldLocal));
                nextLocal = fieldLocal;
                return new SemanticStatement.Assign(fieldTarget, storedValue, evidence);
            }

            var phiDefinition = statement is SemanticStatement.Assign { Target: SemanticExpression.Local phiTarget }
                && phis.ContainsKey(phiTarget.Id);
            if (phiDefinition)
            {
                return statement;
            }

            var allocated = nextLocal;
            var mapped = Map(statement, expression => RewriteUse(expression, homes, phis, ref allocated));
            nextLocal = allocated;
            return mapped;
        }

        private static SemanticStatement Map(SemanticStatement statement, Func<SemanticExpression, SemanticExpression?> rewrite) =>
            statement switch
            {
                SemanticStatement.Assign assign => Rebuild(assign, rewrite),
                SemanticStatement.StoreIntrinsic store
                    when (store.KnownAddressStart ?? (store is { Name: "store.unknown", Arguments.Length: >= 2, ValueCount: 0 } ? 1 : 0)) is var values and > 0
                        && Arguments(store.Arguments, rewrite, values) is var stored && stored != store.Arguments =>
                    store with { Arguments = stored },
                SemanticStatement.Expression expression when TopDown(expression.Value, rewrite) is var value
                    && !ReferenceEquals(value, expression.Value) => expression with { Value = value },
                SemanticStatement.Return { Value: { } returned } ret when TopDown(returned, rewrite) is var value
                    && !ReferenceEquals(value, returned) => ret with { Value = value },
                SemanticStatement.ConditionalBranch branch when TopDown(branch.Condition, rewrite) is var condition
                    && !ReferenceEquals(condition, branch.Condition) => branch with { Condition = condition },
                SemanticStatement.Throw thrown when TopDown(thrown.Value, rewrite) is var value
                    && !ReferenceEquals(value, thrown.Value) => thrown with { Value = value },
                _ => statement
            };

        private static SemanticStatement Rebuild(SemanticStatement.Assign assign, Func<SemanticExpression, SemanticExpression?> rewrite)
        {
            var target = assign.Target is SemanticExpression.Local ? assign.Target : TopDown(assign.Target, rewrite);
            var value = TopDown(assign.Value, rewrite);
            return ReferenceEquals(target, assign.Target) && ReferenceEquals(value, assign.Value)
                ? assign
                : assign with { Target = target, Value = value };
        }

        /// <summary>先看整棵（装箱、按值传 T 的选择要在子表达式之前认），认不出再进子表达式。</summary>
        private static SemanticExpression TopDown(SemanticExpression expression, Func<SemanticExpression, SemanticExpression?> rewrite)
        {
            if (rewrite(expression) is { } replaced)
            {
                return replaced;
            }

            return expression switch
            {
                SemanticExpression.Binary binary when (TopDown(binary.Left, rewrite), TopDown(binary.Right, rewrite)) is var (left, right)
                    && (!ReferenceEquals(left, binary.Left) || !ReferenceEquals(right, binary.Right)) =>
                    binary with { Left = left, Right = right },
                SemanticExpression.Unary unary when TopDown(unary.Operand, rewrite) is var operand
                    && !ReferenceEquals(operand, unary.Operand) => unary with { Operand = operand },
                SemanticExpression.Field { Receiver: { } receiver } field when TopDown(receiver, rewrite) is var rebuilt
                    && !ReferenceEquals(rebuilt, receiver) => field with { Receiver = rebuilt },
                SemanticExpression.ArrayElement element => RewriteArrayElement(element, rewrite),
                SemanticExpression.Call call => RebuildCall(call, rewrite),
                SemanticExpression.RuntimeIntrinsic intrinsic when Arguments(intrinsic.Arguments, rewrite) is var arguments
                    && arguments != intrinsic.Arguments => intrinsic with { Arguments = arguments },
                SemanticExpression.NewObject allocation when Arguments(allocation.Arguments, rewrite) is var arguments
                    && arguments != allocation.Arguments => allocation with { Arguments = arguments },
                SemanticExpression.NewArray newArray => RewriteNewArray(newArray, rewrite),
                _ => expression
            };
        }

        private static SemanticExpression RewriteNewArray(SemanticExpression.NewArray newArray, Func<SemanticExpression, SemanticExpression?> rewrite)
        {
            var length = TopDown(newArray.Length, rewrite);
            var elements = newArray.Elements.IsDefaultOrEmpty ? newArray.Elements : Arguments(newArray.Elements, rewrite);
            return ReferenceEquals(length, newArray.Length) && elements == newArray.Elements
                ? newArray
                : newArray with { Length = length, Elements = elements };
        }

        private static SemanticExpression RewriteArrayElement(SemanticExpression.ArrayElement element, Func<SemanticExpression, SemanticExpression?> rewrite)
        {
            var array = TopDown(element.Array, rewrite);
            var index = TopDown(element.Index, rewrite);
            var second = element.Second is { } trailing ? TopDown(trailing, rewrite) : null;
            var extraChanged = false;
            var extras = element.ExtraIndices;
            if (!extras.IsDefaultOrEmpty)
            {
                var builder = ImmutableArray.CreateBuilder<SemanticExpression>(extras.Length);
                foreach (var item in extras)
                {
                    var mapped = TopDown(item, rewrite);
                    extraChanged |= !ReferenceEquals(mapped, item);
                    builder.Add(mapped);
                }

                if (extraChanged)
                {
                    extras = builder.MoveToImmutable();
                }
            }

            return !ReferenceEquals(array, element.Array)
                || !ReferenceEquals(index, element.Index)
                || !ReferenceEquals(second, element.Second)
                || extraChanged
                ? element with { Array = array, Index = index, Second = second, ExtraIndices = extras }
                : element;
        }

        private static SemanticExpression RebuildCall(SemanticExpression.Call call, Func<SemanticExpression, SemanticExpression?> rewrite)
        {
            var receiver = call.Receiver is { } original ? TopDown(original, rewrite) : null;
            var arguments = Arguments(call.Arguments, rewrite);
            return ReferenceEquals(receiver, call.Receiver) && arguments == call.Arguments
                ? call
                : call with { Receiver = receiver, Arguments = arguments };
        }

        private static ImmutableArray<SemanticExpression> Arguments(
            ImmutableArray<SemanticExpression> arguments,
            Func<SemanticExpression, SemanticExpression?> rewrite,
            int? valueCount = null)
        {
            ImmutableArray<SemanticExpression>.Builder? builder = null;
            for (var index = 0; index < (valueCount ?? arguments.Length); index++)
            {
                var rebuilt = TopDown(arguments[index], rewrite);
                if (!ReferenceEquals(rebuilt, arguments[index]))
                {
                    builder ??= arguments.ToBuilder();
                    builder[index] = rebuilt;
                }
            }

            return builder?.ToImmutable() ?? arguments;
        }

        private SemanticExpression? RewriteUse(
            SemanticExpression expression,
            Dictionary<int, SemanticExpression.Local> homes,
            Dictionary<int, SemanticExpression.Local> phis,
            ref int nextLocal)
        {
            switch (expression)
            {
                // Box(T, src)：装进去的是 src 指着的那个 T（C# 里传给 object 就是隐式装箱）。值类型的值要留下装箱的标记（Unary("box")，
                // 与 ValueBoxFolding 同一约定）：没有标记的结构体交给 object 形参，按两寄存器值的约定读的是它的首寄存器字（FirstRegisterWordFolding），
                // Newtonsoft DictionaryWrapper.Add(KeyValuePair) 的 `((IList)_dictionary).Add(item)` 曾被写成 `Add(item.Key)`（静默错码）。
                case SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box } box:
                {
                    if (!BoxingFacts.HasTwoOperands(box)
                        || TryToken(box.Arguments[0]) is not SemanticExpression.RuntimeIntrinsic token
                        || BoxingFacts.TypeOf(token) is not { } requested
                        || Resolve(box.Arguments[1]) is not { } boxed || boxed is ReturnPointer
                        || boxed is not PhiPointer && !Matches(boxed, requested, homes))
                        return null;
                    var type = TokenType(token);
                    var read = Read(boxed, homes, EnsurePhi(boxed, phis, type, box.Evidence, ref nextLocal), type, box.Evidence);
                    // 类型 usage 的值形一律写成引用（为了 object_new），值类型按 metadata 认。
                    var boxesValue = read?.Type switch
                    {
                        TypeConstraint.ManagedValue => true,
                        TypeConstraint.ManagedReference { Type: { } boxedKey } => (_layout as IInstanceFieldLookup)?.IsValueType(boxedKey) == true,
                        _ => false
                    };
                    return boxesValue
                        ? new SemanticExpression.Unary("box", read!, new TypeConstraint.ManagedReference(new TypeKey(_coreLib, "System", "Object"), box.Evidence), box.Evidence)
                        : read;
                }

                case SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select" } select:
                {
                    // Failed proof keeps the complete selection. Visiting just the load arm would
                    // still turn a raw address into a managed value on one of the two paths.
                    if (select.Arguments is [var condition, var yes, var no] && FgsProtocolLifter.IsPlain(select)
                        && IsValueTypeTest(condition, out var positive, out var testedToken)
                        && testedToken is not null && KeyOf(TokenType(testedToken)) is { } expected
                        && (positive ? yes : no) is { } address and (SemanticExpression.Parameter or SemanticExpression.Local)
                        && (positive ? no : yes) is SemanticExpression.RuntimeIntrinsic { Arguments: [var source] } read
                        && IsReferenceRead(read) && SemanticDefinitions.StructurallyEqual(address, source)
                        && Resolve(address) is { } passed and (ParameterPointer or SlotPointer)
                        && KeyOf(TestedType(passed, homes)) == expected
                        && (passed is not SlotPointer slot || SameToken(_slots[slot.Slot], testedToken)))
                        return Read(passed, homes, phis, TokenType(testedToken), select.Evidence);
                    return select;
                }

                // 约束调用的接收者、按 T 读出来的值（含对具体泛型值类型槽如 Dictionary<T,T1>.Enumerator 的整颗解引用、
                // 溢出到栈上的 FGS 形参/字段指针、以及开放泛型数组 T[] 元素的无位移受约束接收者读）：数据指针上那一读就是值本身。
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments.Length: 1 } load
                    when WholeRead(load, homes) is { } loaded
                        && (SharedValueType(load.Type)
                            ?? (loaded is SlotPointer loadedSlot
                                && load.Type is TypeConstraint.ManagedValue { Type: var loadKey }
                                && KeyOf(TokenType(_slots[loadedSlot.Slot])) is { } slotKey
                                && TypeKey.SameDefinition(loadKey, slotKey)
                                    ? load.Type
                                    : null)
                            ?? (loaded is ElementPointer loadedElement
                                && load.Type is TypeConstraint.Unknown
                                    ? SharedValueType(loadedElement.Element)
                                    : null)
                            ?? (loaded is ParameterPointer loadedParam
                                && load.Type is TypeConstraint.Unknown
                                    ? SharedValueType(loadedParam.Parameter.Type)
                                    : null)
                            ?? (loaded is FieldPointer loadedField
                                && load.Type is TypeConstraint.Unknown
                                    ? SharedValueType(loadedField.Field.Type)
                                    : null)) is { } loadedType:
                    return Read(loaded, homes, EnsurePhi(loaded, phis, loadedType, load.Evidence, ref nextLocal), loadedType, load.Evidence);

                // would_box_to_non_null(T, src)（ValueBoxFolding 按引用类型收成 `*(void**)src == 0`）：问的是 src 指着的那个 T 是不是 null——
                // 引用类型看引用、可空值类型看 HasValue、别的值类型恒不为 null，C# 里都是 `t != null`。
                case SemanticExpression.Binary { Operator: "==" or "!=" } compare
                    when (IsNull(compare.Right) ? compare.Left : IsNull(compare.Left) ? compare.Right : null) is { } probed
                        && (probed is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments.Length: 1 } probe
                                ? WholeRead(probe, homes)
                                : Resolve(probed) as SlotPointer) is { } tested and not (ReturnPointer or PhiPointer)
                        && Read(tested, homes, phis, TestedType(tested, homes), compare.Evidence) is { } value:
                    return compare with
                    {
                        Left = value,
                        Right = new SemanticExpression.Constant(null, value.Type, compare.Evidence)
                    };

                // 经数据指针（栈槽、值类型字段或泛型数组元素）读写结构体的字段：统一还原到对应值宿主上。
                case SemanticExpression.Field { Receiver: SemanticExpression.Local receiver } field
                    when Resolve(receiver) is { } fieldOwnerPointer:
                {
                    if (fieldOwnerPointer is SlotPointer owner
                        && homes.TryGetValue(owner.Slot, out _)
                        && KeyOf(TokenType(_slots[owner.Slot])) is { } ownerType
                        && TypeKey.SameDefinition(field.Key.DeclaringType, ownerType))
                    {
                        return OnHome(field, homes);
                    }

                    if (fieldOwnerPointer is FieldPointer nestedField
                        && KeyOf(nestedField.Field.Type) is { } nestedOwnerType
                        && TypeKey.SameDefinition(field.Key.DeclaringType, nestedOwnerType))
                    {
                        return OnHome(field with { Receiver = nestedField.Field }, homes);
                    }

                    if (fieldOwnerPointer is ElementPointer elementOwner
                        && KeyOf(elementOwner.Element) is { } elementOwnerType
                        && TypeKey.SameDefinition(field.Key.DeclaringType, elementOwnerType))
                    {
                        return OnHome(
                            field with
                            {
                                Receiver = elementOwner.ToArrayElement(elementOwner.Element, receiver.Evidence)
                            },
                            homes);
                    }

                    return null;
                }

                // 值类型实例方法接收者与调用实参统一改写：
                // 1) 值类型实例方法（含受约束泛型 T 继承自 System.Object / System.ValueType / System.Enum）
                //    的接收者是装着那个值的一块（栈槽、字段指针或泛型数组元素指针）时统一换为宿主表达式；
                // 2) 交给 ref / out T、按值 T / 布局随 T 变结构体或开放 T 形参的数据指针按形参协议换为变量或槽值；
                // 3) 只要改写了接收者或任一实参，仍必须对未直接替换的接收者及其余实参递归调用 TopDown。
                case SemanticExpression.Call call:
                {
                    SemanticExpression? rewrittenReceiver = null;
                    var parameters = _arguments.Parameters(call);
                    if (call.Receiver is SemanticExpression.Local receiver
                        && call.Method is { } method
                        && Resolve(receiver) is SlotPointer target
                        && homes.TryGetValue(target.Slot, out var receiverHome))
                    {
                        if (KeyOf(receiverHome.Type) is { } receiverType
                            && TypeKey.SameDefinition(method.DeclaringType, receiverType))
                        {
                            if (!_arguments.TryReceiver(call, receiverType, out parameters)) return null;
                            rewrittenReceiver = receiverHome;
                        }
                        else if (method.DeclaringType is { Namespace: "System", Name: "Object" or "ValueType" or "Enum" }
                            || KeyOf(receiverHome.Type) is { } concrete
                                && (_layout as IInstanceFieldLookup)?.IsAssignableTo(concrete, method.DeclaringType) == true)
                            rewrittenReceiver = receiverHome;
                    }
                    else if (call.Receiver is { } fieldReceiver
                        && call.Method is { } fieldMethod
                        && Resolve(fieldReceiver) is FieldPointer fpTarget
                        && KeyOf(fpTarget.Field.Type) is { } fpType)
                    {
                        if (TypeKey.SameDefinition(fieldMethod.DeclaringType, fpType))
                        {
                            if (!_arguments.TryReceiver(call, fpType, out parameters)) return null;
                            rewrittenReceiver = OnHome(fpTarget.Field, homes);
                        }
                        else if (fieldMethod.DeclaringType is { Namespace: "System", Name: "Object" or "ValueType" or "Enum" }
                            || (_layout as IInstanceFieldLookup)?.IsAssignableTo(fpType, fieldMethod.DeclaringType) == true)
                        {
                            rewrittenReceiver = OnHome(fpTarget.Field, homes);
                        }
                    }
                    else if (call.Receiver is { } rawReceiver
                        && call.Method is { } constrainedMethod
                        && Resolve(rawReceiver) is ElementPointer elem)
                    {
                        if (KeyOf(elem.Element) is { } elemType
                            && TypeKey.SameDefinition(constrainedMethod.DeclaringType, elemType))
                        {
                            if (!_arguments.TryReceiver(call, elemType, out parameters)) return null;
                            rewrittenReceiver = new SemanticExpression.ArrayElement(
                                elem.Array,
                                elem.Index,
                                elem.Element,
                                rawReceiver.Evidence);
                        }
                        else if (constrainedMethod.DeclaringType is { Namespace: "System", Name: "Object" or "ValueType" or "Enum" }
                            || SharedValueType(elem.Element) is not null
                            || KeyOf(elem.Element) is { } elemConcrete
                                && (_layout as IInstanceFieldLookup)?.IsAssignableTo(elemConcrete, constrainedMethod.DeclaringType) == true)
                        {
                            rewrittenReceiver = new SemanticExpression.ArrayElement(
                                elem.Array,
                                elem.Index,
                                elem.Element,
                                rawReceiver.Evidence);
                        }
                    }

                    var mapped = MapArguments(call.Arguments, parameters, call.Evidence, homes, phis, ref nextLocal, rewrittenReceiver is not null);
                    if (mapped == call.Arguments && rewrittenReceiver is null) return null;
                    if (rewrittenReceiver is null && call.Receiver is { } original)
                    {
                        var next = nextLocal;
                        rewrittenReceiver = TopDown(original, child => RewriteUse(child, homes, phis, ref next));
                        nextLocal = next;
                    }
                    return call with { Receiver = rewrittenReceiver, Arguments = mapped,
                        ParameterTypes = parameters.IsDefaultOrEmpty ? call.ParameterTypes : parameters };
                }
                case SemanticExpression.NewObject created:
                {
                    var parameters = _arguments.Parameters(created);
                    var mapped = MapArguments(created.Arguments, parameters, created.Evidence, homes, phis, ref nextLocal);
                    return mapped == created.Arguments ? null : created with { Arguments = mapped, ParameterTypes = parameters };
                }
                default:
                    return null;
            }
        }

        private ImmutableArray<SemanticExpression> MapArguments(
            ImmutableArray<SemanticExpression> arguments, ImmutableArray<TypeConstraint> parameters,
            EvidenceSet evidence, Dictionary<int, SemanticExpression.Local> homes,
            Dictionary<int, SemanticExpression.Local> phis, ref int nextLocal, bool receiverChanged = false)
        {
            if (arguments.IsDefaultOrEmpty) return arguments;
            ImmutableArray<SemanticExpression>.Builder? result = null;
            for (int i = 0; i < arguments.Length && !parameters.IsDefaultOrEmpty && i < parameters.Length; ++i)
            {
                if (BindArgument(arguments[i], parameters[i], evidence, homes, phis) is not { } value
                    || ReferenceEquals(value, arguments[i])) continue;
                result ??= arguments.ToBuilder();
                result[i] = value;
            }
            // Without direct replacements TopDown will visit children in the caller.
            if (result is null && !receiverChanged) return arguments;
            result ??= arguments.ToBuilder();
            var next = nextLocal;
            for (int i = 0; i < arguments.Length; ++i)
                if (ReferenceEquals(result[i], arguments[i]))
                    result[i] = TopDown(arguments[i], child => RewriteUse(child, homes, phis, ref next));
            nextLocal = next;
            return result.ToImmutable();
        }

        private SemanticExpression? BindArgument(SemanticExpression argument, TypeConstraint parameter,
            EvidenceSet evidence, Dictionary<int, SemanticExpression.Local> homes,
            Dictionary<int, SemanticExpression.Local> phis)
        {
            var requested = parameter switch
            {
                TypeConstraint.ManagedByRef byRef => byRef.Type,
                TypeConstraint.ManagedValue value when argument.Type is not TypeConstraint.ManagedValue
                    && (SharedValueType(value) is not null || DependsOnShared(value, _layout, _method.Method.DeclaringType)) => value.Type,
                TypeConstraint.ManagedReference open when SharedValueType(open) is not null => open.Type,
                _ => null
            };
            if (requested is not { } key || Resolve(argument) is not { } address
                || address is ReturnPointer or PhiPointer
                || parameter is TypeConstraint.ManagedReference && address is not SlotPointer
                || !Matches(address, key, homes)) return null;
            var actual = TestedType(address, homes);
            return parameter is TypeConstraint.ManagedByRef
                ? Write(address, homes, actual, evidence) : Read(address, homes, phis, actual, evidence);
        }

        // Replacing a read by a managed value must preserve both the memory
        // operation and the identity of the slot. T and TM may share one ABI.
        private Pointer? WholeRead(SemanticExpression.RuntimeIntrinsic read, Dictionary<int, SemanticExpression.Local> homes)
        {
            if (!FgsProtocolLifter.IsPlain(read) || read.MarksReference
                || read.AccessWidth != 0 && read.AccessWidth != _abi.PointerSize
                || Resolve(read.Arguments[0]) is not { } pointer || pointer is ReturnPointer)
                return null;
            if (read.Type is TypeConstraint.Unknown || read.Type is TypeConstraint.Integer integer
                && integer.Width == _abi.PointerSize * 8)
                return pointer;
            if (KeyOf(read.Type) is not { } requested) return null;
            // Joined addresses are checked one incoming edge at a time in Plan.
            if (pointer is PhiPointer) return pointer;
            return Matches(pointer, requested, homes) ? pointer : null;
        }

        private bool Matches(Pointer pointer, TypeKey requested, Dictionary<int, SemanticExpression.Local> homes) =>
            KeyOf(TestedType(pointer, homes)) is { } held && _storage.Same(held, requested);

        private bool CompatibleSize(Pointer? pointer, SemanticExpression token, Dictionary<int, SemanticExpression.Local> homes) =>
            pointer switch
            {
                SlotPointer slot => SameToken(_slots[slot.Slot], token),
                ElementPointer element => SameElement(element.Element, TokenType(token)),
                ParameterPointer or FieldPointer or ValuePointer or MaterializedSourcePointer =>
                    KeyOf(TokenType(token)) is { } requested && Matches(pointer, requested, homes),
                // Joined addresses are checked per definition, hidden returns at their exit.
                _ => true
            };

        private TypeConstraint TestedType(Pointer pointer, Dictionary<int, SemanticExpression.Local> homes) =>
            pointer switch
            {
                SlotPointer slot when homes.TryGetValue(slot.Slot, out var home) => home.Type,
                ParameterPointer parameter => parameter.Parameter.Type,
                FieldPointer field => OnHome(field.Field, homes).Type,
                ElementPointer element => element.Element,
                ValuePointer value => value.Variable.Type,
                MaterializedSourcePointer materialized => materialized.Expression.Type,
                _ => new TypeConstraint.Unknown(EvidenceSet.Empty)
            };

        private SemanticExpression.Local? EnsurePhi(
            Pointer pointer,
            Dictionary<int, SemanticExpression.Local> phis,
            TypeConstraint type,
            EvidenceSet evidence,
            ref int nextLocal)
        {
            if (pointer is not PhiPointer phi)
            {
                return null;
            }

            if (!phis.TryGetValue(phi.Local, out var home))
            {
                home = new SemanticExpression.Local(nextLocal++, null, type, evidence);
                phis[phi.Local] = home;
            }

            return home;
        }

        private SemanticExpression? Read(
            Pointer pointer,
            Dictionary<int, SemanticExpression.Local> homes,
            SemanticExpression.Local? phiHome,
            TypeConstraint type,
            EvidenceSet evidence) =>
            pointer switch
            {
                SlotPointer slot => homes.TryGetValue(slot.Slot, out var home) ? home : null,
                ParameterPointer parameter => parameter.Parameter,
                ElementPointer element => new SemanticExpression.ArrayElement(element.Array, element.Index, type, evidence),
                FieldPointer field => OnHome(field.Field, homes),
                UnboxedPointer unboxed => new SemanticExpression.Unary("cast", unboxed.Boxed, type, evidence),
                PhiPointer when phiHome is not null && KeyOf(phiHome.Type) is { } held
                    && KeyOf(type) is { } requested && _storage.Same(held, requested) => phiHome,
                ValuePointer value => value.Variable,
                MaterializedSourcePointer materialized => TopDown(materialized.Expression, child =>
                {
                    var dummy = _firstLocal;
                    return RewriteUse(child, homes, [], ref dummy);
                }),
                _ => null
            };

        private SemanticExpression? Read(
            Pointer pointer,
            Dictionary<int, SemanticExpression.Local> homes,
            Dictionary<int, SemanticExpression.Local> phis,
            TypeConstraint type,
            EvidenceSet evidence) =>
            Read(pointer, homes, pointer is PhiPointer phi && phis.TryGetValue(phi.Local, out var home) ? home : null, type, evidence);

        private SemanticExpression? Write(
            Pointer pointer,
            Dictionary<int, SemanticExpression.Local> homes,
            TypeConstraint type,
            EvidenceSet evidence) =>
            pointer switch
            {
                SlotPointer slot => homes.TryGetValue(slot.Slot, out var home) ? home : null,
                ParameterPointer parameter => parameter.Parameter,
                ElementPointer element => new SemanticExpression.ArrayElement(element.Array, element.Index, type, evidence),
                FieldPointer field => OnHome(field.Field, homes),
                ValuePointer value => value.Variable,
                _ => null
            };

        /// <summary>
        /// 装着 T 的结构体放在栈槽里时，它的字段是经槽的数据指针读写的（<c>块.Item1</c>：元组形参整颗拷进一块，再按运行期位移取 ItemN）。
        /// 槽开了局部，字段就落在那个局部上。
        /// </summary>
        private SemanticExpression.Field OnHome(SemanticExpression.Field field, Dictionary<int, SemanticExpression.Local> homes)
        {
            if (field.Receiver is SemanticExpression.Local receiver && Resolve(receiver) is SlotPointer slot
                && homes.TryGetValue(slot.Slot, out var home))
                field = field with { Receiver = home };
            return InstanceFieldFacts.Bind(field, _layout as IInstanceFieldLookup, _method.Method.DeclaringType);
        }

        /// <summary>
        /// 值类型字段（布局随 T 变的 <c>UniTask&lt;T&gt;.Awaiter</c>）上写进来的是一块同类型栈槽的数据指针：存的是槽里的值
        /// （<c>this.awaiter = awaiter</c>；以前留成指针，再被字段折叠拆成 <c>this.awaiter.source = (IUniTaskSource)指针</c>）。
        /// </summary>
        private TypeConstraint? StoredSlotType(TypeConstraint fieldType, SemanticExpression stored) =>
            fieldType is TypeConstraint.ManagedValue { Type: var held }
            && Resolve(stored) is SlotPointer slot
            && KeyOf(TokenType(_slots[slot.Slot])) is { } slotType
            && TypeKey.SameDefinition(held, slotType)
                ? fieldType
                : null;

        private static Pointer? ValueStorage(SemanticExpression expression, TypeConstraint copied) =>
            expression is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var held } } local
            && KeyOf(copied) is { } type
            && TypeKey.SameDefinition(held, type)
                ? new ValuePointer(local)
                : null;

        private Pointer? MaterializedSource(SemanticExpression expression, TypeConstraint copied)
        {
            if (PointerRepresentation(expression.Type)
                || KeyOf(expression.Type) is not { } held
                || KeyOf(copied) is not { } expected
                || !_storage.Same(held, expected))
            {
                return null;
            }

            return expression switch
            {
                SemanticExpression.Call { Method: not null } => new MaterializedSourcePointer(expression),
                SemanticExpression.Field => new MaterializedSourcePointer(expression),
                SemanticExpression.ArrayElement => new MaterializedSourcePointer(expression),
                SemanticExpression.Local local when !_slots.ContainsKey(local.Id) && !_allocations.Contains(local.Id) =>
                    new MaterializedSourcePointer(expression),
                _ => null
            };
        }

        private static TypeKey? KeyOf(TypeConstraint type) =>
            type switch
            {
                TypeConstraint.ManagedValue { Type: var key } => key,
                TypeConstraint.ManagedReference { Type: var key } => key,
                _ => null
            };

        private readonly Dictionary<(int Id, bool PointerType), Pointer?> _pointers = [];

        private static bool PointerRepresentation(TypeConstraint type) =>
            type is TypeConstraint.NativePointer or TypeConstraint.ManagedByRef
                or TypeConstraint.Integer { Width: 64 } or TypeConstraint.Unknown;

        // Postorder over the local dependency graph. A cycle cannot justify a pointer on its own.
        private Pointer? Resolve(SemanticExpression expression)
        {
            if (expression is not SemanticExpression.Local root) return Leaf(expression);
            static (int, bool) Key(SemanticExpression.Local local) => (local.Id, PointerRepresentation(local.Type));
            if (_pointers.TryGetValue(Key(root), out var known)) return known;
            var pending = new Stack<(SemanticExpression.Local Node, bool Finish)>();
            var active = new HashSet<int>();
            pending.Push((root, false));
            while (pending.TryPop(out var work))
            {
                var local = work.Node;
                var id = local.Id;
                var key = Key(local);
                if (_pointers.ContainsKey(key)) continue;
                if (_slots.ContainsKey(id))
                {
                    _pointers[key] = !_excluded.Contains(id) && PointerRepresentation(local.Type)
                        ? new SlotPointer(id) : null;
                    continue;
                }
                var single = _definitions.TryGetValue(id, out var definition);
                var writes = _writes.GetValueOrDefault(id);
                if (!single && (_excluded.Contains(id) || writes is not { Count: >= 2 }))
                {
                    _pointers[key] = null;
                    continue;
                }
                if (!work.Finish)
                {
                    if (!active.Add(id)) continue;
                    pending.Push((local, true));
                    if (single) Enqueue(definition!);
                    else foreach (var write in writes!) Enqueue(write.Value);
                    continue;
                }
                active.Remove(id);
                _pointers[key] = single ? Read(definition!) : Join(local);
            }
            return _pointers[Key(root)];

            void Enqueue(SemanticExpression e)
            {
                if (e is SemanticExpression.Local child && !_pointers.ContainsKey(Key(child)))
                    pending.Push((child, false));
                else if (e is SemanticExpression.RuntimeIntrinsic ub
                    && RuntimeOperandFacts.TryBufferedUnbox(ub, out _, out _, out var ubScratch, _definitions)
                    && !_pointers.ContainsKey(Key(ubScratch)))
                    pending.Push((ubScratch, false));
            }

            Pointer? Read(SemanticExpression e) => e is SemanticExpression.Local child
                ? _pointers.GetValueOrDefault(Key(child)) : Leaf(e);

            Pointer? Join(SemanticExpression.Local target)
            {
                bool genuine = PointerRepresentation(target.Type);
                foreach (var (block, index, value) in _writes[target.Id])
                {
                    var arm = Read(value) ?? FieldAddress(value, (block, index));
                    if (arm is ReturnPointer) return null;
                    if (arm is null or PhiPointer)
                    {
                        if (Unboxed(value) is null) return null;
                        genuine = true;
                    }
                    else genuine |= arm is SlotPointer or ElementPointer || PointerRepresentation(value.Type);
                }
                // A join of already materialized managed values must stay a value.
                return genuine ? new PhiPointer(target.Id) : null;
            }
        }

        private Func<SemanticExpression, SemanticExpression.Field?>? _joinedField;
        private ReachingDefinitions? _fieldDefinitions;

        private Pointer? FieldAddress(SemanticExpression expression, (int Block, int Index) use)
        {
            if (_layout is not IInstanceFieldLookup lookup) return null;
            var source = SemanticDefinitions.Deref(expression, _definitions);
            if (source is not SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" or "call.indirect" }) return null;
            // 单赋值并不能证明定义覆盖每条入边。每次沿别名链回溯时，在该次赋值处验证上一条定义。
            while (expression is SemanticExpression.Local alias)
            {
                if (!_writes.TryGetValue(alias.Id, out var writes) || writes.Count != 1
                    || !(_fieldDefinitions ??= new(_method)).TryResolve(alias.Id, use, out expression)
                    || !ReferenceEquals(writes[0].Value, expression)) return null;
                use = (writes[0].Block, writes[0].Index);
            }
            if (!ReferenceEquals(expression, source)) return null;
            _joinedField ??= UnifiedTypeConstraintSolver.JoinedFieldAddress(_method, lookup, _layout, _abi.PointerSize);
            return _joinedField(source) is { } field ? Leaf(field) : null;
        }

        private Pointer? Leaf(SemanticExpression expression)
        {
            switch (expression)
            {
                case SemanticExpression.RuntimeIntrinsic { Name: "runtime.shared_return" }:
                    return new ReturnPointer();

                case SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select" } select
                    when TrySpilledParameterPointer(select) is { } spilledParam:
                    return spilledParam;

                // 完全共享体里装 T 的形参只是数据指针（按值、按引用都一样）。本类的形参按定义视图写成了光秃的 T（OwnClassView），
                // 不再带 struct 占位名，也要认：AsyncUniTask<TStateMachine>.SetStateMachine 的 `memcpy(块, stateMachine, sizeof(T))` 以前认不出源，整块放弃。
                // 只认未受引用约束的光秃类型形参：名字里带着占位的泛型类（`this: OrderedDictionary<__Il2CppFullySharedGenericType, …>`）
                // 与带类约束 / `where T : class` 的形参（混合共享里的 `TObservable`）恒为对象引用，不是数据指针。
                case SemanticExpression.Parameter parameter
                    when IsStructMarker(parameter.Type)
                        || DependsOnShared(parameter.Type, _layout, _method.Method.DeclaringType)
                        || KeyOf(parameter.Type) is { } parameterKey && _storage.Slot(parameterKey) is not null:
                    return new ParameterPointer(parameter);

                case SemanticExpression.Field field:
                    var bound = InstanceFieldFacts.Bind(field, _layout as IInstanceFieldLookup, _method.Method.DeclaringType);
                    return SharedValueType(bound.Type) is not null || DependsOnShared(bound.Type, _layout, _method.Method.DeclaringType)
                        ? new FieldPointer(bound) : null;

                default:
                    return TryElement(expression);
            }
        }

        private readonly Dictionary<(long Offset, int ParamIndex), bool> _immutableParamSpills = [];

        private ParameterPointer? TrySpilledParameterPointer(SemanticExpression.RuntimeIntrinsic select)
        {
            if (select.Arguments is not [var condition, var yes, var no]
                || !FgsProtocolLifter.IsPlain(select)
                || !IsValueTypeTest(condition, out var positive, out var testedToken)
                || testedToken is null
                || Peel(positive ? yes : no, _definitions) is not SemanticExpression.Parameter param
                || _frame.Value.MutableParameter(param.Index)
                || KeyOf(param.Type) is not { } paramKey
                || KeyOf(TokenType(testedToken)) is not { } tokenKey
                || !_storage.Same(paramKey, tokenKey))
            {
                return null;
            }

            var refArm = positive ? no : yes;
            if (_frame.Value.Form(refArm) is not { IsFrame: true, Constant: < 0 and var slotOffset }
                || SemanticExpressionWalk.Evaluated(select).Any(n =>
                    n is SemanticExpression.Call or SemanticExpression.Field or SemanticExpression.ArrayElement
                    || EvaluationEffects.IsObservable(n)))
            {
                return null;
            }

            return IsImmutablePrologueParameterSpillSlot(slotOffset, param.Index)
                ? new ParameterPointer(param)
                : null;
        }

        private bool IsSpilledParameterSelectOrigin(int localId)
        {
            var visited = new HashSet<int>();
            var curId = localId;
            while (visited.Add(curId) && _definitions.TryGetValue(curId, out var def))
            {
                if (def is SemanticExpression.Local nextLoc)
                {
                    curId = nextLoc.Id;
                    continue;
                }

                return def is SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select" } sel
                    && TrySpilledParameterPointer(sel) is not null;
            }

            return false;
        }

        private int PruneDeadSpilledParameterSelects(Dictionary<int, SemanticBlock> rewritten)
        {
            var removed = 0;
            for (var pass = 0; pass < 3; pass++)
            {
                var readIds = new HashSet<int>();
                foreach (var blk in _method.Blocks)
                {
                    var stmts = rewritten.TryGetValue(blk.Id, out var changedBlk) ? changedBlk.Statements : blk.Statements;
                    foreach (var stmt in stmts)
                    {
                        var walked = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                            ? SemanticExpressionWalk.All(assign.Value)
                            : SemanticExpressionWalk.All(stmt);
                        foreach (var loc in walked.OfType<SemanticExpression.Local>())
                        {
                            readIds.Add(loc.Id);
                        }
                    }
                }

                var passRemoved = 0;
                foreach (var blk in _method.Blocks)
                {
                    var stmts = rewritten.TryGetValue(blk.Id, out var changedBlk) ? changedBlk.Statements : blk.Statements;
                    var builder = ImmutableArray.CreateBuilder<SemanticStatement>(stmts.Length);
                    var blkChanged = false;
                    foreach (var stmt in stmts)
                    {
                        if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                            && !readIds.Contains(target.Id)
                            && IsSpilledParameterSelectOrigin(target.Id))
                        {
                            blkChanged = true;
                            passRemoved++;
                            continue;
                        }

                        builder.Add(stmt);
                    }

                    if (blkChanged)
                    {
                        rewritten[blk.Id] = (changedBlk ?? blk) with { Statements = builder.ToImmutable() };
                    }
                }

                if (passRemoved == 0)
                {
                    break;
                }

                removed += passRemoved;
            }

            return removed;
        }

        private bool IsImmutablePrologueParameterSpillSlot(long slotOffset, int paramIndex)
        {
            if (_immutableParamSpills.TryGetValue((slotOffset, paramIndex), out var cached))
            {
                return cached;
            }

            var proven = ComputeImmutablePrologueParameterSpillSlot(slotOffset, paramIndex);
            _immutableParamSpills[(slotOffset, paramIndex)] = proven;
            return proven;
        }

        private bool ComputeImmutablePrologueParameterSpillSlot(long slotOffset, int paramIndex)
        {
            var facts = _frame.Value;
            if (facts.Cfg.HasUnresolvedIndirectBranch || slotOffset > long.MaxValue - _abi.PointerSize)
            {
                return false;
            }

            var alignment = TargetAbiSpec.From(_method.Abi).StackAlignmentBytes;
            var matchingEntryStores = 0;

            foreach (var block in _method.Blocks)
            {
                if (!facts.Reachable(block.Id))
                {
                    continue;
                }

                var sawBlockingEffectInEntry = false;
                foreach (var statement in block.Statements)
                {
                    if (statement is SemanticStatement.StoreIntrinsic store)
                    {
                        if (store.Name is not ("store.unknown" or "store.compound"))
                        {
                            if (store.Arguments.Any(facts.MayReferToFixedFrame))
                            {
                                return false;
                            }
                        }
                        else
                        {
                            var count = store.KnownAddressStart ?? (store.Name == "store.unknown" ? 1 : FrameByteIntervals.ValueOperandCount(store));
                            if (count < 1 || count >= store.Arguments.Length)
                            {
                                return false;
                            }

                            if (store.Arguments.Take(count).Any(v => MayTouchFixedSlot(v, facts, slotOffset, alignment, requireAddress: true)))
                            {
                                return false;
                            }

                            var width = FrameByteIntervals.ConservativeStoreWidth(store, pointerSize: _abi.PointerSize);
                            if (facts.TryInterval(store.Arguments, count, width, out var range))
                            {
                                if (range.Overlaps(slotOffset, slotOffset + _abi.PointerSize))
                                {
                                    var laneOffset = slotOffset - range.Start;
                                    if (block.Id != _method.EntryBlockId
                                        || sawBlockingEffectInEntry
                                        || store is not { Name: "store.unknown" or "store.compound", ZeroFrom: 0 }
                                        || width != count * _abi.PointerSize
                                        || laneOffset < 0
                                        || laneOffset % _abi.PointerSize != 0
                                        || laneOffset / _abi.PointerSize is var laneIndex && (laneIndex < 0 || laneIndex >= count)
                                        || Peel(store.Arguments[(int)laneIndex], _definitions) is not SemanticExpression.Parameter saved
                                        || saved.Index != paramIndex)
                                    {
                                        return false;
                                    }

                                    matchingEntryStores++;
                                    if (matchingEntryStores > 1)
                                    {
                                        return false;
                                    }
                                }
                            }
                            else if (facts.TryNestedStore(store, out var nestedTop))
                            {
                                if (slotOffset < nestedTop)
                                {
                                    return false;
                                }
                            }
                            else if (store.Arguments.Skip(count).Any(facts.MayReferToFixedFrame))
                            {
                                return false;
                            }
                        }
                    }

                    if (statement is SemanticStatement.Throw && block.Id == _method.EntryBlockId)
                    {
                        sawBlockingEffectInEntry = true;
                    }

                    foreach (var node in SemanticExpressionWalk.Evaluated(statement))
                    {
                        if (FrameByteIntervals.CallMayUseOutgoingStackArea(node))
                        {
                            return false;
                        }

                        if (node is SemanticExpression.Lambda lam
                            && SemanticExpressionWalk.All(lam).Any(facts.MayReferToFixedFrame))
                        {
                            return false;
                        }

                        if (FrameSlotFacts.TryRawBlockTransfer(node, out var destination, out var transferSource, out _, out var transferIsCopy))
                        {
                            if (facts.MayReferToFrame(destination))
                            {
                                if (!(TryDynamicSlot(facts, destination, _sizeOffset, alignment, out _, out var dynTop)
                                      || facts.DynamicAddressRegionTop(destination) is { } regionTop && (dynTop = regionTop) == regionTop)
                                    || slotOffset < dynTop)
                                {
                                    return false;
                                }
                            }

                            if (transferIsCopy
                                && MayTouchFixedSlot(transferSource, facts, slotOffset, alignment, requireAddress: true)
                                && !IsSelectForSlot(transferSource, slotOffset, paramIndex))
                            {
                                return false;
                            }

                            if (block.Id == _method.EntryBlockId)
                            {
                                sawBlockingEffectInEntry = true;
                            }

                            continue;
                        }

                        if (node is SemanticExpression.RuntimeIntrinsic ubEval
                            && RuntimeOperandFacts.TryBufferedUnbox(ubEval, out var ubEvalObj, out var ubEvalType, out var ubEvalScratch, _definitions))
                        {
                            if (MayTouchFixedSlot(ubEvalObj, facts, slotOffset, alignment)
                                || MayTouchFixedSlot(ubEvalType, facts, slotOffset, alignment))
                            {
                                return false;
                            }

                            if (facts.MayReferToFrame(ubEvalScratch))
                            {
                                if (!(TryDynamicSlot(facts, ubEvalScratch, _sizeOffset, alignment, out _, out var dynTop)
                                      || facts.DynamicAddressRegionTop(ubEvalScratch) is { } regionTop && (dynTop = regionTop) == regionTop)
                                    || slotOffset < dynTop)
                                {
                                    return false;
                                }
                            }

                            if (block.Id == _method.EntryBlockId)
                            {
                                sawBlockingEffectInEntry = true;
                            }

                            continue;
                        }

                        if (node is SemanticExpression.Call call)
                        {
                            if (StackArgumentBinding.HasPendingStackArguments(call))
                            {
                                return false;
                            }

                            if (call.StructureReturn is { } sret && MayTouchFixedSlot(sret, facts, slotOffset, alignment, requireAddress: true))
                            {
                                return false;
                            }

                            for (var i = 0; i < call.Arguments.Length; i++)
                            {
                                var arg = call.Arguments[i];
                                if (!MayTouchFixedSlot(arg, facts, slotOffset, alignment))
                                {
                                    continue;
                                }

                                var isByRefOrPtr = call.ParameterTypes.IsDefaultOrEmpty
                                    || i >= call.ParameterTypes.Length
                                    || call.ParameterTypes[i] is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer;
                                if (isByRefOrPtr || !IsSelectForSlot(arg, slotOffset, paramIndex))
                                {
                                    return false;
                                }
                            }

                            if (block.Id == _method.EntryBlockId)
                            {
                                sawBlockingEffectInEntry = true;
                            }

                            continue;
                        }

                        if (node is SemanticExpression.NewObject created)
                        {
                            for (var i = 0; i < created.Arguments.Length; i++)
                            {
                                var arg = created.Arguments[i];
                                if (!MayTouchFixedSlot(arg, facts, slotOffset, alignment))
                                {
                                    continue;
                                }

                                var isByRefOrPtr = created.ParameterTypes.IsDefaultOrEmpty
                                    || i >= created.ParameterTypes.Length
                                    || created.ParameterTypes[i] is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer;
                                if (isByRefOrPtr || !IsSelectForSlot(arg, slotOffset, paramIndex))
                                {
                                    return false;
                                }
                            }

                            if (block.Id == _method.EntryBlockId)
                            {
                                sawBlockingEffectInEntry = true;
                            }

                            continue;
                        }

                        if (block.Id == _method.EntryBlockId
                            && node is not SemanticExpression.RuntimeIntrinsic { Name: WritebackFolding.StoreWriteback }
                            && (EvaluationEffects.WritesMemory(node)
                                || node is SemanticExpression.RuntimeIntrinsic { CallsResolvedMethod: true }))
                        {
                            sawBlockingEffectInEntry = true;
                        }
                    }
                }
            }

            return matchingEntryStores == 1;
        }

        private bool MayTouchFixedSlot(SemanticExpression expr, FrameSlotFacts facts, long slotOffset, int alignment, bool requireAddress = false)
        {
            expr = FrameSlotFacts.UnwrapPointerCast(expr);
            if (!facts.MayReferToFixedFrame(expr))
            {
                return false;
            }

            var peeled = Peel(expr, _definitions);
            if (peeled is SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select", Arguments: [_, var whenTrue, var whenFalse] } selectIntr
                && FgsProtocolLifter.IsPlain(selectIntr))
            {
                return MayTouchFixedSlot(whenTrue, facts, slotOffset, alignment, requireAddress)
                    || MayTouchFixedSlot(whenFalse, facts, slotOffset, alignment, requireAddress);
            }

            if (facts.Form(expr) is { IsFrame: true, Constant: var c })
            {
                return c < slotOffset + _abi.PointerSize && c + _abi.PointerSize > slotOffset;
            }

            if (TryDynamicSlot(facts, expr, _sizeOffset, alignment, out _, out var dynTop))
            {
                return slotOffset < dynTop;
            }

            var regionTop = requireAddress ? facts.DynamicAddressRegionTop(expr) : facts.DynamicRegionTop(expr);
            if (regionTop is { } rTop)
            {
                return slotOffset < rTop;
            }

            return true;
        }
        }
    }
}
