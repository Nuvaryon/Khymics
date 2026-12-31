using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal sealed record FragmentAccessFacts(
    IReadOnlyDictionary<int, SemanticExpression> Definitions,
    IReadOnlyDictionary<int, ArrayByteCursor> Cursors,
    IReadOnlySet<int> Read);

/// <summary>
/// 统一四域联立求解器之【一等符号访问路径、欧几里得归纳游标与字节精确未知访存求解器（<c>JointAccessPathSolver</c>）】：
/// 完全基于 Domain 1（<see cref="SymbolicAddressLattice"/>）与 Domain 2（<see cref="FrameAndByteIntervalLattice"/>、<see cref="BitSliceAlgebra"/>）、
/// <see cref="UnifiedMemoryFacts"/> 以及保留的元数据布局解析器（<see cref="AccessPathFacts"/>、<see cref="AddressEvaluator"/>、<see cref="AccessPathResolver"/>）构建，
/// **零 §4.2 旧趟依赖**。
/// </summary>
internal static partial class JointAccessPathSolver
{
    private const string SolverKey = "joint.access_paths";

    public static int ApplyIncremental(
        IncrementalJointWorklist worklist,
        IInstanceFieldLookup? fields,
        IAbiLayoutClassifier? abi = null,
        IConstantMemoryReader? constants = null,
        bool exactLoads = true,
        bool includeStores = true,
        bool includeLoads = true,
        bool includeStackValueCtors = true,
        bool includeCursorSubstitution = false,
        FragmentAccessFacts? fragment = null)
    {
        ArgumentNullException.ThrowIfNull(worklist);
        if (fields is null)
        {
            if (fragment is null && HasSpanLaneCandidate(worklist.Current))
            {
                var nullFieldsPointerSize = TargetAbiDescriptor.For(worklist.Current.Abi).PointerSize;
                var spanOnly = FoldSpanFromArrayConstructions(worklist.Current, nullFieldsPointerSize);
                if (spanOnly.Folded > 0 && worklist.Commit(spanOnly.Method, spanOnly.Folded))
                {
                    return spanOnly.Folded;
                }
            }

            return 0;
        }

        var mayHaveLoads = includeLoads
            && (worklist.HasAnyBlockWithUnresolvedLoad
                || worklist.HasAnyBlockWithCompoundOrLane
                || worklist.HasAnyBlockWithFrameOp);
        var mayHaveStores = includeStores
            && (worklist.HasAnyBlockWithUnresolvedStore
                || worklist.HasFeature(SemanticFeatureMask.HasIndirectOrUnknownCall));
        var mayHaveCtors = includeStackValueCtors
            && (worklist.HasAnyBlockWithFrameOp || worklist.HasFeature(SemanticFeatureMask.HasFrameAddress));
        var mayHaveBoundsGuards = fragment is null
            && worklist.HasFeature(SemanticFeatureMask.HasMultiBlock)
            && worklist.HasFeature(SemanticFeatureMask.HasArraysOrCollections);
        var mayHaveSpanLanes = fragment is null && HasSpanLaneCandidate(worklist.Current);

        if (!mayHaveLoads && !mayHaveStores && !includeCursorSubstitution && !mayHaveCtors && !mayHaveBoundsGuards && !mayHaveSpanLanes)
        {
            return 0;
        }

        var windowKey = $"{SolverKey}:{(exactLoads ? 'E' : 'R')}{(includeStores ? 'S' : '-')}{(includeLoads ? 'L' : '-')}{(includeCursorSubstitution ? 'C' : '-')}{(includeStackValueCtors ? 'T' : '-')}";
        if (!worklist.TryBeginStep(windowKey, out var window))
        {
            return 0;
        }

        var totalFolded = 0;
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(worklist.Current, fields, abi);

        if (mayHaveLoads && worklist.HasAnyBlockWithUnresolvedLoad)
        {
            var selectDist = SymbolicAddressLattice.DistributeSelectLoads(worklist.Current);
            if (selectDist.Folded > 0 && worklist.Commit(selectDist.Method, selectDist.Folded))
            {
                totalFolded += selectDist.Folded;
            }

            var slotDerefs = SymbolicAddressLattice.DereferenceMetadataSlotAddresses(worklist.Current);
            if (slotDerefs.Folded > 0 && worklist.Commit(slotDerefs.Method, slotDerefs.Folded))
            {
                totalFolded += slotDerefs.Folded;
            }
        }

        if (fragment is null
            && worklist.HasFeature(SemanticFeatureMask.HasMultiBlock)
            && (worklist.HasAnyBlockWithUnresolvedLoad || worklist.HasAnyBlockWithUnresolvedStore))
        {
            var phiSplit = SymbolicAddressLattice.SplitPhiAddressLoads(worklist.Current);
            if (phiSplit.Split > 0 && worklist.Commit(phiSplit.Method, phiSplit.Split))
            {
                totalFolded += phiSplit.Split;
            }
        }

        // 1. 分裂 adrp 4K 页恢复与 .rodata 常量表提升（Domain 1）
        if (constants is not null && mayHaveLoads && worklist.HasAnyBlockWithUnresolvedLoad)
        {
            var splitPages = SymbolicAddressLattice.RecoverSplitAdrpPageLoads(worklist.Current, constants, pointerSize);
            if (splitPages.Folded > 0 && worklist.Commit(splitPages.Method, splitPages.Folded))
            {
                totalFolded += splitPages.Folded;
            }

            var rodata = SymbolicAddressLattice.LiftRodataConstantLoads(worklist.Current, constants, pointerSize, fields);
            if (rodata.Folded > 0 && worklist.Commit(rodata.Method, rodata.Folded))
            {
                totalFolded += rodata.Folded;
            }
        }

        // 2. 支配链与块内流敏感子类型收窄
        if (fragment is null && (mayHaveLoads || mayHaveStores))
        {
            var narrowed = NarrowDominatedSubtypeAccesses(worklist.Current, fields);
            if (narrowed.Folded > 0 && worklist.Commit(narrowed.Method, narrowed.Folded))
            {
                totalFolded += narrowed.Folded;
            }
        }

        // 3. 欧几里得向下整除归纳数组游标换元（Domain 1：必须在访问路径解析前先消除派生指针游标，防止携带陈旧数组类型的游标在偏移 24/32 处被误认成 `cursor.Length` 或 `cursor[0]`！）
        if (fragment is null
            && (includeCursorSubstitution
                || worklist.HasAnyBlockWithUnresolvedLoad
                || worklist.HasAnyBlockWithUnresolvedStore
                || worklist.HasFeature(SemanticFeatureMask.HasArraysOrCollections)))
        {
            var cursors = ProjectAffineArrayCursors(worklist.Current, fields, abi);
            if (cursors.Folded > 0 && worklist.Commit(cursors.Method, cursors.Folded))
            {
                totalFolded += cursors.Folded;
            }

            var shiftedElems = CanonicalizeShiftedArrayElements(worklist.Current, fields, pointerSize);
            if (shiftedElems.Folded > 0 && worklist.Commit(shiftedElems.Method, shiftedElems.Folded))
            {
                totalFolded += shiftedElems.Folded;
            }

            var byteInductions = SubstituteScalarByteInductionOffsets(worklist.Current);
            if (byteInductions.Folded > 0 && worklist.Commit(byteInductions.Method, byteInductions.Folded))
            {
                totalFolded += byteInductions.Folded;
            }

            var postIncSnap = SnapshotPostIncrementedArrayStoreIndices(worklist.Current, fields, pointerSize);
            if (postIncSnap.Folded > 0 && worklist.Commit(postIncSnap.Method, postIncSnap.Folded))
            {
                totalFolded += postIncSnap.Folded;
            }
        }

        // 4. 在整宽聚合读解析之前，先将纯通道抽取 `load.compound_part(load.compound(addr, off, 16), k)` 代数归约为精确字节偏移窄读（Domain 2）
        if (includeLoads && worklist.HasAnyBlockWithCompoundOrLane)
        {
            var preLanes = ReduceWideLoadCompoundParts(worklist.Current, fields, pointerSize);
            if (preLanes.Folded > 0 && worklist.Commit(preLanes.Method, preLanes.Folded))
            {
                totalFolded += preLanes.Folded;
            }
        }

        // 5. 寄存器值拷贝与同基址连续/交叠清零区间归并（Domain 2：ZeroStoresCoveringAStructFieldAreItsDefault）
        if (fragment is null && mayHaveStores && worklist.HasAnyBlockWithUnresolvedStore)
        {
            var copies = RegisterValueCopies.Apply(worklist.Current, fields, pointerSize);
            if (copies.Folded > 0 && worklist.Commit(copies.Method, copies.Folded))
            {
                totalFolded += copies.Folded;
            }

            var zeros = CoalesceAdjacentZeroStores(worklist.Current, fields, pointerSize);
            if (zeros.Folded > 0 && worklist.Commit(zeros.Method, zeros.Folded))
            {
                totalFolded += zeros.Folded;
            }
        }

        // 6. 统一线性/符号访问路径读写解析 + 宽向量/结构体写按叶切片
        var effStores = includeStores && (worklist.HasAnyBlockWithUnresolvedStore || worklist.HasFeature(SemanticFeatureMask.HasIndirectOrUnknownCall));
        var effLoads = includeLoads && (worklist.HasAnyBlockWithUnresolvedLoad || worklist.HasAnyBlockWithCompoundOrLane || worklist.HasAnyBlockWithFrameOp);
        var resolvedFolded = 0;
        if (effStores || effLoads)
        {
            var resolved = ResolveUnifiedAccessPaths(
                worklist.Current,
                fields,
                abi,
                constants,
                exactLoads: exactLoads,
                includeStores: effStores,
                includeLoads: effLoads,
                fragment: fragment);
            if (resolved.Folded > 0 && worklist.Commit(resolved.Method, resolved.Folded))
            {
                totalFolded += resolved.Folded;
                resolvedFolded = resolved.Folded;
            }
            else if (!ReferenceEquals(resolved.Method, worklist.Current) && worklist.Commit(resolved.Method, 1))
            {
                totalFolded += 1;
                resolvedFolded = 1;
            }
        }

        if (fragment is null && fields is not null && resolvedFolded > 0)
        {
            var postShifted = CanonicalizeShiftedArrayElements(worklist.Current, fields, pointerSize);
            if (postShifted.Folded > 0 && worklist.Commit(postShifted.Method, postShifted.Folded))
            {
                totalFolded += postShifted.Folded;
            }
        }

        // 7. 残余复合通道读取消解 + 内联 Span<T>(array) (Ptr, Length) 代数重建（Domain 1）
        if (includeLoads && (worklist.HasAnyBlockWithCompoundOrLane
            || (fragment is not null && worklist.HasAnyBlockWithUnresolvedLoad)))
        {
            var laneLeftovers = ResolveResidualCompoundLaneReads(worklist.Current, fields, constants, fragment?.Definitions);
            if (laneLeftovers.Folded > 0 && worklist.Commit(laneLeftovers.Method, laneLeftovers.Folded))
            {
                totalFolded += laneLeftovers.Folded;
            }
        }

        if (fragment is null && (worklist.HasAnyBlockWithCompoundOrLane || HasSpanLaneCandidate(worklist.Current)))
        {
            var spanFolded = FoldSpanFromArrayConstructions(worklist.Current, pointerSize);
            if (spanFolded.Folded > 0 && worklist.Commit(spanFolded.Method, spanFolded.Folded))
            {
                totalFolded += spanFolded.Folded;
            }
        }

        // 8. 栈值类型构造函数折叠
        if (includeStackValueCtors
            && (worklist.HasAnyBlockWithFrameOp || worklist.HasFeature(SemanticFeatureMask.HasFrameAddress)))
        {
            var stackCtors = StackValueTypeCtorFolding.Apply(worklist.Current, fields);
            if (stackCtors.Folded > 0 && worklist.Commit(stackCtors.Method, stackCtors.Folded))
            {
                totalFolded += stackCtors.Folded;
            }
        }

        // 9. 支配前驱已证非空且前序同下标访问无异常时的相邻元素隐式越界守卫吸收 + 旋转循环 φ 回边下一值计数器归并（Domain 1）
        if (fragment is null
            && worklist.HasFeature(SemanticFeatureMask.HasMultiBlock)
            && worklist.HasFeature(SemanticFeatureMask.HasArraysOrCollections))
        {
            var boundsAbsorbed = AbsorbDominatedArrayElementBoundsGuards(worklist.Current);
            if (boundsAbsorbed.Folded > 0 && worklist.Commit(boundsAbsorbed.Method, boundsAbsorbed.Folded))
            {
                totalFolded += boundsAbsorbed.Folded;
            }

            var rotatedNorm = NormalizeRotatedLatchCounterCopies(worklist.Current);
            if (rotatedNorm.Folded > 0 && worklist.Commit(rotatedNorm.Method, rotatedNorm.Folded))
            {
                totalFolded += rotatedNorm.Folded;
            }
        }

        if (fragment is null && totalFolded > 0)
        {
            JointDeadCodeSolver.SweepIncremental(worklist, includeCyclePruning: false);
        }

        worklist.CompleteStep(window);
        return totalFolded;
    }

    private static bool HasSpanLaneCandidate(SemanticMethod method) =>
        method.Blocks.Any(b => b.Statements.Any(s =>
            SemanticExpressionWalk.All(s).Any(n =>
                n is SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Insert or "insert.compound_part" })));

    /// <summary>
    /// 终态字节填充与重叠恒等写消除、残留宽存储按叶切片、完整值类型多字段拷贝合并、剩余复合通道读取与值块拷贝正规化。
    /// </summary>
    public static (int TotalFolded, int SlicedStores, int ResolvedLanes) ApplyFinalResidualCleanup(
        IncrementalJointWorklist worklist,
        IInstanceFieldLookup? fields,
        IConstantMemoryReader? constants = null,
        bool sliceLeftoverStores = true,
        bool coalesceCompleteValues = false,
        bool resolveLeftoverLanes = false,
        bool normalizeValueBlockCopies = false,
        bool eliminatePaddingStores = false,
        bool foldPaddingZeroStores = false)
    {
        ArgumentNullException.ThrowIfNull(worklist);
        var slicedStoreCount = 0;
        var resolvedLaneCount = 0;
        var totalFolded = 0;

        if ((eliminatePaddingStores || foldPaddingZeroStores) && fields is not null && worklist.HasAnyBlockWithUnresolvedStore)
        {
            var pointerSize = SemanticLayoutHelper.ResolvePointerSize(worklist.Current, fields);
            var padding = EliminatePaddingAndRedundantStores(worklist.Current, fields, pointerSize);
            if (padding.Folded > 0 && worklist.Commit(padding.Method, padding.Folded))
            {
                totalFolded += padding.Folded;
            }
        }

        if (sliceLeftoverStores && fields is not null && worklist.HasAnyBlockWithUnresolvedStore)
        {
            var pointerSize = SemanticLayoutHelper.ResolvePointerSize(worklist.Current, fields);
            var sliced = SliceLeftoverWideStores(worklist.Current, fields, constants, pointerSize);
            if (sliced.Folded > 0 && worklist.Commit(sliced.Method, sliced.Folded))
            {
                slicedStoreCount = sliced.Folded;
                totalFolded += sliced.Folded;
            }
        }

        if (coalesceCompleteValues && fields is not null)
        {
            var coalesced = CoalesceCompleteFieldCopies(worklist.Current, fields, worklist.Current.Method.DeclaringType);
            if (coalesced.Folded > 0 && worklist.Commit(coalesced.Method, coalesced.Folded))
            {
                totalFolded += coalesced.Folded;
            }
        }

        if (resolveLeftoverLanes && fields is not null && worklist.HasAnyBlockWithCompoundOrLane)
        {
            var lanes = ResolveResidualCompoundLaneReads(worklist.Current, fields, constants);
            if (lanes.Folded > 0 && worklist.Commit(lanes.Method, lanes.Folded))
            {
                resolvedLaneCount = lanes.Folded;
                totalFolded += lanes.Folded;
            }
        }

        if (normalizeValueBlockCopies && fields is not null)
        {
            var normalized = FrameAndByteIntervalLattice.FoldValueTypeBlockCopies(worklist.Current, fields);
            if (normalized.Folded > 0 && worklist.Commit(normalized.Method, normalized.Folded))
            {
                totalFolded += normalized.Folded;
            }
        }

        if (totalFolded > 0)
        {
            JointDeadCodeSolver.SweepIncremental(worklist, includeCyclePruning: false);
        }

        return (totalFolded, slicedStoreCount, resolvedLaneCount);
    }

    // =========================================================================
    // 1. 支配树与块内流敏感子类型收窄
    // =========================================================================

    private static (SemanticMethod Method, int Folded) NarrowDominatedSubtypeAccesses(
        SemanticMethod method,
        IInstanceFieldLookup lookup)
    {
        var singleDefs = SemanticDefinitions.Collect(method);
        var predCounts = new Dictionary<int, int>();
        var assignCounts = new Dictionary<int, int>();
        var mutatedParams = new HashSet<int>();
        var tests = new List<(int EntryBlock, int AfterStmt, SemanticExpression Subject, TypeKey Narrowed, bool RequireSinglePred)>();

        foreach (var block in method.Blocks)
        {
            for (var si = 0; si < block.Statements.Length; si++)
            {
                var stmt = block.Statements[si];
                switch (stmt)
                {
                    case SemanticStatement.Branch br:
                        predCounts[br.TargetBlock] = predCounts.GetValueOrDefault(br.TargetBlock) + 1;
                        break;
                    case SemanticStatement.ConditionalBranch cb:
                        predCounts[cb.TrueBlock] = predCounts.GetValueOrDefault(cb.TrueBlock) + 1;
                        predCounts[cb.FalseBlock] = predCounts.GetValueOrDefault(cb.FalseBlock) + 1;
                        var rawCond = cb.Condition;
                        var invertedCond = false;
                        while (true)
                        {
                            if (rawCond is SemanticExpression.Unary { Operator: "!" or "not", Operand: var negOp })
                            {
                                rawCond = negOp;
                                invertedCond = !invertedCond;
                                continue;
                            }

                            if (rawCond is SemanticExpression.Local condLoc && singleDefs.TryGetValue(condLoc.Id, out var condDef))
                            {
                                rawCond = condDef;
                                continue;
                            }

                            break;
                        }

                        if (rawCond is SemanticExpression.Binary { Operator: "!=" or "ne" or "==" or "eq", Left: var l, Right: var r } cmp)
                        {
                            var candidate = UnifiedMemoryFacts.IsZeroOrDefaultExpression(r) ? l
                                : UnifiedMemoryFacts.IsZeroOrDefaultExpression(l) ? r : null;
                            if (candidate is SemanticExpression.Unary
                                {
                                    Operator: "as",
                                    Operand: SemanticExpression.Local or SemanticExpression.Parameter,
                                    Type: TypeConstraint.ManagedReference { Type: { } sub }
                                } asExpr)
                            {
                                var isNonNullWhenTrue = (cmp.Operator is "!=" or "ne") != invertedCond;
                                var targetBlk = isNonNullWhenTrue ? cb.TrueBlock : cb.FalseBlock;
                                tests.Add((targetBlk, -1, asExpr.Operand, sub, true));
                            }
                        }
                        break;
                    case SemanticStatement.Assign { Target: SemanticExpression.Local loc }:
                        assignCounts[loc.Id] = assignCounts.GetValueOrDefault(loc.Id) + 1;
                        break;
                    case SemanticStatement.Assign { Target: SemanticExpression.Parameter p }:
                        mutatedParams.Add(p.Index);
                        break;
                }

                foreach (var node in SemanticExpressionWalk.All(stmt))
                {
                    if (node is SemanticExpression.Unary
                        {
                            Operator: "cast",
                            Operand: (SemanticExpression.Local or SemanticExpression.Parameter) and var op,
                            Type: TypeConstraint.ManagedReference { Type: { } castTo }
                        }
                        && op.Type is TypeConstraint.ManagedReference { Type: { } opType }
                        && !TypeKey.SameDefinition(castTo, opType))
                    {
                        tests.Add((block.Id, si, op, castTo, false));
                    }
                    else if (node is SemanticExpression.Field
                        {
                            IsStatic: false,
                            Receiver: (SemanticExpression.Local or SemanticExpression.Parameter) and var fRecv,
                            Key.DeclaringType: var fOwner
                        }
                        && fRecv.Type is TypeConstraint.ManagedReference { Type: { } rType }
                        && !TypeKey.SameDefinition(fOwner, rType))
                    {
                        tests.Add((block.Id, si, fRecv, fOwner, false));
                    }
                }
            }
        }

        var context = method.Method.DeclaringType;
        tests.RemoveAll(t =>
            (t.RequireSinglePred && predCounts.GetValueOrDefault(t.EntryBlock) != 1)
            || (t.Subject is SemanticExpression.Local l && assignCounts.GetValueOrDefault(l.Id) > 1)
            || (t.Subject is SemanticExpression.Parameter p && mutatedParams.Contains(p.Index))
            || t.Subject.Type is not TypeConstraint.ManagedReference { Type: { } decl }
            || TypeKey.SameDefinition(t.Narrowed, decl)
            || lookup.IsAssignableTo(t.Narrowed, decl, context) != true);

        SemanticDominators? lazyDoms = null;
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        static bool BlockHasUnresolvedLoadOrStore(SemanticBlock blk)
        {
            foreach (var s in blk.Statements)
            {
                if (s is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" })
                {
                    return true;
                }

                foreach (var n in SemanticExpressionWalk.All(s))
                {
                    if (n is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" })
                    {
                        return true;
                    }
                }
            }

            return false;
        }

        foreach (var block in method.Blocks)
        {
            if (!BlockHasUnresolvedLoadOrStore(block))
            {
                continue;
            }

            var doms = tests.Count > 0 ? (lazyDoms ??= SemanticDominators.Compute(method)) : null;
            var activeTests = doms is not null
                ? tests.Where(t => doms.Dominates(t.EntryBlock, block.Id)).ToList()
                : [];
            var blockConcrete = new Dictionary<int, TypeKey>();
            var stmts = block.Statements.ToBuilder();
            var changed = false;

            for (var idx = 0; idx < stmts.Count; idx++)
            {
                var curIdx = idx;
                var curStmt = stmts[idx];

                TypeKey? ResolveNarrowedSubtype(SemanticExpression basis, long off, EvidenceSet ev)
                {
                    if (basis.Type is not TypeConstraint.ManagedReference { Type: { } decl }
                        || InstanceOffsetFields.Resolve(decl, off, basis, lookup, context, ev) is not null)
                    {
                        return null;
                    }

                    if (basis is SemanticExpression.Local loc
                        && blockConcrete.TryGetValue(loc.Id, out var blkSub)
                        && InstanceOffsetFields.Resolve(blkSub, off, basis, lookup, context, ev) is not null)
                    {
                        return blkSub;
                    }

                    foreach (var t in activeTests)
                    {
                        if (t.EntryBlock == block.Id && curIdx <= t.AfterStmt)
                        {
                            continue;
                        }

                        if (SemanticDefinitions.StructurallyEqual(basis, t.Subject)
                            && InstanceOffsetFields.Resolve(t.Narrowed, off, basis, lookup, context, ev) is not null)
                        {
                            return t.Narrowed;
                        }
                    }

                    return null;
                }

                if (curStmt is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.unknown" or "store.compound",
                        Arguments: [var sVal, var sBase, var sDisp]
                    } sIntr
                    && SemanticConstants.TryInt64(sDisp, out var sOff)
                    && ResolveNarrowedSubtype(sBase, sOff, sIntr.Evidence) is { } narrowedStoreSub)
                {
                    var cast = new SemanticExpression.Unary("cast", sBase, new TypeConstraint.ManagedReference(narrowedStoreSub, sBase.Evidence), sBase.Evidence);
                    curStmt = sIntr with { Arguments = [sVal, cast, sDisp] };
                    folded++;
                }

                var nextStmt = SemanticExpressionRewrite.Statement(curStmt, expr =>
                {
                    SemanticExpression basis;
                    long off;
                    if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var lb, var ld] }
                        && SemanticConstants.TryInt64(ld, out off))
                    {
                        basis = lb;
                    }
                    else if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var single] }
                        && UnifiedMemoryFacts.TryAddress(single, out basis, out off))
                    {
                    }
                    else
                    {
                        return expr;
                    }

                    if (ResolveNarrowedSubtype(basis, off, expr.Evidence) is not { } narrowedLoadSub)
                    {
                        return expr;
                    }

                    folded++;
                    var cast = new SemanticExpression.Unary("cast", basis, new TypeConstraint.ManagedReference(narrowedLoadSub, basis.Evidence), basis.Evidence);
                    var load = (SemanticExpression.RuntimeIntrinsic)expr;
                    var i64 = new TypeConstraint.Integer(64, Signedness.Unknown, load.Evidence);
                    return load with { Arguments = [cast, new SemanticExpression.Constant(off, i64, load.Evidence)] };
                });

                if (!ReferenceEquals(nextStmt, stmts[idx]))
                {
                    stmts[idx] = nextStmt;
                    changed = true;
                }

                if (nextStmt is SemanticStatement.Assign { Target: SemanticExpression.Local aLoc, Value: var aVal })
                {
                    blockConcrete.Remove(aLoc.Id);
                    if (aLoc.Type is TypeConstraint.ManagedReference { Type: { } declT }
                        && aVal is SemanticExpression.NewObject { ObjectType: var concreteT }
                        && !TypeKey.SameDefinition(concreteT, declT))
                    {
                        blockConcrete[aLoc.Id] = concreteT;
                    }
                }
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = stmts.ToImmutable() };
            }
        }

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    // =========================================================================
    // 2. Domain 1 欧几里得向下整除归纳数组游标投影（含中间字段停靠及负位移访问）
    // =========================================================================

    private sealed record CursorInit(
        int BlockId,
        int StmtIndex,
        SemanticExpression ArrayExpr,
        long InitialOffsetFromArray,
        TypeConstraint ElemType,
        int ElemBytes,
        SemanticExpression? ScaledInitIndex = null);
    private sealed record CursorStep(int BlockId, int StmtIndex, long StepBytes);

    private static (SemanticMethod Method, int Folded) ProjectAffineArrayCursors(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        IAbiLayoutClassifier? abi)
    {
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup, abi);
        var vectorOffset = ManagedArrayType.LayoutFor(pointerSize).VectorOffset;
        var context = method.Method.DeclaringType;
        // 收集每个局部的全部赋值站点
        var assignsByLocal = CollectAssignStatementsByLocal(method);
        if (!assignsByLocal.Values.Any(v => v.Count >= 2))
        {
            return (method, 0);
        }

        IReadOnlyDictionary<int, SemanticExpression> singleDefs = SemanticDefinitions.Collect(method);
        var byRefWritten = GetMethodStabilityCache(method).ByRefLocals;
        var nextLocal = NextFreshLocalId(method);
        var folded = 0;
        var current = method;
        var blockById = current.Blocks.ToDictionary(b => b.Id);

        static Dictionary<int, List<int>> BuildSingleDefUsers(IReadOnlyDictionary<int, SemanticExpression> defs)
        {
            var users = new Dictionary<int, List<int>>();
            foreach (var (targetId, rhs) in defs)
            {
                foreach (var node in SemanticExpressionWalk.All(rhs))
                {
                    if (node is SemanticExpression.Local srcLoc && srcLoc.Id != targetId)
                    {
                        if (!users.TryGetValue(srcLoc.Id, out var list))
                        {
                            users[srcLoc.Id] = list = [];
                        }

                        if (!list.Contains(targetId))
                        {
                            list.Add(targetId);
                        }
                    }
                }
            }

            return users;
        }

        var singleDefUsers = BuildSingleDefUsers(singleDefs);

        // 识别满足 `p_0 = arr + c_init` 且 `p_next = p + k * sizeof(E)`（或经单定义回边临时 `nextP = p + k * sizeof(E)`）的指针游标
        foreach (var cursorId in assignsByLocal.Keys.ToList())
        {
            if (!assignsByLocal.TryGetValue(cursorId, out var sites))
            {
                continue;
            }
            if (sites.Count < 2 || byRefWritten.Contains(cursorId))
            {
                continue;
            }

            CursorInit? initSite = null;
            var stepSites = new List<CursorStep>();
            var valid = true;

            foreach (var (blkId, stmtIdx, assign) in sites)
            {
                if (TryDecomposeCursorStep(assign.Value, cursorId, singleDefs, out var stepDelta))
                {
                    if (stepDelta == 0)
                    {
                        continue;
                    }

                    stepSites.Add(new CursorStep(blkId, stmtIdx, stepDelta));
                    continue;
                }

                if (initSite is null
                    && blockById.TryGetValue(blkId, out var initBlk)
                    && TryDecomposeArrayCursorInit(assign.Value, initBlk, stmtIdx, singleDefs, lookup, context, pointerSize, vectorOffset, out var arrExpr, out var offFromArr, out var elemType, out var elemBytes, out var scaledInitIdx))
                {
                    initSite = new CursorInit(blkId, stmtIdx, arrExpr, offFromArr, elemType, elemBytes, scaledInitIdx);
                    continue;
                }

                valid = false;
                break;
            }

            if (!valid || initSite is null || stepSites.Count == 0)
            {
                continue;
            }

            var stride = initSite.ElemBytes;
            if (stride <= 0 || stepSites.Any(s => s.StepBytes % stride != 0))
            {
                continue;
            }

            // 收集所有派生自 `cursorId` 的单定义内部偏移临时量（如 `x9 = p - 12`, `x8 = p + 20`）
            var derivedOffsets = new Dictionary<int, long> { [cursorId] = 0L };
            var derivedQueue = new Queue<int>();
            derivedQueue.Enqueue(cursorId);
            while (derivedQueue.TryDequeue(out var seedId))
            {
                if (!singleDefUsers.TryGetValue(seedId, out var dependents))
                {
                    continue;
                }

                foreach (var otherId in dependents)
                {
                    if (derivedOffsets.ContainsKey(otherId) || byRefWritten.Contains(otherId) || !singleDefs.TryGetValue(otherId, out var defRhs))
                    {
                        continue;
                    }

                    if (TryLinearOffsetFromSet(defRhs, derivedOffsets, singleDefs, out var dOff))
                    {
                        derivedOffsets[otherId] = dOff;
                        derivedQueue.Enqueue(otherId);
                    }
                }
            }

            // 验证 cursor 及其派生局部（除回边步进临时量外）的全部出现位置均仅作为访存地址或同数组指针比较
            var stepTempLocals = new HashSet<int>();
            foreach (var (_, _, assign) in sites)
            {
                if (JointAnalysisState.PeelAddressCasts(assign.Value) is SemanticExpression.Local tmpLoc
                    && singleDefs.TryGetValue(tmpLoc.Id, out var tmpDef)
                    && TryDecomposeCursorStep(tmpDef, cursorId, singleDefs, out _))
                {
                    stepTempLocals.Add(tmpLoc.Id);
                }
            }

            // 计算初始停靠偏移相对于数据区起点 `arr + vectorOffset` 的欧几里得商与余数：
            // initOffsetFromData = q_init * stride + r_park (0 <= r_park < stride)
            var initOffsetFromData = initSite.InitialOffsetFromArray - vectorOffset;
            var (qInit, rPark) = SymbolicAddressLattice.EuclideanDivRem(initOffsetFromData, stride);

            // 检查同循环内是否已存在完全同频步进的归纳计数器 `j`（例如 `j_0 = c0`, `j_latch = j + k`），若存在则直接复用 `j + (qInit - c0)`！
            long counterShift = 0;
            long counterInitVal = 0;
            SemanticExpression? counterBaseExpr = TryFindLockstepLoopCounter(
                ref current,
                ref assignsByLocal,
                ref singleDefs,
                initSite,
                stepSites,
                derivedOffsets,
                stepTempLocals,
                cursorId,
                vectorOffset,
                stride,
                out counterShift,
                out counterInitVal);
            long counterShiftVal = 0;
            long counterInitConst = 0;
            if (initSite.ScaledInitIndex is not null)
            {
                counterInitConst = 0;
                counterShiftVal = counterBaseExpr is not null ? counterShift : qInit;
            }
            else if (counterBaseExpr is null)
            {
                counterInitConst = Math.Max(0L, qInit);
                counterShiftVal = qInit - counterInitConst;
            }
            else
            {
                counterInitConst = counterInitVal;
                counterShiftVal = counterShift;
            }

            if (!AllCursorUsesAreProjectable(
                current,
                cursorId,
                initSite.BlockId,
                stepSites,
                derivedOffsets,
                stepTempLocals,
                singleDefs,
                initSite.ArrayExpr,
                initSite.InitialOffsetFromArray,
                counterInitConst,
                vectorOffset,
                stride,
                pointerSize,
                lookup,
                context,
                allowNegativeInitialIndex: initSite.ScaledInitIndex is not null))
            {
                continue;
            }

            SemanticExpression.Local? synthIndexLocal = null;
            var ev = sites[0].Assign.Evidence;
            var i32 = new TypeConstraint.Integer(32, Signedness.Signed, ev);
            var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, ev);

            // 若数组表达式非稳定单定义局部或形参，则在 init 站点快照一份稳定数组局部
            var stableArray = IsStableArrayAnchor(initSite.ArrayExpr, assignsByLocal, byRefWritten)
                ? initSite.ArrayExpr
                : new SemanticExpression.Local(nextLocal++, null, initSite.ArrayExpr.Type, ev);

            if (counterBaseExpr is null)
            {
                synthIndexLocal = new SemanticExpression.Local(nextLocal++, null, i32, ev);
                counterBaseExpr = synthIndexLocal;
            }

            SemanticExpression BuildIndexWithDelta(long totalDelta)
            {
                var combined = counterShiftVal + totalDelta;
                if (combined == 0)
                {
                    return counterBaseExpr!;
                }

                var idxType = counterBaseExpr!.Type is TypeConstraint.Integer { Width: 64 } ? i64 : i32;
                object deltaConst = ReferenceEquals(idxType, i64) ? Math.Abs(combined) : (int)Math.Abs(combined);
                return new SemanticExpression.Binary(
                    combined > 0 ? "+" : "-",
                    counterBaseExpr!,
                    new SemanticExpression.Constant(deltaConst, idxType, ev),
                    idxType,
                    ev);
            }

            SemanticExpression BuildCanonicalLinearDataAddr(long extraDisp)
            {
                // parked relative to current iteration element: rPark + extraDisp = qDelta * stride + intraElemOff
                var (qDelta, intraOff) = SymbolicAddressLattice.EuclideanDivRem(rPark + extraDisp, stride);
                var idxExpr = BuildIndexWithDelta(qDelta);
                var extIdx = idxExpr.Type is TypeConstraint.Integer { Width: 64 }
                    ? idxExpr
                    : new SemanticExpression.Unary("sign_extend", idxExpr, i64, ev);
                var scaledIdx = stride == 1
                    ? extIdx
                    : new SemanticExpression.Binary(
                        "*",
                        extIdx,
                        new SemanticExpression.Constant((long)stride, i64, ev),
                        i64,
                        ev);
                var withArr = new SemanticExpression.Binary("+", stableArray, scaledIdx, i64, ev);
                var totalConst = vectorOffset + intraOff;
                return new SemanticExpression.Binary(
                    "+",
                    withArr,
                    new SemanticExpression.Constant(totalConst, i64, ev),
                    i64,
                    ev);
            }

            // 收集将游标整颗结构体元素 `x9 = cursor[constIdx]`（>8B）赋给单定义局部、但全方法所有读取均外包 `<=8B` 窄化转换（如 `ldr x9, [x28]` 被提前标成 `RaycastHit` 后再 `(Vector2)x9`）的临时量，
            // 直接把 `cursor[constIdx]` 内联进外层窄化转换，使 `TryComputePrematureCursorLvalueOffset` 按真实窄化字节宽度（如 8B `m_UV`）精准还原，绝不越界成 44B 整颗读取！
            var narrowedPrematureElemLocals = new Dictionary<int, SemanticExpression>();
            foreach (var (defId, defRhs) in singleDefs)
            {
                if (defId == cursorId || derivedOffsets.ContainsKey(defId) || stepTempLocals.Contains(defId))
                {
                    continue;
                }

                if (defRhs is not SemanticExpression.ArrayElement { Array: var pArr, Index: var pIdx, Second: null, ExtraIndices.IsDefaultOrEmpty: true }
                    || !TryLinearOffsetFromSet(pArr, derivedOffsets, singleDefs, out _)
                    || !SymbolicAddressLattice.TryEvaluateConstantInt64(pIdx, singleDefs, out _)
                    || (UnifiedMemoryFacts.FieldByteWidth(defRhs.Type, lookup, context, pointerSize) ?? 0) <= 8)
                {
                    continue;
                }

                var totalLocalMentions = 0;
                var narrowedCastUses = 0;
                foreach (var scanBlk in current.Blocks)
                {
                    foreach (var scanStmt in scanBlk.Statements)
                    {
                        if (scanStmt is SemanticStatement.Assign { Target: SemanticExpression.Local sTgt } && sTgt.Id == defId)
                        {
                            continue;
                        }

                        foreach (var scanNode in SemanticExpressionWalk.All(scanStmt))
                        {
                            if (scanNode is SemanticExpression.Local sl && sl.Id == defId)
                            {
                                totalLocalMentions++;
                            }
                            else if (scanNode is SemanticExpression.Unary
                                {
                                    Operator: "cast" or "bit_cast" or "truncate",
                                    Operand: SemanticExpression.Local uLoc,
                                    Type: var uTargetType
                                }
                                && uLoc.Id == defId
                                && UnifiedMemoryFacts.FieldByteWidth(uTargetType, lookup, context, pointerSize) is 1 or 2 or 4 or 8)
                            {
                                narrowedCastUses++;
                            }
                        }
                    }
                }

                if (totalLocalMentions > 0 && totalLocalMentions == narrowedCastUses)
                {
                    narrowedPrematureElemLocals[defId] = defRhs;
                }
            }

            var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
            foreach (var blk in current.Blocks)
            {
                var outStmts = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length + 2);
                var blkChanged = false;

                for (var idx = 0; idx < blk.Statements.Length; idx++)
                {
                    var stmt = blk.Statements[idx];

                    // (a) 游标初值与步进赋值改写
                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local aTgt } aStmt)
                    {
                        if (narrowedPrematureElemLocals.ContainsKey(aTgt.Id))
                        {
                            blkChanged = true;
                            continue;
                        }
                        if (aTgt.Id == cursorId)
                        {
                            if (blk.Id == initSite.BlockId && idx == initSite.StmtIndex)
                            {
                                if (!ReferenceEquals(stableArray, initSite.ArrayExpr))
                                {
                                    outStmts.Add(new SemanticStatement.Assign(stableArray, initSite.ArrayExpr, aStmt.Evidence));
                                }

                                if (synthIndexLocal is not null)
                                {
                                    SemanticExpression initIdxRhs;
                                    if (initSite.ScaledInitIndex is { } dynIdx)
                                    {
                                        initIdxRhs = dynIdx.Type is TypeConstraint.Integer { Width: 32 }
                                            ? dynIdx
                                            : new SemanticExpression.Unary("truncate", dynIdx, i32, aStmt.Evidence);
                                    }
                                    else
                                    {
                                        initIdxRhs = new SemanticExpression.Constant((int)counterInitConst, i32, aStmt.Evidence);
                                    }

                                    outStmts.Add(new SemanticStatement.Assign(
                                        synthIndexLocal,
                                        initIdxRhs,
                                        aStmt.Evidence));
                                }

                                blkChanged = true;
                                folded++;
                                continue;
                            }

                            var matchedStep = stepSites.FirstOrDefault(s => s.BlockId == blk.Id && s.StmtIndex == idx);
                            if (matchedStep is not null)
                            {
                                if (synthIndexLocal is not null)
                                {
                                    var elemSteps = (int)(matchedStep.StepBytes / stride);
                                    var stepExpr = new SemanticExpression.Binary(
                                        elemSteps >= 0 ? "+" : "-",
                                        synthIndexLocal,
                                        new SemanticExpression.Constant(Math.Abs(elemSteps), i32, aStmt.Evidence),
                                        i32,
                                        aStmt.Evidence);
                                    outStmts.Add(new SemanticStatement.Assign(synthIndexLocal, stepExpr, aStmt.Evidence));
                                }

                                blkChanged = true;
                                folded++;
                                continue;
                            }
                        }

                        // 派生的偏移局部与回边步进临时量直接删除，其读取处内联展开为规范数组线性地址
                        if (stepTempLocals.Contains(aTgt.Id) || (derivedOffsets.ContainsKey(aTgt.Id) && aTgt.Id != cursorId))
                        {
                            blkChanged = true;
                            continue;
                        }
                    }

                    // (b) 若提前降级把步进游标左值写成了 `cursor[constIdx].f = rhs`，先还原为规范数组存储
                    var origStmt = stmt;
                    if (narrowedPrematureElemLocals.Count > 0)
                    {
                        stmt = SemanticExpressionRewrite.Statement(stmt, n =>
                            n is SemanticExpression.Local nl && narrowedPrematureElemLocals.TryGetValue(nl.Id, out var inlElem)
                                ? inlElem
                                : n);
                    }

                    if (stmt is SemanticStatement.Assign { Target: var pLhs, Value: var pRhs } pAssign
                        && !AccessPathResolver.IsArrayLength(pLhs)
                        && TryComputePrematureCursorLvalueOffset(
                            pLhs,
                            derivedOffsets,
                            singleDefs,
                            initSite.InitialOffsetFromArray,
                            vectorOffset,
                            pointerSize,
                            lookup,
                            context,
                            out var lhsDisp,
                            out var lhsBytes))
                    {
                        stmt = new SemanticStatement.StoreIntrinsic(
                            lhsBytes > 8 ? "store.compound" : "store.unknown",
                            [pRhs, BuildCanonicalLinearDataAddr(lhsDisp)],
                            pAssign.Evidence)
                        {
                            AccessWidth = lhsBytes
                        };
                        folded++;
                        blkChanged = true;
                    }

                    // 标记提前降级嵌套字段/属性/窄化转换链的内部接收者，仅在最外层叶子处一次性还原为 `load.unknown`/`load.compound`
                    HashSet<SemanticExpression>? innerPrematureReceivers = null;
                    foreach (var node in SemanticExpressionWalk.All(stmt))
                    {
                        if (!TryComputePrematureCursorLvalueOffset(
                                node,
                                derivedOffsets,
                                singleDefs,
                                initSite.InitialOffsetFromArray,
                                vectorOffset,
                                pointerSize,
                                lookup,
                                context,
                                out _,
                                out _))
                        {
                            continue;
                        }

                        if (node is SemanticExpression.Field { IsStatic: false, Receiver: { } subRecv })
                        {
                            innerPrematureReceivers ??= new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
                            innerPrematureReceivers.Add(subRecv);
                        }
                        else if (node is SemanticExpression.Call { Receiver: { } cSubRecv, Arguments.IsEmpty: true })
                        {
                            innerPrematureReceivers ??= new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
                            innerPrematureReceivers.Add(cSubRecv);
                            if (cSubRecv is SemanticExpression.AddressOf { Target: var aoSub })
                            {
                                innerPrematureReceivers.Add(aoSub);
                            }
                        }
                        else if (node is SemanticExpression.Unary { Operator: "cast" or "bit_cast" or "truncate", Operand: var uSub })
                        {
                            innerPrematureReceivers ??= new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
                            innerPrematureReceivers.Add(uSub);
                        }
                    }

                    // (c) 替换访存地址、提前降级读取与指针比较中的游标及派生局部
                    var nextStmt = SemanticExpressionRewrite.Statement(stmt, expr =>
                    {
                        // 同数组游标与末端地址比较：`p == arr + initOff + count * stride` -> `idx == count`
                        if (expr is SemanticExpression.Binary
                            {
                                Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u"
                            } cmpBin)
                        {
                            if (TryRewriteCursorComparison(
                                cmpBin,
                                derivedOffsets,
                                singleDefs,
                                initSite.ArrayExpr,
                                stableArray,
                                initSite.InitialOffsetFromArray,
                                counterInitConst,
                                stride,
                                counterBaseExpr!,
                                out var idxCmp))
                            {
                                folded++;
                                return idxCmp;
                            }
                        }

                        if (expr is SemanticExpression.RuntimeIntrinsic
                            {
                                Name: "load.unknown" or "load.compound",
                                Arguments: var lArgs
                            } load
                            && lArgs.Length is 1 or 2
                            && TryMatchDerivedCursorAddress(lArgs, derivedOffsets, singleDefs, out var lDisp))
                        {
                            folded++;
                            return load with { Arguments = [BuildCanonicalLinearDataAddr(lDisp)] };
                        }

                        if ((innerPrematureReceivers is null || !innerPrematureReceivers.Contains(expr))
                            && TryComputePrematureCursorLvalueOffset(
                                expr,
                                derivedOffsets,
                                singleDefs,
                                initSite.InitialOffsetFromArray,
                                vectorOffset,
                                pointerSize,
                                lookup,
                                context,
                                out var pDisp,
                                out var pBytes))
                        {
                            folded++;
                            return new SemanticExpression.RuntimeIntrinsic(
                                pBytes > 8 ? "load.compound" : "load.unknown",
                                [BuildCanonicalLinearDataAddr(pDisp)],
                                expr.Type,
                                expr.Evidence)
                            {
                                AccessWidth = pBytes
                            };
                        }

                        return expr;
                    });

                    if (nextStmt is SemanticStatement.StoreIntrinsic
                        {
                            Name: "store.unknown" or "store.compound",
                            Arguments: var sArgs
                        } store
                        && UnifiedMemoryFacts.StoreBaseIndex(store) is { } addrStart
                        && addrStart >= 1
                        && addrStart < sArgs.Length
                        && TryMatchDerivedCursorAddress(sArgs[addrStart..], derivedOffsets, singleDefs, out var sDisp))
                    {
                        nextStmt = store with
                        {
                            Arguments = sArgs[..addrStart].Add(BuildCanonicalLinearDataAddr(sDisp))
                        };
                        folded++;
                    }

                    if (!ReferenceEquals(nextStmt, origStmt))
                    {
                        blkChanged = true;
                    }

                    outStmts.Add(nextStmt);
                }

                if (blkChanged)
                {
                    rewrittenBlocks[blk.Id] = blk with { Statements = outStmts.ToImmutable() };
                }
            }

            if (rewrittenBlocks.Count > 0)
            {
                current = SemanticReachability.KeepReachable(current, rewrittenBlocks);
                blockById = current.Blocks.ToDictionary(b => b.Id);
                singleDefs = SemanticDefinitions.Collect(current);
                singleDefUsers = BuildSingleDefUsers(singleDefs);
            }
        }

        return (current, folded);
    }

}
