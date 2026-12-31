using System.Collections.Immutable;
using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static partial class JointMemoryAndFrameSolver
{
    /// <summary>
    /// 在整值分段归并之后，把残余的 8B 子结构体双标量对搬运（如 `LTUtility.reverse` 的 `Vector3.{x,y}` 跨 `arr[num] = arr[last]` 暂存、
    /// `TrackTerrainLine.UpdateMesh` / `Spline.RaycastAll` 的 `RayHitData.normal.{y,z}` `[16..24)` 搬运）拆解为两条独立 4B 加载与存储。
    /// </summary>
    private static (SemanticMethod Method, int Folded) DecomposeResidualSubStructPairCopies(
        SemanticMethod method,
        IInstanceFieldLookup lookup)
    {
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup);
        if (pointerSize != 8)
        {
            return (method, 0);
        }

        var context = method.Method.DeclaringType;
        var singleDefs = SemanticDefinitions.Collect(method);

        var totalUses = new Dictionary<int, int>();
        var storeUses = new Dictionary<int, List<(int BlockId, int StmtIdx, SemanticStatement.StoreIntrinsic Store, SemanticExpression DstBase, long DstDisp)>>();
        var loadDefs = new Dictionary<int, (int BlockId, int StmtIdx, SemanticExpression.Local Target, SemanticExpression.RuntimeIntrinsic Load, SemanticExpression SrcBase, long SrcDisp)>();

        foreach (var blk in method.Blocks)
        {
            for (var si = 0; si < blk.Statements.Length; si++)
            {
                var stmt = blk.Statements[si];
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local defLoc, Value: var rhs })
                {
                    foreach (var n in SemanticExpressionWalk.All(rhs))
                    {
                        if (n is SemanticExpression.Local l)
                        {
                            totalUses[l.Id] = totalUses.GetValueOrDefault(l.Id) + 1;
                        }
                    }

                    if (singleDefs.ContainsKey(defLoc.Id)
                        && defLoc.Type is TypeConstraint.Unknown or TypeConstraint.Integer { Width: 64 } or TypeConstraint.Float { Width: 64 }
                        && rhs is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: var lArgs } ld
                        && !FrameByteIntervals.IsVolatileOrAcquireLoad(ld)
                        && ld.AccessWidth is 0 or 8
                        && ld.Type is TypeConstraint.Unknown or TypeConstraint.Integer { Width: 64 } or TypeConstraint.Float { Width: 64 }
                        && TrySplitLoadAddressOperands(lArgs, singleDefs, out var sBase, out var sDisp))
                    {
                        loadDefs[defLoc.Id] = (blk.Id, si, defLoc, ld, sBase, sDisp);
                    }

                    continue;
                }

                foreach (var root in SemanticExpressionWalk.Roots(stmt))
                {
                    foreach (var n in SemanticExpressionWalk.All(root))
                    {
                        if (n is SemanticExpression.Local l)
                        {
                            totalUses[l.Id] = totalUses.GetValueOrDefault(l.Id) + 1;
                        }
                    }
                }

                if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: var stArgs } st
                    && st.AccessWidth is 0 or 8
                    && UnifiedMemoryFacts.StoreBaseIndex(st) == 1
                    && stArgs.Length is 2 or 3
                    && stArgs[0] is SemanticExpression.Local valLoc)
                {
                    long dDisp = 0;
                    if (stArgs.Length == 2 || SymbolicAddressLattice.TryEvaluateConstantInt64(stArgs[2], singleDefs, out dDisp))
                    {
                        if (!storeUses.TryGetValue(valLoc.Id, out var list))
                        {
                            storeUses[valLoc.Id] = list = [];
                        }

                        list.Add((blk.Id, si, st, stArgs[1], dDisp));
                    }
                }
            }
        }

        if (loadDefs.Count == 0)
        {
            return (method, 0);
        }

        var nextLocal = SemanticMethodWalk.AllExpressions(method)
            .OfType<SemanticExpression.Local>()
            .Select(l => l.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;

        var blockRewrites = new Dictionary<(int BlockId, int StmtIdx), ImmutableArray<SemanticStatement>>();
        var decomposed = 0;

        foreach (var (locId, defInfo) in loadDefs)
        {
            var useCount = totalUses.GetValueOrDefault(locId);
            if (useCount <= 0
                || !storeUses.TryGetValue(locId, out var uses)
                || uses.Count != useCount)
            {
                continue;
            }

            if (!TryResolveSubStructFourBytePairTypes(defInfo.SrcBase, defInfo.SrcDisp, singleDefs, lookup, context, pointerSize, out var f0Type, out var f1Type)
                && !uses.Any(u => TryResolveSubStructFourBytePairTypes(u.DstBase, u.DstDisp, singleDefs, lookup, context, pointerSize, out f0Type, out f1Type)))
            {
                continue;
            }

            var i64 = new TypeConstraint.Integer(64, Signedness.Signed, defInfo.Load.Evidence);
            var t0 = new SemanticExpression.Local(nextLocal++, null, f0Type, defInfo.Target.Evidence);
            var t1 = new SemanticExpression.Local(nextLocal++, null, f1Type, defInfo.Target.Evidence);
            var ld0 = new SemanticExpression.RuntimeIntrinsic(
                "load.unknown",
                [defInfo.SrcBase, new SemanticExpression.Constant(defInfo.SrcDisp, i64, defInfo.Load.Evidence)],
                f0Type,
                defInfo.Load.Evidence)
            {
                AccessWidth = 4
            };
            var ld1 = new SemanticExpression.RuntimeIntrinsic(
                "load.unknown",
                [defInfo.SrcBase, new SemanticExpression.Constant(defInfo.SrcDisp + 4, i64, defInfo.Load.Evidence)],
                f1Type,
                defInfo.Load.Evidence)
            {
                AccessWidth = 4
            };
            blockRewrites[(defInfo.BlockId, defInfo.StmtIdx)] =
            [
                new SemanticStatement.Assign(t0, ld0, defInfo.Load.Evidence),
                new SemanticStatement.Assign(t1, ld1, defInfo.Load.Evidence)
            ];

            foreach (var u in uses)
            {
                var stI64 = new TypeConstraint.Integer(64, Signedness.Signed, u.Store.Evidence);
                var st0 = new SemanticStatement.StoreIntrinsic(
                    "store.unknown",
                    [t0, u.DstBase, new SemanticExpression.Constant(u.DstDisp, stI64, u.Store.Evidence)],
                    u.Store.Evidence)
                {
                    AccessWidth = 4,
                    ValueCount = 1
                };
                var st1 = new SemanticStatement.StoreIntrinsic(
                    "store.unknown",
                    [t1, u.DstBase, new SemanticExpression.Constant(u.DstDisp + 4, stI64, u.Store.Evidence)],
                    u.Store.Evidence)
                {
                    AccessWidth = 4,
                    ValueCount = 1
                };
                blockRewrites[(u.BlockId, u.StmtIdx)] = [st0, st1];
            }

            decomposed++;
        }

        if (decomposed == 0)
        {
            return (method, 0);
        }

        var updatedBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var blk in method.Blocks)
        {
            if (!blockRewrites.Keys.Any(k => k.BlockId == blk.Id))
            {
                continue;
            }

            var b = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length + 4);
            for (var si = 0; si < blk.Statements.Length; si++)
            {
                if (blockRewrites.TryGetValue((blk.Id, si), out var repl))
                {
                    b.AddRange(repl);
                }
                else
                {
                    b.Add(blk.Statements[si]);
                }
            }

            updatedBlocks[blk.Id] = blk with { Statements = b.ToImmutable() };
        }

        return (IncrementalJointWorklist.ReplaceBlocksPreservingMetadata(method, updatedBlocks), decomposed);
    }

    private static bool TryResolveSubStructFourBytePairTypes(
        SemanticExpression baseExpr,
        long disp,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize,
        out TypeConstraint f0Type,
        out TypeConstraint f1Type)
    {
        f0Type = default!;
        f1Type = default!;

        var cur = JointAnalysisState.PeelAddressCasts(baseExpr);
        long extra = disp;
        for (var step = 0; step < 6; step++)
        {
            if (cur is SemanticExpression.Binary { Operator: "+" or "-", Left: var bl, Right: var br } bin
                && SymbolicAddressLattice.TryEvaluateConstantInt64(br, singleDefs, out var cDelta))
            {
                extra += bin.Operator == "-" ? -cDelta : cDelta;
                cur = JointAnalysisState.PeelAddressCasts(bl);
                continue;
            }

            if (cur is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.PtrAdd or SemanticIntrinsicKind.PtrSubtract, Arguments: [var p0, var p1] } ptrIntr)
            {
                if (SymbolicAddressLattice.TryEvaluateConstantInt64(p1, singleDefs, out var pDelta))
                {
                    extra += ptrIntr.Kind == SemanticIntrinsicKind.PtrSubtract ? -pDelta : pDelta;
                    cur = JointAnalysisState.PeelAddressCasts(p0);
                    continue;
                }

                if (ptrIntr.Kind == SemanticIntrinsicKind.PtrAdd && SymbolicAddressLattice.TryEvaluateConstantInt64(p0, singleDefs, out var pDelta0))
                {
                    extra += pDelta0;
                    cur = JointAnalysisState.PeelAddressCasts(p1);
                    continue;
                }
            }

            break;
        }

        TypeKey? targetVt = cur.Type switch
        {
            TypeConstraint.ManagedValue { Type: var mvt } => mvt,
            TypeConstraint.ManagedByRef { Type: { } bvt } when lookup.IsValueType(bvt, context) == true => bvt,
            _ => null
        };
        if (targetVt is { } directVt
            && lookup.UnboxedInstanceSize(directVt, context) is > 8 and var vtSz
            && extra >= 0 && extra + 8 <= vtSz)
        {
            var dummyRecv = new SemanticExpression.RuntimeIntrinsic("Default", [], new TypeConstraint.ManagedValue(directVt, baseExpr.Evidence), baseExpr.Evidence);
            if (TryProjectInstanceLeafField(dummyRecv, directVt, extra, 4, baseExpr.Evidence, lookup, context, pointerSize, out var lf0)
                && TryProjectInstanceLeafField(dummyRecv, directVt, extra + 4, 4, baseExpr.Evidence, lookup, context, pointerSize, out var lf1))
            {
                f0Type = lf0.Type;
                f1Type = lf1.Type;
                return true;
            }
        }

        // 检查一维值类型数组元素偏移 `arr + idx * elemSize + vecOff`（含 `cur` 为局部单定义指针）
        var unwrapped = cur is SemanticExpression.Local cLoc && singleDefs.TryGetValue(cLoc.Id, out var cDef)
            ? JointAnalysisState.PeelAddressCasts(cDef)
            : cur;
        if (unwrapped is SemanticExpression.Binary { Operator: "+", Left: var aLeft, Right: var aRight })
        {
            var arrCandidate = JointAnalysisState.PeelAddressCasts(aLeft);
            if (!ManagedArrayType.IsSingleDimensional(arrCandidate.Type))
            {
                arrCandidate = JointAnalysisState.PeelAddressCasts(aRight);
            }

            if (ManagedArrayType.IsSingleDimensional(arrCandidate.Type)
                && ManagedArrayType.TryElement(arrCandidate.Type, out var rawElem)
                && ArrayAddressing.RefineValueElement(rawElem, lookup, context) is TypeConstraint.ManagedValue { Type: var elemVt }
                && lookup.UnboxedInstanceSize(elemVt, context) is > 8 and var elemSz)
            {
                var vecOff = ManagedArrayType.LayoutFor(pointerSize).VectorOffset;
                if (extra >= vecOff)
                {
                    var rel = (extra - vecOff) % elemSz;
                    if (rel >= 0 && rel + 8 <= elemSz)
                    {
                        var dummyRecv = new SemanticExpression.RuntimeIntrinsic("Default", [], new TypeConstraint.ManagedValue(elemVt, baseExpr.Evidence), baseExpr.Evidence);
                        if (TryProjectInstanceLeafField(dummyRecv, elemVt, rel, 4, baseExpr.Evidence, lookup, context, pointerSize, out var af0)
                            && TryProjectInstanceLeafField(dummyRecv, elemVt, rel + 4, 4, baseExpr.Evidence, lookup, context, pointerSize, out var af1))
                        {
                            f0Type = af0.Type;
                            f1Type = af1.Type;
                            return true;
                        }
                    }
                }
            }
        }

        return false;
    }

    private static bool TryExpandCollapsedNarrowFieldForWideStore(
        SemanticStatement.StoreIntrinsic store,
        SemanticExpression valExpr,
        SemanticExpression dstBaseExpr,
        long dstDisp,
        JointAnalysisState state,
        IInstanceFieldLookup fields,
        IStaticFieldLookup? staticLookup,
        TypeKey context,
        int pointerSize,
        out SemanticExpression expandedVector)
    {
        expandedVector = default!;
        var totalBytes = pointerSize * 2;
        if (store.Name != "store.compound" || (store.AccessWidth > 0 && store.AccessWidth != totalBytes))
        {
            return false;
        }

        var unwrapped = valExpr is SemanticExpression.Local vLoc && state.SingleDefinitions.TryGetValue(vLoc.Id, out var vDef)
            ? vDef
            : valExpr;
        if (unwrapped is not SemanticExpression.Field firstField)
        {
            return false;
        }

        var laneBytes = UnifiedMemoryFacts.FieldByteWidth(firstField.Type, fields, context, pointerSize) ?? 0;
        if (laneBytes is not (4 or 8) || laneBytes >= totalBytes)
        {
            return false;
        }

        // 证明目标 `[dstOff + laneBytes, dstOff + totalBytes)` 确实存在后续字段（绝不误展开 12B/4B 末尾对齐填充槽！）
        if (!DestinationHasSubsequentField(dstBaseExpr, dstDisp, laneBytes, totalBytes, state, fields, context, pointerSize))
        {
            return false;
        }

        var laneCount = totalBytes / laneBytes;
        var laneExprs = new SemanticExpression[laneCount];
        laneExprs[0] = valExpr;
        var allFloat = firstField.Type is TypeConstraint.Float;

        if (firstField.IsStatic)
        {
            if (staticLookup is null)
            {
                return false;
            }

            var owner = firstField.Key.DeclaringType;
            var baseStaticOff = staticLookup.StaticFieldOffset(firstField.Key);
            for (var k = 1; k < laneCount; k++)
            {
                InstanceFieldBinding? adj = null;
                if (baseStaticOff is { } bso)
                {
                    adj = staticLookup.FindStaticField(owner, bso + k * laneBytes, context);
                }

                adj ??= staticLookup.FindAdjacentStaticField(owner, firstField.Key.Name, k, context);
                if (adj is null || UnifiedMemoryFacts.FieldByteWidth(adj.Type, fields, context, pointerSize) != laneBytes)
                {
                    return false;
                }

                laneExprs[k] = new SemanticExpression.Field(adj.Key, null, IsStatic: true, adj.Type, store.Evidence);
                if (adj.Type is not TypeConstraint.Float)
                {
                    allFloat = false;
                }
            }
        }
        else
        {
            if (firstField.Receiver is not { } recv || EvaluationEffects.AnyObservable(recv))
            {
                return false;
            }

            TypeKey? ownerOpt = recv.Type switch
            {
                TypeConstraint.ManagedReference { Type: { } rt } => rt,
                TypeConstraint.ManagedValue { Type: var vt } => vt,
                _ => null
            };
            if (ownerOpt is not { } owner || !TryFindAnyFieldOffset(fields, owner, firstField.Key.Name, context, pointerSize, out var f0Off))
            {
                return false;
            }

            for (var k = 1; k < laneCount; k++)
            {
                if (fields.FindInstanceField(owner, f0Off + k * laneBytes, context) is not { } adj
                    || UnifiedMemoryFacts.FieldByteWidth(adj.Type, fields, context, pointerSize) != laneBytes)
                {
                    return false;
                }

                laneExprs[k] = new SemanticExpression.Field(adj.Key, recv, IsStatic: false, adj.Type, store.Evidence);
                if (adj.Type is not TypeConstraint.Float)
                {
                    allFloat = false;
                }
            }
        }

        TypeConstraint vecType = allFloat
            ? new TypeConstraint.Float(totalBytes * 8, store.Evidence)
            : new TypeConstraint.Integer(totalBytes * 8, Signedness.Unsigned, store.Evidence);
        var i32 = new TypeConstraint.Integer(32, Signedness.Signed, store.Evidence);
        SemanticExpression acc = new SemanticExpression.Constant(0UL, vecType, store.Evidence);
        for (var k = 0; k < laneCount; k++)
        {
            acc = new SemanticExpression.RuntimeIntrinsic(
                "insert.compound_part",
                [acc, new SemanticExpression.Constant((long)k, i32, store.Evidence), laneExprs[k]],
                vecType,
                store.Evidence)
            {
                AccessWidth = laneBytes
            };
        }

        expandedVector = acc;
        return true;
    }

    private static bool TryFoldArm64ExtOverAdjacentFields(
        SemanticExpression expr,
        JointAnalysisState state,
        IInstanceFieldLookup fields,
        IStaticFieldLookup? staticLookup,
        TypeKey context,
        int pointerSize,
        out SemanticExpression foldedExt)
    {
        foldedExt = default!;
        var totalBytes = pointerSize * 2;
        if (totalBytes != 16
            || expr is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.ext",
                Arguments: [var vnArg, var vmArg, var shiftArg]
            } extIntr
            || !SemanticConstants.TryInt64(shiftArg, out var shift)
            || shift is not (4 or 8 or 12))
        {
            return false;
        }

        var laneBytes = shift == 8 ? 8 : 4;
        var laneCount = totalBytes / laneBytes;
        var laneShift = (int)(shift / laneBytes);

        bool TryExtractVectorLanes(SemanticExpression src, out SemanticExpression[] lanes)
        {
            lanes = new SemanticExpression[laneCount];
            var cur = src is SemanticExpression.Local l && state.SingleDefinitions.TryGetValue(l.Id, out var d) ? d : src;
            if (cur is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" })
            {
                var map = new Dictionary<int, SemanticExpression>();
                var walk = cur;
                while (walk is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [var inner, var idxExpr, var lVal] } ins
                    && (ins.AccessWidth == 0 || ins.AccessWidth == laneBytes)
                    && SemanticConstants.TryInt64(idxExpr, out var li)
                    && li >= 0 && li < laneCount)
                {
                    map.TryAdd((int)li, lVal);
                    walk = inner is SemanticExpression.Local wl && state.SingleDefinitions.TryGetValue(wl.Id, out var wd) ? wd : inner;
                }

                if (map.Count == laneCount)
                {
                    for (var k = 0; k < laneCount; k++) lanes[k] = map[k];
                    return true;
                }
            }

            if (cur is SemanticExpression.Field f0
                && UnifiedMemoryFacts.FieldByteWidth(f0.Type, fields, context, pointerSize) == laneBytes)
            {
                lanes[0] = src;
                if (!f0.IsStatic && f0.Receiver is { } recv && !EvaluationEffects.AnyObservable(recv))
                {
                    TypeKey? ownerOpt = recv.Type switch
                    {
                        TypeConstraint.ManagedReference { Type: { } rt } => rt,
                        TypeConstraint.ManagedValue { Type: var vt } => vt,
                        _ => null
                    };
                    if (ownerOpt is { } owner && TryFindAnyFieldOffset(fields, owner, f0.Key.Name, context, pointerSize, out var off0))
                    {
                        for (var k = 1; k < laneCount; k++)
                        {
                            if (fields.FindInstanceField(owner, off0 + k * laneBytes, context) is not { } adj
                                || UnifiedMemoryFacts.FieldByteWidth(adj.Type, fields, context, pointerSize) != laneBytes)
                            {
                                return false;
                            }

                            lanes[k] = new SemanticExpression.Field(adj.Key, recv, IsStatic: false, adj.Type, extIntr.Evidence);
                        }

                        return true;
                    }
                }
                else if (f0.IsStatic && staticLookup is not null)
                {
                    var owner = f0.Key.DeclaringType;
                    var bso = staticLookup.StaticFieldOffset(f0.Key);
                    for (var k = 1; k < laneCount; k++)
                    {
                        var adj = bso is { } b ? staticLookup.FindStaticField(owner, b + k * laneBytes, context) : null;
                        adj ??= staticLookup.FindAdjacentStaticField(owner, f0.Key.Name, k, context);
                        if (adj is null || UnifiedMemoryFacts.FieldByteWidth(adj.Type, fields, context, pointerSize) != laneBytes)
                        {
                            return false;
                        }

                        lanes[k] = new SemanticExpression.Field(adj.Key, null, IsStatic: true, adj.Type, extIntr.Evidence);
                    }

                    return true;
                }
            }

            return false;
        }

        if (!TryExtractVectorLanes(vnArg, out var vnLanes)
            || !TryExtractVectorLanes(vmArg, out var vmLanes))
        {
            return false;
        }

        var outLanes = new SemanticExpression[laneCount];
        var allFloat = true;
        for (var k = 0; k < laneCount; k++)
        {
            var srcIdx = k + laneShift;
            outLanes[k] = srcIdx < laneCount ? vnLanes[srcIdx] : vmLanes[srcIdx - laneCount];
            if (outLanes[k].Type is not TypeConstraint.Float)
            {
                allFloat = false;
            }
        }

        TypeConstraint vecType = allFloat
            ? new TypeConstraint.Float(128, extIntr.Evidence)
            : new TypeConstraint.Integer(128, Signedness.Unsigned, extIntr.Evidence);
        var i32 = new TypeConstraint.Integer(32, Signedness.Signed, extIntr.Evidence);
        SemanticExpression acc = new SemanticExpression.Constant(0UL, vecType, extIntr.Evidence);
        for (var k = 0; k < laneCount; k++)
        {
            acc = new SemanticExpression.RuntimeIntrinsic(
                "insert.compound_part",
                [acc, new SemanticExpression.Constant((long)k, i32, extIntr.Evidence), outLanes[k]],
                vecType,
                extIntr.Evidence)
            {
                AccessWidth = laneBytes
            };
        }

        foldedExt = acc;
        return true;
    }

    private static bool DestinationHasSubsequentField(
        SemanticExpression dstBaseExpr,
        long dstDisp,
        int afterByte,
        int totalBytes,
        JointAnalysisState state,
        IInstanceFieldLookup fields,
        TypeKey context,
        int pointerSize)
    {
        if (state.TryResolveAddress(dstBaseExpr, out var lin) && lin.Kind == LinearAddressKind.HeapObject)
        {
            var owner = lin.ElementType;
            if ((owner is null || string.IsNullOrEmpty(owner.Value.Name))
                && lin.RootId >= 0
                && state.SingleDefinitions.TryGetValue(lin.RootId, out var def)
                && def is SemanticExpression.NewObject created)
            {
                owner = created.ObjectType;
            }

            if (owner is { } cls && !string.IsNullOrEmpty(cls.Name))
            {
                var baseOff = lin.Offset + dstDisp;
                for (var b = afterByte; b < totalBytes; b += 4)
                {
                    if (fields.FindInstanceField(cls, baseOff + b, context) is not null)
                    {
                        return true;
                    }
                }
            }
        }

        var peeled = JointAnalysisState.PeelAddressCasts(dstBaseExpr);
        TypeKey? vtOpt = peeled.Type switch
        {
            TypeConstraint.ManagedValue { Type: var vt } => vt,
            TypeConstraint.ManagedByRef { Type: { } brt } when fields.IsValueType(brt, context) == true => brt,
            _ => null
        };
        if (vtOpt is { } vOwner)
        {
            for (var b = afterByte; b < totalBytes; b += 4)
            {
                if (fields.FindInstanceField(vOwner, dstDisp + b, context) is not null)
                {
                    return true;
                }
            }
        }

        _ = pointerSize;
        return false;
    }

    private static bool TryFindAnyFieldOffset(
        IInstanceFieldLookup fields,
        TypeKey owner,
        string fieldName,
        TypeKey context,
        int pointerSize,
        out long offset)
    {
        if (fields.ValueTypeInstanceFields(owner, context) is { } vtFields)
        {
            var hit = vtFields.FirstOrDefault(f => string.Equals(f.Key.Name, fieldName, StringComparison.Ordinal));
            if (hit is not null && hit.Key.Name is not null)
            {
                offset = hit.Offset;
                return true;
            }
        }

        var startProbe = fields.IsValueType(owner, context) == true ? 0 : pointerSize * 2;
        for (var probe = startProbe; probe <= 512; probe += 4)
        {
            if (fields.FindInstanceField(owner, probe, context) is { } fb
                && string.Equals(fb.Key.Name, fieldName, StringComparison.Ordinal))
            {
                offset = probe;
                return true;
            }
        }

        offset = 0;
        return false;
    }

    private static (SemanticMethod Method, int Folded) DecomposeResidualSubStruct16ByteCopies(
        SemanticMethod method,
        IInstanceFieldLookup lookup)
    {
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup);
        if (pointerSize != 8)
        {
            return (method, 0);
        }

        var context = method.Method.DeclaringType;
        var singleDefs = SemanticDefinitions.Collect(method);
        var totalUses = new Dictionary<int, int>();
        var storeUses = new Dictionary<int, List<(int BlockId, int StmtIdx, SemanticStatement.StoreIntrinsic Store, SemanticExpression DstBase, long DstDisp)>>();
        var loadDefs = new Dictionary<int, (int BlockId, int StmtIdx, SemanticExpression.Local Target, SemanticExpression.RuntimeIntrinsic Load, SemanticExpression SrcBase, long SrcDisp)>();

        foreach (var blk in method.Blocks)
        {
            for (var si = 0; si < blk.Statements.Length; si++)
            {
                var stmt = blk.Statements[si];
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local defLoc, Value: var rhs })
                {
                    foreach (var n in SemanticExpressionWalk.All(rhs))
                    {
                        if (n is SemanticExpression.Local l)
                        {
                            totalUses[l.Id] = totalUses.GetValueOrDefault(l.Id) + 1;
                        }
                    }

                    var peeledRhs = rhs;
                    while (peeledRhs is SemanticExpression.Unary { Operator: "cast" or "bit_cast", Operand: var innerOp })
                    {
                        peeledRhs = innerOp;
                    }

                    if (singleDefs.ContainsKey(defLoc.Id)
                        && defLoc.Type is not TypeConstraint.ManagedValue
                            or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "IntPtr" or "UIntPtr" } }
                        && peeledRhs is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: var lArgs } ld
                        && !FrameByteIntervals.IsVolatileOrAcquireLoad(ld)
                        && ld.AccessWidth is 0 or 16
                        && TrySplitLoadAddressOperands(lArgs, singleDefs, out var sBase, out var sDisp))
                    {
                        loadDefs[defLoc.Id] = (blk.Id, si, defLoc, ld, sBase, sDisp);
                    }

                    continue;
                }

                foreach (var root in SemanticExpressionWalk.Roots(stmt))
                {
                    foreach (var n in SemanticExpressionWalk.All(root))
                    {
                        if (n is SemanticExpression.Local l)
                        {
                            totalUses[l.Id] = totalUses.GetValueOrDefault(l.Id) + 1;
                        }
                    }
                }

                if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.compound", Arguments: var stArgs } st
                    && st.AccessWidth is 0 or 16
                    && FrameByteIntervals.ValueOperandCount(st) == 1
                    && stArgs.Length is 2 or 3)
                {
                    var valOp = stArgs[0];
                    while (valOp is SemanticExpression.Unary { Operator: "cast" or "bit_cast", Operand: var vInner })
                    {
                        valOp = vInner;
                    }

                    if (valOp is SemanticExpression.Local valLoc)
                    {
                        long dDisp = 0;
                        if (stArgs.Length == 2 || SymbolicAddressLattice.TryEvaluateConstantInt64(stArgs[2], singleDefs, out dDisp))
                        {
                            if (!storeUses.TryGetValue(valLoc.Id, out var list))
                            {
                                storeUses[valLoc.Id] = list = [];
                            }

                            list.Add((blk.Id, si, st, stArgs[1], dDisp));
                        }
                    }
                }
            }
        }

        if (loadDefs.Count == 0)
        {
            return (method, 0);
        }

        var nextLocal = SemanticMethodWalk.AllExpressions(method)
            .OfType<SemanticExpression.Local>()
            .Select(l => l.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;

        var blockRewrites = new Dictionary<(int BlockId, int StmtIdx), ImmutableArray<SemanticStatement>>();
        var decomposed = 0;

        foreach (var (locId, defInfo) in loadDefs)
        {
            var useCount = totalUses.GetValueOrDefault(locId);
            if (useCount <= 0
                || !storeUses.TryGetValue(locId, out var uses)
                || uses.Count != useCount)
            {
                continue;
            }

            if (!TryResolveStructWindowLeafSpans(defInfo.SrcBase, defInfo.SrcDisp, 16, singleDefs, null, lookup, context, pointerSize, out var structVt, out var relBase, out var windowLeaves)
                && !uses.Any(u => TryResolveStructWindowLeafSpans(u.DstBase, u.DstDisp, 16, singleDefs, null, lookup, context, pointerSize, out structVt, out relBase, out windowLeaves)))
            {
                continue;
            }

            if (windowLeaves.Count == 0
                || lookup.UnboxedInstanceSize(structVt, context) is <= 16)
            {
                continue;
            }

            var i64 = new TypeConstraint.Integer(64, Signedness.Signed, defInfo.Load.Evidence);
            var loadStmts = ImmutableArray.CreateBuilder<SemanticStatement>(windowLeaves.Count);
            var temps = new List<(int RelOffset, int Width, TypeConstraint Type, SemanticExpression.Local Temp)>(windowLeaves.Count);
            var validAll = true;
            foreach (var leaf in windowLeaves)
            {
                if (leaf.ByteWidth is not (1 or 2 or 4 or 8))
                {
                    validAll = false;
                    break;
                }

                var relIn16 = leaf.Offset - relBase;
                var tmp = new SemanticExpression.Local(nextLocal++, null, leaf.Type, defInfo.Target.Evidence);
                var ld = new SemanticExpression.RuntimeIntrinsic(
                    "load.unknown",
                    [defInfo.SrcBase, new SemanticExpression.Constant(defInfo.SrcDisp + relIn16, i64, defInfo.Load.Evidence)],
                    leaf.Type,
                    defInfo.Load.Evidence)
                {
                    AccessWidth = leaf.ByteWidth
                };
                loadStmts.Add(new SemanticStatement.Assign(tmp, ld, defInfo.Load.Evidence));
                temps.Add((relIn16, leaf.ByteWidth, leaf.Type, tmp));
            }

            if (!validAll)
            {
                continue;
            }

            blockRewrites[(defInfo.BlockId, defInfo.StmtIdx)] = loadStmts.ToImmutable();
            foreach (var u in uses)
            {
                var stBuilder = ImmutableArray.CreateBuilder<SemanticStatement>(temps.Count);
                var stI64 = new TypeConstraint.Integer(64, Signedness.Signed, u.Store.Evidence);
                foreach (var item in temps)
                {
                    if (u.DstBase is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var dstMv } } dstLoc
                        && TryProjectInstanceLeafField(dstLoc, dstMv, u.DstDisp + item.RelOffset, item.Width, u.Store.Evidence, lookup, context, pointerSize, out var dstFieldExpr)
                        && BitSliceAlgebra.IsTypeCompatibleOrAdaptable(item.Temp, dstFieldExpr.Type, u.Store.Evidence, pointerSize, out var adVal))
                    {
                        stBuilder.Add(new SemanticStatement.Assign(dstFieldExpr, adVal, u.Store.Evidence));
                    }
                    else
                    {
                        stBuilder.Add(new SemanticStatement.StoreIntrinsic(
                            "store.unknown",
                            [item.Temp, u.DstBase, new SemanticExpression.Constant(u.DstDisp + item.RelOffset, stI64, u.Store.Evidence)],
                            u.Store.Evidence)
                        {
                            AccessWidth = item.Width,
                            ValueCount = 1
                        });
                    }
                }

                blockRewrites[(u.BlockId, u.StmtIdx)] = stBuilder.ToImmutable();
            }

            decomposed++;
        }

        if (decomposed == 0)
        {
            return (method, 0);
        }

        var updatedBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var blk in method.Blocks)
        {
            if (!blockRewrites.Keys.Any(k => k.BlockId == blk.Id))
            {
                continue;
            }

            var b = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length + 4);
            for (var si = 0; si < blk.Statements.Length; si++)
            {
                if (blockRewrites.TryGetValue((blk.Id, si), out var repl))
                {
                    b.AddRange(repl);
                }
                else
                {
                    b.Add(blk.Statements[si]);
                }
            }

            updatedBlocks[blk.Id] = blk with { Statements = b.ToImmutable() };
        }

        return (IncrementalJointWorklist.ReplaceBlocksPreservingMetadata(method, updatedBlocks), decomposed);
    }

    private static bool TryResolveStructWindowLeafSpans(
        SemanticExpression baseExpr,
        long disp,
        int windowBytes,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        JointAnalysisState? state,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        int pointerSize,
        out TypeKey structVt,
        out int relStart,
        out List<BitSliceAlgebra.ResolvedFieldSpan> windowLeaves)
    {
        structVt = default;
        relStart = 0;
        windowLeaves = [];
        if (lookup is null)
        {
            return false;
        }

        var cur = JointAnalysisState.PeelAddressCasts(baseExpr);
        long extra = disp;
        for (var step = 0; step < 6; step++)
        {
            if (cur is SemanticExpression.Binary { Operator: "+" or "-", Left: var bl, Right: var br } bin)
            {
                if (SymbolicAddressLattice.TryEvaluateConstantInt64(br, singleDefs, out var cDelta))
                {
                    extra += bin.Operator == "-" ? -cDelta : cDelta;
                    cur = JointAnalysisState.PeelAddressCasts(bl);
                    continue;
                }

                if (bin.Operator == "+" && SymbolicAddressLattice.TryEvaluateConstantInt64(bl, singleDefs, out var cDeltaL))
                {
                    extra += cDeltaL;
                    cur = JointAnalysisState.PeelAddressCasts(br);
                    continue;
                }
            }

            if (cur is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.PtrAdd or SemanticIntrinsicKind.PtrSubtract, Arguments: [var p0, var p1] } ptrIntr)
            {
                if (SymbolicAddressLattice.TryEvaluateConstantInt64(p1, singleDefs, out var pDelta))
                {
                    extra += ptrIntr.Kind == SemanticIntrinsicKind.PtrSubtract ? -pDelta : pDelta;
                    cur = JointAnalysisState.PeelAddressCasts(p0);
                    continue;
                }

                if (ptrIntr.Kind == SemanticIntrinsicKind.PtrAdd && SymbolicAddressLattice.TryEvaluateConstantInt64(p0, singleDefs, out var pDelta0))
                {
                    extra += pDelta0;
                    cur = JointAnalysisState.PeelAddressCasts(p1);
                    continue;
                }
            }

            break;
        }

        TypeKey? foundVt = cur.Type switch
        {
            TypeConstraint.ManagedValue { Type: var mvt } when !BitSliceAlgebra.IsPrimitiveSystemValueType(mvt) => mvt,
            TypeConstraint.ManagedByRef { Type: { } bvt } when !BitSliceAlgebra.IsPrimitiveSystemValueType(bvt) && lookup.IsValueType(bvt, context) == true => bvt,
            _ => null
        };
        long resolvedRel = extra;

        if (foundVt is null && ManagedArrayType.IsSingleDimensional(cur.Type)
            && ManagedArrayType.TryElement(cur.Type, out var dirArrElem)
            && ArrayAddressing.RefineValueElement(dirArrElem, lookup, context) is TypeConstraint.ManagedValue { Type: var dirElemVt }
            && lookup.UnboxedInstanceSize(dirElemVt, context) is > 0 and var dirElemSz)
        {
            var vecOff = ManagedArrayType.LayoutFor(pointerSize).VectorOffset;
            if (extra >= vecOff)
            {
                foundVt = dirElemVt;
                resolvedRel = (extra - vecOff) % dirElemSz;
            }
        }

        if (foundVt is null)
        {
            var unwrapped = cur is SemanticExpression.Local cLoc && singleDefs.TryGetValue(cLoc.Id, out var cDef)
                ? JointAnalysisState.PeelAddressCasts(cDef)
                : cur;
            if (unwrapped is SemanticExpression.Binary { Operator: "+", Left: var aLeft, Right: var aRight })
            {
                var arrCandidate = JointAnalysisState.PeelAddressCasts(aLeft);
                if (!ManagedArrayType.IsSingleDimensional(arrCandidate.Type))
                {
                    arrCandidate = JointAnalysisState.PeelAddressCasts(aRight);
                }

                if (ManagedArrayType.IsSingleDimensional(arrCandidate.Type)
                    && ManagedArrayType.TryElement(arrCandidate.Type, out var rawElem)
                    && ArrayAddressing.RefineValueElement(rawElem, lookup, context) is TypeConstraint.ManagedValue { Type: var elemVt }
                    && lookup.UnboxedInstanceSize(elemVt, context) is > 0 and var elemSz)
                {
                    var vecOff = ManagedArrayType.LayoutFor(pointerSize).VectorOffset;
                    if (extra >= vecOff)
                    {
                        foundVt = elemVt;
                        resolvedRel = (extra - vecOff) % elemSz;
                    }
                }
            }
        }

        if (foundVt is null
            && state is not null
            && state.TryResolveAddress(baseExpr, out var lin)
            && lin.Kind == LinearAddressKind.HeapObject
            && lin.ElementType is { } heapElem)
        {
            if (ManagedArrayType.IsSingleDimensional(new TypeConstraint.ManagedReference(heapElem, EvidenceSet.Empty))
                && ManagedArrayType.TryElement(new TypeConstraint.ManagedReference(heapElem, EvidenceSet.Empty), out var hRawElem)
                && ArrayAddressing.RefineValueElement(hRawElem, lookup, context) is TypeConstraint.ManagedValue { Type: var hElemVt }
                && lookup.UnboxedInstanceSize(hElemVt, context) is > 0 and var hElemSz)
            {
                var vecOff = ManagedArrayType.LayoutFor(pointerSize).VectorOffset;
                var total = lin.Offset + disp;
                if (total >= vecOff)
                {
                    foundVt = hElemVt;
                    resolvedRel = (total - vecOff) % hElemSz;
                }
            }
            else if (!BitSliceAlgebra.IsPrimitiveSystemValueType(heapElem)
                && heapElem is not { Namespace: "System", Name: "Object" or "String" or "Array" })
            {
                var total = lin.Offset + disp;
                if (lookup.FindInstanceField(heapElem, total, context) is { Type: TypeConstraint.ManagedValue { Type: var fVt } }
                    && !BitSliceAlgebra.IsPrimitiveSystemValueType(fVt))
                {
                    foundVt = fVt;
                    resolvedRel = 0;
                }
                else
                {
                    for (var back = 4; back <= 128 && total - back >= pointerSize * 2; back += 4)
                    {
                        if (lookup.FindInstanceField(heapElem, total - back, context) is { Type: TypeConstraint.ManagedValue { Type: var encVt } }
                            && lookup.UnboxedInstanceSize(encVt, context) is > 0 and var encSz
                            && back < encSz)
                        {
                            foundVt = encVt;
                            resolvedRel = back;
                            break;
                        }
                    }
                }
            }
        }

        if (foundVt is not { } vt || resolvedRel < 0 || resolvedRel > int.MaxValue - windowBytes)
        {
            return false;
        }

        var allLeaves = BitSliceAlgebra.ResolveValueTypeFieldSpans(vt, lookup, context, pointerSize);
        if (allLeaves.IsDefaultOrEmpty)
        {
            return false;
        }

        structVt = vt;
        relStart = (int)resolvedRel;
        var winEnd = relStart + windowBytes;
        foreach (var leaf in allLeaves)
        {
            if (leaf.Offset >= relStart && leaf.Offset + leaf.ByteWidth <= winEnd)
            {
                windowLeaves.Add(leaf);
            }
            else if (leaf.Offset < winEnd && relStart < leaf.Offset + leaf.ByteWidth)
            {
                // 半跨叶子字段时不安全拆解
                windowLeaves.Clear();
                return false;
            }
        }

        return true;
    }

    private static (SemanticMethod Method, int Hoisted) PreHoistNonRepeatableCompoundFrameStores(
        SemanticMethod method,
        JointAnalysisState state)
    {
        var pointerSize = state.AbiDescriptor.PointerSize;
        var fields = state.Fields;
        var context = method.Method.DeclaringType;
        var compoundReadIntervals = new Dictionary<int, List<ByteInterval>>();

        foreach (var blk in method.Blocks)
        {
            foreach (var stmt in blk.Statements)
            {
                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: var lcArgs } lc
                        && !FrameByteIntervals.IsVolatileOrAcquireLoad(lc)
                        && TrySplitLoadAddressOperands(lcArgs, state.SingleDefinitions, out var lcBase, out var lcDisp)
                        && state.TryResolveAddress(lcBase, out var lcLin)
                        && lcLin.Kind == LinearAddressKind.StaticFrame)
                    {
                        var rW = lc.AccessWidth > 0 ? lc.AccessWidth : pointerSize * 2;
                        if (!compoundReadIntervals.TryGetValue(lcLin.RootId, out var list))
                        {
                            compoundReadIntervals[lcLin.RootId] = list = [];
                        }

                        list.Add(new ByteInterval(lcLin.Offset + lcDisp, rW));
                    }
                }
            }
        }

        if (compoundReadIntervals.Count == 0)
        {
            return (method, 0);
        }

        var nextLocal = SemanticMethodWalk.AllExpressions(method)
            .OfType<SemanticExpression.Local>()
            .Select(l => l.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;

        var hoisted = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var blk in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? builder = null;
            for (var si = 0; si < blk.Statements.Length; si++)
            {
                var stmt = blk.Statements[si];
                if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
                    && TrySplitSingleValueStoreOperands(store, state.SingleDefinitions, out var storedVal, out var addrBase, out var disp)
                    && !PartitionByteStoreMap.IsRepeatableForwardExpression(storedVal)
                    && storedVal.Type is not TypeConstraint.Unknown
                    && !SemanticExpressionWalk.All(storedVal).Any(n => n is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" or "arm64.mrs" }
                        || (n is SemanticExpression.RuntimeIntrinsic ri && ri.Name.StartsWith("arm64.mrs.", StringComparison.Ordinal)))
                    && state.TryResolveAddress(addrBase, out var sLin)
                    && sLin.Kind == LinearAddressKind.StaticFrame
                    && compoundReadIntervals.TryGetValue(sLin.RootId, out var cIntervals))
                {
                    var sBytes = store.AccessWidth > 0
                        ? store.AccessWidth
                        : BitSliceAlgebra.EstimateByteWidth(storedVal.Type, fields, context, pointerSize) ?? pointerSize;
                    var writeSpan = new ByteInterval(sLin.Offset + disp, Math.Max(sBytes, 1));
                    if (cIntervals.Any(ci => ci.Overlaps(writeSpan)))
                    {
                        if (builder is null)
                        {
                            builder = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length + 2);
                            for (var k = 0; k < si; k++) builder.Add(blk.Statements[k]);
                        }

                        var tmp = new SemanticExpression.Local(nextLocal++, null, storedVal.Type, store.Evidence);
                        builder.Add(new SemanticStatement.Assign(tmp, storedVal, store.Evidence));
                        builder.Add(store with { Arguments = store.Arguments.SetItem(0, tmp) });
                        hoisted++;
                        continue;
                    }
                }

                builder?.Add(stmt);
            }

            if (builder is not null)
            {
                rewritten[blk.Id] = blk with { Statements = builder.ToImmutable() };
            }
        }

        return hoisted == 0
            ? (method, 0)
            : (IncrementalJointWorklist.ReplaceBlocksPreservingMetadata(method, rewritten), hoisted);
    }

    private static Dictionary<int, List<ByteInterval>> CollectAllStaticFrameWriteSpans(
        SemanticMethod method,
        JointAnalysisState state,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize)
    {
        var map = new Dictionary<int, List<ByteInterval>>();
        void AddWrite(int rootId, long off, int len)
        {
            if (!map.TryGetValue(rootId, out var list))
            {
                map[rootId] = list = [];
            }

            list.Add(len > 0 ? new ByteInterval(off, len) : ByteInterval.Any);
        }

        foreach (var blk in method.Blocks)
        {
            foreach (var stmt in blk.Statements)
            {
                if (stmt is SemanticStatement.StoreIntrinsic store)
                {
                    if (TrySplitSingleValueStoreOperands(store, state.SingleDefinitions, out var sv, out var sb, out var sd)
                        && state.TryResolveAddress(sb, out var sl)
                        && sl.Kind == LinearAddressKind.StaticFrame)
                    {
                        var defW = store.Name == "store.compound" ? pointerSize * 2 : pointerSize;
                        var w = store.AccessWidth > 0 ? store.AccessWidth : BitSliceAlgebra.EstimateByteWidth(sv.Type, fields, context, pointerSize) ?? defW;
                        AddWrite(sl.RootId, sl.Offset + sd, w);
                    }
                    else if (pointerSize == 8
                        && TrySplitTwoValueCompoundStoreOperands(store, state.SingleDefinitions, out var cv0, out var cv1, out var cb, out var cd, allow32ByteSimdPair: true)
                        && state.TryResolveAddress(cb, out var cl)
                        && cl.Kind == LinearAddressKind.StaticFrame)
                    {
                        var lw = InferTwoValueCompoundLaneWidth(store, cv0, cv1, state.SingleDefinitions, fields, context, pointerSize);
                        AddWrite(cl.RootId, cl.Offset + cd, lw * 2);
                    }
                    else if (store.Arguments.Length >= 2)
                    {
                        var vc = FrameByteIntervals.ValueOperandCount(store);
                        var bIdx = vc > 0 && vc < store.Arguments.Length ? vc : 1;
                        if (state.TryResolveAddress(store.Arguments[bIdx], out var ul) && ul.Kind == LinearAddressKind.StaticFrame)
                        {
                            AddWrite(ul.RootId, 0, 0);
                        }
                    }
                }
                else if (TryMatchBlockMemoryWrite(stmt, state, fields, context, pointerSize, out var bd, out var blen, out _, out _)
                    && bd.Kind == LinearAddressKind.StaticFrame)
                {
                    AddWrite(bd.RootId, bd.Offset, blen);
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.Call { StructureReturn: { } sr, Type: var ct }
                        && state.TryResolveAddress(sr, out var srl)
                        && srl.Kind == LinearAddressKind.StaticFrame)
                    {
                        var sw = BitSliceAlgebra.EstimateByteWidth(ct, fields, context, pointerSize) ?? 0;
                        AddWrite(srl.RootId, srl.Offset, sw);
                    }
                }
            }
        }

        return map;
    }

    private static bool TryReplayCompoundSliceToNonFrameDestination(
        SemanticStatement stmt,
        PartitionByteStoreMap activeMap,
        JointAnalysisState state,
        Dictionary<(LinearAddressKind Kind, int RootId), List<ByteInterval>> escapedFrameIntervals,
        Dictionary<int, List<ByteInterval>> allStaticFrameWrites,
        out ImmutableArray<SemanticStatement> replayedStatements)
    {
        replayedStatements = default;
        var pointerSize = state.AbiDescriptor.PointerSize;
        if (pointerSize != 8 || stmt is not SemanticStatement.StoreIntrinsic { Name: "store.compound" } store)
        {
            return false;
        }

        var fields = state.Fields;
        var context = state.Method.Method.DeclaringType;

        bool TryExtractLaneSlice(
            SemanticExpression laneExpr,
            int laneWidth,
            out List<PartitionByteStoreMap.ByteStoreEntry> slice,
            out LinearAddress? inlineFrameSrc)
        {
            slice = null!;
            inlineFrameSrc = null;
            var peeled = laneExpr;
            while (peeled is SemanticExpression.Unary { Operator: "cast" or "bit_cast", Operand: var inner })
            {
                peeled = inner;
            }

            if (peeled is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: var lcArgs } lcIntr
                && !FrameByteIntervals.IsVolatileOrAcquireLoad(lcIntr)
                && TrySplitLoadAddressOperands(lcArgs, state.SingleDefinitions, out var lcBase, out var lcDisp)
                && state.TryResolveAddress(lcBase, out var lcLin)
                && lcLin.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca
                && !OverlapsEscapedFrameInterval(escapedFrameIntervals, lcLin with { Offset = lcLin.Offset + lcDisp }, laneWidth))
            {
                var srcAddr = lcLin with { Offset = lcLin.Offset + lcDisp };
                if (activeMap.CaptureRelativeSlice(srcAddr, laneWidth) is { Count: > 0 } cap)
                {
                    slice = cap;
                    inlineFrameSrc = srcAddr;
                    return true;
                }
            }

            if (peeled is SemanticExpression.Local loc
                && activeMap.TryGetCompoundLocalSlice(loc.Id, out var snapW, out var saved)
                && snapW == laneWidth
                && saved.Count > 0)
            {
                slice = saved;
                if (state.SingleDefinitions.TryGetValue(loc.Id, out var locDef)
                    && locDef is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: var dArgs }
                    && TrySplitLoadAddressOperands(dArgs, state.SingleDefinitions, out var dBase, out var dDisp)
                    && state.TryResolveAddress(dBase, out var dLin)
                    && dLin.Kind == LinearAddressKind.StaticFrame)
                {
                    inlineFrameSrc = dLin with { Offset = dLin.Offset + dDisp };
                }

                return true;
            }

            var unwrappedVec = peeled is SemanticExpression.Local vLoc && state.SingleDefinitions.TryGetValue(vLoc.Id, out var vDef)
                ? vDef
                : peeled;
            while (unwrappedVec is SemanticExpression.Unary { Operator: "cast" or "bit_cast", Operand: var uInner })
            {
                unwrappedVec = uInner;
            }

            if (UnifiedMemoryFacts.IsZeroOrDefaultExpression(peeled) || UnifiedMemoryFacts.IsZeroOrDefaultExpression(unwrappedVec))
            {
                var zConst = new SemanticExpression.Constant(
                    0L,
                    new TypeConstraint.Integer(64, Signedness.Signed, store.Evidence, IsZeroLiteral: true),
                    store.Evidence);
                slice = [new PartitionByteStoreMap.ByteStoreEntry(new ByteInterval(0, laneWidth), zConst, IsZeroFill: true, ValueSliceOffset: 0)];
                return true;
            }

            if (unwrappedVec is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "insert.compound_part" or "insert.register_lane" or "ssa.piece"
                        or "arm64.lane_splat" or "arm64.dup" or "arm64.ext"
                })
            {
                var lifted = BitSliceAlgebra.Lift(unwrappedVec, state.SingleDefinitions, fields, context, pointerSize);
                if (lifted.ByteWidth > 0 && lifted.ByteWidth <= laneWidth && TryConvertBitSliceToStoreEntries(lifted, out var vecEntries))
                {
                    if (lifted.ByteWidth < laneWidth
                        && unwrappedVec is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "insert.register_lane" }
                        && IsZeroRootedInsertChain(unwrappedVec, state.SingleDefinitions))
                    {
                        var padZ = new SemanticExpression.Constant(
                            0L,
                            new TypeConstraint.Integer(64, Signedness.Signed, store.Evidence, IsZeroLiteral: true),
                            store.Evidence);
                        vecEntries.Add(new PartitionByteStoreMap.ByteStoreEntry(
                            new ByteInterval(lifted.ByteWidth, laneWidth - lifted.ByteWidth),
                            padZ,
                            IsZeroFill: true,
                            ValueSliceOffset: 0));
                    }

                    if (vecEntries.Sum(e => e.Span.Length) == laneWidth
                        || vecEntries.Max(e => e.Span.End) <= laneWidth)
                    {
                        slice = vecEntries;
                        return true;
                    }
                }
            }

            return false;
        }

        bool IsZeroRootedInsertChain(SemanticExpression expr, IReadOnlyDictionary<int, SemanticExpression> defs, int depth = 0)
        {
            if (depth > 8) return false;
            var cur = expr is SemanticExpression.Local l && defs.TryGetValue(l.Id, out var d) ? d : expr;
            if (UnifiedMemoryFacts.IsZeroOrDefaultExpression(cur)) return true;
            return cur is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "insert.register_lane", Arguments: [var bVec, ..] }
                && IsZeroRootedInsertChain(bVec, defs, depth + 1);
        }

        bool TryConvertBitSliceToStoreEntries(
            BitSliceExpr bitExpr,
            out List<PartitionByteStoreMap.ByteStoreEntry> entries)
        {
            entries = [];
            return AppendPiece(0, bitExpr, entries);

            bool AppendPiece(int baseOff, BitSliceExpr piece, List<PartitionByteStoreMap.ByteStoreEntry> dst)
            {
                switch (piece)
                {
                    case BitSliceExpr.ConstBits cb when cb.ByteWidth > 0:
                    {
                        if (cb.Bits == 0)
                        {
                            var zC = new SemanticExpression.Constant(
                                0L,
                                new TypeConstraint.Integer(64, Signedness.Signed, store.Evidence, IsZeroLiteral: true),
                                store.Evidence);
                            dst.Add(new PartitionByteStoreMap.ByteStoreEntry(new ByteInterval(baseOff, cb.ByteWidth), zC, IsZeroFill: true));
                            return true;
                        }

                        if (cb.ByteWidth is 1 or 2 or 4 or 8)
                        {
                            var cType = new TypeConstraint.Integer(cb.ByteWidth * 8, Signedness.Unsigned, store.Evidence);
                            var cObj = cb.ByteWidth <= 4 ? (object)unchecked((int)cb.Bits) : unchecked((long)cb.Bits);
                            var cExpr = new SemanticExpression.Constant(cObj, cType, store.Evidence);
                            dst.Add(new PartitionByteStoreMap.ByteStoreEntry(new ByteInterval(baseOff, cb.ByteWidth), cExpr, IsZeroFill: false));
                            return true;
                        }

                        return false;
                    }

                    case BitSliceExpr.Whole whole when whole.ByteWidth > 0 && PartitionByteStoreMap.IsRepeatableForwardExpression(whole.Expression):
                        dst.Add(new PartitionByteStoreMap.ByteStoreEntry(new ByteInterval(baseOff, whole.ByteWidth), whole.Expression, IsZeroFill: false, ValueSliceOffset: 0));
                        return true;

                    case BitSliceExpr.Slice { Source: BitSliceExpr.Whole sw, ByteOffset: var sOff, ByteWidth: > 0 and var sW }
                        when PartitionByteStoreMap.IsRepeatableForwardExpression(sw.Expression):
                        dst.Add(new PartitionByteStoreMap.ByteStoreEntry(new ByteInterval(baseOff, sW), sw.Expression, IsZeroFill: false, ValueSliceOffset: sOff));
                        return true;

                    case BitSliceExpr.Concat concat:
                        foreach (var sub in concat.Pieces)
                        {
                            if (!AppendPiece(baseOff + sub.ByteOffset, sub.Expr, dst))
                            {
                                return false;
                            }
                        }
                        return true;

                    default:
                        return false;
                }
            }
        }

        SemanticExpression dstBase;
        long dstDisp;
        int totalWidth;
        var combinedEntries = new List<PartitionByteStoreMap.ByteStoreEntry>();
        var srcWindows = new List<(LinearAddress? Src, int RelShift, int Width)>();

        if (TrySplitSingleValueStoreOperands(store, state.SingleDefinitions, out var sv0, out var sBase, out var sDisp))
        {
            var w = store.AccessWidth > 0 ? store.AccessWidth : 16;
            if (w != 16 || (state.TryResolveAddress(sBase, out var sDstLin) && sDstLin.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca))
            {
                return false;
            }

            if (!TryExtractLaneSlice(sv0, 16, out var sl0, out var src0))
            {
                return false;
            }

            dstBase = sBase;
            dstDisp = sDisp;
            totalWidth = 16;
            combinedEntries.AddRange(sl0);
            srcWindows.Add((src0, 0, 16));
        }
        else if (TrySplitTwoValueCompoundStoreOperands(store, state.SingleDefinitions, out var cv0, out var cv1, out var cBase, out var cDisp, allow32ByteSimdPair: true))
        {
            var laneW = InferTwoValueCompoundLaneWidth(store, cv0, cv1, state.SingleDefinitions, fields, context, pointerSize);
            if (laneW != 16 || (state.TryResolveAddress(cBase, out var cDstLin) && cDstLin.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca))
            {
                return false;
            }

            if (!TryExtractLaneSlice(cv0, 16, out var sl0, out var src0)
                || !TryExtractLaneSlice(cv1, 16, out var sl1, out var src1))
            {
                return false;
            }

            dstBase = cBase;
            dstDisp = cDisp;
            totalWidth = 32;
            combinedEntries.AddRange(sl0);
            foreach (var e1 in sl1)
            {
                combinedEntries.Add(e1 with { Span = new ByteInterval(e1.Span.Start + 16, e1.Span.Length) });
            }

            srcWindows.Add((src0, 0, 16));
            srcWindows.Add((src1, 16, 16));
        }
        else
        {
            return false;
        }

        if (EvaluationEffects.AnyObservable(dstBase))
        {
            return false;
        }

        var hasDstStructWindow = TryResolveStructWindowLeafSpans(
            dstBase,
            dstDisp,
            totalWidth,
            state.SingleDefinitions,
            state,
            fields,
            context,
            pointerSize,
            out var dstStructVt,
            out var dstStructRelStart,
            out var dstWindowLeaves);

        // 验证字节完备性：
        // (1) 全窗口字节满覆盖；或
        // (2) 目标结构体窗口的所有叶子字段均被 `combinedEntries` 完整覆盖（空隙必为未承载数据的对齐填充字节）；或
        // (3) 源 StaticFrame 窗口内空隙字节在全方法范围内从未被任何写入触碰（即编译器栈帧未初始化填充 `undef`）。
        bool IsByteCovered(int relByte)
        {
            for (var i = 0; i < combinedEntries.Count; i++)
            {
                var sp = combinedEntries[i].Span;
                if (relByte >= sp.Start && relByte < sp.End)
                {
                    return true;
                }
            }

            return false;
        }

        var fullCovered = true;
        for (var b = 0; b < totalWidth; b++)
        {
            if (!IsByteCovered(b))
            {
                fullCovered = false;
                break;
            }
        }

        if (!fullCovered)
        {
            var leavesCovered = hasDstStructWindow && dstWindowLeaves.Count > 0;
            if (leavesCovered)
            {
                foreach (var lf in dstWindowLeaves)
                {
                    for (var b = lf.Offset - dstStructRelStart; b < lf.Offset - dstStructRelStart + lf.ByteWidth; b++)
                    {
                        if (!IsByteCovered(b))
                        {
                            leavesCovered = false;
                            break;
                        }
                    }

                    if (!leavesCovered) break;
                }
            }

            if (!leavesCovered)
            {
                var gapsAreStrictlyUnwrittenStackPadding = true;
                for (var b = 0; b < totalWidth; b++)
                {
                    if (IsByteCovered(b))
                    {
                        continue;
                    }

                    var win = srcWindows.FirstOrDefault(w => b >= w.RelShift && b < w.RelShift + w.Width);
                    if (win.Src is not { Kind: LinearAddressKind.StaticFrame } srcFrame
                        || !allStaticFrameWrites.TryGetValue(srcFrame.RootId, out var writes))
                    {
                        gapsAreStrictlyUnwrittenStackPadding = false;
                        break;
                    }

                    var absByte = new ByteInterval(srcFrame.Offset + (b - win.RelShift), 1);
                    if (writes.Any(wSpan => wSpan.IsUnknown || wSpan.Overlaps(absByte)))
                    {
                        gapsAreStrictlyUnwrittenStackPadding = false;
                        break;
                    }
                }

                if (!gapsAreStrictlyUnwrittenStackPadding)
                {
                    return false;
                }
            }
        }

        // 将部分截断的值类型条目（如 `MyCameraRotationX[4..16)`）或覆盖对齐填充字节的零写规整为精确原子标量/引用写
        var atomicWrites = new List<(int RelOffset, int Width, SemanticExpression Value)>();
        var ev = store.Evidence;
        foreach (var entry in combinedEntries)
        {
            var relOff = (int)entry.Span.Start;
            var relLen = entry.Span.Length;

            if (hasDstStructWindow)
            {
                var overlappingLeaves = dstWindowLeaves
                    .Where(lf => lf.Offset < dstStructRelStart + relOff + relLen && dstStructRelStart + relOff < lf.Offset + lf.ByteWidth)
                    .ToList();
                if (overlappingLeaves.Count == 0
                    && (entry.IsZeroFill || (entry.ValueSliceOffset == 0 && SemanticConstants.TryInt64(entry.Value, out _))))
                {
                    // 纯结构体对齐填充区的零/常量写（如 WwiseAudio `[2..8)`、`[25..32)` 与 MonoScriptData `[25..32)`），直接消解！
                    continue;
                }

                if (entry.IsZeroFill
                    && overlappingLeaves.Count > 0
                    && overlappingLeaves.All(lf => lf.Offset >= dstStructRelStart + relOff && lf.Offset + lf.ByteWidth <= dstStructRelStart + relOff + relLen))
                {
                    foreach (var lf in overlappingLeaves)
                    {
                        var zVal = UnifiedMemoryFacts.BuildZeroOrDefaultForType(lf.Type, fields, context, ev);
                        atomicWrites.Add((lf.Offset - dstStructRelStart, lf.ByteWidth, zVal));
                    }

                    continue;
                }

                if (!entry.IsZeroFill
                    && overlappingLeaves.Count > 0
                    && overlappingLeaves.Any(lf => lf.ByteWidth < relLen)
                    && overlappingLeaves.All(lf => lf.Offset >= dstStructRelStart + relOff && lf.Offset + lf.ByteWidth <= dstStructRelStart + relOff + relLen))
                {
                    var allSliced = true;
                    var tempLeafWrites = new List<(int RelOffset, int Width, SemanticExpression Value)>(overlappingLeaves.Count);
                    foreach (var lf in overlappingLeaves)
                    {
                        var sliceOffInEntry = entry.ValueSliceOffset + (lf.Offset - (dstStructRelStart + relOff));
                        if (!BitSliceAlgebra.TryExtractExpressionSlice(
                            entry.Value,
                            sliceOffInEntry,
                            lf.ByteWidth,
                            lf.Type,
                            ev,
                            state.SingleDefinitions,
                            fields,
                            context,
                            pointerSize,
                            out var lfVal))
                        {
                            allSliced = false;
                            break;
                        }

                        tempLeafWrites.Add((lf.Offset - dstStructRelStart, lf.ByteWidth, lfVal));
                    }

                    if (allSliced)
                    {
                        atomicWrites.AddRange(tempLeafWrites);
                        continue;
                    }
                }
            }

            if (!entry.IsZeroFill
                && fields is not null
                && entry.Value.Type is TypeConstraint.ManagedValue { Type: var srcMv }
                && !BitSliceAlgebra.IsPrimitiveSystemValueType(srcMv)
                && (entry.ValueSliceOffset != 0 || relLen != (BitSliceAlgebra.EstimateByteWidth(entry.Value.Type, fields, context, pointerSize) ?? relLen)))
            {
                var srcSpans = BitSliceAlgebra.ResolveValueTypeFieldSpans(srcMv, fields, context, pointerSize);
                var subExpanded = true;
                var tempSubs = new List<(int RelOffset, int Width, SemanticExpression Value)>();
                foreach (var sp in srcSpans)
                {
                    if (sp.Offset >= entry.ValueSliceOffset && sp.Offset + sp.ByteWidth <= entry.ValueSliceOffset + relLen)
                    {
                        if (BitSliceAlgebra.TryExtractExpressionSlice(
                            entry.Value,
                            sp.Offset,
                            sp.ByteWidth,
                            sp.Type,
                            ev,
                            state.SingleDefinitions,
                            fields,
                            context,
                            pointerSize,
                            out var extractedSub))
                        {
                            tempSubs.Add((relOff + (sp.Offset - entry.ValueSliceOffset), sp.ByteWidth, extractedSub));
                        }
                        else
                        {
                            subExpanded = false;
                            break;
                        }
                    }
                    else if (sp.Offset < entry.ValueSliceOffset + relLen && entry.ValueSliceOffset < sp.Offset + sp.ByteWidth)
                    {
                        subExpanded = false;
                        break;
                    }
                }

                if (subExpanded && tempSubs.Count > 0)
                {
                    atomicWrites.AddRange(tempSubs);
                    continue;
                }
            }

            if (entry.ValueSliceOffset != 0)
            {
                if (!BitSliceAlgebra.TryExtractExpressionSlice(
                    entry.Value,
                    entry.ValueSliceOffset,
                    relLen,
                    new TypeConstraint.Unknown(ev),
                    ev,
                    state.SingleDefinitions,
                    fields,
                    context,
                    pointerSize,
                    out var slicedExpr))
                {
                    return false;
                }

                atomicWrites.Add((relOff, relLen, slicedExpr));
                continue;
            }

            if (entry.IsZeroFill)
            {
                if (relLen is not (1 or 2 or 4 or 8))
                {
                    // 拆分为 8/4/2/1 对齐零写
                    var curOff = relOff;
                    var rem = relLen;
                    foreach (var stepW in new[] { 8, 4, 2, 1 })
                    {
                        while (rem >= stepW)
                        {
                            var zT = new TypeConstraint.Integer(stepW * 8, Signedness.Signed, ev, IsZeroLiteral: true);
                            var zC = new SemanticExpression.Constant(stepW <= 4 ? (object)0 : 0L, zT, ev);
                            atomicWrites.Add((curOff, stepW, zC));
                            curOff += stepW;
                            rem -= stepW;
                        }
                    }

                    continue;
                }

                var zeroT = new TypeConstraint.Integer(relLen * 8, Signedness.Signed, ev, IsZeroLiteral: true);
                var zeroC = new SemanticExpression.Constant(relLen <= 4 ? (object)0 : 0L, zeroT, ev);
                atomicWrites.Add((relOff, relLen, zeroC));
                continue;
            }

            atomicWrites.Add((relOff, relLen, entry.Value));
        }

        if (atomicWrites.Count == 0)
        {
            return false;
        }

        var i64Type = new TypeConstraint.Integer(64, Signedness.Signed, ev);
        var outBuilder = ImmutableArray.CreateBuilder<SemanticStatement>(atomicWrites.Count);
        foreach (var aw in atomicWrites)
        {
            if (fields is not null
                && dstBase is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var mvDst } } mvLoc
                && TryProjectInstanceLeafField(mvLoc, mvDst, dstDisp + aw.RelOffset, aw.Width, ev, fields, context, pointerSize, out var mvLeaf)
                && BitSliceAlgebra.IsTypeCompatibleOrAdaptable(aw.Value, mvLeaf.Type, ev, pointerSize, out var adaptedMv))
            {
                outBuilder.Add(new SemanticStatement.Assign(mvLeaf, adaptedMv, ev));
                continue;
            }

            outBuilder.Add(new SemanticStatement.StoreIntrinsic(
                "store.unknown",
                [aw.Value, dstBase, new SemanticExpression.Constant(dstDisp + aw.RelOffset, i64Type, ev)],
                ev)
            {
                AccessWidth = aw.Width,
                ValueCount = 1
            });
        }

        replayedStatements = outBuilder.ToImmutable();
        return true;
    }

    private static bool TryResolveHeapNestedLeafOrDirectField(
        SemanticExpression addrExpr,
        long extraOffset,
        int accessWidth,
        TypeConstraint accessType,
        JointAnalysisState state,
        IInstanceFieldLookup fields,
        Dictionary<int, TypeKey> allocatedTypes,
        long objectHeaderSize,
        TypeKey context,
        int pointerSize,
        EvidenceSet evidence,
        out SemanticExpression fieldExpr)
    {
        fieldExpr = default!;
        SemanticExpression? receiverExpr = null;
        TypeKey? ownerType = null;
        long totalOffset = 0;

        if (state.TryResolveAddress(addrExpr, out var linear) && linear.Kind == LinearAddressKind.HeapObject)
        {
            totalOffset = linear.Offset + extraOffset;
            ownerType = linear.ElementType;
            if ((ownerType is null || string.IsNullOrEmpty(ownerType.Value.Name)
                    || ownerType.Value is { Namespace: "System", Name: "Object" })
                && linear.RootId >= 0
                && allocatedTypes.TryGetValue(linear.RootId, out var allocType))
            {
                ownerType = allocType;
            }

            if (ownerType is { } resolvedOwner
                && !string.IsNullOrEmpty(resolvedOwner.Name)
                && resolvedOwner is not { Namespace: "System", Name: "Object" or "String" or "Array" }
                && !TryMaterializeHeapRootExpression(state, addrExpr, linear.RootId, resolvedOwner, out receiverExpr))
            {
                ownerType = null;
            }
        }

        if (ownerType is null || receiverExpr is null)
        {
            var cur = JointAnalysisState.PeelAddressCasts(addrExpr);
            long baked = extraOffset;
            for (var step = 0; step < 6; step++)
            {
                if (cur is SemanticExpression.Binary { Operator: "+" or "-", Left: var bl, Right: var br } bin)
                {
                    if (SymbolicAddressLattice.TryEvaluateConstantInt64(br, state.SingleDefinitions, out var d))
                    {
                        baked += bin.Operator == "-" ? -d : d;
                        cur = JointAnalysisState.PeelAddressCasts(bl);
                        continue;
                    }

                    if (bin.Operator == "+" && SymbolicAddressLattice.TryEvaluateConstantInt64(bl, state.SingleDefinitions, out var dl))
                    {
                        baked += dl;
                        cur = JointAnalysisState.PeelAddressCasts(br);
                        continue;
                    }
                }

                if (cur is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.PtrAdd or SemanticIntrinsicKind.PtrSubtract, Arguments: [var p0, var p1] } ptrIntr)
                {
                    if (SymbolicAddressLattice.TryEvaluateConstantInt64(p1, state.SingleDefinitions, out var pd))
                    {
                        baked += ptrIntr.Kind == SemanticIntrinsicKind.PtrSubtract ? -pd : pd;
                        cur = JointAnalysisState.PeelAddressCasts(p0);
                        continue;
                    }

                    if (ptrIntr.Kind == SemanticIntrinsicKind.PtrAdd && SymbolicAddressLattice.TryEvaluateConstantInt64(p0, state.SingleDefinitions, out var pd0))
                    {
                        baked += pd0;
                        cur = JointAnalysisState.PeelAddressCasts(p1);
                        continue;
                    }
                }

                break;
            }

            if (!EvaluationEffects.AnyObservable(cur)
                && cur.Type is TypeConstraint.ManagedReference { Type: { } exprOwner }
                && !string.IsNullOrEmpty(exprOwner.Name)
                && exprOwner is not { Namespace: "System", Name: "Object" or "String" or "Array" }
                && !ManagedArrayType.IsSingleDimensional(cur.Type))
            {
                ownerType = exprOwner;
                receiverExpr = cur;
                totalOffset = baked;
            }
        }

        if (ownerType is not { } owner
            || receiverExpr is null
            || string.IsNullOrEmpty(owner.Name)
            || owner is { Namespace: "System", Name: "Object" or "String" or "Array" }
            || totalOffset < objectHeaderSize)
        {
            return false;
        }

        bool CoversFieldLocal(TypeConstraint fieldType)
        {
            var width = BitSliceAlgebra.EstimateByteWidth(fieldType, fields, context, pointerSize);
            if (width is not > 0) return true;
            if (accessWidth > 0) return width == accessWidth;
            return fieldType is not TypeConstraint.ManagedValue { Type: var type }
                || BitSliceAlgebra.IsPrimitiveSystemValueType(type)
                || BitSliceAlgebra.EstimateByteWidth(accessType, fields, context, pointerSize) == width;
        }

        if (fields.FindInstanceField(owner, totalOffset, context) is { } direct && CoversFieldLocal(direct.Type))
        {
            fieldExpr = new SemanticExpression.Field(direct.Key, receiverExpr, IsStatic: false, direct.Type, evidence);
            return true;
        }

        if (totalOffset == objectHeaderSize
            && HasNoBaseInstanceFields(owner, fields, context)
            && fields.FindClassFieldByIndex(owner, 0, context) is { } firstField)
        {
            var adaptedType = SubstituteSingleClassGenericArgument(owner, firstField.Type);
            if (CoversFieldLocal(adaptedType))
            {
                fieldExpr = new SemanticExpression.Field(firstField.Key with { DeclaringType = owner }, receiverExpr, IsStatic: false, adaptedType, evidence);
                return true;
            }
        }

        var effectiveLeafWidth = accessWidth > 0
            ? accessWidth
            : (BitSliceAlgebra.EstimateByteWidth(accessType, fields, context, pointerSize) ?? 0);
        if (effectiveLeafWidth is 1 or 2 or 4 or 8
            && TryProjectInstanceLeafField(receiverExpr, owner, totalOffset, effectiveLeafWidth, evidence, fields, context, pointerSize, out var nestedLeaf))
        {
            fieldExpr = nestedLeaf;
            return true;
        }

        return false;
    }

    private static bool TryResolveHeapTwoValueCompoundStore(
        SemanticStatement.StoreIntrinsic store,
        JointAnalysisState state,
        IInstanceFieldLookup fields,
        Dictionary<int, TypeKey> allocatedTypes,
        long objectHeaderSize,
        TypeKey context,
        int pointerSize,
        out ImmutableArray<SemanticStatement> statements)
    {
        statements = default;
        if (pointerSize != 8
            || !TrySplitTwoValueCompoundStoreOperands(store, state.SingleDefinitions, out var v0, out var v1, out var baseExpr, out var disp))
        {
            return false;
        }

        var laneBytes = InferTwoValueCompoundLaneWidth(store, v0, v1, state.SingleDefinitions, fields, context, pointerSize);
        if (laneBytes is not (4 or 8))
        {
            return false;
        }

        // 16B 双零 `stp xzr, xzr, [this, #off]` 直接归并为 `this.structField = default`
        if (laneBytes == 8
            && UnifiedMemoryFacts.IsZeroOrDefaultExpression(v0)
            && UnifiedMemoryFacts.IsZeroOrDefaultExpression(v1)
            && TryResolveHeapNestedLeafOrDirectField(
                baseExpr,
                disp,
                16,
                new TypeConstraint.Unknown(store.Evidence),
                state,
                fields,
                allocatedTypes,
                objectHeaderSize,
                context,
                pointerSize,
                store.Evidence,
                out var whole16Field)
            && whole16Field.Type is TypeConstraint.ManagedValue)
        {
            var defVal = UnifiedMemoryFacts.BuildZeroOrDefaultForType(whole16Field.Type, fields, context, store.Evidence);
            statements = [new SemanticStatement.Assign(whole16Field, defVal, store.Evidence)];
            return true;
        }

        if (!TryResolveHeapNestedLeafOrDirectField(baseExpr, disp, laneBytes, v0.Type, state, fields, allocatedTypes, objectHeaderSize, context, pointerSize, store.Evidence, out var f0)
            || !TryResolveHeapNestedLeafOrDirectField(baseExpr, disp + laneBytes, laneBytes, v1.Type, state, fields, allocatedTypes, objectHeaderSize, context, pointerSize, store.Evidence, out var f1))
        {
            return false;
        }

        // 校验根接收者可安全重复求值（如 `this` / `Local` / `Parameter`）
        if (!PartitionByteStoreMap.IsRepeatableForwardExpression(f0) && f0 is SemanticExpression.Field { Receiver: { } r0 } && !IsRepeatableHeapReceiver(r0))
        {
            return false;
        }

        var val0ForAdapt = UnifiedMemoryFacts.IsZeroOrDefaultExpression(v0)
            ? UnifiedMemoryFacts.BuildZeroOrDefaultForType(f0.Type, fields, context, store.Evidence)
            : TruncateWideIntegerForNarrowLane(v0, laneBytes, store.Evidence);
        var val1ForAdapt = UnifiedMemoryFacts.IsZeroOrDefaultExpression(v1)
            ? UnifiedMemoryFacts.BuildZeroOrDefaultForType(f1.Type, fields, context, store.Evidence)
            : TruncateWideIntegerForNarrowLane(v1, laneBytes, store.Evidence);

        if (!BitSliceAlgebra.IsTypeCompatibleOrAdaptable(val0ForAdapt, f0.Type, store.Evidence, pointerSize, out var ad0)
            || !BitSliceAlgebra.IsTypeCompatibleOrAdaptable(val1ForAdapt, f1.Type, store.Evidence, pointerSize, out var ad1))
        {
            return false;
        }

        statements =
        [
            new SemanticStatement.Assign(f0, ad0, store.Evidence),
            new SemanticStatement.Assign(f1, ad1, store.Evidence)
        ];
        return true;
    }

    private static bool IsRepeatableHeapReceiver(SemanticExpression expr) =>
        expr switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Field { Receiver: { } inner } => IsRepeatableHeapReceiver(inner),
            _ => false
        };

    private static bool IsPureNonThrowingBlockCopyOperands(
        SemanticStatement stmt,
        bool isZero,
        SemanticExpression? unwrappedSrcVal)
    {
        if (stmt is not SemanticStatement.Expression { Value: var expr })
        {
            return false;
        }

        SemanticExpression? dst = null;
        SemanticExpression? src = null;
        SemanticExpression? len = null;
        switch (expr)
        {
            case SemanticExpression.Call { Arguments: [var c0, var c1, var c2] }:
                dst = c0;
                src = c1;
                len = c2;
                break;
            case SemanticExpression.RuntimeIntrinsic
            {
                MarksReference: false,
                StructureReturn: null,
                IsTailCall: false,
                Arguments: [var r0, var r1, var r2, .. var extraArgs]
            }:
                if (!extraArgs.IsEmpty)
                {
                    return false;
                }

                dst = r0;
                src = r1;
                len = r2;
                break;
            default:
                return false;
        }

        static bool IsStrictlyDiscardableOperand(SemanticExpression op)
        {
            if (!IsPureNonThrowingValueOperand(op))
            {
                return false;
            }

            foreach (var n in SemanticExpressionWalk.All(op))
            {
                if (n is SemanticExpression.ArrayElement)
                {
                    return false;
                }
            }

            return true;
        }

        if (!IsStrictlyDiscardableOperand(dst) || !IsStrictlyDiscardableOperand(len))
        {
            return false;
        }

        if (isZero)
        {
            return IsStrictlyDiscardableOperand(src);
        }

        return unwrappedSrcVal is not null
            ? IsPureNonThrowingValueOperand(unwrappedSrcVal) && IsStrictlyDiscardableOperand(src)
            : IsStrictlyDiscardableOperand(src);
    }

    private static ImmutableArray<SemanticExpression> ExtractRawBlockCopySourceOperand(SemanticStatement stmt) =>
        stmt switch
        {
            SemanticStatement.Expression { Value: SemanticExpression.Call { Arguments: [_, var cSrc, _] } } => [cSrc],
            SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Arguments: [_, var rSrc, _, ..] } } => [rSrc],
            _ => []
        };
}
