using System.Collections.Immutable;
using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

public static partial class FrameAndByteIntervalLattice
{
    /// <summary>
    /// 标量与结构体拆解栈帧槽直接提升（<c>mem2reg</c>，取代旧 <c>FrameSlotPromotion.Apply</c>）：
    /// <list type="number">
    /// <item>小端窄读规整：<c>(T)load.compound(frameAddr)</c> -&gt; <c>load.unknown(frameAddr, width = sizeof(T))</c>；</item>
    /// <item>同态字段拆解：当 <c>store.unknown(structVal, frameAddr)</c> 所在区间同时存在更窄子区间帧访问时，展开为逐叶字段标量帧写；</item>
    /// <item>固定偏移、无冲突重叠、未逃逸的标量栈帧槽 <c>[FrameCanonical + off, +width)</c> 直接提升为具名类型化 <c>Local</c>。</item>
    /// </list>
    /// </summary>
    public static SemanticMethod PromoteScalarAndStructFrameSlots(
        SemanticMethod method,
        ref int folded,
        IInstanceFieldLookup? lookup = null,
        IAbiLayoutClassifier? abi = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup, abi);
        var definitions = BuildEffectiveFrameDefinitions(method, SemanticDefinitions.Collect(method), pointerSize);

        // 0. 规整 `primLocal.m_value = rhs`（CLR 基元结构体偏移 0 伪字段写）为直接 `primLocal = rhs`
        var mValRewritten = 0;
        var mValBlocks = method.Blocks.Select(block => block with
        {
            Statements = [.. block.Statements.Select(stmt =>
            {
                if (stmt is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field
                        {
                            IsStatic: false,
                            Key: { Name: "m_value", DeclaringType: { Namespace: "System", Name: "Boolean" or "Byte" or "SByte" or "Int16" or "UInt16" or "Char" or "Int32" or "UInt32" or "Int64" or "UInt64" or "Single" or "Double" } },
                            Receiver: SemanticExpression.Local primLoc
                        },
                        Value: var mRhs
                    } mAssign)
                {
                    mValRewritten++;
                    var newRhs = mRhs is SemanticExpression.Constant mc && primLoc.Type is TypeConstraint.ManagedValue
                        ? mc with { Type = primLoc.Type }
                        : CoerceScalarToSlotType(mRhs, primLoc.Type, lookup, method.Method.DeclaringType, pointerSize, mAssign.Evidence);
                    return new SemanticStatement.Assign(primLoc, newRhs, mAssign.Evidence);
                }

                return stmt;
            })]
        }).ToList();
        if (mValRewritten > 0)
        {
            folded += mValRewritten;
            method = SemanticReachability.WithBlocks(method, mValBlocks);
            definitions = BuildEffectiveFrameDefinitions(method, SemanticDefinitions.Collect(method), pointerSize);
        }

        // 1. 规整 `(T)load.compound(frameAddr)` 及纯标量窄 `load.compound<f32>(frameAddr)` 为窄标量 `load.unknown`
        var laneExtractedLocals = new HashSet<int>();
        foreach (var st in method.Blocks.SelectMany(b => b.Statements))
        {
            if (st is SemanticStatement.StoreIntrinsic { Name: "store.compound", Arguments: var scValArgs } scSt
                && UnifiedMemoryFacts.StoreBaseIndex(scSt) is { } scBaseIdx)
            {
                for (var vi = 0; vi < scBaseIdx && vi < scValArgs.Length; vi++)
                {
                    if (scValArgs[vi] is SemanticExpression.Local wideValLoc)
                    {
                        laneExtractedLocals.Add(wideValLoc.Id);
                    }
                }
            }
            else if (st is SemanticStatement.StoreIntrinsic { Name: "store.unknown", AccessWidth: > 8, Arguments: [SemanticExpression.Local wideUnkLoc, ..] })
            {
                laneExtractedLocals.Add(wideUnkLoc.Id);
            }

            foreach (var node in SemanticExpressionWalk.All(st))
            {
                if (node is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound_part" or "load.register_lane" or "insert.compound_part" or "insert.register_lane",
                        Arguments: [SemanticExpression.Local pLoc, ..]
                    })
                {
                    laneExtractedLocals.Add(pLoc.Id);
                }
                else if (node is SemanticExpression.RuntimeIntrinsic { Name: var armName, Arguments: var armArgs }
                    && armName.StartsWith("arm64.", StringComparison.Ordinal))
                {
                    foreach (var aa in armArgs)
                    {
                        if (aa is SemanticExpression.Local armLoc)
                        {
                            laneExtractedLocals.Add(armLoc.Id);
                        }
                    }
                }
            }
        }

        var narrowedCount = 0;
        var narrowedBlocks = method.Blocks.Select(block => block with
        {
            Statements = [.. block.Statements.Select(stmt =>
            {
                if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.compound", Arguments: var scArgs } scStore
                    && UnifiedMemoryFacts.StoreBaseIndex(scStore) == 1
                    && scArgs.Length is 2 or 3
                    && UnifiedMemoryFacts.Width(scArgs[0].Type, pointerSize) is (1 or 2 or 4 or 8) and var scW
                    && TryCanonicalFrameOffset(scArgs[1..], definitions, pointerSize, out _))
                {
                    narrowedCount++;
                    return new SemanticStatement.StoreIntrinsic("store.unknown", scArgs, scStore.Evidence)
                    {
                        AccessWidth = scW
                    };
                }

                if (stmt is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local aTgt,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: var caArgs } caWide
                    } caAssign
                    && !laneExtractedLocals.Contains(aTgt.Id)
                    && caArgs.Length is 1 or 2
                    && (UnifiedMemoryFacts.Width(caWide.Type, pointerSize) ?? UnifiedMemoryFacts.Width(aTgt.Type, pointerSize)) is (1 or 2 or 4 or 8) and var cnw
                    && (caWide.AccessWidth == 0 || caWide.AccessWidth > cnw)
                    && TryCanonicalFrameOffset(caArgs, definitions, pointerSize, out _))
                {
                    var resolvedLoadType = caWide.Type is TypeConstraint.Unknown ? aTgt.Type : caWide.Type;
                    narrowedCount++;
                    return caAssign with
                    {
                        Value = new SemanticExpression.RuntimeIntrinsic("load.unknown", caWide.Arguments, resolvedLoadType, caWide.Evidence)
                        {
                            AccessWidth = cnw
                        }
                    };
                }

                return SemanticExpressionRewrite.Statement(stmt, expr =>
                {
                    if (expr is SemanticExpression.Unary
                        {
                            Operator: "cast" or "float_convert" or "bit_cast" or "truncate",
                            Type: var narrowType,
                            Operand: SemanticExpression.RuntimeIntrinsic { Name: ("load.compound" or "load.unknown") and var lKind, Arguments: var lArgs } wide
                        }
                        && lArgs.Length is 1 or 2
                        && UnifiedMemoryFacts.Width(narrowType, pointerSize) is (1 or 2 or 4 or 8) and var nw
                        && ((lKind == "load.compound" && (wide.AccessWidth > nw || (wide.AccessWidth == 0 && nw <= 4)))
                            || (lKind == "load.unknown" && wide.AccessWidth == 0 && wide.Type is TypeConstraint.Unknown))
                        && TryCanonicalFrameOffset(lArgs, definitions, pointerSize, out _))
                    {
                        narrowedCount++;
                        return new SemanticExpression.RuntimeIntrinsic("load.unknown", wide.Arguments, narrowType, wide.Evidence)
                        {
                            AccessWidth = nw
                        };
                    }

                    if (expr is SemanticExpression.Unary
                        {
                            Operator: "cast",
                            Type: TypeConstraint.ManagedValue { Type: var dirMvKey } dirMvType,
                            Operand: SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: var mvArgs, Type: TypeConstraint.Unknown } mvWide
                        }
                        && mvArgs.Length is 1 or 2
                        && lookup?.UnboxedInstanceSize(dirMvKey, method.Method.DeclaringType) is (> 0 and <= 16) and var dirMvW
                        && TryCanonicalFrameOffset(mvArgs, definitions, pointerSize, out _))
                    {
                        narrowedCount++;
                        return new SemanticExpression.RuntimeIntrinsic(dirMvW <= 8 ? "load.unknown" : "load.compound", mvWide.Arguments, dirMvType, mvWide.Evidence)
                        {
                            AccessWidth = dirMvW
                        };
                    }

                    return expr;
                });
            })]
        }).ToList();

        if (narrowedCount > 0)
        {
            folded += narrowedCount;
            method = SemanticReachability.WithBlocks(method, narrowedBlocks);
            definitions = BuildEffectiveFrameDefinitions(method, SemanticDefinitions.Collect(method), pointerSize);
        }

        var (afterSingleUseNarrow, singleUseNarrowCount) = NarrowSingleUseFrameCompoundLoads(method, definitions, pointerSize, lookup);
        if (singleUseNarrowCount > 0)
        {
            folded += singleUseNarrowCount;
            method = afterSingleUseNarrow;
            definitions = BuildEffectiveFrameDefinitions(method, SemanticDefinitions.Collect(method), pointerSize);
        }

        // 2. 当存在子区间标量访问时，同态展开 `store.unknown(structVal, frameAddr)` 为逐叶标量写
        if (lookup is not null)
        {
            method = DecomposeOverlappedStructFrameStores(method, lookup, definitions, pointerSize, ref folded);
            definitions = BuildEffectiveFrameDefinitions(method, SemanticDefinitions.Collect(method), pointerSize);
        }

        // 2.5 入口序言只写一次且永不逃逸的不可变形参溢出槽（如 `store.unknown(this, sp, 88)`）直接全局穿透为该形参（含异常路径）！
        method = SplitWideZeroAndPackedPairFrameStores(method, definitions, pointerSize, ref folded);
        definitions = BuildEffectiveFrameDefinitions(method, SemanticDefinitions.Collect(method), pointerSize);
        method = ForwardImmutablePrologueParameterSpills(method, definitions, pointerSize, ref folded);
        method = ForwardPrimitiveFrameReceiverCalls(method, lookup, definitions, pointerSize, ref folded);
        definitions = BuildEffectiveFrameDefinitions(method, SemanticDefinitions.Collect(method), pointerSize);

        // 3. 扫描所有规范栈帧读写与逃逸区间，将干净标量槽提升为 Local
        var outgoingReserved = StackArgumentBinding.OutgoingReads(method, definitions);
        var escapes = new List<(long Start, long End)>(outgoingReserved);
        var slotAccesses = new List<(long Offset, int Width, bool IsLoad, bool IsZero, TypeConstraint Type, EvidenceSet Evidence)>();
        var hasDynamicFrameAccess = false;

        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: var sArgs } store
                    && sArgs.Length is 2 or 3)
                {
                    if (TryCanonicalFrameOffset(sArgs[1..], definitions, pointerSize, out var wOff))
                    {
                        var valExpr = sArgs[0];
                        var sw = store.AccessWidth > 0
                            ? store.AccessWidth
                            : (valExpr is SemanticExpression.Parameter { Index: 0, Type: TypeConstraint.ManagedValue }
                                ? pointerSize
                                : (UnifiedMemoryFacts.Width(valExpr.Type, pointerSize)
                                    ?? (valExpr.Type is TypeConstraint.ManagedValue ? 0 : pointerSize)));
                        var unwrappedCanary = valExpr is SemanticExpression.Local cLoc && definitions.TryGetValue(cLoc.Id, out var cDef) ? cDef : valExpr;
                        var isTlsCanary = unwrappedCanary is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var tlsB, ..] }
                            && SemanticExpressionWalk.All(tlsB is SemanticExpression.Local tbL && definitions.TryGetValue(tbL.Id, out var tbD) ? tbD : tlsB)
                                .Any(n => n is SemanticExpression.RuntimeIntrinsic ri && (ri.Name == "arm64.mrs" || ri.Name.StartsWith("arm64.mrs.", StringComparison.Ordinal)));
                        if (sw is 1 or 2 or 4 or 8 && !isTlsCanary)
                        {
                            var isZero = UnifiedMemoryFacts.IsZeroOrDefaultExpression(valExpr);
                            var candidateValType = valExpr is SemanticExpression.Unary
                                {
                                    Operator: "cast" or "to_pointer",
                                    Type: TypeConstraint.Integer or TypeConstraint.NativePointer,
                                    Operand: { Type: TypeConstraint.ManagedReference } innerRef
                                }
                                ? innerRef.Type
                                : (valExpr is SemanticExpression.Parameter { Index: 0, Type: TypeConstraint.ManagedValue { Type: var selfVt } }
                                    ? new TypeConstraint.ManagedByRef(selfVt, valExpr.Evidence, ByRefDirection.Ref)
                                    : valExpr.Type);
                            slotAccesses.Add((wOff, sw, IsLoad: false, isZero, candidateValType, store.Evidence));
                        }
                        else
                        {
                            escapes.Add((wOff, wOff + Math.Max(sw, 16)));
                        }
                    }
                    else if (MentionsFrameRoot(sArgs[1..], definitions))
                    {
                        hasDynamicFrameAccess = true;
                    }
                }
                else if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.compound", Arguments: var cArgs } cStore
                    && UnifiedMemoryFacts.StoreBaseIndex(cStore) is { } cBaseIdx
                    && cBaseIdx is 1 or 2
                    && cArgs.Length - cBaseIdx is 1 or 2
                    && TryCanonicalFrameOffset(cArgs[cBaseIdx..], definitions, pointerSize, out var cOff))
                {
                    if (cBaseIdx == 1)
                    {
                        var cw1 = cStore.AccessWidth > 0
                            ? cStore.AccessWidth
                            : UnifiedMemoryFacts.FieldByteWidth(cArgs[0].Type, lookup, method.Method.DeclaringType, pointerSize) ?? (pointerSize * 2);
                        slotAccesses.Add((cOff, cw1, false, UnifiedMemoryFacts.IsZeroOrDefaultExpression(cArgs[0]), cArgs[0].Type, cStore.Evidence));
                    }
                    else
                    {
                        var cw = cStore.AccessWidth > 0 ? cStore.AccessWidth : pointerSize * 2;
                        var z0 = UnifiedMemoryFacts.IsZeroOrDefaultExpression(cArgs[0]);
                        var z1 = UnifiedMemoryFacts.IsZeroOrDefaultExpression(cArgs[1]);
                        var laneW = cw / 2;
                        if (laneW is 4 or 8 or 16)
                        {
                            slotAccesses.Add((cOff, laneW, false, z0, cArgs[0].Type, cStore.Evidence));
                            slotAccesses.Add((cOff + laneW, laneW, false, z1, cArgs[1].Type, cStore.Evidence));
                        }
                    }
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: var lArgs } load
                        && lArgs.Length is 1 or 2)
                    {
                        if (TryCanonicalFrameOffset(lArgs, definitions, pointerSize, out var lOff))
                        {
                            var lw = load.AccessWidth > 0
                                ? load.AccessWidth
                                : (UnifiedMemoryFacts.Width(load.Type, pointerSize)
                                    ?? (load.Type is TypeConstraint.ManagedValue ? 0 : pointerSize));
                            if (lw is 1 or 2 or 4 or 8)
                            {
                                slotAccesses.Add((lOff, lw, IsLoad: true, IsZero: false, load.Type, load.Evidence));
                            }
                            else
                            {
                                escapes.Add((lOff, lOff + 16));
                            }
                        }
                        else if (MentionsFrameRoot(lArgs, definitions))
                        {
                            hasDynamicFrameAccess = true;
                        }
                    }
                    else if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: var clArgs } cLoad
                        && clArgs.Length is 1 or 2
                        && TryCanonicalFrameOffset(clArgs, definitions, pointerSize, out var clOff))
                    {
                        var clw = cLoad.AccessWidth > 0 ? cLoad.AccessWidth : pointerSize * 2;
                        slotAccesses.Add((clOff, clw, IsLoad: true, IsZero: false, cLoad.Type, cLoad.Evidence));
                    }
                    else if (expr is SemanticExpression.Call call)
                    {
                        if (call.Receiver is { } recvExpr && TrySingleExprFrameOffset(recvExpr, definitions, pointerSize, out var rEscOff))
                        {
                            var rSize = call.Method is { DeclaringType: var rDt } && lookup?.UnboxedInstanceSize(rDt, method.Method.DeclaringType) is > 0 and var rs ? rs : 64;
                            escapes.Add((rEscOff, rEscOff + rSize));
                        }

                        for (var ai = 0; ai < call.Arguments.Length; ai++)
                        {
                            if (TrySingleExprFrameOffset(call.Arguments[ai], definitions, pointerSize, out var escOff))
                            {
                                var pType = !call.ParameterTypes.IsDefaultOrEmpty && ai < call.ParameterTypes.Length ? call.ParameterTypes[ai] : null;
                                var escLen = pType switch
                                {
                                    TypeConstraint.ManagedByRef { Type: { } brt } => UnifiedMemoryFacts.FieldByteWidth(new TypeConstraint.ManagedValue(brt, EvidenceSet.Empty), lookup, method.Method.DeclaringType, pointerSize) ?? 64,
                                    TypeConstraint.NativePointer { Pointee: { } ptee } => UnifiedMemoryFacts.FieldByteWidth(ptee, lookup, method.Method.DeclaringType, pointerSize) ?? 16,
                                    TypeConstraint.ManagedValue mv => UnifiedMemoryFacts.FieldByteWidth(mv, lookup, method.Method.DeclaringType, pointerSize) ?? 64,
                                    _ => 64
                                };
                                escapes.Add((escOff, escOff + Math.Max(8, escLen)));
                            }
                        }

                        if (call.StructureReturn is { } sret && TrySingleExprFrameOffset(sret, definitions, pointerSize, out var sretOff))
                        {
                            var srLen = UnifiedMemoryFacts.FieldByteWidth(call.Type, lookup, method.Method.DeclaringType, pointerSize) ?? 256;
                            escapes.Add((sretOff, sretOff + Math.Max(8, srLen)));
                        }
                    }
                    else if (expr is SemanticExpression.RuntimeIntrinsic { Name: var riName, Arguments: var riArgs }
                        && riName.StartsWith("call.", StringComparison.Ordinal))
                    {
                        long explicitCopyLen = 0;
                        var hasExplicitLen = (riName.Contains("memcpy", StringComparison.Ordinal)
                                || riName.Contains("memmove", StringComparison.Ordinal)
                                || riName.Contains("memset", StringComparison.Ordinal))
                            && riArgs.Length >= 3
                            && SymbolicAddressLattice.TryEvaluateConstantInt64(riArgs[2], definitions, out explicitCopyLen)
                            && explicitCopyLen > 0;
                        foreach (var riArg in riArgs)
                        {
                            if (TrySingleExprFrameOffset(riArg, definitions, pointerSize, out var riEscOff))
                            {
                                var escSpan = hasExplicitLen
                                    ? Math.Max(8L, explicitCopyLen)
                                    : EstimateLocalBlockSubObjectExtent(block, riEscOff, definitions, pointerSize);
                                escapes.Add((riEscOff, riEscOff + escSpan));
                            }
                        }
                    }
                    else if (expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback,
                            Arguments: var wbArgs
                        }
                        && !TrySingleExprFrameOffset(expr, definitions, pointerSize, out _)
                        && MentionsFrameRoot(wbArgs, definitions))
                    {
                        hasDynamicFrameAccess = true;
                    }
                    else if (expr is SemanticExpression.Binary { Operator: "+" or "-", Left: var binL, Right: var binR }
                        && !TrySingleExprFrameOffset(expr, definitions, pointerSize, out _)
                        && ((TrySingleExprFrameOffset(binL, definitions, pointerSize, out _) && !SymbolicAddressLattice.TryEvaluateConstantInt64(binR, definitions, out _))
                            || (TrySingleExprFrameOffset(binR, definitions, pointerSize, out _) && !SymbolicAddressLattice.TryEvaluateConstantInt64(binL, definitions, out _))))
                    {
                        hasDynamicFrameAccess = true;
                    }
                }
            }
        }

        if (hasDynamicFrameAccess || slotAccesses.Count == 0)
        {
            return method;
        }

        // 规划可安全提升的标量/16B 寄存器槽：至少一次 Load 且至少一次 Store、全部非零访问同起点同宽、零初值被完全包含、不与任何其它非零访问或逃逸区间冲突
        var byOffset = slotAccesses.GroupBy(a => a.Offset).ToDictionary(g => g.Key, g => g.ToList());
        var promotedLocals = new Dictionary<long, (int Width, TypeConstraint Type, SemanticExpression.Local Local)>();
        var nextLocal = NextFreshLocalId(method);

        foreach (var (offset, group) in byOffset)
        {
            if (!group.Any(a => a.IsLoad) || !group.Any(a => !a.IsLoad))
            {
                continue;
            }

            var nonZero = group.Where(a => !a.IsZero).ToList();
            if (nonZero.Count == 0)
            {
                continue;
            }

            var minW = nonZero.Min(a => a.Width);
            var maxW = nonZero.Max(a => a.Width);
            var isPadded16ByteStructSlot = minW != maxW
                && minW > pointerSize
                && maxW == pointerSize * 2
                && nonZero.Any(a => a.Width == minW && a.Type is TypeConstraint.ManagedValue)
                && nonZero.All(a => a.Width == minW || (a.IsLoad && a.Width == maxW && a.Type is TypeConstraint.Unknown));
            if (minW != maxW && !isPadded16ByteStructSlot)
            {
                continue;
            }

            var width = minW;
            var physicalSlotWidth = isPadded16ByteStructSlot ? maxW : width;

            // 同起点零写宽度不可越出物理槽宽 `physicalSlotWidth`
            if (group.Any(a => a.IsZero && a.Width > physicalSlotWidth))
            {
                continue;
            }

            if (escapes.Any(e => offset < e.End && e.Start < offset + physicalSlotWidth))
            {
                continue;
            }

            // 检查是否与其它偏移的访问部分重叠（允许被 `[offset, offset + physicalSlotWidth)` 完全包住的子区间纯零初值写！）
            var partialOverlap = slotAccesses.Any(other =>
                other.Offset != offset
                && Overlaps(offset, physicalSlotWidth, other.Offset, other.Width)
                && !(other.IsZero && other.Offset >= offset && other.Offset + other.Width <= offset + physicalSlotWidth));
            if (partialOverlap)
            {
                continue;
            }

            var chosenType = ChoosePromotedScalarType(nonZero.Select(a => a.Type), width, pointerSize, lookup, method.Method.DeclaringType, nonZero[0].Evidence);
            if (chosenType is null)
            {
                continue;
            }

            var loc = new SemanticExpression.Local(nextLocal++, null, chosenType, UnifiedMemoryFacts.TagFrameVariable(nonZero[0].Evidence));
            promotedLocals[offset] = (width, chosenType, loc);
        }

        if (promotedLocals.Count == 0)
        {
            return PromoteDisjointLifetimeFrameSlotWebs(method, lookup, definitions, escapes, pointerSize, ref folded);
        }

        var context = method.Method.DeclaringType;
        var allZeroLocals = CollectAllDefsZeroLocals(method);
        var count = 0;
        var rewritten = new List<SemanticBlock>(method.Blocks.Count);

        (long SlotOffset, int Width, TypeConstraint Type, SemanticExpression.Local Local)? FindContainingPromotedSlot(long writeOff, int writeW)
        {
            foreach (var (sOff, sInfo) in promotedLocals)
            {
                if (writeOff >= sOff && writeOff + writeW <= sOff + sInfo.Width)
                {
                    return (sOff, sInfo.Width, sInfo.Type, sInfo.Local);
                }
            }

            return null;
        }

        foreach (var block in method.Blocks)
        {
            var outStmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: var sArgs } store
                    && sArgs.Length is 2 or 3
                    && TryCanonicalFrameOffset(sArgs[1..], definitions, pointerSize, out var wOff))
                {
                    var sw = store.AccessWidth > 0
                        ? store.AccessWidth
                        : (sArgs[0] is SemanticExpression.Parameter { Index: 0, Type: TypeConstraint.ManagedValue }
                            ? pointerSize
                            : (UnifiedMemoryFacts.Width(sArgs[0].Type, pointerSize) ?? pointerSize));
                    if (promotedLocals.TryGetValue(wOff, out var pSlot)
                        && (sw == pSlot.Width
                            || (sw < pSlot.Width && sArgs[0] is SemanticExpression.Local zLoc && allZeroLocals.Contains(zLoc.Id))))
                    {
                        var rawStoreExpr = sArgs[0] is SemanticExpression.Local zl && allZeroLocals.Contains(zl.Id)
                            ? UnifiedMemoryFacts.BuildZeroOrDefaultForType(pSlot.Type, lookup, context, store.Evidence)
                            : sArgs[0];
                        var val = CoerceScalarToSlotType(rawStoreExpr, pSlot.Type, lookup, context, pointerSize, store.Evidence);
                        outStmts.Add(new SemanticStatement.Assign(pSlot.Local, val, store.Evidence));
                        count++;
                        continue;
                    }

                    if (sw > 0
                        && UnifiedMemoryFacts.IsZeroOrDefaultExpression(sArgs[0])
                        && FindContainingPromotedSlot(wOff, sw) is { } hostZeroSlot)
                    {
                        outStmts.Add(new SemanticStatement.Assign(
                            hostZeroSlot.Local,
                            UnifiedMemoryFacts.BuildZeroOrDefaultForType(hostZeroSlot.Type, lookup, context, store.Evidence),
                            store.Evidence));
                        count++;
                        continue;
                    }
                }
                else if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.compound", Arguments: var cArgs } cStore
                    && UnifiedMemoryFacts.StoreBaseIndex(cStore) is { } cBaseIdx
                    && cBaseIdx is 1 or 2
                    && cArgs.Length - cBaseIdx is 1 or 2
                    && TryCanonicalFrameOffset(cArgs[cBaseIdx..], definitions, pointerSize, out var cOff))
                {
                    var cw = cStore.AccessWidth > 0
                        ? cStore.AccessWidth
                        : (cBaseIdx == 1
                            ? UnifiedMemoryFacts.FieldByteWidth(cArgs[0].Type, lookup, context, pointerSize) ?? (pointerSize * 2)
                            : pointerSize * 2);
                    if (cBaseIdx == 1 && promotedLocals.TryGetValue(cOff, out var cSlot1) && cw == cSlot1.Width)
                    {
                        var val = CoerceScalarToSlotType(cArgs[0], cSlot1.Type, lookup, context, pointerSize, cStore.Evidence);
                        outStmts.Add(new SemanticStatement.Assign(cSlot1.Local, val, cStore.Evidence));
                        count++;
                        continue;
                    }

                    if (cBaseIdx == 2)
                    {
                        var lw = cw / 2;
                        var hasLo = promotedLocals.TryGetValue(cOff, out var loSlot) && loSlot.Width == lw;
                        var hasHi = promotedLocals.TryGetValue(cOff + lw, out var hiSlot) && hiSlot.Width == lw;
                        if (hasLo && hasHi)
                        {
                            outStmts.Add(new SemanticStatement.Assign(loSlot.Local, CoerceScalarToSlotType(cArgs[0], loSlot.Type, lookup, context, pointerSize, cStore.Evidence), cStore.Evidence));
                            outStmts.Add(new SemanticStatement.Assign(hiSlot.Local, CoerceScalarToSlotType(cArgs[1], hiSlot.Type, lookup, context, pointerSize, cStore.Evidence), cStore.Evidence));
                            count += 2;
                            continue;
                        }

                        if ((hasLo ^ hasHi) && lw is 1 or 2 or 4 or 8)
                        {
                            var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, cStore.Evidence);
                            long extraDisp = 0;
                            var canAdjustHi = cArgs.Length == 3
                                || (cArgs.Length == 4 && SymbolicAddressLattice.TryEvaluateConstantInt64(cArgs[3], definitions, out extraDisp));
                            if (hasLo)
                            {
                                if (canAdjustHi)
                                {
                                    outStmts.Add(new SemanticStatement.Assign(loSlot.Local, CoerceScalarToSlotType(cArgs[0], loSlot.Type, lookup, context, pointerSize, cStore.Evidence), cStore.Evidence));
                                    outStmts.Add(new SemanticStatement.StoreIntrinsic(
                                        "store.unknown",
                                        [cArgs[1], cArgs[2], new SemanticExpression.Constant(extraDisp + lw, i64, cStore.Evidence)],
                                        cStore.Evidence)
                                    {
                                        AccessWidth = lw,
                                        ValueCount = 1
                                    });
                                    count++;
                                    continue;
                                }
                            }
                            else
                            {
                                outStmts.Add(new SemanticStatement.StoreIntrinsic(
                                    "store.unknown",
                                    [cArgs[0], .. cArgs[2..]],
                                    cStore.Evidence)
                                {
                                    AccessWidth = lw,
                                    ValueCount = 1
                                });
                                outStmts.Add(new SemanticStatement.Assign(hiSlot.Local, CoerceScalarToSlotType(cArgs[1], hiSlot.Type, lookup, context, pointerSize, cStore.Evidence), cStore.Evidence));
                                count++;
                                continue;
                            }
                        }

                        if (UnifiedMemoryFacts.IsZeroOrDefaultExpression(cArgs[0])
                            && UnifiedMemoryFacts.IsZeroOrDefaultExpression(cArgs[1])
                            && promotedLocals.TryGetValue(cOff, out var zSlot16)
                            && (zSlot16.Width == cw || (cw == pointerSize * 2 && zSlot16.Width > pointerSize && zSlot16.Width < cw)))
                        {
                            outStmts.Add(new SemanticStatement.Assign(
                                zSlot16.Local,
                                UnifiedMemoryFacts.BuildZeroOrDefaultForType(zSlot16.Type, lookup, context, cStore.Evidence),
                                cStore.Evidence));
                            count++;
                            continue;
                        }
                    }
                }

                var mapped = SemanticExpressionRewrite.Statement(stmt, expr =>
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: var lArgs } load
                        && lArgs.Length is 1 or 2
                        && TryCanonicalFrameOffset(lArgs, definitions, pointerSize, out var lOff)
                        && promotedLocals.TryGetValue(lOff, out var lSlot))
                    {
                        var lw = load.AccessWidth > 0
                            ? load.AccessWidth
                            : (load.Name == "load.compound" ? pointerSize * 2 : (UnifiedMemoryFacts.Width(load.Type, pointerSize) ?? pointerSize));
                        if (lw == lSlot.Width
                            || (load.Name == "load.compound" && lw == pointerSize * 2 && lSlot.Width > pointerSize && lSlot.Width < lw))
                        {
                            count++;
                            return CoerceScalarToSlotType(lSlot.Local, load.Type is TypeConstraint.Unknown ? lSlot.Type : load.Type, lookup, context, pointerSize, load.Evidence);
                        }
                    }

                    return expr;
                });

                outStmts.Add(mapped);
            }

            rewritten.Add(block with { Statements = outStmts.ToImmutable() });
        }

        if (count == 0)
        {
            return PromoteDisjointLifetimeFrameSlotWebs(method, lookup, definitions, escapes, pointerSize, ref folded);
        }

        folded += count;
        var updated = SemanticReachability.WithBlocks(method, rewritten);
        var postDef = BuildEffectiveFrameDefinitions(updated, SemanticDefinitions.Collect(updated), pointerSize);
        updated = PromoteDisjointLifetimeFrameSlotWebs(updated, lookup, postDef, escapes, pointerSize, ref folded);
        return DeadFrameStoreElimination.Apply(updated, includeRawFrameStores: Analysis.Origins.OriginScope.Current is null);
    }

    private static SemanticMethod DecomposeOverlappedStructFrameStores(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize,
        ref int folded)
    {
        var context = method.Method.DeclaringType;
        var scalarSubAccesses = new List<(long Offset, int Width)>();
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: var sArgs } us
                && sArgs.Length is 2 or 3
                && TryCanonicalFrameOffset(sArgs[1..], definitions, pointerSize, out var uOff)
                && (us.AccessWidth is 1 or 2 or 4 or 8 || UnifiedMemoryFacts.Width(sArgs[0].Type, pointerSize) is 1 or 2 or 4 or 8))
            {
                var w = us.AccessWidth > 0 ? us.AccessWidth : UnifiedMemoryFacts.Width(sArgs[0].Type, pointerSize) ?? 0;
                if (w > 0) scalarSubAccesses.Add((uOff, w));
            }

            foreach (var expr in SemanticExpressionWalk.All(stmt))
            {
                if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: var lArgs } ul
                    && lArgs.Length is 1 or 2
                    && TryCanonicalFrameOffset(lArgs, definitions, pointerSize, out var lOff))
                {
                    var w = ul.AccessWidth > 0 ? ul.AccessWidth : UnifiedMemoryFacts.Width(ul.Type, pointerSize) ?? 0;
                    if (w > 0) scalarSubAccesses.Add((lOff, w));
                }
            }
        }

        if (scalarSubAccesses.Count == 0)
        {
            return method;
        }

        var nextLocal = NextFreshLocalId(method);
        var decomposed = 0;
        var outBlocks = new List<SemanticBlock>(method.Blocks.Count);

        foreach (var block in method.Blocks)
        {
            List<SemanticStatement>? rebuilt = null;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", ZeroFrom: 0, Arguments: var sArgs } store
                    && UnifiedMemoryFacts.StoreBaseIndex(store) == 1
                    && sArgs.Length is 2 or 3
                    && sArgs[0].Type is TypeConstraint.ManagedValue { Type: var structKey }
                    && !BitSliceAlgebra.IsPrimitiveSystemValueType(structKey)
                    && lookup.IsValueType(structKey, context) == true
                    && lookup.UnboxedInstanceSize(structKey, context) is > 0 and var structSize
                    && (store.AccessWidth == 0 || (store.AccessWidth > 0 && store.AccessWidth <= ((structSize + 15) & ~15)))
                    && TryCanonicalFrameOffset(sArgs[1..], definitions, pointerSize, out var slotOff))
                {
                    var writtenBytes = store.AccessWidth > 0 ? Math.Min(store.AccessWidth, structSize) : structSize;
                    if (!scalarSubAccesses.Any(a => a.Width < writtenBytes && Overlaps(slotOff, writtenBytes, a.Offset, a.Width)))
                    {
                        rebuilt?.Add(stmt);
                        continue;
                    }

                    var leaves = new List<(ImmutableArray<InstanceFieldBinding> Path, long Offset, int Width)>();
                    if (UnifiedMemoryFacts.CollectLeafFieldsInRange(structKey, 0, writtenBytes, [], lookup, context, pointerSize, leaves)
                        && leaves.Count > 0)
                    {
                        rebuilt ??= [.. block.Statements.Take(i)];
                        var holder = sArgs[0];
                        if (holder is not (SemanticExpression.Local or SemanticExpression.Parameter))
                        {
                            var tmp = new SemanticExpression.Local(nextLocal++, null, holder.Type, holder.Evidence);
                            rebuilt.Add(new SemanticStatement.Assign(tmp, holder, store.Evidence));
                            holder = tmp;
                        }

                        var baseExpr = sArgs[1];
                        var rawDisp = sArgs.Length == 3 && SymbolicAddressLattice.TryEvaluateConstantInt64(sArgs[2], definitions, out var rd) ? rd : 0L;
                        var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, store.Evidence);

                        foreach (var leaf in leaves)
                        {
                            var fieldAccess = holder;
                            foreach (var step in leaf.Path)
                            {
                                var stepOwner = fieldAccess.Type is TypeConstraint.ManagedValue { Type: var curVt } ? curVt : step.Key.DeclaringType;
                                fieldAccess = BitSliceAlgebra.MakeProjectedFieldAccess(stepOwner, step.Key, step.Type, fieldAccess, store.Evidence);
                            }

                            rebuilt.Add(new SemanticStatement.StoreIntrinsic(
                                "store.unknown",
                                [
                                    fieldAccess,
                                    baseExpr,
                                    new SemanticExpression.Constant(rawDisp + leaf.Offset, i64, store.Evidence)
                                ],
                                store.Evidence)
                            {
                                AccessWidth = leaf.Width
                            });
                        }

                        decomposed++;
                        continue;
                    }
                }

                rebuilt?.Add(stmt);
            }

            outBlocks.Add(rebuilt is null ? block : block with { Statements = [.. rebuilt] });
        }

        if (decomposed > 0)
        {
            folded += decomposed;
            return SemanticReachability.WithBlocks(method, outBlocks);
        }

        return method;
    }

    private static (SemanticMethod Method, int Count) NarrowSingleUseFrameCompoundLoads(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize,
        IInstanceFieldLookup? lookup = null)
    {
        var context = method.Method.DeclaringType;
        var assignCounts = new Dictionary<int, int>();
        var readCounts = new Dictionary<int, int>();
        var compoundLoads = new Dictionary<int, SemanticExpression.RuntimeIntrinsic>();
        var narrowUses = new Dictionary<int, (TypeConstraint Type, int Width)>();

        var narrowReadCounts = new Dictionary<int, int>();
        var wideDisqualified = new HashSet<int>();
        foreach (var st in method.Blocks.SelectMany(b => b.Statements))
        {
            if (st is SemanticStatement.StoreIntrinsic { Name: "store.compound", Arguments: var scArgs } scSt
                && UnifiedMemoryFacts.StoreBaseIndex(scSt) is { } scBaseIdx)
            {
                for (var vi = 0; vi < scBaseIdx && vi < scArgs.Length; vi++)
                {
                    if (scArgs[vi] is SemanticExpression.Local wl) wideDisqualified.Add(wl.Id);
                }
            }
            else if (st is SemanticStatement.StoreIntrinsic { Name: "store.unknown", AccessWidth: > 8, Arguments: [SemanticExpression.Local wul, ..] })
            {
                wideDisqualified.Add(wul.Id);
            }
        }

        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var val })
                {
                    assignCounts[tgt.Id] = assignCounts.GetValueOrDefault(tgt.Id) + 1;
                    if (val is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: var lArgs } load
                        && lArgs.Length is 1 or 2
                        && TryCanonicalFrameOffset(lArgs, definitions, pointerSize, out _))
                    {
                        compoundLoads[tgt.Id] = load;
                        if (UnifiedMemoryFacts.Width(tgt.Type, pointerSize) is (1 or 2 or 4 or 8) and var tgtNw)
                        {
                            narrowUses.TryAdd(tgt.Id, (tgt.Type, tgtNw));
                        }
                    }

                    Scan(val);
                }
                else
                {
                    foreach (var r in SemanticExpressionWalk.Roots(stmt))
                    {
                        Scan(r);
                    }
                }
            }
        }

        void RecordNarrowUse(int id, TypeConstraint uType, int uWidth)
        {
            if (!narrowUses.TryGetValue(id, out var existing))
            {
                narrowUses[id] = (uType, uWidth);
                narrowReadCounts[id] = narrowReadCounts.GetValueOrDefault(id) + 1;
            }
            else if (existing.Width == uWidth && TypeConstraintShape.Same(existing.Type, uType))
            {
                narrowReadCounts[id] = narrowReadCounts.GetValueOrDefault(id) + 1;
            }
            else
            {
                wideDisqualified.Add(id);
            }
        }

        void Scan(SemanticExpression expr)
        {
            if (expr is SemanticExpression.Unary
                {
                    Operator: "cast" or "truncate" or "float_convert" or "bit_cast",
                    Operand: SemanticExpression.Local inner,
                    Type: var nType
                })
            {
                readCounts[inner.Id] = readCounts.GetValueOrDefault(inner.Id) + 1;
                if (UnifiedMemoryFacts.Width(nType, pointerSize) is (1 or 2 or 4 or 8) and var nw)
                {
                    RecordNarrowUse(inner.Id, nType, nw);
                }
                else if (nType is TypeConstraint.ManagedValue { Type: var mvKey }
                    && lookup?.UnboxedInstanceSize(mvKey, context) is (> 0 and <= 16) and var mvW)
                {
                    RecordNarrowUse(inner.Id, nType, mvW);
                }
                else
                {
                    wideDisqualified.Add(inner.Id);
                }

                return;
            }

            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part" or "load.register_lane" or "insert.compound_part" or "insert.register_lane",
                    Arguments: [SemanticExpression.Local laneSrcLoc, ..]
                })
            {
                wideDisqualified.Add(laneSrcLoc.Id);
            }
            else if (expr is SemanticExpression.RuntimeIntrinsic { Name: var armName, Arguments: var armArgs }
                && armName.StartsWith("arm64.", StringComparison.Ordinal))
            {
                foreach (var aa in armArgs)
                {
                    if (aa is SemanticExpression.Local al) wideDisqualified.Add(al.Id);
                }
            }

            if (expr is SemanticExpression.Local loc)
            {
                readCounts[loc.Id] = readCounts.GetValueOrDefault(loc.Id) + 1;
                if (UnifiedMemoryFacts.Width(loc.Type, pointerSize) is (1 or 2 or 4 or 8) and var locNw)
                {
                    RecordNarrowUse(loc.Id, loc.Type, locNw);
                }
                else
                {
                    wideDisqualified.Add(loc.Id);
                }

                return;
            }

            foreach (var ch in SemanticExpressionWalk.Children(expr))
            {
                Scan(ch);
            }
        }

        var eligible = compoundLoads.Keys
            .Where(id => !wideDisqualified.Contains(id)
                && assignCounts.GetValueOrDefault(id) == 1
                && readCounts.GetValueOrDefault(id) >= 1
                && narrowReadCounts.GetValueOrDefault(id) == readCounts.GetValueOrDefault(id)
                && narrowUses.ContainsKey(id))
            .ToDictionary(id => id, id => narrowUses[id]);

        if (eligible.Count == 0)
        {
            return (method, 0);
        }

        var count = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var stmts = block.Statements.ToBuilder();
            var changed = false;
            for (var i = 0; i < stmts.Count; i++)
            {
                if (stmts[i] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local tgt,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } load
                    } assign
                    && eligible.TryGetValue(tgt.Id, out var info))
                {
                    stmts[i] = assign with
                    {
                        Target = tgt with { Type = info.Type },
                        Value = load with { Name = info.Width <= 8 ? "load.unknown" : "load.compound", Type = info.Type, AccessWidth = info.Width }
                    };
                    changed = true;
                    count++;
                    continue;
                }

                var mapped = SemanticExpressionRewrite.Statement(stmts[i], expr =>
                    expr is SemanticExpression.Unary { Operator: "cast" or "truncate" or "float_convert" or "bit_cast", Operand: SemanticExpression.Local loc, Type: var cType }
                    && eligible.TryGetValue(loc.Id, out var lInfo)
                    && TypeConstraintShape.Same(cType, lInfo.Type)
                        ? loc with { Type = lInfo.Type }
                        : expr);
                if (!ReferenceEquals(mapped, stmts[i]))
                {
                    stmts[i] = mapped;
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = stmts.ToImmutable() };
            }
        }

        return count == 0 ? (method, 0) : (SemanticReachability.KeepReachable(method, rewritten), count);
    }

    /// <summary>
    /// 透明单字段值类型同构投影与小结构体首整数字段浮点转换投影（<c>SPEC.md §3.4.5</c>）：
    /// <list type="bullet">
    /// <item><c>LayerMask</c>、<c>Fix64</c> 等单字段非枚举值类型参与浮点/整数转换或位运算时直接投影其唯一字段（<c>terrainLayerMask.m_Mask</c>），绝不产生 <c>ToPointer</c> 或 <c>float_convert</c> 内建残留；</item>
    /// <item>多字段打包小结构体直接做 <c>float_convert</c> / <c>uint_to_float</c> 时投影其偏移 0 整数字段（<c>worldSystemParams.worldSize</c>、<c>designRewards[i].count</c>），同时严格保留枚举自身的比较。</item>
    /// </list>
    /// </summary>
    public static (SemanticMethod Method, int Folded) ProjectSingleFieldWrapperConversions(
        SemanticMethod method,
        IInstanceFieldLookup? fields)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (fields is null)
        {
            return (method, 0);
        }

        var context = method.Method.DeclaringType;
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, fields);
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;

            foreach (var stmt in block.Statements)
            {
                var before = folded;
                var next = SemanticExpressionRewrite.Statement(stmt, expr =>
                {
                    // 0. 单字段包装类型的 `op_Implicit` / `op_Explicit`（如 `LayerMask.op_Implicit(zero_extend(cast(mask.value))) : int`）：
                    // 当实参已被前序位字投影解包成底层标量字段时，消除反向冗余 `op_Implicit` 壳（修复 `(LayerMask)terrainLayerMask.value`）！
                    if (expr is SemanticExpression.Call
                        {
                            Method: { DeclaringType: var convDecl, Name: "op_Implicit" or "op_Explicit" },
                            Receiver: null,
                            Arguments: [var convArg],
                            Type: var convRetType
                        }
                        && UnifiedMemoryFacts.TryUnwrapSingleFieldIso(convDecl, fields, context, pointerSize, out var convIsoField)
                        && TypeConstraintShape.Same(convRetType, convIsoField.Type))
                    {
                        var peeledConvArg = convArg;
                        while (peeledConvArg is SemanticExpression.Unary
                            {
                                Operator: "zero_extend" or "sign_extend" or "cast" or "int_convert" or "uint_convert" or "truncate",
                                Operand: var innerConv
                            }
                            && innerConv.Type is not TypeConstraint.ManagedValue)
                        {
                            if (TypeConstraintShape.Same(innerConv.Type, convIsoField.Type))
                            {
                                peeledConvArg = innerConv;
                                break;
                            }

                            peeledConvArg = innerConv;
                        }

                        if (TypeConstraintShape.Same(peeledConvArg.Type, convIsoField.Type))
                        {
                            folded++;
                            return peeledConvArg;
                        }
                    }

                    // 1a. `RuntimeIntrinsic("float_convert" | "uint_to_float", [wrapper])` 作用在单字段包装值类型或打包小结构体上
                    if (expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "float_convert" or "uint_to_float",
                            Type: TypeConstraint.Float,
                            Arguments: [{ Type: TypeConstraint.ManagedValue { Type: var intrVt } } intrOp]
                        } floatIntr
                        && !BitSliceAlgebra.IsPrimitiveSystemValueType(intrVt))
                    {
                        if (UnifiedMemoryFacts.TryUnwrapSingleFieldIso(intrVt, fields, context, pointerSize, out var intrSingle)
                            && (intrSingle.Type is TypeConstraint.Integer or TypeConstraint.Float
                                || intrSingle.Type is TypeConstraint.ManagedValue { Type: var isfVt } && BitSliceAlgebra.IsPrimitiveSystemValueType(isfVt)))
                        {
                            folded++;
                            var fieldExpr = new SemanticExpression.Field(intrSingle.Key, intrOp, false, intrSingle.Type, intrOp.Evidence);
                            return floatIntr with { Arguments = [fieldExpr] };
                        }

                        if (fields.DirectBaseType(intrVt) is not { Namespace: "System", Name: "Enum" }
                            && fields.FindInstanceField(intrVt, 0, context) is { Type: TypeConstraint.Integer { Width: 32 or 64 } } intrLeadInt)
                        {
                            folded++;
                            var leadExpr = new SemanticExpression.Field(intrLeadInt.Key, intrOp, false, intrLeadInt.Type, intrOp.Evidence);
                            return floatIntr with { Arguments = [leadExpr] };
                        }
                    }

                    // 1b. 浮点转换作用在单字段包装值类型或打包小结构体上：`float_convert(wrapper)` -> `float_convert(wrapper.m_Mask)`
                    if (expr is SemanticExpression.Unary
                        {
                            Operator: "float_convert" or "uint_to_float" or "cast",
                            Type: TypeConstraint.Float,
                            Operand: { Type: TypeConstraint.ManagedValue { Type: var vt } } op
                        } floatConv
                        && !BitSliceAlgebra.IsPrimitiveSystemValueType(vt))
                    {
                        if (UnifiedMemoryFacts.TryUnwrapSingleFieldIso(vt, fields, context, pointerSize, out var single)
                            && (single.Type is TypeConstraint.Integer or TypeConstraint.Float
                                || single.Type is TypeConstraint.ManagedValue { Type: var sfVt } && BitSliceAlgebra.IsPrimitiveSystemValueType(sfVt)))
                        {
                            folded++;
                            var fieldExpr = new SemanticExpression.Field(single.Key, op, false, single.Type, op.Evidence);
                            return floatConv with { Operand = fieldExpr };
                        }

                        if (floatConv.Operator is "float_convert" or "uint_to_float"
                            && fields.DirectBaseType(vt) is not { Namespace: "System", Name: "Enum" }
                            && fields.FindInstanceField(vt, 0, context) is { Type: TypeConstraint.Integer { Width: 32 or 64 } } leadInt)
                        {
                            folded++;
                            var leadExpr = new SemanticExpression.Field(leadInt.Key, op, false, leadInt.Type, op.Evidence);
                            return floatConv with { Operand = leadExpr };
                        }
                    }

                    // 2. 一元整数位取反/取负或显式标量整数转型作用在单字段包装值类型上：`~ignoreMask` -> `~ignoreMask.m_Mask`
                    if (expr is SemanticExpression.Unary
                        {
                            Operator: "~" or "-" or "int_convert" or "uint_convert" or "sign_extend" or "zero_extend",
                            Operand: { Type: TypeConstraint.ManagedValue { Type: var uVt } } uOp
                        } intUnary
                        && UnifiedMemoryFacts.TryUnwrapSingleFieldIso(uVt, fields, context, pointerSize, out var uSingle)
                        && uSingle.Type is TypeConstraint.Integer)
                    {
                        folded++;
                        var fieldExpr = new SemanticExpression.Field(uSingle.Key, uOp, false, uSingle.Type, uOp.Evidence);
                        return intUnary.Operator is "~" or "-"
                            ? intUnary with { Operand = fieldExpr, Type = uSingle.Type }
                            : intUnary with { Operand = fieldExpr };
                    }

                    // 3. 二元整数算术/位运算作用在单字段包装值类型上（非相等性比较）
                    if (expr is SemanticExpression.Binary
                        {
                            Operator: "+" or "-" or "*" or "/" or "%" or "&" or "|" or "^" or "<<" or ">>" or ">>u" or "<" or "<=" or ">" or ">=",
                            Type: TypeConstraint.Integer or TypeConstraint.Float,
                            Left: var bLeft,
                            Right: var bRight
                        } bin)
                    {
                        var nextL = bLeft;
                        var nextR = bRight;
                        if (bLeft.Type is TypeConstraint.ManagedValue { Type: var lVt }
                            && UnifiedMemoryFacts.TryUnwrapSingleFieldIso(lVt, fields, context, pointerSize, out var lSingle)
                            && lSingle.Type is TypeConstraint.Integer)
                        {
                            nextL = new SemanticExpression.Field(lSingle.Key, bLeft, false, lSingle.Type, bLeft.Evidence);
                        }

                        if (bRight.Type is TypeConstraint.ManagedValue { Type: var rVt }
                            && UnifiedMemoryFacts.TryUnwrapSingleFieldIso(rVt, fields, context, pointerSize, out var rSingle)
                            && rSingle.Type is TypeConstraint.Integer)
                        {
                            nextR = new SemanticExpression.Field(rSingle.Key, bRight, false, rSingle.Type, bRight.Evidence);
                        }

                        if (!ReferenceEquals(nextL, bLeft) || !ReferenceEquals(nextR, bRight))
                        {
                            folded++;
                            return bin with { Left = nextL, Right = nextR };
                        }
                    }

                    return expr;
                });

                if (folded != before || !ReferenceEquals(next, stmt))
                {
                    changed = true;
                }

                stmts.Add(next);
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

    /// <summary>
    /// 完整 ARM64 标量、SIMD、条件码、写回（<c>store_writeback</c>）与 <c>call.modf</c>/<c>modff</c> 语义代数降层（<c>SPEC.md §3.4.4</c>）：
    /// 确保经过第二域后 <c>0</c> 条原始 <c>arm64.*</c> 或 <c>call.modf*</c> 内建泄漏至发射端。
    /// </summary>
    public static (SemanticMethod Method, int Folded) LowerResidualArm64AndMathIntrinsics(
        SemanticMethod method,
        IInstanceFieldLookup? fields = null,
        bool lowerBitfieldInserts = true)
    {
        ArgumentNullException.ThrowIfNull(method);
        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, fields);
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, fields);
        var definitions = SemanticDefinitions.Collect(method);
        var nextLocal = NextFreshLocalId(method);
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        // 统计局部变量的非 Default 写入、作为 store.* 基址写入、load.unknown(slot, 0) 读取与普通值读取，以精确判定 modf 整数输出槽生命周期
        var nonDefaultAssignedLocals = new HashSet<int>();
        var onlyDefaultAssignedLocals = new HashSet<int>();
        var storeBaseLocals = new HashSet<int>();
        var zeroOffsetLoadedLocals = new HashSet<int>();
        var nonModfDestReadLocals = new HashSet<int>();

        foreach (var scanBlk in method.Blocks)
        {
            foreach (var scanStmt in scanBlk.Statements)
            {
                if (scanStmt is SemanticStatement.Assign { Target: SemanticExpression.Local aLoc, Value: var aVal })
                {
                    if (aVal is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsEmpty: true })
                    {
                        if (!nonDefaultAssignedLocals.Contains(aLoc.Id))
                        {
                            onlyDefaultAssignedLocals.Add(aLoc.Id);
                        }
                    }
                    else
                    {
                        nonDefaultAssignedLocals.Add(aLoc.Id);
                        onlyDefaultAssignedLocals.Remove(aLoc.Id);
                    }
                }
                else if (scanStmt is SemanticStatement.StoreIntrinsic { Arguments: var stArgs } stIntr
                    && UnifiedMemoryFacts.StoreBaseIndex(stIntr) is { } sbIdx
                    && sbIdx < stArgs.Length
                    && JointAnalysisState.PeelAddressCasts(stArgs[sbIdx]) is SemanticExpression.Local sbLoc)
                {
                    storeBaseLocals.Add(sbLoc.Id);
                }

                foreach (var node in SemanticExpressionWalk.All(scanStmt))
                {
                    if (node is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown",
                            Arguments: [SemanticExpression.Local ldLoc, .. var ldRest]
                        }
                        && (ldRest.IsEmpty || (ldRest.Length == 1 && SemanticConstants.TryInt64(ldRest[0], out var ldDisp) && ldDisp == 0)))
                    {
                        zeroOffsetLoadedLocals.Add(ldLoc.Id);
                    }
                }

                void ScanNonModfDestReads(SemanticExpression e)
                {
                    if (e is SemanticExpression.RuntimeIntrinsic { Name: "call.modf" or "modf" or "call.modff" or "modff", Arguments: [_, .. var mRest] })
                    {
                        foreach (var ma in mRest)
                        {
                            ScanNonModfDestReads(ma);
                        }

                        return;
                    }

                    if (e is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [SemanticExpression.Local, ..] })
                    {
                        return;
                    }

                    if (e is SemanticExpression.Local rLoc)
                    {
                        nonModfDestReadLocals.Add(rLoc.Id);
                        return;
                    }

                    foreach (var ch in SemanticExpressionWalk.Children(e))
                    {
                        ScanNonModfDestReads(ch);
                    }
                }

                if (scanStmt is SemanticStatement.Assign { Value: var rhsScan })
                {
                    ScanNonModfDestReads(rhsScan);
                }
                else
                {
                    foreach (var root in SemanticExpressionWalk.Roots(scanStmt))
                    {
                        ScanNonModfDestReads(root);
                    }
                }
            }
        }

        bool TryPlanModfLowering(
            bool isIntrinsicModf,
            string modfName,
            ImmutableArray<SemanticExpression> args,
            EvidenceSet ev,
            ref int localAlloc,
            out SemanticExpression xSnap,
            out SemanticExpression.Call truncCall,
            out TypeConstraint.Float floatType,
            out SemanticStatement? destWriteStmt,
            out int? boundSlotLocalId,
            out bool destIsDead)
        {
            xSnap = default!;
            truncCall = default!;
            floatType = default!;
            destWriteStmt = null;
            boundSlotLocalId = null;
            destIsDead = false;

            if (args.Length < 2)
            {
                return false;
            }

            SemanticExpression destArg;
            SemanticExpression? valArg = null;
            if (!isIntrinsicModf && args.Length == 2 && args[0].Type is TypeConstraint.Float && args[1].Type is not TypeConstraint.Float)
            {
                destArg = args[1];
                valArg = args[0];
            }
            else
            {
                destArg = args[0];
                var candidates = args[1..];
                valArg = candidates.FirstOrDefault(c => c.Type is TypeConstraint.Float)
                    ?? candidates.LastOrDefault(c => c.Type is not TypeConstraint.Integer);
            }

            if (valArg is null)
            {
                return false;
            }

            var isF32 = modfName is "call.modff" or "modff" || valArg.Type is TypeConstraint.Float { Width: 32 };
            floatType = isF32
                ? new TypeConstraint.Float(32, ev)
                : new TypeConstraint.Float(64, ev);
            var byteW = isF32 ? 4 : 8;

            // 判定目的槽类别
            if (destArg is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsEmpty: true }
                || UnifiedMemoryFacts.TryLostStackPointer(destArg, out _)
                || SemanticExpressionWalk.All(destArg).Any(n => n is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsEmpty: true }))
            {
                destIsDead = true;
            }
            else if (destArg is SemanticExpression.Local dLoc
                && UnifiedMemoryFacts.FrameOffset(dLoc, definitions, 0, pointerSize) is null)
            {
                if (onlyDefaultAssignedLocals.Contains(dLoc.Id)
                    && !nonModfDestReadLocals.Contains(dLoc.Id)
                    && !zeroOffsetLoadedLocals.Contains(dLoc.Id)
                    && !storeBaseLocals.Contains(dLoc.Id))
                {
                    destIsDead = true;
                }
                else if (dLoc.Type is TypeConstraint.Integer
                    || nonDefaultAssignedLocals.Contains(dLoc.Id)
                    || storeBaseLocals.Contains(dLoc.Id))
                {
                    return false;
                }
            }

            var pre = new List<SemanticStatement>();
            xSnap = valArg is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant
                ? valArg
                : AllocSnapshot(valArg, floatType, ev, pre, ref localAlloc);
            var mathOwner = new TypeKey(coreLib, "System", isF32 ? "MathF" : "Math");
            truncCall = new SemanticExpression.Call(
                new MethodKey(mathOwner, "Truncate"),
                "Truncate",
                null,
                [xSnap],
                CallDispatch.Direct,
                floatType,
                ev);

            if (!destIsDead)
            {
                if (destArg is SemanticExpression.Local slotLoc
                    && UnifiedMemoryFacts.FrameOffset(slotLoc, definitions, 0, pointerSize) is null)
                {
                    if (zeroOffsetLoadedLocals.Contains(slotLoc.Id) || nonModfDestReadLocals.Contains(slotLoc.Id))
                    {
                        boundSlotLocalId = slotLoc.Id;
                    }
                    else
                    {
                        destIsDead = true;
                    }
                }
                else
                {
                    var outList = new List<SemanticStatement>(1);
                    EmitOutPointerStore(destArg, truncCall, byteW, ev, outList);
                    destWriteStmt = outList.Count > 0 ? outList[0] : null;
                }
            }

            if (pre.Count > 0 && destWriteStmt is not null)
            {
                // 若 xSnap 需要快照，调用方 preStmts 将按序承接
            }

            return true;
        }

        foreach (var block in method.Blocks)
        {
            var output = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length + 2);
            var changed = false;
            SemanticExpression? lastCompareExpr = null;
            var activeModfSlotIntegral = new Dictionary<int, SemanticExpression.Call>();
            var activeModfClobberFractional = new Dictionary<int, SemanticExpression>();

            SemanticStatement SubstituteActiveModfValues(SemanticStatement st, ref int subCount)
            {
                if (activeModfSlotIntegral.Count == 0 && activeModfClobberFractional.Count == 0)
                {
                    return st;
                }

                HashSet<SemanticExpression>? modfDestExprs = null;
                foreach (var n in SemanticExpressionWalk.All(st))
                {
                    if (n is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "call.modf" or "modf" or "call.modff" or "modff",
                            Arguments: [var dArg, ..]
                        })
                    {
                        modfDestExprs ??= new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
                        modfDestExprs.Add(dArg);
                    }
                }

                var localSub = 0;
                var res = SemanticExpressionRewrite.StatementReads(st, e =>
                {
                    if (modfDestExprs is not null && modfDestExprs.Contains(e))
                    {
                        return e;
                    }

                    if (e is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown",
                            Arguments: [SemanticExpression.Local sl, var offExpr]
                        }
                        && SemanticConstants.TryInt64(offExpr, out var cOff)
                        && cOff == 0
                        && activeModfSlotIntegral.TryGetValue(sl.Id, out var slotTrunc))
                    {
                        localSub++;
                        return slotTrunc;
                    }

                    if (e is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown",
                            Arguments: [SemanticExpression.Call { DisplayName: "Truncate" } alreadyTrunc, var offExpr2]
                        }
                        && SemanticConstants.TryInt64(offExpr2, out var cOff2)
                        && cOff2 == 0)
                    {
                        localSub++;
                        return alreadyTrunc;
                    }

                    if (e is SemanticExpression.Local rl)
                    {
                        if (activeModfSlotIntegral.TryGetValue(rl.Id, out var directTrunc))
                        {
                            localSub++;
                            return directTrunc;
                        }

                        if (activeModfClobberFractional.TryGetValue(rl.Id, out var clobFrac))
                        {
                            localSub++;
                            return clobFrac;
                        }
                    }

                    return e;
                });
                subCount += localSub;
                return res;
            }

            for (var sIdx = 0; sIdx < block.Statements.Length; sIdx++)
            {
                var stmt = SubstituteActiveModfValues(block.Statements[sIdx], ref folded);
                if (!ReferenceEquals(stmt, block.Statements[sIdx]))
                {
                    changed = true;
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local killedLoc })
                {
                    activeModfSlotIntegral.Remove(killedLoc.Id);
                    activeModfClobberFractional.Remove(killedLoc.Id);
                }

                // 记录块内最近一次显式 compare 供孤立 arm64.condition.* 求值
                if (stmt is SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "compare" or "compare.f" } cmpIntr })
                {
                    lastCompareExpr = cmpIntr;
                }
                else if (stmt is SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic { Name: "compare" or "compare.f" } cmpAssign })
                {
                    lastCompareExpr = cmpAssign;
                }

                // 1) `arm64.store_writeback` 语句拆解为规范存储 + 基址更新
                if (stmt is SemanticStatement.StoreIntrinsic
                    {
                        Name: "arm64.store_writeback" or WritebackFolding.StoreWriteback,
                        Arguments: [var wbVal, SemanticExpression.Local wbBase, var wbDelta]
                    } wbStore)
                {
                    var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, wbStore.Evidence);
                    var updatedAddr = new SemanticExpression.Binary("+", wbBase, wbDelta, wbBase.Type is TypeConstraint.Unknown ? i64 : wbBase.Type, wbStore.Evidence);
                    output.Add(new SemanticStatement.Assign(wbBase, updatedAddr, wbStore.Evidence));
                    output.Add(new SemanticStatement.StoreIntrinsic("store.unknown", [wbVal, wbBase], wbStore.Evidence)
                    {
                        AccessWidth = wbStore.AccessWidth
                    });
                    folded++;
                    changed = true;
                    continue;
                }

                // 2a) 顶层未使用 `Expression(call.modf(...))`（含后继 `v0` clobber 吸收与死目的槽消除）
                if (stmt is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Name: ("call.modf" or "modf" or "call.modff" or "modff") and var exprModfName,
                            Arguments: var exprModfArgs
                        } exprModfIntr
                    })
                {
                    var hasV0ClobberNext = sIdx + 1 < block.Statements.Length
                        && block.Statements[sIdx + 1] is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local,
                            Value: SemanticExpression.Unknown { Reason: var clobReason }
                        }
                        && clobReason.Contains("v0", StringComparison.OrdinalIgnoreCase);

                    if (TryPlanModfLowering(true, exprModfName, exprModfArgs, exprModfIntr.Evidence, ref nextLocal, out var mX, out var mTrunc, out var mFType, out var mDestStmt, out var mBoundSlot, out var mDead))
                    {
                        if (mBoundSlot is { } bSlot)
                        {
                            activeModfSlotIntegral[bSlot] = mTrunc;
                        }

                        if (hasV0ClobberNext)
                        {
                            var clobAssign = (SemanticStatement.Assign)block.Statements[sIdx + 1];
                            if (mDestStmt is not null)
                            {
                                output.Add(mDestStmt);
                            }

                            var fracVal = new SemanticExpression.Binary("-", mX, mTrunc, mFType, exprModfIntr.Evidence);
                            if (clobAssign.Target is SemanticExpression.Local clobLoc && definitions.ContainsKey(clobLoc.Id))
                            {
                                activeModfClobberFractional[clobLoc.Id] = fracVal;
                            }

                            output.Add(clobAssign with { Value = fracVal });
                            sIdx++;
                            folded++;
                            changed = true;
                            continue;
                        }

                        if (mDead || mBoundSlot is not null)
                        {
                            folded++;
                            changed = true;
                            continue;
                        }

                        if (mDestStmt is not null)
                        {
                            output.Add(mDestStmt);
                            folded++;
                            changed = true;
                            continue;
                        }
                    }
                }

                // 2b) 语句中内嵌的 `call.modf` / `ModF` 拆解为整数部分写出 + 小数部分 `x - Truncate(x)`
                var preStmts = new List<SemanticStatement>();
                var before = folded;
                var currentCompare = lastCompareExpr;
                (int SlotId, SemanticExpression.Call Trunc)? pendingBoundSlot = null;
                var nextStmt = SemanticExpressionRewrite.Statement(stmt, expr =>
                {
                    if (expr is SemanticExpression.Call
                        {
                            Method.Name: ("ModF" or "modf" or "modff") and var cModfName,
                            Receiver: null,
                            Arguments: var cModfArgs
                        } modfCall
                        && cModfArgs.All(a => a.Type is not TypeConstraint.ManagedByRef)
                        && TryPlanModfLowering(false, cModfName, cModfArgs, modfCall.Evidence, ref nextLocal, out var cx, out var cTrunc, out var cfType, out var cDestStmt, out var cBoundSlot, out _))
                    {
                        if (cDestStmt is not null)
                        {
                            preStmts.Add(cDestStmt);
                        }

                        if (cBoundSlot is { } cbId)
                        {
                            pendingBoundSlot = (cbId, cTrunc);
                        }

                        folded++;
                        return new SemanticExpression.Binary("-", cx, cTrunc, cfType, modfCall.Evidence);
                    }

                    if (expr is not SemanticExpression.RuntimeIntrinsic intr)
                    {
                        return expr;
                    }

                    if (intr.Name is "call.modf" or "modf" or "call.modff" or "modff"
                        && TryPlanModfLowering(true, intr.Name, intr.Arguments, intr.Evidence, ref nextLocal, out var ix, out var iTrunc, out var ifType, out var iDestStmt, out var iBoundSlot, out _))
                    {
                        if (iDestStmt is not null)
                        {
                            preStmts.Add(iDestStmt);
                        }

                        if (iBoundSlot is { } ibId)
                        {
                            pendingBoundSlot = (ibId, iTrunc);
                        }

                        folded++;
                        return new SemanticExpression.Binary("-", ix, iTrunc, ifType, intr.Evidence);
                    }

                    if (TryLowerArm64Intrinsic(intr, definitions, currentCompare, coreLib, pointerSize, lowerBitfieldInserts, out var lowered))
                    {
                        folded++;
                        return lowered;
                    }

                    return expr;
                });

                if (pendingBoundSlot is var (pbId, pbTrunc))
                {
                    activeModfSlotIntegral[pbId] = pbTrunc;
                }

                if (preStmts.Count > 0)
                {
                    output.AddRange(preStmts);
                    changed = true;
                }

                if (folded != before || !ReferenceEquals(nextStmt, stmt))
                {
                    changed = true;
                }

                output.Add(nextStmt);
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = output.ToImmutable() };
            }
        }

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static SemanticExpression.Local AllocSnapshot(
        SemanticExpression rhs,
        TypeConstraint type,
        EvidenceSet evidence,
        List<SemanticStatement> preStmts,
        ref int nextLocal)
    {
        var loc = new SemanticExpression.Local(nextLocal++, null, type, evidence);
        preStmts.Add(new SemanticStatement.Assign(loc, rhs, evidence));
        return loc;
    }

    private static void EmitOutPointerStore(
        SemanticExpression outPtr,
        SemanticExpression value,
        int byteWidth,
        EvidenceSet evidence,
        List<SemanticStatement> preStmts)
    {
        var peeled = JointAnalysisState.PeelAddressCasts(outPtr);
        if (peeled is SemanticExpression.AddressOf { Target: var directTarget })
        {
            preStmts.Add(new SemanticStatement.Assign(directTarget, value, evidence));
            return;
        }

        if (peeled is SemanticExpression.Local { Type: TypeConstraint.ManagedValue or TypeConstraint.Float } directSlot)
        {
            preStmts.Add(new SemanticStatement.Assign(directSlot, value, evidence));
            return;
        }

        if (UnifiedMemoryFacts.TryAddress(peeled, out var basePtr, out var bakedDisp))
        {
            var i64 = new TypeConstraint.Integer(64, Signedness.Signed, evidence);
            preStmts.Add(new SemanticStatement.StoreIntrinsic(
                "store.unknown",
                [value, basePtr, new SemanticExpression.Constant(bakedDisp, i64, evidence)],
                evidence)
            {
                AccessWidth = byteWidth
            });
            return;
        }

        preStmts.Add(new SemanticStatement.StoreIntrinsic("store.unknown", [value, outPtr], evidence)
        {
            AccessWidth = byteWidth
        });
    }

    private static bool TryLowerArm64Intrinsic(
        SemanticExpression.RuntimeIntrinsic intr,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        SemanticExpression? reachingCompare,
        string coreLib,
        int pointerSize,
        bool lowerBitfieldInserts,
        out SemanticExpression lowered)
    {
        lowered = intr;
        var ev = intr.Evidence;
        var i32 = new TypeConstraint.Integer(32, Signedness.Signed, ev);
        var u32 = new TypeConstraint.Integer(32, Signedness.Unsigned, ev);
        var i64 = new TypeConstraint.Integer(64, Signedness.Signed, ev);
        var u64 = new TypeConstraint.Integer(64, Signedness.Unsigned, ev);
        var boolType = new TypeConstraint.Integer(1, Signedness.Unsigned, ev);

        if (!intr.Name.StartsWith("arm64.", StringComparison.Ordinal))
        {
            return false;
        }

        var op = intr.Name["arm64.".Length..];

        // 1. 条件码 `arm64.condition.<cc>`：仅在最终降层轮次（`ConditionFolding` 与 `RemoveStackProtector` 已处理跨块 NZCV 后）兜底残余条件内建！
        if (op.StartsWith("condition.", StringComparison.Ordinal))
        {
            if (!lowerBitfieldInserts)
            {
                return false;
            }

            var cc = op["condition.".Length..].ToLowerInvariant();
            if (reachingCompare is SemanticExpression.RuntimeIntrinsic { Arguments: [var lhs, var rhs] })
            {
                var binOp = MapArm64ConditionOperator(cc, lhs.Type is TypeConstraint.Float || rhs.Type is TypeConstraint.Float);
                if (binOp is not null)
                {
                    lowered = new SemanticExpression.Binary(binOp, lhs, rhs, boolType, ev);
                    return true;
                }
            }

            if (intr.Arguments is [var condArg])
            {
                var derefCond = SemanticDefinitions.Deref(condArg, definitions);
                if (derefCond is SemanticExpression.Binary { Operator: "compare" or "compare.f", Left: var cLhs, Right: var cRhs })
                {
                    var isFloatCmp = derefCond is SemanticExpression.Binary { Operator: "compare.f" }
                        || cLhs.Type is TypeConstraint.Float
                        || cRhs.Type is TypeConstraint.Float;
                    var cmpOp = MapArm64ConditionOperator(cc, isFloatCmp);
                    if (cmpOp is not null)
                    {
                        lowered = new SemanticExpression.Binary(cmpOp, cLhs, cRhs, boolType, ev);
                        return true;
                    }
                }

                if (derefCond is SemanticExpression.RuntimeIntrinsic { Name: "compare" or "compare.f", Arguments: [var iLhs, var iRhs] } cmpIntr)
                {
                    var isFloatCmp = cmpIntr.Name == "compare.f"
                        || iLhs.Type is TypeConstraint.Float
                        || iRhs.Type is TypeConstraint.Float;
                    var cmpOp = MapArm64ConditionOperator(cc, isFloatCmp);
                    if (cmpOp is not null)
                    {
                        lowered = new SemanticExpression.Binary(cmpOp, iLhs, iRhs, boolType, ev);
                        return true;
                    }
                }

                var zero = new SemanticExpression.Constant(0, condArg.Type is TypeConstraint.Unknown ? i32 : condArg.Type, ev);
                var binOp = MapArm64ConditionOperator(cc, condArg.Type is TypeConstraint.Float) ?? "!=";
                lowered = new SemanticExpression.Binary(binOp, condArg, zero, boolType, ev);
                return true;
            }

            lowered = new SemanticExpression.Constant(cc is "al" or "nv", boolType, ev);
            return true;
        }

        switch (op)
        {
            case "tbz" or "tbnz" when intr.Arguments is [var tbVal, var tbBit]:
            {
                var valType = tbVal.Type is TypeConstraint.Integer ? tbVal.Type : u64;
                var shifted = SemanticConstants.TryInt64(tbBit, out var b) && b == 0
                    ? tbVal
                    : new SemanticExpression.Binary(">>u", tbVal, tbBit, valType, ev);
                var masked = new SemanticExpression.Binary("&", shifted, new SemanticExpression.Constant(1L, valType, ev), valType, ev);
                lowered = new SemanticExpression.Binary(
                    op == "tbz" ? "==" : "!=",
                    masked,
                    new SemanticExpression.Constant(0L, valType, ev),
                    boolType,
                    ev);
                return true;
            }

            case "ushll" or "ushll2" or "sshll" or "sshll2" when intr.Arguments.Length is 1 or 2:
            {
                var signed = op.StartsWith('s');
                var resType = intr.Type is TypeConstraint.Integer { Width: <= 64 } it ? it : (signed ? i64 : u64);
                var extended = new SemanticExpression.Unary(signed ? "sign_extend" : "zero_extend", intr.Arguments[0], resType, ev);
                if (intr.Arguments.Length == 2 && (!SemanticConstants.TryInt64(intr.Arguments[1], out var sh) || sh != 0))
                {
                    lowered = new SemanticExpression.Binary("<<", extended, intr.Arguments[1], resType, ev);
                }
                else
                {
                    lowered = extended;
                }

                return true;
            }

            case "shrn" or "shrn2" or "xtn" or "xtn2" when intr.Arguments.Length is 1 or 2:
            {
                var narrowType = intr.Type is TypeConstraint.Integer { Width: <= 64 } it ? it : u32;
                var src = intr.Arguments[0];
                if (op.StartsWith("shrn", StringComparison.Ordinal) && intr.Arguments.Length == 2)
                {
                    src = new SemanticExpression.Binary(">>u", src, intr.Arguments[1], src.Type is TypeConstraint.Integer ? src.Type : u64, ev);
                }

                lowered = new SemanticExpression.Unary("truncate", src, narrowType, ev);
                return true;
            }

            case "shl" or "ushl" or "sshl" when intr.Arguments is [var shVal, var shAmt]:
            {
                var resType = intr.Type is TypeConstraint.Integer { Width: <= 64 } it ? it : (op == "sshl" ? i64 : u64);
                if (SymbolicAddressLattice.TryEvaluateConstantInt64(shAmt, definitions, out var constShift))
                {
                    if (constShift == 0)
                    {
                        lowered = shVal;
                        return true;
                    }

                    if (constShift > 0)
                    {
                        lowered = new SemanticExpression.Binary("<<", shVal, new SemanticExpression.Constant((int)constShift, i32, ev), resType, ev);
                        return true;
                    }

                    var rightOp = op == "sshl" ? ">>" : ">>u";
                    lowered = new SemanticExpression.Binary(rightOp, shVal, new SemanticExpression.Constant((int)(-constShift), i32, ev), resType, ev);
                    return true;
                }

                if (op == "shl")
                {
                    lowered = new SemanticExpression.Binary("<<", shVal, shAmt, resType, ev);
                    return true;
                }

                // 动态有符号移位：s >= 0 ? (v << s) : (v >> (-s))
                var nonNeg = new SemanticExpression.Binary(">=", shAmt, new SemanticExpression.Constant(0, i32, ev), boolType, ev);
                var leftArm = new SemanticExpression.Binary("<<", shVal, shAmt, resType, ev);
                var negAmt = new SemanticExpression.Unary("-", shAmt, i32, ev);
                var rightArm = new SemanticExpression.Binary(op == "sshl" ? ">>" : ">>u", shVal, negAmt, resType, ev);
                lowered = new SemanticExpression.RuntimeIntrinsic("ssa.select", [nonNeg, leftArm, rightArm], resType, ev);
                return true;
            }

            case "addv" when intr.Arguments is [var vecArg]:
            {
                var (elemBytes, count) = InferSimdShape(intr, vecArg);
                var laneType = new TypeConstraint.Integer(Math.Max(8, elemBytes * 8), Signedness.Signed, ev);
                if (count <= 1)
                {
                    lowered = new SemanticExpression.Unary("cast", vecArg, intr.Type is TypeConstraint.Integer ? intr.Type : laneType, ev);
                    return true;
                }

                SemanticExpression? sum = null;
                for (var k = 0; k < count; k++)
                {
                    var lane = ExtractLaneOrSlice(vecArg, k, elemBytes, laneType, definitions, ev);
                    sum = sum is null ? lane : new SemanticExpression.Binary("+", sum, lane, i32, ev);
                }

                lowered = intr.Type is TypeConstraint.Integer { Width: < 32 } narrowRes
                    ? new SemanticExpression.Unary("cast", sum!, narrowRes, ev)
                    : sum!;
                return true;
            }

            case "umaxv" or "smaxv" or "uminv" or "sminv" when intr.Arguments is [var vecArg]:
            {
                var isMax = op.Contains("max", StringComparison.Ordinal);
                var signed = op.StartsWith('s');
                var (elemBytes, count) = InferSimdShape(intr, vecArg);
                var laneType = new TypeConstraint.Integer(Math.Max(8, elemBytes * 8), signed ? Signedness.Signed : Signedness.Unsigned, ev);
                var mathKey = new TypeKey(coreLib, "System", "Math");
                var methodName = isMax ? "Max" : "Min";
                SemanticExpression? acc = null;
                for (var k = 0; k < Math.Max(1, count); k++)
                {
                    var lane = ExtractLaneOrSlice(vecArg, k, elemBytes, laneType, definitions, ev);
                    acc = acc is null
                        ? lane
                        : new SemanticExpression.Call(new MethodKey(mathKey, methodName), methodName, null, [acc, lane], CallDispatch.Direct, laneType, ev);
                }

                lowered = acc!;
                return true;
            }

            case "smax" or "smin" or "umax" or "umin" or "fmax" or "fmin" or "fmaxnm" or "fminnm"
                when intr.Arguments is [var mLeft, var mRight]:
            {
                var isMax = op.Contains("max", StringComparison.Ordinal);
                var isFloat32 = mLeft.Type is TypeConstraint.Float { Width: 32 } || intr.Type is TypeConstraint.Float { Width: 32 };
                var mathOwner = new TypeKey(coreLib, "System", isFloat32 ? "MathF" : "Math");
                var methodName = isMax ? "Max" : "Min";
                var resType = intr.Type is TypeConstraint.Unknown ? mLeft.Type : intr.Type;
                lowered = new SemanticExpression.Call(
                    new MethodKey(mathOwner, methodName),
                    methodName,
                    null,
                    [mLeft, mRight],
                    CallDispatch.Direct,
                    resType,
                    ev);
                return true;
            }

            case "cmeq" or "cmlt" or "cmle" or "cmgt" or "cmge" or "cmhi" or "cmhs"
                or "fcmeq" or "fcmlt" or "fcmle" or "fcmgt" or "fcmge"
                when intr.Arguments.Length is 1 or 2:
            {
                var isFloat = op.StartsWith('f');
                var a = intr.Arguments[0];
                var b = intr.Arguments.Length == 2
                    ? intr.Arguments[1]
                    : isFloat
                        ? new SemanticExpression.Constant(0f, a.Type is TypeConstraint.Float ? a.Type : new TypeConstraint.Float(32, ev), ev)
                        : new SemanticExpression.Constant(0, a.Type is TypeConstraint.Integer ? a.Type : i32, ev);
                var cmpOp = op switch
                {
                    "cmeq" or "fcmeq" => "==",
                    "cmlt" or "fcmlt" => "<",
                    "cmle" or "fcmle" => "<=",
                    "cmgt" or "fcmgt" => ">",
                    "cmge" or "fcmge" => ">=",
                    "cmhi" => ">u",
                    "cmhs" => ">=u",
                    _ => "=="
                };
                var cond = new SemanticExpression.Binary(cmpOp, a, b, boolType, ev);
                var maskType = intr.Type is TypeConstraint.Integer { Width: <= 64 } it ? it : u64;
                var allOnes = maskType is TypeConstraint.Integer { Width: <= 32 }
                    ? new SemanticExpression.Constant(-1, maskType, ev)
                    : new SemanticExpression.Constant(-1L, maskType, ev);
                var allZeros = maskType is TypeConstraint.Integer { Width: <= 32 }
                    ? new SemanticExpression.Constant(0, maskType, ev)
                    : new SemanticExpression.Constant(0L, maskType, ev);
                lowered = new SemanticExpression.RuntimeIntrinsic("ssa.select", [cond, allOnes, allZeros], maskType, ev);
                return true;
            }

            case "bsl" or "bit" or "bif" when intr.Arguments.Length == 3:
            {
                // BSL(mask, a, b) = (a & mask) | (b & ~mask)
                // BIT(dst, src, mask) = (src & mask) | (dst & ~mask)
                // BIF(dst, src, mask) = (dst & mask) | (src & ~mask)
                var (mask, whenOne, whenZero) = op switch
                {
                    "bsl" => (intr.Arguments[0], intr.Arguments[1], intr.Arguments[2]),
                    "bit" => (intr.Arguments[2], intr.Arguments[1], intr.Arguments[0]),
                    _ => (intr.Arguments[2], intr.Arguments[0], intr.Arguments[1])
                };

                var maskDef = mask is SemanticExpression.Local mLoc && definitions.TryGetValue(mLoc.Id, out var md) ? md : mask;
                if (maskDef is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "ssa.select" or "cselect",
                        Arguments: [var selCond, var tConst, var fConst]
                    }
                    && SemanticConstants.TryInt64(tConst, out var tv) && tv == -1
                    && SemanticConstants.TryInt64(fConst, out var fv) && fv == 0)
                {
                    var resT = intr.Type is TypeConstraint.Unknown ? whenOne.Type : intr.Type;
                    lowered = new SemanticExpression.RuntimeIntrinsic("ssa.select", [selCond, whenOne, whenZero], resT, ev);
                    return true;
                }

                var bitType = intr.Type is TypeConstraint.Integer { Width: <= 64 } it ? it : u64;
                var leftPart = new SemanticExpression.Binary("&", whenOne, mask, bitType, ev);
                var notMask = new SemanticExpression.Unary("~", mask, bitType, ev);
                var rightPart = new SemanticExpression.Binary("&", whenZero, notMask, bitType, ev);
                lowered = new SemanticExpression.Binary("|", leftPart, rightPart, bitType, ev);
                return true;
            }

            case "store_writeback" or "address_writeback" or "load_writeback"
                when intr.Arguments is [var wbBaseExpr, var wbDeltaExpr]:
            {
                var resT = intr.Type is TypeConstraint.Unknown ? wbBaseExpr.Type : intr.Type;
                lowered = new SemanticExpression.Binary("+", wbBaseExpr, wbDeltaExpr, resT, ev);
                return true;
            }

            case "fsqrt" or "frintp" or "frintm" or "frintz" or "frintn" or "frinta" or "fabs"
                when intr.Arguments is [{ Type: TypeConstraint.Float { Width: 32 or 64 } } fnArg]
                    && intr.Type is TypeConstraint.Float { Width: 32 or 64 } or TypeConstraint.Unknown:
            {
                var isF32 = fnArg.Type is TypeConstraint.Float { Width: 32 } || intr.Type is TypeConstraint.Float { Width: 32 };
                var fType = isF32 ? new TypeConstraint.Float(32, ev) : new TypeConstraint.Float(64, ev);
                var owner = new TypeKey(coreLib, "System", isF32 ? "MathF" : "Math");
                var methodName = op switch
                {
                    "fsqrt" => "Sqrt",
                    "frintp" => "Ceiling",
                    "frintm" => "Floor",
                    "frintz" => "Truncate",
                    "fabs" => "Abs",
                    _ => "Round"
                };
                lowered = new SemanticExpression.Call(new MethodKey(owner, methodName), methodName, null, [fnArg], CallDispatch.Direct, fType, ev);
                return true;
            }

            case "fabd" or "fmin" or "fminnm" or "fmax" or "fmaxnm"
                when intr.Arguments is [{ Type: TypeConstraint.Float { Width: 32 or 64 } } fArgA, { Type: TypeConstraint.Float { Width: 32 or 64 } } fArgB]
                    && intr.Type is TypeConstraint.Float { Width: 32 or 64 } or TypeConstraint.Unknown:
            {
                var isF32 = fArgA.Type is TypeConstraint.Float { Width: 32 } || intr.Type is TypeConstraint.Float { Width: 32 };
                var fType = isF32 ? new TypeConstraint.Float(32, ev) : new TypeConstraint.Float(64, ev);
                var owner = new TypeKey(coreLib, "System", isF32 ? "MathF" : "Math");
                if (op == "fabd")
                {
                    var diff = new SemanticExpression.Binary("-f", fArgA, fArgB, fType, ev);
                    lowered = new SemanticExpression.Call(new MethodKey(owner, "Abs"), "Abs", null, [diff], CallDispatch.Direct, fType, ev);
                    return true;
                }

                var minMaxName = op.StartsWith("fmin", StringComparison.Ordinal) ? "Min" : "Max";
                lowered = new SemanticExpression.Call(new MethodKey(owner, minMaxName), minMaxName, null, [fArgA, fArgB], CallDispatch.Direct, fType, ev);
                return true;
            }

            case "rev" or "rev32" or "rev64" when intr.Arguments is [var revArg]:
            {
                var bpKey = new TypeKey(coreLib, "System.Buffers.Binary", "BinaryPrimitives");
                var resType = intr.Type is TypeConstraint.Integer ? intr.Type : revArg.Type;
                lowered = new SemanticExpression.Call(
                    new MethodKey(bpKey, "ReverseEndianness"),
                    "ReverseEndianness",
                    null,
                    [revArg],
                    CallDispatch.Direct,
                    resType,
                    ev);
                return true;
            }

            case "rev16" when intr.Arguments is [var r16Arg]:
            {
                var resT = r16Arg.Type is TypeConstraint.Integer { Width: 64 } ? u64 : u32;
                var maskLo = resT.Width == 64
                    ? new SemanticExpression.Constant(0x00FF00FF00FF00FFL, resT, ev)
                    : new SemanticExpression.Constant(0x00FF00FF, resT, ev);
                var sh8 = new SemanticExpression.Constant(8, i32, ev);
                var hi = new SemanticExpression.Binary("<<", new SemanticExpression.Binary("&", r16Arg, maskLo, resT, ev), sh8, resT, ev);
                var lo = new SemanticExpression.Binary("&", new SemanticExpression.Binary(">>u", r16Arg, sh8, resT, ev), maskLo, resT, ev);
                lowered = new SemanticExpression.Binary("|", hi, lo, intr.Type is TypeConstraint.Integer ? intr.Type : resT, ev);
                return true;
            }

            case "clz" when intr.Arguments is [var clzArg]:
            {
                var bitOps = new TypeKey(coreLib, "System.Numerics", "BitOperations");
                var argUnsigned = clzArg.Type is TypeConstraint.Integer { Width: 64 }
                    ? new SemanticExpression.Unary("cast", clzArg, u64, ev)
                    : new SemanticExpression.Unary("cast", clzArg, u32, ev);
                lowered = new SemanticExpression.Call(
                    new MethodKey(bitOps, "LeadingZeroCount"),
                    "LeadingZeroCount",
                    null,
                    [argUnsigned],
                    CallDispatch.Direct,
                    i32,
                    ev);
                return true;
            }

            case "rbit" when intr.Arguments is [var rbitArg]:
            {
                // 纯 32/64 位并行位反转表达式（零内建依赖）
                var is64 = rbitArg.Type is TypeConstraint.Integer { Width: 64 } || intr.Type is TypeConstraint.Integer { Width: 64 };
                var uType = is64 ? u64 : u32;
                SemanticExpression v = new SemanticExpression.Unary("cast", rbitArg, uType, ev);
                ReadOnlySpan<(long Mask, int Shift)> stages = is64
                    ? [(unchecked((long)0x5555555555555555UL), 1), (unchecked((long)0x3333333333333333UL), 2), (unchecked((long)0x0F0F0F0F0F0F0F0FUL), 4)]
                    : [(0x55555555L, 1), (0x33333333L, 2), (0x0F0F0F0FL, 4)];
                foreach (var (m, s) in stages)
                {
                    var mc = is64 ? new SemanticExpression.Constant(m, uType, ev) : new SemanticExpression.Constant((int)m, uType, ev);
                    var sc = new SemanticExpression.Constant(s, i32, ev);
                    var p1 = new SemanticExpression.Binary("&", new SemanticExpression.Binary(">>u", v, sc, uType, ev), mc, uType, ev);
                    var p2 = new SemanticExpression.Binary("<<", new SemanticExpression.Binary("&", v, mc, uType, ev), sc, uType, ev);
                    v = new SemanticExpression.Binary("|", p1, p2, uType, ev);
                }

                var bpKey = new TypeKey(coreLib, "System.Buffers.Binary", "BinaryPrimitives");
                lowered = new SemanticExpression.Call(
                    new MethodKey(bpKey, "ReverseEndianness"),
                    "ReverseEndianness",
                    null,
                    [v],
                    CallDispatch.Direct,
                    intr.Type is TypeConstraint.Integer ? intr.Type : uType,
                    ev);
                return true;
            }

            case "umulh" when intr.Arguments is [var mulA, var mulB]:
            {
                // 纯 64 位无符号高半积（兼容 .NET Standard 2.1 / Unity，无需 UInt128）
                var a = new SemanticExpression.Unary("cast", mulA, u64, ev);
                var b = new SemanticExpression.Unary("cast", mulB, u64, ev);
                var c32 = new SemanticExpression.Constant(32, i32, ev);
                var mask32 = new SemanticExpression.Constant(0xFFFFFFFFL, u64, ev);
                var aLo = new SemanticExpression.Binary("&", a, mask32, u64, ev);
                var aHi = new SemanticExpression.Binary(">>u", a, c32, u64, ev);
                var bLo = new SemanticExpression.Binary("&", b, mask32, u64, ev);
                var bHi = new SemanticExpression.Binary(">>u", b, c32, u64, ev);
                var p0 = new SemanticExpression.Binary(">>u", new SemanticExpression.Binary("*", aLo, bLo, u64, ev), c32, u64, ev);
                var p1 = new SemanticExpression.Binary("*", aHi, bLo, u64, ev);
                var p2 = new SemanticExpression.Binary("*", aLo, bHi, u64, ev);
                var mid = new SemanticExpression.Binary("+", p0, new SemanticExpression.Binary("+", new SemanticExpression.Binary("&", p1, mask32, u64, ev), new SemanticExpression.Binary("&", p2, mask32, u64, ev), u64, ev), u64, ev);
                var high = new SemanticExpression.Binary(
                    "+",
                    new SemanticExpression.Binary("*", aHi, bHi, u64, ev),
                    new SemanticExpression.Binary(
                        "+",
                        new SemanticExpression.Binary(">>u", p1, c32, u64, ev),
                        new SemanticExpression.Binary("+", new SemanticExpression.Binary(">>u", p2, c32, u64, ev), new SemanticExpression.Binary(">>u", mid, c32, u64, ev), u64, ev),
                        u64,
                        ev),
                    u64,
                    ev);
                lowered = intr.Type is TypeConstraint.Integer && !TypeConstraintShape.Same(intr.Type, u64)
                    ? new SemanticExpression.Unary("cast", high, intr.Type, ev)
                    : high;
                return true;
            }

            case "ubfx" or "sbfx" when intr.Arguments is [var bfSrc, var lsbExpr, var widthExpr]
                && SemanticConstants.TryInt64(lsbExpr, out var lsb)
                && SemanticConstants.TryInt64(widthExpr, out var wBits)
                && lsb >= 0 && wBits is > 0 and < 64 && lsb + wBits <= 64:
            {
                if (op == "ubfx")
                {
                    var uRes = intr.Type is TypeConstraint.Integer { Width: <= 64 } it ? it : (wBits <= 32 ? u32 : u64);
                    var shifted = lsb == 0 ? bfSrc : new SemanticExpression.Binary(">>u", bfSrc, new SemanticExpression.Constant((int)lsb, i32, ev), u64, ev);
                    var mask = (long)((1UL << (int)wBits) - 1UL);
                    var masked = new SemanticExpression.Binary("&", shifted, new SemanticExpression.Constant(mask, u64, ev), u64, ev);
                    lowered = uRes.Width < 64 ? new SemanticExpression.Unary("cast", masked, uRes, ev) : masked;
                    return true;
                }
                else
                {
                    var regBits = bfSrc.Type is TypeConstraint.Integer { Width: 32 } ? 32 : 64;
                    if (lsb + wBits > regBits) regBits = 64;
                    var sType = regBits == 32 ? i32 : i64;
                    var leftShift = regBits - (int)(lsb + wBits);
                    var rightShift = regBits - (int)wBits;
                    SemanticExpression sVal = new SemanticExpression.Unary("cast", bfSrc, sType, ev);
                    if (leftShift > 0)
                    {
                        sVal = new SemanticExpression.Binary("<<", sVal, new SemanticExpression.Constant(leftShift, i32, ev), sType, ev);
                    }

                    if (rightShift > 0)
                    {
                        sVal = new SemanticExpression.Binary(">>", sVal, new SemanticExpression.Constant(rightShift, i32, ev), sType, ev);
                    }

                    lowered = intr.Type is TypeConstraint.Integer { Width: <= 64 } it && !TypeConstraintShape.Same(it, sType)
                        ? new SemanticExpression.Unary("cast", sVal, it, ev)
                        : sVal;
                    return true;
                }
            }

            case "bfi" or "bfxil" when lowerBitfieldInserts
                && intr.Arguments is [var bfDst, var bfIns, var lsbExpr, var widthExpr]
                && SemanticConstants.TryInt64(lsbExpr, out var lsb)
                && SemanticConstants.TryInt64(widthExpr, out var wBits)
                && lsb >= 0 && wBits is > 0 and < 64 && lsb + wBits <= 64
                && bfDst.Type is TypeConstraint.Integer
                && bfIns.Type is TypeConstraint.Integer:
            {
                var resT = intr.Type is TypeConstraint.Integer { Width: <= 64 } it ? it : u64;
                var lowMask = (1UL << (int)wBits) - 1UL;
                if (op == "bfi")
                {
                    var clearMask = unchecked((long)~(lowMask << (int)lsb));
                    var cleared = new SemanticExpression.Binary("&", bfDst, new SemanticExpression.Constant(clearMask, resT, ev), resT, ev);
                    var maskedIns = new SemanticExpression.Binary("&", bfIns, new SemanticExpression.Constant(unchecked((long)lowMask), resT, ev), resT, ev);
                    var shiftedIns = lsb == 0 ? maskedIns : new SemanticExpression.Binary("<<", maskedIns, new SemanticExpression.Constant((int)lsb, i32, ev), resT, ev);
                    lowered = new SemanticExpression.Binary("|", cleared, shiftedIns, resT, ev);
                    return true;
                }
                else
                {
                    var cleared = new SemanticExpression.Binary("&", bfDst, new SemanticExpression.Constant(unchecked((long)~lowMask), resT, ev), resT, ev);
                    var shiftedIns = lsb == 0 ? bfIns : new SemanticExpression.Binary(">>u", bfIns, new SemanticExpression.Constant((int)lsb, i32, ev), resT, ev);
                    var maskedIns = new SemanticExpression.Binary("&", shiftedIns, new SemanticExpression.Constant(unchecked((long)lowMask), resT, ev), resT, ev);
                    lowered = new SemanticExpression.Binary("|", cleared, maskedIns, resT, ev);
                    return true;
                }
            }

            case "add" when intr.Arguments is [var addL, var addR]:
                lowered = new SemanticExpression.Binary("+", addL, addR, intr.Type is TypeConstraint.Unknown ? i64 : intr.Type, ev);
                return true;

            case "sub" when intr.Arguments is [var subL, var subR]:
                lowered = new SemanticExpression.Binary("-", subL, subR, intr.Type is TypeConstraint.Unknown ? i64 : intr.Type, ev);
                return true;

            default:
                _ = pointerSize;
                return false;
        }
    }

    private static string? MapArm64ConditionOperator(string cc, bool isFloat) => cc switch
    {
        "eq" => "==",
        "ne" => "!=",
        "lt" or "mi" => "<",
        "le" => "<=",
        "gt" => ">",
        "ge" or "pl" => ">=",
        "lo" or "cc" => isFloat ? "<" : "<u",
        "ls" => isFloat ? "<=" : "<=u",
        "hi" => isFloat ? ">" : ">u",
        "hs" or "cs" => isFloat ? ">=" : ">=u",
        _ => null
    };

    private static (int ElemBytes, int Count) InferSimdShape(
        SemanticExpression.RuntimeIntrinsic intr,
        SemanticExpression vecArg)
    {
        if (UnifiedMemoryFacts.VectorFormatEvidence.Read(intr.Evidence) is { } fmt)
        {
            return fmt;
        }

        if (UnifiedMemoryFacts.VectorFormatEvidence.Read(vecArg.Evidence) is { } argFmt)
        {
            return argFmt;
        }

        var elemBits = intr.Type is TypeConstraint.Integer { Width: > 0 and <= 64 and var w } ? w : 32;
        var elemBytes = Math.Max(1, elemBits / 8);
        return (elemBytes, Math.Clamp(16 / elemBytes, 1, 16));
    }

    private static SemanticExpression ExtractLaneOrSlice(
        SemanticExpression vec,
        int laneIdx,
        int elemBytes,
        TypeConstraint laneType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        EvidenceSet ev)
    {
        if (BitSliceAlgebra.TryExtractExpressionSlice(vec, laneIdx * elemBytes, elemBytes, laneType, ev, definitions, null, default, 8, out var sliced))
        {
            return sliced;
        }

        var idxConst = new SemanticExpression.Constant(laneIdx, new TypeConstraint.Integer(32, Signedness.Signed, ev), ev);
        return new SemanticExpression.RuntimeIntrinsic("load.compound_part", [vec, idxConst], laneType, ev)
        {
            AccessWidth = elemBytes
        };
    }
}
