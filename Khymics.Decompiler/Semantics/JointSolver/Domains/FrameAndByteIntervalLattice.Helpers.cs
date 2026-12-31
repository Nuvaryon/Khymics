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
    internal static bool TryCanonicalFrameOffset(
        ImmutableArray<SemanticExpression> addrArgs,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize,
        out long offset)
    {
        offset = 0;
        if (addrArgs.Length is not (1 or 2))
        {
            return false;
        }

        long extra = 0;
        if (addrArgs.Length == 2
            && !SymbolicAddressLattice.TryEvaluateConstantInt64(addrArgs[1], definitions, out extra))
        {
            return false;
        }

        if (!TrySingleExprFrameOffset(addrArgs[0], definitions, pointerSize, out var baseOff))
        {
            return false;
        }

        offset = baseOff + extra;
        return true;
    }

    internal static bool TrySingleExprFrameOffset(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize,
        out long offset)
    {
        while (expr is SemanticExpression.Unary { Operator: "from_pointer", Operand: var fpInner })
        {
            expr = fpInner;
        }

        if (UnifiedMemoryFacts.FrameOffset(expr, definitions, 0, pointerSize) is { } direct)
        {
            offset = direct;
            return true;
        }

        var form = Analyst.AddressForm.Of(expr, definitions, pointerSize);
        if (form.IsFrame)
        {
            offset = form.Constant;
            return true;
        }

        offset = 0;
        return false;
    }

    private static Dictionary<int, SemanticExpression> BuildEffectiveFrameDefinitions(
        SemanticMethod method,
        Dictionary<int, SemanticExpression> singleDefs,
        int pointerSize)
    {
        var multiRhs = new Dictionary<int, List<SemanticExpression>>();
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var rhs }
                && !singleDefs.ContainsKey(tgt.Id))
            {
                if (!multiRhs.TryGetValue(tgt.Id, out var list))
                {
                    multiRhs[tgt.Id] = list = [];
                }

                list.Add(rhs);
            }
        }

        if (multiRhs.Count == 0)
        {
            return singleDefs;
        }

        var augmented = new Dictionary<int, SemanticExpression>(singleDefs);
        var changed = true;
        for (var round = 0; changed && round < 4; round++)
        {
            changed = false;
            foreach (var (locId, arms) in multiRhs)
            {
                if (augmented.ContainsKey(locId))
                {
                    continue;
                }

                long? agreedOffset = null;
                SemanticExpression? representative = null;
                var allFrame = true;
                foreach (var rhs in arms)
                {
                    if (rhs is SemanticExpression.Local self && self.Id == locId)
                    {
                        continue;
                    }

                    if (!EvaluationEffects.AnyObservable(rhs)
                        && TrySingleExprFrameOffset(rhs, augmented, pointerSize, out var armOff))
                    {
                        if (agreedOffset is { } prev && prev != armOff)
                        {
                            allFrame = false;
                            break;
                        }

                        agreedOffset = armOff;
                        representative ??= rhs;
                    }
                    else
                    {
                        allFrame = false;
                        break;
                    }
                }

                if (allFrame && agreedOffset is not null && representative is not null)
                {
                    augmented[locId] = representative;
                    changed = true;
                }
            }
        }

        return augmented;
    }

    private static bool MentionsFrameRoot(
        ImmutableArray<SemanticExpression> args,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        foreach (var arg in args)
        {
            foreach (var n in SemanticExpressionWalk.All(arg))
            {
                if (n is SemanticExpression.Unknown u && UnifiedMemoryFacts.IsStackPointerLiveIn(u.Reason))
                {
                    return true;
                }

                if (n is SemanticExpression.Local loc
                    && definitions.TryGetValue(loc.Id, out var def)
                    && FramePointerAddressFolding.TryLostStackPointer(def, out _))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static SemanticMethod ForwardImmutablePrologueParameterSpills(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize,
        ref int folded)
    {
        var entryBlock = method.Blocks.FirstOrDefault(b => b.Id == method.EntryBlockId);
        if (entryBlock is null)
        {
            return method;
        }

        // 收集在入口块任何可抛指令/分支之前写入的 `store.unknown(param, sp, off)`（含 1/2/4/8B 标量与引用形参）
        var prologueSpills = new Dictionary<long, (int StmtIdx, int Width, SemanticExpression.Parameter Param)>();
        for (var i = 0; i < entryBlock.Statements.Length; i++)
        {
            var st = entryBlock.Statements[i];
            if (st is SemanticStatement.StoreIntrinsic
                {
                    Name: "store.unknown",
                    Arguments: [SemanticExpression.Parameter param, .. var addrArgs]
                } store
                && addrArgs.Length is 1 or 2
                && TryCanonicalFrameOffset(addrArgs, definitions, pointerSize, out var pOff))
            {
                var pw = store.AccessWidth > 0
                    ? store.AccessWidth
                    : (param.Type is TypeConstraint.ManagedValue && param.Index == 0 ? pointerSize : UnifiedMemoryFacts.Width(param.Type, pointerSize) ?? 0);
                if (pw is 1 or 2 or 4 or 8
                    && !prologueSpills.Any(kv => kv.Key != pOff && Overlaps(kv.Key, kv.Value.Width, pOff, pw)))
                {
                    prologueSpills[pOff] = (i, pw, param);
                }

                continue;
            }

            if (SemanticExpressionWalk.All(st).Any(n =>
                n is SemanticExpression.Call
                || (n is SemanticExpression.RuntimeIntrinsic ri && ri.Name.StartsWith("call.", StringComparison.Ordinal))))
            {
                break;
            }
        }

        if (prologueSpills.Count == 0)
        {
            return method;
        }

        // 若该形参自身在方法中被重赋值、或该槽存在任何其它重叠写入或逃逸，则剔除
        var writtenParams = new HashSet<int>();
        foreach (var blk in method.Blocks)
        {
            for (var si = 0; si < blk.Statements.Length; si++)
            {
                var st = blk.Statements[si];
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Parameter wp })
                {
                    writtenParams.Add(wp.Index);
                }

                if (st is SemanticStatement.StoreIntrinsic { Arguments: var sArgs } store
                    && UnifiedMemoryFacts.StoreBaseIndex(store) is { } bIdx
                    && bIdx >= 1 && bIdx < sArgs.Length)
                {
                    if (TryCanonicalFrameOffset(sArgs[bIdx..], definitions, pointerSize, out var wOff))
                    {
                        var sw = store.AccessWidth > 0
                            ? store.AccessWidth
                            : (bIdx == 2 ? pointerSize * 2 : (UnifiedMemoryFacts.Width(sArgs[0].Type, pointerSize) ?? pointerSize));
                        foreach (var (spOff, info) in prologueSpills.ToList())
                        {
                            if (blk.Id == entryBlock.Id && si == info.StmtIdx)
                            {
                                continue;
                            }

                            if (Overlaps(spOff, info.Width, wOff, sw))
                            {
                                prologueSpills.Remove(spOff);
                            }
                        }
                    }
                    else if (MentionsFrameRoot(sArgs[bIdx..], definitions))
                    {
                        return method;
                    }
                }

                foreach (var expr in SemanticExpressionWalk.All(st))
                {
                    if (expr is SemanticExpression.Call c)
                    {
                        if (c.Receiver is { } r && TrySingleExprFrameOffset(r, definitions, pointerSize, out var ro))
                        {
                            foreach (var k in prologueSpills.Keys.Where(k => Overlaps(k, prologueSpills[k].Width, ro, 64)).ToList())
                            {
                                prologueSpills.Remove(k);
                            }
                        }

                        foreach (var ca in c.Arguments)
                        {
                            if (TrySingleExprFrameOffset(ca, definitions, pointerSize, out var ao))
                            {
                                foreach (var k in prologueSpills.Keys.Where(k => Overlaps(k, prologueSpills[k].Width, ao, 64)).ToList())
                                {
                                    prologueSpills.Remove(k);
                                }
                            }
                        }
                    }
                    else if (expr is SemanticExpression.RuntimeIntrinsic { Name: var riName, Arguments: var riArgs }
                        && riName.StartsWith("call.", StringComparison.Ordinal))
                    {
                        foreach (var ria in riArgs)
                        {
                            if (TrySingleExprFrameOffset(ria, definitions, pointerSize, out var rao))
                            {
                                var ext = EstimateLocalBlockSubObjectExtent(blk, rao, definitions, pointerSize);
                                foreach (var k in prologueSpills.Keys.Where(k => Overlaps(k, prologueSpills[k].Width, rao, ext)).ToList())
                                {
                                    prologueSpills.Remove(k);
                                }
                            }
                        }
                    }
                }
            }
        }

        foreach (var (spOff, info) in prologueSpills.ToList())
        {
            if (writtenParams.Contains(info.Param.Index))
            {
                prologueSpills.Remove(spOff);
            }
        }

        if (prologueSpills.Count == 0)
        {
            return method;
        }

        var replacedLoads = 0;
        var deadSpillStmts = prologueSpills.Values.Select(v => v.StmtIdx).ToHashSet();
        var outBlocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var blk in method.Blocks)
        {
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
            for (var si = 0; si < blk.Statements.Length; si++)
            {
                if (blk.Id == entryBlock.Id && deadSpillStmts.Contains(si))
                {
                    continue;
                }

                var nextStmt = SemanticExpressionRewrite.Statement(blk.Statements[si], expr =>
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown",
                            Arguments: var lArgs
                        } load
                        && lArgs.Length is 1 or 2
                        && TryCanonicalFrameOffset(lArgs, definitions, pointerSize, out var lOff)
                        && prologueSpills.TryGetValue(lOff, out var pInfo))
                    {
                        var lw = load.AccessWidth > 0 ? load.AccessWidth : (UnifiedMemoryFacts.Width(load.Type, pointerSize) ?? pointerSize);
                        if (lw == pInfo.Width)
                        {
                            replacedLoads++;
                            return CoerceScalarToSlotType(
                                pInfo.Param,
                                load.Type is TypeConstraint.Unknown ? pInfo.Param.Type : load.Type,
                                null,
                                method.Method.DeclaringType,
                                pointerSize,
                                load.Evidence);
                        }
                    }

                    return expr;
                });
                builder.Add(nextStmt);
            }

            outBlocks.Add(blk with { Statements = builder.ToImmutable() });
        }

        if (replacedLoads == 0)
        {
            return method;
        }

        folded += replacedLoads;
        return SemanticReachability.WithBlocks(method, outBlocks);
    }

    internal static SemanticMethod ForwardPrimitiveFrameReceiverCalls(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize,
        ref int folded)
    {
        var changedAny = false;
        var localFolded = 0;
        var outBlocks = new List<SemanticBlock>(method.Blocks.Count);

        static int? PrimitiveBytes(TypeKey key) =>
            key.Namespace == "System"
                ? key.Name switch
                {
                    "Boolean" or "Byte" or "SByte" => 1,
                    "Int16" or "UInt16" or "Char" => 2,
                    "Int32" or "UInt32" or "Single" => 4,
                    "Int64" or "UInt64" or "Double" => 8,
                    _ => null
                }
                : null;

        static TypeConstraint PrimitiveConstraint(TypeKey key, EvidenceSet ev) =>
            key.Name switch
            {
                "Single" => new TypeConstraint.Float(32, ev),
                "Double" => new TypeConstraint.Float(64, ev),
                "Boolean" => new TypeConstraint.Integer(1, Signedness.Unsigned, ev),
                "Byte" => new TypeConstraint.Integer(8, Signedness.Unsigned, ev),
                "SByte" => new TypeConstraint.Integer(8, Signedness.Signed, ev),
                "Int16" => new TypeConstraint.Integer(16, Signedness.Signed, ev),
                "UInt16" => new TypeConstraint.Integer(16, Signedness.Unsigned, ev),
                "Char" => new TypeConstraint.Integer(16, Signedness.Unsigned, ev, IsCharacter: true),
                "Int32" => new TypeConstraint.Integer(32, Signedness.Signed, ev),
                "UInt32" => new TypeConstraint.Integer(32, Signedness.Unsigned, ev),
                "Int64" => new TypeConstraint.Integer(64, Signedness.Signed, ev),
                "UInt64" => new TypeConstraint.Integer(64, Signedness.Unsigned, ev),
                _ => new TypeConstraint.ManagedValue(key, ev)
            };

        foreach (var blk in method.Blocks)
        {
            var activeScalarByOff = new Dictionary<long, (int Width, SemanticExpression Value)>();
            var activeFakeBoxTypeByOff = new Dictionary<long, TypeKey>();
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
            var blkChanged = false;

            foreach (var stmt in blk.Statements)
            {
                var nextStmt = SemanticExpressionRewrite.Statement(stmt, expr =>
                {
                    if (expr is SemanticExpression.Call
                        {
                            Receiver: { } fbRecv,
                            Method: { DeclaringType: { Namespace: "System", Name: "Enum" or "ValueType" or "Object" }, Name: "ToString" or "GetHashCode" or "Equals" or "CompareTo" or "HasFlag" }
                        } fbCall
                        && lookup is not null
                        && TrySingleExprFrameOffset(fbRecv, definitions, pointerSize, out var fbOff)
                        && activeFakeBoxTypeByOff.TryGetValue(fbOff, out var boxedVt)
                        && activeScalarByOff.TryGetValue(fbOff + pointerSize * 2L, out var payloadVal))
                    {
                        var receiverConstraint = lookup.DirectBaseType(boxedVt) is { Namespace: "System", Name: "Enum" }
                            ? (TypeConstraint)new TypeConstraint.Enum(boxedVt, new TypeConstraint.Integer(payloadVal.Width * 8, Signedness.Signed, fbCall.Evidence), fbCall.Evidence)
                            : new TypeConstraint.ManagedValue(boxedVt, fbCall.Evidence);
                        var coercedPayload = CoerceScalarToSlotType(payloadVal.Value, receiverConstraint, lookup, method.Method.DeclaringType, pointerSize, fbCall.Evidence);
                        localFolded++;
                        return fbCall with { Receiver = coercedPayload };
                    }

                    if (expr is SemanticExpression.Call
                        {
                            Receiver: { } recv,
                            Method: { DeclaringType: var declType, Name: "ToString" or "GetHashCode" or "Equals" or "CompareTo" }
                        } call
                        && PrimitiveBytes(declType) is { } pBytes
                        && TrySingleExprFrameOffset(recv, definitions, pointerSize, out var rOff))
                    {
                        var targetType = PrimitiveConstraint(declType, call.Evidence);
                        if (activeScalarByOff.TryGetValue(rOff, out var stored)
                            && stored.Width == pBytes
                            && !EvaluationEffects.AnyObservable(stored.Value))
                        {
                            localFolded++;
                            return call with
                            {
                                Receiver = CoerceScalarToSlotType(stored.Value, targetType, lookup, method.Method.DeclaringType, pointerSize, call.Evidence)
                            };
                        }

                        if (recv.Type is not TypeConstraint.Float and not TypeConstraint.ManagedValue)
                        {
                            var derefLoad = new SemanticExpression.RuntimeIntrinsic("load.unknown", [recv], targetType, call.Evidence)
                            {
                                AccessWidth = pBytes
                            };
                            localFolded++;
                            return call with { Receiver = derefLoad };
                        }
                    }

                    return expr;
                });

                if (!ReferenceEquals(nextStmt, stmt))
                {
                    blkChanged = true;
                }

                if (nextStmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: var sArgs } uStore
                    && sArgs.Length is 2 or 3
                    && TryCanonicalFrameOffset(sArgs[1..], definitions, pointerSize, out var wOff))
                {
                    var sw = uStore.AccessWidth > 0 ? uStore.AccessWidth : (UnifiedMemoryFacts.Width(sArgs[0].Type, pointerSize) ?? pointerSize);
                    foreach (var k in activeScalarByOff.Keys.Where(k => Overlaps(k, activeScalarByOff[k].Width, wOff, Math.Max(1, sw))).ToList())
                    {
                        activeScalarByOff.Remove(k);
                    }

                    if (sw == pointerSize
                        && SemanticDefinitions.Deref(sArgs[0], definitions) is SemanticExpression.RuntimeIntrinsic klassIntr
                        && BoxingFacts.TypeOf(klassIntr) is { } fbKey)
                    {
                        activeFakeBoxTypeByOff[wOff] = fbKey;
                    }
                    else
                    {
                        activeFakeBoxTypeByOff.Remove(wOff);
                    }

                    if (sw is 1 or 2 or 4 or 8 && !EvaluationEffects.AnyObservable(sArgs[0]))
                    {
                        activeScalarByOff[wOff] = (sw, sArgs[0]);
                    }
                }
                else if (nextStmt is SemanticStatement.StoreIntrinsic { Name: "store.compound", Arguments: var cArgs } cStore
                    && UnifiedMemoryFacts.StoreBaseIndex(cStore) == 2
                    && cArgs.Length is 3 or 4
                    && TryCanonicalFrameOffset(cArgs[2..], definitions, pointerSize, out var cOff))
                {
                    var l0w = UnifiedMemoryFacts.Width(cArgs[0].Type, pointerSize);
                    var l1w = UnifiedMemoryFacts.Width(cArgs[1].Type, pointerSize);
                    var laneW = cStore.AccessWidth > 0 ? cStore.AccessWidth / 2 : (l0w is 4 or 8 && l0w == l1w ? l0w.Value : pointerSize);
                    foreach (var k in activeScalarByOff.Keys.Where(k => Overlaps(k, activeScalarByOff[k].Width, cOff, Math.Max(2, laneW * 2))).ToList())
                    {
                        activeScalarByOff.Remove(k);
                    }

                    if (laneW is 4 or 8)
                    {
                        if (!EvaluationEffects.AnyObservable(cArgs[0]))
                        {
                            activeScalarByOff[cOff] = (laneW, cArgs[0]);
                        }

                        if (!EvaluationEffects.AnyObservable(cArgs[1]))
                        {
                            activeScalarByOff[cOff + laneW] = (laneW, cArgs[1]);
                        }
                    }
                }
                else if (SemanticExpressionWalk.All(nextStmt).Any(n =>
                    (n is SemanticExpression.Call c && (c.StructureReturn is not null || c.Receiver is not null || !c.Arguments.IsEmpty))
                    || (n is SemanticExpression.RuntimeIntrinsic ri && ri.Name.StartsWith("call.", StringComparison.Ordinal))))
                {
                    // 保守：遇到把栈帧地址传出的调用时清空对应偏移
                    foreach (var n in SemanticExpressionWalk.All(nextStmt))
                    {
                        if (n is SemanticExpression.Call mc)
                        {
                            if (mc.Receiver is { } mr && TrySingleExprFrameOffset(mr, definitions, pointerSize, out var mro))
                            {
                                foreach (var k in activeScalarByOff.Keys.Where(k => Overlaps(k, activeScalarByOff[k].Width, mro, 64)).ToList())
                                {
                                    activeScalarByOff.Remove(k);
                                }
                            }

                            foreach (var ma in mc.Arguments)
                            {
                                if (TrySingleExprFrameOffset(ma, definitions, pointerSize, out var mao))
                                {
                                    foreach (var k in activeScalarByOff.Keys.Where(k => Overlaps(k, activeScalarByOff[k].Width, mao, 64)).ToList())
                                    {
                                        activeScalarByOff.Remove(k);
                                    }
                                }
                            }
                        }
                    }
                }

                builder.Add(nextStmt);
            }

            if (blkChanged)
            {
                changedAny = true;
                outBlocks.Add(blk with { Statements = builder.ToImmutable() });
            }
            else
            {
                outBlocks.Add(blk);
            }
        }

        if (!changedAny)
        {
            return method;
        }

        folded += localFolded;
        return SemanticReachability.WithBlocks(method, outBlocks);
    }

    private static TypeConstraint? ChoosePromotedScalarType(
        IEnumerable<TypeConstraint> candidates,
        int width,
        int pointerSize,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        EvidenceSet evidence)
    {
        TypeConstraint? best = null;
        foreach (var t in candidates)
        {
            if (t is TypeConstraint.Unknown)
            {
                continue;
            }

            if (t is TypeConstraint.ManagedReference or TypeConstraint.Enum)
            {
                return t;
            }

            if (t is TypeConstraint.ManagedValue { Type: var vt }
                && (UnifiedMemoryFacts.Width(t, pointerSize) == width || lookup?.UnboxedInstanceSize(vt, context) == width))
            {
                return t;
            }

            if (t is TypeConstraint.Float)
            {
                best = t;
            }
            else if (t is TypeConstraint.Integer && best is null)
            {
                best = t;
            }
        }

        if (best is null && width > 8)
        {
            return null;
        }

        return best ?? new TypeConstraint.Integer(width * 8, Signedness.Signed, evidence);
    }

    public static SemanticMethod NormalizePrimitiveMValueFieldWrites(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup);
        var changed = false;
        var outBlocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var blkChanged = false;
            var stmts = block.Statements.ToBuilder();
            for (var i = 0; i < stmts.Count; i++)
            {
                if (stmts[i] is SemanticStatement.Assign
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
                    var newRhs = mRhs is SemanticExpression.Constant mc && primLoc.Type is TypeConstraint.ManagedValue
                        ? mc with { Type = primLoc.Type }
                        : CoerceScalarToSlotType(mRhs, primLoc.Type, lookup, method.Method.DeclaringType, pointerSize, mAssign.Evidence);
                    stmts[i] = new SemanticStatement.Assign(primLoc, newRhs, mAssign.Evidence);
                    blkChanged = true;
                    changed = true;
                }
            }

            outBlocks.Add(blkChanged ? block with { Statements = stmts.ToImmutable() } : block);
        }

        return changed ? SemanticReachability.WithBlocks(method, outBlocks) : method;
    }

    private static SemanticExpression CoerceScalarToSlotType(
        SemanticExpression expr,
        TypeConstraint slotType,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        int pointerSize,
        EvidenceSet evidence)
    {
        if (expr is SemanticExpression.Constant
            && TypeConstraintShape.Same(expr.Type, slotType)
            && slotType is TypeConstraint.Integer { Width: > 1 } or TypeConstraint.Float or TypeConstraint.ManagedReference)
        {
            return expr;
        }

        if (UnifiedMemoryFacts.IsZeroOrDefaultExpression(expr))
        {
            return UnifiedMemoryFacts.BuildZeroOrDefaultForType(slotType, lookup, context, evidence);
        }

        if (slotType is TypeConstraint.ManagedReference
            && expr is SemanticExpression.Unary
            {
                Operator: "cast" or "to_pointer",
                Operand: { Type: TypeConstraint.ManagedReference } innerRef
            }
            && (TypeConstraintShape.Same(innerRef.Type, slotType) || AccessPathTyping.Fits(innerRef.Type, slotType, pointerSize)))
        {
            return innerRef;
        }

        if (TypeConstraintShape.Same(expr.Type, slotType) || AccessPathTyping.Fits(expr.Type, slotType, pointerSize))
        {
            return expr;
        }

        if (expr is SemanticExpression.Constant constExpr
            && slotType is TypeConstraint.Integer { Width: (1 or 8 or 16 or 32 or 64) and var slotBits }
            && SemanticConstants.TryInt64(constExpr, out var rawConstVal)
            && BitSliceAlgebra.TryMaterializeConstantBits(unchecked((ulong)rawConstVal), slotBits == 1 ? 1 : slotBits / 8, slotType, evidence, out var narrowedConst))
        {
            return narrowedConst;
        }

        if (slotType is TypeConstraint.ManagedReference && expr.Type is TypeConstraint.Integer or TypeConstraint.NativePointer)
        {
            return new SemanticExpression.Unary("cast", expr, slotType, evidence);
        }

        if (expr.Type is TypeConstraint.ManagedReference && slotType is TypeConstraint.Integer or TypeConstraint.NativePointer)
        {
            return new SemanticExpression.Unary("cast", expr, slotType, evidence);
        }

        if ((slotType is TypeConstraint.Float { Width: var fw } && expr.Type is TypeConstraint.Integer { Width: var iw } && fw == iw)
            || (slotType is TypeConstraint.Integer { Width: var iw2 } && expr.Type is TypeConstraint.Float { Width: var fw2 } && iw2 == fw2))
        {
            return new SemanticExpression.Unary("bit_cast", expr, slotType, evidence);
        }

        return new SemanticExpression.Unary("cast", expr, slotType, evidence);
    }

    private static HashSet<int> CollectReadLocalIds(SemanticMethod method)
    {
        var set = new HashSet<int>();
        foreach (var blk in method.Blocks)
        {
            foreach (var st in blk.Statements)
            {
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var rhs })
                {
                    foreach (var n in SemanticExpressionWalk.All(rhs))
                    {
                        if (n is SemanticExpression.Local rl) set.Add(rl.Id);
                    }
                }
                else
                {
                    foreach (var n in SemanticExpressionWalk.All(st))
                    {
                        if (n is SemanticExpression.Local rl) set.Add(rl.Id);
                    }
                }
            }
        }

        return set;
    }

    private static bool Overlaps(long s1, long len1, long s2, long len2) =>
        s1 < s2 + len2 && s2 < s1 + len1;

    private static int NextFreshLocalId(SemanticMethod method)
    {
        var max = 1;
        foreach (var blk in method.Blocks)
        {
            foreach (var st in blk.Statements)
            {
                foreach (var n in SemanticExpressionWalk.All(st))
                {
                    if (n is SemanticExpression.Local loc && loc.Id < SemanticLocalRenumbering.NestedBase && loc.Id >= max)
                    {
                        max = loc.Id + 1;
                    }
                }
            }
        }

        return max;
    }
}
