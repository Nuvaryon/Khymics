using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

public static partial class BitSliceRegisterLattice
{
    private static SemanticExpression? TryUnpackPackedStructArgument(
        SemanticExpression rawArg,
        TypeConstraint.ManagedValue declared,
        IReadOnlyDictionary<int, SemanticExpression> defsAt,
        IInstanceFieldLookup fields,
        TypeKey context,
        int pointerSize,
        Khymics.Decompiler.Evidence.EvidenceSet evidence)
    {
        var owner = declared.Type;
        if (BitSliceAlgebra.IsPrimitiveSystemValueType(owner)
            || FrameByteIntervals.IsByRefLikeType(owner, fields)
            || IsEnumLikeLayout(owner, fields, context)
            || fields.UnboxedInstanceSize(owner, context) is not (>= 1 and <= 8 and var structSize))
        {
            return null;
        }

        var rawLayout = fields.ValueTypeInstanceFields(owner, context);
        if (rawLayout is not { Length: >= 1 })
        {
            var probed = ImmutableArray.CreateBuilder<ValueTypeField>();
            for (var off = 0; off < structSize; off++)
            {
                if (fields.FindInstanceField(owner, off, context) is { } fb)
                {
                    probed.Add(new ValueTypeField(fb.Key, off, fb.Type));
                }
            }

            if (probed.Count == 0)
            {
                return null;
            }

            rawLayout = probed.ToImmutable();
        }

        var ordered = rawLayout.Value.OrderBy(f => f.Offset).ToArray();
        var prevEnd = 0;
        foreach (var fld in ordered)
        {
            if (fld.Offset < prevEnd
                || UnifiedMemoryFacts.FieldByteWidth(fld.Type, fields, context, pointerSize) is not (> 0 and var fw)
                || fld.Offset + fw > structSize)
            {
                return null;
            }

            if (fields.InstanceFieldsAt(owner, fld.Offset, context).Count > 1)
            {
                return null;
            }

            prevEnd = fld.Offset + fw;
        }

        var actualStructEnd = prevEnd;
        var fieldAccess = fields as IDeclaredFieldAccessibility;
        var word = rawArg is SemanticExpression.Local argLoc && defsAt.TryGetValue(argLoc.Id, out var argDef)
            && (argDef is SemanticExpression.Binary { Operator: "|" } or SemanticExpression.Constant or SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi" })
            ? argDef
            : rawArg;

        if (word is SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi" }
            && TryUnpackOwnFieldBfiChain(word, owner, ordered, defsAt, fields, context, pointerSize) is { } ownValue)
        {
            return ownValue;
        }

        if (SemanticConstants.TryInt64(word, out var knownBits))
        {
            var uBits = unchecked((ulong)knownBits);
            if (uBits == 0)
            {
                return new SemanticExpression.RuntimeIntrinsic("Default", [], declared, evidence);
            }

            var constArgs = ImmutableArray.CreateBuilder<SemanticExpression>(ordered.Length);
            var constMembers = ImmutableArray.CreateBuilder<FieldKey>(ordered.Length);
            var constTypes = ImmutableArray.CreateBuilder<TypeConstraint>(ordered.Length);
            var consumedMask = 0UL;

            foreach (var fld in ordered)
            {
                var fw = UnifiedMemoryFacts.FieldByteWidth(fld.Type, fields, context, pointerSize)!.Value;
                var fMask = fw == 8 ? ulong.MaxValue : (1UL << (fw * 8)) - 1UL;
                var rawSlice = (uBits >> (fld.Offset * 8)) & fMask;
                consumedMask |= fMask << (fld.Offset * 8);

                if (fld.Type is TypeConstraint.Float)
                {
                    return null;
                }

                if (fld.Type is TypeConstraint.Integer { Width: 1 }
                    || fld.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } })
                {
                    if (rawSlice > 1)
                    {
                        return null;
                    }

                    if (rawSlice == 0)
                    {
                        continue;
                    }

                    if (!IsFieldAccessible(fld.Key, context, fieldAccess))
                    {
                        return null;
                    }

                    object boolBoxed = fld.Type is TypeConstraint.Integer { Width: 1 } ? 1 : true;
                    constArgs.Add(new SemanticExpression.Constant(boolBoxed, fld.Type, evidence));
                    constMembers.Add(fld.Key);
                    constTypes.Add(fld.Type);
                    continue;
                }

                if (rawSlice == 0)
                {
                    continue;
                }

                if (!IsFieldAccessible(fld.Key, context, fieldAccess)
                    || !BitSliceAlgebra.TryMaterializeConstantBits(rawSlice, fw, fld.Type, evidence, out var matConst))
                {
                    return null;
                }

                constArgs.Add(matConst);
                constMembers.Add(fld.Key);
                constTypes.Add(fld.Type);
            }

            if ((uBits & ~consumedMask) != 0 || constArgs.Count == 0)
            {
                return null;
            }

            return BuildPackedStructInitializerOrCtor(owner, declared, ordered, constArgs.ToImmutable(), constMembers.ToImmutable(), constTypes.ToImmutable(), fields, context, fieldAccess, evidence);
        }

        if (word is not SemanticExpression.Binary { Operator: "|" })
        {
            return null;
        }

        var pieces = new List<(int ByteOffset, int PreservedBytes, SemanticExpression Expr)>();
        if (!TryCollectPackedOrLeaves(word, outerByteShift: 0, outerMask: null, defsAt, pointerSize, actualStructEnd, pieces)
            || pieces.Count == 0)
        {
            return null;
        }

        var fieldByOffset = ordered.ToDictionary(f => f.Offset);
        var seenFieldOffsets = new HashSet<int>();
        var builtPieces = new List<(int Offset, FieldKey Key, TypeConstraint Type, SemanticExpression Arg)>(pieces.Count);

        foreach (var (byteOff, preservedBytes, leafExpr) in pieces)
        {
            if (!fieldByOffset.TryGetValue(byteOff, out var targetFld) || !seenFieldOffsets.Add(byteOff))
            {
                return null;
            }

            if (!IsFieldAccessible(targetFld.Key, context, fieldAccess))
            {
                return null;
            }

            var fieldBytes = UnifiedMemoryFacts.FieldByteWidth(targetFld.Type, fields, context, pointerSize)!.Value;
            if (targetFld.Type is TypeConstraint.Float)
            {
                return null;
            }

            if (Math.Min(actualStructEnd - byteOff, preservedBytes) > fieldBytes)
            {
                return null;
            }

            SemanticExpression coercedArg;
            if (targetFld.Type is TypeConstraint.Integer { Width: 1 }
                || targetFld.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } })
            {
                if (leafExpr.Type is not TypeConstraint.Integer { Width: 1 }
                    && leafExpr.Type is not TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } })
                {
                    return null;
                }

                coercedArg = leafExpr;
            }
            else if (TypeConstraintShape.Same(leafExpr.Type, targetFld.Type))
            {
                coercedArg = leafExpr;
            }
            else if (SemanticConstants.TryInt64(leafExpr, out var leafConstBits)
                && BitSliceAlgebra.TryMaterializeConstantBits(unchecked((ulong)leafConstBits), fieldBytes, targetFld.Type, evidence, out var leafConst))
            {
                coercedArg = leafConst;
            }
            else
            {
                coercedArg = new SemanticExpression.Unary("cast", leafExpr, targetFld.Type, evidence);
            }

            builtPieces.Add((byteOff, targetFld.Key, targetFld.Type, coercedArg));
        }

        builtPieces.Sort((a, b) => a.Offset.CompareTo(b.Offset));
        var finalArgs = builtPieces.Select(p => p.Arg).ToImmutableArray();
        var finalMembers = builtPieces.Select(p => p.Key).ToImmutableArray();
        var finalTypes = builtPieces.Select(p => p.Type).ToImmutableArray();
        return BuildPackedStructInitializerOrCtor(owner, declared, ordered, finalArgs, finalMembers, finalTypes, fields, context, fieldAccess, evidence);

        static SemanticExpression? BuildPackedStructInitializerOrCtor(
            TypeKey structKey,
            TypeConstraint.ManagedValue decl,
            ValueTypeField[] layoutOrdered,
            ImmutableArray<SemanticExpression> args,
            ImmutableArray<FieldKey> memberKeys,
            ImmutableArray<TypeConstraint> paramTypes,
            IInstanceFieldLookup lkp,
            TypeKey callerCtx,
            IDeclaredFieldAccessibility? access,
            Khymics.Decompiler.Evidence.EvidenceSet ev)
        {
            var canUsePositionalCtor = args.Length == layoutOrdered.Length
                && lkp is ITrivialConstructorLookup trivial
                && trivial.TrivialConstructorFields(structKey, args.Length) is { } ctorFields
                && ctorFields.Length == memberKeys.Length
                && ctorFields.Zip(memberKeys).All(pair => FieldKey.TokenCompatibleEquals(pair.First, pair.Second));

            if (!canUsePositionalCtor)
            {
                foreach (var mk in memberKeys)
                {
                    if (!IsFieldAccessible(mk, callerCtx, access))
                    {
                        return null;
                    }
                }
            }

            return new SemanticExpression.NewObject(structKey, args, decl, ev, paramTypes)
            {
                Members = canUsePositionalCtor ? default : memberKeys
            };
        }

        static bool TryCollectPackedOrLeaves(
            SemanticExpression expr,
            int outerByteShift,
            ulong? outerMask,
            IReadOnlyDictionary<int, SemanticExpression> defs,
            int ptrSize,
            int totalStructBytes,
            List<(int ByteOffset, int PreservedBytes, SemanticExpression Expr)> result)
        {
            if (expr is SemanticExpression.Binary { Operator: "|", Left: var l, Right: var r })
            {
                return TryCollectPackedOrLeaves(l, outerByteShift, outerMask, defs, ptrSize, totalStructBytes, result)
                    && TryCollectPackedOrLeaves(r, outerByteShift, outerMask, defs, ptrSize, totalStructBytes, result);
            }

            if (expr is SemanticExpression.Binary { Operator: "&", Left: var ml, Right: var mr })
            {
                var (valSide, maskSide) = SemanticConstants.TryInt64(mr, out var mBits)
                    ? (ml, mBits)
                    : SemanticConstants.TryInt64(ml, out mBits)
                        ? (mr, mBits)
                        : (null, 0L);
                if (valSide is null)
                {
                    return false;
                }

                var uMask = unchecked((ulong)maskSide);
                var combined = outerMask.HasValue ? (outerMask.Value & uMask) : uMask;
                if (combined == 0)
                {
                    return false;
                }

                return TryCollectPackedOrLeaves(valSide, outerByteShift, combined, defs, ptrSize, totalStructBytes, result);
            }

            if (expr is SemanticExpression.Binary { Operator: "<<" or "<<u", Left: var shVal, Right: var shAmt }
                && SemanticConstants.TryInt64(shAmt, out var shBits))
            {
                if (shBits < 0 || shBits >= 64 || shBits % 8 != 0)
                {
                    return false;
                }

                ulong? shiftedMask = null;
                if (outerMask.HasValue)
                {
                    var sm = outerMask.Value >> (int)shBits;
                    if (sm == 0)
                    {
                        return false;
                    }

                    shiftedMask = sm;
                }

                return TryCollectPackedOrLeaves(shVal, outerByteShift + (int)(shBits / 8), shiftedMask, defs, ptrSize, totalStructBytes, result);
            }

            int? explicitMaskBytes = null;
            ulong? nonExactSubMask = null;
            if (outerMask.HasValue)
            {
                explicitMaskBytes = outerMask.Value switch
                {
                    0xFFUL => 1,
                    0xFFFFUL => 2,
                    0xFFFFFFFFUL => 4,
                    ulong.MaxValue => 8,
                    _ => null
                };
                if (explicitMaskBytes is null)
                {
                    var highestBit = 63 - System.Numerics.BitOperations.LeadingZeroCount(outerMask.Value);
                    if ((highestBit + 1) is (8 or 16 or 32 or 64) and var mBits)
                    {
                        explicitMaskBytes = mBits / 8;
                        nonExactSubMask = outerMask.Value;
                    }
                    else
                    {
                        return false;
                    }
                }
            }

            var cur = expr;
            var naturalMaxBytes = UnifiedMemoryFacts.Width(cur.Type, ptrSize) ?? 8;
            for (var d = 0; d < 4; d++)
            {
                if (cur is SemanticExpression.Unary { Operator: "zero_extend", Operand: var zeInner })
                {
                    var innerW = UnifiedMemoryFacts.Width(zeInner.Type, ptrSize) ?? 8;
                    if (zeInner.Type is TypeConstraint.Integer { Signedness: Signedness.Signed, Width: < 32 }
                        && (explicitMaskBytes is null || explicitMaskBytes.Value > innerW))
                    {
                        return false;
                    }

                    naturalMaxBytes = Math.Min(naturalMaxBytes, innerW);
                    cur = zeInner;
                    continue;
                }

                if (cur is SemanticExpression.Unary
                    {
                        Operator: "cast" or "uint_convert" or "int_convert" or "sign_extend",
                        Operand: var cInner,
                        Type: TypeConstraint.Integer { Width: var outerBits, Signedness: var outerSign }
                    })
                {
                    var innerW = UnifiedMemoryFacts.Width(cInner.Type, ptrSize) ?? (outerBits / 8);
                    if ((cInner.Type is TypeConstraint.Integer { Signedness: Signedness.Signed } || outerSign == Signedness.Signed)
                        && outerBits > innerW * 8
                        && explicitMaskBytes is null
                        && outerByteShift + innerW < totalStructBytes)
                    {
                        return false;
                    }

                    if (outerSign == Signedness.Unsigned && outerBits / 8 < naturalMaxBytes)
                    {
                        naturalMaxBytes = outerBits / 8;
                    }

                    if (explicitMaskBytes is { } emb && emb == innerW)
                    {
                        cur = cInner;
                        naturalMaxBytes = emb;
                        continue;
                    }

                    if (cInner.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                        || (outerSign == Signedness.Unsigned && outerBits == innerW * 8)
                        || outerByteShift + innerW >= totalStructBytes)
                    {
                        naturalMaxBytes = Math.Min(naturalMaxBytes, innerW);
                        cur = cInner;
                        continue;
                    }

                    cur = cInner;
                    continue;
                }

                break;
            }

            var finalPreserved = explicitMaskBytes ?? naturalMaxBytes;
            if (nonExactSubMask is { } subMask)
            {
                var maskIntType = new TypeConstraint.Integer(finalPreserved <= 4 ? 32 : 64, Signedness.Unsigned, cur.Evidence);
                object maskLiteral = finalPreserved <= 4 ? unchecked((int)(uint)subMask) : unchecked((long)subMask);
                cur = new SemanticExpression.Binary(
                    "&",
                    cur,
                    new SemanticExpression.Constant(maskLiteral, maskIntType, cur.Evidence),
                    maskIntType,
                    cur.Evidence);
            }

            result.Add((outerByteShift, finalPreserved, cur));
            return true;
        }
    }

    private static bool TryProjectStructByteSlice(
        SemanticExpression expr,
        int sliceBytes,
        TypeConstraint expectedType,
        IReadOnlyDictionary<int, SemanticExpression> defsAt,
        IInstanceFieldLookup fields,
        AccessPathResolver resolver,
        TypeKey context,
        int pointerSize,
        Khymics.Decompiler.Evidence.EvidenceSet evidence,
        out SemanticExpression projected)
    {
        projected = default!;
        var cur = expr;
        var extraByteShift = 0;

        // 剥离外层无损整数宽度转换与字节对齐右移 `(word >> 8*b)`，严禁穿过已丢弃高位的窄视图（AShiftCannotRecoverBitsLostByANarrowerView）
        for (var d = 0; d < 4; d++)
        {
            if (cur is SemanticExpression.Unary
                {
                    Operator: "cast" or "zero_extend" or "sign_extend" or "uint_convert" or "int_convert" or "truncate" or "bit_cast",
                    Operand: var innerOp
                } u)
            {
                var outerBytes = UnifiedMemoryFacts.Width(u.Type, pointerSize) ?? 8;
                var innerBytes = innerOp.Type is TypeConstraint.ManagedValue { Type: var innerMv }
                    ? fields.UnboxedInstanceSize(innerMv, context) ?? 8
                    : UnifiedMemoryFacts.Width(innerOp.Type, pointerSize) ?? 8;
                var preservedBytes = Math.Min(outerBytes, innerBytes);
                if (extraByteShift + sliceBytes <= preservedBytes
                    && !(u.Operator == "bit_cast" && extraByteShift > 0))
                {
                    cur = innerOp;
                    continue;
                }

                break;
            }

            if (cur is SemanticExpression.Local sLoc && defsAt.TryGetValue(sLoc.Id, out var sDef)
                && sDef is SemanticExpression.Binary { Operator: ">>" or ">>u" or "&" })
            {
                cur = sDef;
                continue;
            }

            if (cur is SemanticExpression.Binary { Operator: "&", Left: var mL, Right: var mR })
            {
                var (mInner, mConst, mOk) = SemanticConstants.TryInt64(mR, out var mrVal)
                    ? (mL, mrVal, true)
                    : SemanticConstants.TryInt64(mL, out var mlVal)
                        ? (mR, mlVal, true)
                        : (default!, 0L, false);
                if (mOk)
                {
                    var reqBits = (extraByteShift + sliceBytes) * 8;
                    var reqMask = reqBits >= 64 ? ulong.MaxValue : (1UL << reqBits) - 1UL;
                    if ((unchecked((ulong)mConst) & reqMask) == reqMask)
                    {
                        cur = mInner;
                        continue;
                    }
                }
            }

            if (cur is SemanticExpression.Binary { Operator: ">>" or ">>u", Left: var shL, Right: var shR }
                && SemanticConstants.TryInt64(shR, out var shBits)
                && shBits > 0 && shBits < 64 && shBits % 8 == 0)
            {
                extraByteShift += (int)(shBits / 8);
                cur = shL;
                continue;
            }

            break;
        }

        if (!TryDecomposeRegisterWordOrigin(cur, defsAt, fields, context, pointerSize, out var ownerExpr, out var ownerKey, out var wordByteOff))
        {
            return false;
        }

        var targetByteOff = wordByteOff + extraByteShift;
        if (ResolveNonUnionLeafField(ownerExpr, ownerKey, targetByteOff, sliceBytes, expectedType, fields, resolver, context, pointerSize, evidence) is { } resolved)
        {
            projected = resolved;
            return true;
        }

        return false;
    }

    private static bool TryDecomposeRegisterWordOrigin(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> defsAt,
        IInstanceFieldLookup fields,
        TypeKey context,
        int pointerSize,
        out SemanticExpression ownerExpr,
        out TypeKey ownerKey,
        out int byteOffset)
    {
        ownerExpr = default!;
        ownerKey = default;
        byteOffset = 0;

        var candidate = expr;
        if (candidate is SemanticExpression.Local loc && defsAt.TryGetValue(loc.Id, out var def))
        {
            // 若局部自身已是具名整颗值类型（如形参拷贝），优先保留局部作接收者；若局部是 `load.register_lane` / `load.compound_part` 或联合成员读，穿透到其源！
            if (def is SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Load or "load.compound_part" }
                || IsWholeCoveringUnionFieldRead(def, fields, context, pointerSize, out _, out _))
            {
                candidate = def;
            }
        }

        // 1) `load.register_lane(v, k)` 或 8 字节步长 `load.compound_part(v, k)`（修复 TwoRegisterValueGameTests 第 2 寄存器字读取！）
        if (candidate is SemanticExpression.RuntimeIntrinsic
            {
                Name: RegisterLanes.Load or "load.compound_part",
                Arguments: [var laneOwner, var laneIdxArg, ..]
            } laneIntr
            && SemanticConstants.TryInt64(laneIdxArg, out var laneIdx)
            && laneIdx is >= 0 and <= 1)
        {
            var stepBytes = laneIntr.Name == RegisterLanes.Load
                ? pointerSize
                : (laneIntr.AccessWidth > 0 ? laneIntr.AccessWidth : pointerSize);
            if (stepBytes is 4 or 8)
            {
                var typedOwner = laneOwner;
                if (typedOwner.Type is not TypeConstraint.ManagedValue
                    && typedOwner is SemanticExpression.Local oLoc
                    && defsAt.TryGetValue(oLoc.Id, out var oDef))
                {
                    var rawOwnerDef = oDef is SemanticExpression.Unary { Operator: "box", Operand: var unboxedOwner } ? unboxedOwner : oDef;
                    if (rawOwnerDef.Type is TypeConstraint.ManagedValue)
                    {
                        typedOwner = oLoc with { Type = rawOwnerDef.Type };
                    }
                }

                if (typedOwner.Type is TypeConstraint.ManagedValue { Type: var vt }
                    && !BitSliceAlgebra.IsPrimitiveSystemValueType(vt)
                    && !IsEnumLikeLayout(vt, fields, context)
                    && (fields.UnboxedInstanceSize(vt, context) is > 0 and <= 16 and var vtSize
                        ? laneIdx * stepBytes < vtSize
                        : fields.FindInstanceField(vt, laneIdx * stepBytes, context) is not null))
                {
                    ownerExpr = typedOwner;
                    ownerKey = vt;
                    byteOffset = (int)(laneIdx * stepBytes);
                    return true;
                }
            }
        }

        // 2) 盖满整颗小值类型的联合成员字段（如 `Color32.rgba`）：按小端字节落回真实分数字段 `r / g / b / a`（BytesCutOutOfAWholeValueUnionMemberAreTheChannels）
        if (IsWholeCoveringUnionFieldRead(candidate, fields, context, pointerSize, out var unionOwner, out var unionKey))
        {
            ownerExpr = unionOwner;
            ownerKey = unionKey;
            byteOffset = 0;
            return true;
        }

        // 3) 整颗打包小值类型（`<= 16B` 非枚举非基元结构体）直接作第 0 寄存器字使用（含定为 64 位整数但单一定义为整颗值类型的调用返回局部！）
        var typedDirectExpr = expr;
        if (typedDirectExpr.Type is not TypeConstraint.ManagedValue
            && typedDirectExpr is SemanticExpression.Local dLoc
            && defsAt.TryGetValue(dLoc.Id, out var dDef))
        {
            var rawDirectDef = dDef is SemanticExpression.Unary { Operator: "box", Operand: var unboxedDirect } ? unboxedDirect : dDef;
            if (rawDirectDef.Type is TypeConstraint.ManagedValue)
            {
                typedDirectExpr = dLoc with { Type = rawDirectDef.Type };
            }
        }

        if (typedDirectExpr.Type is TypeConstraint.ManagedValue { Type: var directVt }
            && !BitSliceAlgebra.IsPrimitiveSystemValueType(directVt)
            && !IsEnumLikeLayout(directVt, fields, context)
            && fields.UnboxedInstanceSize(directVt, context) is > 0 and <= 16)
        {
            ownerExpr = typedDirectExpr;
            ownerKey = directVt;
            byteOffset = 0;
            return true;
        }

        return false;
    }

    private static bool IsEnumLikeLayout(TypeKey vt, IInstanceFieldLookup fields, TypeKey context) =>
        fields.DirectBaseType(vt) is { Namespace: "System", Name: "Enum" }
        || fields.FindInstanceField(vt, 0, context) is { Key.Name: "value__" };

    private static bool IsWholeCoveringUnionFieldRead(
        SemanticExpression expr,
        IInstanceFieldLookup fields,
        TypeKey context,
        int pointerSize,
        out SemanticExpression structReceiver,
        out TypeKey structKey)
    {
        structReceiver = default!;
        structKey = default;
        if (expr is not SemanticExpression.Field
            {
                IsStatic: false,
                Receiver: { Type: TypeConstraint.ManagedValue { Type: var vt } } recv,
                Key: var fKey,
                Type: TypeConstraint.Integer
            } fieldRead
            || BitSliceAlgebra.IsPrimitiveSystemValueType(vt)
            || fields.DirectBaseType(vt) is { Namespace: "System", Name: "Enum" })
        {
            return false;
        }

        if (fields.UnboxedInstanceSize(vt, context) is not (> 0 and <= 8 and int ownerSize)
            || UnifiedMemoryFacts.Width(fieldRead.Type, pointerSize) != ownerSize
            || fields.ValueTypeInstanceFields(vt, context) is not { Length: >= 2 } allFields)
        {
            return false;
        }

        // 存在与该整宽整数字段重叠的更窄分量字段（显式内存重叠联合体如 Color32 { int rgba @0; byte r @0, g @1, b @2, a @3 }）
        var isWholeAtZero = allFields.Any(m => m.Key.Name == fKey.Name && m.Offset == 0);
        var hasNarrowerComponent = allFields.Any(m =>
            m.Key.Name != fKey.Name
            && UnifiedMemoryFacts.FieldByteWidth(m.Type, fields, context, pointerSize) is > 0 and var mw
            && mw < ownerSize);
        if (!isWholeAtZero || !hasNarrowerComponent)
        {
            return false;
        }

        structReceiver = recv;
        structKey = vt;
        return true;
    }

    private static bool IsFieldAccessible(FieldKey key, TypeKey callerContext, IDeclaredFieldAccessibility? access)
    {
        if (access?.FieldAccessMask(key.DeclaringType, key.Name) is not { } mask)
        {
            return true;
        }

        if (mask == 6 || TypeKey.SameDefinition(key.DeclaringType, callerContext))
        {
            return true;
        }

        return mask is 3 or 5 && string.Equals(key.DeclaringType.Assembly, callerContext.Assembly, StringComparison.OrdinalIgnoreCase);
    }

    private static SemanticExpression? ResolveNonUnionLeafField(
        SemanticExpression receiver,
        TypeKey ownerKey,
        int byteOffset,
        int sliceBytes,
        TypeConstraint expectedType,
        IInstanceFieldLookup fields,
        AccessPathResolver resolver,
        TypeKey context,
        int pointerSize,
        Khymics.Decompiler.Evidence.EvidenceSet evidence)
    {
        if (fields.ValueTypeInstanceFields(ownerKey, context) is { } members)
        {
            // 优先匹配偏移与字节宽度精确相等的非整宽联合成员（如选 `byte r @0` 而非 `int rgba @0`）
            foreach (var m in members)
            {
                if (m.Offset != byteOffset)
                {
                    continue;
                }

                if ((fields is IInlinedAccessorPolicy policy && !policy.CanAccessFieldDirectly(m.Key, context, receiver.Type))
                    || !IsFieldAccessible(m.Key, context, fields as IDeclaredFieldAccessibility))
                {
                    continue;
                }

                var mw = UnifiedMemoryFacts.FieldByteWidth(m.Type, fields, context, pointerSize);
                if (mw == sliceBytes && IsCompatibleLeafSliceType(m.Type, expectedType, pointerSize))
                {
                    return DistributeVectorLaneField(new SemanticExpression.Field(m.Key, receiver, false, m.Type, evidence));
                }

                if (mw > sliceBytes
                    && m.Type is TypeConstraint.ManagedValue { Type: var nestedVt }
                    && !BitSliceAlgebra.IsPrimitiveSystemValueType(nestedVt)
                    && !IsEnumLikeLayout(nestedVt, fields, context))
                {
                    var nestedRecv = new SemanticExpression.Field(m.Key, receiver, false, m.Type, evidence);
                    if (ResolveNonUnionLeafField(nestedRecv, nestedVt, 0, sliceBytes, expectedType, fields, resolver, context, pointerSize, evidence) is { } nestedLeaf)
                    {
                        return nestedLeaf;
                    }
                }
            }
        }

        resolver.AccessBytes = sliceBytes;
        resolver.ExactWidth = true;
        var resolved = resolver.ResolveValueField(receiver, ownerKey, byteOffset, expectedType, evidence);
        return resolved is not null
            && UnifiedMemoryFacts.FieldByteWidth(resolved.Type, fields, context, pointerSize) == sliceBytes
            && IsCompatibleLeafSliceType(resolved.Type, expectedType, pointerSize)
            ? DistributeVectorLaneField(resolved)
            : null;
    }

    private static SemanticExpression DistributeVectorLaneField(SemanticExpression candidate)
    {
        if (candidate is SemanticExpression.Field
            {
                IsStatic: false,
                Receiver: SemanticExpression.Binary
                {
                    Operator: "+f" or "-f" or "*f" or "/f",
                    Left: var vl,
                    Right: var vr,
                    Type: TypeConstraint.ManagedValue { Type: var vecKey }
                } vecBin,
                Key: var fk,
                Type: TypeConstraint.Float fType
            }
            && TypeKey.SameDefinition(vecKey, fk.DeclaringType))
        {
            var leftLane = vl.Type is TypeConstraint.ManagedValue { Type: var lk } && TypeKey.SameDefinition(lk, vecKey)
                ? DistributeVectorLaneField(new SemanticExpression.Field(fk, vl, false, fType, vl.Evidence))
                : vl;
            var rightLane = vr.Type is TypeConstraint.ManagedValue { Type: var rk } && TypeKey.SameDefinition(rk, vecKey)
                ? DistributeVectorLaneField(new SemanticExpression.Field(fk, vr, false, fType, vr.Evidence))
                : vr;
            if (leftLane.Type is TypeConstraint.Float && rightLane.Type is TypeConstraint.Float)
            {
                return vecBin with { Left = leftLane, Right = rightLane, Type = fType };
            }
        }

        return candidate;
    }

    private static bool IsCompatibleLeafSliceType(TypeConstraint fieldType, TypeConstraint expectedType, int pointerSize)
    {
        if (expectedType is TypeConstraint.Unknown)
        {
            return true;
        }

        var nf = NormalizePrimitiveType(fieldType, pointerSize);
        var ne = NormalizePrimitiveType(expectedType, pointerSize);
        if (nf is TypeConstraint.Float { Width: var fw1 } && ne is TypeConstraint.Float { Width: var fw2 })
        {
            return fw1 == fw2;
        }

        if (nf is TypeConstraint.Float || ne is TypeConstraint.Float)
        {
            return false;
        }

        if (nf is TypeConstraint.Integer or TypeConstraint.Enum && ne is TypeConstraint.Integer or TypeConstraint.Enum)
        {
            return true;
        }

        return AccessPathTyping.Fits(fieldType, expectedType, pointerSize);
    }

    private static SemanticExpression CoerceProjectedSlice(
        SemanticExpression fieldExpr,
        TypeConstraint expectedType,
        Khymics.Decompiler.Evidence.EvidenceSet evidence)
    {
        if (expectedType is TypeConstraint.Unknown || TypeConstraintShape.Same(fieldExpr.Type, expectedType))
        {
            return fieldExpr;
        }

        if (fieldExpr.Type is TypeConstraint.Integer { Width: var fw, Signedness: var fs }
            && expectedType is TypeConstraint.Integer { Width: var ew, Signedness: var es }
            && fw == ew
            && (es == Signedness.Unknown || fs == es))
        {
            return fieldExpr;
        }

        return new SemanticExpression.Unary("cast", fieldExpr, expectedType, evidence);
    }

    private static SemanticExpression NarrowModularOperand(
        SemanticExpression operand,
        TypeConstraint.Integer narrowInt,
        Khymics.Decompiler.Evidence.EvidenceSet evidence)
    {
        var peeled = operand;
        if (peeled is SemanticExpression.Unary
            {
                Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" or "cast",
                Operand: var inner
            }
            && inner.Type is TypeConstraint.Integer { Width: var iw }
            && iw == narrowInt.Width)
        {
            return inner;
        }

        if (operand.Type is TypeConstraint.Integer { Width: var ow } && ow == narrowInt.Width)
        {
            return operand;
        }

        if (SemanticConstants.TryInt64(operand, out var constVal))
        {
            return narrowInt.Width <= 32
                ? new SemanticExpression.Constant(unchecked((int)constVal), narrowInt, evidence)
                : new SemanticExpression.Constant(constVal, narrowInt, evidence);
        }

        return new SemanticExpression.Unary("truncate", operand, narrowInt, evidence);
    }

    /// <summary>
    /// 环同态 <c>Z / 2^w Z</c> 归约（<paramref name="narrowInt"/> 宽度 <c>w ∈ {8, 16, 32}</c>）：
    /// 在窄宽度 <c>w</c> 截断或 <c>w</c> 位算术下，所有左移量 <c>&gt;= w</c> 的高位项恒同余于 <c>0</c>，
    /// 且宽度 <c>&gt;= w</c> 的中间零扩展/符号扩展/重解释转型在模 <c>2^w</c> 下恒等。
    /// </summary>
    private static bool TryReduceModulo2PowW(
        SemanticExpression expr,
        TypeConstraint.Integer narrowInt,
        IReadOnlyDictionary<int, SemanticExpression> defs,
        Khymics.Decompiler.Evidence.EvidenceSet evidence,
        out SemanticExpression reduced,
        out bool simplified,
        int depth = 0)
    {
        reduced = expr;
        simplified = false;
        var w = narrowInt.Width;
        if (depth > 8 || w is not (8 or 16 or 32))
        {
            return false;
        }

        if (expr is SemanticExpression.Local loc
            && defs.TryGetValue(loc.Id, out var locDef)
            && !EvaluationEffects.AnyObservable(locDef))
        {
            if (TryReduceModulo2PowW(locDef, narrowInt, defs, evidence, out var innerLocRed, out var innerLocSimp, depth + 1)
                && innerLocSimp)
            {
                reduced = innerLocRed;
                simplified = true;
                return true;
            }
        }

        // 剥除宽度 >= w 的外层扩展与整数转型链（严禁穿过宽度 < w 的窄截断！）
        if (expr is SemanticExpression.Unary
            {
                Operator: "cast" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "truncate",
                Type: TypeConstraint.Integer { Width: var outerW },
                Operand: var innerOp
            }
            && outerW >= w
            && innerOp.Type is TypeConstraint.Integer { Width: var innerW }
            && innerW >= w)
        {
            if (TryReduceModulo2PowW(innerOp, narrowInt, defs, evidence, out var subRed, out var subSimp, depth + 1) && subSimp)
            {
                reduced = subRed;
                simplified = true;
                return true;
            }

            if (outerW > w && innerW == w)
            {
                reduced = CoerceProjectedSlice(innerOp, narrowInt, evidence);
                simplified = true;
                return true;
            }
        }

        // `(X << k)` 当 `k >= w` 时在 `Z / 2^w Z` 中恒等于 `0`
        if (expr is SemanticExpression.Binary { Operator: "<<" or "shl", Right: var shAmt }
            && SymbolicAddressLattice.TryEvaluateConstantInt64(shAmt, defs, out var shiftBits)
            && shiftBits >= w)
        {
            reduced = new SemanticExpression.Constant(0, narrowInt with { IsZeroLiteral = true }, evidence);
            simplified = true;
            return true;
        }

        // 低 w 位全 1 的按位与掩码在模 `2^w` 下恒等
        if (expr is SemanticExpression.Binary { Operator: "&", Left: var andL, Right: var andR }
            && SemanticConstants.TryInt64(andR, out var maskConst))
        {
            var lowMask = (1UL << w) - 1UL;
            if ((unchecked((ulong)maskConst) & lowMask) == lowMask)
            {
                if (TryReduceModulo2PowW(andL, narrowInt, defs, evidence, out var subAnd, out _, depth + 1))
                {
                    reduced = NarrowModularOperand(subAnd, narrowInt, evidence);
                }
                else
                {
                    reduced = NarrowModularOperand(andL, narrowInt, evidence);
                }

                simplified = true;
                return true;
            }
        }

        // 同态分配到 `|`, `^`, `+`, `-`
        if (expr is SemanticExpression.Binary
            {
                Operator: "|" or "^" or "+" or "-",
                Left: var bL,
                Right: var bR
            } bin)
        {
            var okL = TryReduceModulo2PowW(bL, narrowInt, defs, evidence, out var rL, out var sL, depth + 1);
            var okR = TryReduceModulo2PowW(bR, narrowInt, defs, evidence, out var rR, out var sR, depth + 1);
            if ((okL && sL) || (okR && sR))
            {
                var nL = NarrowModularOperand(okL ? rL : bL, narrowInt, evidence);
                var nR = NarrowModularOperand(okR ? rR : bR, narrowInt, evidence);

                var lZero = SemanticConstants.TryInt64(nL, out var lv) && lv == 0;
                var rZero = SemanticConstants.TryInt64(nR, out var rv) && rv == 0;
                if (bin.Operator is "|" or "^" or "+")
                {
                    if (rZero)
                    {
                        reduced = nL;
                        simplified = true;
                        return true;
                    }

                    if (lZero)
                    {
                        reduced = nR;
                        simplified = true;
                        return true;
                    }
                }
                else if (bin.Operator == "-" && rZero)
                {
                    reduced = nL;
                    simplified = true;
                    return true;
                }

                reduced = new SemanticExpression.Binary(bin.Operator, nL, nR, narrowInt, evidence);
                simplified = true;
                return true;
            }
        }

        return false;
    }

    private static SemanticMethod PropagateUnambiguousLocalTypes(SemanticMethod method)
    {
        var singleDefs = SemanticDefinitions.Collect(method);
        var inferred = new Dictionary<int, TypeConstraint>();
        foreach (var (id, rhs) in singleDefs)
        {
            if (rhs.Type is not TypeConstraint.Unknown
                && rhs is not SemanticExpression.RuntimeIntrinsic { Name: "load.compound" })
            {
                inferred[id] = rhs.Type;
            }
        }

        if (inferred.Count == 0)
        {
            return method;
        }

        var changed = false;
        var blocks = method.Blocks.Select(block => block with
        {
            Statements = [.. block.Statements.Select(stmt => SemanticExpressionRewrite.Statement(stmt, expr =>
            {
                if (expr is SemanticExpression.Local { Type: TypeConstraint.Unknown } loc
                    && inferred.TryGetValue(loc.Id, out var knownType))
                {
                    changed = true;
                    return loc with { Type = knownType };
                }

                return expr;
            }))]
        }).ToList();

        return changed ? SemanticReachability.WithBlocks(method, blocks) : method;
    }

    private static (SemanticMethod Method, int Folded) ProjectWholeValueScalarOperands(
        SemanticMethod method,
        IInstanceFieldLookup fields)
    {
        var context = method.Method.DeclaringType;
        var pointerSize = TargetAbiDescriptor.For(method.Abi).PointerSize;
        var resolver = new AccessPathResolver(fields, context, method.Abi);
        var singleDefs = SemanticDefinitions.Collect(method);
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        SemanticExpression MaybeFixSelfTypedFirstField(SemanticExpression operand)
        {
            if (operand is SemanticExpression.Field
                {
                    IsStatic: false,
                    Receiver: { Type: TypeConstraint.ManagedValue { Type: var rVt } },
                    Key: var fKey,
                    Type: TypeConstraint.ManagedValue { Type: var selfVt }
                } fExpr
                && AccessPathFacts.SameType(rVt, selfVt)
                && fields.FindInstanceField(rVt, 0, context) is { Key: var leadKey, Type: (TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Enum) and var leadType }
                && (string.Equals(leadKey.Name, fKey.Name, StringComparison.Ordinal) || (fKey.Token is > 0 and var tok && leadKey.Token == tok)))
            {
                folded++;
                return fExpr with { Type = leadType };
            }

            return operand;
        }

        SemanticExpression MaybeProjectFirstScalarLane(SemanticExpression operand, TypeConstraint? expectedScalar, Khymics.Decompiler.Evidence.EvidenceSet ev)
        {
            var fixedOp = MaybeFixSelfTypedFirstField(operand);
            if (!ReferenceEquals(fixedOp, operand) || expectedScalar is not (TypeConstraint.Float or TypeConstraint.Integer))
            {
                return fixedOp;
            }

            if (fixedOp is SemanticExpression.Local staleLoc
                && fixedOp.Type is not TypeConstraint.ManagedValue
                && singleDefs.TryGetValue(staleLoc.Id, out var staleDef)
                && staleDef.Type is TypeConstraint.ManagedValue)
            {
                fixedOp = staleDef;
            }

            if (fixedOp.Type is not TypeConstraint.ManagedValue { Type: var opVt }
                || BitSliceAlgebra.IsPrimitiveSystemValueType(opVt)
                || IsEnumLikeLayout(opVt, fields, context)
                || UnifiedMemoryFacts.TryUnwrapSingleFieldIso(opVt, fields, context, pointerSize, out _)
                || (fixedOp is SemanticExpression.Field { IsStatic: false, Receiver.Type: TypeConstraint.ManagedValue { Type: var recvVt } } && AccessPathFacts.SameType(recvVt, opVt)))
            {
                return fixedOp;
            }

            var reqBytes = UnifiedMemoryFacts.Width(expectedScalar, pointerSize) ?? 4;
            if (ResolveNonUnionLeafField(fixedOp, opVt, 0, reqBytes, expectedScalar, fields, resolver, context, pointerSize, ev) is { } firstLane)
            {
                folded++;
                return firstLane;
            }

            return fixedOp;
        }

        foreach (var blk in method.Blocks)
        {
            var outStmts = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
            var changed = false;
            foreach (var st in blk.Statements)
            {
                var before = folded;
                var next = SemanticExpressionRewrite.Statement(st, expr =>
                {
                    if (expr is SemanticExpression.Unary
                        {
                            Operator: "-" or "+",
                            Type: TypeConstraint.Float and var uResType,
                            Operand: var uOp
                        } fUnary)
                    {
                        var nOp = MaybeProjectFirstScalarLane(uOp, uResType, fUnary.Evidence);
                        if (!ReferenceEquals(nOp, uOp))
                        {
                            return fUnary with { Operand = nOp };
                        }
                    }

                    if (expr is SemanticExpression.Binary
                        {
                            Operator: var op,
                            Left: var bL,
                            Right: var bR,
                            Type: (TypeConstraint.Float or TypeConstraint.Integer) and var resType
                        } bin)
                    {
                        var isCmp = op is "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u";
                        var expL = isCmp ? bR.Type : resType;
                        var expR = isCmp ? bL.Type : resType;
                        var nL = MaybeProjectFirstScalarLane(bL, expL, bin.Evidence);
                        var nR = MaybeProjectFirstScalarLane(bR, expR, bin.Evidence);
                        if (!ReferenceEquals(nL, bL) || !ReferenceEquals(nR, bR))
                        {
                            return bin with { Left = nL, Right = nR };
                        }
                    }

                    return expr;
                });

                if (folded != before || !ReferenceEquals(next, st))
                {
                    changed = true;
                }

                outStmts.Add(next);
            }

            if (changed)
            {
                rewritten[blk.Id] = blk with { Statements = outStmts.ToImmutable() };
            }
        }

        return folded == 0 ? (method, 0) : (SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static (SemanticMethod Method, int Folded) ProjectWideReadUpperFields(
        SemanticMethod method,
        IInstanceFieldLookup fields)
    {
        var context = method.Method.DeclaringType;
        var pointerSize = TargetAbiDescriptor.For(method.Abi).PointerSize;
        var folded = 0;
        var nextLocalId = method.Blocks
            .SelectMany(b => b.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(l => l.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;

        SemanticExpression.Field? ResolveUpperField(
            SemanticExpression.Field wideField,
            int relByteOffset,
            int sliceBytes,
            TypeConstraint expectedType,
            Khymics.Decompiler.Evidence.EvidenceSet ev)
        {
            if (wideField.IsStatic
                || wideField.Receiver is not { } recv
                || WideAccessEvidence.Read(wideField.Evidence) is not (var wBytes, var startOff)
                || relByteOffset <= 0
                || relByteOffset + sliceBytes > wBytes
                || SemanticExpressionWalk.All(recv).Any(n => n is SemanticExpression.Call))
            {
                return null;
            }

            var ownW = UnifiedMemoryFacts.FieldByteWidth(wideField.Type, fields, context, pointerSize) ?? 4;
            if (relByteOffset < ownW)
            {
                return null;
            }

            var ownerKey = recv.Type switch
            {
                TypeConstraint.ManagedValue { Type: var vt } => vt,
                TypeConstraint.ManagedReference { Type: { } rt } => rt,
                _ => wideField.Key.DeclaringType
            };

            if (fields.FindInstanceField(ownerKey, startOff + relByteOffset, context) is { } adj
                && UnifiedMemoryFacts.FieldByteWidth(adj.Type, fields, context, pointerSize) == sliceBytes
                && IsCompatibleLeafSliceType(adj.Type, expectedType, pointerSize))
            {
                return new SemanticExpression.Field(adj.Key, recv, false, adj.Type, ev);
            }

            return null;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var blk in method.Blocks)
        {
            // 收集本块无损宽读局部：`wordLoc = WideRead(...)`
            var wideWordDefs = new Dictionary<int, (int DefIndex, SemanticExpression.Field WideRead)>();
            var shiftDerivedFromWord = new Dictionary<int, (int WordLocalId, int TotalBitShift)>();
            var unknownBitCastFromWord = new Dictionary<int, (int WordLocalId, int ByteOffset, int DefStmtIdx)>();

            for (var i = 0; i < blk.Statements.Length; i++)
            {
                var st = blk.Statements[i];
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var rhs })
                {
                    wideWordDefs.Remove(tLoc.Id);
                    shiftDerivedFromWord.Remove(tLoc.Id);
                    unknownBitCastFromWord.Remove(tLoc.Id);

                    if (rhs is SemanticExpression.Field wf
                        && WideAccessEvidence.Read(wf.Evidence) is { Width: >= 8 }
                        && wf.Receiver is not null
                        && !SemanticExpressionWalk.All(wf.Receiver).Any(n => n is SemanticExpression.Call))
                    {
                        wideWordDefs[tLoc.Id] = (i, wf);
                    }
                    else if ((rhs is SemanticExpression.Unary { Operator: "bit_cast", Type: TypeConstraint.Unknown or TypeConstraint.Float, Operand: var bcOp }
                            && TryAccumulateWordRightShift(bcOp, wideWordDefs, shiftDerivedFromWord, out var bcWordId, out var bcBits))
                        || (tLoc.Type is TypeConstraint.Unknown or TypeConstraint.Float
                            && TryAccumulateWordRightShift(rhs, wideWordDefs, shiftDerivedFromWord, out bcWordId, out bcBits)))
                    {
                        if (bcBits > 0 && bcBits % 8 == 0)
                        {
                            unknownBitCastFromWord[tLoc.Id] = (bcWordId, bcBits / 8, i);
                        }
                    }
                    else if (TryAccumulateWordRightShift(rhs, wideWordDefs, shiftDerivedFromWord, out var srcWordId, out var bitShift))
                    {
                        shiftDerivedFromWord[tLoc.Id] = (srcWordId, bitShift);
                    }
                }
            }

            var snapshotsAfterDef = new Dictionary<int, List<(int RelByte, int SliceBytes, SemanticExpression.Local SnapLocal, SemanticStatement.Assign SnapAssign)>>();
            SemanticExpression.Local GetOrCreateSnapshot(int defIdx, SemanticExpression.Field adjField, int relByte, int sliceBytes)
            {
                if (!snapshotsAfterDef.TryGetValue(defIdx, out var list))
                {
                    snapshotsAfterDef[defIdx] = list = [];
                }

                foreach (var existing in list)
                {
                    if (existing.RelByte == relByte && existing.SliceBytes == sliceBytes && TypeConstraintShape.Same(existing.SnapLocal.Type, adjField.Type))
                    {
                        return existing.SnapLocal;
                    }
                }

                var snap = new SemanticExpression.Local(nextLocalId++, null, adjField.Type, adjField.Evidence);
                list.Add((relByte, sliceBytes, snap, new SemanticStatement.Assign(snap, adjField, adjField.Evidence)));
                return snap;
            }

            var pendingUnknownReplacements = new Dictionary<int, SemanticExpression.Local>();
            var tempRewrittenStmts = new SemanticStatement[blk.Statements.Length];
            var blockChanged = false;

            for (var i = 0; i < blk.Statements.Length; i++)
            {
                var before = folded;
                var nextSt = SemanticExpressionRewrite.Statement(blk.Statements[i], expr =>
                {
                    // A) 内联宽读移位提取：`load.compound_part(WideRead >>u 32, 0):f32` 或 `bit_cast/truncate(WideRead >>u 32)`（严禁穿过窄视图！）
                    if (expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part",
                            Arguments: [SemanticExpression.Binary { Operator: ">>" or ">>u", Left: SemanticExpression.Field inlineWf, Right: var shAmt }, var cpIdx, ..],
                            Type: TypeConstraint.Float { Width: (32 or 64) and var fBits } fType
                        }
                        && SemanticConstants.TryInt64(cpIdx, out var lane) && lane == 0
                        && SemanticConstants.TryInt64(shAmt, out var shVal) && shVal > 0 && shVal % 8 == 0
                        && ResolveUpperField(inlineWf, (int)(shVal / 8), fBits / 8, fType, expr.Evidence) is { } inlineFltField)
                    {
                        folded++;
                        return inlineFltField;
                    }

                    if (expr is SemanticExpression.Unary
                        {
                            Operator: "bit_cast" or "truncate",
                            Type: (TypeConstraint.Float { Width: 32 } or TypeConstraint.Integer { Width: 8 or 16 or 32 }) and var uTarget,
                            Operand: var uOp
                        })
                    {
                        var unwrappedShiftOp = uOp is SemanticExpression.Unary
                            {
                                Operator: "truncate" or "cast",
                                Type: TypeConstraint.Integer { Width: var trBits }
                            } innerTrunc
                            && UnifiedMemoryFacts.Width(uTarget, pointerSize) * 8 <= trBits
                            ? innerTrunc.Operand
                            : uOp;

                        if (unwrappedShiftOp is SemanticExpression.Binary { Operator: ">>" or ">>u", Left: SemanticExpression.Field inlineWf2, Right: var shAmt2 }
                            && SemanticConstants.TryInt64(shAmt2, out var shVal2) && shVal2 > 0 && shVal2 % 8 == 0
                            && UnifiedMemoryFacts.Width(uTarget, pointerSize) is > 0 and var uBytes
                            && ResolveUpperField(inlineWf2, (int)(shVal2 / 8), uBytes, uTarget, expr.Evidence) is { } inlineUField)
                        {
                            folded++;
                            return inlineUField;
                        }

                        if (TryAccumulateWordRightShift(unwrappedShiftOp, wideWordDefs, shiftDerivedFromWord, out var uWordId, out var uShiftBits)
                            && uShiftBits > 0 && uShiftBits % 8 == 0
                            && wideWordDefs.TryGetValue(uWordId, out var wInfo)
                            && wInfo.DefIndex < i
                            && UnifiedMemoryFacts.Width(uTarget, pointerSize) is > 0 and var snapBytes
                            && ResolveUpperField(wInfo.WideRead, uShiftBits / 8, snapBytes, uTarget, expr.Evidence) is { } snapAdj)
                        {
                            folded++;
                            return GetOrCreateSnapshot(wInfo.DefIndex, snapAdj, uShiftBits / 8, snapBytes);
                        }
                    }

                    // B) 宽读局部高位单比特测试：`(word & (1L << bit)) == 0` -> `snapBool == 0`
                    if (expr is SemanticExpression.Binary
                        {
                            Operator: "==" or "!=",
                            Left: SemanticExpression.Binary { Operator: "&", Left: SemanticExpression.Local bitLoc, Right: var maskConst },
                            Right: var zeroConst
                        } cmpBin
                        && SemanticConstants.TryInt64(zeroConst, out var zv) && zv == 0
                        && SemanticConstants.TryInt64(maskConst, out var rawBitMask)
                        && wideWordDefs.TryGetValue(bitLoc.Id, out var bitWInfo)
                        && bitWInfo.DefIndex < i)
                    {
                        var uBitMask = unchecked((ulong)rawBitMask);
                        if (uBitMask != 0 && (uBitMask & (uBitMask - 1)) == 0)
                        {
                            var bitPos = System.Numerics.BitOperations.TrailingZeroCount(uBitMask);
                            if (bitPos >= 32 && bitPos % 8 == 0)
                            {
                                var boolExpected = new TypeConstraint.Integer(1, Signedness.Unsigned, expr.Evidence);
                                if (ResolveUpperField(bitWInfo.WideRead, bitPos / 8, 1, boolExpected, expr.Evidence) is { Type: TypeConstraint.Integer { Width: 1 } } boolAdj)
                                {
                                    folded++;
                                    var snapBool = GetOrCreateSnapshot(bitWInfo.DefIndex, boolAdj, bitPos / 8, 1);
                                    return cmpBin with { Left = snapBool };
                                }
                            }
                        }
                    }

                    // C) 未定型 `bit_cast(shifted)` 局部在调用消费处获得标量形参类型（AFloatConsumerKeepsTheUpperBitsFromBeforeACall(false)）
                    if (expr is SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } cExpr)
                    {
                        var cArgs = cExpr.Arguments;
                        for (var a = 0; a < Math.Min(cArgs.Length, cExpr.ParameterTypes.Length); a++)
                        {
                            var pT = cExpr.ParameterTypes[a];
                            if (cArgs[a] is SemanticExpression.Local unkBcLoc
                                && unknownBitCastFromWord.TryGetValue(unkBcLoc.Id, out var unkInfo)
                                && wideWordDefs.TryGetValue(unkInfo.WordLocalId, out var unkWInfo)
                                && unkWInfo.DefIndex < unkInfo.DefStmtIdx
                                && UnifiedMemoryFacts.Width(pT, pointerSize) is (1 or 2 or 4) and var pBytes
                                && ResolveUpperField(unkWInfo.WideRead, unkInfo.ByteOffset, pBytes, pT, cExpr.Evidence) is { } unkAdj)
                            {
                                var snap = GetOrCreateSnapshot(unkWInfo.DefIndex, unkAdj, unkInfo.ByteOffset, pBytes);
                                pendingUnknownReplacements[unkInfo.DefStmtIdx] = snap;
                                cArgs = cArgs.SetItem(a, snap);
                                folded++;
                            }
                        }

                        if (cArgs != cExpr.Arguments)
                        {
                            return cExpr with { Arguments = cArgs };
                        }
                    }

                    return expr;
                });

                if (folded != before || !ReferenceEquals(nextSt, blk.Statements[i]))
                {
                    blockChanged = true;
                }

                tempRewrittenStmts[i] = nextSt;
            }

            if (blockChanged || snapshotsAfterDef.Count > 0)
            {
                var outBuilder = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length + snapshotsAfterDef.Count);
                for (var i = 0; i < tempRewrittenStmts.Length; i++)
                {
                    var s = tempRewrittenStmts[i];
                    if (pendingUnknownReplacements.TryGetValue(i, out var repSnap)
                        && s is SemanticStatement.Assign unkAssign)
                    {
                        s = unkAssign with { Value = repSnap };
                    }

                    outBuilder.Add(s);
                    if (snapshotsAfterDef.TryGetValue(i, out var snaps))
                    {
                        foreach (var item in snaps)
                        {
                            outBuilder.Add(item.SnapAssign);
                        }
                    }
                }

                rewritten[blk.Id] = blk with { Statements = outBuilder.ToImmutable() };
            }
        }

        return folded == 0 ? (method, 0) : (SemanticReachability.KeepReachable(method, rewritten), folded);

        static bool TryAccumulateWordRightShift(
            SemanticExpression expr,
            Dictionary<int, (int DefIndex, SemanticExpression.Field WideRead)> wordDefs,
            Dictionary<int, (int WordLocalId, int TotalBitShift)> shiftLocals,
            out int wordLocalId,
            out int totalBitShift)
        {
            wordLocalId = 0;
            totalBitShift = 0;
            var cur = expr;
            var acc = 0;
            for (var d = 0; d < 6; d++)
            {
                if (cur is SemanticExpression.Local loc)
                {
                    if (wordDefs.ContainsKey(loc.Id))
                    {
                        wordLocalId = loc.Id;
                        totalBitShift = acc;
                        return acc > 0;
                    }

                    if (shiftLocals.TryGetValue(loc.Id, out var prev))
                    {
                        wordLocalId = prev.WordLocalId;
                        totalBitShift = acc + prev.TotalBitShift;
                        return totalBitShift is > 0 and < 64;
                    }

                    return false;
                }

                if (cur is SemanticExpression.Unary
                    {
                        Operator: "cast" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "bit_cast",
                        Type: TypeConstraint.Integer { Width: >= 64 } or TypeConstraint.Unknown,
                        Operand: var uInner
                    })
                {
                    cur = uInner;
                    continue;
                }

                if (cur is SemanticExpression.Binary { Operator: ">>" or ">>u", Left: var l, Right: var r }
                    && SemanticConstants.TryInt64(r, out var sh)
                    && sh is > 0 and < 64)
                {
                    acc += (int)sh;
                    if (acc >= 64)
                    {
                        return false;
                    }

                    cur = l;
                    continue;
                }

                return false;
            }

            return false;
        }
    }

    private static SemanticExpression? TryUnpackOwnFieldBfiChain(
        SemanticExpression bfiRoot,
        TypeKey owner,
        ValueTypeField[] ordered,
        IReadOnlyDictionary<int, SemanticExpression> defsAt,
        IInstanceFieldLookup fields,
        TypeKey context,
        int pointerSize)
    {
        var fieldByOff = ordered.ToDictionary(f => f.Offset);
        ulong allFieldsMask = 0;
        foreach (var f in ordered)
        {
            var fw = UnifiedMemoryFacts.FieldByteWidth(f.Type, fields, context, pointerSize) ?? 0;
            if (fw <= 0)
            {
                return null;
            }

            var fm = fw == 8 ? ulong.MaxValue : ((1UL << (fw * 8)) - 1UL) << (f.Offset * 8);
            allFieldsMask |= fm;
        }

        ulong coveredMask = 0;
        ulong clobberedMask = 0;
        SemanticExpression? ownerExpr = null;
        var cur = bfiRoot;
        for (var depth = 0; depth < 8; depth++)
        {
            if (cur is SemanticExpression.Local cLoc && defsAt.TryGetValue(cLoc.Id, out var cDef)
                && cDef is SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi" })
            {
                cur = cDef;
            }

            if (cur is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.bfi",
                    Arguments: [var host, var src, var lsbArg, var widthArg]
                }
                || !SemanticConstants.TryInt64(lsbArg, out var lsb)
                || !SemanticConstants.TryInt64(widthArg, out var width)
                || lsb < 0 || lsb % 8 != 0
                || width <= 0 || width % 8 != 0
                || lsb + width > 64)
            {
                break;
            }

            var peeledSrc = src;
            while (peeledSrc is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "uint_convert" or "int_convert" or "truncate", Operand: var innerSrc })
            {
                peeledSrc = innerSrc;
            }

            if (peeledSrc is SemanticExpression.Local sLoc && defsAt.TryGetValue(sLoc.Id, out var sDef) && sDef is SemanticExpression.Field)
            {
                peeledSrc = sDef;
            }

            var byteOff = (int)(lsb / 8);
            if (peeledSrc is not SemanticExpression.Field { IsStatic: false, Receiver: { } recv, Key: var fk }
                || recv.Type is not TypeConstraint.ManagedValue { Type: var recvVt }
                || !TypeKey.SameDefinition(recvVt, owner)
                || EvaluationEffects.AnyObservable(recv)
                || !fieldByOff.TryGetValue(byteOff, out var targetFld)
                || targetFld.Key.Name != fk.Name)
            {
                return null;
            }

            if (ownerExpr is null)
            {
                ownerExpr = recv;
            }
            else if (!SemanticDefinitions.StructurallyEqual(ownerExpr, recv))
            {
                return null;
            }

            var sliceMask = width == 64 ? ulong.MaxValue : ((1UL << (int)width) - 1UL) << (int)lsb;
            var effectiveMask = sliceMask & ~(coveredMask | clobberedMask);
            var fBytes = UnifiedMemoryFacts.FieldByteWidth(targetFld.Type, fields, context, pointerSize)!.Value;
            var fMask = fBytes == 8 ? ulong.MaxValue : ((1UL << (fBytes * 8)) - 1UL) << (int)lsb;
            coveredMask |= effectiveMask & fMask;
            clobberedMask |= effectiveMask & ~fMask;

            cur = host;
        }

        if (ownerExpr is null || (clobberedMask & allFieldsMask) != 0)
        {
            return null;
        }

        while (cur is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "uint_convert" or "int_convert", Operand: var innerHost })
        {
            cur = innerHost;
        }

        if (SemanticDefinitions.StructurallyEqual(cur, ownerExpr))
        {
            return ownerExpr;
        }

        if (cur is SemanticExpression.Local hLoc && defsAt.TryGetValue(hLoc.Id, out var hDef))
        {
            if (SemanticDefinitions.StructurallyEqual(hDef, ownerExpr))
            {
                return ownerExpr;
            }

            if (hDef is SemanticExpression.Field)
            {
                cur = hDef;
            }
        }

        if (cur is SemanticExpression.Field { IsStatic: false, Receiver: { } baseRecv, Key: var baseFk }
            && SemanticDefinitions.StructurallyEqual(baseRecv, ownerExpr)
            && ordered[0].Offset == 0
            && ordered[0].Key.Name == baseFk.Name)
        {
            var f0Bytes = UnifiedMemoryFacts.FieldByteWidth(ordered[0].Type, fields, context, pointerSize)!.Value;
            var f0Mask = (f0Bytes == 8 ? ulong.MaxValue : ((1UL << (f0Bytes * 8)) - 1UL)) & ~(coveredMask | clobberedMask);
            if (((coveredMask | f0Mask) & allFieldsMask) == allFieldsMask)
            {
                return ownerExpr;
            }
        }

        return null;
    }

    private static SemanticExpression? TryStripDeadHighBitsOr(
        SemanticExpression arg,
        TypeKey expectedStructKey,
        IReadOnlyDictionary<int, SemanticExpression> defsAt,
        IInstanceFieldLookup fields,
        TypeKey context)
    {
        if (arg is not SemanticExpression.Binary { Operator: "|", Left: var l, Right: var r }
            || fields.UnboxedInstanceSize(expectedStructKey, context) is not (> 0 and < 8 and var sz))
        {
            return null;
        }

        var lowMask = (1UL << (sz * 8)) - 1UL;
        return TryMatchSide(l, r) ?? TryMatchSide(r, l);

        SemanticExpression? TryMatchSide(SemanticExpression structSide, SemanticExpression highSide)
        {
            var unwrapped = structSide;
            while (unwrapped is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "uint_convert", Operand: var sub })
            {
                unwrapped = sub;
            }

            var deref = unwrapped is SemanticExpression.Local sl && defsAt.TryGetValue(sl.Id, out var sd) ? sd : unwrapped;
            if (deref.Type is not TypeConstraint.ManagedValue { Type: var vt } || !TypeKey.SameDefinition(vt, expectedStructKey))
            {
                return null;
            }

            if (EvaluationEffects.AnyObservable(highSide))
            {
                return null;
            }

            var hDeref = highSide is SemanticExpression.Local hl && defsAt.TryGetValue(hl.Id, out var hd) ? hd : highSide;
            var highIsZeroLow = hDeref switch
            {
                SemanticExpression.Binary { Operator: "&", Left: var al, Right: var ar } =>
                    (SemanticConstants.TryInt64(ar, out var m1) && (unchecked((ulong)m1) & lowMask) == 0)
                    || (SemanticConstants.TryInt64(al, out var m2) && (unchecked((ulong)m2) & lowMask) == 0),
                SemanticExpression.Binary { Operator: "<<" or "<<u", Right: var sr } =>
                    SemanticConstants.TryInt64(sr, out var sh) && sh >= sz * 8,
                _ => false
            };

            return highIsZeroLow
                ? (unwrapped.Type is TypeConstraint.ManagedValue ? unwrapped : deref)
                : null;
        }
    }

    private static bool HasExplicitWordSlice(SemanticExpression expr, IReadOnlyDictionary<int, SemanticExpression> defsAt)
    {
        var cur = expr is SemanticExpression.Local l && defsAt.TryGetValue(l.Id, out var d) ? d : expr;
        return cur is SemanticExpression.Binary { Operator: ">>" or ">>u" or "&" }
            or SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Load or "load.compound_part" or "arm64.ubfx" or "arm64.sbfx" }
            or SemanticExpression.Unary { Operator: "truncate" or "bit_cast" };
    }

    private static (SemanticMethod Method, int Folded) ResolveMustScalarFirstFieldProjections(
        SemanticMethod method,
        IInstanceFieldLookup fields,
        TypeKey context,
        int pointerSize)
    {
        var candidates = new Dictionary<int, (TypeKey Owner, FieldKey FirstKey, TypeConstraint FirstType)>();
        foreach (var expr in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expr is SemanticExpression.Field
                {
                    IsStatic: false,
                    Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var owner } } loc,
                    Key: var fk
                }
                && !candidates.ContainsKey(loc.Id)
                && !BitSliceAlgebra.IsPrimitiveSystemValueType(owner)
                && fields.FindInstanceField(owner, 0, context) is { Key: var f0Key, Type: (TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum) and var f0Type }
                && f0Key.Name == fk.Name
                && UnifiedMemoryFacts.Width(f0Type, pointerSize) is > 0)
            {
                candidates[loc.Id] = (owner, f0Key, f0Type);
            }
        }

        if (candidates.Count == 0)
        {
            return (method, 0);
        }

        var blockMap = method.Blocks.ToDictionary(b => b.Id);
        if (!blockMap.ContainsKey(method.EntryBlockId))
        {
            return (method, 0);
        }

        // 收集从 EntryBlockId 可达的块（含异常边）
        var reachable = new HashSet<int> { method.EntryBlockId };
        var reachQueue = new Queue<int>();
        reachQueue.Enqueue(method.EntryBlockId);
        while (reachQueue.Count > 0)
        {
            var bid = reachQueue.Dequeue();
            if (!blockMap.TryGetValue(bid, out var b))
            {
                continue;
            }

            foreach (var succ in GetNormalSuccessors(b).Concat(b.ExceptionSuccessors))
            {
                if (blockMap.ContainsKey(succ) && reachable.Add(succ))
                {
                    reachQueue.Enqueue(succ);
                }
            }
        }

        // 状态格：0 = Top (未到达), 1 = MustScalarMatch, 2 = Bottom (未赋值或非标量/宽度不符)
        static byte Meet(byte a, byte b) => a == 0 ? b : b == 0 ? a : a == b ? a : (byte)2;

        bool IsExactScalarRhs(SemanticExpression rhs, TypeConstraint expectedScalar) =>
            TypeConstraintShape.Same(rhs.Type, expectedScalar)
            && rhs.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum;

        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var (candId, candInfo) in candidates)
        {
            var assignCount = 0;
            SemanticExpression? soleConstRhs = null;
            var addressTaken = false;
            foreach (var rId in reachable)
            {
                foreach (var st in blockMap[rId].Statements)
                {
                    if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tl, Value: var rv } && tl.Id == candId)
                    {
                        assignCount++;
                        soleConstRhs = assignCount == 1 && rv is SemanticExpression.Constant ? rv : null;
                    }

                    if (SemanticExpressionWalk.All(st).Any(n => n is SemanticExpression.AddressOf { Target: SemanticExpression.Local al } && al.Id == candId))
                    {
                        addressTaken = true;
                    }
                }
            }

            if (assignCount == 0 || addressTaken)
            {
                continue;
            }

            var inState = new Dictionary<int, byte>();
            var outState = new Dictionary<int, byte>();
            foreach (var rId in reachable)
            {
                inState[rId] = rId == method.EntryBlockId ? (byte)2 : (byte)0;
                outState[rId] = 0;
            }

            var changed = true;
            while (changed)
            {
                changed = false;
                foreach (var rId in reachable)
                {
                    var blk = blockMap[rId];
                    var state = inState[rId];
                    var blockExState = state;
                    foreach (var st in blk.Statements)
                    {
                        if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tl, Value: var rv } && tl.Id == candId)
                        {
                            state = IsExactScalarRhs(rv, candInfo.FirstType) ? (byte)1 : (byte)2;
                            blockExState = Meet(blockExState, state);
                        }
                    }

                    if (outState[rId] != state)
                    {
                        outState[rId] = state;
                        changed = true;
                    }

                    foreach (var succ in GetNormalSuccessors(blk))
                    {
                        if (reachable.Contains(succ))
                        {
                            var nextIn = Meet(inState[succ], state);
                            if (nextIn != inState[succ])
                            {
                                inState[succ] = nextIn;
                                changed = true;
                            }
                        }
                    }

                    foreach (var exSucc in blk.ExceptionSuccessors)
                    {
                        if (reachable.Contains(exSucc))
                        {
                            var nextExIn = Meet(inState[exSucc], blockExState);
                            if (nextExIn != inState[exSucc])
                            {
                                inState[exSucc] = nextExIn;
                                changed = true;
                            }
                        }
                    }
                }
            }

            foreach (var rId in reachable)
            {
                var blk = rewritten.TryGetValue(rId, out var curBlk) ? curBlk : blockMap[rId];
                var state = inState[rId];
                if (state == 0)
                {
                    continue;
                }

                var blkChanged = false;
                var builder = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
                foreach (var st in blk.Statements)
                {
                    var curState = state;
                    var before = folded;
                    var nextSt = curState == 1
                        ? SemanticExpressionRewrite.Statement(st, expr =>
                        {
                            if (expr is SemanticExpression.Field
                                {
                                    IsStatic: false,
                                    Receiver: SemanticExpression.Local rl,
                                    Key: var fk
                                }
                                && rl.Id == candId
                                && fk.Name == candInfo.FirstKey.Name)
                            {
                                folded++;
                                return soleConstRhs is not null
                                    ? soleConstRhs
                                    : rl with { Type = candInfo.FirstType };
                            }

                            return expr;
                        })
                        : st;

                    if (folded != before || !ReferenceEquals(nextSt, st))
                    {
                        blkChanged = true;
                    }

                    builder.Add(nextSt);
                    if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tl, Value: var rv } && tl.Id == candId)
                    {
                        state = IsExactScalarRhs(rv, candInfo.FirstType) ? (byte)1 : (byte)2;
                    }
                }

                if (blkChanged)
                {
                    rewritten[rId] = blk with { Statements = builder.ToImmutable() };
                }
            }
        }

        return folded == 0 ? (method, 0) : (SemanticReachability.KeepReachable(method, rewritten), folded);

        IEnumerable<int> GetNormalSuccessors(SemanticBlock block)
        {
            if (block.Statements.IsDefaultOrEmpty)
            {
                yield break;
            }

            switch (block.Statements[^1])
            {
                case SemanticStatement.Branch br:
                    yield return br.TargetBlock;
                    break;
                case SemanticStatement.ConditionalBranch cbr:
                    yield return cbr.TrueBlock;
                    yield return cbr.FalseBlock;
                    break;
            }
        }
    }

    private static (SemanticMethod Method, int Folded) ProjectStructPointerAndHeadLifts(
        SemanticMethod method,
        IInstanceFieldLookup fields)
    {
        var context = method.Method.DeclaringType;
        var pointerSize = method.Abi.PointerSize == 4 ? 4 : SemanticLayoutHelper.ResolvePointerSize(method, fields);
        var singleDefs = SemanticDefinitions.Collect(method);
        var addressTaken = SemanticMethodWalk.CollectAddressTakenLocals(method);
        var storageSlotLocals = new HashSet<int>();
        var receiverHeadRefLocals = new HashSet<int>();

        foreach (var st in method.Blocks.SelectMany(b => b.Statements))
        {
            if (st is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local slotLoc,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
                })
            {
                storageSlotLocals.Add(slotLoc.Id);
            }

            foreach (var call in SemanticExpressionWalk.All(st).OfType<SemanticExpression.Call>())
            {
                if (call.Receiver is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var rVt } } callRecvLoc
                    && call.Method is { DeclaringType: var declType }
                    && !TypeKey.SameDefinition(rVt, declType)
                    && fields.FindInstanceField(rVt, 0, context) is { Type: TypeConstraint.ManagedReference { Type: { } headRef } }
                    && (TypeKey.SameDefinition(headRef, declType) || fields.IsAssignableTo(headRef, declType, context) == true))
                {
                    receiverHeadRefLocals.Add(callRecvLoc.Id);
                }
            }
        }

        SemanticExpression? TryProjectRegStructBaseToRefField(SemanticExpression baseExpr, Khymics.Decompiler.Evidence.EvidenceSet ev)
        {
            if (baseExpr is SemanticExpression.Local bLoc
                && (storageSlotLocals.Contains(bLoc.Id) || addressTaken.Contains(bLoc.Id)))
            {
                return null;
            }

            var srcType = baseExpr.Type;
            if (srcType is not TypeConstraint.ManagedValue && baseExpr is SemanticExpression.Local uLoc && singleDefs.TryGetValue(uLoc.Id, out var uDef))
            {
                srcType = uDef.Type;
            }

            if (srcType is not TypeConstraint.ManagedValue { Type: var vt }
                || BitSliceAlgebra.IsPrimitiveSystemValueType(vt)
                || fields.IsValueType(vt, context) != true
                || fields.UnboxedInstanceSize(vt, context) is not (> 0 and var sz) || sz > pointerSize * 2
                || fields.FindInstanceField(vt, 0, context) is not { Type: TypeConstraint.ManagedReference } f0)
            {
                return null;
            }

            var typedRecv = baseExpr.Type is TypeConstraint.ManagedValue ? baseExpr : baseExpr with { Type = srcType };
            return new SemanticExpression.Field(f0.Key, typedRecv, false, f0.Type, ev);
        }

        bool TryLiftPrimitiveFieldBase(SemanticExpression baseExpr, out SemanticExpression liftedHost, out long fieldOffset)
        {
            liftedHost = default!;
            fieldOffset = 0;
            if (baseExpr is not SemanticExpression.Field
                {
                    IsStatic: false,
                    Receiver: { Type: TypeConstraint.ManagedValue { Type: var hostVt } } host,
                    Key: var fk,
                    Type: TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Enum
                }
                || fields.IsValueType(hostVt, context) != true
                || (fields.InstanceFieldOffset(hostVt, fk, context) ?? fields.InstanceFieldOffset(fk)) is not (>= 0 and var off))
            {
                return false;
            }

            liftedHost = host;
            fieldOffset = off;
            return true;
        }

        SemanticExpression? TryLiftOffsetZeroFieldToWholeStruct(SemanticExpression expr, TypeConstraint expectedType)
        {
            if (expectedType is not TypeConstraint.ManagedValue { Type: var expVt }
                || expr is not SemanticExpression.Field
                {
                    IsStatic: false,
                    Receiver: { Type: TypeConstraint.ManagedValue { Type: var recvVt } } host,
                    Key: var fk,
                    Type: TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Enum
                }
                || !TypeKey.SameDefinition(expVt, recvVt)
                || fields.UnboxedInstanceSize(recvVt, context) is not (> 0 and var hostSz)
                || (UnifiedMemoryFacts.FieldByteWidth(expr.Type, fields, context, pointerSize) ?? hostSz) >= hostSz)
            {
                return null;
            }

            var isOffsetZero = fields.FindInstanceField(recvVt, 0, context) is { Key: var f0 } && f0.Name == fk.Name
                || (fields.InstanceFieldOffset(recvVt, fk, context) ?? fields.InstanceFieldOffset(fk)) == 0;
            return isOffsetZero ? host : null;
        }

        SemanticExpression? TryRetargetFieldThroughHeadRef(SemanticExpression.Field fieldExpr)
        {
            if (fieldExpr.IsStatic
                || fieldExpr.Receiver is not { Type: TypeConstraint.ManagedValue { Type: var ownerVt } } recv
                || fields.IsValueType(ownerVt, context) != true
                || (fields.FindInstanceField(ownerVt, 0, context) ?? (fields as IValueTypePartLookup)?.FindInstanceFieldByLayoutIndex(ownerVt, 0, context))
                    is not { Type: TypeConstraint.ManagedReference { Type: { } headRef } } headField
                || fields.IsValueType(headRef, context) == true
                || (fields.InstanceFieldOffset(ownerVt, fieldExpr.Key, context) ?? fields.InstanceFieldOffset(fieldExpr.Key)) is not (> 0 and var off)
                || fields.FindInstanceField(headRef, off, context) is not { } refTarget)
            {
                return null;
            }

            var fieldBytes = UnifiedMemoryFacts.FieldByteWidth(fieldExpr.Type, fields, context, pointerSize) ?? (pointerSize + 1);
            if (fieldBytes > pointerSize)
            {
                return null;
            }

            var isReceiverAliasLocal = recv is SemanticExpression.Local rLoc && receiverHeadRefLocals.Contains(rLoc.Id)
                && TypeConstraintShape.Same(fieldExpr.Type, refTarget.Type);
            var isUntypedWordToRefField = fieldExpr.Type is TypeConstraint.Integer { Width: var iw } && iw == pointerSize * 8
                && refTarget.Type is TypeConstraint.ManagedReference;
            if (!isReceiverAliasLocal && !isUntypedWordToRefField)
            {
                return null;
            }

            var headAccess = new SemanticExpression.Field(headField.Key, recv, false, headField.Type, fieldExpr.Evidence);
            return new SemanticExpression.Field(refTarget.Key, headAccess, false, refTarget.Type, fieldExpr.Evidence);
        }

        var folded = 0;
        var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, method.ReturnType.Evidence);
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var blk in method.Blocks)
        {
            var outStmts = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
            var changed = false;

            foreach (var st in blk.Statements)
            {
                var before = folded;
                var curSt = st;

                if (curSt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments: var sArgs } storeStmt
                    && UnifiedMemoryFacts.StoreBaseIndex(storeStmt) is { } bIdx && bIdx < sArgs.Length)
                {
                    if (TryLiftPrimitiveFieldBase(sArgs[bIdx], out var liftedStoreHost, out var fOff))
                    {
                        var nextStoreArgs = sArgs.SetItem(bIdx, liftedStoreHost);
                        if (bIdx + 1 < nextStoreArgs.Length && SemanticConstants.TryInt64(nextStoreArgs[bIdx + 1], out var oldDisp))
                        {
                            nextStoreArgs = nextStoreArgs.SetItem(bIdx + 1, new SemanticExpression.Constant(oldDisp + fOff, nextStoreArgs[bIdx + 1].Type, storeStmt.Evidence));
                        }
                        else if (bIdx + 1 == nextStoreArgs.Length && fOff != 0)
                        {
                            nextStoreArgs = nextStoreArgs.Add(new SemanticExpression.Constant(fOff, i64, storeStmt.Evidence));
                        }

                        curSt = storeStmt with { Arguments = nextStoreArgs };
                        folded++;
                    }
                    else if (TryProjectRegStructBaseToRefField(sArgs[bIdx], storeStmt.Evidence) is { } projStoreBase)
                    {
                        curSt = storeStmt with { Arguments = sArgs.SetItem(bIdx, projStoreBase) };
                        folded++;
                    }
                }
                else if (curSt is SemanticStatement.Return { Value: { } retVal } retStmt
                    && TryLiftOffsetZeroFieldToWholeStruct(retVal, method.ReturnType) is { } liftedRet)
                {
                    curSt = retStmt with { Value = liftedRet };
                    folded++;
                }
                else if (curSt is SemanticStatement.Assign { Target: SemanticExpression.Field tgtFld } assignFldStmt
                    && TryRetargetFieldThroughHeadRef(tgtFld) is { } retargetedTgt)
                {
                    curSt = assignFldStmt with { Target = retargetedTgt };
                    folded++;
                }

                var nextSt = SemanticExpressionRewrite.Statement(curSt, expr =>
                {
                    if (expr is SemanticExpression.Field fldExpr && TryRetargetFieldThroughHeadRef(fldExpr) is { } retargetedRead)
                    {
                        folded++;
                        return retargetedRead;
                    }

                    if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var lBase, .. var lRest] } loadIntr)
                    {
                        if (TryLiftPrimitiveFieldBase(lBase, out var liftedLoadHost, out var lOff))
                        {
                            ImmutableArray<SemanticExpression> nextLoadArgs = lRest.Length == 1 && SemanticConstants.TryInt64(lRest[0], out var oldLDisp)
                                ? [liftedLoadHost, new SemanticExpression.Constant(oldLDisp + lOff, lRest[0].Type, loadIntr.Evidence)]
                                : lRest.Length == 0 && lOff != 0
                                    ? [liftedLoadHost, new SemanticExpression.Constant(lOff, i64, loadIntr.Evidence)]
                                    : [liftedLoadHost, .. lRest];
                            folded++;
                            return loadIntr with { Arguments = nextLoadArgs };
                        }

                        if (TryProjectRegStructBaseToRefField(lBase, loadIntr.Evidence) is { } projLoadBase)
                        {
                            folded++;
                            return loadIntr with { Arguments = [projLoadBase, .. lRest] };
                        }
                    }

                    if (expr is SemanticExpression.RuntimeIntrinsic { Name: "arm64.add" or "ptr.add", Arguments: [var a0, var a1] } addIntr)
                    {
                        if (TryProjectRegStructBaseToRefField(a0, addIntr.Evidence) is { } p0)
                        {
                            folded++;
                            return addIntr with { Arguments = [p0, a1] };
                        }

                        if (addIntr.Name == "arm64.add" && TryProjectRegStructBaseToRefField(a1, addIntr.Evidence) is { } p1)
                        {
                            folded++;
                            return addIntr with { Arguments = [a0, p1] };
                        }
                    }

                    if (expr is SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } callExpr)
                    {
                        var cArgs = callExpr.Arguments;
                        for (var a = 0; a < Math.Min(cArgs.Length, callExpr.ParameterTypes.Length); a++)
                        {
                            if (TryLiftOffsetZeroFieldToWholeStruct(cArgs[a], callExpr.ParameterTypes[a]) is { } liftedArg)
                            {
                                cArgs = cArgs.SetItem(a, liftedArg);
                                folded++;
                            }
                        }

                        if (cArgs != callExpr.Arguments)
                        {
                            return callExpr with { Arguments = cArgs };
                        }
                    }

                    return expr;
                });

                if (folded != before || !ReferenceEquals(nextSt, st))
                {
                    changed = true;
                }

                outStmts.Add(nextSt);
            }

            if (changed)
            {
                rewritten[blk.Id] = blk with { Statements = outStmts.ToImmutable() };
            }
        }

        return folded == 0 ? (method, 0) : (SemanticReachability.KeepReachable(method, rewritten), folded);
    }
}
