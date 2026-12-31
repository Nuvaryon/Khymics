using System.Collections.Immutable;
using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>
/// 位切片代数表达式域（<c>BitExpr</c>）：
/// 统一刻画整值寄存器、任意字节偏移/宽度位切片（<c>ssa.subpiece</c> / <c>load.compound_part</c> / <c>load.register_lane</c> / 移位掩码）、
/// 多段拼接（<c>ssa.piece</c> / <c>insert.register_lane</c> / <c>bfi</c> / <c>orr</c>）、位串常量以及按内存布局解析出的结构体字段投影。
/// </summary>
public abstract record BitSliceExpr(int ByteWidth)
{
    public sealed record Top(int Width = 0) : BitSliceExpr(Width);

    public sealed record Whole(SemanticExpression Expression, int Width) : BitSliceExpr(Width);

    public sealed record ConstBits(ulong Bits, int Width) : BitSliceExpr(Width);

    public sealed record Slice(BitSliceExpr Source, int ByteOffset, int Width) : BitSliceExpr(Width);

    public sealed record Concat(ImmutableArray<BitSlicePiece> Pieces, int Width) : BitSliceExpr(Width);

    public sealed record FieldProjection(
        SemanticExpression Receiver,
        FieldKey Field,
        TypeConstraint FieldType,
        int Width) : BitSliceExpr(Width);
}

/// <summary>拼接位切片中的单段非重叠分片：<c>[ByteOffset, ByteOffset + ByteWidth)</c>。</summary>
public readonly record struct BitSlicePiece(int ByteOffset, int ByteWidth, BitSliceExpr Expr);

/// <summary>
/// 统一四元组抽象格单元 <c>(Base, ByteSpan, BitExpr, TypeLattice)</c>：
/// 在单一单调格上同时表达任意 SSA / 语义局部值的：
/// <list type="number">
/// <item><see cref="Base"/>：规范线性地址基址（<c>StaticFrame</c> / <c>DynamicAlloca</c> / <c>HeapObject</c> / <c>StaticFields</c>）</item>
/// <item><see cref="ByteSpan"/>：相对于基址或值起点的半开字节区间 <c>[Start, Start + Length)</c></item>
/// <item><see cref="BitExpr"/>：符号化位切片代数表达式</item>
/// <item><see cref="TypeLattice"/>：托管与原生统一类型约束格（<see cref="TypeConstraint"/>）</item>
/// </list>
/// </summary>
public readonly record struct UnifiedValueCell(
    LinearAddress Base,
    ByteInterval ByteSpan,
    BitSliceExpr BitExpr,
    TypeConstraint TypeLattice)
{
    public static UnifiedValueCell Unknown { get; } = new(
        default,
        ByteInterval.Any,
        new BitSliceExpr.Top(),
        new TypeConstraint.Unknown(EvidenceSet.Empty));

    // 只有尚未到达的前驱不参与汇合。已到达但未知的分量不能再由另一路单独确定。
    public static UnifiedValueCell Unreachable { get; } = Unknown with { IsReachable = false };

    public bool IsReachable { get; private init; } = true;

    public bool HasKnownAddress => IsReachable && Base.Kind != LinearAddressKind.Unknown;

    public bool HasExactSpan => IsReachable && !ByteSpan.IsUnknown && ByteSpan.Length > 0;

    /// <summary>单调汇合（Join / ⊔）：用于控制流 φ 汇合点或多次定义的抽象状态合并，保证严格有限高度收敛。</summary>
    public static UnifiedValueCell Join(in UnifiedValueCell left, in UnifiedValueCell right)
    {
        if (!left.IsReachable) return right;
        if (!right.IsReachable) return left;

        var joinedBase = left.Base == right.Base ? left.Base : default;
        var joinedSpan = left.ByteSpan == right.ByteSpan ? left.ByteSpan : ByteInterval.Any;
        var joinedBits = BitSliceAlgebra.SameBitExpr(left.BitExpr, right.BitExpr)
            ? left.BitExpr
            : new BitSliceExpr.Top(left.BitExpr.ByteWidth == right.BitExpr.ByteWidth ? left.BitExpr.ByteWidth : 0);

        // 控制流汇合只保留所有路径都保证的类型。寄存器视图的推断/展宽并不具备这一性质。
        var evidence = left.TypeLattice.Evidence;
        if (!evidence.Equals(right.TypeLattice.Evidence))
        {
            evidence = evidence.Union(right.TypeLattice.Evidence);
        }
        var joinedType = !TypeConstraintShape.Same(left.TypeLattice, right.TypeLattice)
            ? new TypeConstraint.Unknown(evidence)
            : ReferenceEquals(evidence, left.TypeLattice.Evidence)
                ? left.TypeLattice
                : left.TypeLattice with { Evidence = evidence };
        return new UnifiedValueCell(joinedBase, joinedSpan, joinedBits, joinedType);
    }

    public bool SameCell(in UnifiedValueCell other) =>
        IsReachable == other.IsReachable
        && (!IsReachable || Base.Equals(other.Base)
        && ByteSpan.Equals(other.ByteSpan)
        && BitSliceAlgebra.SameBitExpr(BitExpr, other.BitExpr)
        && TypeConstraintShape.Same(TypeLattice, other.TypeLattice));
}

/// <summary>
/// 位切片代数规范化与含尾部对齐填充感知（Padding-Aware）的结构体字段投影公理：
/// 不依赖任何特例方法名或指令组合形状，严格按字节区间与元数据布局推导。
/// </summary>
public static class BitSliceAlgebra
{
    public static bool SameBitExpr(BitSliceExpr a, BitSliceExpr b)
    {
        if (ReferenceEquals(a, b))
        {
            return true;
        }

        if (a.ByteWidth != b.ByteWidth)
        {
            return false;
        }

        return (a, b) switch
        {
            (BitSliceExpr.Top, BitSliceExpr.Top) => true,
            (BitSliceExpr.ConstBits ca, BitSliceExpr.ConstBits cb) => ca.Bits == cb.Bits,
            (BitSliceExpr.Whole wa, BitSliceExpr.Whole wb) =>
                JointBlockEquality.SameOperations(wa.Expression, wb.Expression),
            (BitSliceExpr.FieldProjection fa, BitSliceExpr.FieldProjection fb) =>
                fa.Field.Equals(fb.Field) && TypeConstraintShape.Same(fa.FieldType, fb.FieldType)
                && JointBlockEquality.SameOperations(fa.Receiver, fb.Receiver),
            (BitSliceExpr.Slice sa, BitSliceExpr.Slice sb) =>
                sa.ByteOffset == sb.ByteOffset && SameBitExpr(sa.Source, sb.Source),
            (BitSliceExpr.Concat ca, BitSliceExpr.Concat cb) when ca.Pieces.Length == cb.Pieces.Length =>
                ca.Pieces.Zip(cb.Pieces).All(pair =>
                    pair.First.ByteOffset == pair.Second.ByteOffset
                    && pair.First.ByteWidth == pair.Second.ByteWidth
                    && SameBitExpr(pair.First.Expr, pair.Second.Expr)),
            _ => false
        };
    }

    /// <summary>将语义表达式提升到规范 <see cref="BitSliceExpr"/>（递归看穿单定义局部、位掩码移位、subpiece/piece/insert_lane）。</summary>
    public static BitSliceExpr Lift(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize,
        int maxDepth = 8)
    {
        return LiftCore(expression, singleDefs, fields, context, pointerSize, 0, maxDepth);
    }

    private static BitSliceExpr LiftCore(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize,
        int depth,
        int maxDepth)
    {
        var width = EstimateByteWidth(expr.Type, fields, context, pointerSize) ?? pointerSize;
        if (depth >= maxDepth)
        {
            return new BitSliceExpr.Whole(expr, width);
        }

        if (SemanticConstants.TryInt64(expr, out var intConst) && width is > 0 and <= 8)
        {
            return new BitSliceExpr.ConstBits(MaskBits(unchecked((ulong)intConst), width), width);
        }

        if (expr is SemanticExpression.Constant { Value: float f32 })
        {
            return new BitSliceExpr.ConstBits((uint)BitConverter.SingleToInt32Bits(f32), 4);
        }

        if (expr is SemanticExpression.Constant { Value: double f64 })
        {
            return new BitSliceExpr.ConstBits(unchecked((ulong)BitConverter.DoubleToInt64Bits(f64)), 8);
        }

        if (expr is SemanticExpression.Local local
            && singleDefs.TryGetValue(local.Id, out var rhs)
            && !ReferenceEquals(rhs, expr))
        {
            // 若局部本身已收成具名值类型（如 KeyValuePair<TKey, int> current = enumerator.Current），
            // 保留局部自身作为 Whole 投影锚点（避免把调用表达式重复内联复制多份）；
            // 仅当 rhs 是位切片/拼接/常量/转型原语时穿透展开。
            if (IsBitAlgebraicSource(rhs))
            {
                return LiftCore(rhs, singleDefs, fields, context, pointerSize, depth + 1, maxDepth);
            }
        }

        switch (expr)
        {
            case SemanticExpression.Unary
            {
                Operator: "cast" or "zero_extend" or "truncate" or "int_convert" or "uint_convert" or "bit_cast",
                Operand: var inner
            }:
            {
                var innerExpr = LiftCore(inner, singleDefs, fields, context, pointerSize, depth + 1, maxDepth);
                if (width > 0 && innerExpr.ByteWidth > width)
                {
                    return CanonicalizeSlice(innerExpr, 0, width);
                }

                return innerExpr;
            }

            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.subpiece",
                Arguments: [var subSrc, var subOffExpr]
            } when SemanticConstants.TryInt64(subOffExpr, out var subOff) && subOff is >= 0 and <= 64:
            {
                var liftedSrc = LiftCore(subSrc, singleDefs, fields, context, pointerSize, depth + 1, maxDepth);
                return CanonicalizeSlice(liftedSrc, (int)subOff, Math.Max(1, width));
            }

            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.register_lane",
                Arguments: [var regLaneSrc, var regLaneIdxExpr, ..]
            } when SemanticConstants.TryInt64(regLaneIdxExpr, out var regLaneIdx) && regLaneIdx is >= 0 and <= 15:
            {
                var liftedSrc = LiftCore(regLaneSrc, singleDefs, fields, context, pointerSize, depth + 1, maxDepth);
                var laneW = expr is SemanticExpression.RuntimeIntrinsic { AccessWidth: > 0 and var aw } ? aw : pointerSize;
                return CanonicalizeSlice(liftedSrc, (int)regLaneIdx * laneW, Math.Max(1, laneW));
            }

            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                AccessWidth: > 0 and var partStride,
                Arguments: [var partSrc, var partIdxExpr, ..]
            } when SemanticConstants.TryInt64(partIdxExpr, out var partIdx) && partIdx is >= 0 and <= 15:
            {
                var liftedSrc = LiftCore(partSrc, singleDefs, fields, context, pointerSize, depth + 1, maxDepth);
                return CanonicalizeSlice(liftedSrc, (int)partIdx * partStride, partStride);
            }

            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.piece",
                Arguments: [var highPart, var lowPart]
            }:
            {
                var lo = LiftCore(lowPart, singleDefs, fields, context, pointerSize, depth + 1, maxDepth);
                var hi = LiftCore(highPart, singleDefs, fields, context, pointerSize, depth + 1, maxDepth);
                var loW = Math.Max(1, lo.ByteWidth);
                var hiW = Math.Max(1, hi.ByteWidth);
                return CanonicalizeConcat(
                    [new BitSlicePiece(0, loW, lo), new BitSlicePiece(loW, hiW, hi)],
                    loW + hiW);
            }

            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.lane_splat" or "arm64.dup",
                Arguments: [var splatScalar]
            } splatIntr:
            {
                var liftedScalar = LiftCore(splatScalar, singleDefs, fields, context, pointerSize, depth + 1, maxDepth);
                var elemBytes = splatIntr.AccessWidth is 1 or 2 or 4 or 8
                    ? splatIntr.AccessWidth
                    : (EstimateByteWidth(splatScalar.Type, fields, context, pointerSize) is (1 or 2 or 4 or 8) and var estW
                        ? estW
                        : Math.Clamp(liftedScalar.ByteWidth, 1, 8));
                var totalBytes = width is 8 or 16 ? width : Math.Max(elemBytes * 2, 8);
                if (elemBytes > 0 && totalBytes >= elemBytes && totalBytes % elemBytes == 0)
                {
                    var laneSlice = liftedScalar.ByteWidth == elemBytes
                        ? liftedScalar
                        : CanonicalizeSlice(liftedScalar, 0, elemBytes);
                    var count = totalBytes / elemBytes;
                    var pieces = ImmutableArray.CreateBuilder<BitSlicePiece>(count);
                    for (var k = 0; k < count; k++)
                    {
                        pieces.Add(new BitSlicePiece(k * elemBytes, elemBytes, laneSlice));
                    }

                    return CanonicalizeConcat(pieces.ToImmutable(), totalBytes);
                }

                break;
            }

            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "insert.register_lane" or "insert.compound_part",
                Arguments: [var baseVec, var laneIdxExpr, var laneVal]
            } when SemanticConstants.TryInt64(laneIdxExpr, out var laneIdx) && laneIdx is >= 0 and <= 15:
            {
                var liftedLane = LiftCore(laneVal, singleDefs, fields, context, pointerSize, depth + 1, maxDepth);
                var laneBytes = EstimateByteWidth(laneVal.Type, fields, context, pointerSize)
                    ?? (liftedLane.ByteWidth > 0 ? liftedLane.ByteWidth : 4);
                var laneStart = (int)laneIdx * laneBytes;
                var liftedBase = LiftCore(baseVec, singleDefs, fields, context, pointerSize, depth + 1, maxDepth);
                var totalBytes = Math.Max(width, Math.Max(liftedBase.ByteWidth, laneStart + laneBytes));
                return InsertPiece(liftedBase, new BitSlicePiece(laneStart, laneBytes, liftedLane), totalBytes);
            }

            case SemanticExpression.Binary
            {
                Operator: ">>" or ">>>" or ">>u" or "lsr" or "asr",
                Left: var shiftSrc,
                Right: var shiftAmtExpr
            } when SemanticConstants.TryInt64(shiftAmtExpr, out var shiftBits)
                && shiftBits > 0
                && shiftBits % 8 == 0
                && shiftBits <= 56:
            {
                var byteShift = (int)(shiftBits / 8);
                var liftedSrc = LiftCore(shiftSrc, singleDefs, fields, context, pointerSize, depth + 1, maxDepth);
                var remWidth = liftedSrc.ByteWidth > byteShift ? liftedSrc.ByteWidth - byteShift : Math.Max(1, width);
                return CanonicalizeSlice(liftedSrc, byteShift, remWidth);
            }
        }

        return new BitSliceExpr.Whole(expr, Math.Max(1, width));
    }

    private static bool IsBitAlgebraicSource(SemanticExpression rhs) =>
        rhs switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Unary
            {
                Operator: "cast" or "zero_extend" or "truncate" or "int_convert" or "uint_convert" or "bit_cast"
            } => true,
            SemanticExpression.Binary { Operator: ">>" or ">>>" or ">>u" or "lsr" or "<<" or "|" or "&" } => true,
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.subpiece" or "ssa.piece" or "insert.register_lane" or "insert.compound_part"
                    or "load.register_lane" or "load.compound_part"
                    or "arm64.lane_splat" or "arm64.dup"
                    or "Default" or "Uninitialized"
            } => true,
            _ => false
        };

    public static BitSliceExpr CanonicalizeSlice(BitSliceExpr source, int byteOffset, int byteWidth)
    {
        if (byteOffset < 0 || byteWidth <= 0)
        {
            return new BitSliceExpr.Top(Math.Max(0, byteWidth));
        }

        if (byteOffset == 0 && source.ByteWidth == byteWidth)
        {
            return source;
        }

        switch (source)
        {
            case BitSliceExpr.ConstBits constBits:
            {
                if (byteOffset >= 8)
                {
                    return new BitSliceExpr.ConstBits(0, byteWidth);
                }

                var shifted = constBits.Bits >> (byteOffset * 8);
                return new BitSliceExpr.ConstBits(MaskBits(shifted, byteWidth), byteWidth);
            }

            case BitSliceExpr.Slice nested:
                return CanonicalizeSlice(nested.Source, nested.ByteOffset + byteOffset, byteWidth);

            case BitSliceExpr.Concat concat:
            {
                var sliceEnd = byteOffset + byteWidth;
                foreach (var piece in concat.Pieces)
                {
                    var pieceEnd = piece.ByteOffset + piece.ByteWidth;
                    if (piece.ByteOffset <= byteOffset && sliceEnd <= pieceEnd)
                    {
                        return CanonicalizeSlice(piece.Expr, byteOffset - piece.ByteOffset, byteWidth);
                    }
                }

                // 跨分片子集提取
                var subPieces = ImmutableArray.CreateBuilder<BitSlicePiece>();
                var coveredCursor = byteOffset;
                foreach (var piece in concat.Pieces.OrderBy(p => p.ByteOffset))
                {
                    var pieceEnd = piece.ByteOffset + piece.ByteWidth;
                    if (pieceEnd <= coveredCursor || piece.ByteOffset >= sliceEnd)
                    {
                        continue;
                    }

                    if (piece.ByteOffset > coveredCursor)
                    {
                        coveredCursor = -1;
                        break;
                    }

                    var takeStart = coveredCursor - piece.ByteOffset;
                    var takeEnd = Math.Min(pieceEnd, sliceEnd) - piece.ByteOffset;
                    var takeWidth = takeEnd - takeStart;
                    if (takeWidth <= 0)
                    {
                        continue;
                    }

                    subPieces.Add(new BitSlicePiece(
                        coveredCursor - byteOffset,
                        takeWidth,
                        CanonicalizeSlice(piece.Expr, takeStart, takeWidth)));
                    coveredCursor += takeWidth;
                    if (coveredCursor == sliceEnd)
                    {
                        break;
                    }
                }

                if (coveredCursor == sliceEnd && subPieces.Count > 0)
                {
                    return subPieces.Count == 1 && subPieces[0].ByteOffset == 0 && subPieces[0].ByteWidth == byteWidth
                        ? subPieces[0].Expr
                        : new BitSliceExpr.Concat(subPieces.ToImmutable(), byteWidth);
                }

                break;
            }
        }

        return new BitSliceExpr.Slice(source, byteOffset, byteWidth);
    }

    public static BitSliceExpr CanonicalizeConcat(IEnumerable<BitSlicePiece> pieces, int totalWidth)
    {
        var sorted = pieces
            .Where(p => p.ByteWidth > 0 && p.ByteOffset >= 0)
            .OrderBy(p => p.ByteOffset)
            .ToImmutableArray();
        if (sorted.Length == 0)
        {
            return new BitSliceExpr.Top(totalWidth);
        }

        if (sorted.Length == 1 && sorted[0].ByteOffset == 0 && sorted[0].ByteWidth == totalWidth)
        {
            return sorted[0].Expr;
        }

        if (totalWidth <= 8 && sorted.All(p => p.Expr is BitSliceExpr.ConstBits))
        {
            ulong combined = 0;
            var cursor = 0;
            var contiguous = true;
            foreach (var p in sorted)
            {
                if (p.ByteOffset != cursor)
                {
                    contiguous = false;
                    break;
                }

                var bits = ((BitSliceExpr.ConstBits)p.Expr).Bits;
                combined |= MaskBits(bits, p.ByteWidth) << (p.ByteOffset * 8);
                cursor += p.ByteWidth;
            }

            if (contiguous && cursor == totalWidth)
            {
                return new BitSliceExpr.ConstBits(MaskBits(combined, totalWidth), totalWidth);
            }
        }

        return new BitSliceExpr.Concat(sorted, totalWidth);
    }

    private static BitSliceExpr InsertPiece(BitSliceExpr baseExpr, BitSlicePiece inserted, int totalWidth)
    {
        var insStart = inserted.ByteOffset;
        var insEnd = inserted.ByteOffset + inserted.ByteWidth;
        var builder = ImmutableArray.CreateBuilder<BitSlicePiece>();

        if (baseExpr is BitSliceExpr.Concat existing)
        {
            foreach (var piece in existing.Pieces)
            {
                var pStart = piece.ByteOffset;
                var pEnd = piece.ByteOffset + piece.ByteWidth;
                if (pEnd <= insStart || pStart >= insEnd)
                {
                    builder.Add(piece);
                    continue;
                }

                if (pStart < insStart)
                {
                    var leftW = insStart - pStart;
                    builder.Add(new BitSlicePiece(pStart, leftW, CanonicalizeSlice(piece.Expr, 0, leftW)));
                }

                if (pEnd > insEnd)
                {
                    var rightOff = insEnd - pStart;
                    var rightW = pEnd - insEnd;
                    builder.Add(new BitSlicePiece(insEnd, rightW, CanonicalizeSlice(piece.Expr, rightOff, rightW)));
                }
            }
        }
        else if (baseExpr is not BitSliceExpr.Top && baseExpr.ByteWidth > 0)
        {
            if (insStart > 0)
            {
                var leftW = Math.Min(insStart, baseExpr.ByteWidth);
                builder.Add(new BitSlicePiece(0, leftW, CanonicalizeSlice(baseExpr, 0, leftW)));
            }

            if (baseExpr.ByteWidth > insEnd)
            {
                var rightW = baseExpr.ByteWidth - insEnd;
                builder.Add(new BitSlicePiece(insEnd, rightW, CanonicalizeSlice(baseExpr, insEnd, rightW)));
            }
        }

        builder.Add(inserted);
        return CanonicalizeConcat(builder, totalWidth);
    }

    /// <summary>
    /// 将字节切片 <c>[byteOffset, byteOffset + sliceBytes)</c> 还原为无 intrinsic 的类型安全语义表达式：
    /// <list type="number">
    /// <item>首先执行 <see cref="BitSliceExpr"/> 代数消解（常量切片、嵌套 subpiece 归并、piece/insert 分片提取、同宽零偏移恒等）。</item>
    /// <item>若源是值类型（含 <c>KeyValuePair&lt;TKey, int&gt;</c> 等半开放泛型值类型），按元数据布局执行<b>含尾部对齐填充感知</b>的精确字段投影。</item>
    /// <item>若源是 ≤8 字节原始整数且切片在低位或字节对齐位，还原为标准 C# 移位 + 窄化转换。</item>
    /// </list>
    /// </summary>
    public static bool TryExtractExpressionSlice(
        SemanticExpression source,
        int byteOffset,
        int sliceBytes,
        TypeConstraint expectedType,
        EvidenceSet evidence,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize,
        out SemanticExpression result)
    {
        result = default!;
        if (byteOffset < 0 || sliceBytes <= 0)
        {
            return false;
        }

        // 1. 位切片代数格提升与规范化归约
        var lifted = Lift(source, singleDefs, fields, context, pointerSize);
        var sliced = CanonicalizeSlice(lifted, byteOffset, sliceBytes);
        if (TryMaterializeReducedSlice(sliced, expectedType, evidence, fields, context, pointerSize, out result))
        {
            return true;
        }

        // 2. 值类型布局字段投影（支持闭合结构体、嵌套值类型、以及含尾部对齐填充的半开放泛型结构体如 KeyValuePair<TKey, int>）
        if (fields is not null
            && TryProjectStructSlice(source, byteOffset, sliceBytes, expectedType, evidence, singleDefs, fields, context, pointerSize, out result))
        {
            return true;
        }

        // 3. 若源是单定义局部，查看其定义本身是否是值类型表达式（如局部类型尚未传播到 Local.Type 时）
        if (fields is not null
            && source is SemanticExpression.Local srcLocal
            && singleDefs.TryGetValue(srcLocal.Id, out var srcDef))
        {
            if (srcDef.Type is TypeConstraint.ManagedValue
                && source.Type is not TypeConstraint.ManagedValue)
            {
                var typedLocal = srcLocal with { Type = srcDef.Type };
                if (TryProjectStructSlice(typedLocal, byteOffset, sliceBytes, expectedType, evidence, singleDefs, fields, context, pointerSize, out result))
                {
                    return true;
                }
            }

            if (srcDef is SemanticExpression.Unary
                {
                    Operator: "cast" or "to_pointer" or "bit_cast",
                    Type: TypeConstraint.Integer or TypeConstraint.NativePointer,
                    Operand: { Type: TypeConstraint.ManagedValue { Type: var castDefVt } } innerDefMv
                }
                && !IsPrimitiveSystemValueType(castDefVt)
                && !EvaluationEffects.AnyObservable(innerDefMv)
                && TryProjectStructSlice(innerDefMv, byteOffset, sliceBytes, expectedType, evidence, singleDefs, fields, context, pointerSize, out result))
            {
                return true;
            }
        }

        if (fields is not null
            && source is SemanticExpression.Unary
            {
                Operator: "cast" or "to_pointer" or "bit_cast",
                Type: TypeConstraint.Integer or TypeConstraint.NativePointer,
                Operand: { Type: TypeConstraint.ManagedValue { Type: var castSrcVt } } innerSrcMv
            }
            && !IsPrimitiveSystemValueType(castSrcVt)
            && !EvaluationEffects.AnyObservable(innerSrcMv)
            && TryProjectStructSlice(innerSrcMv, byteOffset, sliceBytes, expectedType, evidence, singleDefs, fields, context, pointerSize, out result))
        {
            return true;
        }

        // 4. 标量整数/浮点位串子切片：零偏移窄化或字节移位截断（彻底消除标量寄存器上的 ssa.subpiece）
        if (TryExtractPrimitiveScalarSlice(source, byteOffset, sliceBytes, expectedType, evidence, fields, context, pointerSize, out result))
        {
            return true;
        }

        return false;
    }

    internal static bool TryMaterializeReducedSlice(
        BitSliceExpr sliced,
        TypeConstraint expectedType,
        EvidenceSet evidence,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize,
        out SemanticExpression materialized)
    {
        materialized = default!;
        switch (sliced)
        {
            case BitSliceExpr.ConstBits constBits:
                return TryMaterializeConstantBits(constBits.Bits, constBits.ByteWidth, expectedType, evidence, out materialized);

            case BitSliceExpr.Whole whole:
            {
                var expr = whole.Expression;
                if (expr is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "ssa.subpiece" or "ssa.piece" or "load.compound" or "load.compound_part" or "load.register_lane"
                            or "insert.compound_part" or "insert.register_lane"
                    })
                {
                    return false;
                }

                var wholeBytes = EstimateByteWidth(expr.Type, fields, context, pointerSize);
                if (wholeBytes is > 0 && wholeBytes.Value == sliced.ByteWidth
                    && IsTypeCompatibleOrAdaptable(expr, expectedType, evidence, pointerSize, out materialized))
                {
                    return true;
                }

                if (wholeBytes is > 0 && wholeBytes.Value > sliced.ByteWidth
                    && sliced.ByteWidth is 1 or 2 or 4
                    && expr.Type is TypeConstraint.Integer)
                {
                    var narrowType = new TypeConstraint.Integer(
                        sliced.ByteWidth * 8,
                        expectedType is TypeConstraint.Integer { Signedness: var s } ? s : Signedness.Signed,
                        evidence);
                    var narrowed = new SemanticExpression.Unary("truncate", expr, narrowType, evidence);
                    if (IsTypeCompatibleOrAdaptable(narrowed, expectedType, evidence, pointerSize, out materialized))
                    {
                        return true;
                    }
                }

                return false;
            }

            case BitSliceExpr.FieldProjection proj:
            {
                var fieldExpr = new SemanticExpression.Field(proj.Field, proj.Receiver, IsStatic: false, proj.FieldType, evidence);
                return IsTypeCompatibleOrAdaptable(fieldExpr, expectedType, evidence, pointerSize, out materialized);
            }
        }

        return false;
    }

    /// <summary>
    /// 含尾部对齐填充感知（Padding-Aware）的值类型字节切片投影定律：
    /// 对任意值 <c>v : ManagedValue(S)</c> 上的字节区间 <c>[sliceOffset, sliceOffset + sliceBytes)</c>：
    /// <list type="bullet">
    /// <item>若 <c>S</c> 恰有唯一字段 <c>f</c> 起点在 <c>sliceOffset</c> 且 <c>0 &lt; sizeof(f) &lt;= sliceBytes</c>，
    /// 且 <c>S</c> 中<b>没有任何其他字段</b>与尾部区间 <c>[sliceOffset + sizeof(f), sliceOffset + sliceBytes)</c> 相交
    /// （即寄存器高字节纯属结构体尾部/字段间对齐填充），则该切片唯一确定地投影为 <c>v.f</c>；</item>
    /// <item>若 <c>[sliceOffset, sliceOffset + sliceBytes)</c> 完全落在某个嵌套值类型字段 <c>outer</c> 内部，递归向内投影 <c>v.outer.inner</c>。</item>
    /// </list>
    /// </summary>
    public static bool TryProjectStructSlice(
        SemanticExpression receiver,
        int sliceOffset,
        int sliceBytes,
        TypeConstraint expectedType,
        EvidenceSet evidence,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        IInstanceFieldLookup fields,
        TypeKey context,
        int pointerSize,
        out SemanticExpression projected,
        int depth = 0)
    {
        projected = default!;
        if (depth > 4 || sliceOffset < 0 || sliceBytes <= 0)
        {
            return false;
        }

        TypeKey structType;
        if (receiver.Type is TypeConstraint.ManagedValue { Type: var directVt } && !IsPrimitiveSystemValueType(directVt))
        {
            structType = directVt;
        }
        else if (receiver is SemanticExpression.Local loc
            && singleDefs.TryGetValue(loc.Id, out var def)
            && def.Type is TypeConstraint.ManagedValue { Type: var defVt }
            && !IsPrimitiveSystemValueType(defVt))
        {
            structType = defVt;
            receiver = loc with { Type = def.Type };
        }
        else
        {
            return false;
        }

        var layout = ResolveValueTypeFieldSpans(structType, fields, context, pointerSize);
        if (layout.Length == 0)
        {
            return false;
        }

        // 1) 查找起点恰好等于 sliceOffset 的字段（精确宽度匹配优先，其次是尾部纯对齐填充匹配）
        var candidatesAtStart = new List<ResolvedFieldSpan>(2);
        foreach (var item in layout)
        {
            if (item.Offset == sliceOffset && item.ByteWidth > 0 && item.ByteWidth <= sliceBytes)
            {
                candidatesAtStart.Add(item);
            }
        }

        if (candidatesAtStart.Count > 0)
        {
            // 若同偏移存在联合体多字段（ExplicitLayout），优先挑宽度精确等于 sliceBytes 且与 expectedType 匹配的唯一字段
            ResolvedFieldSpan? chosen = null;
            foreach (var cand in candidatesAtStart)
            {
                var padStart = sliceOffset + cand.ByteWidth;
                var padEnd = sliceOffset + sliceBytes;
                var overlapsOtherField = false;
                if (padStart < padEnd)
                {
                    foreach (var other in layout)
                    {
                        if (other.Field.Equals(cand.Field) && other.Offset == cand.Offset)
                        {
                            continue;
                        }

                        var otherEnd = other.Offset + Math.Max(1, other.ByteWidth);
                        if (other.Offset < padEnd && padStart < otherEnd)
                        {
                            overlapsOtherField = true;
                            break;
                        }
                    }
                }

                if (overlapsOtherField)
                {
                    continue;
                }

                var fieldCandidate = new SemanticExpression.Field(cand.Field, receiver, IsStatic: false, cand.Type, evidence);
                if (!IsFieldProjectionTypeCompatible(cand.Type, expectedType, fields, context, pointerSize))
                {
                    continue;
                }

                if (chosen is not null)
                {
                    // 同起点存在多于一个同样满足无填充冲突且类型兼容的联合体字段：仅当其中一个精确等宽而另一个不等宽时消歧
                    if (cand.ByteWidth == sliceBytes && chosen.Value.ByteWidth != sliceBytes)
                    {
                        chosen = cand;
                        continue;
                    }

                    if (chosen.Value.ByteWidth == sliceBytes && cand.ByteWidth != sliceBytes)
                    {
                        continue;
                    }

                    chosen = null;
                    break;
                }

                chosen = cand;
            }

            if (chosen is { } winner)
            {
                var fieldExpr = MakeProjectedFieldAccess(structType, winner.Field, winner.Type, receiver, evidence);
                if (IsTypeCompatibleOrAdaptable(fieldExpr, expectedType, evidence, pointerSize, out projected))
                {
                    return true;
                }

                // 若胜出字段本身是嵌套值类型包装器（如 `QueuedState.state` : `StateHandle`）且调用方期望的是内部类型（如 `StateInfo` 引用），
                // 先让位于第 2 步递归剥开内部字段 `queued.state.m_State`！
                if (expectedType is not TypeConstraint.Unknown
                    && winner.Type is TypeConstraint.ManagedValue { Type: var winnerVt }
                    && !IsPrimitiveSystemValueType(winnerVt)
                    && TryProjectStructSlice(
                        fieldExpr,
                        0,
                        sliceBytes,
                        expectedType,
                        evidence,
                        singleDefs,
                        fields,
                        context,
                        pointerSize,
                        out projected,
                        depth + 1))
                {
                    return true;
                }

                projected = fieldExpr;
                return true;
            }
        }

        // 2) 检查切片是否完整落在某个嵌套值类型字段内部：递归投影 v.outer.inner
        foreach (var item in layout)
        {
            if (item.ByteWidth <= 0)
            {
                continue;
            }

            var itemEnd = item.Offset + item.ByteWidth;
            if (item.Offset <= sliceOffset
                && sliceOffset + sliceBytes <= itemEnd
                && item.Type is TypeConstraint.ManagedValue { Type: var nestedVt }
                && !IsPrimitiveSystemValueType(nestedVt))
            {
                var outerExpr = MakeProjectedFieldAccess(structType, item.Field, item.Type, receiver, evidence);
                if (TryProjectStructSlice(
                        outerExpr,
                        sliceOffset - item.Offset,
                        sliceBytes,
                        expectedType,
                        evidence,
                        singleDefs,
                        fields,
                        context,
                        pointerSize,
                        out projected,
                        depth + 1))
                {
                    return true;
                }
            }
        }

        // 3) 多标量字段打包切片投影（例如 AAPCS64 下 16B 混合结构体 ByteSpan / ArraySegment<T> 的第 1 寄存器通道 [8..16) 打包了 offset:i32 与 length:i32）：
        // 当切片宽度为 2/4/8 字节整数寄存器字，且区间内所有重叠字段均完整落在该切片内、互不重叠、全部为标量值字段时，按小端位偏移精确重建位或打包表达式。
        if (sliceBytes is 2 or 4 or 8
            && expectedType is TypeConstraint.Unknown or TypeConstraint.Integer
            && TryProjectBitPackedScalarSlice(receiver, layout, sliceOffset, sliceBytes, expectedType, evidence, out projected))
        {
            return true;
        }

        return false;
    }

    public static SemanticExpression MakeProjectedFieldAccess(
        TypeKey owner,
        FieldKey field,
        TypeConstraint fieldType,
        SemanticExpression receiver,
        EvidenceSet evidence)
    {
        if (owner is { Namespace: "System", Name: "Nullable`1" }
            || (owner is { Namespace: "System", Name: "Nullable" } && owner.Arguments.Length == 1))
        {
            if (field.Name == "value")
            {
                return new SemanticExpression.Call(
                    new MethodKey(owner, "GetValueOrDefault"),
                    "GetValueOrDefault",
                    receiver,
                    [],
                    CallDispatch.Direct,
                    fieldType,
                    evidence)
                {
                    InlinedAccessor = InlinedAccessorKind.Getter,
                    InlinedField = field
                };
            }

            if (field.Name is "hasValue" or "has_value")
            {
                return new SemanticExpression.Call(
                    new MethodKey(owner, "get_HasValue"),
                    "get_HasValue",
                    receiver,
                    [],
                    CallDispatch.Direct,
                    fieldType,
                    evidence)
                {
                    InlinedAccessor = InlinedAccessorKind.Getter,
                    InlinedField = field
                };
            }
        }

        return new SemanticExpression.Field(field, receiver, IsStatic: false, fieldType, evidence);
    }

    private static bool TryProjectBitPackedScalarSlice(
        SemanticExpression receiver,
        ImmutableArray<ResolvedFieldSpan> layout,
        int sliceOffset,
        int sliceBytes,
        TypeConstraint expectedType,
        EvidenceSet evidence,
        out SemanticExpression projected)
    {
        projected = default!;
        var sliceEnd = sliceOffset + sliceBytes;
        var overlapping = new List<ResolvedFieldSpan>(4);
        foreach (var item in layout)
        {
            if (item.ByteWidth <= 0)
            {
                continue;
            }

            var itemEnd = item.Offset + item.ByteWidth;
            if (itemEnd <= sliceOffset || item.Offset >= sliceEnd)
            {
                continue;
            }

            // 任何跨出切片边界、或非 1/2/4 字节标量的字段（如托管引用）均不可做整数位拼接投影。
            if (item.Offset < sliceOffset || itemEnd > sliceEnd || item.ByteWidth is not (1 or 2 or 4))
            {
                return false;
            }

            if (item.Type is not (TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.Float { Width: 32 }))
            {
                return false;
            }

            overlapping.Add(item);
        }

        if (overlapping.Count < 2)
        {
            return false;
        }

        overlapping.Sort((a, b) => a.Offset.CompareTo(b.Offset));
        for (var i = 1; i < overlapping.Count; i++)
        {
            if (overlapping[i].Offset < overlapping[i - 1].Offset + overlapping[i - 1].ByteWidth)
            {
                return false;
            }
        }

        var sliceBits = sliceBytes * 8;
        var uSliceType = new TypeConstraint.Integer(sliceBits, Signedness.Unsigned, evidence);
        SemanticExpression? acc = null;
        foreach (var item in overlapping)
        {
            SemanticExpression piece = new SemanticExpression.Field(item.Field, receiver, IsStatic: false, item.Type, evidence);
            var itemBits = item.ByteWidth * 8;
            var uItemType = new TypeConstraint.Integer(itemBits, Signedness.Unsigned, evidence);
            if (item.Type is TypeConstraint.Float { Width: 32 })
            {
                return false;
            }

            if (!TypeConstraintShape.Same(piece.Type, uItemType))
            {
                piece = new SemanticExpression.Unary("cast", piece, uItemType, evidence);
            }

            if (itemBits < sliceBits)
            {
                piece = new SemanticExpression.Unary("zero_extend", piece, uSliceType, evidence);
            }

            var bitShift = (item.Offset - sliceOffset) * 8;
            if (bitShift > 0)
            {
                var shiftConst = new SemanticExpression.Constant(bitShift, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence);
                piece = new SemanticExpression.Binary("<<", piece, shiftConst, uSliceType, evidence);
            }

            acc = acc is null ? piece : new SemanticExpression.Binary("|", acc, piece, uSliceType, evidence);
        }

        if (acc is null)
        {
            return false;
        }

        if (expectedType is TypeConstraint.Integer targetInt && !TypeConstraintShape.Same(acc.Type, targetInt))
        {
            projected = new SemanticExpression.Unary("cast", acc, targetInt, evidence);
            return true;
        }

        var defaultSigned = new TypeConstraint.Integer(sliceBits, Signedness.Signed, evidence);
        projected = new SemanticExpression.Unary("cast", acc, defaultSigned, evidence);
        return true;
    }

    public readonly record struct ResolvedFieldSpan(
        FieldKey Field,
        int Offset,
        int ByteWidth,
        TypeConstraint Type);

    /// <summary>
    /// 提取值类型的完整字节区间字段表。
    /// 支持闭合结构体以及含开放类型参数 <c>T</c> 的半开放泛型值类型（如 <c>KeyValuePair&lt;TKey, int&gt;</c>）：
    /// 在 IL2CPP 引用共享实例化下，无 <c>struct</c> 值类型约束的开放类型形参按指针宽度 <paramref name="pointerSize"/> 排布并遵守自然对齐。
    /// </summary>
    public static ImmutableArray<ResolvedFieldSpan> ResolveValueTypeFieldSpans(
        TypeKey structType,
        IInstanceFieldLookup fields,
        TypeKey context,
        int pointerSize,
        int layoutDepth = 0)
    {
        if (layoutDepth > 6)
        {
            return [];
        }

        var paramMap = BuildGenericOwnerParamMap(structType, fields, context);
        if (fields.ValueTypeInstanceFields(structType, context) is { IsDefaultOrEmpty: false } directFields)
        {
            var builder = ImmutableArray.CreateBuilder<ResolvedFieldSpan>(directFields.Length);
            var allDirectSized = true;
            foreach (var f in directFields)
            {
                var substituted = SubstituteGenericTypeArgFromOwner(structType, f.Type, paramMap, fields, context);
                var width = EstimateByteWidthCore(substituted, fields, context, pointerSize, allowOpenRefParamWidth: true, layoutDepth + 1);
                if (width is not > 0)
                {
                    allDirectSized = false;
                    break;
                }

                builder.Add(new ResolvedFieldSpan(f.Key, f.Offset, width.Value, substituted));
            }

            if (allDirectSized)
            {
                return builder.MoveToImmutable();
            }
        }

        if (fields.IsValueType(structType, context) == false)
        {
            return [];
        }

        var sequential = ImmutableArray.CreateBuilder<ResolvedFieldSpan>();
        var cursor = 0;
        for (var idx = 0; idx < 24; idx++)
        {
            if (fields.FindClassFieldByIndex(structType, idx, context) is not { } member)
            {
                break;
            }

            var memberType = SubstituteGenericTypeArgFromOwner(structType, member.Type, paramMap, fields, context);
            var width = EstimateByteWidthCore(memberType, fields, context, pointerSize, allowOpenRefParamWidth: true, layoutDepth + 1);
            if (width is not > 0)
            {
                return [];
            }

            var align = EstimateNaturalAlignment(memberType, fields, context, pointerSize, width.Value, layoutDepth + 1);
            var alignedOffset = (cursor + align - 1) & ~(align - 1);

            if (fields.FindInstanceField(structType, alignedOffset, context) is { } verified
                && !string.Equals(verified.Key.Name, member.Key.Name, StringComparison.Ordinal))
            {
                return [];
            }

            sequential.Add(new ResolvedFieldSpan(member.Key, alignedOffset, width.Value, memberType));
            cursor = alignedOffset + width.Value;
        }

        return sequential.ToImmutable();
    }

    private static Dictionary<string, int>? BuildGenericOwnerParamMap(
        TypeKey owner,
        IInstanceFieldLookup fields,
        TypeKey context)
    {
        if (owner.Arguments.IsDefaultOrEmpty)
        {
            return null;
        }

        var openDef = owner.Definition;
        var discovered = new List<string>(owner.Arguments.Length);
        void CollectOpenParams(TypeKey key)
        {
            while (ManagedArrayType.RankOf(key.Name) is var rank and > 0)
            {
                var suffix = ManagedArrayType.RankSuffix(rank);
                key = key with { Name = key.Name[..^suffix.Length] };
            }

            while (key.Name.EndsWith("*", StringComparison.Ordinal))
            {
                key = key with { Name = key.Name[..^1] };
            }

            if (string.IsNullOrEmpty(key.Assembly) && string.IsNullOrEmpty(key.Namespace) && key.Arguments.IsDefaultOrEmpty)
            {
                if (!string.IsNullOrEmpty(key.Name)
                    && !key.Name.StartsWith('!')
                    && !FullySharedGenericAbi.ContainsMarker(key.Name)
                    && !discovered.Contains(key.Name))
                {
                    discovered.Add(key.Name);
                }
                return;
            }

            foreach (var arg in key.Arguments)
            {
                CollectOpenParams(arg);
            }
        }

        for (var idx = 0; idx < 24; idx++)
        {
            if (fields.FindClassFieldByIndex(openDef, idx, context) is not { } openMember)
            {
                break;
            }

            switch (openMember.Type)
            {
                case TypeConstraint.ManagedValue { Type: var vt }:
                    CollectOpenParams(vt);
                    break;
                case TypeConstraint.ManagedReference { Type: { } rt }:
                    CollectOpenParams(rt);
                    break;
                case TypeConstraint.ManagedByRef { Type: { } bt }:
                    CollectOpenParams(bt);
                    break;
            }
        }

        var map = new Dictionary<string, int>(StringComparer.Ordinal);
        if (owner.Arguments.Length == 1 && discovered.Count == 1)
        {
            map[discovered[0]] = 0;
        }
        else if (discovered.Count == owner.Arguments.Length)
        {
            for (var i = 0; i < discovered.Count; i++)
            {
                map[discovered[i]] = i;
            }
        }

        return map;
    }

    private static TypeConstraint SubstituteGenericTypeArgFromOwner(
        TypeKey owner,
        TypeConstraint fieldType,
        Dictionary<string, int>? paramMap,
        IInstanceFieldLookup fields,
        TypeKey context)
    {
        if (owner.Arguments.IsDefaultOrEmpty)
        {
            return fieldType;
        }

        bool TryResolveTypeParam(TypeKey bare, out TypeKey resolved)
        {
            resolved = default;
            if (!string.IsNullOrEmpty(bare.Assembly)
                || !string.IsNullOrEmpty(bare.Namespace)
                || !bare.Arguments.IsDefaultOrEmpty
                || ManagedArrayType.RankOf(bare.Name) > 0
                || bare.Name.EndsWith("*", StringComparison.Ordinal))
            {
                return false;
            }

            if (bare.Name.StartsWith('!')
                && int.TryParse(bare.Name.AsSpan(bare.Name.StartsWith("!!", StringComparison.Ordinal) ? 2 : 1), out var pos)
                && pos >= 0 && pos < owner.Arguments.Length)
            {
                resolved = owner.Arguments[pos];
                return true;
            }

            if (owner.Arguments.Length == 1 && !FullySharedGenericAbi.ContainsMarker(bare.Name))
            {
                resolved = owner.Arguments[0];
                return true;
            }

            if (paramMap is not null && paramMap.TryGetValue(bare.Name, out var mappedPos) && mappedPos < owner.Arguments.Length)
            {
                resolved = owner.Arguments[mappedPos];
                return true;
            }

            return false;
        }

        TypeKey SubstituteKey(TypeKey key)
        {
            if (ManagedArrayType.RankOf(key.Name) is var rank and > 0)
            {
                var suffix = ManagedArrayType.RankSuffix(rank);
                var elemKey = key with { Name = key.Name[..^suffix.Length] };
                var subElem = SubstituteKey(elemKey);
                return subElem.Equals(elemKey)
                    ? key
                    : subElem with { Name = subElem.Name + suffix };
            }

            if (key.Name.EndsWith("*", StringComparison.Ordinal))
            {
                var elemKey = key with { Name = key.Name[..^1] };
                var subElem = SubstituteKey(elemKey);
                return subElem.Equals(elemKey)
                    ? key
                    : subElem with { Name = subElem.Name + "*" };
            }

            if (TryResolveTypeParam(key, out var directArg))
            {
                return directArg;
            }

            if (key.Arguments.IsDefaultOrEmpty)
            {
                return key;
            }

            var changed = false;
            var args = ImmutableArray.CreateBuilder<TypeKey>(key.Arguments.Length);
            foreach (var a in key.Arguments)
            {
                var sub = SubstituteKey(a);
                changed |= !sub.Equals(a);
                args.Add(sub);
            }

            return changed ? key with { GenericArguments = args.MoveToImmutable() } : key;
        }

        TypeKey? candidateKey = fieldType switch
        {
            TypeConstraint.ManagedValue { Type: var vt } => vt,
            TypeConstraint.ManagedReference { Type: { } rt } => rt,
            _ => null
        };
        if (candidateKey is not { } rawKey)
        {
            return fieldType;
        }

        if (TryResolveTypeParam(rawKey, out var argKey))
        {
            return ConstraintForTypeArgument(argKey, fieldType.Evidence, fields, context);
        }

        var substitutedKey = SubstituteKey(rawKey);
        if (substitutedKey.Equals(rawKey))
        {
            return fieldType;
        }

        return fieldType switch
        {
            TypeConstraint.ManagedValue mv => mv with { Type = substitutedKey },
            TypeConstraint.ManagedReference mr => mr with { Type = substitutedKey },
            _ => fieldType
        };
    }

    private static TypeConstraint ConstraintForTypeArgument(
        TypeKey arg,
        EvidenceSet evidence,
        IInstanceFieldLookup fields,
        TypeKey context)
    {
        if (arg is { Namespace: "System", Name: "Boolean" })
        {
            return new TypeConstraint.Integer(1, Signedness.Unsigned, evidence);
        }

        if (arg is { Namespace: "System", Name: "Byte" })
        {
            return new TypeConstraint.Integer(8, Signedness.Unsigned, evidence);
        }

        if (arg is { Namespace: "System", Name: "SByte" })
        {
            return new TypeConstraint.Integer(8, Signedness.Signed, evidence);
        }

        if (arg is { Namespace: "System", Name: "Int16" })
        {
            return new TypeConstraint.Integer(16, Signedness.Signed, evidence);
        }

        if (arg is { Namespace: "System", Name: "UInt16" or "Char" })
        {
            return new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, IsCharacter: arg.Name == "Char");
        }

        if (arg is { Namespace: "System", Name: "Int32" })
        {
            return new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        }

        if (arg is { Namespace: "System", Name: "UInt32" })
        {
            return new TypeConstraint.Integer(32, Signedness.Unsigned, evidence);
        }

        if (arg is { Namespace: "System", Name: "Int64" })
        {
            return new TypeConstraint.Integer(64, Signedness.Signed, evidence);
        }

        if (arg is { Namespace: "System", Name: "UInt64" })
        {
            return new TypeConstraint.Integer(64, Signedness.Unsigned, evidence);
        }

        if (arg is { Namespace: "System", Name: "Single" })
        {
            return new TypeConstraint.Float(32, evidence);
        }

        if (arg is { Namespace: "System", Name: "Double" })
        {
            return new TypeConstraint.Float(64, evidence);
        }

        if ((string.IsNullOrEmpty(arg.Assembly) && string.IsNullOrEmpty(arg.Namespace))
            || FullySharedGenericAbi.ContainsMarker(arg.Name))
        {
            return fields.HasValueTypeConstraint(arg) == true
                ? new TypeConstraint.ManagedValue(arg, evidence)
                : new TypeConstraint.ManagedReference(arg, evidence);
        }

        return fields.IsValueType(arg, context) == true
            ? new TypeConstraint.ManagedValue(arg, evidence)
            : new TypeConstraint.ManagedReference(arg, evidence);
    }

    private static int EstimateNaturalAlignment(
        TypeConstraint type,
        IInstanceFieldLookup fields,
        TypeKey context,
        int pointerSize,
        int byteWidth,
        int layoutDepth = 0)
    {
        if (type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef or TypeConstraint.FunctionPointer)
        {
            return pointerSize;
        }

        if (layoutDepth <= 6 && type is TypeConstraint.ManagedValue { Type: var vt } && !IsPrimitiveSystemValueType(vt))
        {
            var spans = ResolveValueTypeFieldSpans(vt, fields, context, pointerSize, layoutDepth + 1);
            if (!spans.IsDefaultOrEmpty)
            {
                var maxAlign = 1;
                foreach (var m in spans)
                {
                    maxAlign = Math.Max(maxAlign, EstimateNaturalAlignment(m.Type, fields, context, pointerSize, m.ByteWidth, layoutDepth + 1));
                }

                return Math.Min(pointerSize, maxAlign);
            }
        }

        return byteWidth switch
        {
            >= 8 => Math.Min(8, pointerSize),
            >= 4 => 4,
            >= 2 => 2,
            _ => 1
        };
    }

    private static bool IsFieldProjectionTypeCompatible(
        TypeConstraint fieldType,
        TypeConstraint expectedType,
        IInstanceFieldLookup fields,
        TypeKey context,
        int pointerSize)
    {
        if (expectedType is TypeConstraint.Unknown)
        {
            return true;
        }

        // 在共享泛型实现中，8 字节 GPR 第二通道常被降层临时标注为 object / Int64 / TKey，
        // 而结构体该通道实际承载的是 4 字节 int + 4 字节尾部填充（如 KeyValuePair<TKey, int> 的 value 字段）！
        // 只要 expectedType 是未收窄的寄存器容器类型（System.Object 或 64 位原始整数），允许投影为真实布局字段并在必要时由上层适配。
        if (expectedType is TypeConstraint.ManagedReference { Type: null or { Namespace: "System", Name: "Object" } })
        {
            return true;
        }

        if (expectedType is TypeConstraint.ManagedReference { Type: { Assembly.Length: 0, Namespace.Length: 0 } }
            || expectedType is TypeConstraint.ManagedValue { Type: { Assembly.Length: 0, Namespace.Length: 0 } })
        {
            // 开放类型形参被错标到第二通道（如 `TKey value = (TKey)load.compound_part(current, 1)`，只因 current 的首类型实参被借用）：
            // 当实际字段类型已经是确切的闭合非开放类型（如 int）时，允许投影为真实的 `current.value`！
            return !IsOpenTypeParameterConstraint(fieldType);
        }

        if (expectedType is TypeConstraint.Integer { Width: 64 }
            && EstimateByteWidth(fieldType, fields, context, pointerSize) is > 0 and <= 8)
        {
            return true;
        }

        var fieldBytes = EstimateByteWidth(fieldType, fields, context, pointerSize, allowOpenRefParamWidth: true);
        var expectedBytes = EstimateByteWidth(expectedType, fields, context, pointerSize, allowOpenRefParamWidth: true);
        return fieldBytes is > 0 && expectedBytes is > 0 && fieldBytes.Value <= expectedBytes.Value;
    }

    private static bool IsOpenTypeParameterConstraint(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type: { Assembly.Length: 0, Namespace.Length: 0 } } => true,
            TypeConstraint.ManagedValue { Type: { Assembly.Length: 0, Namespace.Length: 0 } } => true,
            TypeConstraint.ManagedReference { Type: { Name: var n } } when FullySharedGenericAbi.ContainsMarker(n) => true,
            TypeConstraint.ManagedValue { Type: { Name: var n } } when FullySharedGenericAbi.ContainsMarker(n) => true,
            _ => false
        };

    private static bool TryExtractPrimitiveScalarSlice(
        SemanticExpression source,
        int byteOffset,
        int sliceBytes,
        TypeConstraint expectedType,
        EvidenceSet evidence,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize,
        out SemanticExpression extracted)
    {
        extracted = default!;
        if (source is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadCompound })
        {
            return false;
        }

        var srcBytes = EstimateByteWidth(source.Type, fields, context, pointerSize);
        if (srcBytes is not (> 0 and <= 16) || byteOffset + sliceBytes > srcBytes.Value)
        {
            return false;
        }

        // 标量整数上的位切片：(src >> (byteOffset * 8)) 窄化或位转浮点
        if (source.Type is TypeConstraint.Integer or TypeConstraint.Enum
            && srcBytes.Value <= 8
            && sliceBytes is 1 or 2 or 4 or 8)
        {
            SemanticExpression shifted = source;
            if (byteOffset > 0)
            {
                var unsignedType = new TypeConstraint.Integer(srcBytes.Value * 8, Signedness.Unsigned, evidence);
                var unsignedSrc = source.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                    ? source
                    : new SemanticExpression.Unary("uint_convert", source, unsignedType, evidence);
                var shiftConst = new SemanticExpression.Constant(
                    byteOffset * 8,
                    new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                    evidence);
                shifted = new SemanticExpression.Binary(">>u", unsignedSrc, shiftConst, unsignedType, evidence);
            }

            if (expectedType is TypeConstraint.Float { Width: 32 } && sliceBytes == 4)
            {
                var int32Slice = sliceBytes == srcBytes.Value && byteOffset == 0
                    ? shifted
                    : new SemanticExpression.Unary(
                        "truncate",
                        shifted,
                        new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                        evidence);
                extracted = new SemanticExpression.Unary("bit_cast", int32Slice, expectedType, evidence);
                return true;
            }

            if (expectedType is TypeConstraint.Float { Width: 64 } && sliceBytes == 8 && byteOffset == 0)
            {
                extracted = new SemanticExpression.Unary("bit_cast", shifted, expectedType, evidence);
                return true;
            }

            var targetIntType = expectedType is TypeConstraint.Integer { Width: var ew } && ew == sliceBytes * 8
                ? expectedType
                : new TypeConstraint.Integer(
                    sliceBytes * 8,
                    expectedType is TypeConstraint.Integer { Signedness: var s } ? s : Signedness.Unsigned,
                    evidence);
            extracted = sliceBytes == srcBytes.Value && byteOffset == 0
                ? (TypeConstraintShape.Same(shifted.Type, targetIntType)
                    ? shifted
                    : new SemanticExpression.Unary("cast", shifted, targetIntType, evidence))
                : new SemanticExpression.Unary("truncate", shifted, targetIntType, evidence);
            return true;
        }

        // 标量浮点上的同宽 0 偏移切片（如 d 寄存器低 32 位 float 或同宽 float subpiece(_, 0)）
        if (source.Type is TypeConstraint.Float { Width: var fw } && byteOffset == 0)
        {
            if (fw == sliceBytes * 8)
            {
                return IsTypeCompatibleOrAdaptable(source, expectedType, evidence, pointerSize, out extracted);
            }
        }

        return false;
    }

    internal static bool TryMaterializeConstantBits(
        ulong bits,
        int byteWidth,
        TypeConstraint expectedType,
        EvidenceSet evidence,
        out SemanticExpression constant)
    {
        constant = default!;
        switch (expectedType)
        {
            case TypeConstraint.Float { Width: 32 } when byteWidth == 4:
                constant = new SemanticExpression.Constant(
                    BitConverter.Int32BitsToSingle(unchecked((int)(uint)bits)),
                    expectedType,
                    evidence);
                return true;

            case TypeConstraint.Float { Width: 64 } when byteWidth == 8:
                constant = new SemanticExpression.Constant(
                    BitConverter.Int64BitsToDouble(unchecked((long)bits)),
                    expectedType,
                    evidence);
                return true;

            case TypeConstraint.Integer { Width: 1 }:
                constant = new SemanticExpression.Constant((bits & 1UL) != 0, expectedType, evidence);
                return true;

            case TypeConstraint.Integer intType when byteWidth is 1 or 2 or 4 or 8:
            {
                object boxed = (byteWidth, intType.Signedness) switch
                {
                    (1, Signedness.Signed) => unchecked((sbyte)(byte)bits),
                    (1, _) => unchecked((byte)bits),
                    (2, Signedness.Signed) => unchecked((short)(ushort)bits),
                    (2, _) => unchecked((ushort)bits),
                    (4, Signedness.Signed) => unchecked((int)(uint)bits),
                    (4, _) => unchecked((uint)bits),
                    (8, Signedness.Unsigned) => bits,
                    _ => unchecked((long)bits)
                };
                constant = new SemanticExpression.Constant(boxed, expectedType, evidence);
                return true;
            }

            case TypeConstraint.ManagedReference when bits == 0:
                constant = new SemanticExpression.Constant(null, expectedType, evidence);
                return true;
        }

        if (expectedType is TypeConstraint.Unknown && byteWidth is 1 or 2 or 4 or 8)
        {
            var defaultInt = new TypeConstraint.Integer(byteWidth * 8, Signedness.Signed, evidence, IsZeroLiteral: bits == 0);
            object boxed = byteWidth <= 4 ? unchecked((int)(uint)bits) : unchecked((long)bits);
            constant = new SemanticExpression.Constant(boxed, defaultInt, evidence);
            return true;
        }

        return false;
    }

    internal static bool IsTypeCompatibleOrAdaptable(
        SemanticExpression expr,
        TypeConstraint expectedType,
        EvidenceSet evidence,
        int pointerSize,
        out SemanticExpression adapted)
    {
        adapted = expr;
        if (expectedType is TypeConstraint.Unknown || TypeConstraintShape.Same(expr.Type, expectedType))
        {
            return true;
        }

        // 若目标是开放泛型误标（如 KeyValuePair<TKey, int> 第 2 通道被临时标为 TKey 或 object），保留精确字段本身！
        if (IsOpenTypeParameterConstraint(expectedType)
            || expectedType is TypeConstraint.ManagedReference { Type: null or { Namespace: "System", Name: "Object" } })
        {
            return true;
        }

        if (expr.Type is TypeConstraint.Integer { Width: var srcIw }
            && expectedType is TypeConstraint.Float { Width: var dstFw }
            && srcIw == dstFw)
        {
            adapted = new SemanticExpression.Unary("bit_cast", expr, expectedType, evidence);
            return true;
        }

        if (expr.Type is TypeConstraint.Float { Width: var srcFw }
            && expectedType is TypeConstraint.Integer { Width: var dstIw }
            && srcFw == dstIw)
        {
            adapted = new SemanticExpression.Unary("bit_cast", expr, expectedType, evidence);
            return true;
        }

        if (expr.Type is TypeConstraint.Integer { Width: var iw1 }
            && expectedType is TypeConstraint.Integer { Width: var iw2 })
        {
            if (iw1 == iw2)
            {
                return true;
            }

            var op = iw1 > iw2
                ? "truncate"
                : expr.Type is TypeConstraint.Integer { Signedness: Signedness.Signed } ? "sign_extend" : "zero_extend";
            adapted = new SemanticExpression.Unary(op, expr, expectedType, evidence);
            return true;
        }

        if (expr.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int32" } }
            && expectedType is TypeConstraint.Integer { Width: >= 32 })
        {
            return true;
        }

        if (expr.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Single" } }
            && expectedType is TypeConstraint.Float { Width: 32 })
        {
            return true;
        }

        if (expr.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Double" } }
            && expectedType is TypeConstraint.Float { Width: 64 })
        {
            return true;
        }

        _ = pointerSize;
        return AccessPathTyping.Fits(expr.Type, expectedType);
    }

    public static int? EstimateByteWidth(
        TypeConstraint? type,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize,
        bool allowOpenRefParamWidth = false) =>
        EstimateByteWidthCore(type, fields, context, pointerSize, allowOpenRefParamWidth, layoutDepth: 0);

    private static int? EstimateByteWidthCore(
        TypeConstraint? type,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize,
        bool allowOpenRefParamWidth,
        int layoutDepth)
    {
        return type switch
        {
            null or TypeConstraint.Unknown or TypeConstraint.Conflict => null,
            TypeConstraint.Integer { Width: > 0 and var bits } => Math.Max(1, (bits + 7) / 8),
            TypeConstraint.Float { Width: > 0 and var bits } => Math.Max(1, (bits + 7) / 8),
            TypeConstraint.Enum { Underlying.Width: > 0 and var bits } => Math.Max(1, (bits + 7) / 8),
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef or TypeConstraint.FunctionPointer => pointerSize,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" or "Byte" or "SByte" } } => 1,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int16" or "UInt16" or "Char" } } => 2,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int32" or "UInt32" or "Single" } } => 4,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int64" or "UInt64" or "Double" } } => 8,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "IntPtr" or "UIntPtr" } } => pointerSize,
            TypeConstraint.ManagedValue { Type: var vt } when allowOpenRefParamWidth
                && ((string.IsNullOrEmpty(vt.Assembly) && string.IsNullOrEmpty(vt.Namespace))
                    || FullySharedGenericAbi.ContainsMarker(vt.Name))
                && fields?.HasValueTypeConstraint(vt) != true => pointerSize,
            TypeConstraint.ManagedValue { Type: var vt } => ResolveManagedValueByteSize(vt, fields, context, pointerSize, layoutDepth),
            _ => null
        };
    }

    private static int? ResolveManagedValueByteSize(
        TypeKey vt,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize,
        int layoutDepth)
    {
        if (fields is null)
        {
            return null;
        }

        if (fields.UnboxedInstanceSize(vt, context) is { } directSize and > 0)
        {
            return directSize;
        }

        if (layoutDepth > 6 || IsPrimitiveSystemValueType(vt) || fields.IsValueType(vt, context) == false)
        {
            return null;
        }

        var spans = ResolveValueTypeFieldSpans(vt, fields, context, pointerSize, layoutDepth + 1);
        if (spans.IsDefaultOrEmpty)
        {
            return null;
        }

        var maxEnd = 0;
        var structAlign = 1;
        foreach (var s in spans)
        {
            maxEnd = Math.Max(maxEnd, s.Offset + s.ByteWidth);
            structAlign = Math.Max(structAlign, EstimateNaturalAlignment(s.Type, fields, context, pointerSize, s.ByteWidth, layoutDepth + 1));
        }

        return maxEnd > 0 ? (maxEnd + structAlign - 1) & ~(structAlign - 1) : null;
    }

    public static bool IsPrimitiveSystemValueType(TypeKey type) =>
        type.Namespace == "System"
        && type.Name is "Boolean" or "Byte" or "SByte" or "Int16" or "UInt16" or "Char"
            or "Int32" or "UInt32" or "Int64" or "UInt64" or "Single" or "Double"
            or "IntPtr" or "UIntPtr" or "Void";

    internal static ulong MaskBits(ulong bits, int byteWidth) =>
        byteWidth >= 8 ? bits : bits & ((1UL << (byteWidth * 8)) - 1UL);
}
