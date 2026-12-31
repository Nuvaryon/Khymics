using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static partial class JointAccessPathSolver
{
    /// <summary>
    /// 原始多块字节分段值类型整拷归并（如 44B <c>RaycastHit</c> 由 <c>ldp q0, q1</c> + <c>ldr x9</c> + <c>ldr w8</c> 从 <c>array[i]</c> 分段拷入 <c>tmp</c>）：
    /// 当目标值类型局部 <c>dstLoc</c> 的全部非填充字节 <c>[0, sizeof(T))</c> 均由同一线性源基址在相同相对偏移处原样拷入时，直接归并为 <c>dstLoc = wholeSrc</c>。
    /// </summary>
    private static (SemanticMethod Method, int Folded) CoalescePiecewiseRawStructCopies(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        IAbiLayoutClassifier? abi,
        int pointerSize)
    {
        var hasMultiStoreBlock = false;
        foreach (var blk in method.Blocks)
        {
            var rawStores = 0;
            foreach (var st in blk.Statements)
            {
                if (st is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } && ++rawStores >= 2)
                {
                    hasMultiStoreBlock = true;
                    break;
                }
            }

            if (hasMultiStoreBlock)
            {
                break;
            }
        }

        if (!hasMultiStoreBlock)
        {
            return (method, 0);
        }

        var context = method.Method.DeclaringType;
        var facts = new AccessPathFacts(method, lookup, pointerSize: pointerSize);
        var evaluator = new AddressEvaluator(facts);
        var resolver = new AccessPathResolver(lookup, context, abi?.AbiDescriptor.Abi ?? method.Abi)
        {
            Definition = facts.SingleDefinition,
            ArrayRankWitnesses = () => facts.ArrayRankWitnesses
        };

        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var blk in method.Blocks)
        {
            var stmts = blk.Statements.ToBuilder();
            var dropSet = new HashSet<int>();
            var changed = false;

            for (var i = 0; i < stmts.Count; i++)
            {
                if (dropSet.Contains(i))
                {
                    continue;
                }

                evaluator.Use = (blk.Id, i);
                if (!TryDecomposeRawChunkStoresToStructLvalue(
                        stmts[i],
                        method,
                        facts.SingleDefinitions,
                        evaluator,
                        resolver,
                        lookup,
                        context,
                        pointerSize,
                        out var dstLvalue,
                        out var structKey,
                        out var firstChunks))
                {
                    continue;
                }

                if (lookup.IsValueType(structKey, context) != true
                    || lookup.UnboxedInstanceSize(structKey, context) is not (> 0 and <= 128 and var structSize))
                {
                    continue;
                }

                var storeStmtIndices = new List<int> { i };
                var allChunks = new List<(int DstRelOffset, int Width, Semantics.LinearAddress SrcStartLinear)>(firstChunks);

                var chunkScanLimit = Math.Min(stmts.Count, i + 32);
                for (var j = i + 1; j < chunkScanLimit; j++)
                {
                    if (dropSet.Contains(j))
                    {
                        continue;
                    }

                    // `i..j-1` 已由下方约束证明仅包含对同一 `dstLvalue` 的兄弟分块写及不触碰源/目标的纯临时局部赋值，按首条分块写点 `(blk.Id, i)` 校验源未被外界改写！
                    evaluator.Use = (blk.Id, i);
                    if (TryDecomposeRawChunkStoresToStructLvalue(
                            stmts[j],
                            method,
                            facts.SingleDefinitions,
                            evaluator,
                            resolver,
                            lookup,
                            context,
                            pointerSize,
                            out var nextDst,
                            out _,
                            out var moreChunks)
                        && SemanticDefinitions.StructurallyEqual(nextDst, dstLvalue))
                    {
                        storeStmtIndices.Add(j);
                        allChunks.AddRange(moreChunks);
                        continue;
                    }

                    // 允许中间夹杂不触碰 dstLvalue 且无调用副作用的纯局部赋值（如分段加载临时量）
                    if (stmts[j] is SemanticStatement.Assign { Target: SemanticExpression.Local midTgt, Value: var midVal }
                        && !SemanticDefinitions.StructurallyEqual(midTgt, dstLvalue)
                        && !SemanticExpressionWalk.All(dstLvalue).Any(n => n is SemanticExpression.Local dl && dl.Id == midTgt.Id)
                        && !SemanticExpressionWalk.All(midVal).Any(n => n is SemanticExpression.Call || SemanticDefinitions.StructurallyEqual(n, dstLvalue)))
                    {
                        continue;
                    }

                    break;
                }

                // 校验所有分块源自同一个线性源起点 `commonSrcStart` 且覆盖 `[0, structSize)` 的全部非填充字节
                var anchorSrc = allChunks[0].SrcStartLinear;
                if (allChunks.Any(c =>
                    c.DstRelOffset < 0
                    || c.DstRelOffset + c.Width > structSize
                    || !SameLinearAddress(c.SrcStartLinear, anchorSrc)))
                {
                    continue;
                }

                var covered = new bool[structSize];
                foreach (var (dOff, w, _) in allChunks)
                {
                    for (var b = 0; b < w; b++)
                    {
                        covered[dOff + b] = true;
                    }
                }

                var complete = true;
                for (var b = 0; b < structSize; b++)
                {
                    if (!covered[b] && !UnifiedMemoryFacts.IsPaddingRange(structKey, b, b + 1, lookup, context, pointerSize))
                    {
                        complete = false;
                        break;
                    }
                }

                if (!complete)
                {
                    continue;
                }

                resolver.Aggregate = true;
                resolver.AccessBytes = structSize;
                resolver.ExactWidth = true;
                if (resolver.Resolve(anchorSrc, dstLvalue.Type, stmts[i].Evidence, out _) is not { } wholeSrc
                    || wholeSrc.Type is not TypeConstraint.ManagedValue { Type: var resolvedVt }
                    || !AccessPathFacts.SameType(resolvedVt, structKey))
                {
                    continue;
                }

                // 在最后一条分块写位置放置整颗赋值（确保所有源加载均已先于它求值），移除前面的分块写以及可选的前置 `dstLoc = default`
                var lastStoreIdx = storeStmtIndices[^1];
                stmts[lastStoreIdx] = new SemanticStatement.Assign(dstLvalue, wholeSrc, stmts[lastStoreIdx].Evidence);
                for (var k = 0; k < storeStmtIndices.Count - 1; k++)
                {
                    dropSet.Add(storeStmtIndices[k]);
                }

                // 若紧邻前面存在无介入读取的 `dstLoc = Default()`，一并消去
                if (dstLvalue is SemanticExpression.Local dstLocOnly)
                {
                    for (var p = i - 1; p >= 0; p--)
                    {
                        if (dropSet.Contains(p))
                        {
                            continue;
                        }

                        if (stmts[p] is SemanticStatement.Assign
                            {
                                Target: SemanticExpression.Local defTgt,
                                Value: SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true }
                            }
                            && defTgt.Id == dstLocOnly.Id)
                        {
                            dropSet.Add(p);
                            break;
                        }

                        if (SemanticExpressionWalk.All(stmts[p]).Any(n => n is SemanticExpression.Local l && l.Id == dstLocOnly.Id))
                        {
                            break;
                        }
                    }
                }

                folded++;
                changed = true;
                i = lastStoreIdx;
            }

            if (changed)
            {
                rewritten[blk.Id] = blk with
                {
                    Statements = [.. stmts.Where((_, idx) => !dropSet.Contains(idx))]
                };
            }
        }

        return folded == 0
            ? (method, 0)
            : (IncrementalJointWorklist.PruneDeadPureLocalsIncremental(SemanticReachability.KeepReachable(method, rewritten)).Method, folded);
    }

    private static bool TryDecomposeRawChunkStoresToStructLvalue(
        SemanticStatement stmt,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        AddressEvaluator evaluator,
        AccessPathResolver resolver,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize,
        out SemanticExpression dstLvalue,
        out TypeKey structKey,
        out List<(int DstRelOffset, int Width, Semantics.LinearAddress SrcStartLinear)> chunks)
    {
        dstLvalue = default!;
        structKey = default;
        chunks = [];

        if (stmt is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments: var args } store
            || UnifiedMemoryFacts.StoreBaseIndex(store) is not { } addrIdx
            || addrIdx is not (1 or 2)
            || args.Length - addrIdx is not (1 or 2))
        {
            return false;
        }

        long dstDisp = 0;
        if (args.Length == addrIdx + 2 && !SymbolicAddressLattice.TryEvaluateConstantInt64(args[addrIdx + 1], singleDefs, out dstDisp))
        {
            return false;
        }

        var rawDst = JointAnalysisState.PeelAddressCasts(args[addrIdx]);
        int dstRelOffset;
        if (rawDst is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var vt } } loc)
        {
            if (dstDisp is < 0 or > 128)
            {
                return false;
            }

            dstLvalue = loc;
            structKey = vt;
            dstRelOffset = (int)dstDisp;
        }
        else if (evaluator.Evaluate(args[addrIdx], dstDisp, out _) is { Base: { } arrBase, Terms.IsDefaultOrEmpty: false } dstLin
            && ManagedArrayType.IsSingleDimensional(arrBase.Type)
            && ManagedArrayType.TryElement(arrBase.Type, out var rawArrElem)
            && ArrayAddressing.RefineValueElement(rawArrElem, lookup, context) is TypeConstraint.ManagedValue { Type: var elemVt } elemType
            && lookup.UnboxedInstanceSize(elemVt, context) is > 0 and <= 128 and var elemSize)
        {
            var vecOff = ManagedArrayType.LayoutFor(pointerSize).VectorOffset;
            var rel = dstLin.Offset - vecOff;
            if (rel < 0 || rel > elemSize)
            {
                return false;
            }

            resolver.Aggregate = true;
            resolver.AccessBytes = elemSize;
            resolver.ExactWidth = true;
            if (resolver.Resolve(dstLin with { Offset = vecOff }, elemType, stmt.Evidence, out _) is not SemanticExpression.ArrayElement arrElemLval)
            {
                return false;
            }

            dstLvalue = arrElemLval;
            structKey = elemVt;
            dstRelOffset = (int)rel;
        }
        else
        {
            return false;
        }

        if (addrIdx == 2 && store.Name == "store.compound")
        {
            var totalW = store.AccessWidth > 0 ? store.AccessWidth : 32;
            var eachW = store.AccessWidth > 0
                ? store.AccessWidth / 2
                : (InferRawLoadChunkWidth(args[0], singleDefs, pointerSize) ?? (totalW / 2));
            if (!TryExtractRawLoadSourceStart(args[0], dstRelOffset, eachW, method, singleDefs, evaluator, lookup, context, pointerSize, out var src0)
                || !TryExtractRawLoadSourceStart(args[1], dstRelOffset + eachW, eachW, method, singleDefs, evaluator, lookup, context, pointerSize, out var src1))
            {
                return false;
            }

            chunks.Add((dstRelOffset, eachW, src0));
            chunks.Add((dstRelOffset + eachW, eachW, src1));
            return true;
        }

        var singleW = store.AccessWidth > 0
            ? store.AccessWidth
            : InferRawLoadChunkWidth(args[0], singleDefs, pointerSize) ?? 0;
        if (singleW <= 0 || !TryExtractRawLoadSourceStart(args[0], dstRelOffset, singleW, method, singleDefs, evaluator, lookup, context, pointerSize, out var srcSingle))
        {
            return false;
        }

        chunks.Add((dstRelOffset, singleW, srcSingle));
        return true;
    }

    private static int? InferRawLoadChunkWidth(
        SemanticExpression valExpr,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        int pointerSize)
    {
        var cur = valExpr is SemanticExpression.Local l && singleDefs.TryGetValue(l.Id, out var d) ? d : valExpr;
        if (cur is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown" } intr)
        {
            if (intr.AccessWidth > 0)
            {
                return intr.AccessWidth;
            }

            if (intr.Name == "load.compound")
            {
                return 16;
            }
        }

        return UnifiedMemoryFacts.Width(cur.Type, pointerSize);
    }

    private static bool TryExtractRawLoadSourceStart(
        SemanticExpression valExpr,
        int dstRelOffset,
        int expectedWidth,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        AddressEvaluator evaluator,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize,
        out Semantics.LinearAddress srcStart)
    {
        srcStart = default!;
        var cur = valExpr;
        while (cur is SemanticExpression.Unary { Operator: "cast" or "bit_cast" or "zero_extend" or "sign_extend", Operand: var inner })
        {
            cur = inner;
        }

        if (cur is SemanticExpression.Local loc && singleDefs.TryGetValue(loc.Id, out var def))
        {
            if (!IsMemorySourceUnmodifiedAtUse(loc.Id, def, evaluator.Use, method))
            {
                return false;
            }

            cur = def;
            while (cur is SemanticExpression.Unary { Operator: "cast" or "bit_cast" or "zero_extend" or "sign_extend", Operand: var inner2 })
            {
                cur = inner2;
            }
        }

        // 支持已被前序趟投影成值类型字段/内联属性的块操作数（如 `rayHitData.point`、`array[i].m_UV`、`array[i].m_Collider`）
        if (cur is not SemanticExpression.RuntimeIntrinsic)
        {
            long fieldRelOff = 0;
            var fieldCur = cur;
            var peeledAnyField = false;
            while (true)
            {
                FieldKey? fKey = null;
                SemanticExpression? fRecv = null;
                if (fieldCur is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } r, Key: var k })
                {
                    fKey = k;
                    fRecv = r;
                }
                else if (fieldCur is SemanticExpression.Call { Receiver: { } cr, Arguments.IsEmpty: true, InlinedField: { } ik })
                {
                    var unwrappedCr = cr is SemanticExpression.AddressOf { Target: var ao } ? ao : cr;
                    if (unwrappedCr.Type is TypeConstraint.ManagedValue)
                    {
                        fKey = ik;
                        fRecv = unwrappedCr;
                    }
                }

                if (fKey is not { } fk || fRecv is not { Type: TypeConstraint.ManagedValue { Type: var ownerVt } }
                    || lookup.ValueTypeInstanceFields(ownerVt, context) is not { } vtFields)
                {
                    break;
                }

                var matchedField = vtFields.FirstOrDefault(f => string.Equals(f.Key.Name, fk.Name, StringComparison.Ordinal));
                if (matchedField.Key.Name is null)
                {
                    break;
                }

                fieldRelOff += matchedField.Offset;
                fieldCur = fRecv;
                peeledAnyField = true;
            }

            if (peeledAnyField && TryEvaluateStructLvalueLinearAddress(fieldCur, fieldRelOff, evaluator, lookup, context, pointerSize, out var fieldLin))
            {
                srcStart = fieldLin with { Offset = fieldLin.Offset - dstRelOffset };
                return true;
            }
        }

        if (cur is not SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown", Arguments: var lArgs } load
            || lArgs.Length is not (1 or 2)
            || FrameByteIntervals.IsVolatileOrAcquireLoad(load))
        {
            return false;
        }

        long loadDisp = 0;
        if (lArgs.Length == 2 && !SymbolicAddressLattice.TryEvaluateConstantInt64(lArgs[1], singleDefs, out loadDisp))
        {
            return false;
        }

        var lin = evaluator.Evaluate(lArgs[0], loadDisp, out _);
        if (lin is null)
        {
            return false;
        }

        _ = expectedWidth;
        srcStart = lin with { Offset = lin.Offset - dstRelOffset };
        return true;
    }

    private static bool TryEvaluateStructLvalueLinearAddress(
        SemanticExpression structExpr,
        long extraOffset,
        AddressEvaluator evaluator,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int ptrSize,
        out Semantics.LinearAddress linear)
    {
        linear = default!;
        if (structExpr is SemanticExpression.Local or SemanticExpression.Parameter)
        {
            if (evaluator.Evaluate(structExpr, extraOffset, out _) is { } directLin)
            {
                linear = directLin;
                return true;
            }
        }

        if (structExpr is SemanticExpression.ArrayElement
            {
                Array: var arr,
                Index: var idx,
                Second: null,
                ExtraIndices.IsDefaultOrEmpty: true,
                Type: TypeConstraint.ManagedValue { Type: var elemVt }
            }
            && ManagedArrayType.IsSingleDimensional(arr.Type)
            && lookup.UnboxedInstanceSize(elemVt, context) is > 0 and var stride)
        {
            var vecOff = ManagedArrayType.LayoutFor(ptrSize).VectorOffset;
            var i64 = new TypeConstraint.Integer(ptrSize * 8, Signedness.Signed, structExpr.Evidence);
            var extIdx = idx.Type is TypeConstraint.Integer { Width: var w } && w == ptrSize * 8
                ? idx
                : new SemanticExpression.Unary("sign_extend", idx, i64, structExpr.Evidence);
            var scaled = new SemanticExpression.Binary("*", extIdx, new SemanticExpression.Constant((long)stride, i64, structExpr.Evidence), i64, structExpr.Evidence);
            var addrExpr = new SemanticExpression.Binary("+", arr, scaled, i64, structExpr.Evidence);
            if (evaluator.Evaluate(addrExpr, vecOff + extraOffset, out _) is { } arrLin)
            {
                linear = arrLin;
                return true;
            }
        }

        return false;
    }

    private static bool SameLinearAddress(Semantics.LinearAddress a, Semantics.LinearAddress b)
    {
        if (a.Offset != b.Offset)
        {
            return false;
        }

        if ((a.Base is null) != (b.Base is null))
        {
            return false;
        }

        if (a.Base is not null && !SemanticDefinitions.StructurallyEqual(a.Base, b.Base!))
        {
            return false;
        }

        var aLen = a.Terms.IsDefault ? 0 : a.Terms.Length;
        var bLen = b.Terms.IsDefault ? 0 : b.Terms.Length;
        if (aLen != bLen)
        {
            return false;
        }

        for (var i = 0; i < aLen; i++)
        {
            if (a.Terms[i].Scale != b.Terms[i].Scale
                || !SemanticDefinitions.StructurallyEqual(a.Terms[i].Index, b.Terms[i].Index))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 宽写按叶精确切分（字节守恒）：
    /// <list type="number">
    /// <item>标量一维数组宽向量存储（如 16B <c>str q0</c> 写入 <c>int[]</c> 连续 4 个元素，<c>AVectorStoreIntoAnIntArrayWritesEveryElementItCovers</c>）；</item>
    /// <item>结构体或堆对象上跨多个相邻字段（跳过已证明为空的对齐填充字节）的宽写切分。</item>
    /// </list>
    /// </summary>
    private static bool TrySliceWideStoreIntoLeafAssignments(
        Semantics.LinearAddress baseLinear,
        SemanticExpression wideValue,
        int storeWidth,
        AddressEvaluator evaluator,
        AccessPathResolver resolver,
        IInstanceFieldLookup lookup,
        IConstantMemoryReader? constants,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        TypeKey context,
        int pointerSize,
        EvidenceSet evidence,
        out ImmutableArray<SemanticStatement> assignments,
        List<(long Start, long End)>? killedAfter = null,
        JointAnalysisState? state = null,
        IStaticFieldLookup? staticLookup = null)
    {
        assignments = default;
        var rawConstBytes = TryExtractConstantVectorBytes(wideValue, storeWidth, constants, singleDefs);

        // 情形 1：标量数组连续多元素宽写（如 16B 写 int[4] / float[4] / short[8]）
        if (baseLinear.Base is { } arrBase
            && ManagedArrayType.IsSingleDimensional(arrBase.Type)
            && ManagedArrayType.TryElement(arrBase.Type, out var elemConstraint)
            && UnifiedMemoryFacts.Width(elemConstraint, pointerSize) is (1 or 2 or 4 or 8) and var elemBytes
            && storeWidth > elemBytes
            && storeWidth % elemBytes == 0)
        {
            var elemCount = storeWidth / elemBytes;
            var outBuilder = ImmutableArray.CreateBuilder<SemanticStatement>(elemCount);
            var validArraySlice = true;

            for (var k = 0; k < elemCount; k++)
            {
                resolver.Aggregate = false;
                resolver.AccessBytes = elemBytes;
                resolver.ExactWidth = true;
                var elemAddr = baseLinear with { Offset = unchecked(baseLinear.Offset + (long)k * elemBytes) };
                if (resolver.Resolve(elemAddr, elemConstraint, evidence, out _) is not SemanticExpression.ArrayElement elemTarget)
                {
                    validArraySlice = false;
                    break;
                }

                if (!TryExtractTypedByteSliceFromWideValue(wideValue, rawConstBytes, k * elemBytes, elemBytes, elemTarget.Type, evaluator, resolver, lookup, singleDefs, context, pointerSize, evidence, out var laneVal, state, staticLookup))
                {
                    validArraySlice = false;
                    break;
                }

                outBuilder.Add(new SemanticStatement.Assign(elemTarget, laneVal, evidence));
            }

            if (validArraySlice && outBuilder.Count == elemCount)
            {
                assignments = outBuilder.MoveToImmutable();
                return true;
            }
        }

        // 情形 2：对象、值类型或值类型数组元素上覆盖多个相邻叶字段的宽写（严守字节守恒：区间内每个存活字段都必须被完整覆盖，填充字节与被同块后继写完全杀死的尾/首死字节精确忽略）
        if (baseLinear.Base is not null && storeWidth <= 64)
        {
            var leafAssigns = ImmutableArray.CreateBuilder<SemanticStatement>();
            var sawDeadOrPadding = false;
            var cursor = 0;
            while (cursor < storeWidth)
            {
                var absOff = unchecked(baseLinear.Offset + cursor);
                var probeAddr = baseLinear with { Offset = absOff };
                SemanticExpression? matchedField = null;
                var matchedWidth = 0;

                foreach (var candWidth in (ReadOnlySpan<int>)[8, 4, 2, 1])
                {
                    if (cursor + candWidth > storeWidth)
                    {
                        continue;
                    }

                    resolver.Aggregate = false;
                    resolver.AccessBytes = candWidth;
                    resolver.ExactWidth = true;
                    if (resolver.Resolve(probeAddr, new TypeConstraint.Unknown(evidence), evidence, out _) is { } resolvedLeaf
                        && !AccessPathResolver.IsReadOnlyRuntimeMember(resolvedLeaf)
                        && UnifiedMemoryFacts.FieldByteWidth(resolvedLeaf.Type, lookup, context, pointerSize) == candWidth)
                    {
                        matchedField = resolvedLeaf;
                        matchedWidth = candWidth;
                        break;
                    }
                }

                if (matchedField is not null)
                {
                    if (IsRangeFullyKilled(absOff, matchedWidth, killedAfter))
                    {
                        sawDeadOrPadding = true;
                        cursor += matchedWidth;
                        continue;
                    }

                    if (!TryExtractTypedByteSliceFromWideValue(wideValue, rawConstBytes, cursor, matchedWidth, matchedField.Type, evaluator, resolver, lookup, singleDefs, context, pointerSize, evidence, out var fieldSlice, state, staticLookup))
                    {
                        return false;
                    }

                    leafAssigns.Add(new SemanticStatement.Assign(matchedField, fieldSlice, evidence));
                    cursor += matchedWidth;
                    continue;
                }

                // 若当前字节处于已证明的对齐填充空洞中，或被同块紧随其后的无介入写完全覆盖杀死（如 RC-G32-8 `[32, 33)` 被 `[32, 40) = null` 杀死），跳过该死字节！
                if (IsProvenAlignmentPaddingRange(probeAddr, 1, lookup, context, pointerSize)
                    || IsRangeFullyKilled(absOff, 1, killedAfter))
                {
                    sawDeadOrPadding = true;
                    cursor++;
                    continue;
                }

                return false;
            }

            if (leafAssigns.Count > 0 || sawDeadOrPadding)
            {
                assignments = leafAssigns.ToImmutable();
                return true;
            }
        }

        return false;
    }

    private static byte[]? TryExtractConstantVectorBytes(
        SemanticExpression value,
        int storeWidth,
        IConstantMemoryReader? constants,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        int depth = 0)
    {
        if (depth > 6)
        {
            return null;
        }

        if (value is SemanticExpression.Local loc && singleDefs.TryGetValue(loc.Id, out var def))
        {
            return TryExtractConstantVectorBytes(def, storeWidth, constants, singleDefs, depth + 1);
        }

        // 来自 `.rodata` 的 16B / 8B 常量池向量加载：`load.compound(constVa, constOff)` / `load.unknown(constVa, constOff)`
        if (constants is not null
            && value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound" or "load.unknown",
                Arguments: var lArgs
            }
            && lArgs.Length is 1 or 2)
        {
            long off = 0;
            if ((lArgs.Length == 1 || SymbolicAddressLattice.TryEvaluateConstantInt64(lArgs[1], singleDefs, out off))
                && SymbolicAddressLattice.TryEvaluateConstantInt64(lArgs[0], singleDefs, out var baseVa))
            {
                var va = unchecked((ulong)(baseVa + off));
                if (va >= 0x1000 && constants.TryRead(va, storeWidth, out var data) && data.Length >= storeWidth)
                {
                    return data;
                }
            }
        }

        return null;
    }

    private static bool TryExtractTypedByteSliceFromWideValue(
        SemanticExpression wideValue,
        byte[]? rawConstBytes,
        int byteOffset,
        int byteWidth,
        TypeConstraint targetType,
        AddressEvaluator? evaluator,
        AccessPathResolver? resolver,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        TypeKey context,
        int pointerSize,
        EvidenceSet evidence,
        out SemanticExpression extracted,
        JointAnalysisState? state = null,
        IStaticFieldLookup? staticLookup = null)
    {
        extracted = default!;

        // 1) `.rodata` 原始常量字节数组直接按小端解码为目标精确标量常量（如 `1` 而非 `(int)1L`！）
        if (rawConstBytes is not null && byteOffset >= 0 && byteOffset + byteWidth <= rawConstBytes.Length)
        {
            ulong rawBits = 0;
            for (var b = 0; b < byteWidth; b++)
            {
                rawBits |= (ulong)rawConstBytes[byteOffset + b] << (b * 8);
            }

            if (rawBits == 0 && targetType is TypeConstraint.ManagedReference)
            {
                extracted = new SemanticExpression.Constant(null, targetType, evidence);
                return true;
            }

            if (BitSliceAlgebra.TryMaterializeConstantBits(rawBits, byteWidth, targetType, evidence, out var constSlice))
            {
                extracted = CoerceStoredValueForTarget(constSlice, targetType, lookup, context, pointerSize, evidence, singleDefs);
                return true;
            }
        }

        // 2) 全零/默认宽值（含 +0.0 / +0.0f 位全零浮点常量）
        if (UnifiedMemoryFacts.IsZeroOrDefaultExpression(wideValue)
            || (wideValue is SemanticExpression.Constant { Value: double dv } && BitConverter.DoubleToInt64Bits(dv) == 0L)
            || (wideValue is SemanticExpression.Constant { Value: float fv } && BitConverter.SingleToInt32Bits(fv) == 0))
        {
            extracted = UnifiedMemoryFacts.BuildZeroOrDefaultForType(targetType, lookup, context, evidence);
            return true;
        }

        // 2b) `ssa.select` / `cselect` 逐叶分配切片（`AWordChosenBetweenTwoValuesIsChosenLeafByLeaf`）
        var peekSelect = wideValue is SemanticExpression.Local selLoc
            && singleDefs.TryGetValue(selLoc.Id, out var selDef)
            && IsMemorySourceUnmodifiedAtUse(selLoc.Id, selDef, evaluator?.Use, state?.Method)
            ? selDef
            : wideValue;
        if (peekSelect is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select" or "cselect",
                Arguments: [var selCond, var selTrue, var selFalse]
            } selectIntr
            && !EvaluationEffects.AnyObservable(selCond)
            && TryExtractTypedByteSliceFromWideValue(selTrue, null, byteOffset, byteWidth, targetType, evaluator, resolver, lookup, singleDefs, context, pointerSize, evidence, out var trueSlice, state, staticLookup)
            && TryExtractTypedByteSliceFromWideValue(selFalse, null, byteOffset, byteWidth, targetType, evaluator, resolver, lookup, singleDefs, context, pointerSize, evidence, out var falseSlice, state, staticLookup))
        {
            extracted = new SemanticExpression.RuntimeIntrinsic(selectIntr.Name, [selCond, trueSlice, falseSlice], targetType, evidence);
            return true;
        }

        // 3) `insert.compound_part` / `arm64.lane_splat` 链抽取
        if (TryExtractFromCompoundInsertOrSplat(wideValue, byteOffset, byteWidth, targetType, evaluator, resolver, lookup, singleDefs, context, pointerSize, evidence, out var fromInsert, state, staticLookup))
        {
            extracted = CoerceStoredValueForTarget(fromInsert, targetType, lookup, context, pointerSize, evidence, singleDefs);
            return true;
        }

        // 4) `BitSliceAlgebra` 通用代数位切片提取
        var algDefs = wideValue is SemanticExpression.Local algLoc
            && singleDefs.TryGetValue(algLoc.Id, out var algDef)
            && !IsMemorySourceUnmodifiedAtUse(algLoc.Id, algDef, evaluator?.Use, state?.Method)
            ? System.Collections.Immutable.ImmutableDictionary<int, SemanticExpression>.Empty
            : singleDefs;
        if (BitSliceAlgebra.TryExtractExpressionSlice(wideValue, byteOffset, byteWidth, targetType, evidence, algDefs, lookup, context, pointerSize, out var algSlice))
        {
            extracted = CoerceStoredValueForTarget(algSlice, targetType, lookup, context, pointerSize, evidence, singleDefs);
            return true;
        }

        // 5) 内存到内存宽加载同态叶切片（严格验证从单定义快照点到使用点之间无任何内存写/调用覆盖，根治跨调用/跨写重读漏洞！）
        var derefWide = wideValue is SemanticExpression.Local wLoc
            && singleDefs.TryGetValue(wLoc.Id, out var wDef)
            && IsMemorySourceUnmodifiedAtUse(wLoc.Id, wDef, evaluator?.Use, state?.Method)
            ? wDef
            : wideValue;
        if (byteOffset > 0
            && derefWide is SemanticExpression.Field { IsStatic: false, Receiver: { } fldRecv, Key: var fldKey } baseFld
            && UnifiedMemoryFacts.FieldByteWidth(baseFld.Type, lookup, context, pointerSize) is > 0 and var baseFldW
            && byteOffset >= baseFldW)
        {
            if (fldRecv.Type is TypeConstraint.ManagedValue { Type: var structOwner }
                && lookup.ValueTypeInstanceFields(structOwner, context) is { Length: > 0 } vtFields)
            {
                long? baseValOff = null;
                foreach (var vf in vtFields)
                {
                    if (vf.Key == fldKey || string.Equals(vf.Key.Name, fldKey.Name, StringComparison.Ordinal))
                    {
                        baseValOff = vf.Offset;
                        break;
                    }
                }

                if (baseValOff is { } bvo)
                {
                    var targetRelOff = bvo + byteOffset;
                    if (resolver is not null)
                    {
                        resolver.Aggregate = false;
                        resolver.AccessBytes = byteWidth;
                        resolver.ExactWidth = true;
                        if (resolver.ResolveValueField(fldRecv, structOwner, targetRelOff, targetType, evidence) is { } adjVtLeaf
                            && UnifiedMemoryFacts.FieldByteWidth(adjVtLeaf.Type, lookup, context, pointerSize) == byteWidth)
                        {
                            extracted = CoerceStoredValueForTarget(adjVtLeaf, targetType, lookup, context, pointerSize, evidence, singleDefs);
                            return true;
                        }
                    }

                    foreach (var vf in vtFields)
                    {
                        if (vf.Offset == targetRelOff
                            && UnifiedMemoryFacts.FieldByteWidth(vf.Type, lookup, context, pointerSize) == byteWidth)
                        {
                            var adjVtExpr = new SemanticExpression.Field(vf.Key, fldRecv, false, vf.Type, evidence);
                            extracted = CoerceStoredValueForTarget(adjVtExpr, targetType, lookup, context, pointerSize, evidence, singleDefs);
                            return true;
                        }
                    }
                }
            }

            var ownerType = fldRecv.Type switch
            {
                TypeConstraint.ManagedValue { Type: var v } => (TypeKey?)v,
                TypeConstraint.ManagedReference { Type: { } r } => r,
                _ => fldKey.DeclaringType
            };
            if (ownerType is { Name.Length: > 0 } fldOwner
                && (lookup.InstanceFieldOffset(fldOwner, fldKey, context) ?? lookup.InstanceFieldOffset(fldKey)) is { } baseFldOff
                && lookup.FindInstanceField(fldOwner, baseFldOff + byteOffset, context) is { } adjInstFld
                && UnifiedMemoryFacts.FieldByteWidth(adjInstFld.Type, lookup, context, pointerSize) == byteWidth)
            {
                var adjExpr = new SemanticExpression.Field(adjInstFld.Key, fldRecv, false, adjInstFld.Type, evidence);
                extracted = CoerceStoredValueForTarget(adjExpr, targetType, lookup, context, pointerSize, evidence, singleDefs);
                return true;
            }
        }

        if (evaluator is not null
            && resolver is not null
            && derefWide is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound" or "load.unknown",
                Arguments: var wlArgs
            } wideLoad
            && wlArgs.Length is 1 or 2
            && !FrameByteIntervals.IsVolatileOrAcquireLoad(wideLoad))
        {
            var wideLoadBytes = wideLoad.AccessWidth > 0
                ? wideLoad.AccessWidth
                : (wideLoad.Name == "load.compound" ? 16 : UnifiedMemoryFacts.FieldByteWidth(wideLoad.Type, lookup, context, pointerSize) ?? 0);
            long wlDisp = 0;
            if (wideLoad.Name == "load.unknown"
                && wideLoad.AccessWidth is (1 or 2 or 4) and var narrowLoadAccessW)
            {
                var zeroStart = Math.Max(narrowLoadAccessW, UnifiedMemoryFacts.Width(wideLoad.Type, pointerSize) ?? narrowLoadAccessW);
                if (byteOffset >= zeroStart)
                {
                    extracted = UnifiedMemoryFacts.BuildZeroOrDefaultForType(targetType, lookup, context, evidence);
                    return true;
                }
            }

                if (byteOffset >= 0
                    && byteOffset + byteWidth <= wideLoadBytes
                    && (wlArgs.Length == 1 || SymbolicAddressLattice.TryEvaluateConstantInt64(wlArgs[1], singleDefs, out wlDisp)))
                {
                    if (state is not null
                        && staticLookup is not null
                        && SymbolicAddressLattice.TryEvaluate(wlArgs[0], state, out var wlSym)
                        && wlSym.IsConstantOffsetFromRoot
                        && wlSym.Root is { Kind: SymRootKind.StaticFields, Type: { } wlStaticOwner }
                        && TryResolveStaticFieldAtOffset(wlStaticOwner, wlSym.Displacement + wlDisp + byteOffset, byteWidth, targetType, lookup, staticLookup, resolver, context, pointerSize, evidence, out var staticLeaf))
                    {
                        extracted = CoerceStoredValueForTarget(staticLeaf, targetType, lookup, context, pointerSize, evidence, singleDefs);
                        return true;
                    }

                    var srcEvalBase = wlArgs[0] is (SemanticExpression.Parameter or SemanticExpression.Local) and { Type: TypeConstraint.ManagedByRef { Type: { } brSrcVt } } brArg
                        ? (brArg is SemanticExpression.Parameter bp
                            ? bp with { Type = new TypeConstraint.ManagedValue(brSrcVt, bp.Evidence) }
                            : ((SemanticExpression.Local)brArg) with { Type = new TypeConstraint.ManagedValue(brSrcVt, brArg.Evidence) })
                        : wlArgs[0];
                    var srcSliceLin = evaluator.Evaluate(srcEvalBase, wlDisp + byteOffset, out _);
                    if (srcSliceLin is null && state is not null)
                    {
                        TryBuildLinearAddressFromSymAddr(srcEvalBase, wlDisp + byteOffset, evaluator.Use, state, out srcSliceLin);
                    }

                    if (srcSliceLin is not null)
                    {
                        resolver.Aggregate = false;
                        resolver.AccessBytes = byteWidth;
                        resolver.ExactWidth = true;
                        if (resolver.Resolve(srcSliceLin, targetType, evidence, out _) is { } srcLeaf)
                        {
                            extracted = CoerceStoredValueForTarget(srcLeaf, targetType, lookup, context, pointerSize, evidence, singleDefs);
                            return true;
                        }
                    }

                    // 规范栈帧上的 16B `load.compound(sp, off)` 按叶下推为窄标量 `load.unknown(sp, off + byteOffset)`（如 MonoScriptData 32B 双 `stp q0, q1` 栈暂存拷入结构体）
                    if (wideLoad.Name == "load.compound"
                        && byteWidth is 1 or 2 or 4 or 8
                        && byteWidth < wideLoadBytes
                        && UnifiedMemoryFacts.FrameOffset(wlArgs[0], singleDefs, 0, pointerSize) is not null
                        && IsSafeFrameWideLoadSubSlice(wideValue, wideLoad, evaluator.Use, state?.Method))
                    {
                        var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, evidence);
                        extracted = new SemanticExpression.RuntimeIntrinsic(
                            "load.unknown",
                            [wlArgs[0], new SemanticExpression.Constant(wlDisp + byteOffset, i64, evidence)],
                            targetType,
                            evidence)
                        {
                            AccessWidth = byteWidth
                        };
                        return true;
                    }
                }
            }

            return false;
        }

    private static bool IsSafeFrameWideLoadSubSlice(
        SemanticExpression wideValue,
        SemanticExpression.RuntimeIntrinsic wideLoad,
        (int Block, int Index)? useSite,
        SemanticMethod? method)
    {
        if (ReferenceEquals(wideValue, wideLoad))
        {
            return true;
        }

        if (wideValue is not SemanticExpression.Local wLoc
            || useSite is not (var blkId, var useIdx)
            || method is null)
        {
            return false;
        }

        if (!GetMethodStabilityCache(method).BlocksById.TryGetValue(blkId, out var blk) || useIdx <= 0 || useIdx > blk.Statements.Length)
        {
            return false;
        }

        for (var i = useIdx - 1; i >= 0; i--)
        {
            var st = blk.Statements[i];
            if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tgt } && tgt.Id == wLoc.Id)
            {
                return true;
            }

            if (st is SemanticStatement.StoreIntrinsic or SemanticStatement.MemoryFence
                || SemanticExpressionWalk.All(st).Any(n => n is SemanticExpression.Call || (n is SemanticExpression.RuntimeIntrinsic ri && ri.Name.StartsWith("call.", StringComparison.Ordinal))))
            {
                return false;
            }
        }

        return false;
    }
}
