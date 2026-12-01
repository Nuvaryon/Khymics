using System.Collections.Immutable;
using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>
/// 字节精确栈帧与动态 Alloca 联立前递器（Phase 2C）：
/// <list type="number">
/// <item><b>链式 DynamicAlloca 提升</b>：将 FGS 开放泛型局部的 <c>alloca_i = base - align16(sizeof(T))</c>
/// 连同 <c>memset/InitBlockUnaligned</c>、<c>memcpy/CopyBlockUnaligned</c>、<c>load.unknown</c>、<c>store.unknown</c>
/// 整体提升为强类型托管局部 <c>T</c>（彻底消除 <c>__f__AnonymousType0.ToString()</c> 等 9 层链式 alloca 与 <c>unsafe</c> 残留）。</item>
/// <item><b>FGS 指针实参槽提升</b>：当已闭合签名的调用/构造在非指针值类型/基元形参位置收到固定栈帧地址
/// <c>StaticFrame(off)</c>（或被错误强转为 <c>(StaticFrame(off) != 0)</c>）时，按字节区间将全部支配/分支写入该槽的
/// <c>store.unknown(val, sp, off)</c> 提升为强类型局部并在调用点传值（同时根治 <c>store.unknown</c> 残留与
/// <c>MathShotSimulation</c> 静默错码 <c>(num + 220) != 0</c>）。</item>
/// <item><b>固定栈帧结构体子字段读回</b>：当 <c>StaticFrame</c> 上已落有值类型（如 <c>Nullable&lt;T&gt;</c>），
/// 对其内部偏移的 <c>load.unknown(frame, disp)</c> 按精确字节区间映射到对应子字段。</item>
/// </list>
/// </summary>
public static class ByteExactFrameAndAllocaForwarder
{
    public static (SemanticMethod Method, int Folded) Apply(JointAnalysisState state)
    {
        ArgumentNullException.ThrowIfNull(state);
        var current = state.Method;
        var totalFolded = 0;

        // 1. 链式 DynamicAlloca 提升（FGS 开放泛型局部缓冲）
        if (state.AllocasBySite.Count > 0)
        {
            var (afterAlloca, allocaFolded) = PromoteDynamicAllocas(state);
            if (allocaFolded > 0)
            {
                current = afterAlloca;
                totalFolded += allocaFolded;
                state = JointAnalysisState.Build(current, state.Fields, state.Abi, state.MemorySsa);
            }
        }

        // 2. FGS 固定栈帧按指针传递值实参槽提升（跨多分支安全提升为具名类型局部）
        var (afterFgsPtrArgs, fgsArgFolded) = PromoteFramePointerArguments(state);
        if (fgsArgFolded > 0)
        {
            current = afterFgsPtrArgs;
            totalFolded += fgsArgFolded;
            state = JointAnalysisState.Build(current, state.Fields, state.Abi, state.MemorySsa);
        }

        // 3. 固定栈帧同结构体子字段偏移读回（如 Nullable<int> 已落 HasValue，后续读 offset+4 的 Value）
        var (afterSubFields, subFieldFolded) = FoldFrameStructSubFieldReads(state);
        if (subFieldFolded > 0)
        {
            current = afterSubFields;
            totalFolded += subFieldFolded;
            state = JointAnalysisState.Build(current, state.Fields, state.Abi, state.MemorySsa);
        }

        // 4. 值类型 FGS 剥除对象头读回：`load.unknown(ptr.add(-ObjectHeaderSize, valueType.field))` -> `valueType.field`
        //    （消除 Nullable<T>.get_HasValue 等特化后残留导致的 SpecWithdrawn）。
        var (afterUnboxHeader, unboxHeaderFolded) = FoldValueTypeHeaderAdjustedFieldLoads(state);
        if (unboxHeaderFolded > 0)
        {
            current = afterUnboxHeader;
            totalFolded += unboxHeaderFolded;
        }

        return (current, totalFolded);
    }

    private static (SemanticMethod Method, int Folded) FoldValueTypeHeaderAdjustedFieldLoads(JointAnalysisState state)
    {
        if (state.Fields is not IStaticFieldLookup { ObjectHeaderSize: > 0 and var header } || state.Fields is not { } fields)
        {
            return (state.Method, 0);
        }

        var method = state.Method;
        var context = method.Method.DeclaringType;
        var folded = 0;
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;

            foreach (var stmt in block.Statements)
            {
                var before = folded;
                var next = SemanticExpressionRewrite.Statement(stmt, expr =>
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadUnknown, Arguments: [var addr] } load
                        && TryUnwrapNegHeaderValueField(addr, header, state.SingleDefinitions, fields, context, out var fieldExpr))
                    {
                        folded++;
                        return fieldExpr with { Evidence = load.Evidence };
                    }

                    return expr;
                });

                if (folded != before || !ReferenceEquals(next, stmt))
                {
                    changed = true;
                }

                statements.Add(next);
            }

            if (changed)
            {
                rewrittenBlocks[block.Id] = block with { Statements = statements.MoveToImmutable() };
            }
        }

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewrittenBlocks), folded);
    }

    private static bool TryUnwrapNegHeaderValueField(
        SemanticExpression address,
        long header,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        IInstanceFieldLookup fields,
        TypeKey context,
        out SemanticExpression.Field fieldExpr)
    {
        fieldExpr = null!;
        var current = JointAnalysisState.PeelAddressCasts(address);
        if (current is SemanticExpression.Local loc && singleDefs.TryGetValue(loc.Id, out var def))
        {
            current = JointAnalysisState.PeelAddressCasts(def);
        }

        SemanticExpression? candidate = null;
        if (current is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.PtrAdd, Arguments: [var a, var b] })
        {
            if (SemanticConstants.TryInt64(a, out var av) && av == -header)
            {
                candidate = b;
            }
            else if (SemanticConstants.TryInt64(b, out var bv) && bv == -header)
            {
                candidate = a;
            }
        }
        else if (current is SemanticExpression.Binary { Operator: "+", Left: var l, Right: var r })
        {
            if (SemanticConstants.TryInt64(l, out var lv) && lv == -header)
            {
                candidate = r;
            }
            else if (SemanticConstants.TryInt64(r, out var rv) && rv == -header)
            {
                candidate = l;
            }
        }
        else if (current is SemanticExpression.Binary { Operator: "-", Left: var subL, Right: var subR }
            && SemanticConstants.TryInt64(subR, out var subVal)
            && subVal == header)
        {
            candidate = subL;
        }

        if (candidate is null)
        {
            return false;
        }

        candidate = JointAnalysisState.PeelAddressCasts(candidate);
        if (candidate is SemanticExpression.Field { IsStatic: false } field
            && fields.IsValueType(field.Key.DeclaringType, context) == true)
        {
            fieldExpr = field;
            return true;
        }

        return false;
    }

    private static (SemanticMethod Method, int Folded) PromoteDynamicAllocas(JointAnalysisState state)
    {
        var method = state.Method;
        var eligible = new HashSet<int>(state.AllocasBySite.Keys);
        var allocaByLocalId = state.AllocasByLocal;

        // 保守逃逸检查：凡是作为未知调用实参（非 memcpy/memset/InitBlock/CopyBlock）或带非零未知偏移使用的 alloca 不提升。
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (IsBlockZero(stmt, state, out var zeroDestSite, out _))
                {
                    // 合法清零
                    _ = zeroDestSite;
                    continue;
                }

                if (IsBlockCopy(stmt, state, out _, out _, out _))
                {
                    // 合法拷贝
                    continue;
                }

                // 跳过 alloca 自身的定义语句（`a_i = base - alignedSize`）
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local defTarget }
                    && allocaByLocalId.ContainsKey(defTarget.Id))
                {
                    continue;
                }

                // 跳过直接对 alloca 的零偏移 store.unknown(v, alloca)
                if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
                    && TryExtractLoadOrStoreAddress(store.Arguments, isStore: true, state, out var storeAddr)
                    && storeAddr.IsAlloca
                    && storeAddr.Offset == 0)
                {
                    // 只检查被写入的值表达式本身有没有非法逃逸 alloca
                    CheckIllegalAllocaUses(store.Arguments[0], state, eligible);
                    continue;
                }

                foreach (var root in SemanticExpressionWalk.Roots(stmt))
                {
                    CheckIllegalAllocaUses(root, state, eligible);
                }
            }
        }

        if (eligible.Count == 0)
        {
            return (method, 0);
        }

        var nextLocalId = NextFreshLocalId(method);
        var promotedLocals = new Dictionary<int, SemanticExpression.Local>();
        foreach (var siteId in eligible.OrderBy(id => id))
        {
            var site = state.AllocasBySite[siteId];
            var typeConstraint = BuildTypeConstraint(site.ElementType, state.Fields, method.Method.DeclaringType, EvidenceSet.Empty);
            promotedLocals[siteId] = new SemanticExpression.Local(
                nextLocalId++,
                $"allocaVal{siteId}",
                typeConstraint,
                EvidenceSet.Empty);
        }

        var folded = 0;
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;

            foreach (var stmt in block.Statements)
            {
                // 1. InitBlockUnaligned / memset(alloca, 0, sizeof(T)) -> allocaLocal = default(T)
                if (IsBlockZero(stmt, state, out var zeroSiteId, out var zeroElemType)
                    && promotedLocals.TryGetValue(zeroSiteId, out var zeroLocal))
                {
                    var defaultExpr = new SemanticExpression.RuntimeIntrinsic(
                        "Default",
                        [],
                        zeroLocal.Type,
                        stmt.Evidence);
                    builder.Add(new SemanticStatement.Assign(zeroLocal, defaultExpr, stmt.Evidence));
                    folded++;
                    changed = true;
                    continue;
                }

                // 2. CopyBlockUnaligned / memcpy(allocaDest, src, sizeof(T)) -> allocaDestLocal = srcVal
                if (IsBlockCopy(stmt, state, out var destSiteId, out var srcExpr, out _)
                    && promotedLocals.TryGetValue(destSiteId, out var destLocal))
                {
                    var resolvedSrc = ResolveCopySource(srcExpr, state, promotedLocals, destLocal.Type);
                    if (resolvedSrc is not null)
                    {
                        builder.Add(new SemanticStatement.Assign(destLocal, resolvedSrc, stmt.Evidence));
                        folded++;
                        changed = true;
                        continue;
                    }
                }

                // 3. store.unknown(val, alloca, 0) -> allocaLocal = val
                if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } storeStmt
                    && TryExtractLoadOrStoreAddress(storeStmt.Arguments, isStore: true, state, out var storeAddr)
                    && storeAddr.IsAlloca
                    && storeAddr.Offset == 0
                    && promotedLocals.TryGetValue(storeAddr.RootId, out var storeLocal))
                {
                    var rewrittenVal = RewriteAllocaReads(storeStmt.Arguments[0], state, promotedLocals, ref folded);
                    builder.Add(new SemanticStatement.Assign(storeLocal, rewrittenVal, stmt.Evidence));
                    folded++;
                    changed = true;
                    continue;
                }

                // 4. 其余语句中的 load.unknown(alloca, 0) -> allocaLocal
                var before = folded;
                var nextStmt = SemanticExpressionRewrite.Statement(stmt, expr =>
                    RewriteAllocaRead(expr, state, promotedLocals, ref folded));
                if (folded != before || !ReferenceEquals(nextStmt, stmt))
                {
                    changed = true;
                }

                builder.Add(nextStmt);
            }

            if (changed)
            {
                rewrittenBlocks[block.Id] = block with { Statements = builder.MoveToImmutable() };
            }
        }

        if (folded == 0)
        {
            return (method, 0);
        }

        var updated = SemanticReachability.KeepReachable(method, rewrittenBlocks);
        return (updated, folded);
    }

    private static SemanticExpression RewriteAllocaReads(
        SemanticExpression root,
        JointAnalysisState state,
        Dictionary<int, SemanticExpression.Local> promotedLocals,
        ref int folded)
    {
        var count = folded;
        var mapped = SemanticExpressionRewrite.Expression(root, expr =>
            RewriteAllocaRead(expr, state, promotedLocals, ref count));
        folded = count;
        return mapped;
    }

    private static SemanticExpression RewriteAllocaRead(
        SemanticExpression expr,
        JointAnalysisState state,
        Dictionary<int, SemanticExpression.Local> promotedLocals,
        ref int folded)
    {
        if (expr is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadUnknown or SemanticIntrinsicKind.LoadCompound } load
            && TryExtractLoadOrStoreAddress(load.Arguments, isStore: false, state, out var loadAddr)
            && loadAddr.IsAlloca
            && loadAddr.Offset == 0
            && promotedLocals.TryGetValue(loadAddr.RootId, out var promoted))
        {
            folded++;
            return promoted with { Evidence = load.Evidence };
        }

        return expr;
    }

    private static SemanticExpression? ResolveCopySource(
        SemanticExpression rawSrc,
        JointAnalysisState state,
        Dictionary<int, SemanticExpression.Local> promotedLocals,
        TypeConstraint destType)
    {
        var peeled = JointAnalysisState.PeelAddressCasts(rawSrc);

        // 源本身是另一个已提升的 DynamicAlloca（如 CopyBlockUnaligned(num13, num10, sizeof(T))）
        if (state.TryResolveAddress(peeled, out var srcAddr)
            && srcAddr.IsAlloca
            && srcAddr.Offset == 0
            && promotedLocals.TryGetValue(srcAddr.RootId, out var srcLocal))
        {
            return srcLocal;
        }

        // 源是 (byte*)(object)field / &field / local（FGS 托管字段/参数地址）
        var unwrapped = UnwrapPointerOfManagedValue(rawSrc);
        if (unwrapped is SemanticExpression.Field
            or SemanticExpression.Parameter
            or SemanticExpression.Local
            or SemanticExpression.ArrayElement)
        {
            return unwrapped;
        }

        return null;
    }

    private static SemanticExpression UnwrapPointerOfManagedValue(SemanticExpression expr)
    {
        var current = expr;
        while (true)
        {
            if (current is SemanticExpression.Unary
                {
                    Operator: "cast" or "address_of" or "&" or "box" or "bit_cast" or "int_convert" or "uint_convert",
                    Operand: var inner
                })
            {
                current = inner;
                continue;
            }

            if (current is SemanticExpression.AddressOf { Target: var target })
            {
                current = target;
                continue;
            }

            break;
        }

        return current;
    }

    private static void CheckIllegalAllocaUses(
        SemanticExpression expr,
        JointAnalysisState state,
        HashSet<int> eligible)
    {
        // 如果整个节点是合法的 load.unknown(alloca, 0)，不再深挖其地址实参
        if (expr is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadUnknown or SemanticIntrinsicKind.LoadCompound } load
            && TryExtractLoadOrStoreAddress(load.Arguments, isStore: false, state, out var loadAddr)
            && loadAddr.IsAlloca
            && loadAddr.Offset == 0)
        {
            return;
        }

        // 任何直接引用 alloca 局部（且不是上述合法 load/store/copy/zero 或子 alloca 基址）的位置都标记该 alloca 逃逸
        if (expr is SemanticExpression.Local local && state.AllocasByLocal.TryGetValue(local.Id, out var site))
        {
            eligible.Remove(site.SiteId);
            return;
        }

        foreach (var child in SemanticExpressionWalk.Children(expr))
        {
            CheckIllegalAllocaUses(child, state, eligible);
        }
    }

    private static bool IsBlockZero(
        SemanticStatement stmt,
        JointAnalysisState state,
        out int destSiteId,
        out TypeKey elementType)
    {
        destSiteId = 0;
        elementType = default;
        if (stmt is not SemanticStatement.Expression { Value: var value })
        {
            return false;
        }

        SemanticExpression? dest = null;
        SemanticExpression? fill = null;
        SemanticExpression? size = null;

        if (value is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.CallMemset, Arguments: [var d, var f, var s] })
        {
            dest = d;
            fill = f;
            size = s;
        }
        else if (value is SemanticExpression.Call
            {
                Method.Name: "InitBlockUnaligned" or "InitBlock",
                Arguments: [var d2, var f2, var s2]
            })
        {
            dest = d2;
            fill = f2;
            size = s2;
        }

        if (dest is null || fill is null || size is null)
        {
            return false;
        }

        if (!SemanticConstants.TryInt64(JointAnalysisState.PeelIntCasts(fill), out var fillVal) || fillVal != 0)
        {
            return false;
        }

        if (state.TryResolveAddress(dest, out var destAddr)
            && destAddr.IsAlloca
            && destAddr.Offset == 0
            && state.AllocasBySite.TryGetValue(destAddr.RootId, out var site)
            && state.TryExtractRawSizeOf(size, out var sizeElemType, out _)
            && TypeKey.SameDefinition(site.ElementType, sizeElemType))
        {
            destSiteId = destAddr.RootId;
            elementType = site.ElementType;
            return true;
        }

        return false;
    }

    private static bool IsBlockCopy(
        SemanticStatement stmt,
        JointAnalysisState state,
        out int destSiteId,
        out SemanticExpression srcExpr,
        out TypeKey elementType)
    {
        destSiteId = 0;
        srcExpr = null!;
        elementType = default;
        if (stmt is not SemanticStatement.Expression { Value: var value })
        {
            return false;
        }

        SemanticExpression? dest = null;
        SemanticExpression? src = null;
        SemanticExpression? size = null;

        if (value is SemanticExpression.RuntimeIntrinsic
            {
                Kind: SemanticIntrinsicKind.CallMemcpy or SemanticIntrinsicKind.CallMemmove,
                Arguments: [var d, var s, var n]
            })
        {
            dest = d;
            src = s;
            size = n;
        }
        else if (value is SemanticExpression.Call
            {
                Method.Name: "CopyBlockUnaligned" or "CopyBlock",
                Arguments: [var d2, var s2, var n2]
            })
        {
            dest = d2;
            src = s2;
            size = n2;
        }

        if (dest is null || src is null || size is null)
        {
            return false;
        }

        if (state.TryResolveAddress(dest, out var destAddr)
            && destAddr.IsAlloca
            && destAddr.Offset == 0
            && state.AllocasBySite.TryGetValue(destAddr.RootId, out var site)
            && state.TryExtractRawSizeOf(size, out var sizeElemType, out _)
            && TypeKey.SameDefinition(site.ElementType, sizeElemType))
        {
            destSiteId = destAddr.RootId;
            srcExpr = src;
            elementType = site.ElementType;
            return true;
        }

        return false;
    }

    /// <summary>
    /// 解决 FGS 指针形参槽（如 <c>ValueTuple&lt;bool, bool, Vector3&gt;..ctor(sp-84, sp-88, point)</c>）：
    /// 当调用/构造的形参声明为具体非指针标量/枚举/值类型 <c>P</c>，而实参是固定栈帧地址 <c>StaticFrame(off)</c>
    /// （或被错误强转为 <c>(StaticFrame(off) != 0)</c>）时，将所有写向 <c>StaticFrame(off)</c> 的
    /// <c>store.unknown(v, sp, off)</c> 提升为局部 <c>L : P</c>，并把该实参替换为 <c>L</c>。
    /// </summary>
    private static (SemanticMethod Method, int Folded) PromoteFramePointerArguments(JointAnalysisState state)
    {
        var method = state.Method;

        // 1. 收集所有被作为非指针值形参传入的固定栈帧偏移及其期望类型
        var candidateSlots = new Dictionary<long, TypeConstraint>();
        var conflictedSlots = new HashSet<long>();

        void RecordSlot(long offset, TypeConstraint paramType)
        {
            if (conflictedSlots.Contains(offset) || !IsDirectByValueScalarOrSmallStruct(paramType))
            {
                return;
            }

            if (!candidateSlots.TryGetValue(offset, out var existing))
            {
                candidateSlots[offset] = paramType;
            }
            else if (!SameScalarKind(existing, paramType))
            {
                candidateSlots.Remove(offset);
                conflictedSlots.Add(offset);
            }
        }

        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                foreach (var node in SemanticExpressionWalk.All(stmt))
                {
                    ImmutableArray<SemanticExpression> args;
                    ImmutableArray<TypeConstraint> paramTypes;
                    switch (node)
                    {
                        case SemanticExpression.NewObject created when !created.ParameterTypes.IsDefaultOrEmpty
                            && created.Arguments.Length == created.ParameterTypes.Length:
                            args = created.Arguments;
                            paramTypes = created.ParameterTypes;
                            break;
                        case SemanticExpression.Call call when !call.ParameterTypes.IsDefaultOrEmpty
                            && call.Arguments.Length == call.ParameterTypes.Length:
                            args = call.Arguments;
                            paramTypes = call.ParameterTypes;
                            break;
                        default:
                            continue;
                    }

                    for (var i = 0; i < args.Length; i++)
                    {
                        if (TryExtractFgsFrameArgOffset(args[i], paramTypes[i], state, out var frameOff))
                        {
                            RecordSlot(frameOff, paramTypes[i]);
                        }
                    }
                }
            }
        }

        if (candidateSlots.Count == 0)
        {
            return (method, 0);
        }

        // 2. 验证每个候选栈帧偏移确实有写入，且未被部分重叠宽写或未知调用逃逸
        var storeCounts = new Dictionary<long, int>();
        var storeIntervals = new List<(long Start, int Width)>();

        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                    && TryExtractLoadOrStoreAddress(store.Arguments, isStore: true, state, out var storeAddr)
                    && storeAddr.IsFrame)
                {
                    var width = store.AccessWidth > 0 ? store.AccessWidth : InferValueByteWidth(store.Arguments[0].Type);
                    storeIntervals.Add((storeAddr.Offset, Math.Max(1, width)));
                    if (candidateSlots.ContainsKey(storeAddr.Offset) && store.Name == "store.unknown")
                    {
                        storeCounts[storeAddr.Offset] = storeCounts.GetValueOrDefault(storeAddr.Offset) + 1;
                    }
                }
            }
        }

        var confirmed = new Dictionary<long, SemanticExpression.Local>();
        var nextLocalId = NextFreshLocalId(method);

        foreach (var (offset, paramType) in candidateSlots.OrderBy(pair => pair.Key))
        {
            if (storeCounts.GetValueOrDefault(offset) == 0)
            {
                continue;
            }

            var slotWidth = InferValueByteWidth(paramType);
            var slotInterval = new ByteInterval(offset, slotWidth);

            // 检查有没有其它写与本槽部分重叠（不完全对齐起点），避免误破坏联合/大结构体
            var hasPartialOverlap = storeIntervals.Any(item =>
                item.Start != offset && new ByteInterval(item.Start, item.Width).Overlaps(slotInterval));
            if (hasPartialOverlap)
            {
                continue;
            }

            confirmed[offset] = new SemanticExpression.Local(
                nextLocalId++,
                IsBoolType(paramType) ? "flag" : "slotVal",
                paramType,
                EvidenceSet.Empty);
        }

        if (confirmed.Count == 0)
        {
            return (method, 0);
        }

        // 3. 改写：将写向该槽的 store.unknown 变为局部赋值，将调用点的 FGS 帧地址实参及直接读替换为该局部
        var folded = 0;
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;

            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
                    && TryExtractLoadOrStoreAddress(store.Arguments, isStore: true, state, out var storeAddr)
                    && storeAddr.IsFrame
                    && confirmed.TryGetValue(storeAddr.Offset, out var slotLocal))
                {
                    var rhs = CoerceStoredValueToSlotType(store.Arguments[0], slotLocal.Type, stmt.Evidence);
                    builder.Add(new SemanticStatement.Assign(slotLocal, rhs, stmt.Evidence));
                    folded++;
                    changed = true;
                    continue;
                }

                var before = folded;
                var rewrittenStmt = SemanticExpressionRewrite.Statement(stmt, expr =>
                {
                    // (a) 调用/构造实参中的 FGS 帧地址替换
                    if (expr is SemanticExpression.NewObject created
                        && !created.ParameterTypes.IsDefaultOrEmpty
                        && created.Arguments.Length == created.ParameterTypes.Length)
                    {
                        var updatedArgs = RewriteFgsArgs(created.Arguments, created.ParameterTypes, state, confirmed, ref folded);
                        return updatedArgs.IsDefault ? created : created with { Arguments = updatedArgs };
                    }

                    if (expr is SemanticExpression.Call call
                        && !call.ParameterTypes.IsDefaultOrEmpty
                        && call.Arguments.Length == call.ParameterTypes.Length)
                    {
                        var updatedArgs = RewriteFgsArgs(call.Arguments, call.ParameterTypes, state, confirmed, ref folded);
                        return updatedArgs.IsDefault ? call : call with { Arguments = updatedArgs };
                    }

                    // (b) 同一栈槽上的残留 load.unknown(sp, off) 也同步替换为该局部
                    if (expr is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadUnknown } load
                        && TryExtractLoadOrStoreAddress(load.Arguments, isStore: false, state, out var loadAddr)
                        && loadAddr.IsFrame
                        && confirmed.TryGetValue(loadAddr.Offset, out var readLocal))
                    {
                        folded++;
                        return readLocal with { Evidence = load.Evidence };
                    }

                    return expr;
                });

                if (folded != before || !ReferenceEquals(rewrittenStmt, stmt))
                {
                    changed = true;
                }

                builder.Add(rewrittenStmt);
            }

            if (changed)
            {
                rewrittenBlocks[block.Id] = block with { Statements = builder.MoveToImmutable() };
            }
        }

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewrittenBlocks), folded);
    }

    /// <summary>
    /// 固定栈帧结构体子字段读回：若 <c>StaticFrame</c> 上已存有某值类型局部 <c>L</c>（例如通过
    /// <c>store.unknown(L, frame, start)</c> 或 <c>L = Call(...)</c> 的 sret 槽 <c>frame + start</c>），
    /// 且后续存在对该槽内子位移 <c>off ∈ [start, start + size)</c> 的 <c>load.unknown(frame, off)</c>，
    /// 则按元数据字段表精确解出 <c>L.Field</c>。
    /// </summary>
    private static (SemanticMethod Method, int Folded) FoldFrameStructSubFieldReads(JointAnalysisState state)
    {
        if (state.Fields is not { } fields)
        {
            return (state.Method, 0);
        }

        var method = state.Method;
        var context = method.Method.DeclaringType;

        // 收集每个基本块内已知落到固定栈帧区间的结构体值（sret 调用或整颗值存储）
        var folded = 0;
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            var activeStructs = new List<(long Start, long End, SemanticExpression Value, TypeKey Type)>();
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;

            foreach (var stmt in block.Statements)
            {
                // 在当前语句内先用已知活跃结构体折叠 load.unknown(frame, off)
                var before = folded;
                var rewrittenStmt = activeStructs.Count == 0
                    ? stmt
                    : SemanticExpressionRewrite.Statement(stmt, expr =>
                    {
                        if (expr is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadUnknown } load
                            && TryExtractLoadOrStoreAddress(load.Arguments, isStore: false, state, out var loadAddr)
                            && loadAddr.IsFrame)
                        {
                            for (var i = activeStructs.Count - 1; i >= 0; i--)
                            {
                                var slot = activeStructs[i];
                                if (loadAddr.Offset >= slot.Start && loadAddr.Offset < slot.End)
                                {
                                    var fieldOffset = loadAddr.Offset - slot.Start;
                                    if (ResolveNestedField(slot.Value, slot.Type, fieldOffset, fields, context, load.Evidence) is { } resolved)
                                    {
                                        folded++;
                                        return resolved;
                                    }
                                }
                            }
                        }

                        return expr;
                    });

                if (folded != before || !ReferenceEquals(rewrittenStmt, stmt))
                {
                    changed = true;
                }

                builder.Add(rewrittenStmt);

                // 更新块内固定栈帧活跃结构体记录
                UpdateActiveFrameStructs(rewrittenStmt, state, fields, context, activeStructs);
            }

            if (changed)
            {
                rewrittenBlocks[block.Id] = block with { Statements = builder.MoveToImmutable() };
            }
        }

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewrittenBlocks), folded);
    }

    private static void UpdateActiveFrameStructs(
        SemanticStatement stmt,
        JointAnalysisState state,
        IInstanceFieldLookup fields,
        TypeKey context,
        List<(long Start, long End, SemanticExpression Value, TypeKey Type)> active)
    {
        if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
            && TryExtractLoadOrStoreAddress(store.Arguments, isStore: true, state, out var addr)
            && addr.IsFrame)
        {
            var width = store.AccessWidth > 0 ? store.AccessWidth : InferValueByteWidth(store.Arguments[0].Type);
            var writeInterval = new ByteInterval(addr.Offset, Math.Max(1, width));
            active.RemoveAll(s => new ByteInterval(s.Start, (int)Math.Max(1, s.End - s.Start)).Overlaps(writeInterval));

            if (store.Arguments[0] is SemanticExpression.Local storedLocal
                && storedLocal.Type is TypeConstraint.ManagedValue { Type: var structType }
                && fields.UnboxedInstanceSize(structType, context) is > 0 and var size)
            {
                active.Add((addr.Offset, addr.Offset + size, storedLocal, structType));
            }

            return;
        }

        if (stmt is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local target,
                Value: SemanticExpression.Call { StructureReturn: { } sret }
            }
            && target.Type is TypeConstraint.ManagedValue { Type: var sretType }
            && state.TryResolveAddress(sret, out var sretAddr)
            && sretAddr.IsFrame
            && fields.UnboxedInstanceSize(sretType, context) is > 0 and var sretSize)
        {
            var writeInterval = new ByteInterval(sretAddr.Offset, sretSize);
            active.RemoveAll(s => new ByteInterval(s.Start, (int)Math.Max(1, s.End - s.Start)).Overlaps(writeInterval));
            active.Add((sretAddr.Offset, sretAddr.Offset + sretSize, target, sretType));
        }
    }

    private static SemanticExpression? ResolveNestedField(
        SemanticExpression receiver,
        TypeKey ownerType,
        long offset,
        IInstanceFieldLookup fields,
        TypeKey context,
        EvidenceSet evidence,
        int depth = 0)
    {
        if (depth > 4 || offset < 0)
        {
            return null;
        }

        if (fields.FindInstanceField(ownerType, offset, context) is { } exact)
        {
            return new SemanticExpression.Field(exact.Key, receiver, IsStatic: false, exact.Type, evidence);
        }

        if (fields.ValueTypeInstanceFields(ownerType, context) is { IsDefaultOrEmpty: false } members)
        {
            foreach (var member in members)
            {
                if (member.Type is TypeConstraint.ManagedValue { Type: var nestedType }
                    && fields.UnboxedInstanceSize(nestedType, context) is > 0 and var nestedSize
                    && offset >= member.Offset
                    && offset < member.Offset + nestedSize)
                {
                    var nestedReceiver = new SemanticExpression.Field(member.Key, receiver, IsStatic: false, member.Type, evidence);
                    return ResolveNestedField(nestedReceiver, nestedType, offset - member.Offset, fields, context, evidence, depth + 1);
                }
            }
        }

        return null;
    }

    private static ImmutableArray<SemanticExpression> RewriteFgsArgs(
        ImmutableArray<SemanticExpression> args,
        ImmutableArray<TypeConstraint> paramTypes,
        JointAnalysisState state,
        Dictionary<long, SemanticExpression.Local> confirmed,
        ref int folded)
    {
        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var i = 0; i < args.Length; i++)
        {
            if (TryExtractFgsFrameArgOffset(args[i], paramTypes[i], state, out var frameOff)
                && confirmed.TryGetValue(frameOff, out var slotLocal))
            {
                builder ??= args.ToBuilder();
                builder[i] = slotLocal with { Evidence = args[i].Evidence };
                folded++;
            }
        }

        return builder is null ? default : builder.MoveToImmutable();
    }

    private static bool TryExtractFgsFrameArgOffset(
        SemanticExpression arg,
        TypeConstraint paramType,
        JointAnalysisState state,
        out long frameOffset)
    {
        frameOffset = 0;
        if (!IsDirectByValueScalarOrSmallStruct(paramType))
        {
            return false;
        }

        // 形态 A：直接传入固定栈帧地址 `sp#0 - 84` 或 `num + 220`
        if (state.TryResolveAddress(arg, out var directAddr) && directAddr.IsFrame)
        {
            frameOffset = directAddr.Offset;
            return true;
        }

        // 形态 B：布尔形参位置已被前置趟错包成 `(num + 220) != 0` 或 `(num + 220) == 0`
        if (IsBoolType(paramType)
            && arg is SemanticExpression.Binary { Operator: "!=", Left: var lhs, Right: var rhs })
        {
            if (SemanticConstants.TryInt64(rhs, out var rv) && rv == 0
                && state.TryResolveAddress(lhs, out var lhsAddr) && lhsAddr.IsFrame)
            {
                frameOffset = lhsAddr.Offset;
                return true;
            }

            if (SemanticConstants.TryInt64(lhs, out var lv) && lv == 0
                && state.TryResolveAddress(rhs, out var rhsAddr) && rhsAddr.IsFrame)
            {
                frameOffset = rhsAddr.Offset;
                return true;
            }
        }

        return false;
    }

    private static bool TryExtractLoadOrStoreAddress(
        ImmutableArray<SemanticExpression> args,
        bool isStore,
        JointAnalysisState state,
        out LinearAddress address)
    {
        address = default;
        var baseIdx = isStore ? 1 : 0;
        if (args.Length <= baseIdx)
        {
            return false;
        }

        if (!state.TryResolveAddress(args[baseIdx], out var baseAddr))
        {
            return false;
        }

        var disp = 0L;
        if (args.Length > baseIdx + 1)
        {
            if (!SemanticConstants.TryInt64(args[baseIdx + 1], out disp))
            {
                return false;
            }
        }

        address = baseAddr with { Offset = baseAddr.Offset + disp };
        return true;
    }

    private static SemanticExpression CoerceStoredValueToSlotType(
        SemanticExpression value,
        TypeConstraint slotType,
        EvidenceSet evidence)
    {
        if (IsBoolType(slotType) && SemanticConstants.TryInt64(value, out var intConst))
        {
            return new SemanticExpression.Constant(intConst != 0, slotType, evidence);
        }

        return value;
    }

    private static bool IsDirectByValueScalarOrSmallStruct(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Integer { Width: 1 or 8 or 16 or 32 or 64 } => true,
            TypeConstraint.Float => true,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "IntPtr" or "UIntPtr" } } => false,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" or "Byte" or "SByte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64" or "Single" or "Double" or "Char" } } => true,
            _ => false
        };

    private static bool IsBoolType(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: 1 }
            or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } };

    private static bool SameScalarKind(TypeConstraint left, TypeConstraint right) =>
        (IsBoolType(left) && IsBoolType(right))
        || (left is TypeConstraint.Float lf && right is TypeConstraint.Float rf && lf.Width == rf.Width)
        || (left is TypeConstraint.Integer li && right is TypeConstraint.Integer ri && li.Width == ri.Width);

    private static int InferValueByteWidth(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Integer { Width: var bits } => Math.Max(1, (bits + 7) / 8),
            TypeConstraint.Float { Width: var bits } => Math.Max(4, bits / 8),
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" or "Byte" or "SByte" } } => 1,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int16" or "UInt16" or "Char" } } => 2,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int32" or "UInt32" or "Single" } } => 4,
            _ => 8
        };

    private static TypeConstraint BuildTypeConstraint(
        TypeKey type,
        IInstanceFieldLookup? fields,
        TypeKey context,
        EvidenceSet evidence) =>
        fields?.IsValueType(type, context) == false
            ? new TypeConstraint.ManagedReference(type, evidence)
            : new TypeConstraint.ManagedValue(type, evidence);

    private static int NextFreshLocalId(SemanticMethod method)
    {
        var max = 10000;
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                foreach (var node in SemanticExpressionWalk.All(stmt))
                {
                    if (node is SemanticExpression.Local local && local.Id >= max)
                    {
                        max = local.Id + 1;
                    }
                }
            }
        }

        return max;
    }
}
