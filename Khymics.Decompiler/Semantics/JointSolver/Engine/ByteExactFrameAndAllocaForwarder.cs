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
public static partial class ByteExactFrameAndAllocaForwarder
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
            state = JointAnalysisState.Build(current, state.Fields, state.Abi, state.MemorySsa);
        }

        // 5. 符号仿射帧地址（如 Unity 2020/2021 ExceptionSupportStack `(sp - 64) + idx * 4`）同块写后读精确前递。
        var (afterAffine, affineFolded) = ForwardSymbolicAffineFrameLoads(state);
        if (affineFolded > 0)
        {
            current = afterAffine;
            totalFolded += affineFolded;
        }

        return (current, totalFolded);
    }

    private static (SemanticMethod Method, int Folded) FoldValueTypeHeaderAdjustedFieldLoads(JointAnalysisState state)
    {
        if (state.Fields is not { } fields)
        {
            return (state.Method, 0);
        }

        var header = state.Fields is IStaticFieldLookup { ObjectHeaderSize: > 0 and var objHeader }
            ? objHeader
            : state.AbiDescriptor.Abi.ObjectHeaderBytes;
        if (header <= 0)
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

                    if (expr is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadUnknown, Arguments: [var baseAddr, var dispExpr] } load2
                        && SemanticConstants.TryInt64(dispExpr, out var disp)
                        && disp == -header
                        && TryUnwrapValueFieldBase(baseAddr, state.SingleDefinitions, fields, context, out var fieldExpr2))
                    {
                        folded++;
                        return fieldExpr2 with { Evidence = load2.Evidence };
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

    private static bool TryUnwrapValueFieldBase(
        SemanticExpression address,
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

        if (current is SemanticExpression.Field { IsStatic: false } field
            && fields.IsValueType(field.Key.DeclaringType, context) == true)
        {
            fieldExpr = field;
            return true;
        }

        return false;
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

        // MemorySSA 校验：若动态 alloca 分区存在 FenceClobber 或非零/未知偏移访问，保守不提升。
        foreach (var site in state.AllocasBySite.Values)
        {
            if (state.HasDynamicAllocaUnknownOrFenceClobber(site.LocalId))
            {
                eligible.Remove(site.SiteId);
            }
        }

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
                    // CopyBlockUnaligned / memcpy 的合法性与依赖传播在下方的不动点循环中精确验证
                    continue;
                }

                // 跳过 alloca 自身的定义语句（`a_i = base - alignedSize`）
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local defTarget }
                    && allocaByLocalId.ContainsKey(defTarget.Id))
                {
                    continue;
                }

                // 跳过直接对 alloca 的单值全宽零偏移 store.unknown / store.compound(v, alloca[, 0])
                if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                    && TryExtractStoreAddress(store, state, out var storeAddr, out var valueCount)
                    && valueCount == 1
                    && storeAddr.IsAlloca
                    && storeAddr.Offset == 0
                    && state.AllocasBySite.TryGetValue(storeAddr.RootId, out var storeSite)
                    && IsFullAllocaWidthAccess(store.AccessWidth, store.Arguments[0].Type, storeSite, state))
                {
                    // 检查所有被写入的值表达式本身有没有非法逃逸 alloca
                    for (var i = 0; i < valueCount; i++)
                    {
                        CheckIllegalAllocaUses(store.Arguments[i], state, eligible);
                    }

                    continue;
                }

                foreach (var root in SemanticExpressionWalk.Roots(stmt))
                {
                    CheckIllegalAllocaUses(root, state, eligible);
                }
            }
        }

        // 不动点校验 CopyBlockUnaligned / memcpy：若目标仍在 eligible 中，源必须可按目标类型安全解析；
        // 否则目标退回普通栈指针缓冲区，且未折叠的拷贝源也按常规语句检查 alloca 逃逸。
        var copyEligibilityChanged = true;
        while (copyEligibilityChanged && eligible.Count > 0)
        {
            copyEligibilityChanged = false;
            foreach (var block in method.Blocks)
            {
                foreach (var stmt in block.Statements)
                {
                    if (!IsBlockCopy(stmt, state, out var destSiteId, out var copySrc, out _))
                    {
                        continue;
                    }

                    var destPromoted = eligible.Contains(destSiteId);
                    var destSiteType = destPromoted && state.AllocasBySite.TryGetValue(destSiteId, out var destSite)
                        ? BuildTypeConstraint(destSite.ElementType, state.Fields, method.Method.DeclaringType, EvidenceSet.Empty)
                        : null;

                    if (destPromoted
                        && destSiteType is not null
                        && CanResolveCopySource(copySrc, state, eligible, destSiteType))
                    {
                        if (!(state.TryResolveAddress(JointAnalysisState.PeelAddressCasts(copySrc), out var srcAddr)
                            && srcAddr.IsAlloca
                            && srcAddr.Offset == 0))
                        {
                            var beforeCount = eligible.Count;
                            CheckIllegalAllocaUses(copySrc, state, eligible);
                            if (eligible.Count != beforeCount)
                            {
                                copyEligibilityChanged = true;
                            }
                        }

                        continue;
                    }

                    if (destPromoted && eligible.Remove(destSiteId))
                    {
                        copyEligibilityChanged = true;
                    }

                    var prevEligibleCount = eligible.Count;
                    CheckIllegalAllocaUses(copySrc, state, eligible);
                    if (eligible.Count != prevEligibleCount)
                    {
                        copyEligibilityChanged = true;
                    }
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
                        var rewrittenSrc = RewriteAllocaReads(resolvedSrc, state, promotedLocals, ref folded);
                        builder.Add(new SemanticStatement.Assign(destLocal, rewrittenSrc, stmt.Evidence));
                        folded++;
                        changed = true;
                        continue;
                    }
                }

                // 3. store.unknown / 单值 store.compound(val, alloca, 0) -> allocaLocal = val
                if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } storeStmt
                    && TryExtractStoreAddress(storeStmt, state, out var storeAddr, out var storeValueCount)
                    && storeValueCount == 1
                    && storeAddr.IsAlloca
                    && storeAddr.Offset == 0
                    && promotedLocals.TryGetValue(storeAddr.RootId, out var storeLocal))
                {
                    var rewrittenVal = RewriteAllocaReads(storeStmt.Arguments[0], state, promotedLocals, ref folded);
                    var assignedVal = CoerceStoredValueToSlotType(rewrittenVal, storeLocal.Type, stmt.Evidence);
                    builder.Add(new SemanticStatement.Assign(storeLocal, assignedVal, stmt.Evidence));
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
            && promotedLocals.TryGetValue(loadAddr.RootId, out var promoted)
            && state.AllocasBySite.TryGetValue(loadAddr.RootId, out var loadSite)
            && IsFullAllocaWidthAccess(load.AccessWidth, load.Type, loadSite, state))
        {
            folded++;
            return promoted with { Evidence = load.Evidence };
        }

        return expr;
    }

    private static bool IsFullAllocaWidthAccess(
        int accessWidth,
        TypeConstraint accessType,
        SemanticAllocaSite site,
        JointAnalysisState state)
    {
        var context = state.Method.Method.DeclaringType;
        var pointerSize = state.AbiDescriptor.PointerSize;
        var siteType = BuildTypeConstraint(site.ElementType, state.Fields, context, EvidenceSet.Empty);
        var expectedWidth = InferStructureReturnByteWidth(siteType, state.Fields, context, pointerSize);

        if (expectedWidth is > 0 and var fullWidth)
        {
            if (accessWidth > 0 && accessWidth != fullWidth)
            {
                return false;
            }

            if (accessType is TypeConstraint.Unknown)
            {
                return accessWidth == fullWidth;
            }

            if (InferStructureReturnByteWidth(accessType, state.Fields, context, pointerSize) is not (> 0 and var accessTypeWidth)
                || accessTypeWidth != fullWidth)
            {
                return false;
            }

            return IsCompatibleAllocaAccessType(siteType, site.ElementType, accessType, state.Fields, context, pointerSize);
        }

        if (accessWidth > 0)
        {
            return false;
        }

        return siteType is TypeConstraint.ManagedReference
            ? accessType is TypeConstraint.ManagedReference { Type: { } actualRefType }
                && SameConstructedType(actualRefType, site.ElementType)
            : accessType is TypeConstraint.ManagedValue { Type: var actualType }
                && SameConstructedType(actualType, site.ElementType);
    }

    private static bool IsCompatibleAllocaAccessType(
        TypeConstraint siteType,
        TypeKey siteElementType,
        TypeConstraint accessType,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize)
    {
        if (siteType is TypeConstraint.ManagedReference)
        {
            return accessType switch
            {
                TypeConstraint.ManagedReference { Type: null } => true,
                TypeConstraint.ManagedReference { Type: { } actualRef } => SameConstructedType(actualRef, siteElementType),
                TypeConstraint.NativePointer => true,
                TypeConstraint.Integer { Width: var bits } => bits == pointerSize * 8,
                _ => false
            };
        }

        if (siteType is not TypeConstraint.ManagedValue { Type: var vt })
        {
            return false;
        }

        if (accessType is TypeConstraint.ManagedValue { Type: var accessVt })
        {
            return SameConstructedType(accessVt, vt);
        }

        if (vt is { Namespace: "System", Name: "Boolean" })
        {
            return accessType is TypeConstraint.Integer { Width: 1 or 8 };
        }

        if (vt is { Namespace: "System", Name: "Byte" or "SByte" })
        {
            return accessType is TypeConstraint.Integer { Width: 8 };
        }

        if (vt is { Namespace: "System", Name: "Int16" or "UInt16" or "Char" })
        {
            return accessType is TypeConstraint.Integer { Width: 16 };
        }

        if (vt is { Namespace: "System", Name: "Int32" or "UInt32" })
        {
            return accessType is TypeConstraint.Integer { Width: 32 } or TypeConstraint.Enum { Underlying.Width: 32 };
        }

        if (vt is { Namespace: "System", Name: "Int64" or "UInt64" })
        {
            return accessType is TypeConstraint.Integer { Width: 64 } or TypeConstraint.Enum { Underlying.Width: 64 };
        }

        if (vt is { Namespace: "System", Name: "Single" })
        {
            return accessType is TypeConstraint.Float { Width: 32 };
        }

        if (vt is { Namespace: "System", Name: "Double" })
        {
            return accessType is TypeConstraint.Float { Width: 64 };
        }

        if (vt is { Namespace: "System", Name: "IntPtr" or "UIntPtr" })
        {
            return accessType is TypeConstraint.NativePointer
                || (accessType is TypeConstraint.Integer { Width: var ptrBits } && ptrBits == pointerSize * 8);
        }

        if (fields?.DirectBaseType(vt) is { Namespace: "System", Name: "Enum" })
        {
            var enumWidth = InferStructureReturnByteWidth(siteType, fields, context, pointerSize);
            return enumWidth is > 0 and var bytes
                && ((accessType is TypeConstraint.Enum e
                        && e.Underlying.Width > 0
                        && (e.Underlying.Width + 7) / 8 == bytes
                        && SameConstructedType(e.Type, vt))
                    || (accessType is TypeConstraint.Integer { Width: > 0 and var intBits } && (intBits + 7) / 8 == bytes));
        }

        return false;
    }

    private static bool SameConstructedType(TypeKey left, TypeKey right)
    {
        if (!TypeKey.SameDefinition(left, right))
        {
            return false;
        }

        if (!string.IsNullOrEmpty(left.Assembly)
            && !string.IsNullOrEmpty(right.Assembly)
            && !TypeKey.SameAssemblyOrCoreLib(left.Assembly, right.Assembly))
        {
            return false;
        }

        if (left.Arguments.Length != right.Arguments.Length)
        {
            return false;
        }

        for (var i = 0; i < left.Arguments.Length; i++)
        {
            if (!SameConstructedType(left.Arguments[i], right.Arguments[i]))
            {
                return false;
            }
        }

        return true;
    }

    private static bool CanResolveCopySource(
        SemanticExpression rawSrc,
        JointAnalysisState state,
        HashSet<int> eligible,
        TypeConstraint destType) =>
        TryResolveCopySourceCore(rawSrc, state, eligible, promotedLocals: null, destType, out _);

    private static SemanticExpression? ResolveCopySource(
        SemanticExpression rawSrc,
        JointAnalysisState state,
        Dictionary<int, SemanticExpression.Local> promotedLocals,
        TypeConstraint destType) =>
        TryResolveCopySourceCore(rawSrc, state, eligible: null, promotedLocals, destType, out var resolved)
            ? resolved
            : null;

    private static bool TryResolveCopySourceCore(
        SemanticExpression rawSrc,
        JointAnalysisState state,
        HashSet<int>? eligible,
        Dictionary<int, SemanticExpression.Local>? promotedLocals,
        TypeConstraint destType,
        out SemanticExpression? resolved)
    {
        resolved = null;
        var peeled = JointAnalysisState.PeelAddressCasts(rawSrc);

        // 源本身是另一个已提升的 DynamicAlloca（如 CopyBlockUnaligned(num13, num10, sizeof(T))）
        if (state.TryResolveAddress(peeled, out var srcAddr)
            && srcAddr.IsAlloca
            && srcAddr.Offset == 0)
        {
            if (!state.AllocasBySite.TryGetValue(srcAddr.RootId, out var srcSite))
            {
                return false;
            }

            SemanticExpression.Local? srcLocal = null;
            if (promotedLocals is not null)
            {
                if (!promotedLocals.TryGetValue(srcAddr.RootId, out srcLocal))
                {
                    return false;
                }
            }
            else if (eligible is null || !eligible.Contains(srcAddr.RootId))
            {
                return false;
            }

            var srcSiteType = srcLocal?.Type
                ?? BuildTypeConstraint(srcSite.ElementType, state.Fields, state.Method.Method.DeclaringType, EvidenceSet.Empty);
            if (!IsCompatibleAllocaCopyTypes(srcSiteType, destType, state))
            {
                return false;
            }

            resolved = srcLocal;
            return true;
        }

        // 源是 (byte*)(object)field / &field / local（FGS 托管字段/参数地址）
        var (unwrapped, tookAddress, unwrappedBox) = UnwrapPointerOfManagedValue(rawSrc);
        if (unwrapped is SemanticExpression.Field
            or SemanticExpression.Parameter
            or SemanticExpression.Local
            or SemanticExpression.ArrayElement)
        {
            if (IsPointerByRefOrUnknownType(unwrapped.Type))
            {
                return false;
            }

            if (unwrappedBox && (tookAddress || unwrapped.Type is not TypeConstraint.ManagedValue))
            {
                return false;
            }

            if (unwrapped.Type is TypeConstraint.ManagedReference && !tookAddress)
            {
                return false;
            }

            if ((unwrapped.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
                    || IsPrimitiveOrEnumManagedValueType(unwrapped.Type, state.Fields))
                && !tookAddress)
            {
                return false;
            }

            if (!IsCompatibleAllocaCopyTypes(unwrapped.Type, destType, state))
            {
                return false;
            }

            resolved = unwrapped;
            return true;
        }

        return false;
    }

    private static bool IsCompatibleAllocaCopyTypes(
        TypeConstraint srcType,
        TypeConstraint destType,
        JointAnalysisState state)
    {
        var context = state.Method.Method.DeclaringType;
        var pointerSize = state.AbiDescriptor.PointerSize;

        if (destType is TypeConstraint.ManagedReference { Type: { } destRef })
        {
            return srcType is TypeConstraint.ManagedReference { Type: { } srcRef }
                && SameConstructedType(srcRef, destRef);
        }

        if (destType is not TypeConstraint.ManagedValue { Type: var destVt })
        {
            return false;
        }

        if (!IsCompatibleAllocaAccessType(destType, destVt, srcType, state.Fields, context, pointerSize))
        {
            return false;
        }

        var destWidth = InferStructureReturnByteWidth(destType, state.Fields, context, pointerSize);
        var srcWidth = InferStructureReturnByteWidth(srcType, state.Fields, context, pointerSize);
        return (destWidth is null && srcWidth is null) || destWidth == srcWidth;
    }

    private static (SemanticExpression Unwrapped, bool TookAddress, bool UnwrappedBox) UnwrapPointerOfManagedValue(SemanticExpression expr)
    {
        var current = expr;
        var tookAddress = false;
        var unwrappedBox = false;
        while (true)
        {
            if (current is SemanticExpression.AddressOf { Target: var target })
            {
                tookAddress = true;
                current = target;
                continue;
            }

            if (current is SemanticExpression.Unary { Operator: "address_of" or "&", Operand: var addrInner })
            {
                tookAddress = true;
                current = addrInner;
                continue;
            }

            if (current is SemanticExpression.Unary { Operator: "box", Operand: var boxInner })
            {
                unwrappedBox = true;
                current = boxInner;
                continue;
            }

            if (current is SemanticExpression.Unary
                {
                    Operator: "cast" or "bit_cast" or "int_convert" or "uint_convert",
                    Operand: var inner
                })
            {
                current = inner;
                continue;
            }

            break;
        }

        return (current, tookAddress, unwrappedBox);
    }

    private static void CheckIllegalAllocaUses(
        SemanticExpression expr,
        JointAnalysisState state,
        HashSet<int> eligible)
    {
        // 如果整个节点是合法的全宽零偏移 load.unknown(alloca, 0)，不再深挖其地址实参
        if (expr is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadUnknown or SemanticIntrinsicKind.LoadCompound } load
            && TryExtractLoadOrStoreAddress(load.Arguments, isStore: false, state, out var loadAddr)
            && loadAddr.IsAlloca
            && loadAddr.Offset == 0
            && state.AllocasBySite.TryGetValue(loadAddr.RootId, out var loadSite)
            && IsFullAllocaWidthAccess(load.AccessWidth, load.Type, loadSite, state))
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
            && SameConstructedType(site.ElementType, sizeElemType))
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
            && SameConstructedType(site.ElementType, sizeElemType))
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

        // 1. 收集所有被作为非指针值形参传入的固定栈帧 (RootId, Offset) 及其期望类型
        var candidateSlots = new Dictionary<(int RootId, long Offset), TypeConstraint>();
        var conflictedSlots = new HashSet<(int RootId, long Offset)>();

        void RecordSlot((int RootId, long Offset) slot, TypeConstraint paramType)
        {
            if (conflictedSlots.Contains(slot) || !IsDirectByValueScalarOrSmallStruct(paramType))
            {
                return;
            }

            if (!candidateSlots.TryGetValue(slot, out var existing))
            {
                candidateSlots[slot] = paramType;
            }
            else if (!SameScalarKind(existing, paramType))
            {
                candidateSlots.Remove(slot);
                conflictedSlots.Add(slot);
            }
        }

        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                foreach (var node in SemanticExpressionWalk.Evaluated(stmt))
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
                        if (TryExtractFgsFrameArgOffset(args[i], paramTypes[i], state, out var frameSlot))
                        {
                            RecordSlot(frameSlot, paramTypes[i]);
                        }
                    }
                }
            }
        }

        if (candidateSlots.Count == 0)
        {
            return (method, 0);
        }

        // 2. 验证每个候选栈帧 (RootId, Offset) 确实有写入，且未被部分重叠宽写、同起点不匹配写、不兼容存储/帧读、sret/memcpy/memset/CopyBlock/InitBlock 写、Lambda 引用或帧地址逃逸干扰
        var storeCounts = new Dictionary<(int RootId, long Offset), int>();
        var incompatibleStoreSlots = new HashSet<(int RootId, long Offset)>();
        var storeIntervals = new List<(int RootId, long Start, int Width, int ExplicitWidth, bool IsCompound, bool AllowBoolConstZeroOne)>();
        var frameLoads = new List<(SemanticExpression.RuntimeIntrinsic Load, LinearAddress Addr)>();
        var escapedFrameSlots = new HashSet<(int RootId, long Offset)>();
        var hasNonFrameOrIndirectWrite = false;
        var hasUnresolvedMutatingPointerArg = false;

        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store)
                {
                    var addrResolved = TryExtractStoreAddress(store, state, out var storeAddr, out var valueCount);
                    var escapeCheckCount = valueCount > 0 ? Math.Min(valueCount, store.Arguments.Length) : store.Arguments.Length;
                    for (var i = 0; i < escapeCheckCount; i++)
                    {
                        CollectEscapingFrameAddresses(store.Arguments[i], state, escapedFrameSlots);
                    }

                    if (addrResolved && storeAddr.IsFrame)
                    {
                        var width = store.AccessWidth > 0
                            ? store.AccessWidth
                            : ComputeStoreByteWidth(store, valueCount, state.Fields, method.Method.DeclaringType, state.AbiDescriptor.PointerSize);
                        var isBoolConst = valueCount == 1
                            && store.Arguments[0] is SemanticExpression.Constant { Value: not (float or double) }
                            && (store.Arguments[0] is SemanticExpression.Constant { Value: bool }
                                || (SemanticConstants.TryInt64(store.Arguments[0], out var constVal)
                                    && (constVal == 0 || constVal == 1)));
                        storeIntervals.Add((storeAddr.RootId, storeAddr.Offset, Math.Max(1, width), store.AccessWidth, valueCount > 1, isBoolConst));
                        var storeKey = (storeAddr.RootId, storeAddr.Offset);
                        if (candidateSlots.TryGetValue(storeKey, out var candidateParamType)
                            && store.Name is "store.unknown" or "store.compound"
                            && valueCount == 1)
                        {
                            storeCounts[storeKey] = storeCounts.GetValueOrDefault(storeKey) + 1;
                            if (!IsCompatibleFrameSlotStore(store.Arguments[0], candidateParamType, InferValueByteWidth(candidateParamType), state))
                            {
                                incompatibleStoreSlots.Add(storeKey);
                            }
                        }
                    }
                    else
                    {
                        hasNonFrameOrIndirectWrite = true;
                        for (var i = Math.Max(0, escapeCheckCount); i < store.Arguments.Length; i++)
                        {
                            CollectEscapingFrameAddresses(store.Arguments[i], state, escapedFrameSlots);
                        }
                    }
                }
                else if (stmt is SemanticStatement.StoreIntrinsic otherStore)
                {
                    hasNonFrameOrIndirectWrite = true;
                    foreach (var arg in otherStore.Arguments)
                    {
                        CollectEscapingFrameAddresses(arg, state, escapedFrameSlots);
                    }
                }
                else if (stmt is SemanticStatement.Assign assign)
                {
                    if (assign.Target is SemanticExpression.Local targetLocal)
                    {
                        if (state.DefinitionCount(targetLocal.Id) > 1 || !state.TryResolveAddress(targetLocal, out _))
                        {
                            CollectEscapingFrameAddresses(assign.Value, state, escapedFrameSlots);
                        }
                    }
                    else
                    {
                        CollectEscapingFrameAddresses(assign.Target, state, escapedFrameSlots);
                        CollectEscapingFrameAddresses(assign.Value, state, escapedFrameSlots);
                    }

                    if (IsIndirectOrByRefWriteTarget(assign.Target))
                    {
                        hasNonFrameOrIndirectWrite = true;
                    }
                }
                else if (stmt is SemanticStatement.Return { Value: { } retVal })
                {
                    CollectEscapingFrameAddresses(retVal, state, escapedFrameSlots);
                }
                else if (stmt is SemanticStatement.Throw { IsRethrow: false, Value: var thrownVal })
                {
                    CollectEscapingFrameAddresses(thrownVal, state, escapedFrameSlots);
                }
                else if (stmt is SemanticStatement.ConditionalBranch { Condition: var branchCond })
                {
                    CollectEscapingFrameAddresses(branchCond, state, escapedFrameSlots);
                }
                else if (stmt is SemanticStatement.IndirectBranch { Target: var indirectTarget })
                {
                    CollectEscapingFrameAddresses(indirectTarget, state, escapedFrameSlots);
                }

                foreach (var node in SemanticExpressionWalk.Evaluated(stmt))
                {
                    if (node is SemanticExpression.Lambda lambda)
                    {
                        CollectLambdaEscapingFrameAddresses(
                            lambda,
                            state,
                            escapedFrameSlots,
                            ref hasNonFrameOrIndirectWrite,
                            ref hasUnresolvedMutatingPointerArg);
                        continue;
                    }

                    if (node is SemanticExpression.RuntimeIntrinsic
                        {
                            Kind: SemanticIntrinsicKind.LoadUnknown or SemanticIntrinsicKind.LoadCompound
                        } loadIntrinsic)
                    {
                        if (TryExtractLoadOrStoreAddress(loadIntrinsic.Arguments, isStore: false, state, out var loadAddr)
                            && loadAddr.IsFrame)
                        {
                            frameLoads.Add((loadIntrinsic, loadAddr));
                        }
                        else if (loadIntrinsic.Arguments.Length > 0)
                        {
                            CollectEscapingFrameAddresses(loadIntrinsic.Arguments[0], state, escapedFrameSlots);
                        }
                    }
                    else if (node is SemanticExpression.RuntimeIntrinsic
                        {
                            Kind: SemanticIntrinsicKind.LoadCompoundPart,
                            Arguments: [var partSource, ..]
                        })
                    {
                        CollectEscapingFrameAddresses(partSource, state, escapedFrameSlots);
                    }

                    if (node is SemanticExpression.Call { StructureReturn: { } sret } sretCall)
                    {
                        if (state.TryResolveAddress(sret, out var sretAddr) && sretAddr.IsFrame)
                        {
                            var inferredWidth = InferStructureReturnByteWidth(
                                sretCall.Type,
                                state.Fields,
                                method.Method.DeclaringType,
                                state.AbiDescriptor.PointerSize);
                            if (inferredWidth is > 0 and var sretWidth)
                            {
                                storeIntervals.Add((sretAddr.RootId, sretAddr.Offset, sretWidth, sretWidth, false, false));
                            }
                            else
                            {
                                storeIntervals.Add((sretAddr.RootId, sretAddr.Offset, 4096, 4096, true, false));
                                hasNonFrameOrIndirectWrite = true;
                            }

                            escapedFrameSlots.Add((sretAddr.RootId, sretAddr.Offset));
                        }
                        else
                        {
                            hasNonFrameOrIndirectWrite = true;
                            CollectEscapingFrameAddresses(sret, state, escapedFrameSlots);
                        }
                    }
                    else if (node is SemanticExpression.RuntimeIntrinsic { StructureReturn: { } intrSret } intrNode)
                    {
                        if (state.TryResolveAddress(intrSret, out var intrSretAddr) && intrSretAddr.IsFrame)
                        {
                            var inferredWidth = InferStructureReturnByteWidth(
                                intrNode.Type,
                                state.Fields,
                                method.Method.DeclaringType,
                                state.AbiDescriptor.PointerSize);
                            if (inferredWidth is > 0 and var sretWidth)
                            {
                                storeIntervals.Add((intrSretAddr.RootId, intrSretAddr.Offset, sretWidth, sretWidth, false, false));
                            }
                            else
                            {
                                storeIntervals.Add((intrSretAddr.RootId, intrSretAddr.Offset, 4096, 4096, true, false));
                                hasNonFrameOrIndirectWrite = true;
                            }

                            escapedFrameSlots.Add((intrSretAddr.RootId, intrSretAddr.Offset));
                        }
                        else
                        {
                            hasNonFrameOrIndirectWrite = true;
                            CollectEscapingFrameAddresses(intrSret, state, escapedFrameSlots);
                        }
                    }

                    if (TryExtractBlockMemoryOp(node, out var memDest, out var memSrc, out var memSize))
                    {
                        if (state.TryResolveAddress(memDest, out var memAddr) && memAddr.IsFrame)
                        {
                            if (SemanticConstants.TryInt64(JointAnalysisState.PeelIntCasts(memSize), out var bytes)
                                && bytes is > 0 and <= 4096)
                            {
                                var copyWidth = (int)bytes;
                                storeIntervals.Add((memAddr.RootId, memAddr.Offset, copyWidth, copyWidth, true, false));
                            }
                            else
                            {
                                storeIntervals.Add((memAddr.RootId, memAddr.Offset, 4096, 4096, true, false));
                                hasNonFrameOrIndirectWrite = true;
                            }

                            escapedFrameSlots.Add((memAddr.RootId, memAddr.Offset));
                        }
                        else
                        {
                            hasNonFrameOrIndirectWrite = true;
                            CollectEscapingFrameAddresses(memDest, state, escapedFrameSlots);
                        }

                        if (memSrc is not null)
                        {
                            CollectEscapingFrameAddresses(memSrc, state, escapedFrameSlots);
                        }

                        continue;
                    }

                    // 帧槽地址作为实参传给非直接按值形参（ref/out/指针/未知签名调用/cselect 嵌套）时，该槽已逃逸给被调方，不能只提升局部 store.unknown
                    if (node is SemanticExpression.Call escapeCall)
                    {
                        var isPureCall = KnownPureCalls.IsPure(escapeCall);
                        for (var i = 0; i < escapeCall.Arguments.Length; i++)
                        {
                            var paramType = !escapeCall.ParameterTypes.IsDefaultOrEmpty && i < escapeCall.ParameterTypes.Length
                                ? escapeCall.ParameterTypes[i]
                                : null;
                            if (paramType is not null && TryExtractFgsFrameArgOffset(escapeCall.Arguments[i], paramType, state, out _))
                            {
                                continue;
                            }

                            CollectEscapingFrameAddresses(escapeCall.Arguments[i], state, escapedFrameSlots);
                            if (!isPureCall && IsUnresolvedMutatingPointerArg(escapeCall.Arguments[i], paramType, state))
                            {
                                hasUnresolvedMutatingPointerArg = true;
                            }
                        }

                        if (escapeCall.Receiver is { } recv)
                        {
                            CollectEscapingFrameAddresses(recv, state, escapedFrameSlots);
                            if (!isPureCall && IsUnresolvedMutatingPointerArg(recv, null, state))
                            {
                                hasUnresolvedMutatingPointerArg = true;
                            }
                        }
                    }
                    else if (node is SemanticExpression.NewObject escapeNew)
                    {
                        var isPureCtor = KnownPureCalls.IsPure(escapeNew);
                        for (var i = 0; i < escapeNew.Arguments.Length; i++)
                        {
                            var paramType = !escapeNew.ParameterTypes.IsDefaultOrEmpty && i < escapeNew.ParameterTypes.Length
                                ? escapeNew.ParameterTypes[i]
                                : null;
                            if (paramType is not null && TryExtractFgsFrameArgOffset(escapeNew.Arguments[i], paramType, state, out _))
                            {
                                continue;
                            }

                            CollectEscapingFrameAddresses(escapeNew.Arguments[i], state, escapedFrameSlots);
                            if (!isPureCtor && IsUnresolvedMutatingPointerArg(escapeNew.Arguments[i], paramType, state))
                            {
                                hasUnresolvedMutatingPointerArg = true;
                            }
                        }
                    }
                    else if (node is SemanticExpression.RuntimeIntrinsic
                        {
                            Kind: SemanticIntrinsicKind.CallUnknown or SemanticIntrinsicKind.CallIndirect
                        } callIntrinsic)
                    {
                        foreach (var arg in callIntrinsic.Arguments)
                        {
                            CollectEscapingFrameAddresses(arg, state, escapedFrameSlots);
                            if (IsUnresolvedMutatingPointerArg(arg, null, state))
                            {
                                hasUnresolvedMutatingPointerArg = true;
                            }
                        }
                    }
                }
            }
        }

        var confirmed = new Dictionary<(int RootId, long Offset), SemanticExpression.Local>();
        var nextLocalId = NextFreshLocalId(method);
        var hasMemorySsaCleanSpProof = state.MemorySsa?.StackAnalysis is { HasUnknownStackAccess: false };

        foreach (var (slotKey, paramType) in candidateSlots.OrderBy(pair => pair.Key.RootId).ThenBy(pair => pair.Key.Offset))
        {
            if (storeCounts.GetValueOrDefault(slotKey) == 0 || incompatibleStoreSlots.Contains(slotKey))
            {
                continue;
            }

            var slotWidth = InferValueByteWidth(paramType);
            var slotInterval = new ByteInterval(slotKey.Offset, slotWidth);
            // StackAnalysis.HasUnknownStackAccess == true 时，任何栈槽（sp 或非 sp 根）均可能被未解析写覆写；
            // StackAnalysis.EscapeRanges 仅跟踪 sp (RootId == 0) 逃逸，非 sp 根还需排除非帧/间接写与任何同根逃逸。
            if (state.MemorySsa?.StackAnalysis is { HasUnknownStackAccess: true })
            {
                continue;
            }

            var hasEscapedConflict = slotKey.RootId == 0
                ? state.HasEscapedFrameOverlap(slotKey.Offset, slotWidth)
                    || (!hasMemorySsaCleanSpProof && hasUnresolvedMutatingPointerArg)
                    || escapedFrameSlots.Any(esc =>
                        esc.RootId < 0
                        || (esc.RootId == 0 && esc.Offset < slotInterval.End))
                : slotKey.RootId < 0
                    ? hasNonFrameOrIndirectWrite
                        || hasUnresolvedMutatingPointerArg
                        || state.MemorySsa?.StackAnalysis is { EscapeRanges.IsDefaultOrEmpty: false }
                        || escapedFrameSlots.Any()
                    : hasNonFrameOrIndirectWrite
                        || hasUnresolvedMutatingPointerArg
                        || escapedFrameSlots.Any(esc =>
                            esc.RootId < 0
                            || (esc.RootId == slotKey.RootId && esc.Offset < slotInterval.End));

            if (hasEscapedConflict)
            {
                continue;
            }

            var hasIncompatibleLoad = frameLoads.Any(entry =>
            {
                var (load, loadAddr) = entry;
                if (loadAddr.RootId != slotKey.RootId)
                {
                    return loadAddr.RootId < 0 || slotKey.RootId < 0;
                }

                var loadWidth = load.AccessWidth > 0
                    ? load.AccessWidth
                    : load.Type is not TypeConstraint.Unknown
                        ? InferStructureReturnByteWidth(load.Type, state.Fields, method.Method.DeclaringType, state.AbiDescriptor.PointerSize)
                        : null;

                if (loadWidth is not (> 0 and var knownLoadWidth))
                {
                    return loadAddr.Offset < slotInterval.End;
                }

                if (!new ByteInterval(loadAddr.Offset, knownLoadWidth).Overlaps(slotInterval))
                {
                    return false;
                }

                return load.Kind != SemanticIntrinsicKind.LoadUnknown
                    || loadAddr.Offset != slotKey.Offset
                    || knownLoadWidth != slotWidth
                    || !IsCompatibleFrameSlotLoad(load, paramType, slotWidth, state);
            });
            if (hasIncompatibleLoad)
            {
                continue;
            }

            // 检查同一帧根下有没有其它写与本槽重叠（部分重叠、store.compound、同起点宽度不匹配或未绑定帧指针跨根写），避免误破坏联合/大结构体
            var hasOverlapConflict = storeIntervals.Any(item =>
            {
                if (item.RootId != slotKey.RootId)
                {
                    return item.RootId < 0 || slotKey.RootId < 0;
                }

                if (!new ByteInterval(item.Start, item.Width).Overlaps(slotInterval))
                {
                    return false;
                }

                if (item.Start != slotKey.Offset || item.IsCompound)
                {
                    return true;
                }

                if (item.ExplicitWidth > 0 && item.ExplicitWidth != slotWidth)
                {
                    return true;
                }

                if (item.ExplicitWidth == 0
                    && item.Width != slotWidth
                    && !(IsBoolType(paramType) && item.AllowBoolConstZeroOne))
                {
                    return true;
                }

                return false;
            });
            if (hasOverlapConflict)
            {
                continue;
            }

            confirmed[slotKey] = new SemanticExpression.Local(
                nextLocalId++,
                IsBoolType(paramType) ? "flag" : "slotVal",
                paramType,
                EvidenceSet.Empty);
        }

        if (confirmed.Count == 0)
        {
            return (method, 0);
        }

        // 3. 改写：将写向该槽的 store.unknown 变为局部赋值（先改写 RHS 内的 confirmed load.unknown），将调用点的 FGS 帧地址实参及直接读替换为该局部
        var folded = 0;
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();

        SemanticExpression RewriteFgsExpr(SemanticExpression expr, ref int count)
        {
            if (expr is SemanticExpression.NewObject created
                && !created.ParameterTypes.IsDefaultOrEmpty
                && created.Arguments.Length == created.ParameterTypes.Length)
            {
                var updatedArgs = RewriteFgsArgs(created.Arguments, created.ParameterTypes, state, confirmed, ref count);
                return updatedArgs.IsDefault ? created : created with { Arguments = updatedArgs };
            }

            if (expr is SemanticExpression.Call call
                && !call.ParameterTypes.IsDefaultOrEmpty
                && call.Arguments.Length == call.ParameterTypes.Length)
            {
                var updatedArgs = RewriteFgsArgs(call.Arguments, call.ParameterTypes, state, confirmed, ref count);
                return updatedArgs.IsDefault ? call : call with { Arguments = updatedArgs };
            }

            if (expr is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadUnknown } load
                && TryExtractLoadOrStoreAddress(load.Arguments, isStore: false, state, out var loadAddr)
                && loadAddr.IsFrame
                && confirmed.TryGetValue((loadAddr.RootId, loadAddr.Offset), out var readLocal)
                && IsCompatibleFrameSlotLoad(load, readLocal.Type, InferValueByteWidth(readLocal.Type), state))
            {
                count++;
                return readLocal with { Evidence = load.Evidence };
            }

            return expr;
        }

        foreach (var block in method.Blocks)
        {
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;

            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                    && TryExtractStoreAddress(store, state, out var storeAddr, out var storeValueCount)
                    && storeValueCount == 1
                    && storeAddr.IsFrame
                    && confirmed.TryGetValue((storeAddr.RootId, storeAddr.Offset), out var slotLocal))
                {
                    var rhsFoldCount = folded;
                    var rewrittenRhs = SemanticExpressionRewrite.Expression(store.Arguments[0], expr =>
                        RewriteFgsExpr(expr, ref rhsFoldCount));
                    folded = rhsFoldCount;
                    var rhs = CoerceStoredValueToSlotType(rewrittenRhs, slotLocal.Type, stmt.Evidence);
                    builder.Add(new SemanticStatement.Assign(slotLocal, rhs, stmt.Evidence));
                    folded++;
                    changed = true;
                    continue;
                }

                var before = folded;
                var rewrittenStmt = SemanticExpressionRewrite.Statement(stmt, expr =>
                    RewriteFgsExpr(expr, ref folded));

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

    private static bool IsPrimitiveOrEnumManagedValueType(
        TypeConstraint type,
        IInstanceFieldLookup? fields)
    {
        if (type is not TypeConstraint.ManagedValue { Type: var vt })
        {
            return false;
        }

        if (vt is
            {
                Namespace: "System",
                Name: "Boolean" or "Byte" or "SByte"
                    or "Int16" or "UInt16" or "Char"
                    or "Int32" or "UInt32" or "Single"
                    or "Int64" or "UInt64" or "Double"
                    or "IntPtr" or "UIntPtr"
            })
        {
            return true;
        }

        return fields?.DirectBaseType(vt) is { Namespace: "System", Name: "Enum" };
    }

    private static bool TryExtractBlockMemoryOp(
        SemanticExpression node,
        out SemanticExpression dest,
        out SemanticExpression? src,
        out SemanticExpression size)
    {
        if (node is SemanticExpression.RuntimeIntrinsic
            {
                Kind: SemanticIntrinsicKind.CallMemcpy or SemanticIntrinsicKind.CallMemmove or SemanticIntrinsicKind.CallMemset,
                Arguments: [var d, var s, var n, ..]
            } intrinsic)
        {
            dest = d;
            src = intrinsic.Kind == SemanticIntrinsicKind.CallMemset ? null : s;
            size = n;
            return true;
        }

        if (node is SemanticExpression.Call
            {
                Method: { Name: ("CopyBlockUnaligned" or "CopyBlock" or "InitBlockUnaligned" or "InitBlock") and var methodName },
                Arguments: [var d2, var s2, var n2, ..]
            })
        {
            dest = d2;
            src = methodName is "InitBlockUnaligned" or "InitBlock" ? null : s2;
            size = n2;
            return true;
        }

        dest = null!;
        src = null;
        size = null!;
        return false;
    }

    private static void CollectEscapingFrameAddresses(
        SemanticExpression? expr,
        JointAnalysisState state,
        HashSet<(int RootId, long Offset)> escapedFrameSlots)
    {
        if (expr is null)
        {
            return;
        }

        if (state.TryResolveAddress(expr, out var addr))
        {
            if (addr.IsFrame)
            {
                escapedFrameSlots.Add((addr.RootId, addr.Offset));
            }

            return;
        }

        if (expr is SemanticExpression.Call or SemanticExpression.NewObject)
        {
            return;
        }

        if (expr is SemanticExpression.RuntimeIntrinsic
            {
                Kind: SemanticIntrinsicKind.LoadUnknown
                    or SemanticIntrinsicKind.LoadCompound
                    or SemanticIntrinsicKind.LoadCompoundPart
                    or SemanticIntrinsicKind.CallMemcpy
                    or SemanticIntrinsicKind.CallMemmove
                    or SemanticIntrinsicKind.CallMemset
                    or SemanticIntrinsicKind.CallUnknown
                    or SemanticIntrinsicKind.CallIndirect
            })
        {
            return;
        }

        foreach (var child in SemanticExpressionWalk.Children(expr))
        {
            CollectEscapingFrameAddresses(child, state, escapedFrameSlots);
        }
    }

    private static void CollectLambdaEscapingFrameAddresses(
        SemanticExpression.Lambda lambda,
        JointAnalysisState state,
        HashSet<(int RootId, long Offset)> escapedFrameSlots,
        ref bool hasNonFrameOrIndirectWrite,
        ref bool hasUnresolvedMutatingPointerArg,
        HashSet<SemanticExpression.Lambda>? visitedLambdas = null)
    {
        visitedLambdas ??= new HashSet<SemanticExpression.Lambda>(ReferenceEqualityComparer.Instance);
        if (!visitedLambdas.Add(lambda))
        {
            return;
        }

        foreach (var innerStmt in lambda.BodyStatements)
        {
            InspectLambdaStatement(
                innerStmt,
                state,
                escapedFrameSlots,
                ref hasNonFrameOrIndirectWrite,
                ref hasUnresolvedMutatingPointerArg,
                visitedLambdas);
        }

        if (lambda.StructuredBody is { } structured)
        {
            InspectLambdaStructuredStatement(
                structured,
                state,
                escapedFrameSlots,
                ref hasNonFrameOrIndirectWrite,
                ref hasUnresolvedMutatingPointerArg,
                visitedLambdas);
        }
    }

    private static void InspectLambdaStatement(
        SemanticStatement innerStmt,
        JointAnalysisState state,
        HashSet<(int RootId, long Offset)> escapedFrameSlots,
        ref bool hasNonFrameOrIndirectWrite,
        ref bool hasUnresolvedMutatingPointerArg,
        HashSet<SemanticExpression.Lambda> visitedLambdas)
    {
        if (innerStmt is SemanticStatement.StoreIntrinsic innerStore)
        {
            if (innerStore.Name is "store.unknown" or "store.compound"
                && TryExtractStoreAddress(innerStore, state, out var storeAddr, out _)
                && storeAddr.IsFrame)
            {
                escapedFrameSlots.Add((storeAddr.RootId, storeAddr.Offset));
            }
            else
            {
                hasNonFrameOrIndirectWrite = true;
            }
        }
        else if (innerStmt is SemanticStatement.Assign innerAssign
            && IsIndirectOrByRefWriteTarget(innerAssign.Target))
        {
            hasNonFrameOrIndirectWrite = true;
        }

        foreach (var root in SemanticExpressionWalk.Roots(innerStmt))
        {
            InspectLambdaExprTree(
                root,
                state,
                escapedFrameSlots,
                ref hasNonFrameOrIndirectWrite,
                ref hasUnresolvedMutatingPointerArg,
                visitedLambdas);
        }
    }

    private static void InspectLambdaStructuredStatement(
        Structuring.StructuredStatement statement,
        JointAnalysisState state,
        HashSet<(int RootId, long Offset)> escapedFrameSlots,
        ref bool hasNonFrameOrIndirectWrite,
        ref bool hasUnresolvedMutatingPointerArg,
        HashSet<SemanticExpression.Lambda> visitedLambdas)
    {
        switch (statement)
        {
            case Structuring.StructuredStatement.Semantic semantic:
                InspectLambdaStatement(
                    semantic.Statement,
                    state,
                    escapedFrameSlots,
                    ref hasNonFrameOrIndirectWrite,
                    ref hasUnresolvedMutatingPointerArg,
                    visitedLambdas);
                break;
            case Structuring.StructuredStatement.Block block:
                foreach (var item in block.Statements)
                {
                    InspectLambdaStructuredStatement(
                        item,
                        state,
                        escapedFrameSlots,
                        ref hasNonFrameOrIndirectWrite,
                        ref hasUnresolvedMutatingPointerArg,
                        visitedLambdas);
                }

                break;
            case Structuring.StructuredStatement.If conditional:
                InspectLambdaExprTree(conditional.Condition, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                InspectLambdaStructuredStatement(conditional.Then, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                if (conditional.Else is { } otherwise)
                {
                    InspectLambdaStructuredStatement(otherwise, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                }

                break;
            case Structuring.StructuredStatement.While loop:
                InspectLambdaExprTree(loop.Condition, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                InspectLambdaStructuredStatement(loop.Body, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                break;
            case Structuring.StructuredStatement.DoWhile loop:
                InspectLambdaStructuredStatement(loop.Body, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                InspectLambdaExprTree(loop.Condition, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                break;
            case Structuring.StructuredStatement.For loop:
                InspectLambdaStatement(loop.Initializer, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extraInit in loop.ExtraInitializers)
                    {
                        InspectLambdaStatement(extraInit, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                    }
                }

                InspectLambdaExprTree(loop.Condition, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                InspectLambdaStatement(loop.Iterator, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extraIter in loop.ExtraIterators)
                    {
                        InspectLambdaStatement(extraIter, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                    }
                }

                InspectLambdaStructuredStatement(loop.Body, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                break;
            case Structuring.StructuredStatement.ForEach loop:
                InspectLambdaExprTree(loop.Item, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                InspectLambdaExprTree(loop.Collection, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                InspectLambdaStructuredStatement(loop.Body, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                break;
            case Structuring.StructuredStatement.Using scope:
                if (IsIndirectOrByRefWriteTarget(scope.Resource))
                {
                    hasNonFrameOrIndirectWrite = true;
                }

                InspectLambdaExprTree(scope.Resource, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                InspectLambdaExprTree(scope.Initializer, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                InspectLambdaStructuredStatement(scope.Body, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                break;
            case Structuring.StructuredStatement.GotoCase gotoCase:
                InspectLambdaExprTree(gotoCase.CaseValue, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                break;
            case Structuring.StructuredStatement.Switch selection:
                InspectLambdaExprTree(selection.Selector, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                foreach (var arm in selection.Cases)
                {
                    foreach (var match in arm.Matches)
                    {
                        InspectLambdaExprTree(match, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                    }

                    InspectLambdaStructuredStatement(arm.Body, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                }

                InspectLambdaStructuredStatement(selection.Default, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                break;
            case Structuring.StructuredStatement.Try guarded:
                InspectLambdaStructuredStatement(guarded.Body, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                foreach (var clause in guarded.AllCatches())
                {
                    InspectLambdaExprTree(clause.Exception, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                    InspectLambdaExprTree(clause.Filter, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                    InspectLambdaStructuredStatement(clause.Body, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                }

                if (guarded.EffectiveFinally is { } finallyBlock)
                {
                    InspectLambdaStructuredStatement(finallyBlock, state, escapedFrameSlots, ref hasNonFrameOrIndirectWrite, ref hasUnresolvedMutatingPointerArg, visitedLambdas);
                }

                break;
        }
    }

    private static void InspectLambdaExprTree(
        SemanticExpression? expr,
        JointAnalysisState state,
        HashSet<(int RootId, long Offset)> escapedFrameSlots,
        ref bool hasNonFrameOrIndirectWrite,
        ref bool hasUnresolvedMutatingPointerArg,
        HashSet<SemanticExpression.Lambda> visitedLambdas)
    {
        if (expr is null)
        {
            return;
        }

        foreach (var inner in SemanticExpressionWalk.Evaluated(expr))
        {
            if (inner is SemanticExpression.Lambda nestedLambda)
            {
                CollectLambdaEscapingFrameAddresses(
                    nestedLambda,
                    state,
                    escapedFrameSlots,
                    ref hasNonFrameOrIndirectWrite,
                    ref hasUnresolvedMutatingPointerArg,
                    visitedLambdas);
                continue;
            }

            if (state.TryResolveAddress(inner, out var addr) && addr.IsFrame)
            {
                escapedFrameSlots.Add((addr.RootId, addr.Offset));
            }

            if (inner is SemanticExpression.RuntimeIntrinsic
                {
                    Kind: SemanticIntrinsicKind.LoadUnknown or SemanticIntrinsicKind.LoadCompound
                } innerLoad
                && TryExtractLoadOrStoreAddress(innerLoad.Arguments, isStore: false, state, out var loadAddr)
                && loadAddr.IsFrame)
            {
                escapedFrameSlots.Add((loadAddr.RootId, loadAddr.Offset));
            }

            if (inner is SemanticExpression.Call { StructureReturn: { } sret })
            {
                if (state.TryResolveAddress(sret, out var sretAddr) && sretAddr.IsFrame)
                {
                    escapedFrameSlots.Add((sretAddr.RootId, sretAddr.Offset));
                }
                else
                {
                    hasNonFrameOrIndirectWrite = true;
                }
            }
            else if (inner is SemanticExpression.RuntimeIntrinsic { StructureReturn: { } intrSret })
            {
                if (state.TryResolveAddress(intrSret, out var intrSretAddr) && intrSretAddr.IsFrame)
                {
                    escapedFrameSlots.Add((intrSretAddr.RootId, intrSretAddr.Offset));
                }
                else
                {
                    hasNonFrameOrIndirectWrite = true;
                }
            }

            if (TryExtractBlockMemoryOp(inner, out var memDest, out _, out _))
            {
                if (state.TryResolveAddress(memDest, out var memAddr) && memAddr.IsFrame)
                {
                    escapedFrameSlots.Add((memAddr.RootId, memAddr.Offset));
                }
                else
                {
                    hasNonFrameOrIndirectWrite = true;
                }
            }

            if (inner is SemanticExpression.Call innerCall && !KnownPureCalls.IsPure(innerCall))
            {
                for (var i = 0; i < innerCall.Arguments.Length; i++)
                {
                    var paramType = !innerCall.ParameterTypes.IsDefaultOrEmpty && i < innerCall.ParameterTypes.Length
                        ? innerCall.ParameterTypes[i]
                        : null;
                    if (IsUnresolvedMutatingPointerArg(innerCall.Arguments[i], paramType, state))
                    {
                        hasUnresolvedMutatingPointerArg = true;
                    }
                }

                if (innerCall.Receiver is { } recv && IsUnresolvedMutatingPointerArg(recv, null, state))
                {
                    hasUnresolvedMutatingPointerArg = true;
                }
            }
            else if (inner is SemanticExpression.NewObject innerNew && !KnownPureCalls.IsPure(innerNew))
            {
                for (var i = 0; i < innerNew.Arguments.Length; i++)
                {
                    var paramType = !innerNew.ParameterTypes.IsDefaultOrEmpty && i < innerNew.ParameterTypes.Length
                        ? innerNew.ParameterTypes[i]
                        : null;
                    if (IsUnresolvedMutatingPointerArg(innerNew.Arguments[i], paramType, state))
                    {
                        hasUnresolvedMutatingPointerArg = true;
                    }
                }
            }
            else if (inner is SemanticExpression.RuntimeIntrinsic
                {
                    Kind: SemanticIntrinsicKind.CallUnknown or SemanticIntrinsicKind.CallIndirect
                } innerIntr)
            {
                foreach (var arg in innerIntr.Arguments)
                {
                    if (IsUnresolvedMutatingPointerArg(arg, null, state))
                    {
                        hasUnresolvedMutatingPointerArg = true;
                    }
                }
            }
        }
    }

    private static bool IsCompatibleFrameSlotStore(
        SemanticExpression storedValue,
        TypeConstraint slotType,
        int slotWidth,
        JointAnalysisState state)
    {
        var pointerSize = state.AbiDescriptor.PointerSize;
        var normSlot = NormalizeSlotScalarType(slotType, pointerSize);
        var normVal = NormalizeSlotScalarType(storedValue.Type, pointerSize);

        if (normSlot is TypeConstraint.Integer { Width: 1 })
        {
            if (storedValue is SemanticExpression.Constant { Value: var rawConst })
            {
                if (rawConst is bool)
                {
                    return normVal is TypeConstraint.Integer { Width: 1 } or TypeConstraint.Unknown;
                }

                return rawConst is not (float or double)
                    && normVal is TypeConstraint.Integer or TypeConstraint.Unknown
                    && SemanticConstants.TryInt64(storedValue, out var constVal)
                    && (constVal == 0 || constVal == 1);
            }

            return normVal is TypeConstraint.Integer { Width: 1 };
        }

        if (normSlot is TypeConstraint.Float { Width: var slotFloatBits })
        {
            return normVal is TypeConstraint.Float { Width: var valFloatBits }
                && valFloatBits == slotFloatBits;
        }

        if (normSlot is TypeConstraint.Integer { Width: var slotIntBits })
        {
            if (storedValue is SemanticExpression.Constant { Value: var rawConst })
            {
                return rawConst is not (float or double)
                    && normVal is TypeConstraint.Integer or TypeConstraint.Unknown
                    && SemanticConstants.TryInt64(storedValue, out _);
            }

            if (normVal is TypeConstraint.Integer { Width: var valIntBits })
            {
                return valIntBits >= 8 && valIntBits == slotIntBits;
            }

            if (normVal is TypeConstraint.Enum { Underlying.Width: > 0 and var enumBits })
            {
                return Math.Max(1, (enumBits + 7) / 8) == slotWidth && slotWidth >= 4;
            }

            return false;
        }

        return false;
    }

    private static bool IsUnresolvedMutatingPointerArg(
        SemanticExpression arg,
        TypeConstraint? paramType,
        JointAnalysisState state)
    {
        if (state.TryResolveAddress(arg, out var resolved) && resolved.Kind != LinearAddressKind.Unknown)
        {
            return false;
        }

        return IsPointerByRefOrUnknownType(arg.Type)
            || ContainsPointerOrByRefOrUnknownAccess(arg)
            || (paramType is not null && IsPointerByRefOrUnknownType(paramType));
    }

    private static bool IsCompatibleFrameSlotLoad(
        SemanticExpression.RuntimeIntrinsic load,
        TypeConstraint slotType,
        int slotWidth,
        JointAnalysisState state)
    {
        if (load.Kind != SemanticIntrinsicKind.LoadUnknown)
        {
            return false;
        }

        if (load.AccessWidth > 0 && load.AccessWidth != slotWidth)
        {
            return false;
        }

        if (load.Type is TypeConstraint.Unknown)
        {
            return load.AccessWidth == slotWidth;
        }

        var loadTypeWidth = InferStructureReturnByteWidth(
            load.Type,
            state.Fields,
            state.Method.Method.DeclaringType,
            state.AbiDescriptor.PointerSize);
        if (loadTypeWidth is not (> 0 and var actualLoadWidth) || actualLoadWidth != slotWidth)
        {
            return false;
        }

        var pointerSize = state.AbiDescriptor.PointerSize;
        var normSlot = NormalizeSlotScalarType(slotType, pointerSize);
        var normLoad = NormalizeSlotScalarType(load.Type, pointerSize);

        if (normSlot is TypeConstraint.Integer { Width: 1 })
        {
            return normLoad is TypeConstraint.Integer { Width: 1 };
        }

        if (normSlot is TypeConstraint.Float { Width: var slotFloatBits })
        {
            return normLoad is TypeConstraint.Float { Width: var loadFloatBits } && loadFloatBits == slotFloatBits;
        }

        if (normSlot is TypeConstraint.Integer { Width: var slotIntBits })
        {
            if (normLoad is TypeConstraint.Integer { Width: var loadIntBits })
            {
                return loadIntBits == slotIntBits;
            }

            if (normLoad is TypeConstraint.Enum { Underlying.Width: > 0 and var enumBits })
            {
                return Math.Max(1, (enumBits + 7) / 8) == slotWidth && slotWidth >= 4;
            }
        }

        return false;
    }

    private static TypeConstraint NormalizeSlotScalarType(TypeConstraint type, int pointerSize) => type switch
    {
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } } => new TypeConstraint.Integer(1, Signedness.Unsigned, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Byte" } } => new TypeConstraint.Integer(8, Signedness.Unsigned, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "SByte" } } => new TypeConstraint.Integer(8, Signedness.Signed, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int16" } } => new TypeConstraint.Integer(16, Signedness.Signed, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "UInt16" or "Char" } } => new TypeConstraint.Integer(16, Signedness.Unsigned, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int32" } } => new TypeConstraint.Integer(32, Signedness.Signed, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "UInt32" } } => new TypeConstraint.Integer(32, Signedness.Unsigned, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Single" } } => new TypeConstraint.Float(32, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int64" } } => new TypeConstraint.Integer(64, Signedness.Signed, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "UInt64" } } => new TypeConstraint.Integer(64, Signedness.Unsigned, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Double" } } => new TypeConstraint.Float(64, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "IntPtr" or "UIntPtr" } } => new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, type.Evidence),
        _ => type
    };
}
