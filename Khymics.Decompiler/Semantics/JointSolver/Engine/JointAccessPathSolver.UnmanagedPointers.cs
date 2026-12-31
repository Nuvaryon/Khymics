using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using System.Collections.Immutable;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static partial class JointAccessPathSolver
{
    public static SemanticMethod MaterializePinnedDataPointers(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null,
        IAbiLayoutClassifier? abi = null) =>
        UnmanagedPointerMaterializer.Apply(method, lookup, abi);

    public static SemanticMethod LowerUnmanagedMemoryAccesses(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null,
        IAbiLayoutClassifier? abi = null) =>
        UnmanagedPointerMaterializer.LowerUnmanagedMemoryAccesses(method, lookup, abi);

    public static SemanticMethod LowerDynamicBlockMemoryCalls(
        SemanticMethod method,
        out int folded,
        IInstanceFieldLookup? lookup = null) =>
        UnmanagedPointerMaterializer.LowerDynamicBlockMemoryCalls(method, out folded, lookup);

    public static SemanticMethod LowerLocAlloc(SemanticMethod method, out int folded) =>
        UnmanagedPointerMaterializer.LowerLocAlloc(method, out folded);

    /// <summary>
    /// ECMA-335 / Roslyn 非托管指针数据入口与裸指针内存访问的统一语义模型：
    /// <ol>
    ///   <li><c>fixed (T* p = arr)</c>（<c>arr + 32</c>，<c>kIl2CppSizeOfArray = 32</c>）→ <c>(byte*)Unsafe.AsPointer&lt;T&gt;(ref arr[0])</c>；</li>
    ///   <li><c>fixed (char* p = str)</c>（<c>str + RuntimeHelpers.OffsetToStringData</c>）→ <c>(byte*)Unsafe.AsPointer&lt;char&gt;(ref MemoryMarshal.GetReference&lt;char&gt;(MemoryExtensions.AsSpan(str)))</c>；</li>
    ///   <li>在全部托管字段/数组/帧变量恢复完成之后，对明确源自非托管指针（<c>void*</c> / <c>T*</c> / <c>IntPtr</c> / <c>UIntPtr</c> / <c>GCHandle.AddrOfPinnedObject()</c> / <c>Unsafe.AsPointer</c>）
    ///       的剩余裸访存（<c>load.unknown</c>、<c>store.unknown</c>、<c>arm64.store_writeback</c>、32/16 字节 <c>load.compound</c>+<c>store.compound</c>），
    ///       按 ECMA-335 <c>ldind.*</c> / <c>stind.*</c> / <c>cpblk</c> 精确降为 <c>*(T*)addr</c> / <c>Unsafe.CopyBlockUnaligned</c> 与指针加法。</li>
    /// </ol>
    /// </summary>
    private static class UnmanagedPointerMaterializer
    {
        private readonly record struct CoreLibTypes(
            string CoreLib,
            TypeKey UnsafeTypeKey,
            TypeKey MemoryMarshalTypeKey,
            TypeKey MemoryExtensionsTypeKey,
            TypeKey CharKey,
            TypeKey ReadOnlySpanCharKey)
        {
            public static CoreLibTypes For(string coreLib)
            {
                var charKey = new TypeKey(coreLib, "System", "Char");
                return new CoreLibTypes(
                    coreLib,
                    new TypeKey(coreLib, "System.Runtime.CompilerServices", "Unsafe"),
                    new TypeKey(coreLib, "System.Runtime.InteropServices", "MemoryMarshal"),
                    new TypeKey(coreLib, "System", "MemoryExtensions"),
                    charKey,
                    new TypeKey(coreLib, "System", "ReadOnlySpan`1", [charKey]));
            }
        }

        public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup = null, IAbiLayoutClassifier? abi = null)
        {
            ArgumentNullException.ThrowIfNull(method);
            var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup, abi);
            var arrayHeaderBytes = ManagedArrayType.LayoutFor(pointerSize).VectorOffset;
            var core = CoreLibTypes.For(SemanticLayoutHelper.CoreLibAssembly(method, lookup));
            var usedAsManagedArray = CollectManagedArrayLocals(method);
            var offsetToStringDataLocals = CollectOffsetToStringDataLocals(method);
            var arrayRootStatus = CollectArrayRootStatus(method);
            var unmanagedConsumers = CollectUnmanagedConsumerLocals(method);
            var context = method.Method.DeclaringType;
            var changed = false;
            var blocks = new List<SemanticBlock>(method.Blocks.Count);
            foreach (var block in method.Blocks)
            {
                var blockChanged = false;
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                foreach (var statement in block.Statements)
                {
                    var blockedTarget = statement is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                        && usedAsManagedArray.Contains(target.Id);
                    var containsSpanInsert = SemanticExpressionWalk.All(statement).Any(expr =>
                        expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: RegisterLanes.Insert,
                            Type: TypeConstraint.ManagedValue { Type: var spanType }
                        } && SemanticLoweringSession.IsSpanLike(spanType));
                    var targetIsUnmanagedConsumer = statement is SemanticStatement.Assign { Target: SemanticExpression.Local dst }
                        && unmanagedConsumers.Contains(dst.Id);
                    var stmtIsUnmanagedConsumer = targetIsUnmanagedConsumer || StatementConsumesUnmanagedPointer(statement);
                    var rewritten = blockedTarget || containsSpanInsert
                        ? statement
                        : SemanticExpressionRewrite.Statement(statement, expr =>
                            RewriteExpression(expr, offsetToStringDataLocals, arrayRootStatus, stmtIsUnmanagedConsumer, lookup, context, arrayHeaderBytes, core));
                    blockChanged |= !ReferenceEquals(rewritten, statement);
                    statements.Add(rewritten);
                }

                if (blockChanged)
                {
                    changed = true;
                    blocks.Add(block with { Statements = statements.ToImmutable() });
                }
                else
                {
                    blocks.Add(block);
                }
            }

            return changed ? SemanticReachability.WithBlocks(method, blocks) : method;
        }

        /// <summary>
        /// 在 <see cref="UnmanagedPointerTyping.Apply"/> 之后运行：对明确源自非托管指针（<c>void*</c>/<c>T*</c>/<c>IntPtr</c>/<c>UIntPtr</c>/固定对象地址）
        /// 的指针局部和表达式，把剩余的 <c>arm64.store_writeback</c>、<c>load.unknown</c>、<c>store.unknown</c> 与 32/16 字节块拷贝
        /// 还原为标准 C# 指针运算 / 解引用 / <c>Unsafe.CopyBlockUnaligned</c>。
        /// </summary>
        public static SemanticMethod LowerUnmanagedMemoryAccesses(SemanticMethod method, IInstanceFieldLookup? lookup = null, IAbiLayoutClassifier? abi = null)
        {
            ArgumentNullException.ThrowIfNull(method);
            var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup, abi);
            var core = CoreLibTypes.For(SemanticLayoutHelper.CoreLibAssembly(method, lookup));
            var pointerLocals = CollectUnmanagedPointerLocals(method);
            var nullArmPointers = CollectNullArmPointerBlocks(method, pointerLocals);
            var expectedUseTypes = CollectExpectedUseTypes(method, lookup);
            var context = method.Method.DeclaringType;
            var changed = false;
            var retypedLocals = new Dictionary<int, TypeConstraint>();
            var loweredCompoundSources = new HashSet<int>();
            Dictionary<int, int>? lazyLocalUseCounts = null;
            var blocks = new List<SemanticBlock>(method.Blocks.Count);

            foreach (var block in method.Blocks)
            {
                var stmts = block.Statements;
                var blockChanged = false;
                var hasNullArmPointer = nullArmPointers.Contains(block.Id);
                var compoundLoads = new Dictionary<int, (SemanticExpression BasePtr, SemanticExpression? Offset, int AccessWidth)>();

                // 第 1 步：识别非托管指针上的 32 字节（一对 load.compound 0/16 + store.compound）或 16 字节块拷贝 → Unsafe.CopyBlockUnaligned。
                var consumed = new HashSet<int>();
                var replacements = new Dictionary<int, SemanticStatement>();

                for (var i = 0; i < stmts.Length; i++)
                {
                    if (stmts[i] is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local lr,
                            Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: { Length: 1 or 2 } cArgs } cLoad
                        })
                    {
                        var cPtr0 = IsUnmanagedPointerExpr(cArgs[0], pointerLocals);
                        var cPtr1 = !cPtr0 && cArgs.Length == 2 && IsUnmanagedPointerExpr(cArgs[1], pointerLocals);
                        if (cPtr0 || cPtr1)
                        {
                            compoundLoads[lr.Id] = (cPtr0 ? cArgs[0] : cArgs[1], cArgs.Length == 2 ? (cPtr0 ? cArgs[1] : cArgs[0]) : null, cLoad.AccessWidth);
                        }
                    }

                    if (stmts[i] is SemanticStatement.StoreIntrinsic { Name: "store.compound", Arguments: [SemanticExpression.Local v0, SemanticExpression.Local v1, var dst] } store
                        && IsUnmanagedPointerExpr(dst, pointerLocals)
                        && (lazyLocalUseCounts ??= CountLocalUses(method)).GetValueOrDefault(v0.Id) == 1
                        && lazyLocalUseCounts.GetValueOrDefault(v1.Id) == 1
                        && FindCompoundLoadInBlock(stmts, i, v0.Id, pointerLocals, out var idx0, out var src0, out var off0)
                        && FindCompoundLoadInBlock(stmts, i, v1.Id, pointerLocals, out var idx1, out var src1, out var off1)
                        && SemanticDefinitions.StructurallyEqual(src0, src1)
                        && off0 == 0 && off1 == 16
                        && IsRangeFreeOfAliasingWrites(stmts, Math.Min(idx0, idx1), i, idx0, idx1, src0))
                    {
                        consumed.Add(idx0);
                        consumed.Add(idx1);
                        replacements[i] = MakeCopyBlockUnaligned(dst, src0, 32, store.Evidence, core);
                        blockChanged = true;
                    }
                }

                // 统计同块中成对 load.unknown -> store.unknown 的宽度互相推断（如 ldrb / strb 其中一侧没带 AccessWidth）；
                // 若同一 valLoc 被用于不同宽度的存储或被写入，记为 -1 失效，避免最后一次覆盖前面。
                var inferredLoadWidth = new Dictionary<int, int>();
                for (var i = 0; i < stmts.Length; i++)
                {
                    if (stmts[i] is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: [SemanticExpression.Local valLoc, var dst, ..] } st
                        && st.AccessWidth is 1 or 2 or 4 or 8
                        && IsUnmanagedPointerExpr(dst, pointerLocals))
                    {
                        inferredLoadWidth[valLoc.Id] = inferredLoadWidth.TryGetValue(valLoc.Id, out var prev)
                            ? (prev == st.AccessWidth ? prev : -1)
                            : st.AccessWidth;
                    }
                }

                var outStmts = ImmutableArray.CreateBuilder<SemanticStatement>(stmts.Length);
                for (var i = 0; i < stmts.Length; i++)
                {
                    if (consumed.Contains(i))
                    {
                        continue;
                    }

                    if (replacements.TryGetValue(i, out var replacedStmt))
                    {
                        outStmts.Add(replacedStmt);
                        continue;
                    }

                    var current = stmts[i];

                    // 1) store.unknown(val, ptr [, off]) on unmanaged pointer → *(T*)addr = val
                    //    以及 fixed (T* p = arr) 空分支上 clang 把 (0 + idx) 折叠成裸整数地址 [idx] 的写：还原为 *((T*)((byte*)0 + idx)) = val。
                    if (current is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: { Length: 2 or 3 } storeArgs } storeStmt)
                    {
                        var ptrInArg1 = IsUnmanagedPointerExpr(storeArgs[1], pointerLocals);
                        var ptrInArg2 = !ptrInArg1 && storeArgs.Length == 3 && IsUnmanagedPointerExpr(storeArgs[2], pointerLocals);
                        var isUnmanaged = ptrInArg1 || ptrInArg2;
                        var storePtrArg = ptrInArg2 ? storeArgs[2] : storeArgs[1];
                        var storeOffArg = storeArgs.Length == 3 ? (ptrInArg2 ? storeArgs[1] : storeArgs[2]) : null;
                        var isNullBaseOffset = !isUnmanaged
                            && hasNullArmPointer
                            && IsNullBaseOffsetAddress(storeArgs[1], storeArgs.Length == 3 ? storeArgs[2] : null);
                        if (isUnmanaged || isNullBaseOffset)
                        {
                            var valExpr = RewriteUnmanagedExpr(storeArgs[0], pointerLocals, 0, null, compoundLoads, loweredCompoundSources, lookup, context);
                            var elemType = ResolveUnmanagedStoreElementType(storeStmt.AccessWidth, valExpr, stmts, i, storePtrArg, storeStmt.Evidence, lookup, context);
                            if (elemType is not null)
                            {
                                SemanticExpression addr;
                                if (isUnmanaged)
                                {
                                    addr = BuildPointerAddress(UnwrapPointerCast(storePtrArg, pointerLocals), storeOffArg, elemType, storeStmt.Evidence);
                                }
                                else
                                {
                                    var bytePtrType = new TypeConstraint.NativePointer(
                                        new TypeConstraint.Integer(8, Signedness.Unsigned, storeStmt.Evidence),
                                        MemoryRegion.UnknownHeap,
                                        storeStmt.Evidence);
                                    var nullBytePtr = new SemanticExpression.Unary(
                                        "cast",
                                        new SemanticExpression.Constant(0L, new TypeConstraint.Integer(64, Signedness.Signed, storeStmt.Evidence), storeStmt.Evidence),
                                        bytePtrType,
                                        storeStmt.Evidence);
                                    var offsetExpr = storeArgs.Length == 3
                                        ? new SemanticExpression.Binary("+", storeArgs[1], storeArgs[2], new TypeConstraint.Integer(64, Signedness.Signed, storeStmt.Evidence), storeStmt.Evidence)
                                        : storeArgs[1];
                                    addr = BuildPointerAddress(nullBytePtr, offsetExpr, elemType, storeStmt.Evidence);
                                }

                                var deref = new SemanticExpression.ArrayElement(
                                    addr,
                                    new SemanticExpression.Constant(0, new TypeConstraint.Integer(32, Signedness.Signed, storeStmt.Evidence), storeStmt.Evidence),
                                    elemType,
                                    storeStmt.Evidence);
                                current = new SemanticStatement.Assign(deref, valExpr, storeStmt.Evidence);
                                blockChanged = true;
                                outStmts.Add(current);
                                continue;
                            }
                        }
                    }

                    // 1b) store.compound(w0, w1, ptr [, off]) on unmanaged pointer → 两次 4/8 字节指针写（stp s0, s1 / stp w0, w1 / stp x0, x1）
                    if (current is SemanticStatement.StoreIntrinsic { Name: "store.compound", Arguments: { Length: 3 or 4 } pairArgs } pairStore
                        && IsUnmanagedPointerExpr(pairArgs[2], pointerLocals)
                        && TryLowerUnmanagedPairStore(pairStore, pairArgs, pointerLocals, lookup, context, core) is { Length: > 0 } loweredPair)
                    {
                        blockChanged = true;
                        foreach (var loweredStmt in loweredPair)
                        {
                            outStmts.Add(loweredStmt);
                        }

                        continue;
                    }

                    // 2) 语句内的 arm64.store_writeback(ptr, delta)、load.unknown(ptr [, off]) 与 load.compound_part(load.compound(ptr [, off]), lane)
                    var rawHintWidth = current is SemanticStatement.Assign { Target: SemanticExpression.Local targetLoc }
                        ? inferredLoadWidth.GetValueOrDefault(targetLoc.Id)
                        : 0;
                    var hintWidth = rawHintWidth > 0 ? rawHintWidth : 0;
                    TypeConstraint? expectedType = null;
                    if (current is SemanticStatement.Assign { Target: var assignTarget })
                    {
                        expectedType = assignTarget.Type is not TypeConstraint.Unknown
                            ? assignTarget.Type
                            : assignTarget is SemanticExpression.Local assignTargetLoc
                                ? expectedUseTypes.GetValueOrDefault(assignTargetLoc.Id)
                                : null;
                    }
                    else if (current is SemanticStatement.Return && method.ReturnType is not TypeConstraint.Unknown)
                    {
                        expectedType = method.ReturnType;
                    }

                    if (hintWidth == 0 && current is SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var loadBase, ..] } })
                    {
                        hintWidth = InferStrideWidth(stmts, i, loadBase);
                    }

                    var rewritten = RewriteUnmanagedStatement(
                        current,
                        pointerLocals,
                        hintWidth,
                        expectedType,
                        compoundLoads,
                        loweredCompoundSources,
                        lookup,
                        context);
                    if (!ReferenceEquals(rewritten, current))
                    {
                        if (rewritten is SemanticStatement.Assign
                            {
                                Target: SemanticExpression.Local { Type: TypeConstraint.Unknown } untypedTarget,
                                Value: SemanticExpression.ArrayElement { Type: var loweredType }
                            } retypedAssign
                            && loweredType is not TypeConstraint.Unknown)
                        {
                            rewritten = retypedAssign with { Target = untypedTarget with { Type = loweredType } };
                            retypedLocals[untypedTarget.Id] = loweredType;
                        }

                        blockChanged = true;
                    }

                    outStmts.Add(rewritten);
                }

                if (blockChanged)
                {
                    changed = true;
                    blocks.Add(block with { Statements = outStmts.ToImmutable() });
                }
                else
                {
                    blocks.Add(block);
                }
            }

            if (!changed)
            {
                return method;
            }

            var updated = SemanticReachability.WithBlocks(method, blocks);
            if (loweredCompoundSources.Count > 0)
            {
                var remainingUses = CountLocalUses(updated);
                var deadSources = loweredCompoundSources.Where(id => remainingUses.GetValueOrDefault(id) == 0).ToHashSet();
                if (deadSources.Count > 0)
                {
                    updated = SemanticReachability.WithBlocks(
                        updated,
                        updated.Blocks.Select(b => b with
                        {
                            Statements = [.. b.Statements.Where(s => !(s is SemanticStatement.Assign { Target: SemanticExpression.Local loc } && deadSources.Contains(loc.Id)))]
                        }));
                }
            }

            if (retypedLocals.Count > 0)
            {
                updated = SemanticReachability.WithBlocks(
                    updated,
                    updated.Blocks.Select(b => b with
                    {
                        Statements = [.. b.Statements.Select(s => SemanticExpressionRewrite.Statement(
                            s,
                            expr => expr is SemanticExpression.Local { Type: TypeConstraint.Unknown } loc
                                && retypedLocals.TryGetValue(loc.Id, out var resolved)
                                    ? loc with { Type = resolved }
                                    : expr))]
                    }));
            }

            return updated;
        }

        private static bool IsRangeFreeOfAliasingWrites(
            ImmutableArray<SemanticStatement> statements,
            int startIndex,
            int endIndex,
            int loadIdx0,
            int loadIdx1,
            SemanticExpression srcPointer)
        {
            var srcLocals = SemanticExpressionWalk.All(srcPointer).OfType<SemanticExpression.Local>().Select(l => l.Id).ToHashSet();
            var srcParams = SemanticExpressionWalk.All(srcPointer).OfType<SemanticExpression.Parameter>().Select(p => p.Index).ToHashSet();
            for (var j = startIndex + 1; j < endIndex; j++)
            {
                if (j == loadIdx0 || j == loadIdx1)
                {
                    continue;
                }

                var between = statements[j];
                if (between is SemanticStatement.StoreIntrinsic or SemanticStatement.MemoryFence or SemanticStatement.Throw)
                {
                    return false;
                }

                if (between is SemanticStatement.Assign assign)
                {
                    if (assign.Target is SemanticExpression.Local wl)
                    {
                        if (srcLocals.Contains(wl.Id))
                        {
                            return false;
                        }
                    }
                    else if (assign.Target is SemanticExpression.Parameter wp)
                    {
                        if (srcParams.Contains(wp.Index))
                        {
                            return false;
                        }
                    }
                    else
                    {
                        // 字段 / 数组元素 / 解引用写可能与源缓冲区别名。
                        return false;
                    }
                }

                if (SemanticExpressionWalk.Roots(between).Any(EvaluationEffects.WritesMemory))
                {
                    return false;
                }
            }

            return true;
        }

        private static SemanticStatement RewriteUnmanagedStatement(
            SemanticStatement statement,
            HashSet<int> pointerLocals,
            int hintWidth,
            TypeConstraint? expectedType,
            Dictionary<int, (SemanticExpression BasePtr, SemanticExpression? Offset, int AccessWidth)> compoundLoads,
            HashSet<int> loweredCompoundSources,
            IInstanceFieldLookup? lookup,
            TypeKey context) =>
            statement switch
            {
                SemanticStatement.Assign assign =>
                    (RewriteUnmanagedTree(assign.Target, pointerLocals, 0, null, compoundLoads, loweredCompoundSources, lookup, context),
                     RewriteUnmanagedTree(assign.Value, pointerLocals, hintWidth, expectedType, compoundLoads, loweredCompoundSources, lookup, context))
                        is var (t, v) && ReferenceEquals(t, assign.Target) && ReferenceEquals(v, assign.Value)
                            ? statement
                            : assign with { Target = t, Value = v },
                SemanticStatement.Return { Value: { } returned } ret =>
                    RewriteUnmanagedTree(returned, pointerLocals, hintWidth, expectedType, compoundLoads, loweredCompoundSources, lookup, context)
                        is var v && ReferenceEquals(v, returned)
                            ? statement
                            : ret with { Value = v },
                SemanticStatement.Expression exprStmt =>
                    RewriteUnmanagedTree(exprStmt.Value, pointerLocals, hintWidth, null, compoundLoads, loweredCompoundSources, lookup, context)
                        is var v && ReferenceEquals(v, exprStmt.Value)
                            ? statement
                            : exprStmt with { Value = v },
                SemanticStatement.ConditionalBranch cond =>
                    RewriteUnmanagedTree(cond.Condition, pointerLocals, 0, null, compoundLoads, loweredCompoundSources, lookup, context)
                        is var c && ReferenceEquals(c, cond.Condition)
                            ? statement
                            : cond with { Condition = c },
                SemanticStatement.Throw thrown =>
                    RewriteUnmanagedTree(thrown.Value, pointerLocals, 0, null, compoundLoads, loweredCompoundSources, lookup, context)
                        is var v && ReferenceEquals(v, thrown.Value)
                            ? statement
                            : thrown with { Value = v },
                _ => SemanticExpressionRewrite.Statement(
                    statement,
                    expr => RewriteUnmanagedExpr(expr, pointerLocals, hintWidth, expectedType, compoundLoads, loweredCompoundSources, lookup, context))
            };

        /// <summary>
        /// 自顶向下传递 <c>NewObject</c> / <c>Call</c> 形参期望类型后再改写子表达式，确保内嵌在
        /// <c>return new Vector3(load.compound_part(lr, 0), …)</c> 里的非托管指针读看到精确的 <c>float</c> 消费类型而非外层的 <c>Vector3</c>。
        /// </summary>
        private static SemanticExpression RewriteUnmanagedTree(
            SemanticExpression expression,
            HashSet<int> pointerLocals,
            int hintWidth,
            TypeConstraint? expectedType,
            Dictionary<int, (SemanticExpression BasePtr, SemanticExpression? Offset, int AccessWidth)> compoundLoads,
            HashSet<int> loweredCompoundSources,
            IInstanceFieldLookup? lookup,
            TypeKey context)
        {
            switch (expression)
            {
                case SemanticExpression.NewObject created when !created.Arguments.IsDefaultOrEmpty:
                {
                    var paramTypes = ResolveNewObjectParamTypes(created, lookup, context);
                    ImmutableArray<SemanticExpression>.Builder? builder = null;
                    for (var idx = 0; idx < created.Arguments.Length; idx++)
                    {
                        var arg = created.Arguments[idx];
                        var argExpected = !paramTypes.IsDefaultOrEmpty && idx < paramTypes.Length ? paramTypes[idx] : null;
                        var rewrittenArg = RewriteUnmanagedTree(arg, pointerLocals, 0, argExpected, compoundLoads, loweredCompoundSources, lookup, context);
                        if (!ReferenceEquals(rewrittenArg, arg))
                        {
                            builder ??= created.Arguments.ToBuilder();
                            builder[idx] = rewrittenArg;
                        }
                    }

                    return builder is null ? created : created with { Arguments = builder.ToImmutable() };
                }
                case SemanticExpression.Call call:
                {
                    var receiver = call.Receiver is null ? null : RewriteUnmanagedTree(call.Receiver, pointerLocals, 0, null, compoundLoads, loweredCompoundSources, lookup, context);
                    var sret = call.StructureReturn is null ? null : RewriteUnmanagedTree(call.StructureReturn, pointerLocals, 0, null, compoundLoads, loweredCompoundSources, lookup, context);
                    var hidden = call.HiddenMethodInfo is null ? null : RewriteUnmanagedTree(call.HiddenMethodInfo, pointerLocals, 0, null, compoundLoads, loweredCompoundSources, lookup, context);
                    ImmutableArray<SemanticExpression>.Builder? builder = null;
                    for (var idx = 0; idx < call.Arguments.Length; idx++)
                    {
                        var arg = call.Arguments[idx];
                        var argExpected = !call.ParameterTypes.IsDefaultOrEmpty && idx < call.ParameterTypes.Length ? call.ParameterTypes[idx] : null;
                        var rewrittenArg = RewriteUnmanagedTree(arg, pointerLocals, 0, argExpected, compoundLoads, loweredCompoundSources, lookup, context);
                        if (!ReferenceEquals(rewrittenArg, arg))
                        {
                            builder ??= call.Arguments.ToBuilder();
                            builder[idx] = rewrittenArg;
                        }
                    }

                    return builder is null
                        && ReferenceEquals(receiver, call.Receiver)
                        && ReferenceEquals(sret, call.StructureReturn)
                        && ReferenceEquals(hidden, call.HiddenMethodInfo)
                            ? call
                            : call with
                            {
                                Receiver = receiver,
                                Arguments = builder is null ? call.Arguments : builder.ToImmutable(),
                                StructureReturn = sret,
                                HiddenMethodInfo = hidden
                            };
                }
                case SemanticExpression.Binary bin:
                {
                    // 同宽整数的相等比较按位判断。让未定符号的读沿用另一侧符号，
                    // 否则 C# 的 int == uint 会提升到 long，最高位为 1 时相同的位模式会被判为不等。
                    TypeConstraint? EqualityType(SemanticExpression read, SemanticExpression other) =>
                        bin.Operator is "==" or "!="
                        && read is SemanticExpression.RuntimeIntrinsic
                            { Name: "load.unknown", Type: TypeConstraint.Integer { Signedness: Signedness.Unknown } integer }
                        && other.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned or Signedness.Signed } known
                        && integer.Width == known.Width && integer.Width is 8 or 16 or 32 or 64
                            ? integer with { Signedness = known.Signedness }
                            : null;
                    var left = RewriteUnmanagedTree(bin.Left, pointerLocals, 0, EqualityType(bin.Left, bin.Right), compoundLoads, loweredCompoundSources, lookup, context);
                    var right = RewriteUnmanagedTree(bin.Right, pointerLocals, 0, EqualityType(bin.Right, bin.Left), compoundLoads, loweredCompoundSources, lookup, context);
                    return ReferenceEquals(left, bin.Left) && ReferenceEquals(right, bin.Right)
                        ? bin
                        : bin with { Left = left, Right = right };
                }
                case SemanticExpression.Unary unary:
                {
                    var innerExpected = unary.Operator == "cast" ? unary.Type : null;
                    var operand = RewriteUnmanagedTree(unary.Operand, pointerLocals, 0, innerExpected, compoundLoads, loweredCompoundSources, lookup, context);
                    return ReferenceEquals(operand, unary.Operand) ? unary : unary with { Operand = operand };
                }
                case SemanticExpression.Field field when field.Receiver is not null:
                {
                    var recv = RewriteUnmanagedTree(field.Receiver, pointerLocals, 0, null, compoundLoads, loweredCompoundSources, lookup, context);
                    return ReferenceEquals(recv, field.Receiver) ? field : field with { Receiver = recv };
                }
                case SemanticExpression.ArrayElement elem:
                {
                    var arr = RewriteUnmanagedTree(elem.Array, pointerLocals, 0, null, compoundLoads, loweredCompoundSources, lookup, context);
                    var idx = RewriteUnmanagedTree(elem.Index, pointerLocals, 0, null, compoundLoads, loweredCompoundSources, lookup, context);
                    var sec = elem.Second is null ? null : RewriteUnmanagedTree(elem.Second, pointerLocals, 0, null, compoundLoads, loweredCompoundSources, lookup, context);
                    return ReferenceEquals(arr, elem.Array) && ReferenceEquals(idx, elem.Index) && ReferenceEquals(sec, elem.Second)
                        ? elem
                        : elem with { Array = arr, Index = idx, Second = sec };
                }
                case SemanticExpression.RuntimeIntrinsic intrinsic:
                {
                    var direct = RewriteUnmanagedExpr(intrinsic, pointerLocals, hintWidth, expectedType, compoundLoads, loweredCompoundSources, lookup, context);
                    if (!ReferenceEquals(direct, intrinsic))
                    {
                        return direct;
                    }

                    ImmutableArray<SemanticExpression>.Builder? builder = null;
                    for (var idx = 0; idx < intrinsic.Arguments.Length; idx++)
                    {
                        var arg = intrinsic.Arguments[idx];
                        var rewrittenArg = RewriteUnmanagedTree(arg, pointerLocals, 0, null, compoundLoads, loweredCompoundSources, lookup, context);
                        if (!ReferenceEquals(rewrittenArg, arg))
                        {
                            builder ??= intrinsic.Arguments.ToBuilder();
                            builder[idx] = rewrittenArg;
                        }
                    }

                    if (builder is null)
                    {
                        return intrinsic;
                    }

                    var updated = intrinsic with { Arguments = builder.ToImmutable() };
                    return RewriteUnmanagedExpr(updated, pointerLocals, hintWidth, expectedType, compoundLoads, loweredCompoundSources, lookup, context);
                }
                default:
                    return expression;
            }
        }

        private static SemanticExpression RewriteUnmanagedExpr(
            SemanticExpression expression,
            HashSet<int> pointerLocals,
            int hintWidth,
            TypeConstraint? expectedType = null,
            Dictionary<int, (SemanticExpression BasePtr, SemanticExpression? Offset, int AccessWidth)>? compoundLoads = null,
            HashSet<int>? loweredCompoundSources = null,
            IInstanceFieldLookup? lookup = null,
            TypeKey context = default)
        {
            if (expression is SemanticExpression.NewObject created && !created.Arguments.IsDefaultOrEmpty)
            {
                var paramTypes = ResolveNewObjectParamTypes(created, lookup, context);
                if (!paramTypes.IsDefaultOrEmpty)
                {
                    ImmutableArray<SemanticExpression>.Builder? builder = null;
                    for (var idx = 0; idx < created.Arguments.Length && idx < paramTypes.Length; idx++)
                    {
                        var arg = created.Arguments[idx];
                        var rewrittenArg = RewriteUnmanagedExpr(arg, pointerLocals, hintWidth, paramTypes[idx], compoundLoads, loweredCompoundSources, lookup, context);
                        if (!ReferenceEquals(rewrittenArg, arg))
                        {
                            builder ??= created.Arguments.ToBuilder();
                            builder[idx] = rewrittenArg;
                        }
                    }

                    if (builder is not null)
                    {
                        return created with { Arguments = builder.ToImmutable() };
                    }
                }
            }

            if (expression is SemanticExpression.Call call && !call.Arguments.IsDefaultOrEmpty && !call.ParameterTypes.IsDefaultOrEmpty)
            {
                ImmutableArray<SemanticExpression>.Builder? builder = null;
                for (var idx = 0; idx < call.Arguments.Length && idx < call.ParameterTypes.Length; idx++)
                {
                    var arg = call.Arguments[idx];
                    var rewrittenArg = RewriteUnmanagedExpr(arg, pointerLocals, hintWidth, call.ParameterTypes[idx], compoundLoads, loweredCompoundSources, lookup, context);
                    if (!ReferenceEquals(rewrittenArg, arg))
                    {
                        builder ??= call.Arguments.ToBuilder();
                        builder[idx] = rewrittenArg;
                    }
                }

                if (builder is not null)
                {
                    return call with { Arguments = builder.ToImmutable() };
                }
            }

            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.store_writeback" or "arm64.load_writeback" or "arm64.address_writeback",
                    Arguments: [var wbBase, var wbDelta]
                } writeback
                && IsUnmanagedPointerExpr(wbBase, pointerLocals))
            {
                return new SemanticExpression.Binary("+", wbBase, wbDelta, writeback.Type, writeback.Evidence);
            }

            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [SemanticExpression.Local compoundLocal, var laneArg]
                } part
                && compoundLoads is not null
                && compoundLoads.TryGetValue(compoundLocal.Id, out var cLoad)
                && SemanticConstants.TryInt64(laneArg, out var laneIndex)
                && laneIndex >= 0)
            {
                var effectiveType = part.Type is not TypeConstraint.Unknown ? part.Type : expectedType;
                var tw = effectiveType is not null ? WidthFromType(effectiveType, lookup, context) : 0;
                var laneWidth = part.AccessWidth is 1 or 2 or 4 or 8
                    ? part.AccessWidth
                    : tw is 1 or 2 or 4 or 8
                        ? tw
                        : hintWidth;
                if (laneWidth is 1 or 2 or 4 or 8)
                {
                    var elemType = ElementTypeForWidth(laneWidth, effectiveType, part.Evidence, lookup, context);
                    var laneDelta = laneIndex * laneWidth;
                    var totalOffset = AddByteOffset(cLoad.Offset, laneDelta, part.Evidence);
                    var addr = BuildPointerAddress(UnwrapPointerCast(cLoad.BasePtr, pointerLocals), totalOffset, elemType, part.Evidence);
                    loweredCompoundSources?.Add(compoundLocal.Id);
                    return new SemanticExpression.ArrayElement(
                        addr,
                        new SemanticExpression.Constant(0, new TypeConstraint.Integer(32, Signedness.Signed, part.Evidence), part.Evidence),
                        elemType,
                        part.Evidence);
                }
            }

            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown",
                    Arguments: { Length: 1 or 2 } loadArgs
                } load
                && (IsUnmanagedPointerExpr(loadArgs[0], pointerLocals)
                    || (loadArgs.Length == 2 && IsUnmanagedPointerExpr(loadArgs[1], pointerLocals))))
            {
                var ptrFirst = IsUnmanagedPointerExpr(loadArgs[0], pointerLocals);
                var ptrOperand = ptrFirst ? loadArgs[0] : loadArgs[1];
                var offOperand = loadArgs.Length == 2 ? (ptrFirst ? loadArgs[1] : loadArgs[0]) : null;
                var effectiveType = load.Type is not TypeConstraint.Unknown ? load.Type : expectedType;
                if (load.Type is TypeConstraint.Integer { Signedness: Signedness.Unknown } integer
                    && expectedType is TypeConstraint.Integer expected
                    && expected.Width == integer.Width && load.AccessWidth * 8 == integer.Width)
                    effectiveType = integer with { Signedness = expected.Signedness };
                var tw = effectiveType is not null ? WidthFromType(effectiveType, lookup, context) : 0;
                var width = load.AccessWidth is 1 or 2 or 4 or 8
                    ? load.AccessWidth
                    : tw > 0
                        ? tw
                        : hintWidth;
                if (width is 1 or 2 or 4 or 8
                    || (width > 0 && effectiveType is TypeConstraint.ManagedValue && UnmanagedPointerTyping.IsElement(effectiveType)))
                {
                    var unwrappedPtr = UnwrapPointerCast(ptrOperand, pointerLocals);
                    var elemHintType = effectiveType;
                    if (unwrappedPtr.Type is TypeConstraint.NativePointer { Pointee: { } ptrPointee }
                        && WidthFromType(ptrPointee, lookup, context) == width
                        && (elemHintType is null
                            || WidthFromType(elemHintType, lookup, context) != width
                            || (elemHintType is TypeConstraint.Integer { Signedness: Signedness.Unknown } && ptrPointee is TypeConstraint.Integer { IsCharacter: true })))
                    {
                        elemHintType = ptrPointee;
                    }

                    var elemType = ElementTypeForWidth(width, elemHintType, load.Evidence, lookup, context);
                    var addr = BuildPointerAddress(unwrappedPtr, offOperand, elemType, load.Evidence);
                    return new SemanticExpression.ArrayElement(
                        addr,
                        new SemanticExpression.Constant(0, new TypeConstraint.Integer(32, Signedness.Signed, load.Evidence), load.Evidence),
                        elemType,
                        load.Evidence);
                }
            }

            return expression;
        }

        private static ImmutableArray<TypeConstraint> ResolveNewObjectParamTypes(
            SemanticExpression.NewObject created,
            IInstanceFieldLookup? lookup,
            TypeKey context)
        {
            if (!created.ParameterTypes.IsDefaultOrEmpty)
            {
                return created.ParameterTypes;
            }

            if (lookup is null || created.Arguments.IsDefaultOrEmpty)
            {
                return default;
            }

            if (!created.Members.IsDefaultOrEmpty)
            {
                var members = ImmutableArray.CreateBuilder<TypeConstraint>(created.Arguments.Length);
                for (var i = 0; i < created.Arguments.Length; i++)
                {
                    if (i >= created.Members.Length
                        || lookup.FindInstanceFieldByName(created.ObjectType, created.Members[i].Name, context) is not { } memberField)
                    {
                        return default;
                    }

                    members.Add(memberField.Type);
                }

                return members.MoveToImmutable();
            }

            if ((lookup as IConstructorSignatureLookup)?.ConstructorParameterTypes(created.ObjectType, created.Arguments.Length) is { IsDefaultOrEmpty: false } ctorParams)
            {
                return ctorParams;
            }

            if (lookup is not IValueTypePartLookup parts
                || parts.FindInstanceFieldByLayoutIndex(created.ObjectType, created.Arguments.Length, context) is not null)
            {
                return default;
            }

            var builder = ImmutableArray.CreateBuilder<TypeConstraint>(created.Arguments.Length);
            for (var i = 0; i < created.Arguments.Length; i++)
            {
                if (parts.FindInstanceFieldByLayoutIndex(created.ObjectType, i, context) is not { } field)
                {
                    return default;
                }

                builder.Add(field.Type);
            }

            return builder.MoveToImmutable();
        }

        private static SemanticExpression? AddByteOffset(SemanticExpression? baseOffset, long delta, EvidenceSet evidence)
        {
            if (delta == 0)
            {
                return baseOffset;
            }

            if (baseOffset is null)
            {
                return new SemanticExpression.Constant(delta, new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence);
            }

            if (SemanticConstants.TryInt64(baseOffset, out var known))
            {
                var sum = known + delta;
                return sum == 0 ? null : new SemanticExpression.Constant(sum, new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence);
            }

            return new SemanticExpression.Binary(
                "+",
                baseOffset,
                new SemanticExpression.Constant(delta, new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence),
                new TypeConstraint.Integer(64, Signedness.Signed, evidence),
                evidence);
        }

        private static TypeConstraint? ResolveUnmanagedStoreElementType(
            int storeWidth,
            SemanticExpression valExpr,
            ImmutableArray<SemanticStatement> statements,
            int storeIndex,
            SemanticExpression storeBase,
            EvidenceSet evidence,
            IInstanceFieldLookup? lookup,
            TypeKey context)
        {
            // 非托管结构体值（如 RpcHeader / NetworkId / Vector3）直接按 *(T*)addr = val 写入。
            if (valExpr.Type is TypeConstraint.ManagedValue { Type: var valueType }
                && UnmanagedPointerTyping.IsElement(valExpr.Type)
                && lookup?.UnboxedInstanceSize(valueType, context) is > 0 and var valueSize
                && (storeWidth <= 0 || storeWidth == valueSize))
            {
                return valExpr.Type;
            }

            var width = InferAccessWidth(storeWidth, valExpr, statements, storeIndex, storeBase);
            return width is 1 or 2 or 4 or 8
                ? ElementTypeForWidth(width, valExpr.Type, evidence, lookup, context)
                : null;
        }

        private static Dictionary<int, TypeConstraint> CollectExpectedUseTypes(SemanticMethod method, IInstanceFieldLookup? lookup)
        {
            var context = method.Method.DeclaringType;
            var parts = lookup as IValueTypePartLookup;
            var candidates = new Dictionary<int, TypeConstraint?>();
            void Record(SemanticExpression expr, TypeConstraint expected)
            {
                if (expr is not SemanticExpression.Local { Type: TypeConstraint.Unknown } local
                    || expected is TypeConstraint.Unknown)
                {
                    return;
                }

                if (expected is not (TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.ManagedValue))
                {
                    return;
                }

                if (expected is TypeConstraint.ManagedValue && !UnmanagedPointerTyping.IsElement(expected))
                {
                    return;
                }

                if (!candidates.TryGetValue(local.Id, out var existing))
                {
                    candidates[local.Id] = expected;
                }
                else if (existing is not null && !TypeConstraintShape.Same(existing, expected))
                {
                    candidates[local.Id] = null;
                }
            }

            foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
            {
                if (stmt is SemanticStatement.Return { Value: { } returned } && method.ReturnType is not TypeConstraint.Unknown)
                {
                    Record(returned, method.ReturnType);
                }

                if (stmt is SemanticStatement.Assign { Target: var target, Value: var value } && target.Type is not TypeConstraint.Unknown)
                {
                    Record(value, target.Type);
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    switch (expr)
                    {
                        case SemanticExpression.Call { Arguments: var args, ParameterTypes: var paramTypes }
                            when !paramTypes.IsDefaultOrEmpty:
                            for (var i = 0; i < args.Length && i < paramTypes.Length; i++)
                            {
                                Record(args[i], paramTypes[i]);
                            }
                            break;
                        case SemanticExpression.NewObject { Arguments.IsDefaultOrEmpty: false } created:
                            var newObjParams = ResolveNewObjectParamTypes(created, lookup, context);
                            if (!newObjParams.IsDefaultOrEmpty)
                            {
                                for (var i = 0; i < created.Arguments.Length && i < newObjParams.Length; i++)
                                {
                                    Record(created.Arguments[i], newObjParams[i]);
                                }
                            }
                            break;
                        case SemanticExpression.Unary { Operator: "cast", Operand: var operand, Type: var castType }:
                            Record(operand, castType);
                            break;
                    }
                }
            }

            var result = new Dictionary<int, TypeConstraint>();
            foreach (var (id, type) in candidates)
            {
                if (type is not null)
                {
                    result[id] = type;
                }
            }

            return result;
        }

        /// <summary>
        /// 识别 <c>fixed (T* p = arr)</c> 编译出的零分支块：本块给某非托管指针局部 <c>p</c> 赋 <c>0/null</c> 并直接跳往汇合块 <c>J</c>，
        /// 而 <c>J</c> 的另一前驱块经 <c>p</c> 做非托管访存（如 <c>*(T*)(p + idx) = val</c>）。
        /// clang 在零分支上把 <c>0 + idx</c> 代数化简为裸位移 <c>[idx]</c>，据此安全还原回 <c>(byte*)0 + idx</c>。
        /// </summary>
        private static HashSet<int> CollectNullArmPointerBlocks(SemanticMethod method, HashSet<int> pointerLocals)
        {
            var result = new HashSet<int>();
            if (pointerLocals.Count == 0)
            {
                return result;
            }

            var byId = method.Blocks.ToDictionary(b => b.Id);
            var preds = new Dictionary<int, List<SemanticBlock>>();
            foreach (var block in method.Blocks)
            {
                if (block.Statements is [.., SemanticStatement.Branch { TargetBlock: var target }])
                {
                    if (!preds.TryGetValue(target, out var list))
                    {
                        preds[target] = list = [];
                    }

                    list.Add(block);
                }
            }

            // 若某块把非托管指针局部置 0/null 并跳往汇合块 J（直接或经单前驱 φ 边块 B -> Edge(p=0) -> J），
            // 且 J 的另一前驱块经该指针做非托管访存，则 B（以及置零块本身）均属于该 fixed 指针的空分支。
            foreach (var (_, siblings) in preds)
            {
                if (siblings.Count < 2)
                {
                    continue;
                }

                foreach (var edge in siblings)
                {
                    var zeroed = new HashSet<int>();
                    foreach (var stmt in edge.Statements)
                    {
                        if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                            && pointerLocals.Contains(target.Id)
                            && (value is SemanticExpression.Constant { Value: null }
                                || (SemanticConstants.TryInt64(value, out var zero) && zero == 0)))
                        {
                            zeroed.Add(target.Id);
                        }
                    }

                    if (zeroed.Count == 0)
                    {
                        continue;
                    }

                    var siblingUsesPointer = siblings.Any(other =>
                        other.Id != edge.Id
                        && other.Statements.Any(stmt =>
                            (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" }
                                || stmt is SemanticStatement.Assign { Target: SemanticExpression.ArrayElement })
                            && SemanticExpressionWalk.All(stmt).OfType<SemanticExpression.Local>().Any(loc => zeroed.Contains(loc.Id))));
                    if (!siblingUsesPointer)
                    {
                        continue;
                    }

                    result.Add(edge.Id);
                    // 若 edge 是纯 SSA φ 拷贝边块（只含局部赋值与结尾无条件跳转）且有唯一前驱 block，一并标记该前驱块。
                    if (preds.TryGetValue(edge.Id, out var edgePreds)
                        && edgePreds.Count == 1
                        && edge.Statements.Take(edge.Statements.Length - 1).All(s => s is SemanticStatement.Assign { Target: SemanticExpression.Local }))
                    {
                        result.Add(edgePreds[0].Id);
                    }
                }
            }

            return result;
        }

        private static bool IsNullBaseOffsetAddress(SemanticExpression address, SemanticExpression? extraOffset)
        {
            if (extraOffset is not null && !SemanticConstants.TryInt64(extraOffset, out _))
            {
                return false;
            }

            // 地址表达式本身必须是整数（如 `this.bufferIndex` 或 `(long)idx`；注意不能拒绝 `this.bufferIndex` 里的接收者 `this`），
            // 且不能含栈帧指针 `sp#`。
            return address.Type is TypeConstraint.Integer
                && !SemanticExpressionWalk.All(address).Any(node =>
                    node is SemanticExpression.Unknown { Reason: var reason } && reason.Contains("sp#"));
        }

        private static SemanticExpression BuildPointerAddress(
            SemanticExpression basePtr,
            SemanticExpression? offset,
            TypeConstraint elemType,
            EvidenceSet evidence)
        {
            var bytePtrType = new TypeConstraint.NativePointer(
                new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
                MemoryRegion.UnknownHeap,
                evidence);
            var typedPtrType = new TypeConstraint.NativePointer(elemType, MemoryRegion.UnknownHeap, evidence);

            SemanticExpression byteAddr;
            if (offset is null || (SemanticConstants.TryInt64(offset, out var zero) && zero == 0))
            {
                byteAddr = basePtr;
            }
            else
            {
                var baseAsByte = IsBytePointer(basePtr.Type)
                    ? basePtr
                    : new SemanticExpression.Unary("cast", basePtr, bytePtrType, evidence);
                byteAddr = new SemanticExpression.Binary("+", baseAsByte, offset, bytePtrType, evidence);
            }

            return byteAddr.Type is TypeConstraint.NativePointer { Pointee: { } existing } && TypeConstraintShape.Same(existing, elemType)
                ? byteAddr
                : new SemanticExpression.Unary("cast", byteAddr, typedPtrType, evidence);
        }

        private static bool IsBytePointer(TypeConstraint type) =>
            type is TypeConstraint.NativePointer { Pointee: TypeConstraint.Integer { Width: 8, Signedness: Signedness.Unsigned } };

        private static TypeConstraint ElementTypeForWidth(
            int width,
            TypeConstraint? hintType,
            EvidenceSet evidence,
            IInstanceFieldLookup? lookup = null,
            TypeKey context = default)
        {
            if (hintType is TypeConstraint.ManagedValue { Type: var vt }
                && UnmanagedPointerTyping.IsElement(hintType)
                && lookup?.UnboxedInstanceSize(vt, context) is > 0 and var vtSize
                && vtSize == width)
            {
                return hintType;
            }

            if (hintType is TypeConstraint.Integer { Width: var bits } hintedInt && bits == width * 8)
            {
                return hintedInt;
            }

            if (hintType is TypeConstraint.Enum { Underlying.Width: var enumBits } hintedEnum && enumBits == width * 8)
            {
                return hintedEnum;
            }

            return (width, hintType) switch
            {
                (4, TypeConstraint.Float { Width: 32 } f32) => f32,
                (8, TypeConstraint.Float { Width: 64 } f64) => f64,
                (1, _) => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
                (2, _) => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence),
                (4, _) => new TypeConstraint.Integer(32, Signedness.Unsigned, evidence),
                _ => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence)
            };
        }

        private static int WidthFromType(TypeConstraint type, IInstanceFieldLookup? lookup = null, TypeKey context = default) => type switch
        {
            TypeConstraint.Integer { Width: 8 } => 1,
            TypeConstraint.Integer { Width: 16 } => 2,
            TypeConstraint.Integer { Width: 32 } => 4,
            TypeConstraint.Integer { Width: 64 } => 8,
            TypeConstraint.Enum { Underlying.Width: var bits } when bits is 8 or 16 or 32 or 64 => bits / 8,
            TypeConstraint.Float { Width: 32 } => 4,
            TypeConstraint.Float { Width: 64 } => 8,
            TypeConstraint.ManagedValue { Type: var vt } when UnmanagedPointerTyping.IsElement(type) && lookup?.UnboxedInstanceSize(vt, context) is > 0 and var size => size,
            _ => 0
        };

        private static int InferAccessWidth(
            int storeWidth,
            SemanticExpression storedValue,
            ImmutableArray<SemanticStatement> statements,
            int storeIndex,
            SemanticExpression storeBase)
        {
            if (storeWidth is 1 or 2 or 4 or 8)
            {
                return storeWidth;
            }

            if (storedValue is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", AccessWidth: 1 or 2 or 4 or 8 } directLoad)
            {
                return directLoad.AccessWidth;
            }

            var tw = WidthFromType(storedValue.Type);
            if (tw is 1 or 2 or 4 or 8)
            {
                return tw;
            }

            return InferStrideWidth(statements, storeIndex, storeBase);
        }

        /// <summary>同块紧邻的写回步长（<c>arm64.store_writeback(ptr, 1/2/4/8)</c> 或 <c>ptr = ptr + 1/2/4/8</c>）直接反映该次逐元素访问的字节宽。</summary>
        private static int InferStrideWidth(ImmutableArray<SemanticStatement> statements, int index, SemanticExpression ptr)
        {
            if (ptr is not SemanticExpression.Local local)
            {
                return 0;
            }

            for (var j = Math.Max(0, index - 3); j <= Math.Min(statements.Length - 1, index + 3); j++)
            {
                if (statements[j] is SemanticStatement.Assign { Value: var rhs })
                {
                    if (rhs is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "arm64.store_writeback" or "arm64.load_writeback",
                            Arguments: [SemanticExpression.Local wbBase, var deltaExpr]
                        }
                        && wbBase.Id == local.Id
                        && SemanticConstants.TryInt64(deltaExpr, out var wbDelta)
                        && wbDelta is 1 or 2 or 4 or 8)
                    {
                        return (int)wbDelta;
                    }

                    if (rhs is SemanticExpression.Binary { Operator: "+", Left: var l, Right: var r })
                    {
                        if (l is SemanticExpression.Local ll && ll.Id == local.Id && SemanticConstants.TryInt64(r, out var rd) && rd is 1 or 2 or 4 or 8)
                        {
                            return (int)rd;
                        }

                        if (r is SemanticExpression.Local rl && rl.Id == local.Id && SemanticConstants.TryInt64(l, out var ld) && ld is 1 or 2 or 4 or 8)
                        {
                            return (int)ld;
                        }
                    }
                }
            }

            return 0;
        }

        private static bool FindCompoundLoadInBlock(
            ImmutableArray<SemanticStatement> stmts,
            int beforeIndex,
            int localId,
            HashSet<int> pointerLocals,
            out int foundIndex,
            out SemanticExpression source,
            out long offset)
        {
            foundIndex = -1;
            source = null!;
            offset = 0;
            for (var j = beforeIndex - 1; j >= 0; j--)
            {
                if (stmts[j] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound",
                            Arguments: [var src, var offExpr]
                        }
                    }
                    && target.Id == localId
                    && IsUnmanagedPointerExpr(src, pointerLocals)
                    && SemanticConstants.TryInt64(offExpr, out offset))
                {
                    foundIndex = j;
                    source = src;
                    return true;
                }
            }

            return false;
        }

        private static SemanticStatement MakeCopyBlockUnaligned(
            SemanticExpression dst,
            SemanticExpression src,
            uint byteCount,
            EvidenceSet evidence,
            CoreLibTypes core) =>
            MakeCopyBlockUnalignedExpr(
                dst,
                src,
                new SemanticExpression.Constant(byteCount, new TypeConstraint.Integer(32, Signedness.Unsigned, evidence), evidence),
                evidence,
                core);

        private static SemanticStatement MakeCopyBlockUnalignedExpr(
            SemanticExpression dst,
            SemanticExpression src,
            SemanticExpression byteCount,
            EvidenceSet evidence,
            CoreLibTypes core)
        {
            var voidKey = new TypeKey(core.CoreLib, "System", "Void");
            // CSharpTypeRenderer 把 NativePointer(Void) 写成 nint（不能隐式传给 Unsafe.CopyBlockUnaligned(void*, void*, uint)），
            // 而 byte* 在 C# 中可隐式转为 void* 且表达字节块语义更直接。
            var bytePtr = new TypeConstraint.NativePointer(
                new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
                MemoryRegion.UnknownHeap,
                evidence);
            var u32 = new TypeConstraint.Integer(32, Signedness.Unsigned, evidence);
            var dstCast = IsBytePointer(dst.Type) ? dst : new SemanticExpression.Unary("cast", dst, bytePtr, evidence);
            var srcCast = IsBytePointer(src.Type) ? src : new SemanticExpression.Unary("cast", src, bytePtr, evidence);
            var countCast = byteCount.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned }
                ? byteCount
                : new SemanticExpression.Unary("cast", byteCount, u32, evidence);
            var call = new SemanticExpression.Call(
                new MethodKey(core.UnsafeTypeKey, "CopyBlockUnaligned", GenericArity: 0),
                "Unsafe.CopyBlockUnaligned",
                null,
                [dstCast, srcCast, countCast],
                CallDispatch.Direct,
                new TypeConstraint.ManagedValue(voidKey, evidence),
                evidence,
                [bytePtr, bytePtr, u32]);
            return new SemanticStatement.Expression(call, evidence);
        }

        private static SemanticStatement MakeInitBlockUnalignedExpr(
            SemanticExpression dst,
            SemanticExpression fillValue,
            SemanticExpression byteCount,
            EvidenceSet evidence,
            CoreLibTypes core)
        {
            var voidKey = new TypeKey(core.CoreLib, "System", "Void");
            var bytePtr = new TypeConstraint.NativePointer(
                new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
                MemoryRegion.UnknownHeap,
                evidence);
            var u8 = new TypeConstraint.Integer(8, Signedness.Unsigned, evidence);
            var u32 = new TypeConstraint.Integer(32, Signedness.Unsigned, evidence);
            var dstCast = IsBytePointer(dst.Type) ? dst : new SemanticExpression.Unary("cast", dst, bytePtr, evidence);
            var valCast = fillValue.Type is TypeConstraint.Integer { Width: 8, Signedness: Signedness.Unsigned }
                ? fillValue
                : new SemanticExpression.Unary("cast", fillValue, u8, evidence);
            var countCast = byteCount.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned }
                ? byteCount
                : new SemanticExpression.Unary("cast", byteCount, u32, evidence);
            var call = new SemanticExpression.Call(
                new MethodKey(core.UnsafeTypeKey, "InitBlockUnaligned", GenericArity: 0),
                "Unsafe.InitBlockUnaligned",
                null,
                [dstCast, valCast, countCast],
                CallDispatch.Direct,
                new TypeConstraint.ManagedValue(voidKey, evidence),
                evidence,
                [bytePtr, u8, u32]);
            return new SemanticStatement.Expression(call, evidence);
        }

        /// <summary>
        /// 末尾降层：将尚未被上层结构体赋值或 <c>.locals init</c> 折叠消化的 <c>call.memcpy</c> / <c>call.memmove</c> / <c>call.memset</c>
        /// （尤其是动态长度的块拷贝/块初始化）降为标准 <c>System.Runtime.CompilerServices.Unsafe.CopyBlockUnaligned</c> 与
        /// <c>Unsafe.InitBlockUnaligned</c>，消除非托管缓冲区残留的 <c>Il2CppIntrinsics.Call</c>。
        /// </summary>
        public static SemanticMethod LowerDynamicBlockMemoryCalls(SemanticMethod method, out int folded, IInstanceFieldLookup? lookup = null)
        {
            ArgumentNullException.ThrowIfNull(method);
            var core = CoreLibTypes.For(SemanticLayoutHelper.CoreLibAssembly(method, lookup));
            folded = 0;
            var rewritten = new List<SemanticBlock>(method.Blocks.Count);
            foreach (var block in method.Blocks)
            {
                ImmutableArray<SemanticStatement>.Builder? builder = null;
                for (var i = 0; i < block.Statements.Length; i++)
                {
                    var stmt = block.Statements[i];
                    SemanticStatement? replacement = stmt switch
                    {
                        SemanticStatement.Expression
                        {
                            Value: SemanticExpression.RuntimeIntrinsic
                            {
                                Name: "call.memcpy" or "call.memmove",
                                Arguments: [var dst, var src, var len]
                            } copy
                        } => MakeCopyBlockUnalignedExpr(dst, src, len, copy.Evidence, core),
                        SemanticStatement.Expression
                        {
                            Value: SemanticExpression.RuntimeIntrinsic
                            {
                                Name: "call.memset",
                                Arguments: [var dst, var fill, var len]
                            } fillCall
                        } => MakeInitBlockUnalignedExpr(dst, fill, len, fillCall.Evidence, core),
                        _ => null
                    };
                    if (replacement is not null)
                    {
                        builder ??= block.Statements.ToBuilder();
                        builder[i] = replacement;
                        folded++;
                    }
                }

                rewritten.Add(builder is null ? block : block with { Statements = builder.ToImmutable() });
            }

            return folded == 0 ? method : SemanticReachability.WithBlocks(method, rewritten);
        }

        private static HashSet<int> CollectUnmanagedPointerLocals(SemanticMethod method)
        {
            var defs = new Dictionary<int, List<SemanticExpression>>();
            foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    if (!defs.TryGetValue(target.Id, out var list))
                    {
                        defs[target.Id] = list = [];
                    }

                    list.Add(value);
                }
            }

            var rejected = new HashSet<int>();
            foreach (var (id, values) in defs)
            {
                if (values.Any(v => v is SemanticExpression.RuntimeIntrinsic { Name: var intrName }
                    && (intrName.StartsWith("metadata.", StringComparison.Ordinal) || intrName == "runtime.methodinfo")))
                {
                    rejected.Add(id);
                }
            }

            var pointers = new HashSet<int>();
            foreach (var local in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
            {
                if (!rejected.Contains(local.Id) && IsUnmanagedPointerType(local.Type))
                {
                    pointers.Add(local.Id);
                }
            }
            var changed = true;
            while (changed)
            {
                changed = false;
                foreach (var (id, values) in defs)
                {
                    if (rejected.Contains(id) || pointers.Contains(id))
                    {
                        continue;
                    }

                    var hasSeed = false;
                    var allCompatible = true;
                    foreach (var v in values)
                    {
                        var k = ClassifyPointerExpr(v, pointers, defs, rejected);
                        if (k == 0)
                        {
                            allCompatible = false;
                            break;
                        }

                        if (k == 2)
                        {
                            hasSeed = true;
                        }
                    }

                    if (!allCompatible)
                    {
                        rejected.Add(id);
                        changed = true;
                    }
                    else if (hasSeed)
                    {
                        pointers.Add(id);
                        changed = true;
                    }
                }
            }

            return pointers;
        }

        // 0 = not pointer, 1 = pending/null, 2 = confirmed unmanaged pointer
        private static int ClassifyPointerExpr(
            SemanticExpression expr,
            HashSet<int> pointers,
            Dictionary<int, List<SemanticExpression>> defs,
            HashSet<int> rejected)
        {
            if (expr is SemanticExpression.RuntimeIntrinsic { Name: var intrName }
                && (intrName.StartsWith("metadata.", StringComparison.Ordinal) || intrName == "runtime.methodinfo"))
            {
                return 0;
            }

            if (IsUnmanagedPointerType(expr.Type))
            {
                return 2;
            }

            switch (expr)
            {
                case SemanticExpression.Constant c when c.Value is null || (SemanticConstants.TryInt64(c, out var n) && n == 0):
                    return 1;
                case SemanticExpression.Local loc:
                    if (pointers.Contains(loc.Id))
                    {
                        return 2;
                    }

                    if (rejected.Contains(loc.Id))
                    {
                        return 0;
                    }

                    return defs.ContainsKey(loc.Id) ? 1 : 0;
                case SemanticExpression.Call { Method: { } key } callExpr
                    when key.Name is "AddrOfPinnedObject" or "AsPointer" or "ToPointer"
                        || IsUnsafePointerArithmeticCall(callExpr):
                    return 2;
                case SemanticExpression.Field { IsStatic: false, Key: { Name: "_value", DeclaringType: var byRefDecl } }
                    when ArrayAddressing.IsByReferenceType(byRefDecl):
                    return 2;
                case SemanticExpression.Field { IsStatic: false, Key: { Name: "_pointer" or "_reference", DeclaringType: var spanDecl } }
                    when ArrayAddressing.IsSpanType(spanDecl):
                    return 2;
                case SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var spanSrc, var laneArg] }
                    when SemanticConstants.TryInt64(laneArg, out var laneIdx) && laneIdx == 0 && ArrayAddressing.IsSpanValue(spanSrc.Type):
                    return 2;
                case SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "copy", Operand: var inner }
                    when expr.Type is TypeConstraint.Integer { Width: 64 } or TypeConstraint.NativePointer or TypeConstraint.Unknown:
                    return ClassifyPointerExpr(inner, pointers, defs, rejected);
                case SemanticExpression.Binary { Operator: "+" or "-", Left: var l, Right: var r } bin:
                {
                    var lk = ClassifyPointerExpr(l, pointers, defs, rejected);
                    var rk = ClassifyPointerExpr(r, pointers, defs, rejected);
                    if (lk > 0 && rk == 0 && r.Type is TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.Enum)
                    {
                        return lk;
                    }

                    if (bin.Operator == "+" && rk > 0 && lk == 0 && l.Type is TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.Enum)
                    {
                        return rk;
                    }

                    return 0;
                }

                case SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub" or "arm64.store_writeback" or "arm64.load_writeback" or "arm64.address_writeback",
                        Arguments: [var a, var b]
                    } intrinsic:
                {
                    var ak = ClassifyPointerExpr(a, pointers, defs, rejected);
                    var bk = ClassifyPointerExpr(b, pointers, defs, rejected);
                    if (ak > 0 && bk == 0 && b.Type is TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.Enum)
                    {
                        return ak;
                    }

                    if (intrinsic.Name is not ("ptr.subtract" or "arm64.sub") && bk > 0 && ak == 0 && a.Type is TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.Enum)
                    {
                        return bk;
                    }

                    return 0;
                }

                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var t, var f] }:
                {
                    var tk = ClassifyPointerExpr(t, pointers, defs, rejected);
                    var fk = ClassifyPointerExpr(f, pointers, defs, rejected);
                    if (tk == 0 || fk == 0)
                    {
                        return 0;
                    }

                    return Math.Max(tk, fk);
                }

                default:
                    return 0;
            }
        }

        private static bool IsUnsafePointerArithmeticCall(SemanticExpression.Call call) =>
            call is { Receiver: null, Method: { Name: var name } m, Arguments.Length: 2 }
            && (call.DeclaringInstance ?? m.DeclaringType) is
            {
                Namespace: "System.Runtime.CompilerServices" or "Internal.Runtime.CompilerServices",
                Name: "Unsafe"
            }
            && (name is "Add" or "AddByteOffset" or "Subtract" or "SubtractByteOffset"
                || name.StartsWith("Add`", StringComparison.Ordinal)
                || name.StartsWith("Add<", StringComparison.Ordinal)
                || name.StartsWith("AddByteOffset`", StringComparison.Ordinal)
                || name.StartsWith("AddByteOffset<", StringComparison.Ordinal)
                || name.StartsWith("Subtract`", StringComparison.Ordinal)
                || name.StartsWith("Subtract<", StringComparison.Ordinal)
                || name.StartsWith("SubtractByteOffset`", StringComparison.Ordinal)
                || name.StartsWith("SubtractByteOffset<", StringComparison.Ordinal))
            && call.Arguments[0] is not (SemanticExpression.AddressOf or SemanticExpression.ArrayElement or SemanticExpression.Field);

        private static bool IsUnmanagedPointerExpr(SemanticExpression expr, HashSet<int> pointerLocals) =>
            IsUnmanagedPointerType(expr.Type)
            || (expr is SemanticExpression.Local loc && pointerLocals.Contains(loc.Id))
            || (expr is SemanticExpression.Call callExpr && IsUnsafePointerArithmeticCall(callExpr))
            || (expr is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "copy", Operand: var inner } && IsUnmanagedPointerExpr(inner, pointerLocals))
            || (expr is SemanticExpression.Binary { Operator: "+" or "-", Left: var l, Right: var r } && (IsUnmanagedPointerExpr(l, pointerLocals) || IsUnmanagedPointerExpr(r, pointerLocals)))
            || (expr is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub", Arguments: [var a, var b] } && (IsUnmanagedPointerExpr(a, pointerLocals) || IsUnmanagedPointerExpr(b, pointerLocals)));

        private static bool IsUnmanagedPointerType(TypeConstraint type) => type switch
        {
            TypeConstraint.NativePointer => true,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "IntPtr" or "UIntPtr" } } => true,
            _ => false
        };

        private static Dictionary<int, int> CountLocalUses(SemanticMethod method)
        {
            var counts = new Dictionary<int, int>();
            foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
            {
                var target = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local t } ? t : null;
                foreach (var loc in SemanticExpressionWalk.All(stmt).OfType<SemanticExpression.Local>())
                {
                    if (!ReferenceEquals(loc, target))
                    {
                        counts[loc.Id] = counts.GetValueOrDefault(loc.Id) + 1;
                    }
                }
            }

            return counts;
        }

        private static SemanticExpression RewriteExpression(
            SemanticExpression expression,
            HashSet<int> offsetToStringDataLocals,
            HashSet<int> nonRootArrayLocals,
            bool allowStructArrayPointer,
            IInstanceFieldLookup? lookup,
            TypeKey context,
            long arrayHeaderBytes,
            CoreLibTypes core)
        {
            // 若外层残留了对刚生成的非托管指针的无效 ManagedReference 强转（如 (string)(byte*)Unsafe.AsPointer<char>(...)），直接剥掉，
            // 避免下游 UnmanagedPointerTyping 被外层 string 类型挡住。
            if (expression is SemanticExpression.Unary { Operator: "cast" or "copy", Type: TypeConstraint.ManagedReference, Operand: var castInner }
                && castInner.Type is TypeConstraint.NativePointer)
            {
                return castInner;
            }

            if (TryStringDataBase(expression, offsetToStringDataLocals, out var strExpr))
            {
                return MakeStringDataBytePointer(strExpr, expression.Evidence, core);
            }

            if (!TryArrayDataBase(expression, nonRootArrayLocals, allowStructArrayPointer, arrayHeaderBytes, out var array, out var byteOffset))
            {
                return expression;
            }

            if (ResolveElementType(array.Type, expression.Evidence, lookup, context, out var isPrimitive) is not var (elementKey, elementType))
            {
                return expression;
            }

            // 多字段值类型数组（如 Vector4[] / Vector2[]）：仅在流向真正的非托管指针消费者（void*/T*/memcpy）时才改写为 byte*，
            // 否则保留托管数组地址给结构化层的 switch/phi 折叠还原成 knot[i].x/.y/.z/.w（避免截断 SplineHelpers / MUI_setup_SliceCorners）。
            if (!isPrimitive && !allowStructArrayPointer)
            {
                return expression;
            }

            var evidence = expression.Evidence;
            var zero = new SemanticExpression.Constant(0, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence);
            var firstElement = new SemanticExpression.ArrayElement(array, zero, elementType, evidence);
            var rawVoidPtr = new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, evidence);
            var asPointer = new SemanticExpression.Call(
                new MethodKey(core.UnsafeTypeKey, "AsPointer", GenericArity: 1, GenericArguments: [elementKey]),
                "Unsafe.AsPointer",
                null,
                [firstElement],
                CallDispatch.Direct,
                rawVoidPtr,
                evidence,
                [new TypeConstraint.ManagedByRef(elementKey, evidence)])
            {
                GenericArgumentsProven = true
            };

            var bytePtr = new TypeConstraint.NativePointer(
                new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
                MemoryRegion.UnknownHeap,
                evidence);
            var basePointer = (SemanticExpression)new SemanticExpression.Unary("cast", asPointer, bytePtr, evidence);
            return byteOffset is null
                ? basePointer
                : new SemanticExpression.Binary("+", basePointer, byteOffset, bytePtr, evidence);
        }

        private static SemanticExpression MakeStringDataBytePointer(SemanticExpression strExpr, EvidenceSet evidence, CoreLibTypes core)
        {
            var spanType = new TypeConstraint.ManagedValue(core.ReadOnlySpanCharKey, evidence);
            var strType = new TypeConstraint.ManagedReference(new TypeKey(core.CoreLib, "System", "String"), evidence);
            var asSpan = new SemanticExpression.Call(
                new MethodKey(core.MemoryExtensionsTypeKey, "AsSpan", GenericArity: 0),
                "MemoryExtensions.AsSpan",
                null,
                [strExpr],
                CallDispatch.Direct,
                spanType,
                evidence,
                [strType]);
            var getRef = new SemanticExpression.Call(
                new MethodKey(core.MemoryMarshalTypeKey, "GetReference", GenericArity: 1, GenericArguments: [core.CharKey]),
                "MemoryMarshal.GetReference",
                null,
                [asSpan],
                CallDispatch.Direct,
                new TypeConstraint.ManagedByRef(core.CharKey, evidence),
                evidence,
                [spanType])
            {
                GenericArgumentsProven = true
            };
            var rawVoidPtr = new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, evidence);
            var asPointer = new SemanticExpression.Call(
                new MethodKey(core.UnsafeTypeKey, "AsPointer", GenericArity: 1, GenericArguments: [core.CharKey]),
                "Unsafe.AsPointer",
                null,
                [getRef],
                CallDispatch.Direct,
                rawVoidPtr,
                evidence,
                [new TypeConstraint.ManagedByRef(core.CharKey, evidence)])
            {
                GenericArgumentsProven = true
            };
            var bytePtr = new TypeConstraint.NativePointer(
                new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
                MemoryRegion.UnknownHeap,
                evidence);
            return new SemanticExpression.Unary("cast", asPointer, bytePtr, evidence);
        }

        private static bool TryStringDataBase(SemanticExpression expression, HashSet<int> offsetLocals, out SemanticExpression strExpr)
        {
            strExpr = null!;
            SemanticExpression left;
            SemanticExpression right;
            switch (expression)
            {
                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var a, var b] }:
                    left = a;
                    right = b;
                    break;
                case SemanticExpression.Binary { Operator: "+", Left: var a, Right: var b }:
                    left = a;
                    right = b;
                    break;
                default:
                    return false;
            }

            if (IsStringExpr(left, out var sLeft) && IsOffsetToStringData(right, offsetLocals))
            {
                strExpr = sLeft;
                return true;
            }

            if (IsStringExpr(right, out var sRight) && IsOffsetToStringData(left, offsetLocals))
            {
                strExpr = sRight;
                return true;
            }

            return false;
        }

        private static bool IsStringExpr(SemanticExpression expr, out SemanticExpression inner)
        {
            var cur = expr;
            while (cur is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "copy", Operand: var op })
            {
                cur = op;
            }

            if (cur.Type is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "String" } })
            {
                inner = cur;
                return true;
            }

            inner = null!;
            return false;
        }

        private static bool IsOffsetToStringData(SemanticExpression expr, HashSet<int> offsetLocals)
        {
            while (expr is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "copy", Operand: var op })
            {
                expr = op;
            }

            return expr is SemanticExpression.Call
                {
                    Method: { DeclaringType: { Namespace: "System.Runtime.CompilerServices", Name: "RuntimeHelpers" }, Name: "get_OffsetToStringData" }
                }
                || (expr is SemanticExpression.Local loc && offsetLocals.Contains(loc.Id));
        }

        private static HashSet<int> CollectOffsetToStringDataLocals(SemanticMethod method)
        {
            var counts = new Dictionary<int, int>();
            var matched = new HashSet<int>();
            foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    counts[target.Id] = counts.GetValueOrDefault(target.Id) + 1;
                    if (IsOffsetToStringData(value, []))
                    {
                        matched.Add(target.Id);
                    }
                }
            }

            matched.RemoveWhere(id => counts.GetValueOrDefault(id) != 1);
            return matched;
        }

        private static bool TryArrayDataBase(
            SemanticExpression expression,
            HashSet<int> nonRootArrayLocals,
            bool allowIndexedOffset,
            long arrayHeaderBytes,
            out SemanticExpression array,
            out SemanticExpression? byteOffset)
        {
            array = null!;
            byteOffset = null;
            if (expression is not SemanticExpression.Binary { Operator: "+" }
                && expression is not SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments.Length: 2 })
            {
                return false;
            }

            // 先尝试直接两元 `arr + 32` / `32 + arr`；在明确流向非托管指针消费者（如 UnsafeUtility.MemCpy）时，
            // 再展开结合律加法链 `(arr + byteOffset) + 32` / `arr + (byteOffset + 32)`（ECMA-334 `fixed (T* p = &arr[idx])`）。
            var terms = new List<SemanticExpression>();
            CollectAddTerms(expression, terms, maxDepth: allowIndexedOffset ? 4 : 1);
            SemanticExpression? foundArray = null;
            var sawHeader = false;
            List<SemanticExpression>? extraTerms = null;
            foreach (var term in terms)
            {
                if (SemanticConstants.TryInt64(term, out var constant))
                {
                    if (!sawHeader && constant == arrayHeaderBytes)
                    {
                        sawHeader = true;
                        continue;
                    }

                    if (!allowIndexedOffset)
                    {
                        return false;
                    }

                    (extraTerms ??= []).Add(term);
                    continue;
                }

                var peeled = PeelArrayRootCast(term);
                if (foundArray is null
                    && ManagedArrayType.IsSingleDimensional(peeled.Type)
                    && IsManagedArrayObjectRoot(peeled, nonRootArrayLocals))
                {
                    foundArray = peeled;
                    continue;
                }

                if (!allowIndexedOffset)
                {
                    return false;
                }

                (extraTerms ??= []).Add(term);
            }

            if (!sawHeader || foundArray is null)
            {
                return false;
            }

            array = foundArray;
            if (extraTerms is { Count: > 0 })
            {
                var combined = extraTerms[0];
                for (var i = 1; i < extraTerms.Count; i++)
                {
                    combined = new SemanticExpression.Binary("+", combined, extraTerms[i], combined.Type, expression.Evidence);
                }

                byteOffset = combined;
            }

            return true;
        }

        private static void CollectAddTerms(SemanticExpression expression, List<SemanticExpression> terms, int maxDepth)
        {
            if (maxDepth > 0)
            {
                var unwrapped = PeelAddWrapper(expression);
                switch (unwrapped)
                {
                    case SemanticExpression.Binary { Operator: "+", Left: var a, Right: var b }:
                        CollectAddTerms(a, terms, maxDepth - 1);
                        CollectAddTerms(b, terms, maxDepth - 1);
                        return;
                    case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var a, var b] }:
                        CollectAddTerms(a, terms, maxDepth - 1);
                        CollectAddTerms(b, terms, maxDepth - 1);
                        return;
                }
            }

            terms.Add(expression);
        }

        private static SemanticExpression PeelAddWrapper(SemanticExpression expr)
        {
            var cur = expr;
            while (cur is SemanticExpression.Unary { Operator: "cast" or "copy" or "zero_extend" or "sign_extend", Operand: var inner }
                && inner is SemanticExpression.Binary { Operator: "+" } or SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" })
            {
                cur = inner;
            }

            return cur;
        }

        private static SemanticExpression PeelArrayRootCast(SemanticExpression expr)
        {
            var cur = expr;
            for (var depth = 0; depth < 4; depth++)
            {
                if (cur is SemanticExpression.Unary { Operator: "cast" or "copy" or "zero_extend" or "sign_extend", Operand: var inner }
                    && !ManagedArrayType.IsSingleDimensional(cur.Type))
                {
                    cur = inner;
                    continue;
                }

                if (cur is SemanticExpression.RuntimeIntrinsic { Name: "ptr.to_pointer", Arguments: [var arg] })
                {
                    cur = arg;
                    continue;
                }

                break;
            }

            return cur;
        }

        /// <summary>
        /// 将 IL2CPP 展开的 ECMA-335 <c>localloc</c>（<c>byte* p = stackalloc byte[n]</c>）连同 <c>.locals init</c> 零初始化折回 C# <c>stackalloc</c>：
        /// <list type="bullet">
        /// <item>菱形分支：<c>if (n != 0) p = sp - ((n + 15) &amp; ~15); else p = 0;</c> → <c>byte* p = stackalloc byte[n];</c></item>
        /// <item>条件选择：<c>p = (n != 0) ? (sp - ((n + 15) &amp; ~15)) : 0;</c> → <c>byte* p = stackalloc byte[n];</c></item>
        /// <item>紧随其后的 <c>.locals init</c> <c>call.memset(p, 0, n)</c>：C# <c>stackalloc</c> 在 <c>.locals init</c> 下已保证零初始化，直接消除。</item>
        /// </list>
        /// </summary>
        public static SemanticMethod LowerLocAlloc(SemanticMethod method, out int folded)
        {
            ArgumentNullException.ThrowIfNull(method);
            folded = 0;
            var definitions = SemanticDefinitions.Collect(method);
            var blocksById = method.Blocks.ToDictionary(b => b.Id);
            var predecessorCounts = new Dictionary<int, int>();
            foreach (var block in method.Blocks)
            {
                foreach (var succ in SemanticReachability.StatementSuccessors(block))
                {
                    predecessorCounts[succ] = predecessorCounts.GetValueOrDefault(succ) + 1;
                }
            }

            // 记录 (localloc 结果局部 -> 分配字节数表达式)，用于随后消除对应的 .locals init memset。
            var stackAllocSizes = new Dictionary<int, SemanticExpression>();
            var rewritten = new Dictionary<int, SemanticBlock>();

            foreach (var block in method.Blocks)
            {
                // 形态 1：CFG 菱形 `if (size == 0) goto zeroArm else allocArm`（或反转）。
                if (block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch branch
                    && TryZeroComparison(branch.Condition, out var testedSize, out var zeroOnTrue)
                    && blocksById.TryGetValue(zeroOnTrue ? branch.TrueBlock : branch.FalseBlock, out var zeroBlock)
                    && blocksById.TryGetValue(zeroOnTrue ? branch.FalseBlock : branch.TrueBlock, out var allocBlock)
                    && predecessorCounts.GetValueOrDefault(zeroBlock.Id) == 1
                    && predecessorCounts.GetValueOrDefault(allocBlock.Id) == 1
                    && TryZeroArm(zeroBlock, out var zeroTarget, out var zeroJoin)
                    && TryAllocArm(allocBlock, definitions, out var allocTarget, out var allocSize, out var allocJoin)
                    && zeroTarget.Id == allocTarget.Id
                    && zeroJoin == allocJoin
                    && SameSizeExpr(testedSize, allocSize, definitions))
                {
                    var evidence = branch.Evidence;
                    var bytePtr = new TypeConstraint.NativePointer(
                        new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
                        MemoryRegion.Stack,
                        evidence);
                    var stackAllocExpr = new SemanticExpression.RuntimeIntrinsic("stackalloc", [allocSize], bytePtr, evidence);
                    var updated = block.Statements.ToBuilder();
                    updated[^1] = new SemanticStatement.Assign(allocTarget with { Type = bytePtr }, stackAllocExpr, evidence);
                    updated.Add(new SemanticStatement.Branch(allocJoin, evidence));
                    rewritten[block.Id] = block with { Statements = updated.ToImmutable() };
                    stackAllocSizes[allocTarget.Id] = allocSize;
                    folded++;
                    continue;
                }

                // 形态 2：块内条件选择 `p = (size != 0) ? (sp - ((size + 15) & ~15)) : 0`。
                ImmutableArray<SemanticStatement>.Builder? builder = null;
                for (var i = 0; i < block.Statements.Length; i++)
                {
                    if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select", Arguments: [var cond, var whenTrue, var whenFalse] } select } assign
                        && TryZeroComparison(cond, out var condSize, out var zeroOnSelectTrue)
                        && (zeroOnSelectTrue ? (whenTrue, whenFalse) : (whenFalse, whenTrue)) is var (zeroArmExpr, allocArmExpr)
                        && SemanticConstants.TryInt64(zeroArmExpr, out var z) && z == 0
                        && TryDynamicStackDecrementSize(allocArmExpr, definitions, out var selectedSize)
                        && SameSizeExpr(condSize, selectedSize, definitions))
                    {
                        var bytePtr = new TypeConstraint.NativePointer(
                            new TypeConstraint.Integer(8, Signedness.Unsigned, assign.Evidence),
                            MemoryRegion.Stack,
                            assign.Evidence);
                        var stackAllocExpr = new SemanticExpression.RuntimeIntrinsic("stackalloc", [selectedSize], bytePtr, select.Evidence);
                        builder ??= block.Statements.ToBuilder();
                        builder[i] = new SemanticStatement.Assign(target with { Type = bytePtr }, stackAllocExpr, assign.Evidence);
                        stackAllocSizes[target.Id] = selectedSize;
                        folded++;
                    }
                }

                if (builder is not null)
                {
                    rewritten[block.Id] = block with { Statements = builder.ToImmutable() };
                }
            }

            if (folded == 0)
            {
                return method;
            }

            var current = SemanticReachability.KeepReachable(method, rewritten);

            // 第 2 步：移除 stackalloc 之后的 `.locals init` `call.memset(p, 0, size)`（C# stackalloc 已零初始化），
            // 并同步把引用该局部处的类型更新为 `byte*`。
            var retypedBlocks = new List<SemanticBlock>(current.Blocks.Count);
            foreach (var block in current.Blocks)
            {
                var outStmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                var blockChanged = false;
                foreach (var stmt in block.Statements)
                {
                    if (stmt is SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.memset", Arguments: [var dst, var fill, var len] } }
                        && SemanticConstants.TryInt64(fill, out var fillByte)
                        && fillByte == 0
                        && PeelCopyCast(dst, definitions) is SemanticExpression.Local dstLoc
                        && stackAllocSizes.TryGetValue(dstLoc.Id, out var allocLen)
                        && SameSizeExpr(len, allocLen, definitions))
                    {
                        blockChanged = true;
                        folded++;
                        continue;
                    }

                    var typed = SemanticExpressionRewrite.Statement(stmt, expr =>
                        expr is SemanticExpression.Local loc && stackAllocSizes.ContainsKey(loc.Id) && loc.Type is not TypeConstraint.NativePointer
                            ? loc with { Type = new TypeConstraint.NativePointer(new TypeConstraint.Integer(8, Signedness.Unsigned, loc.Evidence), MemoryRegion.Stack, loc.Evidence) }
                            : expr);
                    blockChanged |= !ReferenceEquals(typed, stmt);
                    outStmts.Add(typed);
                }

                retypedBlocks.Add(blockChanged ? block with { Statements = outStmts.ToImmutable() } : block);
            }

            return SemanticReachability.WithBlocks(current, retypedBlocks);
        }

        private static bool TryZeroComparison(SemanticExpression condition, out SemanticExpression operand, out bool zeroOnTrue)
        {
            operand = null!;
            zeroOnTrue = false;
            if (condition is SemanticExpression.Binary { Operator: "==" or "!=", Left: var left, Right: var right } binary)
            {
                if (SemanticConstants.TryInt64(right, out var r) && r == 0)
                {
                    operand = left;
                    zeroOnTrue = binary.Operator == "==";
                    return true;
                }

                if (SemanticConstants.TryInt64(left, out var l) && l == 0)
                {
                    operand = right;
                    zeroOnTrue = binary.Operator == "==";
                    return true;
                }
            }

            return false;
        }

        private static bool TryZeroArm(SemanticBlock block, out SemanticExpression.Local target, out int join)
        {
            target = null!;
            join = -1;
            if (block.Statements is [SemanticStatement.Assign { Target: SemanticExpression.Local loc, Value: var val }, SemanticStatement.Branch jump]
                && SemanticConstants.TryInt64(val, out var zero)
                && zero == 0)
            {
                target = loc;
                join = jump.TargetBlock;
                return true;
            }

            return false;
        }

        private static bool TryAllocArm(
            SemanticBlock block,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            out SemanticExpression.Local target,
            out SemanticExpression size,
            out int join)
        {
            target = null!;
            size = null!;
            join = -1;
            if (block.Statements is not [.., SemanticStatement.Branch jump] || block.Statements.Length < 2)
            {
                return false;
            }

            var localDefs = new Dictionary<int, SemanticExpression>(definitions);
            SemanticExpression.Local? assigned = null;
            SemanticExpression? assignedSize = null;
            for (var i = 0; i < block.Statements.Length - 1; i++)
            {
                if (block.Statements[i] is not SemanticStatement.Assign { Target: SemanticExpression.Local loc, Value: var val })
                {
                    return false;
                }

                if (TryDynamicStackDecrementSize(val, localDefs, out var foundSize))
                {
                    assigned = loc;
                    assignedSize = foundSize;
                }
                else if (assigned is not null && PeelCopyCast(val, localDefs) is SemanticExpression.Local copied && copied.Id == assigned.Id)
                {
                    assigned = loc;
                }
                else
                {
                    localDefs[loc.Id] = val;
                }
            }

            if (assigned is null || assignedSize is null)
            {
                return false;
            }

            target = assigned;
            size = assignedSize;
            join = jump.TargetBlock;
            return true;
        }

        private static bool TryDynamicStackDecrementSize(
            SemanticExpression expr,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            out SemanticExpression size)
        {
            size = null!;
            var cur = PeelCopyCast(expr, definitions);
            if (cur is not SemanticExpression.Binary { Operator: "-" or "sub", Left: var stackBase, Right: var amount }
                || !IsStackPointerExpr(stackBase, definitions, 0))
            {
                return false;
            }

            var aligned = PeelCopyCast(amount, definitions);
            if (aligned is not SemanticExpression.Binary { Operator: "&" } mask)
            {
                return false;
            }

            var (bits, padded) = SemanticConstants.TryInt64(mask.Right, out var right)
                ? (right, mask.Left)
                : SemanticConstants.TryInt64(mask.Left, out var left)
                    ? (left, mask.Right)
                    : (0L, null);
            if (padded is null || bits == 0 || (bits & 0xF) != 0)
            {
                return false;
            }

            var sum = PeelCopyCast(padded, definitions);
            if (sum is not SemanticExpression.Binary { Operator: "+" or "add" } add)
            {
                return false;
            }

            if (SemanticConstants.TryInt64(add.Right, out var padR) && padR == 15)
            {
                size = add.Left;
                return true;
            }

            if (SemanticConstants.TryInt64(add.Left, out var padL) && padL == 15)
            {
                size = add.Right;
                return true;
            }

            return false;
        }

        private static bool IsStackPointerExpr(SemanticExpression expr, IReadOnlyDictionary<int, SemanticExpression> definitions, int depth)
        {
            if (depth > 12)
            {
                return false;
            }

            if (FramePointerAddressFolding.IsFrameAddress(expr) || FramePointerAddressFolding.IsLostStackAllocation(expr))
            {
                return true;
            }

            return expr switch
            {
                SemanticExpression.Local loc => definitions.TryGetValue(loc.Id, out var def) && IsStackPointerExpr(def, definitions, depth + 1),
                SemanticExpression.Binary { Operator: "-" or "sub" or "+" or "add", Left: var left, Right: SemanticExpression.Constant } =>
                    IsStackPointerExpr(left, definitions, depth + 1),
                SemanticExpression.Binary { Operator: "-" or "sub", Left: var left, Right: var right }
                    when FrameSlotFacts.IsDynamicStackAllocation(expr, definitions) =>
                    IsStackPointerExpr(left, definitions, depth + 1),
                SemanticExpression.Unary { Operator: "cast" or "copy" or "zero_extend" or "sign_extend", Operand: var inner } =>
                    IsStackPointerExpr(inner, definitions, depth + 1),
                _ => false
            };
        }

        private static SemanticExpression PeelCopyCast(SemanticExpression expr, IReadOnlyDictionary<int, SemanticExpression> definitions)
        {
            var cur = expr;
            var seen = new HashSet<int>();
            for (var depth = 0; depth < 8; depth++)
            {
                if (cur is SemanticExpression.Unary { Operator: "cast" or "copy" or "zero_extend" or "sign_extend", Operand: var inner })
                {
                    cur = inner;
                    continue;
                }

                if (cur is SemanticExpression.Local loc && seen.Add(loc.Id) && definitions.TryGetValue(loc.Id, out var def))
                {
                    cur = def;
                    continue;
                }

                break;
            }

            return cur;
        }

        private static bool SameSizeExpr(
            SemanticExpression left,
            SemanticExpression right,
            IReadOnlyDictionary<int, SemanticExpression> definitions)
        {
            if (SemanticDefinitions.StructurallyEqual(left, right))
            {
                return true;
            }

            var pl = PeelCopyCast(left, definitions);
            var pr = PeelCopyCast(right, definitions);
            return SemanticDefinitions.StructurallyEqual(pl, pr);
        }

        private static bool IsManagedArrayObjectRoot(SemanticExpression expr, HashSet<int> nonRootArrayLocals) => expr switch
        {
            SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.NewArray or SemanticExpression.Call => true,
            SemanticExpression.Local loc => !nonRootArrayLocals.Contains(loc.Id),
            _ => false
        };

        /// <summary>
        /// 收集绝不是「托管数组对象首址」的局部（凡是定义里含指针加减、writeback、Unsafe.AsPointer、或依赖另一个非根局部的游标/循环指针，
        /// 如 32 字节块拷贝循环里的 <c>ptr4 = ptr5 + 32L</c>）：绝不能把它的 <c>+ 32L</c> 误当成剥数组头，否则会吃掉循环步进 +32。
        /// </summary>
        private static HashSet<int> CollectArrayRootStatus(SemanticMethod method)
        {
            var defs = new Dictionary<int, List<SemanticExpression>>();
            foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var val })
                {
                    if (!defs.TryGetValue(target.Id, out var list))
                    {
                        defs[target.Id] = list = [];
                    }

                    list.Add(val);
                }
            }

            var nonRoot = new HashSet<int>();
            var changed = true;
            while (changed)
            {
                changed = false;
                foreach (var (id, values) in defs)
                {
                    if (nonRoot.Contains(id))
                    {
                        continue;
                    }

                    foreach (var v in values)
                    {
                        if (IsDerivedInteriorPointer(v, nonRoot))
                        {
                            nonRoot.Add(id);
                            changed = true;
                            break;
                        }
                    }
                }
            }

            return nonRoot;
        }

        private static bool IsDerivedInteriorPointer(SemanticExpression expr, HashSet<int> nonRoot) => expr switch
        {
            SemanticExpression.Binary { Operator: "+" or "-" } => true,
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub" or "arm64.store_writeback" or "arm64.load_writeback" or "arm64.address_writeback" } => true,
            SemanticExpression.Call { Method: { Name: "AsPointer" or "AddrOfPinnedObject" or "ToPointer" } } => true,
            SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "copy", Operand: var inner } => IsDerivedInteriorPointer(inner, nonRoot),
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var t, var f] } =>
                IsDerivedInteriorPointer(t, nonRoot) || IsDerivedInteriorPointer(f, nonRoot),
            SemanticExpression.Local loc => nonRoot.Contains(loc.Id),
            _ => expr.Type is TypeConstraint.NativePointer
        };

        private static HashSet<int> CollectUnmanagedConsumerLocals(SemanticMethod method)
        {
            var consumers = new HashSet<int>();
            foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
            {
                if (StatementConsumesUnmanagedPointer(stmt))
                {
                    foreach (var loc in SemanticExpressionWalk.All(stmt).OfType<SemanticExpression.Local>())
                    {
                        consumers.Add(loc.Id);
                    }
                }
            }

            var changed = true;
            while (changed)
            {
                changed = false;
                foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
                {
                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                        && consumers.Contains(target.Id))
                    {
                        foreach (var loc in SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>())
                        {
                            if (consumers.Add(loc.Id))
                            {
                                changed = true;
                            }
                        }
                    }
                }
            }

            return consumers;
        }

        private static bool StatementConsumesUnmanagedPointer(SemanticStatement statement)
        {
            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (expr is SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memmove" or "call.memset" })
                {
                    return true;
                }

                if (expr is SemanticExpression.Call call)
                {
                    if (call.Method is { Name: "CopyBlockUnaligned" or "CopyBlock" or "InitBlockUnaligned" or "InitBlock" or "MemCpy" or "MemMove" or "MemSet" })
                    {
                        return true;
                    }

                    if (!call.ParameterTypes.IsDefaultOrEmpty && call.ParameterTypes.Any(IsUnmanagedPointerType))
                    {
                        return true;
                    }
                }
            }

            return false;
        }

        private static SemanticExpression UnwrapPointerCast(SemanticExpression expr, HashSet<int> pointerLocals)
        {
            var cur = expr;
            while (cur is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "copy", Operand: var inner }
                && cur.Type is TypeConstraint.Integer { Width: 64 }
                && IsUnmanagedPointerExpr(inner, pointerLocals))
            {
                cur = inner;
            }

            return cur;
        }

        private static ImmutableArray<SemanticStatement> TryLowerUnmanagedPairStore(
            SemanticStatement.StoreIntrinsic pairStore,
            ImmutableArray<SemanticExpression> pairArgs,
            HashSet<int> pointerLocals,
            IInstanceFieldLookup? lookup,
            TypeKey context,
            CoreLibTypes core)
        {
            var w0 = RewriteUnmanagedExpr(pairArgs[0], pointerLocals, 0);
            var w1 = RewriteUnmanagedExpr(pairArgs[1], pointerLocals, 0);
            var basePtr = UnwrapPointerCast(pairArgs[2], pointerLocals);
            var offset = pairArgs.Length == 4 ? pairArgs[3] : null;
            var evidence = pairStore.Evidence;
            var zero = new SemanticExpression.Constant(0, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence);

            // ARM64 `stp s0, s1` / `stp w0, w1`（两个 4 字节标量，如向 int* / SimulationMessage* 写 Vector3.x, Vector3.y）：
            // 若其中一路是整颗 HFA/值类型（如 `targetPosition:val Vector3` 代表首寄存器 `s0`）而另一路已是 4 字节标量（如 `y:f32`），
            // 把首寄存器投影为偏移 0 处的 4 字节字段（`targetPosition.x`），再拆成相邻两条 4 字节指针写。
            if (pairStore.AccessWidth != 16)
            {
                var s0 = IsFourByteScalar(w0.Type) ? w0 : null;
                var s1 = IsFourByteScalar(w1.Type) ? w1 : null;
                if (s0 is null && s1 is not null)
                {
                    s0 = TryProjectOffsetZeroFourByteField(w0, lookup, context, evidence);
                }
                else if (s1 is null && s0 is not null)
                {
                    s1 = TryProjectOffsetZeroFourByteField(w1, lookup, context, evidence);
                }

                if (s0 is not null && s1 is not null)
                {
                    var t0 = ElementTypeForWidth(4, s0.Type, evidence, lookup, context);
                    var t1 = ElementTypeForWidth(4, s1.Type, evidence, lookup, context);
                    var p0 = BuildPointerAddress(basePtr, offset, t0, evidence);
                    var p1 = BuildPointerAddress(basePtr, AddByteOffset(offset, 4, evidence), t1, evidence);
                    return
                    [
                        new SemanticStatement.Assign(new SemanticExpression.ArrayElement(p0, zero, t0, evidence), s0, evidence),
                        new SemanticStatement.Assign(new SemanticExpression.ArrayElement(p1, zero, t1, evidence), s1, evidence)
                    ];
                }
            }

            var val0 = CoerceToUInt64Word(w0, lookup, context, core, evidence);
            var val1 = CoerceToUInt64Word(w1, lookup, context, core, evidence);
            if (val0 is null || val1 is null)
            {
                return [];
            }

            var u64 = ElementTypeForWidth(8, null, evidence);
            var addr0 = BuildPointerAddress(basePtr, offset, u64, evidence);
            var addr1 = BuildPointerAddress(basePtr, AddByteOffset(offset, 8, evidence), u64, evidence);
            return
            [
                new SemanticStatement.Assign(new SemanticExpression.ArrayElement(addr0, zero, u64, evidence), val0, evidence),
                new SemanticStatement.Assign(new SemanticExpression.ArrayElement(addr1, zero, u64, evidence), val1, evidence)
            ];
        }

        private static bool IsFourByteScalar(TypeConstraint type) => type switch
        {
            TypeConstraint.Float { Width: 32 } => true,
            TypeConstraint.Integer { Width: 32 } => true,
            TypeConstraint.Enum { Underlying.Width: 32 } => true,
            _ => false
        };

        private static SemanticExpression? TryProjectOffsetZeroFourByteField(
            SemanticExpression expr,
            IInstanceFieldLookup? lookup,
            TypeKey context,
            EvidenceSet evidence)
        {
            if (lookup is null
                || expr.Type is not TypeConstraint.ManagedValue { Type: var owner }
                || lookup.ValueTypeInstanceFields(owner, context) is not { IsDefaultOrEmpty: false } fields)
            {
                return null;
            }

            var matchIndex = -1;
            for (var i = 0; i < fields.Length; i++)
            {
                if (fields[i].Offset != 0 || fields[i].Key.Name == "value__")
                {
                    continue;
                }

                if (matchIndex >= 0)
                {
                    return null;
                }

                matchIndex = i;
            }

            if (matchIndex < 0 || !IsFourByteScalar(fields[matchIndex].Type))
            {
                return null;
            }

            var match = fields[matchIndex];
            return new SemanticExpression.Field(match.Key, expr, false, match.Type, evidence);
        }

        private static SemanticExpression? CoerceToUInt64Word(
            SemanticExpression value,
            IInstanceFieldLookup? lookup,
            TypeKey context,
            CoreLibTypes core,
            EvidenceSet evidence)
        {
            var u64 = new TypeConstraint.Integer(64, Signedness.Unsigned, evidence);
            if (value.Type is TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned })
            {
                return value;
            }

            if (value.Type is TypeConstraint.Integer { Width: <= 64 })
            {
                return new SemanticExpression.Unary("cast", value, u64, evidence);
            }

            if (value.Type is TypeConstraint.ManagedByRef { Type: { Namespace: "System", Name: "UInt64" or "Int64" } })
            {
                return value.Type is TypeConstraint.ManagedByRef { Type.Name: "UInt64" }
                    ? value
                    : new SemanticExpression.Unary("cast", value, u64, evidence);
            }

            // 16 字节非托管结构体（如 decimal value）作为 stp 第一路：取其低 64 位 `Unsafe.As<T, ulong>(ref value)`。
            if (value is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.ArrayElement
                && value.Type is TypeConstraint.ManagedValue { Type: var owner }
                && lookup?.IsValueType(owner, context) == true
                && lookup.UnboxedInstanceSize(owner, context) is >= 8)
            {
                var u64Key = new TypeKey(core.CoreLib, "System", "UInt64");
                return new SemanticExpression.Call(
                    new MethodKey(core.UnsafeTypeKey, "As", GenericArity: 2, GenericArguments: [owner, u64Key]),
                    "Unsafe.As",
                    null,
                    [value],
                    CallDispatch.Direct,
                    new TypeConstraint.ManagedByRef(u64Key, evidence),
                    evidence,
                    [new TypeConstraint.ManagedByRef(owner, evidence)])
                {
                    GenericArgumentsProven = true
                };
            }

            return null;
        }

        private static (TypeKey Key, TypeConstraint Constraint)? ResolveElementType(
            TypeConstraint arrayType,
            EvidenceSet evidence,
            IInstanceFieldLookup? lookup,
            TypeKey context,
            out bool isPrimitive)
        {
            isPrimitive = false;
            if (!ManagedArrayType.TryElement(arrayType, out var element)
                || ArrayAddressing.ElementKey(element) is not { } elementKey)
            {
                return null;
            }

            TypeConstraint? primitive = elementKey switch
            {
                { Namespace: "System", Name: "Boolean" } => new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
                { Namespace: "System", Name: "Char" } => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, IsCharacter: true),
                { Namespace: "System", Name: "SByte" } => new TypeConstraint.Integer(8, Signedness.Signed, evidence),
                { Namespace: "System", Name: "Byte" } => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
                { Namespace: "System", Name: "Int16" } => new TypeConstraint.Integer(16, Signedness.Signed, evidence),
                { Namespace: "System", Name: "UInt16" } => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence),
                { Namespace: "System", Name: "Int32" } => new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                { Namespace: "System", Name: "UInt32" } => new TypeConstraint.Integer(32, Signedness.Unsigned, evidence),
                { Namespace: "System", Name: "Int64" } => new TypeConstraint.Integer(64, Signedness.Signed, evidence),
                { Namespace: "System", Name: "UInt64" } => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence),
                { Namespace: "System", Name: "Single" } => new TypeConstraint.Float(32, evidence),
                { Namespace: "System", Name: "Double" } => new TypeConstraint.Float(64, evidence),
                _ => null
            };
            if (primitive is not null)
            {
                isPrimitive = true;
                return (elementKey, primitive);
            }

            // ECMA-334 §23.3：fixed / Unsafe.AsPointer 只能用于非托管值类型数组，绝不能用于托管引用数组（Sprite[] / object[] / string[]）。
            if (lookup is null
                || lookup.IsValueType(elementKey, context) != true
                || (lookup.ValueTypeInstanceFields(elementKey, context) is { IsDefaultOrEmpty: false } fields
                    && fields.Any(f => f.Type is TypeConstraint.ManagedReference)))
            {
                return null;
            }

            return (elementKey, new TypeConstraint.ManagedValue(elementKey, evidence));
        }

        /// <summary>收集仍作为托管数组使用的局部（用于索引、取 Length、作为托管数组形参传入）：绝不把写进这些局部的表达式改写成裸指针。</summary>
        private static HashSet<int> CollectManagedArrayLocals(SemanticMethod method)
        {
            var managed = new HashSet<int>();
            foreach (var node in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All))
            {
                switch (node)
                {
                    case SemanticExpression.ArrayElement { Array: SemanticExpression.Local local }:
                        managed.Add(local.Id);
                        break;
                    case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local local }:
                        managed.Add(local.Id);
                        break;
                    case SemanticExpression.Call call:
                        if (call.Receiver is SemanticExpression.Local recv)
                        {
                            managed.Add(recv.Id);
                        }

                        if (!call.Arguments.IsDefaultOrEmpty && !call.ParameterTypes.IsDefaultOrEmpty)
                        {
                            for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                            {
                                if (call.Arguments[i] is SemanticExpression.Local arg
                                    && call.ParameterTypes[i] is TypeConstraint.ManagedReference)
                                {
                                    managed.Add(arg.Id);
                                }
                            }
                        }

                        break;
                    // Span<T> / ReadOnlySpan<T> 第 0 格的数据起点（`arr + 32`）由结构化层 StructuredSpanFromArrayPass 整颗认回 `new Span<T>(arr)`：
                    // 绝不能提前改写成 `Unsafe.AsPointer`。
                    case SemanticExpression.RuntimeIntrinsic
                    {
                        Name: RegisterLanes.Insert,
                        Arguments: [_, var lane, SemanticExpression.Local laneLocal],
                        Type: TypeConstraint.ManagedValue { Type: var spanType }
                    } when SemanticLoweringSession.IsSpanLike(spanType)
                        && SemanticConstants.TryInt64(lane, out var laneIndex)
                        && laneIndex == 0:
                        managed.Add(laneLocal.Id);
                        break;
                }
            }

            return managed;
        }
    }
}
