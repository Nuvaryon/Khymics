using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static partial class JointAccessPathSolver
{
    // =========================================================================
    // 5. 统一线性/符号访问路径读写解析与宽写按叶切片
    // =========================================================================

    private static (SemanticMethod Method, int Folded) ResolveUnifiedAccessPaths(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        IAbiLayoutClassifier? abi,
        IConstantMemoryReader? constants,
        bool exactLoads,
        bool includeStores,
        bool includeLoads,
        FragmentAccessFacts? fragment)
    {
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup, abi);
        var vectorOffset = ManagedArrayType.LayoutFor(pointerSize).VectorOffset;
        var current = fragment is null ? PinHoistedArrayDataPointers(method, vectorOffset) : method;
        var folded = 0;

        // 0) 原始多块分段值类型整拷归并（如 44B `RaycastHit` 由 `ldp q0, q1` + `ldr x9` + `ldr w8` 从 `array[i]` 分段拷入 `tmp` -> `tmp = array[i]`）
        if (fragment is null && includeStores)
        {
            var rawPiecewise = CoalescePiecewiseRawStructCopies(current, lookup, abi, pointerSize);
            if (rawPiecewise.Folded > 0)
            {
                current = rawPiecewise.Method;
                folded += rawPiecewise.Folded;
            }
        }

        // 0b) 为一维数组元素读取但尚未携带元素类型的 `ArrayElement { Type: Unknown }` 先补全元素类型并同步单定义承载局部，
        //     使下游 `load.unknown(holder, off)` 直接按元素类型解析实例字段（`UnknownLoadCollectionOwnerTests`）！
        if (fragment is null)
        {
            var preContext = current.Method.DeclaringType;
            var preTyped = InferUntypedArrayElementTypes(current, lookup, preContext);
            if (!ReferenceEquals(preTyped, current))
            {
                current = preTyped;
                folded++;
            }
        }

        var context = current.Method.DeclaringType;
        var staticLookup = lookup as IStaticFieldLookup;
        var hasAnyLambda = false;
        var candidateBlockIds = new HashSet<int>();
        foreach (var blk in current.Blocks)
        {
            var blkRelevant = false;
            foreach (var st in blk.Statements)
            {
                if (includeStores
                    && (st is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" }
                        || (staticLookup is not null
                            && st is SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" } })))
                {
                    blkRelevant = true;
                }

                if (includeLoads
                    && st is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.Unknown }, Value.Type: not TypeConstraint.Unknown })
                {
                    blkRelevant = true;
                }

                if (!blkRelevant || !hasAnyLambda)
                {
                    foreach (var n in SemanticExpressionWalk.All(st))
                    {
                        if (includeLoads && n is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" })
                        {
                            blkRelevant = true;
                        }
                        else if (n is SemanticExpression.Lambda)
                        {
                            hasAnyLambda = true;
                        }

                        if (blkRelevant && hasAnyLambda)
                        {
                            break;
                        }
                    }
                }
            }

            if (blkRelevant)
            {
                candidateBlockIds.Add(blk.Id);
            }
        }

        if (candidateBlockIds.Count > 0)
        {
            var resolver = new AccessPathResolver(lookup, context, abi?.AbiDescriptor.Abi ?? current.Abi);
            var facts = new AccessPathFacts(current, lookup, fragment?.Definitions, pointerSize);
            resolver.Definition = facts.SingleDefinition;
            resolver.ArrayRankWitnesses = () => facts.ArrayRankWitnesses;
            var evaluator = new AddressEvaluator(facts);
            var state = JointAnalysisState.Build(current, lookup, abi);

            // 收集仍有高通道 `load.compound_part(tok, k >= 1)` 依赖的局部，禁止将 16B `load.compound` 过早坍缩成首标量字段！
            var highLaneExtractedLocals = CollectHighLaneExtractedLocals(current);
            var floatSinkGprLocals = includeLoads ? CollectFloatOnlyGprLoadLocals(current, lookup, context) : null;
            HashSet<int>? retypedFloatGprIds = null;
            Dictionary<int, TypeConstraint>? retypedAggregateLoadTypes = null;

            var rewritten = new Dictionary<int, SemanticBlock>();

            foreach (var blk in current.Blocks)
            {
                if (!candidateBlockIds.Contains(blk.Id))
                {
                    continue;
                }

                var output = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length + 4);
                var changed = false;

            for (var idx = 0; idx < blk.Statements.Length; idx++)
            {
                evaluator.Use = (blk.Id, idx);
                evaluator.Statement = blk.Statements[idx];
                var stmt = blk.Statements[idx];

                // A. 解析存储指令（含同块后继全覆盖死写消去、填充零写消去、整槽字段/元素写、双通道拆写与 SIMD 宽写按叶切分）
                if (includeStores && stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store)
                {
                    if (IsOverwrittenBySubsequentSameBlockStore(blk.Statements, idx, facts.SingleDefinitions, pointerSize))
                    {
                        folded++;
                        changed = true;
                        continue;
                    }

                    var killedAfter = CollectSubsequentSameBlockKilledRanges(blk.Statements, idx, lookup, context, facts.SingleDefinitions, pointerSize);
                    if (TryResolveStoreStatement(store, evaluator, resolver, state, lookup, staticLookup, constants, facts.SingleDefinitions, context, pointerSize, out var storeReplacement, killedAfter))
                    {
                        output.AddRange(storeReplacement);
                        folded += Math.Max(1, storeReplacement.Length);
                        changed = true;
                        continue;
                    }
                }

                // A2. 静态字段写屏障 `call.unknown(staticStoragePtr, val)` 折叠与冗余屏障消去
                if (includeStores
                    && staticLookup is not null
                    && stmt is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "call.unknown",
                            Arguments: [var wbDst, var wbVal]
                        } wbCall
                    }
                    && SymbolicAddressLattice.TryEvaluate(wbDst, state, out var wbSym)
                    && wbSym.IsConstantOffsetFromRoot
                    && wbSym.Root is { Kind: SymRootKind.StaticFields, Type: { } wbStaticOwner }
                    && TryResolveStaticFieldAtOffset(wbStaticOwner, wbSym.Displacement, 0, wbVal.Type, lookup, staticLookup, resolver, context, pointerSize, wbCall.Evidence, out var wbTarget)
                    && !AccessPathResolver.IsReadOnlyRuntimeMember(wbTarget))
                {
                    var wbRhs = CoerceStoredValueForTarget(wbVal, wbTarget.Type, lookup, context, pointerSize, wbCall.Evidence, facts.SingleDefinitions);
                    if (output.Count > 0
                        && output[^1] is SemanticStatement.Assign { Target: var prevTgt, Value: var prevVal }
                        && SemanticDefinitions.StructurallyEqual(prevTgt, wbTarget)
                        && SemanticDefinitions.StructurallyEqual(prevVal, wbRhs))
                    {
                        folded++;
                        changed = true;
                        continue;
                    }

                    output.Add(new SemanticStatement.Assign(wbTarget, wbRhs, stmt.Evidence));
                    folded++;
                    changed = true;
                    continue;
                }

                // B. 解析加载指令（含字符串槽解引用、跨分支汇合静态字段、实例/数组/多维数组/Span 元素、整值与标量内部窄读）
                if (includeLoads)
                {
                    var protectWideToken = stmt is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local aTgt,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown" } aLoad
                    }
                        && highLaneExtractedLocals.Contains(aTgt.Id)
                        && !(aTgt.Type is TypeConstraint.ManagedValue { Type: var aTgtVt }
                            && !BitSliceAlgebra.IsPrimitiveSystemValueType(aTgtVt)
                            && lookup.UnboxedInstanceSize(aTgtVt, context) == (aLoad.AccessWidth > 0 ? aLoad.AccessWidth : pointerSize * 2)
                            && (aLoad.Arguments.Length == 1
                                || (aLoad.Arguments.Length == 2
                                    && SymbolicAddressLattice.TryEvaluateConstantInt64(aLoad.Arguments[1], facts.SingleDefinitions, out var aDisp)
                                    && aDisp == 0)));

                    if (!protectWideToken)
                    {
                        var topAssignTargetType = stmt is SemanticStatement.Assign { Target: var t } ? t.Type : null;
                        var topAssignRhs = stmt is SemanticStatement.Assign a ? a.Value : null;
                        var before = folded;
                        var nextStmt = SemanticExpressionRewrite.Statement(stmt, expr =>
                        {
                            if (expr is SemanticExpression.Unary
                                {
                                    Operator: ("cast" or "bit_cast") and var outerCastOp,
                                    Type: (TypeConstraint.ManagedValue or TypeConstraint.ManagedReference or TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Enum) and var castTgt,
                                    Operand: SemanticExpression.RuntimeIntrinsic
                                    {
                                        Name: "load.unknown" or "load.compound",
                                        Arguments.Length: >= 1 and <= 2
                                    } innerCastLoad
                                }
                                && (outerCastOp == "cast"
                                    || (castTgt is TypeConstraint.Float or TypeConstraint.Integer
                                        && (innerCastLoad.Type is TypeConstraint.Unknown
                                            || UnifiedMemoryFacts.Width(innerCastLoad.Type, pointerSize) == UnifiedMemoryFacts.Width(castTgt, pointerSize))))
                                && !FrameByteIntervals.IsVolatileOrAcquireLoad(innerCastLoad)
                                && TryResolveLoadExpression(innerCastLoad, castTgt, exactLoads, evaluator, resolver, state, lookup, staticLookup, facts.SingleDefinitions, context, pointerSize, out var resolvedCastLoad)
                                && (TypeConstraintShape.Same(resolvedCastLoad.Type, castTgt)
                                    || AccessPathTyping.Fits(resolvedCastLoad.Type, castTgt, pointerSize)))
                            {
                                folded++;
                                return CoerceLoadedValue(resolvedCastLoad, castTgt, pointerSize, expr.Evidence);
                            }

                            if (expr is SemanticExpression.Unary
                                {
                                    Operator: "float_convert" or "cast" or "bit_cast" or "truncate",
                                    Type: TypeConstraint.Float { Width: 32 } f32CastType,
                                    Operand: SemanticExpression.RuntimeIntrinsic
                                    {
                                        Name: "load.unknown" or "load.compound",
                                        Type: TypeConstraint.Float { Width: 64 },
                                        Arguments.Length: >= 1 and <= 2
                                    } dPairLoad
                                }
                                && !FrameByteIntervals.IsVolatileOrAcquireLoad(dPairLoad)
                                && !TryResolveLoadExpression(dPairLoad, dPairLoad.Type, exactLoads: true, evaluator, resolver, state, lookup, staticLookup, facts.SingleDefinitions, context, pointerSize, out _)
                                && TryResolveLoadExpression(dPairLoad with { Type = f32CastType, AccessWidth = 4 }, f32CastType, exactLoads, evaluator, resolver, state, lookup, staticLookup, facts.SingleDefinitions, context, pointerSize, out var resolvedLowFloat)
                                && resolvedLowFloat.Type is TypeConstraint.Float { Width: 32 })
                            {
                                folded++;
                                return resolvedLowFloat;
                            }

                            if (expr is not SemanticExpression.RuntimeIntrinsic
                                {
                                    Name: "load.unknown" or "load.compound",
                                    Arguments.Length: >= 1 and <= 2
                                } load
                                || FrameByteIntervals.IsVolatileOrAcquireLoad(load))
                            {
                                return expr;
                            }

                            var localExpectedType = ReferenceEquals(expr, topAssignRhs) ? topAssignTargetType : null;
                            if (ReferenceEquals(expr, topAssignRhs)
                                && stmt is SemanticStatement.Assign { Target: SemanticExpression.Local fgLoc }
                                && floatSinkGprLocals is not null
                                && floatSinkGprLocals.TryGetValue(fgLoc.Id, out var sinkFltType)
                                && TryResolveLoadExpression(load with { Type = sinkFltType }, sinkFltType, exactLoads, evaluator, resolver, state, lookup, staticLookup, facts.SingleDefinitions, context, pointerSize, out var resolvedFloatGpr)
                                && resolvedFloatGpr.Type is TypeConstraint.Float)
                            {
                                (retypedFloatGprIds ??= []).Add(fgLoc.Id);
                                folded++;
                                return resolvedFloatGpr;
                            }

                            if (TryResolveLoadExpression(load, localExpectedType, exactLoads, evaluator, resolver, state, lookup, staticLookup, facts.SingleDefinitions, context, pointerSize, out var resolvedLoad))
                            {
                                folded++;
                                return resolvedLoad;
                            }

                            return expr;
                        });

                        // 当局部赋值的右值已由 Unknown（或仅流向纯浮点汇点的 GPR 加载局部，或 8B 向量对加载解析成 >8B 结构体值如 `arr[num]`）具名化时，同步更新单定义局部目标类型
                        if (nextStmt is SemanticStatement.Assign
                            {
                                Target: SemanticExpression.Local uLoc,
                                Value: { Type: not TypeConstraint.Unknown } rVal
                            } uAssign)
                        {
                            if (uLoc.Type is TypeConstraint.Unknown || (retypedFloatGprIds is not null && retypedFloatGprIds.Contains(uLoc.Id)))
                            {
                                nextStmt = uAssign with { Target = uLoc with { Type = rVal.Type } };
                            }
                            else if (uLoc.Type is TypeConstraint.Float { Width: 64 } or TypeConstraint.Integer { Width: 64 }
                                && rVal.Type is TypeConstraint.ManagedValue { Type: var aggVt }
                                && !BitSliceAlgebra.IsPrimitiveSystemValueType(aggVt)
                                && lookup.UnboxedInstanceSize(aggVt, context) is > 8
                                && facts.SingleDefinitions.ContainsKey(uLoc.Id))
                            {
                                nextStmt = uAssign with { Target = uLoc with { Type = rVal.Type } };
                                (retypedAggregateLoadTypes ??= [])[uLoc.Id] = rVal.Type;
                            }
                        }

                        if (folded != before || !ReferenceEquals(nextStmt, stmt))
                        {
                            stmt = nextStmt;
                            changed = true;
                        }
                    }
                }

                output.Add(stmt);
            }

            if (changed)
            {
                rewritten[blk.Id] = blk with { Statements = output.ToImmutable() };
            }
        }

        if (rewritten.Count > 0)
        {
            current = SemanticReachability.KeepReachable(current, rewritten);
            if ((retypedFloatGprIds is { Count: > 0 } && floatSinkGprLocals is not null)
                || retypedAggregateLoadTypes is { Count: > 0 })
            {
                current = SemanticExpressionMap.Map(current, e =>
                {
                    if (e is SemanticExpression.Unary
                        {
                            Operator: "cast" or "bit_cast" or "float_convert",
                            Type: TypeConstraint.Float { Width: var ufw },
                            Operand: SemanticExpression.Local ul
                        }
                        && retypedFloatGprIds is not null
                        && retypedFloatGprIds.Contains(ul.Id)
                        && floatSinkGprLocals is not null
                        && floatSinkGprLocals.TryGetValue(ul.Id, out var uft)
                        && uft.Width == ufw)
                    {
                        return ul with { Type = uft };
                    }

                    return e is SemanticExpression.Local rl
                        ? retypedFloatGprIds is not null && retypedFloatGprIds.Contains(rl.Id) && floatSinkGprLocals is not null && floatSinkGprLocals.TryGetValue(rl.Id, out var ft)
                            ? rl with { Type = ft }
                            : retypedAggregateLoadTypes is not null && retypedAggregateLoadTypes.TryGetValue(rl.Id, out var aggT)
                                ? rl with { Type = aggT }
                                : e
                        : e;
                });
            }
        }
        }

        // C. 递归解析嵌套 Lambda `Graph` 中的访问路径（如闭包体内已提升的值类型/浮点局部零偏移读写）
        if (fragment is null && hasAnyLambda)
        {
            var lambdaFolded = 0;
            var withLambdas = SemanticExpressionMap.Map(
                current,
                expr =>
                {
                    if (expr is SemanticExpression.Lambda { Graph: { } g } lam)
                    {
                        var sub = ResolveUnifiedAccessPaths(g, lookup, abi, constants, exactLoads, includeStores, includeLoads, fragment: null);
                        if (sub.Folded > 0)
                        {
                            lambdaFolded += sub.Folded;
                            return lam with { Graph = sub.Method };
                        }
                    }
                    else if (expr is SemanticExpression.Lambda { Graph: null, Body.IsDefaultOrEmpty: false } bodyLam)
                    {
                        var synthetic = new SemanticMethod(
                            current.Method,
                            isStatic: false,
                            new TypeConstraint.Unknown(bodyLam.Evidence),
                            bodyLam.Parameters)
                        {
                            EntryBlockId = 0
                        };
                        synthetic.AddBlock(new SemanticBlock(0, bodyLam.Body, ImmutableArray<int>.Empty));
                        var sub = ResolveUnifiedAccessPaths(synthetic, lookup, abi, constants, exactLoads, includeStores, includeLoads, fragment: null);
                        if (sub.Folded > 0 && sub.Method.Blocks.Count == 1)
                        {
                            lambdaFolded += sub.Folded;
                            return bodyLam with { Body = sub.Method.Blocks[0].Statements };
                        }
                    }

                    return expr;
                });
            if (lambdaFolded > 0)
            {
                current = withLambdas;
                folded += lambdaFolded;
            }
        }

        return (current, folded);
    }

    private static SemanticMethod PinHoistedArrayDataPointers(SemanticMethod method, int vectorOffset)
    {
        var hasCandidate = false;
        foreach (var blk in method.Blocks)
        {
            foreach (var st in blk.Statements)
            {
                if (st is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local,
                        Value: SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Call, Right: var hdrSide }
                    }
                    && AccessPathFacts.TryInteger(hdrSide, out var hdr) && hdr == vectorOffset)
                {
                    hasCandidate = true;
                    break;
                }
            }

            if (hasCandidate)
            {
                break;
            }
        }

        if (!hasCandidate)
        {
            return method;
        }

        var assigns = AccessPathFacts.CollectAssignmentsByLocal(method);
        var nextLocal = NextFreshLocalId(method);
        var changed = false;
        var blocks = new List<SemanticBlock>(method.Blocks.Count);

        foreach (var blk in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? builder = null;
            for (var i = 0; i < blk.Statements.Length; i++)
            {
                var st = blk.Statements[i];
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local ptrLoc, Value: var rhs } assign
                    && assigns.TryGetValue(ptrLoc.Id, out var defs) && defs.Count == 1
                    && rhs is SemanticExpression.Binary { Operator: "+", Left: var arrSide, Right: var hdrSide } bin
                    && AccessPathFacts.TryInteger(hdrSide, out var hdr) && hdr == vectorOffset
                    && arrSide is SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Call
                    && ManagedArrayType.IsSingleDimensional(arrSide.Type))
                {
                    builder ??= CreatePrefix(blk, i);
                    var snap = new SemanticExpression.Local(nextLocal++, null, arrSide.Type, arrSide.Evidence);
                    builder.Add(new SemanticStatement.Assign(snap, arrSide, assign.Evidence));
                    builder.Add(assign with { Value = bin with { Left = snap } });
                    changed = true;
                    continue;
                }

                builder?.Add(st);
            }

            blocks.Add(builder is null ? blk : blk with { Statements = builder.ToImmutable() });
        }

        return changed ? SemanticReachability.WithBlocks(method, blocks) : method;

        static ImmutableArray<SemanticStatement>.Builder CreatePrefix(SemanticBlock b, int upto)
        {
            var res = ImmutableArray.CreateBuilder<SemanticStatement>(b.Statements.Length + 2);
            res.AddRange(b.Statements.Take(upto));
            return res;
        }
    }

    private static Dictionary<int, TypeConstraint.Float>? CollectFloatOnlyGprLoadLocals(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        Dictionary<int, (int BitWidth, Khymics.Decompiler.Evidence.EvidenceSet Ev)>? candidates = null;
        var defCounts = new Dictionary<int, int>();
        foreach (var st in method.Blocks.SelectMany(b => b.Statements))
        {
            if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tl, Value: var rhs })
            {
                defCounts[tl.Id] = defCounts.GetValueOrDefault(tl.Id) + 1;
                var candidateWidth = tl.Type switch
                {
                    TypeConstraint.Integer { Width: (32 or 64) and var iw } => iw,
                    TypeConstraint.Float { Width: (32 or 64) and var fw } => fw,
                    _ => 0
                };
                if (candidateWidth > 0
                    && rhs is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown",
                        AccessWidth: var aw,
                        Type: TypeConstraint.Integer { Width: 32 or 64 } or TypeConstraint.Unknown
                    }
                    && (aw == 0 || aw * 8 == candidateWidth))
                {
                    (candidates ??= [])[tl.Id] = (candidateWidth, tl.Evidence);
                }
            }
        }

        if (candidates is null || candidates.Count == 0)
        {
            return null;
        }

        foreach (var id in candidates.Keys.Where(id => defCounts.GetValueOrDefault(id) != 1).ToArray())
        {
            candidates.Remove(id);
        }

        if (candidates.Count == 0)
        {
            return null;
        }

        var readCounts = new Dictionary<int, int>();
        var floatSinkCounts = new Dictionary<int, int>();
        foreach (var st in method.Blocks.SelectMany(b => b.Statements))
        {
            if (st is SemanticStatement.Assign { Target: var aTgt, Value: var aVal })
            {
                if (aTgt is not SemanticExpression.Local)
                {
                    foreach (var n in SemanticExpressionWalk.All(aTgt))
                    {
                        if (n is SemanticExpression.Local rl && candidates.ContainsKey(rl.Id))
                        {
                            readCounts[rl.Id] = readCounts.GetValueOrDefault(rl.Id) + 1;
                        }
                    }
                }

                if (aVal is SemanticExpression.Local directLoc
                    && candidates.TryGetValue(directLoc.Id, out var dInfo)
                    && aTgt.Type is TypeConstraint.Float { Width: var afw } && afw == dInfo.BitWidth)
                {
                    readCounts[directLoc.Id] = readCounts.GetValueOrDefault(directLoc.Id) + 1;
                    floatSinkCounts[directLoc.Id] = floatSinkCounts.GetValueOrDefault(directLoc.Id) + 1;
                    continue;
                }

                ScanFloatSinksInExpr(aVal);
                continue;
            }

            if (st is SemanticStatement.Return { Value: SemanticExpression.Local retLoc }
                && candidates.TryGetValue(retLoc.Id, out var rInfo)
                && method.ReturnType is TypeConstraint.Float { Width: var rfw } && rfw == rInfo.BitWidth)
            {
                readCounts[retLoc.Id] = readCounts.GetValueOrDefault(retLoc.Id) + 1;
                floatSinkCounts[retLoc.Id] = floatSinkCounts.GetValueOrDefault(retLoc.Id) + 1;
                continue;
            }

            foreach (var root in SemanticExpressionWalk.Roots(st))
            {
                ScanFloatSinksInExpr(root);
            }
        }

        Dictionary<int, TypeConstraint.Float>? result = null;
        foreach (var (id, (bw, ev)) in candidates)
        {
            var tot = readCounts.GetValueOrDefault(id);
            if (tot > 0 && floatSinkCounts.GetValueOrDefault(id) == tot)
            {
                (result ??= [])[id] = new TypeConstraint.Float(bw, ev);
            }
        }

        return result;

        static SemanticExpression PeelFloatCast(SemanticExpression expr, int expectedBits) =>
            expr is SemanticExpression.Unary
            {
                Operator: "cast" or "bit_cast" or "float_convert",
                Type: TypeConstraint.Float { Width: var ufw },
                Operand: var inner
            } && ufw == expectedBits
                ? inner
                : expr;

        void ScanFloatSinksInExpr(SemanticExpression rootExpr)
        {
            foreach (var n in SemanticExpressionWalk.All(rootExpr))
            {
                if (n is SemanticExpression.Local l && candidates.ContainsKey(l.Id))
                {
                    readCounts[l.Id] = readCounts.GetValueOrDefault(l.Id) + 1;
                }
                else if (n is SemanticExpression.Call c && !c.ParameterTypes.IsDefaultOrEmpty)
                {
                    for (var i = 0; i < Math.Min(c.Arguments.Length, c.ParameterTypes.Length); i++)
                    {
                        if (c.ParameterTypes[i] is TypeConstraint.Float { Width: var cfw }
                            && PeelFloatCast(c.Arguments[i], cfw) is SemanticExpression.Local al
                            && candidates.TryGetValue(al.Id, out var ci)
                            && cfw == ci.BitWidth)
                        {
                            floatSinkCounts[al.Id] = floatSinkCounts.GetValueOrDefault(al.Id) + 1;
                        }
                    }
                }
                else if (n is SemanticExpression.NewObject no && !no.Arguments.IsDefaultOrEmpty)
                {
                    var pTypes = !no.ParameterTypes.IsDefaultOrEmpty
                        ? no.ParameterTypes
                        : (lookup as IConstructorSignatureLookup)?.ConstructorParameterTypes(no.ObjectType, no.Arguments.Length) ?? [];
                    if (pTypes.IsDefaultOrEmpty
                        && lookup.ValueTypeInstanceFields(no.ObjectType, context) is { } vf
                        && vf.Length == no.Arguments.Length)
                    {
                        pTypes = [.. vf.Select(f => f.Type)];
                    }

                    for (var i = 0; i < Math.Min(no.Arguments.Length, pTypes.Length); i++)
                    {
                        if (pTypes[i] is TypeConstraint.Float { Width: var nfw }
                            && PeelFloatCast(no.Arguments[i], nfw) is SemanticExpression.Local al
                            && candidates.TryGetValue(al.Id, out var ni)
                            && nfw == ni.BitWidth)
                        {
                            floatSinkCounts[al.Id] = floatSinkCounts.GetValueOrDefault(al.Id) + 1;
                        }
                    }
                }
            }
        }
    }

    private static HashSet<int> CollectHighLaneExtractedLocals(SemanticMethod method)
    {
        var result = new HashSet<int>();
        foreach (var expr in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [SemanticExpression.Local srcLoc, var laneArg, ..]
                }
                && SemanticConstants.TryInt64(laneArg, out var lane) && lane >= 1)
            {
                result.Add(srcLoc.Id);
            }
            else if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.ext",
                    Arguments: [var vn, var vm, var shiftArg]
                }
                && SemanticConstants.TryInt64(shiftArg, out var shift) && shift > 0)
            {
                if (vn is SemanticExpression.Local vnLoc)
                {
                    result.Add(vnLoc.Id);
                }

                if (vm is SemanticExpression.Local vmLoc)
                {
                    result.Add(vmLoc.Id);
                }
            }
        }

        return result;
    }

    private static bool IsOverwrittenBySubsequentSameBlockStore(
        ImmutableArray<SemanticStatement> stmts,
        int storeIndex,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        int pointerSize)
    {
        if (!TryExtractGeneralStoreRange(stmts[storeIndex], singleDefs, pointerSize, out var baseExpr, out var sStart, out var sEnd))
        {
            return false;
        }

        var sameBlockLimit = Math.Min(stmts.Length, storeIndex + 32);
        for (var j = storeIndex + 1; j < sameBlockLimit; j++)
        {
            var next = stmts[j];
            if (TryExtractGeneralStoreRange(next, singleDefs, pointerSize, out var nextBase, out var nStart, out var nEnd)
                && SameMemoryBase(baseExpr, nextBase, singleDefs))
            {
                // 被后续更宽或等宽的写完全覆盖（如 InAppBrowser.OpenURL 先写 `[112, 113) = 0` 紧接着 `[112, 120) = null`）
                if (nStart <= sStart && nEnd >= sEnd)
                {
                    // 确保本条后续写的右值本身没有先读取被覆盖区间
                    var addrIdx = UnifiedMemoryFacts.StoreBaseIndex((SemanticStatement.StoreIntrinsic)next) ?? 1;
                    var readsBeforeOverwrite = ((SemanticStatement.StoreIntrinsic)next).Arguments.Take(addrIdx)
                        .SelectMany(SemanticExpressionWalk.All)
                        .Any(n => n is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" });
                    return !readsBeforeOverwrite;
                }
            }

            if (next is SemanticStatement.MemoryFence)
            {
                return false;
            }

            if (SemanticExpressionWalk.All(next).Any(n =>
                n is SemanticExpression.Call
                || n is SemanticExpression.RuntimeIntrinsic { Name: var rn }
                    && (rn.StartsWith("load.", StringComparison.Ordinal) || rn.StartsWith("call.", StringComparison.Ordinal))))
            {
                return false;
            }

            var wr = SemanticVariableWrites.Of(next);
            if (SemanticExpressionWalk.All(baseExpr).Any(n => n is SemanticExpression.Local l && wr.Locals.Contains(l.Id)))
            {
                return false;
            }
        }

        return false;
    }

    private static bool TryExtractGeneralStoreRange(
        SemanticStatement stmt,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        int pointerSize,
        out SemanticExpression baseExpr,
        out long start,
        out long end)
    {
        baseExpr = default!;
        start = 0;
        end = 0;

        if (stmt is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments: var args } store
            || UnifiedMemoryFacts.StoreBaseIndex(store) is not { } addrIdx
            || addrIdx < 1 || addrIdx >= args.Length
            || args.Length > addrIdx + 2)
        {
            return false;
        }

        long extra = 0;
        if (args.Length == addrIdx + 2 && !SymbolicAddressLattice.TryEvaluateConstantInt64(args[addrIdx + 1], singleDefs, out extra))
        {
            return false;
        }

        var width = store.AccessWidth > 0
            ? store.AccessWidth
            : (store.Name == "store.compound" ? pointerSize * 2 : UnifiedMemoryFacts.Width(args[0].Type, pointerSize) ?? 0);
        if (width <= 0)
        {
            return false;
        }

        var rawBase = args[addrIdx];
        if (UnifiedMemoryFacts.TryAddress(rawBase, out var peeled, out var baked))
        {
            rawBase = peeled;
            extra += baked;
        }

        baseExpr = rawBase;
        start = extra;
        end = extra + width;
        return true;
    }

    private static bool TryResolveLoadExpression(
        SemanticExpression.RuntimeIntrinsic load,
        TypeConstraint? expectedTargetType,
        bool exactLoads,
        AddressEvaluator evaluator,
        AccessPathResolver resolver,
        JointAnalysisState state,
        IInstanceFieldLookup lookup,
        IStaticFieldLookup? staticLookup,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        TypeKey context,
        int pointerSize,
        out SemanticExpression resolved)
    {
        resolved = default!;
        long disp = 0;
        var hasConstDisp = load.Arguments.Length == 1
            || SymbolicAddressLattice.TryEvaluateConstantInt64(load.Arguments[1], singleDefs, out disp);

        // 1) 字串字面量槽解引用：`load.unknown(metadata.string:..., 0)` -> `metadata.string:...`
        if (hasConstDisp && disp == 0)
        {
            var derefArg = SemanticDefinitions.Deref(load.Arguments[0], singleDefs);
            if (derefArg is SemanticExpression.RuntimeIntrinsic { Name: var mName } strIntr
                && mName.StartsWith("metadata.string:", StringComparison.Ordinal))
            {
                resolved = strIntr;
                return true;
            }
        }

        // 1b) 零偏移标量局部或值类型表达式自身读取（如栈槽已提升为值类型局部或 `_variants.GetEnumerator()` 物化后遗留的 `load.compound(valExpr, 0)`；绝不匹配 64 位裸指针 `Integer`！）
        if (hasConstDisp && disp == 0 && load.Name == "load.unknown"
            && load.Arguments[0] is SemanticExpression.Local scalarSrcLoc
            && (scalarSrcLoc.Type is TypeConstraint.Float or TypeConstraint.Enum
                || scalarSrcLoc.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int32" or "UInt32" or "Int64" or "UInt64" or "Single" or "Double" or "Boolean" or "Byte" or "SByte" or "Int16" or "UInt16" or "Char" } }))
        {
            var srcBytes = UnifiedMemoryFacts.FieldByteWidth(scalarSrcLoc.Type, lookup, context, pointerSize) ?? 0;
            var reqBytes = load.AccessWidth > 0 ? load.AccessWidth : UnifiedMemoryFacts.FieldByteWidth(expectedTargetType ?? load.Type, lookup, context, pointerSize) ?? srcBytes;
            if (srcBytes > 0 && srcBytes == reqBytes)
            {
                resolved = CoerceLoadedValue(scalarSrcLoc, load.Type, pointerSize, load.Evidence);
                return true;
            }
        }

        if (hasConstDisp && disp == 0
            && load.Name is "load.compound" or "load.unknown")
        {
            var targetConstraint = expectedTargetType ?? load.Type;
            var peeledLoadSrc = JointAnalysisState.PeelAddressCasts(load.Arguments[0]);
            if (peeledLoadSrc is SemanticExpression.AddressOf { Target: var addrOfTarget })
            {
                peeledLoadSrc = addrOfTarget;
            }
            else if (peeledLoadSrc is SemanticExpression.Local plLoc
                && singleDefs.TryGetValue(plLoc.Id, out var plDef))
            {
                if (!EvaluationEffects.AnyObservable(plDef)
                    && JointAnalysisState.PeelAddressCasts(plDef) is SemanticExpression.AddressOf { Target: var defAddrTarget })
                {
                    peeledLoadSrc = defAddrTarget;
                }
                else if (plLoc.Type is not (TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef)
                    && plDef.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef)
                {
                    peeledLoadSrc = plLoc with { Type = plDef.Type };
                }
            }

            if (peeledLoadSrc is { Type: TypeConstraint.ManagedValue { Type: var mvSrcVt } } mvSrc)
            {
                if (targetConstraint is TypeConstraint.ManagedValue { Type: var tgtMvVt } && AccessPathFacts.SameType(mvSrcVt, tgtMvVt))
                {
                    resolved = TypeConstraintShape.Same(mvSrc.Type, targetConstraint)
                        ? mvSrc
                        : (mvSrc is SemanticExpression.Local mvl ? mvl with { Type = targetConstraint }
                            : mvSrc is SemanticExpression.Parameter mvp ? mvp with { Type = targetConstraint }
                            : mvSrc);
                    return true;
                }

                if (load.Name == "load.compound" && targetConstraint is TypeConstraint.ManagedReference)
                {
                    resolved = new SemanticExpression.Unary("box", mvSrc, targetConstraint, load.Evidence);
                    return true;
                }
            }
            else if (peeledLoadSrc is (SemanticExpression.Parameter or SemanticExpression.Local) and { Type: TypeConstraint.ManagedByRef { Type: var brVt } } brSrc
                && targetConstraint is TypeConstraint.ManagedValue { Type: var tgtVt }
                && AccessPathFacts.SameType(brVt, tgtVt))
            {
                resolved = brSrc switch
                {
                    SemanticExpression.Parameter p => p with { Type = targetConstraint },
                    SemanticExpression.Local l => l with { Type = targetConstraint },
                    _ => brSrc
                };
                return true;
            }
        }

        // 2) 跨分支汇合或直接 `StaticFields(T) + off` 静态字段解析（Domain 1）
        if (hasConstDisp
            && staticLookup is not null
            && SymbolicAddressLattice.TryEvaluate(load.Arguments[0], state, out var symAddr)
            && symAddr.IsConstantOffsetFromRoot
            && symAddr.Root is { Kind: SymRootKind.StaticFields, Type: { } staticOwner })
        {
            var staticOff = symAddr.Displacement + disp;
            var effectiveStaticLoadType = load.Type is TypeConstraint.Unknown && expectedTargetType is not null
                ? expectedTargetType
                : load.Type;
            var readW = load.AccessWidth > 0 ? load.AccessWidth : UnifiedMemoryFacts.FieldByteWidth(effectiveStaticLoadType, lookup, context, pointerSize) ?? 0;
            if (expectedTargetType is TypeConstraint.ManagedValue { Type: var expStaticVt }
                && staticLookup.FindStaticField(staticOwner, staticOff, context) is { Type: TypeConstraint.ManagedValue { Type: var dirStaticVt } } fullStatic
                && AccessPathFacts.SameType(expStaticVt, dirStaticVt))
            {
                resolved = new SemanticExpression.Field(fullStatic.Key, null, true, fullStatic.Type, load.Evidence);
                return true;
            }

            if (TryResolveStaticFieldAtOffset(staticOwner, staticOff, readW, effectiveStaticLoadType, lookup, staticLookup, resolver, context, pointerSize, load.Evidence, out resolved))
            {
                return true;
            }

            if (load.AccessWidth > 0
                && UnifiedMemoryFacts.FieldByteWidth(effectiveStaticLoadType, lookup, context, pointerSize) is (1 or 2 or 4) and var narrowStaticBytes
                && narrowStaticBytes < readW
                && effectiveStaticLoadType is TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Enum
                && TryResolveStaticFieldAtOffset(staticOwner, staticOff, narrowStaticBytes, effectiveStaticLoadType, lookup, staticLookup, resolver, context, pointerSize, load.Evidence, out resolved))
            {
                resolved = CoerceLoadedValue(resolved, load.Type, pointerSize, load.Evidence);
                return true;
            }
        }

        // 3) 标准线性地址 + AccessPathResolver 解析（含对象字段、一维及多维 T[,]/T[,,]/T[,,,] 数组、Span<T>、嵌套结构体字段，以及跨块验证后的符号地址回退）
        var linear = hasConstDisp
            ? evaluator.Evaluate(load.Arguments[0], disp, out _)
            : evaluator.Evaluate(
                new SemanticExpression.Binary(
                    "+",
                    load.Arguments[0],
                    load.Arguments[1],
                    new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, load.Evidence),
                    load.Evidence),
                out _);
        if (linear is null)
        {
            var symLoadExpr = hasConstDisp
                ? load.Arguments[0]
                : new SemanticExpression.Binary(
                    "+",
                    load.Arguments[0],
                    load.Arguments[1],
                    new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, load.Evidence),
                    load.Evidence);
            TryBuildLinearAddressFromSymAddr(symLoadExpr, hasConstDisp ? disp : 0, evaluator.Use, state, out linear);
        }

        if (linear is null)
        {
            return false;
        }

        linear = AdjustBoxedStackValueLinear(linear, state.Method, lookup, singleDefs, context, pointerSize);

        var accessType = load.Type is TypeConstraint.Unknown && expectedTargetType is not null and not TypeConstraint.Unknown
            ? expectedTargetType
            : load.Type;
        var accessBytes = load.AccessWidth > 0
            ? load.AccessWidth
            : UnifiedMemoryFacts.FieldByteWidth(accessType, lookup, context, pointerSize) ?? 0;

        resolver.Aggregate = load.Name == "load.compound";
        resolver.AccessBytes = accessBytes;
        resolver.ExactWidth = true;

        if (resolver.Resolve(linear, accessType, load.Evidence, out _) is { } direct)
        {
            resolved = CoerceLoadedValue(direct, load.Type, pointerSize, load.Evidence);
            return true;
        }

        // 若硬件宽读（如 8B `ldr d` 或 16B `ldr q`）无高通道提取且目标类型为窄标量（如 `f32`），且原宽在起点无精确字段，则按窄标量宽度精确解析低通道字段
        if (load.AccessWidth > 0
            && UnifiedMemoryFacts.FieldByteWidth(accessType, lookup, context, pointerSize) is (1 or 2 or 4) and var narrowLoadBytes
            && narrowLoadBytes < accessBytes
            && accessType is TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Enum)
        {
            resolver.Aggregate = false;
            resolver.AccessBytes = narrowLoadBytes;
            resolver.ExactWidth = true;
            if (resolver.Resolve(linear, accessType, load.Evidence, out _) is { } narrowDirect
                && UnifiedMemoryFacts.FieldByteWidth(narrowDirect.Type, lookup, context, pointerSize) == narrowLoadBytes)
            {
                resolved = CoerceLoadedValue(narrowDirect, load.Type, pointerSize, load.Evidence);
                return true;
            }
        }

        if (!exactLoads && load.Name == "load.unknown" && accessBytes is 1 or 2 or 4)
        {
            if (resolver.ResolveFieldInterior(linear, accessBytes, accessType, load.Evidence) is { } interior)
            {
                resolved = interior;
                return true;
            }

            if (accessBytes is 2 or 4 or 8 && resolver.ResolveMergedBytes(linear, accessBytes, accessType, load.Evidence) is { } mergedBytes)
            {
                resolved = mergedBytes;
                return true;
            }
        }

        return false;
    }

    private static bool TryResolveStaticFieldAtOffset(
        TypeKey staticOwner,
        long staticOffset,
        int accessBytes,
        TypeConstraint accessType,
        IInstanceFieldLookup lookup,
        IStaticFieldLookup staticLookup,
        AccessPathResolver resolver,
        TypeKey context,
        int pointerSize,
        EvidenceSet evidence,
        out SemanticExpression resolved)
    {
        resolved = default!;
        if (staticLookup.FindStaticField(staticOwner, staticOffset, context) is { } directStatic)
        {
            var sfExpr = new SemanticExpression.Field(directStatic.Key, null, true, directStatic.Type, evidence);
            var sfWidth = UnifiedMemoryFacts.FieldByteWidth(directStatic.Type, lookup, context, pointerSize);
            if (accessBytes == 0
                || sfWidth == accessBytes
                || ((sfWidth is null || accessBytes <= sfWidth.Value) && AccessPathTyping.Fits(directStatic.Type, accessType, pointerSize)))
            {
                resolved = sfExpr;
                return true;
            }

            if (directStatic.Type is TypeConstraint.ManagedValue { Type: var nestedVt }
                && accessBytes > 0 && sfWidth > accessBytes)
            {
                resolver.AccessBytes = accessBytes;
                resolver.ExactWidth = true;
                if (resolver.ResolveValueField(sfExpr, nestedVt, 0, accessType, evidence) is { } nestedLeaf)
                {
                    resolved = nestedLeaf;
                    return true;
                }
            }
        }

        // 静态块偏移落在一个值类型静态字段内部（如 `UIVertex.s_DefaultColor + 8`）
        for (var back = 1; back <= 128; back++)
        {
            if (staticOffset - back < 0)
            {
                break;
            }

            if (staticLookup.FindStaticField(staticOwner, staticOffset - back, context) is { Type: TypeConstraint.ManagedValue { Type: var holderVt } } holderField
                && lookup.UnboxedInstanceSize(holderField.Key.DeclaringType == staticOwner ? holderVt : holderVt, context) is > 0 and var holderSize
                && back < holderSize)
            {
                var holderExpr = new SemanticExpression.Field(holderField.Key, null, true, holderField.Type, evidence);
                resolver.AccessBytes = accessBytes;
                resolver.ExactWidth = accessBytes > 0;
                if (resolver.ResolveValueField(holderExpr, holderVt, back, accessType, evidence) is { } innerField)
                {
                    resolved = innerField;
                    return true;
                }
            }
        }

        return false;
    }

    private static SemanticExpression CoerceLoadedValue(
        SemanticExpression resolved,
        TypeConstraint loadType,
        int pointerSize,
        EvidenceSet evidence)
    {
        if (loadType is TypeConstraint.Unknown || TypeConstraintShape.Same(resolved.Type, loadType) || AccessPathTyping.Fits(resolved.Type, loadType, pointerSize))
        {
            return resolved;
        }

        if (resolved.Type is TypeConstraint.Integer && loadType is TypeConstraint.Integer)
        {
            return new SemanticExpression.Unary("cast", resolved, loadType, evidence);
        }

        return resolved;
    }

    private static bool TryResolveStoreStatement(
        SemanticStatement.StoreIntrinsic store,
        AddressEvaluator evaluator,
        AccessPathResolver resolver,
        JointAnalysisState state,
        IInstanceFieldLookup lookup,
        IStaticFieldLookup? staticLookup,
        IConstantMemoryReader? constants,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        TypeKey context,
        int pointerSize,
        out ImmutableArray<SemanticStatement> statements,
        List<(long Start, long End)>? killedAfter = null)
    {
        statements = default;
        if (UnifiedMemoryFacts.StoreBaseIndex(store) is not { } addrIdx || addrIdx < 1 || addrIdx >= store.Arguments.Length)
        {
            return false;
        }

        var addrArgs = store.Arguments[addrIdx..];
        if (addrArgs.Length is not (1 or 2))
        {
            return false;
        }

        long disp = 0;
        var hasConstDisp = addrArgs.Length == 1
            || SymbolicAddressLattice.TryEvaluateConstantInt64(addrArgs[1], singleDefs, out disp);

        // 1) 双值 `store.compound(v0, v1, base, disp)`：先尝试拆成两条相邻半宽 `store.unknown`；
        //    若目标字段跨越半宽边界（如 RC-G32-8 非对齐偏移 17 处的 16B 清零跨过偏移 24 的 8B 引用字段），则拼成整条 16B 宽值落入字节精确切片！
        SemanticExpression storedVal;
        int storeWidth;
        if (store.Name == "store.compound" && addrIdx == 2 && hasConstDisp)
        {
            var arg0Bytes = UnifiedMemoryFacts.FieldByteWidth(store.Arguments[0].Type, lookup, context, pointerSize);
            var arg1Bytes = UnifiedMemoryFacts.FieldByteWidth(store.Arguments[1].Type, lookup, context, pointerSize);
            var totalW = store.AccessWidth > 0
                ? store.AccessWidth
                : InferRawLoadChunkWidth(store.Arguments[0], singleDefs, pointerSize) == 16
                    ? 32
                    : arg0Bytes == 4 && (arg1Bytes == 4 || UnifiedMemoryFacts.IsZeroOrDefaultExpression(store.Arguments[1]))
                        || arg1Bytes == 4 && UnifiedMemoryFacts.IsZeroOrDefaultExpression(store.Arguments[0])
                        ? 8
                        : pointerSize * 2;
            var laneW = totalW / 2;
            if (laneW is 4 or 8 or 16)
            {
                var subKind = laneW == 16 ? "store.compound" : "store.unknown";
                var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, store.Evidence);
                var s0 = new SemanticStatement.StoreIntrinsic(subKind, [store.Arguments[0], addrArgs[0], new SemanticExpression.Constant(disp, i64, store.Evidence)], store.Evidence) { AccessWidth = laneW, ValueCount = 1 };
                var s1 = new SemanticStatement.StoreIntrinsic(subKind, [store.Arguments[1], addrArgs[0], new SemanticExpression.Constant(disp + laneW, i64, store.Evidence)], store.Evidence) { AccessWidth = laneW, ValueCount = 1 };
                if (TryResolveStoreStatement(s0, evaluator, resolver, state, lookup, staticLookup, constants, singleDefs, context, pointerSize, out var r0, killedAfter)
                    && TryResolveStoreStatement(s1, evaluator, resolver, state, lookup, staticLookup, constants, singleDefs, context, pointerSize, out var r1, killedAfter))
                {
                    statements = [.. r0, .. r1];
                    return true;
                }

                // 若目标是栈帧地址，将双值 `store.compound(v0, v1, sp, off)` 拆成两条独立单值帧写（`4B/8B/16B`），使帧槽恢复与拷贝转发能精确对齐每个子槽！
                if (UnifiedMemoryFacts.FrameOffset(addrArgs[0], singleDefs) is not null)
                {
                    statements = [s0, s1];
                    return true;
                }
            }

            if (UnifiedMemoryFacts.IsZeroOrDefaultExpression(store.Arguments[0])
                && UnifiedMemoryFacts.IsZeroOrDefaultExpression(store.Arguments[1]))
            {
                storedVal = new SemanticExpression.Constant(0L, new TypeConstraint.Integer(64, Signedness.Unsigned, store.Evidence, IsZeroLiteral: true), store.Evidence);
                storeWidth = totalW;
            }
            else
            {
                storedVal = new SemanticExpression.RuntimeIntrinsic(
                    "ssa.piece",
                    [store.Arguments[1], store.Arguments[0]],
                    new TypeConstraint.Integer(totalW * 8, Signedness.Unsigned, store.Evidence),
                    store.Evidence);
                storeWidth = totalW;
            }
        }
        else if (addrIdx == 1)
        {
            storedVal = store.Arguments[0];
            storeWidth = store.AccessWidth > 0
                ? store.AccessWidth
                : UnifiedMemoryFacts.FieldByteWidth(storedVal.Type, lookup, context, pointerSize) ?? 0;
            if (store.AccessWidth <= 0 && store.Name == "store.compound")
            {
                var unwrappedVal = storedVal is SemanticExpression.Local svLoc && singleDefs.TryGetValue(svLoc.Id, out var svDef)
                    ? svDef
                    : storedVal;
                if (unwrappedVal is SemanticExpression.RuntimeIntrinsic { Name: "arm64.ext" or "ssa.piece" or "insert.compound_part" or "arm64.lane_splat" or "load.compound" }
                    || unwrappedVal.Type is TypeConstraint.Integer { Width: 128 } or TypeConstraint.Float { Width: 128 })
                {
                    storeWidth = pointerSize * 2;
                    if (unwrappedVal is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound",
                            Arguments: [var tailSrcArg, var tailDispArg]
                        }
                        && (tailSrcArg.Type is TypeConstraint.ManagedValue { Type: var tailSrcVt }
                            || (tailSrcArg.Type is TypeConstraint.ManagedByRef { Type: { } brTailVt } && (tailSrcVt = brTailVt) != default))
                        && SymbolicAddressLattice.TryEvaluateConstantInt64(tailDispArg, singleDefs, out var tailOff)
                        && lookup.UnboxedInstanceSize(tailSrcVt, context) is > 0 and var tailSrcSz
                        && tailOff >= 0 && tailOff < tailSrcSz
                        && tailSrcSz - tailOff < storeWidth)
                    {
                        storeWidth = (int)(tailSrcSz - tailOff);
                    }

                    if (addrArgs[0] is SemanticExpression.Local dstMvLoc
                        && dstMvLoc.Type is TypeConstraint.ManagedValue { Type: var dstMvVt }
                        && hasConstDisp
                        && disp >= 0
                        && lookup.UnboxedInstanceSize(dstMvVt, context) is > 0 and var dstMvSz
                        && disp < dstMvSz
                        && disp + storeWidth > dstMvSz)
                    {
                        storeWidth = (int)(dstMvSz - disp);
                    }
                }
            }
        }
        else
        {
            return false;
        }

        // 1a) 单值 `store.compound(wideLoad, sp, off)` 将静态/堆结构体的 8B/16B 相邻标量字段块拷入原始栈帧槽（如 `OldGUIExamplesCS.OnGUI` 与 `PlatformMediaPlayer` 拷入 `Matrix4x4.identity` 列向量）：拆解为逐字段标量帧写，使帧槽前递与死帧写消除一步到位！
        if (store.Name == "store.compound"
            && addrIdx == 1
            && hasConstDisp
            && storeWidth is 8 or 16
            && UnifiedMemoryFacts.FrameOffset(addrArgs[0], singleDefs) is not null)
        {
            var rawConstVec = TryExtractConstantVectorBytes(storedVal, storeWidth, constants, singleDefs);
            var frameLeafBuilder = ImmutableArray.CreateBuilder<SemanticStatement>(4);
            var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, store.Evidence);
            var curRel = 0;
            while (curRel < storeWidth)
            {
                SemanticExpression? leafVal = null;
                var leafBytes = 0;
                foreach (var probeBytes in (ReadOnlySpan<int>)[8, 4])
                {
                    if (curRel + probeBytes > storeWidth)
                    {
                        continue;
                    }

                    if (TryExtractTypedByteSliceFromWideValue(
                            storedVal,
                            rawConstVec,
                            curRel,
                            probeBytes,
                            new TypeConstraint.Unknown(store.Evidence),
                            evaluator,
                            resolver,
                            lookup,
                            singleDefs,
                            context,
                            pointerSize,
                            store.Evidence,
                            out var candLeaf,
                            state,
                            staticLookup)
                        && candLeaf is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" or "load.compound_part" }
                        && UnifiedMemoryFacts.FieldByteWidth(candLeaf.Type, lookup, context, pointerSize) == probeBytes)
                    {
                        leafVal = candLeaf;
                        leafBytes = probeBytes;
                        break;
                    }
                }

                if (leafVal is null)
                {
                    break;
                }

                frameLeafBuilder.Add(new SemanticStatement.StoreIntrinsic(
                    "store.unknown",
                    [leafVal, addrArgs[0], new SemanticExpression.Constant(disp + curRel, i64, store.Evidence)],
                    store.Evidence)
                {
                    AccessWidth = leafBytes,
                    ValueCount = 1
                });
                curRel += leafBytes;
            }

            if (curRel == storeWidth && frameLeafBuilder.Count > 0)
            {
                statements = frameLeafBuilder.ToImmutable();
                return true;
            }
        }

        // 1b) 已提升的值类型/浮点标量局部上的零偏移位模式整数写，或已提升结构体局部偏移 0 标量字段写
        if (hasConstDisp && disp == 0 && addrIdx == 1
            && addrArgs[0] is SemanticExpression.Local scalarDstLoc)
        {
            if ((scalarDstLoc.Type is TypeConstraint.Float { Width: 32 or 64 }
                    || scalarDstLoc.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Single" or "Double" } })
                && SemanticConstants.TryInt64(storedVal, out var rawFloatBits))
            {
                var is32 = scalarDstLoc.Type is TypeConstraint.Float { Width: 32 }
                    || scalarDstLoc.Type is TypeConstraint.ManagedValue { Type.Name: "Single" };
                object fltVal = is32
                    ? BitConverter.Int32BitsToSingle(unchecked((int)rawFloatBits))
                    : BitConverter.Int64BitsToDouble(rawFloatBits);
                statements = [new SemanticStatement.Assign(scalarDstLoc, new SemanticExpression.Constant(fltVal, scalarDstLoc.Type, store.Evidence), store.Evidence)];
                return true;
            }

            if (scalarDstLoc.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int32" or "UInt32" or "Int64" or "UInt64" or "Boolean" or "Int16" or "UInt16" or "Byte" or "SByte" } }
                && storeWidth == (UnifiedMemoryFacts.FieldByteWidth(scalarDstLoc.Type, lookup, context, pointerSize) ?? 0)
                && storeWidth > 0)
            {
                var coerced = CoerceStoredValueForTarget(storedVal, scalarDstLoc.Type, lookup, context, pointerSize, store.Evidence, singleDefs);
                statements = [new SemanticStatement.Assign(scalarDstLoc, coerced, store.Evidence)];
                return true;
            }

            if (scalarDstLoc.Type is TypeConstraint.ManagedValue { Type: var structDstKey }
                && !BitSliceAlgebra.IsPrimitiveSystemValueType(structDstKey)
                && lookup.IsValueType(structDstKey, context) == true
                && storeWidth is 1 or 2 or 4 or 8
                && lookup.UnboxedInstanceSize(structDstKey, context) is > 0 and var structDstSize
                && storeWidth < structDstSize)
            {
                var zeroLeaves = new List<(ImmutableArray<InstanceFieldBinding> Path, long Offset, int Width)>();
                if (UnifiedMemoryFacts.CollectLeafFieldsInRange(structDstKey, 0, storeWidth, [], lookup, context, pointerSize, zeroLeaves)
                    && zeroLeaves.Count > 0)
                {
                    if (zeroLeaves is [{ Path: { IsDefaultOrEmpty: false } leafPath, Offset: 0, Width: var leafW }]
                        && leafW == storeWidth)
                    {
                        SemanticExpression targetExpr = scalarDstLoc;
                        foreach (var step in leafPath)
                        {
                            var stepOwner = targetExpr.Type is TypeConstraint.ManagedValue { Type: var curVt } ? curVt : step.Key.DeclaringType;
                            targetExpr = BitSliceAlgebra.MakeProjectedFieldAccess(stepOwner, step.Key, step.Type, targetExpr, store.Evidence);
                        }

                        var coerced = CoerceStoredValueForTarget(storedVal, targetExpr.Type, lookup, context, pointerSize, store.Evidence, singleDefs);
                        statements = [new SemanticStatement.Assign(targetExpr, coerced, store.Evidence)];
                        return true;
                    }

                    if (zeroLeaves.Count >= 2 && !EvaluationEffects.AnyObservable(storedVal))
                    {
                        var multiBuilder = ImmutableArray.CreateBuilder<SemanticStatement>(zeroLeaves.Count);
                        var allExtracted = true;
                        var expectedOff = 0L;
                        foreach (var (mPath, mOff, mW) in zeroLeaves)
                        {
                            if (mPath.IsDefaultOrEmpty || mOff != expectedOff)
                            {
                                allExtracted = false;
                                break;
                            }

                            SemanticExpression targetExpr = scalarDstLoc;
                            foreach (var step in mPath)
                            {
                                var stepOwner = targetExpr.Type is TypeConstraint.ManagedValue { Type: var curVt } ? curVt : step.Key.DeclaringType;
                                targetExpr = BitSliceAlgebra.MakeProjectedFieldAccess(stepOwner, step.Key, step.Type, targetExpr, store.Evidence);
                            }

                            if (!BitSliceAlgebra.TryExtractExpressionSlice(storedVal, (int)mOff, mW, targetExpr.Type, store.Evidence, singleDefs, lookup, context, pointerSize, out var leafRhs))
                            {
                                allExtracted = false;
                                break;
                            }

                            multiBuilder.Add(new SemanticStatement.Assign(targetExpr, CoerceStoredValueForTarget(leafRhs, targetExpr.Type, lookup, context, pointerSize, store.Evidence, singleDefs), store.Evidence));
                            expectedOff += mW;
                        }

                        if (allExtracted && expectedOff == storeWidth)
                        {
                            statements = multiBuilder.ToImmutable();
                            return true;
                        }
                    }
                }
            }
        }

        // 2) 跨分支汇合或直接 `StaticFields(T) + off` 静态字段写
        if (hasConstDisp
            && staticLookup is not null
            && SymbolicAddressLattice.TryEvaluate(addrArgs[0], state, out var symAddr)
            && symAddr.IsConstantOffsetFromRoot
            && symAddr.Root is { Kind: SymRootKind.StaticFields, Type: { } staticOwner })
        {
            var staticOff = symAddr.Displacement + disp;
            if (TryResolveStaticFieldAtOffset(staticOwner, staticOff, storeWidth, storedVal.Type, lookup, staticLookup, resolver, context, pointerSize, store.Evidence, out var staticTarget)
                && !AccessPathResolver.IsReadOnlyRuntimeMember(staticTarget))
            {
                var rhs = CoerceStoredValueForTarget(storedVal, staticTarget.Type, lookup, context, pointerSize, store.Evidence, singleDefs);
                statements = [new SemanticStatement.Assign(staticTarget, rhs, store.Evidence)];
                return true;
            }
        }

        var linear = hasConstDisp
            ? evaluator.Evaluate(addrArgs[0], disp, out _)
            : evaluator.Evaluate(
                new SemanticExpression.Binary(
                    "+",
                    addrArgs[0],
                    addrArgs[1],
                    new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, store.Evidence),
                    store.Evidence),
                out _);
        if (linear is null)
        {
            var symStoreExpr = hasConstDisp
                ? addrArgs[0]
                : new SemanticExpression.Binary(
                    "+",
                    addrArgs[0],
                    addrArgs[1],
                    new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, store.Evidence),
                    store.Evidence);
            TryBuildLinearAddressFromSymAddr(symStoreExpr, hasConstDisp ? disp : 0, evaluator.Use, state, out linear);
        }

        if (linear is null)
        {
            return false;
        }

        linear = AdjustBoxedStackValueLinear(linear, state.Method, lookup, singleDefs, context, pointerSize);

        // 3) 对齐填充孔洞上的纯零写消除（如 RC-G32-8 InAppBrowser.OpenURL `[77, 80) = 0`）
        if (storeWidth > 0
            && UnifiedMemoryFacts.IsZeroOrDefaultExpression(storedVal)
            && linear.Terms.IsDefaultOrEmpty
            && IsProvenAlignmentPaddingRange(linear, storeWidth, lookup, context, pointerSize))
        {
            statements = [];
            return true;
        }

        // 3b) 栈上假装箱值类型上的 HFA 带残留通道写（如 `store.compound(rotation, rotation.y, slot, 44)` -> `slot.currentSelfRotation = rotation`）
        if (store.Name == "store.compound"
            && addrIdx == 2
            && store.Arguments[0].Type is TypeConstraint.ManagedValue { Type: var hfaStoreVt } hfaStoreType
            && lookup.UnboxedInstanceSize(hfaStoreVt, context) is (8 or 12 or 16) and var hfaStoreSz
            && IsRedundantSecondLaneOfSameValue(store.Arguments[0], store.Arguments[1], singleDefs))
        {
            resolver.Aggregate = false;
            resolver.AccessBytes = hfaStoreSz;
            resolver.ExactWidth = true;
            if (resolver.Resolve(linear, hfaStoreType, store.Evidence, out _) is { } hfaTarget
                && !AccessPathResolver.IsReadOnlyRuntimeMember(hfaTarget)
                && UnifiedMemoryFacts.FieldByteWidth(hfaTarget.Type, lookup, context, pointerSize) == hfaStoreSz)
            {
                var coercedHfa = CoerceStoredValueForTarget(store.Arguments[0], hfaTarget.Type, lookup, context, pointerSize, store.Evidence, singleDefs);
                statements = [new SemanticStatement.Assign(hfaTarget, coercedHfa, store.Evidence)];
                return true;
            }
        }

        // 4) 精确单目标左值（字段 / 一维或多维数组元素 / Span 元素 / 局部值槽；含 16B `q` 寄存器溢出收窄后的 12B `Vector3` 写！）
        var effectiveValWidth = store.Name == "store.compound"
            && addrIdx == 1
            && storedVal.Type is TypeConstraint.ManagedValue
            && UnifiedMemoryFacts.FieldByteWidth(storedVal.Type, lookup, context, pointerSize) is > 0 and var mvBytes
            && mvBytes < storeWidth
            ? mvBytes
            : storeWidth;

        resolver.Aggregate = false;
        resolver.AccessBytes = effectiveValWidth;
        resolver.ExactWidth = true;
        if (resolver.Resolve(linear, storedVal.Type, store.Evidence, out _) is { } targetLvalue
            && !AccessPathResolver.IsReadOnlyRuntimeMember(targetLvalue)
            && IsCompleteTargetWriteWidth(targetLvalue.Type, effectiveValWidth, lookup, context, pointerSize)
            && CanDirectCoerceStoredValue(storedVal, targetLvalue.Type, evaluator, singleDefs, lookup, context, pointerSize, state?.Method, out var effectiveStoredVal))
        {
            var coerced = CoerceStoredValueForTarget(effectiveStoredVal, targetLvalue.Type, lookup, context, pointerSize, store.Evidence, singleDefs);
            statements = [new SemanticStatement.Assign(targetLvalue, coerced, store.Evidence)];
            return true;
        }

        // 5) 整槽清零存储（如合并后的 24B `[0, 24) = 0` 盖满 `CancellationTokenRegistration` 字段或 16B `Decimal` 整值！）
        if (storeWidth > 0 && UnifiedMemoryFacts.IsZeroOrDefaultExpression(storedVal))
        {
            resolver.Aggregate = true;
            resolver.AccessBytes = storeWidth;
            resolver.ExactWidth = true;
            if (resolver.Resolve(linear, new TypeConstraint.Unknown(store.Evidence), store.Evidence, out _) is { } zeroTarget
                && !AccessPathResolver.IsReadOnlyRuntimeMember(zeroTarget)
                && UnifiedMemoryFacts.FieldByteWidth(zeroTarget.Type, lookup, context, pointerSize) == storeWidth)
            {
                var defExpr = UnifiedMemoryFacts.BuildZeroOrDefaultForType(zeroTarget.Type, lookup, context, store.Evidence);
                statements = [new SemanticStatement.Assign(zeroTarget, defExpr, store.Evidence)];
                return true;
            }
        }

        // 6) 宽向量 / 宽整数 / 内存块加载跨元素或跨字段存储按叶精确切片
        if (storeWidth >= 2
            && TrySliceWideStoreIntoLeafAssignments(linear, storedVal, storeWidth, evaluator, resolver, lookup, constants, singleDefs, context, pointerSize, store.Evidence, out var slicedAssigns, killedAfter, state, staticLookup))
        {
            statements = slicedAssigns;
            return true;
        }

        return false;
    }

    private static bool IsCompleteTargetWriteWidth(
        TypeConstraint targetType,
        int storeWidth,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize)
    {
        if (storeWidth <= 0)
        {
            return true;
        }

        var targetBytes = UnifiedMemoryFacts.FieldByteWidth(targetType, lookup, context, pointerSize);
        return targetBytes is null || targetBytes.Value == storeWidth;
    }

    private static SemanticExpression CoerceStoredValueForTarget(
        SemanticExpression storedVal,
        TypeConstraint targetType,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize,
        EvidenceSet evidence,
        IReadOnlyDictionary<int, SemanticExpression>? singleDefs = null)
    {
        // 引用目标写入字面 0 -> `null`（AnOutReferenceParameterClearedToZeroIsNull）！
        if (UnifiedMemoryFacts.IsZeroOrDefaultExpression(storedVal))
        {
            return UnifiedMemoryFacts.BuildZeroOrDefaultForType(targetType, lookup, context, evidence);
        }

        // 若单定义整数寄存器局部承载的是等宽浮点/枚举字段加载（如 `w10 = load(normal.z)` 后 `store(w10, dst.normal.z)`），直接按位恒等还原原字段值！
        if (singleDefs is not null
            && storedVal is SemanticExpression.Local sLoc
            && singleDefs.TryGetValue(sLoc.Id, out var sDef)
            && !EvaluationEffects.AnyObservable(sDef)
            && (TypeConstraintShape.Same(sDef.Type, targetType) || AccessPathTyping.Fits(sDef.Type, targetType, pointerSize))
            && UnifiedMemoryFacts.FieldByteWidth(storedVal.Type, lookup, context, pointerSize) == UnifiedMemoryFacts.FieldByteWidth(targetType, lookup, context, pointerSize))
        {
            return sDef;
        }

        if (TypeConstraintShape.Same(storedVal.Type, targetType) || AccessPathTyping.Fits(storedVal.Type, targetType, pointerSize))
        {
            // 若是 64 位整数常量赋给 32/16/8 位整数目标，直接收窄常量字面量（绝不生成 `(int)2L`！）
            if (storedVal is SemanticExpression.Constant { Value: long lConst }
                && (targetType is TypeConstraint.Integer { Width: <= 32 }
                    || targetType is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int32" or "Int16" or "Byte" or "SByte" or "UInt16" or "UInt32" } }))
            {
                return new SemanticExpression.Constant(unchecked((int)lConst), targetType, evidence);
            }

            return storedVal;
        }

        if (SemanticConstants.TryInt64(storedVal, out var rawInt))
        {
            if (BitSliceAlgebra.TryMaterializeConstantBits(unchecked((ulong)rawInt), UnifiedMemoryFacts.Width(targetType, pointerSize) ?? 4, targetType, evidence, out var exactConst))
            {
                return exactConst;
            }
        }

        if (storedVal.Type is TypeConstraint.ManagedValue { Type: var srcVt }
            && targetType is TypeConstraint.ManagedValue { Type: var dstVt }
            && !AccessPathFacts.SameType(srcVt, dstVt)
            && lookup.ValueTypeInstanceFields(srcVt, context) is [{ Key: var soleKey, Offset: 0, Type: var soleFieldType }]
            && TypeConstraintShape.Same(soleFieldType, targetType))
        {
            return new SemanticExpression.Field(soleKey, storedVal, false, targetType, evidence);
        }

        if ((storedVal.Type is TypeConstraint.Integer { Width: var iw } && targetType is TypeConstraint.Float { Width: var fw } && iw == fw)
            || (storedVal.Type is TypeConstraint.Float { Width: var fw2 } && targetType is TypeConstraint.Integer { Width: var iw2 } && fw2 == iw2))
        {
            return new SemanticExpression.Unary("bit_cast", storedVal, targetType, evidence);
        }

        return new SemanticExpression.Unary("cast", storedVal, targetType, evidence);
    }

    private static bool TryBuildLinearAddressFromSymAddr(
        SemanticExpression addrExpr,
        long extraDisp,
        (int Block, int Index)? useSite,
        JointAnalysisState state,
        out Semantics.LinearAddress? linear)
    {
        linear = null;
        if (!SymbolicAddressLattice.TryEvaluate(addrExpr, state, out var sym)
            || sym.Root is not { Anchor: { } anchor }
            || sym.Root.Kind is not (SymRootKind.ArrayData or SymRootKind.LocalObject or SymRootKind.Param)
            || !state.IsSymAddrUnmodifiedAtUse(addrExpr, sym, useSite))
        {
            return false;
        }

        var termsBuilder = sym.Terms.IsDefaultOrEmpty
            ? ImmutableArray<ScaledTerm>.Empty
            : [.. sym.Terms.Select(t => new ScaledTerm(t.Variable.CanonicalExpr, t.Stride))];
        linear = new Semantics.LinearAddress(anchor, termsBuilder, unchecked(sym.Displacement + extraDisp));
        return true;
    }

    private static bool IsProvenAlignmentPaddingRange(
        Semantics.LinearAddress linear,
        int width,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize)
    {
        if (linear.Base is null || width <= 0 || linear.Offset < 0)
        {
            return false;
        }

        TypeKey? maybeVt = linear.Base.Type switch
        {
            TypeConstraint.ManagedValue { Type: var mvt } => mvt,
            TypeConstraint.ManagedReference { Type: { } rvt } when lookup.IsValueType(rvt, context) == true => rvt,
            TypeConstraint.ManagedByRef { Type: { } bvt } when lookup.IsValueType(bvt, context) == true => bvt,
            _ => null
        };
        if (maybeVt is { } vt)
        {
            if (HasAnyOverlappingUnionField(vt, linear.Offset, width, lookup, context, pointerSize))
            {
                return false;
            }

            return UnifiedMemoryFacts.IsPaddingRange(vt, linear.Offset, linear.Offset + width, lookup, context, pointerSize);
        }

        if (linear.Base.Type is TypeConstraint.ManagedReference { Type: { } clsKey }
            && lookup.IsValueType(clsKey, context) != true)
        {
            if (lookup.FindEnclosingValueField(clsKey, linear.Offset, out var encStart, context) is { Type: TypeConstraint.ManagedValue { Type: var encVt } }
                && lookup.UnboxedInstanceSize(encVt, context) is > 0 and var encSize
                && linear.Offset >= encStart
                && linear.Offset + width <= encStart + encSize)
            {
                var relOff = linear.Offset - encStart;
                return !HasAnyOverlappingUnionField(encVt, relOff, width, lookup, context, pointerSize)
                    && UnifiedMemoryFacts.IsPaddingRange(encVt, relOff, relOff + width, lookup, context, pointerSize);
            }

            if (HasAnyOverlappingUnionField(clsKey, linear.Offset, width, lookup, context, pointerSize))
            {
                return false;
            }

            // 检查 `[offset, offset + width)` 内的每个字节是否都不属于任何实例字段（同时检查从更小偏移起始的宽/结构体字段是否覆盖了该区间！）
            for (var b = 0; b < width; b++)
            {
                if (lookup.FindInstanceField(clsKey, linear.Offset + b, context) is not null)
                {
                    return false;
                }
            }

            var hasFieldBefore = false;
            for (var probe = Math.Max(0, linear.Offset - 128); probe < linear.Offset; probe++)
            {
                if (lookup.FindInstanceField(clsKey, probe, context) is { } prevField)
                {
                    hasFieldBefore = true;
                    var prevBytes = UnifiedMemoryFacts.FieldByteWidth(prevField.Type, lookup, context, pointerSize) ?? pointerSize;
                    if (probe + prevBytes > linear.Offset)
                    {
                        if (prevField.Type is TypeConstraint.ManagedValue { Type: var prevVt }
                            && linear.Offset + width <= probe + prevBytes)
                        {
                            var subRel = linear.Offset - probe;
                            return !HasAnyOverlappingUnionField(prevVt, subRel, width, lookup, context, pointerSize)
                                && UnifiedMemoryFacts.IsPaddingRange(prevVt, subRel, subRel + width, lookup, context, pointerSize);
                        }

                        return false;
                    }
                }
            }

            return hasFieldBefore;
        }

        return false;
    }

    private static List<(long Start, long End)>? CollectSubsequentSameBlockKilledRanges(
        ImmutableArray<SemanticStatement> stmts,
        int storeIndex,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        int pointerSize)
    {
        if (!TryExtractGeneralStoreRange(stmts[storeIndex], singleDefs, pointerSize, out var baseExpr, out _, out _))
        {
            return null;
        }

        List<(long Start, long End)>? killed = null;
        var sameBlockLimit = Math.Min(stmts.Length, storeIndex + 32);
        for (var j = storeIndex + 1; j < sameBlockLimit; j++)
        {
            var next = stmts[j];
            if (next is SemanticStatement.MemoryFence)
            {
                break;
            }

            if (TryExtractGeneralStoreRange(next, singleDefs, pointerSize, out var nextBase, out var nStart, out var nEnd)
                && SameMemoryBase(baseExpr, nextBase, singleDefs))
            {
                var addrIdx = UnifiedMemoryFacts.StoreBaseIndex((SemanticStatement.StoreIntrinsic)next) ?? 1;
                var valReadsMem = ((SemanticStatement.StoreIntrinsic)next).Arguments.Take(addrIdx)
                    .SelectMany(SemanticExpressionWalk.All)
                    .Any(n => n is SemanticExpression.Call
                        || n is SemanticExpression.RuntimeIntrinsic { Name: var rn }
                            && (rn.StartsWith("load.", StringComparison.Ordinal) || rn.StartsWith("call.", StringComparison.Ordinal)));
                if (valReadsMem)
                {
                    break;
                }

                (killed ??= []).Add((nStart, nEnd));
                continue;
            }

            // 支持已解析为具名实例字段赋值的后续全覆盖写（如 `opts.customHtml = null`）
            if (next is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { IsStatic: false, Receiver: { } fRecv, Key: var fKey, Type: var fType },
                    Value: var fRhs
                }
                && !SemanticExpressionWalk.All(fRhs).Any(n =>
                    n is SemanticExpression.Call
                    || n is SemanticExpression.Field { IsStatic: false }
                    || n is SemanticExpression.RuntimeIntrinsic { Name: var rn }
                        && (rn.StartsWith("load.", StringComparison.Ordinal) || rn.StartsWith("call.", StringComparison.Ordinal)))
                && TryMatchFieldOffsetOnSameBase(baseExpr, fRecv, fKey, fType, lookup, context, singleDefs, pointerSize, out var fOff, out var fWidth))
            {
                (killed ??= []).Add((fOff, fOff + fWidth));
                continue;
            }

            if (SemanticExpressionWalk.All(next).Any(n =>
                n is SemanticExpression.Call
                || n is SemanticExpression.Field { IsStatic: false }
                || n is SemanticExpression.RuntimeIntrinsic { Name: var rn }
                    && (rn.StartsWith("load.", StringComparison.Ordinal) || rn.StartsWith("call.", StringComparison.Ordinal))))
            {
                break;
            }

            var wr = SemanticVariableWrites.Of(next);
            if (SemanticExpressionWalk.All(baseExpr).Any(n => n is SemanticExpression.Local l && wr.Locals.Contains(l.Id)))
            {
                break;
            }
        }

        return killed;
    }

    private static bool TryMatchFieldOffsetOnSameBase(
        SemanticExpression baseExpr,
        SemanticExpression fieldRecv,
        FieldKey fieldKey,
        TypeConstraint fieldType,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        int pointerSize,
        out long offset,
        out int width)
    {
        offset = 0;
        width = 0;
        if (!SameMemoryBase(baseExpr, fieldRecv, singleDefs)
            || UnifiedMemoryFacts.FieldByteWidth(fieldType, lookup, context, pointerSize) is not (> 0 and var fw))
        {
            return false;
        }

        var ownerType = fieldRecv.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } rt } => rt,
            TypeConstraint.ManagedValue { Type: var vt } => vt,
            _ => fieldKey.DeclaringType
        };

        // 探测该实例字段在宿主布局中的精确偏移
        for (var probe = 0; probe <= 512; probe++)
        {
            if (lookup.FindInstanceField(ownerType, probe, context) is { } b
                && string.Equals(b.Key.Name, fieldKey.Name, StringComparison.Ordinal))
            {
                offset = probe;
                width = fw;
                return true;
            }
        }

        return false;
    }

    private static bool IsRangeFullyKilled(long start, int width, List<(long Start, long End)>? killedAfter)
    {
        if (killedAfter is null || killedAfter.Count == 0 || width <= 0)
        {
            return false;
        }

        for (var b = 0; b < width; b++)
        {
            var pos = start + b;
            var covered = false;
            for (var k = 0; k < killedAfter.Count; k++)
            {
                if (killedAfter[k].Start <= pos && pos < killedAfter[k].End)
                {
                    covered = true;
                    break;
                }
            }

            if (!covered)
            {
                return false;
            }
        }

        return true;
    }

    private static bool IsRedundantSecondLaneOfSameValue(
        SemanticExpression whole,
        SemanticExpression secondLane,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs)
    {
        var d2 = secondLane is SemanticExpression.Local l && singleDefs.TryGetValue(l.Id, out var d) ? d : secondLane;
        if (d2 is SemanticExpression.Field { IsStatic: false, Receiver: var recv }
            && SemanticDefinitions.StructurallyEqual(recv, whole))
        {
            return true;
        }

        if (d2 is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" or RegisterLanes.Load, Arguments: [var src, ..] }
            && SemanticDefinitions.StructurallyEqual(src, whole))
        {
            return true;
        }

        return SemanticDefinitions.StructurallyEqual(d2, whole);
    }

    private static Semantics.LinearAddress AdjustBoxedStackValueLinear(
        Semantics.LinearAddress linear,
        SemanticMethod? method,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        TypeKey context,
        int pointerSize)
    {
        var headerBytes = pointerSize * 2;
        if (method is null
            || !linear.Terms.IsDefaultOrEmpty
            || linear.Offset < headerBytes
            || linear.Base is not SemanticExpression.Local stackLoc)
        {
            return linear;
        }

        var vtOpt = stackLoc.Type switch
        {
            TypeConstraint.ManagedValue { Type: var mv } => (TypeKey?)mv,
            TypeConstraint.ManagedReference { Type: { } mr } when lookup.IsValueType(mr, context) == true => mr,
            _ => null
        };
        if (vtOpt is not { } vt || lookup.IsValueType(vt, context) == false)
        {
            return linear;
        }

        bool ExplainsOffset(long off) =>
            off >= 0
            && (lookup.FindInstanceField(vt, off, context) is not null
                || lookup.FindEnclosingValueField(vt, off, out _, context) is not null);

        var sawAnyRawAccess = false;
        var anyUnexplainedAsUnboxed = false;
        foreach (var st in method.Blocks.SelectMany(b => b.Statements))
        {
            if (st is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments: var sArgs } sIntr
                && UnifiedMemoryFacts.StoreBaseIndex(sIntr) is { } bIdx && bIdx < sArgs.Length)
            {
                var rawBase = sArgs[bIdx];
                long sOff = 0;
                if (bIdx + 1 < sArgs.Length && !SymbolicAddressLattice.TryEvaluateConstantInt64(sArgs[bIdx + 1], singleDefs, out sOff))
                {
                    continue;
                }

                if (UnifiedMemoryFacts.TryAddress(rawBase, out var peeled, out var baked))
                {
                    rawBase = peeled;
                    sOff += baked;
                }

                if (rawBase is SemanticExpression.Local sl && sl.Id == stackLoc.Id)
                {
                    if (sOff < headerBytes)
                    {
                        return linear;
                    }

                    sawAnyRawAccess = true;
                    if (!ExplainsOffset(sOff - headerBytes))
                    {
                        return linear;
                    }

                    if (!ExplainsOffset(sOff))
                    {
                        anyUnexplainedAsUnboxed = true;
                    }
                }
            }
        }

        if (!sawAnyRawAccess || !anyUnexplainedAsUnboxed)
        {
            return linear;
        }

        return linear with { Offset = linear.Offset - headerBytes };
    }

}
