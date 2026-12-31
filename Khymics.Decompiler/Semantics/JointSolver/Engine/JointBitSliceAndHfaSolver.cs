using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Simd;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>
/// 统一四域联立求解器之【位切片代数（<c>BitExpr</c>）、复合通道、多寄存器值重建与 HFA 组装子引擎】：
/// 在单一单调不动点内联立求解：
/// <list type="number">
/// <item><see cref="UnifiedValueLattice"/> 代数位切片归约：统一消解 <c>ssa.subpiece</c>、<c>load.compound_part</c>、<c>load.register_lane</c>（含尾部对齐填充感知字段投影）；</item>
/// <item>调用结果寄存器与多寄存器返回通道绑定（<see cref="CallResultRegisterBinding"/> + <see cref="LateSecondReturnLaneFolding"/> + <see cref="LateHfaReturnElementFolding"/> + <see cref="HfaReturnUseFolding"/>）；</item>
/// <item>小结构体位构造、双寄存器值重建与打包 <c>Nullable&lt;T&gt;</c> 位切片（<see cref="BitSliceRegisterLattice"/> + <see cref="JoinedRegisterLaneFolding"/> + <see cref="RegisterValueConstructionFolding"/> + <see cref="RegisterLaneReturnFieldFolding"/> + <see cref="ValueTypeReconstructFolding"/>）；</item>
/// <item>架构无关 SIMD / HFA 标量化、构造组装与残留通道收口（<see cref="UnifiedSimdScalarizer"/> + <see cref="HfaValuePacking"/> + <see cref="LaneSplatConstruction"/>）。</item>
/// </list>
/// </summary>
internal static partial class JointBitSliceAndHfaSolver
{
    // 分派可以先于位切片独立运行。共享同一输入游标，保证运行时调用消费实参之前
    // 能按返回类型恢复第二格，且不提前展开字段或破坏整值传递。
    internal static int BindReturnWords(IncrementalJointWorklist worklist, IAbiLayoutClassifier? abi)
    {
        if (abi is null || !worklist.HasPendingReturnWords
            || !worklist.TryBeginStep("joint.return_words", out var window))
        {
            return 0;
        }

        var bound = LateSecondReturnLaneFolding.Apply(worklist.Current, abi);
        var changed = worklist.Commit(bound.Method, bound.Folded);
        worklist.CompleteStep(window);
        return changed ? bound.Folded : 0;
    }

    public static int FoldLeftoverHfaLanes(
        IncrementalJointWorklist worklist,
        IAbiLayoutClassifier? abi,
        IValueTypePartLookup? parts,
        out int retypedFrameSpills)
    {
        ArgumentNullException.ThrowIfNull(worklist);
        var leftover = HfaValuePacking.FoldLeftoverLanes(worklist.Current, abi, parts, out retypedFrameSpills);
        if (worklist.Commit(leftover, Math.Max(1, retypedFrameSpills)))
        {
            JointDeadCodeSolver.SweepIncremental(worklist, includeCyclePruning: false);
            return Math.Max(1, retypedFrameSpills);
        }

        return 0;
    }

    public static (SemanticMethod Method, int Folded) Apply(
        SemanticMethod method,
        IInstanceFieldLookup? fields,
        IAbiLayoutClassifier? abi,
        bool includeFirstWord = true,
        bool includeHfaPacking = false,
        bool projectCompoundParts = true,
        bool includeHfaReturnUses = false,
        bool includeRegisterValueReconstruction = false,
        bool hasBoundReturnWords = false,
        bool includeDeadCode = true)
    {
        ArgumentNullException.ThrowIfNull(method);
        abi ??= fields is not null ? CreateFallbackAbiClassifier(fields, method) : null;
        var current = method;
        var totalFolded = 0;
        SemanticMethod MaybePrune(SemanticMethod candidate) =>
            includeDeadCode
                ? IncrementalJointWorklist.PruneDeadPureLocalsIncremental(candidate).Method
                : candidate;

        // 0. HFA 返回用途连接与打包构造视图
        if (includeHfaReturnUses)
        {
            var hfaUses = HfaReturnUseFolding.Apply(current, abi, fields);
            if (hfaUses.Folded > 0)
            {
                current = hfaUses.Method;
                totalFolded += hfaUses.Folded;
            }
        }

        // 1. 调用结果寄存器与双寄存器 / HFA 返回通道绑定
        var newRegisterReturns = 0;
        var boundCalls = CallResultRegisterBinding.Apply(current, abi, fields);
        if (boundCalls.Bound > 0)
        {
            current = boundCalls.Method;
            totalFolded += boundCalls.Bound;
            newRegisterReturns += boundCalls.Bound;
        }

        if (includeHfaPacking && fields is not null)
        {
            var lateHfa = LateHfaReturnElementFolding.Apply(current, abi, fields);
            if (lateHfa.Folded > 0)
            {
                current = lateHfa.Method;
                totalFolded += lateHfa.Folded;
                newRegisterReturns += lateHfa.Folded;
            }
        }

        // 先在调用结果上配对两个寄存器的写入。高字投影为字段后，栈槽转发将无法再证明它是同一整值的一部分。
        if (projectCompoundParts && current.Blocks.Any(block => block.Statements.Any(statement =>
                statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" })))
        {
            var stores = CoalescePairedRegisterLaneStores(current, fields);
            current = stores.Method;
            totalFolded += stores.Folded;
        }

        // 2. 基于 UnifiedValueLattice 的代数位切片消解（ssa.subpiece + 含尾部填充感知的 load.compound_part / load.register_lane）
        var (afterAlgebra, algebraFolded) = ReduceAlgebraicBitSlices(current, fields, abi, projectCompoundParts);
        if (algebraFolded > 0)
        {
            current = MaybePrune(afterAlgebra);
            totalFolded += algebraFolded;
        }

        // 3. 位切片寄存器格（标量 compound_part(0)、打包 Nullable<T>、按位结构体构造与首字投影）
        if (current.Blocks.Any(b => b.Statements.Any(s => SemanticExpressionWalk.All(s).Any(n => n is SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Insert or "insert.compound_part" }))))
        {
            var spanPtrSize = SemanticLayoutHelper.ResolvePointerSize(current, fields, abi);
            var spanBuilt = JointAccessPathSolver.FoldSpanFromArrayConstructions(current, spanPtrSize);
            if (spanBuilt.Folded > 0)
            {
                current = MaybePrune(spanBuilt.Method);
                totalFolded += spanBuilt.Folded;
            }
        }
        var (afterLattice, latticeFolded) = BitSliceRegisterLattice.Apply(
            current,
            fields,
            includeFirstWord: includeFirstWord,
            hasNewRegisterReturns: hasBoundReturnWords || newRegisterReturns > 0 || algebraFolded > 0,
            includeDeadCode: includeDeadCode);
        if (latticeFolded > 0)
        {
            current = MaybePrune(afterLattice);
            totalFolded += latticeFolded;
        }

        // 4. 多寄存器值汇合与按位/按通道结构体值重建
        if (includeRegisterValueReconstruction && fields is not null)
        {
            var joinedLanes = JoinedRegisterLaneFolding.Apply(current, fields, abi);
            if (joinedLanes.Folded > 0)
            {
                current = joinedLanes.Method;
                totalFolded += joinedLanes.Folded;
            }

            var constructed = RegisterValueConstructionFolding.Apply(current, fields);
            if (constructed.Folded > 0)
            {
                current = constructed.Method;
                totalFolded += constructed.Folded;
            }

            var returnFields = FoldRegisterLaneStructReturnsAndEmbeds(current, fields, abi);
            if (returnFields.Folded > 0)
            {
                current = returnFields.Method;
                totalFolded += returnFields.Folded;
            }

            var reconstructed = FoldPiecewiseValueTypeIdentityCopies(current, fields);
            if (reconstructed.Folded > 0)
            {
                current = MaybePrune(reconstructed.Method);
                totalFolded += reconstructed.Folded;
            }
        }

        // 5. 特征门控的 HFA 值构造与广播组装
        if (includeHfaPacking)
        {
            var prePack = includeHfaReturnUses
                ? PackedConstructorArgumentView.Apply(current, fields)
                : current;
            var packed = HfaValuePacking.RewriteConstructed(prePack, abi, fields as IValueTypePartLookup ?? CreateFallbackPartLookup(fields));
            var splatted = HasLiveSplatUses(packed, method)
                ? LaneSplatConstruction.Apply(packed, abi, fields)
                : packed;
            var zeroLaneHfa = PackZeroBaseInsertedFloatLanes(splatted, fields);
            if (!ReferenceEquals(zeroLaneHfa, current))
            {
                current = MaybePrune(zeroLaneHfa);
                totalFolded++;
            }
        }

        // 6. 架构无关 SIMD / 位重解释标量化 + 残余 ARM64 / modf 语义降层
        if (projectCompoundParts)
        {
            var packedFloatLoads = NarrowPackedFloatMemoryLoadLanes(current, fields, abi);
            if (packedFloatLoads.Folded > 0)
            {
                current = MaybePrune(packedFloatLoads.Method);
                totalFolded += packedFloatLoads.Folded;
            }
        }

        var simd = UnifiedSimdScalarizer.Apply(current, fields, projectCompoundParts: projectCompoundParts);
        if (simd.Folded > 0)
        {
            current = MaybePrune(simd.Method);
            totalFolded += simd.Folded;
        }

        if (includeRegisterValueReconstruction || fields is not null)
        {
            var hasUnresolvedRegLaneInsert = current.Blocks
                .SelectMany(b => b.Statements)
                .SelectMany(SemanticExpressionWalk.All)
                .Any(n => n is SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Insert });
            var armLowered = FrameAndByteIntervalLattice.LowerResidualArm64AndMathIntrinsics(
                current,
                fields,
                lowerBitfieldInserts: includeRegisterValueReconstruction && !hasUnresolvedRegLaneInsert);
            if (armLowered.Folded > 0)
            {
                current = MaybePrune(armLowered.Method);
                totalFolded += armLowered.Folded;
            }
        }

        if (includeRegisterValueReconstruction)
        {
            var bitAlgebra = ReduceBitAndModularAlgebra(current, fields as IMethodDeclarationLookup);
            if (bitAlgebra.Folded > 0)
            {
                current = MaybePrune(bitAlgebra.Method);
                totalFolded += bitAlgebra.Folded;
            }
        }

        if (totalFolded > 0 && !HasAnyStatementDifference(method, current))
        {
            return (method, 0);
        }

        return (current, totalFolded);
    }

    public static (SemanticMethod Method, int Folded) ReduceAlgebraicBitSlices(
        SemanticMethod method,
        IInstanceFieldLookup? fields,
        IAbiLayoutClassifier? abi,
        bool projectCompoundParts = true)
    {
        ArgumentNullException.ThrowIfNull(method);
        var singleDefs = SemanticDefinitions.Collect(method);
        var folded = 0;
        if (projectCompoundParts && abi is not null && singleDefs.Values.Any(value =>
                value is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" or RegisterLanes.Load }))
        {
            var arguments = BindMultiRegisterValueArguments(method, abi);
            if (arguments.Folded > 0)
            {
                method = arguments.Method;
                singleDefs = SemanticDefinitions.Collect(method);
                folded = arguments.Folded;
            }
        }

        var context = method.Method.DeclaringType;
        var pointerSize = abi?.PointerSize ?? TargetAbiDescriptor.For(method.Abi).PointerSize;
        if (projectCompoundParts && fields is not null)
        {
            var (normalizedMethod, normalizedCount) = NormalizePackedRegisterStructPhis(method, fields, context, pointerSize);
            if (normalizedCount > 0)
            {
                method = normalizedMethod;
                singleDefs = SemanticDefinitions.Collect(method);
                folded += normalizedCount;
            }
        }

        var compoundTokenLocals = CollectLoadCompoundTokenLocals(method);
        var localsWithByteShiftUse = new HashSet<int>();
        foreach (var expr in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expr is SemanticExpression.Binary { Operator: ">>" or ">>u", Left: var shL, Right: var shR }
                && SemanticConstants.TryInt64(shR, out var shBits)
                && shBits >= 8)
            {
                foreach (var loc in SemanticExpressionWalk.All(shL).OfType<SemanticExpression.Local>())
                {
                    localsWithByteShiftUse.Add(loc.Id);
                }
            }
        }

        var retypedLocals = new Dictionary<int, TypeConstraint>();
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var blockChanged = false;

            foreach (var stmt in block.Statements)
            {
                var currentStmt = stmt;
                var targetHasUpperShift = currentStmt is SemanticStatement.Assign { Target: SemanticExpression.Local shTgt }
                    && localsWithByteShiftUse.Contains(shTgt.Id);

                if (projectCompoundParts
                    && fields is not null
                    && currentStmt is SemanticStatement.Assign
                    {
                        Target: var assignTarget,
                        Value: var rhsExpr
                    } assignStmt
                    && TryReduceCompoundLaneWithErroneousCast(
                        rhsExpr,
                        assignTarget.Type,
                        singleDefs,
                        compoundTokenLocals,
                        fields,
                        context,
                        pointerSize,
                        out var exactProjectedField)
                    && !(targetHasUpperShift
                        && (exactProjectedField is not SemanticExpression.Field
                            || (UnifiedMemoryFacts.FieldByteWidth(exactProjectedField.Type, fields, context, pointerSize) ?? 0) < pointerSize)))
                {
                    if (assignTarget is SemanticExpression.Local targetLocal)
                    {
                        var updatedTarget = TypeConstraintShape.Same(targetLocal.Type, exactProjectedField.Type)
                            ? targetLocal
                            : targetLocal with { Type = exactProjectedField.Type };
                        if (!TypeConstraintShape.Same(targetLocal.Type, exactProjectedField.Type))
                        {
                            retypedLocals[targetLocal.Id] = exactProjectedField.Type;
                        }

                        currentStmt = assignStmt with { Target = updatedTarget, Value = exactProjectedField };
                    }
                    else
                    {
                        var adaptedValue = BitSliceAlgebra.IsTypeCompatibleOrAdaptable(
                            exactProjectedField,
                            assignTarget.Type,
                            assignStmt.Evidence,
                            pointerSize,
                            out var coerced)
                            ? coerced
                            : exactProjectedField;
                        currentStmt = assignStmt with { Value = adaptedValue };
                    }

                    folded++;
                    blockChanged = true;
                }

                var before = folded;
                var nextStmt = SemanticExpressionRewrite.Statement(currentStmt, expr =>
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "ssa.subpiece",
                            Arguments: [var subSrc, var subOffExpr]
                        } subpiece
                        && SemanticConstants.TryInt64(subOffExpr, out var subOff)
                        && subOff is >= 0 and <= 64)
                    {
                        var sliceBytes = subpiece.AccessWidth > 0
                            ? subpiece.AccessWidth
                            : BitSliceAlgebra.EstimateByteWidth(subpiece.Type, fields, context, pointerSize) ?? 0;
                        if (sliceBytes > 0
                            && BitSliceAlgebra.TryExtractExpressionSlice(
                                subSrc,
                                (int)subOff,
                                sliceBytes,
                                subpiece.Type,
                                subpiece.Evidence,
                                singleDefs,
                                fields,
                                context,
                                pointerSize,
                                out var reducedSubpiece))
                        {
                            folded++;
                            return reducedSubpiece;
                        }
                    }

                    if (expr is SemanticExpression.Unary
                        {
                            Operator: "bit_cast",
                            Operand: var bitCastInner
                        } bitCastExpr)
                    {
                        if (bitCastInner is SemanticExpression.Unary { Operator: "bit_cast", Operand: var roundTripOp }
                            && TypeConstraintShape.Same(roundTripOp.Type, bitCastExpr.Type))
                        {
                            folded++;
                            return roundTripOp;
                        }

                        if (TypeConstraintShape.Same(bitCastInner.Type, bitCastExpr.Type)
                            || (bitCastInner.Type is TypeConstraint.Unknown && bitCastExpr.Type is TypeConstraint.Unknown)
                            || (bitCastInner.Type is TypeConstraint.Float { Width: var fw1 }
                                && bitCastExpr.Type is TypeConstraint.Float { Width: var fw2 }
                                && fw1 == fw2))
                        {
                            folded++;
                            return bitCastInner;
                        }

                        if (bitCastInner.Type is TypeConstraint.Integer { Width: var iw1 }
                            && bitCastExpr.Type is TypeConstraint.Integer { Width: var iw2 }
                            && iw1 == iw2)
                        {
                            folded++;
                            return TypeConstraintShape.Same(bitCastInner.Type, bitCastExpr.Type)
                                ? bitCastInner
                                : new SemanticExpression.Unary("cast", bitCastInner, bitCastExpr.Type, bitCastExpr.Evidence);
                        }
                    }

                    if (projectCompoundParts
                        && fields is not null
                        && expr is SemanticExpression.Unary
                        {
                            Operator: "cast" or "truncate" or "int_convert" or "uint_convert" or "bit_cast" or "unbox" or "as",
                            Type: var unaryTargetType,
                            Operand: var unaryOperand
                        })
                    {
                        if (expr is SemanticExpression.Unary { Operator: not "bit_cast" }
                            && TryReduceCompoundLaneWithErroneousCast(
                                expr,
                                unaryTargetType,
                                singleDefs,
                                compoundTokenLocals,
                                fields,
                                context,
                                pointerSize,
                                out var projectedFromCast))
                        {
                            folded++;
                            return BitSliceAlgebra.IsTypeCompatibleOrAdaptable(
                                projectedFromCast,
                                unaryTargetType,
                                expr.Evidence,
                                pointerSize,
                                out var adaptedCast)
                                ? adaptedCast
                                : projectedFromCast;
                        }

                        if (ContainsCompoundOrRegisterLaneRead(unaryOperand, singleDefs)
                            && BitSliceAlgebra.Lift(expr, UnboxDefinitions(singleDefs), fields, context, pointerSize) is BitSliceExpr.Slice
                            {
                                Source: BitSliceExpr.Whole { Expression: var sliceWholeSrc },
                                ByteOffset: >= 0 and var composedOff,
                                ByteWidth: > 0 and var composedWidth
                            }
                            && !IsRawLoadCompoundToken(sliceWholeSrc, compoundTokenLocals, singleDefs)
                            && BitSliceAlgebra.TryProjectStructSlice(
                                sliceWholeSrc,
                                composedOff,
                                composedWidth,
                                unaryTargetType,
                                expr.Evidence,
                                UnboxDefinitions(singleDefs),
                                fields,
                                context,
                                pointerSize,
                                out var composedProjected))
                        {
                            folded++;
                            return composedProjected;
                        }
                    }

                    if (expr is SemanticExpression.Unary
                        {
                            Operator: "cast" or "truncate" or "int_convert" or "uint_convert" or "bit_cast",
                            Type: var algTargetType,
                            Operand: var algOperand
                        }
                        && ContainsCompoundOrRegisterLaneRead(algOperand, singleDefs))
                    {
                        var liftedAlg = BitSliceAlgebra.Lift(expr, singleDefs, fields, context, pointerSize);
                        if (BitSliceAlgebra.TryMaterializeReducedSlice(
                                liftedAlg,
                                algTargetType,
                                expr.Evidence,
                                fields,
                                context,
                                pointerSize,
                                out var materializedAlg))
                        {
                            folded++;
                            return materializedAlg;
                        }
                    }

                    if (projectCompoundParts
                        && fields is not null
                        && expr is SemanticExpression.Unary
                        {
                            Operator: "to_pointer" or "cast" or "bit_cast" or "int_convert" or "uint_convert" or "zero_extend" or "sign_extend",
                            Operand: var ptrUnarySrc
                        } ptrUnary
                        && (ptrUnary.Operator == "to_pointer" || IsPointerWidthTarget(ptrUnary.Type, pointerSize))
                        && !IsRawLoadCompoundToken(ptrUnarySrc, compoundTokenLocals, singleDefs)
                        && TryProjectLeadingReferenceFieldFromRegisterStruct(
                            ptrUnarySrc,
                            singleDefs,
                            fields,
                            context,
                            pointerSize,
                            expr.Evidence,
                            requireMultiRegisterStruct: ptrUnary.Operator != "to_pointer",
                            out var unaryRefField0))
                    {
                        folded++;
                        return TypeConstraintShape.Same(unaryRefField0.Type, ptrUnary.Type)
                            ? unaryRefField0
                            : ptrUnary with { Operand = unaryRefField0 };
                    }

                    if (projectCompoundParts
                        && fields is not null
                        && expr is SemanticExpression.Binary
                        {
                            Operator: "+" or "-" or "==" or "!=",
                            Left: var binLeft,
                            Right: var binRight
                        } ptrBin)
                    {
                        if (!IsRawLoadCompoundToken(binLeft, compoundTokenLocals, singleDefs)
                            && TryProjectLeadingReferenceFieldFromRegisterStruct(
                                binLeft,
                                singleDefs,
                                fields,
                                context,
                                pointerSize,
                                expr.Evidence,
                                requireMultiRegisterStruct: true,
                                out var leftRefField0))
                        {
                            folded++;
                            return ptrBin with { Left = leftRefField0 };
                        }

                        if (ptrBin.Operator is "+" or "==" or "!="
                            && !IsRawLoadCompoundToken(binRight, compoundTokenLocals, singleDefs)
                            && TryProjectLeadingReferenceFieldFromRegisterStruct(
                                binRight,
                                singleDefs,
                                fields,
                                context,
                                pointerSize,
                                expr.Evidence,
                                requireMultiRegisterStruct: true,
                                out var rightRefField0))
                        {
                            folded++;
                            return ptrBin with { Right = rightRefField0 };
                        }
                    }

                    if (projectCompoundParts
                        && fields is not null
                        && expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub",
                            Arguments: [var ptrAddBase, var ptrAddDisp]
                        } ptrAddIntr)
                    {
                        if (!IsRawLoadCompoundToken(ptrAddBase, compoundTokenLocals, singleDefs)
                            && TryProjectLeadingReferenceFieldFromRegisterStruct(
                                ptrAddBase,
                                singleDefs,
                                fields,
                                context,
                                pointerSize,
                                expr.Evidence,
                                requireMultiRegisterStruct: true,
                                out var baseRefField0))
                        {
                            folded++;
                            return ptrAddIntr with { Arguments = [baseRefField0, ptrAddDisp] };
                        }
                    }

                    if (projectCompoundParts
                        && fields is not null
                        && expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "ToPointer" or "to.pointer" or "ptr.to",
                            Arguments: [var ptrIntrSrc]
                        } ptrIntr
                        && !IsRawLoadCompoundToken(ptrIntrSrc, compoundTokenLocals, singleDefs)
                        && TryProjectLeadingReferenceFieldFromRegisterStruct(
                            ptrIntrSrc,
                            singleDefs,
                            fields,
                            context,
                            pointerSize,
                            expr.Evidence,
                            requireMultiRegisterStruct: false,
                            out var intrRefField0))
                    {
                        folded++;
                        return ptrIntr with { Arguments = [intrRefField0] };
                    }

                    if (projectCompoundParts
                        && fields is not null
                        && expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part" or "load.register_lane",
                            Arguments: [var laneSrc, var laneIdxExpr, ..]
                        } laneRead
                        && SemanticConstants.TryInt64(laneIdxExpr, out var laneIdx)
                        && laneIdx is >= 0 and <= 15
                        && !IsRawLoadCompoundToken(laneSrc, compoundTokenLocals, singleDefs)
                        && TryProjectCompoundOrRegisterLane(
                            laneRead,
                            laneSrc,
                            (int)laneIdx,
                            consumerHintType: null,
                            laneRead.Type,
                            singleDefs,
                            fields,
                            context,
                            pointerSize,
                            out var projectedField)
                        && !(targetHasUpperShift
                            && (projectedField is not SemanticExpression.Field
                                || (UnifiedMemoryFacts.FieldByteWidth(projectedField.Type, fields, context, pointerSize) ?? 0) < pointerSize)))
                    {
                        folded++;
                        return projectedField;
                    }

                    return expr;
                }, descendIntoLambdas: true);

                if (folded != before || !ReferenceEquals(nextStmt, currentStmt))
                {
                    currentStmt = nextStmt;
                    blockChanged = true;
                }

                stmts.Add(currentStmt);
            }

            if (blockChanged)
            {
                rewrittenBlocks[block.Id] = block with { Statements = stmts.MoveToImmutable() };
            }
        }

        if (folded == 0)
        {
            return (method, 0);
        }

        var updatedMethod = IncrementalJointWorklist.ReplaceBlocksPreservingMetadata(method, rewrittenBlocks);

        if (retypedLocals.Count > 0)
        {
            var defCounts = new Dictionary<int, int>();
            foreach (var b in updatedMethod.Blocks)
            {
                foreach (var s in b.Statements)
                {
                    if (s is SemanticStatement.Assign { Target: SemanticExpression.Local l })
                    {
                        defCounts[l.Id] = defCounts.GetValueOrDefault(l.Id) + 1;
                    }
                }
            }

            var safeRetypes = retypedLocals
                .Where(pair => defCounts.GetValueOrDefault(pair.Key) == 1)
                .ToDictionary(pair => pair.Key, pair => pair.Value);

            if (safeRetypes.Count > 0)
            {
                updatedMethod = SemanticExpressionMap.Map(updatedMethod, node =>
                    node is SemanticExpression.Local loc && safeRetypes.TryGetValue(loc.Id, out var newType)
                        ? loc with { Type = newType }
                        : node);
                updatedMethod.Locals.SyncFromBlocks(updatedMethod.Blocks);
            }
        }

        return (updatedMethod, folded);
    }

    private static bool TryReduceCompoundLaneWithErroneousCast(
        SemanticExpression rhs,
        TypeConstraint targetType,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        HashSet<int> compoundTokenLocals,
        IInstanceFieldLookup fields,
        TypeKey context,
        int pointerSize,
        out SemanticExpression projectedField)
    {
        projectedField = default!;
        var inner = rhs;
        var hadWrapperCast = false;
        while (inner is SemanticExpression.Unary
            {
                Operator: "cast" or "unbox" or "as",
                Operand: var op
            })
        {
            hadWrapperCast = true;
            inner = op;
        }

        if (inner is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } } alreadyProjectedField
            && hadWrapperCast
            && IsErasedOrOpenType(targetType)
            && !IsErasedOrOpenType(alreadyProjectedField.Type))
        {
            projectedField = alreadyProjectedField;
            return true;
        }

        if (inner is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part" or "load.register_lane",
                Arguments: [var laneSrc, var laneIdxExpr, ..]
            } laneRead
            || !SemanticConstants.TryInt64(laneIdxExpr, out var laneIdx)
            || laneIdx is < 0 or > 15
            || IsRawLoadCompoundToken(laneSrc, compoundTokenLocals, singleDefs))
        {
            return false;
        }

        if (!TryProjectCompoundOrRegisterLane(
                laneRead,
                laneSrc,
                (int)laneIdx,
                consumerHintType: targetType,
                expectedSliceType: new TypeConstraint.Unknown(laneRead.Evidence),
                singleDefs,
                fields,
                context,
                pointerSize,
                out var rawField))
        {
            return false;
        }

        if (hadWrapperCast || !TypeConstraintShape.Same(targetType, rawField.Type))
        {
            var targetIsErasedOrOpen = IsErasedOrOpenType(targetType);
            if (!targetIsErasedOrOpen && !AccessPathTyping.Fits(rawField.Type, targetType))
            {
                return false;
            }
        }

        projectedField = rawField;
        return true;
    }

    private static bool IsErasedOrOpenType(TypeConstraint type) =>
        type is TypeConstraint.Unknown
            or TypeConstraint.ManagedReference { Type: null or { Namespace: "System", Name: "Object" } }
            or TypeConstraint.ManagedReference { Type: { Assembly.Length: 0, Namespace.Length: 0 } }
            or TypeConstraint.ManagedValue { Type: { Assembly.Length: 0, Namespace.Length: 0 } };

    private static bool ContainsCompoundOrRegisterLaneRead(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        int depth = 0)
    {
        if (depth > 5)
        {
            return false;
        }

        foreach (var node in SemanticExpressionWalk.All(expr))
        {
            if (node is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.register_lane" or "load.compound_part" or "ssa.subpiece"
                        or "insert.register_lane" or "insert.compound_part" or "ssa.piece"
                })
            {
                return true;
            }

            if (node is SemanticExpression.Local loc
                && singleDefs.TryGetValue(loc.Id, out var def)
                && ContainsCompoundOrRegisterLaneRead(def, singleDefs, depth + 1))
            {
                return true;
            }
        }

        return false;
    }

    private static bool TryProjectCompoundOrRegisterLane(
        SemanticExpression.RuntimeIntrinsic laneRead,
        SemanticExpression laneSrc,
        int laneIdx,
        TypeConstraint? consumerHintType,
        TypeConstraint expectedSliceType,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        IInstanceFieldLookup fields,
        TypeKey context,
        int pointerSize,
        out SemanticExpression projectedField)
    {
        projectedField = default!;
        if (laneIdx == 0 && TryCollapseScalarZeroLane(laneRead, laneSrc, singleDefs, fields, context, pointerSize, out projectedField))
        {
            return true;
        }

        if (laneRead.AccessWidth > 0)
        {
            var fixedBytes = laneRead.AccessWidth;
            return BitSliceAlgebra.TryProjectStructSlice(
                laneSrc,
                laneIdx * fixedBytes,
                fixedBytes,
                expectedSliceType,
                laneRead.Evidence,
                singleDefs,
                fields,
                context,
                pointerSize,
                out projectedField);
        }

        if (string.Equals(laneRead.Name, "load.register_lane", StringComparison.Ordinal))
        {
            var regExpected = consumerHintType is null
                && expectedSliceType is TypeConstraint.Integer { Signedness: Signedness.Unknown }
                ? new TypeConstraint.Unknown(laneRead.Evidence)
                : expectedSliceType;
            if (!BitSliceAlgebra.TryProjectStructSlice(
                    laneSrc,
                    laneIdx * pointerSize,
                    pointerSize,
                    regExpected,
                    laneRead.Evidence,
                    singleDefs,
                    fields,
                    context,
                    pointerSize,
                    out projectedField))
            {
                return false;
            }

            if (!ReferenceEquals(regExpected, expectedSliceType) && projectedField is not SemanticExpression.Field)
            {
                projectedField = default!;
                return false;
            }

            return true;
        }

        var srcBytes = BitSliceAlgebra.EstimateByteWidth(laneSrc.Type, fields, context, pointerSize, allowOpenRefParamWidth: true)
            ?? (laneSrc is SemanticExpression.Local srcLoc && singleDefs.TryGetValue(srcLoc.Id, out var srcDef)
                ? BitSliceAlgebra.EstimateByteWidth(srcDef.Type, fields, context, pointerSize, allowOpenRefParamWidth: true)
                : null);

        bool IsStrideInBounds(int stride) =>
            stride > 0 && (srcBytes is not > 0 || (long)laneIdx * stride < srcBytes.Value);

        var tried = new List<int>(4);
        bool TryCandidateStride(int stride, bool requireExactFieldWidth, out SemanticExpression found)
        {
            found = default!;
            if (stride <= 0 || tried.Contains(stride) || !IsStrideInBounds(stride))
            {
                return false;
            }

            tried.Add(stride);
            if (!BitSliceAlgebra.TryProjectStructSlice(
                    laneSrc,
                    laneIdx * stride,
                    stride,
                    expectedSliceType,
                    laneRead.Evidence,
                    singleDefs,
                    fields,
                    context,
                    pointerSize,
                    out var candidate))
            {
                return false;
            }

            if (requireExactFieldWidth
                && BitSliceAlgebra.EstimateByteWidth(candidate.Type, fields, context, pointerSize, allowOpenRefParamWidth: true) != stride)
            {
                return false;
            }

            found = candidate;
            return true;
        }

        if (consumerHintType is not null && !IsErasedOrOpenType(consumerHintType))
        {
            var hintBytes = BitSliceAlgebra.EstimateByteWidth(consumerHintType, fields, context, pointerSize, allowOpenRefParamWidth: true);
            if (hintBytes is 1 or 2 or 4 or 8
                && (srcBytes is not > 0 || (long)laneIdx * hintBytes.Value + hintBytes.Value <= srcBytes.Value)
                && TryCandidateStride(hintBytes.Value, requireExactFieldWidth: laneIdx > 0 && hintBytes.Value < pointerSize, out projectedField))
            {
                return true;
            }
        }

        if (!IsErasedOrOpenType(laneRead.Type))
        {
            var resultBytes = BitSliceAlgebra.EstimateByteWidth(laneRead.Type, fields, context, pointerSize, allowOpenRefParamWidth: true);
            if (resultBytes is > 0 && TryCandidateStride(resultBytes.Value, requireExactFieldWidth: false, out projectedField))
            {
                return true;
            }
        }

        if (TryCandidateStride(pointerSize, requireExactFieldWidth: false, out projectedField))
        {
            return true;
        }

        if (srcBytes is > 0)
        {
            foreach (var subStride in (ReadOnlySpan<int>)[4, 2, 1])
            {
                if ((long)laneIdx * subStride + subStride <= srcBytes.Value
                    && TryCandidateStride(subStride, requireExactFieldWidth: true, out projectedField))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool TryCollapseScalarZeroLane(
        SemanticExpression.RuntimeIntrinsic laneRead,
        SemanticExpression laneSrc,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        IInstanceFieldLookup fields,
        TypeKey context,
        int pointerSize,
        out SemanticExpression collapsed)
    {
        collapsed = default!;
        var srcType = laneSrc.Type;
        if (laneSrc is SemanticExpression.Local loc && singleDefs.TryGetValue(loc.Id, out var def))
        {
            if (def.Type is TypeConstraint.ManagedValue { Type: var defVt } && !BitSliceAlgebra.IsPrimitiveSystemValueType(defVt))
            {
                return false;
            }

            if (srcType is TypeConstraint.Unknown)
            {
                srcType = def.Type;
            }
        }

        var isBool = srcType is TypeConstraint.Integer { Width: 1 }
            || srcType is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } };
        if (isBool)
        {
            if (laneRead.Type is TypeConstraint.Integer { Width: 1 })
            {
                collapsed = laneSrc;
                return true;
            }

            if (laneRead.Type is TypeConstraint.Integer { Width: > 1 } targetInt)
            {
                collapsed = new SemanticExpression.RuntimeIntrinsic(
                    "ssa.select",
                    [
                        laneSrc,
                        new SemanticExpression.Constant(1, targetInt, laneRead.Evidence),
                        new SemanticExpression.Constant(0, targetInt, laneRead.Evidence)
                    ],
                    targetInt,
                    laneRead.Evidence);
                return true;
            }
        }

        var isScalarPrim = srcType is TypeConstraint.Integer { Width: >= 8 and <= 64 }
            or TypeConstraint.Float { Width: 32 or 64 }
            or TypeConstraint.Enum
            || (srcType is TypeConstraint.ManagedValue { Type: var primVt } && BitSliceAlgebra.IsPrimitiveSystemValueType(primVt));
        if (isScalarPrim)
        {
            var srcBytes = BitSliceAlgebra.EstimateByteWidth(srcType, fields, context, pointerSize);
            var dstBytes = BitSliceAlgebra.EstimateByteWidth(laneRead.Type, fields, context, pointerSize);
            if (srcBytes is > 0 && (dstBytes is null || srcBytes.Value <= dstBytes.Value)
                && BitSliceAlgebra.IsTypeCompatibleOrAdaptable(laneSrc, laneRead.Type, laneRead.Evidence, pointerSize, out collapsed))
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsRawLoadCompoundToken(
        SemanticExpression source,
        HashSet<int> compoundTokenLocals,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs)
    {
        if (source is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadCompound })
        {
            return true;
        }

        if (source is SemanticExpression.Local loc)
        {
            if (compoundTokenLocals.Contains(loc.Id))
            {
                return true;
            }

            if (singleDefs.TryGetValue(loc.Id, out var def)
                && def is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadCompound })
            {
                return true;
            }
        }

        return false;
    }

    private static HashSet<int> CollectLoadCompoundTokenLocals(SemanticMethod method)
    {
        var set = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadCompound }
                    })
                {
                    set.Add(target.Id);
                }
            }
        }

        return set;
    }

    private static bool IsPointerWidthTarget(TypeConstraint type, int pointerSize) =>
        type is TypeConstraint.NativePointer
            or TypeConstraint.ManagedReference
            || (type is TypeConstraint.Integer { Width: var w } && w == pointerSize * 8);

    private static bool TryProjectLeadingReferenceFieldFromRegisterStruct(
        SemanticExpression source,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        IInstanceFieldLookup fields,
        TypeKey context,
        int pointerSize,
        Evidence.EvidenceSet evidence,
        bool requireMultiRegisterStruct,
        out SemanticExpression projectedRefField)
    {
        projectedRefField = default!;
        var srcType = source.Type;
        if (srcType is not TypeConstraint.ManagedValue && source is SemanticExpression.Local loc && singleDefs.TryGetValue(loc.Id, out var def))
        {
            srcType = def.Type;
        }

        if (srcType is not TypeConstraint.ManagedValue { Type: var vt }
            || BitSliceAlgebra.IsPrimitiveSystemValueType(vt))
        {
            return false;
        }

        var totalBytes = BitSliceAlgebra.EstimateByteWidth(srcType, fields, context, pointerSize, allowOpenRefParamWidth: true);
        var minBytes = requireMultiRegisterStruct ? pointerSize + 1 : 1;
        if (totalBytes is not (> 0 and var size) || size < minBytes || size > 2 * pointerSize)
        {
            return false;
        }

        if (!BitSliceAlgebra.TryProjectStructSlice(
                source,
                sliceOffset: 0,
                sliceBytes: pointerSize,
                expectedType: new TypeConstraint.Unknown(evidence),
                evidence,
                singleDefs,
                fields,
                context,
                pointerSize,
                out var candidateField)
            || candidateField.Type is not TypeConstraint.ManagedReference)
        {
            return false;
        }

        projectedRefField = candidateField;
        return true;
    }

    /// <summary>
    /// 统一收敛 64 位标量寄存器容器（如 <c>d</c> 寄存器 <c>f64</c> 或 <c>x</c> 寄存器 <c>i64</c>）承载 8 字节小结构体（如 <c>Vector2</c>）的多定义 φ 网：
    /// 当局部 <c>L</c> 的赋值源包含 8 字节具体非原语值类型 <c>S</c>（例如 <c>new Vector2(...)</c>），而其余非自赋值分支为同一 <c>S</c>、
    /// 待同化局部、或从更大结构体偏移 0 处做 8 字节寄存器窄读而被标为外层结构体 <c>Outer</c>（例如 <c>ldr d1, [arr, #32]</c> 读 <c>TrackWaypoint.position.(x,y)</c>）时，
    /// 按字节区间布局公理将偏移 <c>[0..8)</c> 精确投影为 <c>S</c> 值构造并统一重定型 <c>L : ManagedValue(S)</c>。
    /// </summary>
    private static (SemanticMethod Method, int Normalized) NormalizePackedRegisterStructPhis(
        SemanticMethod method,
        IInstanceFieldLookup fields,
        TypeKey context,
        int pointerSize)
    {
        var defsByLocal = new Dictionary<int, List<SemanticExpression>>();
        var localContainerTypes = new Dictionary<int, TypeConstraint>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var val })
                {
                    localContainerTypes.TryAdd(target.Id, target.Type);
                    if (val is SemanticExpression.Local selfLoc && selfLoc.Id == target.Id)
                    {
                        continue;
                    }

                    if (!defsByLocal.TryGetValue(target.Id, out var list))
                    {
                        defsByLocal[target.Id] = list = [];
                    }

                    list.Add(val);
                }
            }
        }

        if (defsByLocal.Count == 0)
        {
            return (method, 0);
        }

        static bool IsEightByteRegisterContainer(TypeConstraint type) =>
            type is TypeConstraint.Float { Width: 64 }
                or TypeConstraint.Integer { Width: 64 }
                or TypeConstraint.Unknown;

        var candidateStructByLocal = new Dictionary<int, TypeKey>();
        var progress = true;
        while (progress)
        {
            progress = false;
            foreach (var (locId, defs) in defsByLocal)
            {
                if (candidateStructByLocal.ContainsKey(locId)
                    || !IsEightByteRegisterContainer(localContainerTypes[locId]))
                {
                    continue;
                }

                TypeKey? anchorStruct = null;
                foreach (var d in defs)
                {
                    TypeKey? rhsVt = d.Type is TypeConstraint.ManagedValue { Type: var vt } && !BitSliceAlgebra.IsPrimitiveSystemValueType(vt)
                        ? vt
                        : d is SemanticExpression.Local rhsLoc && candidateStructByLocal.TryGetValue(rhsLoc.Id, out var propagated)
                            ? propagated
                            : null;
                    if (rhsVt is { } concrete
                        && BitSliceAlgebra.EstimateByteWidth(new TypeConstraint.ManagedValue(concrete, d.Evidence), fields, context, pointerSize) == 8)
                    {
                        if (anchorStruct is null)
                        {
                            anchorStruct = concrete;
                        }
                        else if (!anchorStruct.Value.Equals(concrete))
                        {
                            anchorStruct = null;
                            break;
                        }
                    }
                }

                if (anchorStruct is { } chosen)
                {
                    candidateStructByLocal[locId] = chosen;
                    progress = true;
                }
            }
        }

        if (candidateStructByLocal.Count == 0)
        {
            return (method, 0);
        }

        var singleDefs = SemanticDefinitions.Collect(method);

        // 验证每个候选局部的所有定义源都能精确收敛到 chosen（同一类型、同组候选局部、或 [0..8) 布局同构的外层大结构体前缀投影）。
        var validLocals = new Dictionary<int, TypeKey>(candidateStructByLocal);
        var validating = true;
        while (validating && validLocals.Count > 0)
        {
            validating = false;
            foreach (var (locId, targetVt) in validLocals.ToArray())
            {
                var targetSpans = BitSliceAlgebra.ResolveValueTypeFieldSpans(targetVt, fields, context, pointerSize);
                if (targetSpans.IsDefaultOrEmpty)
                {
                    validLocals.Remove(locId);
                    validating = true;
                    continue;
                }

                var allCompatible = true;
                foreach (var d in defsByLocal[locId])
                {
                    if (d.Type is TypeConstraint.ManagedValue { Type: var dVt } && dVt.Equals(targetVt))
                    {
                        continue;
                    }

                    if (d is SemanticExpression.Local rhsLoc && validLocals.TryGetValue(rhsLoc.Id, out var rhsTargetVt) && rhsTargetVt.Equals(targetVt))
                    {
                        continue;
                    }

                    if (!TryBuildSubStructPrefixProjection(d, targetVt, targetSpans, singleDefs, fields, context, pointerSize, out _))
                    {
                        allCompatible = false;
                        break;
                    }
                }

                if (!allCompatible)
                {
                    validLocals.Remove(locId);
                    validating = true;
                }
            }
        }

        if (validLocals.Count == 0)
        {
            return (method, 0);
        }

        // 同时确认这些局部没有被当作原生 double 算术（+f / -f / *f / /f）整颗直接参与运算（只允许拷贝、字段/compound_part 提取、实参传递）。
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f", Left: var bl, Right: var br })
                    {
                        if (bl is SemanticExpression.Local ll && validLocals.Remove(ll.Id)) { }
                        if (br is SemanticExpression.Local rl && validLocals.Remove(rl.Id)) { }
                    }
                }
            }
        }

        if (validLocals.Count == 0)
        {
            return (method, 0);
        }

        var normalized = 0;
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var stmt in block.Statements)
            {
                var nextStmt = stmt;
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs } assign
                    && validLocals.TryGetValue(target.Id, out var targetVt))
                {
                    var targetType = new TypeConstraint.ManagedValue(targetVt, target.Evidence);
                    var nextRhs = rhs;
                    if (!(rhs.Type is TypeConstraint.ManagedValue { Type: var rVt } && rVt.Equals(targetVt))
                        && !(rhs is SemanticExpression.Local rLoc && validLocals.TryGetValue(rLoc.Id, out var rLocVt) && rLocVt.Equals(targetVt)))
                    {
                        var spans = BitSliceAlgebra.ResolveValueTypeFieldSpans(targetVt, fields, context, pointerSize);
                        if (TryBuildSubStructPrefixProjection(rhs, targetVt, spans, singleDefs, fields, context, pointerSize, out var projectedStruct))
                        {
                            nextRhs = projectedStruct;
                        }
                    }

                    nextStmt = assign with
                    {
                        Target = target with { Type = targetType },
                        Value = nextRhs
                    };
                    changed = true;
                    normalized++;
                }

                builder.Add(nextStmt);
            }

            if (changed)
            {
                rewrittenBlocks[block.Id] = block with { Statements = builder.MoveToImmutable() };
            }
        }

        var updated = IncrementalJointWorklist.ReplaceBlocksPreservingMetadata(method, rewrittenBlocks);
        updated = SemanticExpressionMap.Map(updated, node =>
            node is SemanticExpression.Local loc && validLocals.TryGetValue(loc.Id, out var vt)
                ? loc with { Type = new TypeConstraint.ManagedValue(vt, loc.Evidence) }
                : node);
        updated.Locals.SyncFromBlocks(updated.Blocks);
        return (updated, Math.Max(1, normalized));
    }

    private static bool TryBuildSubStructPrefixProjection(
        SemanticExpression source,
        TypeKey targetVt,
        ImmutableArray<BitSliceAlgebra.ResolvedFieldSpan> targetSpans,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        IInstanceFieldLookup fields,
        TypeKey context,
        int pointerSize,
        out SemanticExpression constructed)
    {
        constructed = default!;
        if (source.Type is not TypeConstraint.ManagedValue { Type: var outerVt }
            || BitSliceAlgebra.IsPrimitiveSystemValueType(outerVt))
        {
            return false;
        }

        var outerBytes = BitSliceAlgebra.EstimateByteWidth(source.Type, fields, context, pointerSize);
        if (outerBytes is not > 8)
        {
            return false;
        }

        // 仅允许无副作用可重复读取的源（局部或形参），避免重复求值有副作用的调用。
        if (source is not (SemanticExpression.Local or SemanticExpression.Parameter))
        {
            return false;
        }

        var args = ImmutableArray.CreateBuilder<SemanticExpression>(targetSpans.Length);
        var paramTypes = ImmutableArray.CreateBuilder<TypeConstraint>(targetSpans.Length);
        var members = ImmutableArray.CreateBuilder<FieldKey>(targetSpans.Length);
        foreach (var span in targetSpans.OrderBy(s => s.Offset))
        {
            if (!BitSliceAlgebra.TryProjectStructSlice(
                    source,
                    span.Offset,
                    span.ByteWidth,
                    span.Type,
                    source.Evidence,
                    singleDefs,
                    fields,
                    context,
                    pointerSize,
                    out var fieldSlice)
                || !TypeConstraintShape.Same(fieldSlice.Type, span.Type))
            {
                return false;
            }

            args.Add(fieldSlice);
            paramTypes.Add(span.Type);
            members.Add(span.Field);
        }

        var targetType = new TypeConstraint.ManagedValue(targetVt, source.Evidence);
        if (fields is ITrivialConstructorLookup ctors
            && ctors.TrivialConstructorFields(targetVt, targetSpans.Length) is { IsDefaultOrEmpty: false } ctorFields
            && ctorFields.Length == targetSpans.Length
            && ctorFields.Zip(members).All(pair => string.Equals(pair.First.Name, pair.Second.Name, StringComparison.Ordinal)))
        {
            constructed = new SemanticExpression.NewObject(
                targetVt,
                args.MoveToImmutable(),
                targetType,
                source.Evidence,
                paramTypes.MoveToImmutable());
            return true;
        }

        constructed = new SemanticExpression.NewObject(
            targetVt,
            args.MoveToImmutable(),
            targetType,
            source.Evidence,
            paramTypes.MoveToImmutable())
        {
            Members = members.MoveToImmutable()
        };
        return true;
    }

    // =========================================================================
    // 原生多寄存器值实参绑定、成对存储归并、返回通道重建与按字段恒等拷贝折叠（零 §4.2 依赖）
    // =========================================================================

    private static (SemanticMethod Method, int Folded) BindMultiRegisterValueArguments(
        SemanticMethod method,
        IAbiLayoutClassifier abi)
    {
        var definitions = SemanticDefinitions.Collect(method);
        SemanticValueStability? stability = null;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;

        foreach (var block in method.Blocks)
        {
            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;

            for (var idx = 0; idx < block.Statements.Length; idx++)
            {
                var stmt = block.Statements[idx];
                var callExpr = stmt switch
                {
                    SemanticStatement.Assign a => a.Value as SemanticExpression.Call,
                    SemanticStatement.Expression e => e.Value as SemanticExpression.Call,
                    SemanticStatement.Return { Value: SemanticExpression.Call rc } => rc,
                    _ => null
                };
                if (callExpr is null || callExpr.ParameterTypes.IsDefaultOrEmpty
                    || !callExpr.ParameterTypes.Any(t => t is TypeConstraint.ManagedValue or TypeConstraint.Enum))
                {
                    stmts.Add(stmt);
                    continue;
                }

                var copyable = (stability ??= new SemanticValueStability(method)).CopyableDefinitionsAt(definitions, block.Id, idx);
                var args = callExpr.Arguments.ToBuilder();
                var callChanged = false;

                for (var a = 0; a < Math.Min(args.Count, callExpr.ParameterTypes.Length); a++)
                {
                    var declared = callExpr.ParameterTypes[a];
                    var declaredKey = declared switch
                    {
                        TypeConstraint.ManagedValue { Type: var k } => (TypeKey?)k,
                        TypeConstraint.Enum { Type: var ek } => ek,
                        _ => null
                    };

                    if (declaredKey is { } singleKey
                        && abi.TryClassifyValueTypeReturn(declared) is { Kind: Aapcs64TypeKind.Integer or Aapcs64TypeKind.Aggregate, Size: > 0 and <= 8 } singleLayout
                        && !ValueTypeAbiLayout.IsTwoRegisterAggregate(singleLayout)
                        && SemanticDefinitions.Deref(args[a], copyable) is SemanticExpression.Binary { Operator: "&" } maskBin)
                    {
                        var (valSide, bitsSide) = maskBin.Right is SemanticExpression.Constant
                            ? (maskBin.Left, maskBin.Right)
                            : (maskBin.Right, maskBin.Left);
                        var full = singleLayout.Size >= 8 ? ulong.MaxValue : (1UL << (singleLayout.Size * 8)) - 1UL;
                        var valKey = valSide.Type switch
                        {
                            TypeConstraint.ManagedValue { Type: var vk } => (TypeKey?)vk,
                            TypeConstraint.Enum { Type: var vek } => vek,
                            _ => null
                        };
                        if (SemanticConstants.TryInt64(bitsSide, out var raw)
                            && (unchecked((ulong)raw) & full) == full
                            && valKey is { } vkActual
                            && TypeKey.SameDefinition(vkActual, singleKey))
                        {
                            args[a] = valSide;
                            callChanged = true;
                            folded++;
                            continue;
                        }
                    }

                    if (declared is TypeConstraint.ManagedValue managed
                        && ValueTypeAbiLayout.IsTwoRegisterAggregate(abi.TryClassifyValueTypeReturn(managed))
                        && SemanticDefinitions.Deref(args[a], copyable) is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part" or RegisterLanes.Load,
                            AccessWidth: 0 or RegisterLanes.LaneBytes,
                            Arguments: [var src, var laneArg]
                        }
                        && SemanticConstants.TryInt64(laneArg, out var lane) && lane == 0)
                    {
                        var typedSrc = src.Type is TypeConstraint.ManagedValue ? src : SemanticDefinitions.Deref(src, definitions);
                        if (typedSrc.Type is TypeConstraint.ManagedValue { Type: var sk } && sk.Equals(managed.Type))
                        {
                            args[a] = src;
                            callChanged = true;
                            folded++;
                        }
                    }
                }

                if (callChanged)
                {
                    var nextCall = callExpr with { Arguments = args.ToImmutable() };
                    stmt = stmt switch
                    {
                        SemanticStatement.Assign a => a with { Value = nextCall },
                        SemanticStatement.Expression e => e with { Value = nextCall },
                        SemanticStatement.Return r => r with { Value = nextCall },
                        _ => stmt
                    };
                    changed = true;
                }

                stmts.Add(stmt);
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = stmts.ToImmutable() };
            }
        }

        return rewritten.Count == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static (SemanticMethod Method, int Folded) CoalescePairedRegisterLaneStores(
        SemanticMethod method,
        IInstanceFieldLookup? lookup)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var context = method.Method.DeclaringType;
        var assignedByLocal = method.Blocks
            .SelectMany(b => b.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(a => a.Target is SemanticExpression.Local)
            .ToLookup(a => ((SemanticExpression.Local)a.Target).Id, a => a.Value);

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        SemanticValueStability? stability = null;

        foreach (var block in method.Blocks)
        {
            var stmts = block.Statements.ToBuilder();
            var dropIndices = new HashSet<int>();
            var changed = false;

            for (var i = 0; i < stmts.Count; i++)
            {
                if (stmts[i] is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store)
                {
                    continue;
                }

                if (store.Name == "store.compound"
                    && store.Arguments is [var cLo, var cHi, .. var cAddr]
                    && cAddr.Length is 1 or 2
                    && !(cAddr.Length == 1 && cAddr[0] is SemanticExpression.Constant))
                {
                    // (a) 汇合双寄存器对：`stp x0, x1, [dst]` 其中 x0:x1 在每条支路均为同一整颗 16B 值的第 0、1 寄存器字（TwoRegisterValueGameTests.ATwoRegisterResultJoinedFromTwoPathsIsStoredWhole）
                    if (cLo is SemanticExpression.Local loLoc
                        && cHi is SemanticExpression.Local hiLoc
                        && ArePairedAggregateWordsAcrossDefs(method, loLoc, hiLoc, assignedByLocal))
                    {
                        stmts[i] = store with
                        {
                            Name = "store.unknown",
                            Arguments = [loLoc, .. cAddr],
                            AccessWidth = 2 * RegisterLanes.LaneBytes
                        };
                        changed = true;
                        folded++;
                        continue;
                    }

                    // (b) 同块同源双字或同条件 ssa.select 双字拼回整颗值
                    if (lookup is not null)
                    {
                        var defsAt = (stability ??= new SemanticValueStability(method)).DefinitionsAt(definitions, block.Id, i);
                        if (cLo.Type is TypeConstraint.ManagedValue { Type: var loVt }
                            && RegisterValueConstructionFolding.WholeOfLanePair(cLo, cHi, loVt, lookup, context, defsAt, RegisterLanes.LaneBytes) is { } wholeVal)
                        {
                            stmts[i] = store with
                            {
                                Name = "store.unknown",
                                Arguments = [wholeVal, .. cAddr],
                                AccessWidth = 2 * RegisterLanes.LaneBytes
                            };
                            changed = true;
                            folded++;
                            continue;
                        }

                        var dLo = cLo is SemanticExpression.Local loS && defsAt.TryGetValue(loS.Id, out var loSd) ? loSd : cLo;
                        var dHi = cHi is SemanticExpression.Local hiS && defsAt.TryGetValue(hiS.Id, out var hiSd) ? hiSd : cHi;
                        if (dLo is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var cond1, var tLo, var fLo] }
                            && dHi is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var cond2, var tHi, var fHi] }
                            && SemanticDefinitions.StructurallyEqual(cond1, cond2)
                            && tLo.Type is TypeConstraint.ManagedValue { Type: var selVt }
                            && fLo.Type is TypeConstraint.ManagedValue { Type: var selFalseVt }
                            && TypeKey.SameDefinition(selVt, selFalseVt)
                            && RegisterValueConstructionFolding.WholeOfLanePair(tLo, tHi, selVt, lookup, context, defsAt, RegisterLanes.LaneBytes) is { } wholeTrue
                            && RegisterValueConstructionFolding.WholeOfLanePair(fLo, fHi, selVt, lookup, context, defsAt, RegisterLanes.LaneBytes) is { } wholeFalse)
                        {
                            var mergedSelect = new SemanticExpression.RuntimeIntrinsic(
                                "ssa.select",
                                [cond1, wholeTrue, wholeFalse],
                                tLo.Type,
                                store.Evidence);
                            stmts[i] = store with
                            {
                                Name = "store.unknown",
                                Arguments = [mergedSelect, .. cAddr],
                                AccessWidth = 2 * RegisterLanes.LaneBytes
                            };
                            changed = true;
                            folded++;
                            continue;
                        }
                    }

                    continue;
                }

                // 分立两条存储（正序 `lo` 后 `hi` 或逆序 `hi` 后 `lo`）归并为单条宽写，以及整字段赋值后冗余高字存储消除
                if (store.Name == "store.unknown"
                    && store.Arguments is [var curVal, .. var curAddr]
                    && curAddr.Length is 1 or 2
                    && !(curAddr.Length == 1 && curAddr[0] is SemanticExpression.Constant)
                    && TryExtractBaseAndOffset(curAddr, out var curBase, out var curOff))
                {
                    var curIsHi = TryMatchHighWordOfAggregate(curVal, definitions, stmts, i, out var curAgg);
                    if (curIsHi && IsRedundantHighWordAfterWholeFieldAssign(method, block, stmts, i, curBase, curOff - RegisterLanes.LaneBytes, curAgg, lookup, context))
                    {
                        dropIndices.Add(i);
                        changed = true;
                        folded++;
                        continue;
                    }

                    for (var prev = i - 1; prev >= 0; prev--)
                    {
                        if (dropIndices.Contains(prev))
                        {
                            continue;
                        }

                        var prevStmt = stmts[prev];
                        if (prevStmt is SemanticStatement.StoreIntrinsic
                            {
                                Name: "store.unknown",
                                Arguments: [var prevVal, .. var prevAddr]
                            } prevStore
                            && prevAddr.Length is 1 or 2
                            && !(prevAddr.Length == 1 && prevAddr[0] is SemanticExpression.Constant)
                            && TryExtractBaseAndOffset(prevAddr, out var prevBase, out var prevOff)
                            && SemanticDefinitions.StructurallyEqual(prevBase, curBase))
                        {
                            if (curIsHi
                                && curOff - prevOff == RegisterLanes.LaneBytes
                                && IsLowWordOrWholeOfSameAggregate(prevVal, curAgg, definitions))
                            {
                                var hiBytes = store.AccessWidth > 0 ? store.AccessWidth : RegisterLanes.LaneBytes;
                                stmts[prev] = prevStore with
                                {
                                    Arguments = prevStore.Arguments.SetItem(0, curAgg),
                                    AccessWidth = RegisterLanes.LaneBytes + hiBytes
                                };
                                dropIndices.Add(i);
                                changed = true;
                                folded++;
                                break;
                            }

                            if (!curIsHi
                                && prevOff - curOff == RegisterLanes.LaneBytes
                                && TryMatchHighWordOfAggregate(prevVal, definitions, stmts, prev, out var prevAgg)
                                && IsLowWordOrWholeOfSameAggregate(curVal, prevAgg, definitions))
                            {
                                var hiBytes = prevStore.AccessWidth > 0 ? prevStore.AccessWidth : RegisterLanes.LaneBytes;
                                stmts[i] = store with
                                {
                                    Arguments = store.Arguments.SetItem(0, prevAgg),
                                    AccessWidth = RegisterLanes.LaneBytes + hiBytes
                                };
                                dropIndices.Add(prev);
                                changed = true;
                                folded++;
                                break;
                            }
                        }

                        var wr = IsPureLaneReadAssign(prevStmt, out var laneTgtId)
                            ? new SemanticVariableWrites([laneTgtId], [], false)
                            : SemanticVariableWrites.Of(prevStmt);
                        if (SemanticExpressionWalk.All(curBase).Any(n =>
                                (n is SemanticExpression.Local l && wr.Locals.Contains(l.Id))
                                || (n is SemanticExpression.Parameter p && wr.Parameters.Contains(p.Index)))
                            || (curIsHi && SemanticExpressionWalk.All(curAgg).Any(n =>
                                (n is SemanticExpression.Local l && wr.Locals.Contains(l.Id))
                                || (n is SemanticExpression.Parameter p && wr.Parameters.Contains(p.Index)))))
                        {
                            break;
                        }

                        if (prevStmt is SemanticStatement.StoreIntrinsic or SemanticStatement.MemoryFence
                            || (prevStmt is not SemanticStatement.Assign { Target: SemanticExpression.Local }
                                && SemanticExpressionWalk.Roots(prevStmt).Any(EvaluationEffects.AnyObservable)))
                        {
                            break;
                        }
                    }
                }
            }

            if (changed)
            {
                var filtered = dropIndices.Count == 0
                    ? stmts.ToImmutable()
                    : [.. stmts.Where((_, idx) => !dropIndices.Contains(idx))];
                rewritten[block.Id] = block with { Statements = filtered };
            }
        }

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static bool ArePairedAggregateWordsAcrossDefs(
        SemanticMethod method,
        SemanticExpression.Local lo,
        SemanticExpression.Local hi,
        ILookup<int, SemanticExpression> assigned)
    {
        var loDefs = assigned[lo.Id].ToList();
        var hiDefs = assigned[hi.Id].ToList();
        if (loDefs.Count == 0 || loDefs.Count != hiDefs.Count)
        {
            return false;
        }

        // 检查在每个定义块中 `hi = load.register_lane(S, 1)` / `load.compound_part(S, 1)` 且 `S` 即同路 `lo` 或其右值
        var loByBlock = new Dictionary<int, SemanticExpression>();
        var hiByBlock = new Dictionary<int, SemanticExpression>();
        foreach (var blk in method.Blocks)
        {
            foreach (var st in blk.Statements)
            {
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local t, Value: var v })
                {
                    if (t.Id == lo.Id && !loByBlock.TryAdd(blk.Id, v)) return false;
                    if (t.Id == hi.Id && !hiByBlock.TryAdd(blk.Id, v)) return false;
                }
            }
        }

        if (hiByBlock.Count == 0)
        {
            return false;
        }

        foreach (var (hBlk, hVal) in hiByBlock)
        {
            if (hVal is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: RegisterLanes.Load or "load.compound_part",
                    Arguments: [var src, var idxArg, ..]
                }
                || !SemanticConstants.TryInt64(idxArg, out var lane)
                || lane != 1)
            {
                return false;
            }

            if (src is SemanticExpression.Local srcLoc && srcLoc.Id == lo.Id)
            {
                continue;
            }

            if (loByBlock.TryGetValue(hBlk, out var sameBlkLo))
            {
                if (SemanticDefinitions.StructurallyEqual(sameBlkLo, src))
                {
                    continue;
                }

                if (sameBlkLo is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: RegisterLanes.Load or "load.compound_part",
                        Arguments: [var loSrc, var loIdx, ..]
                    }
                    && SemanticConstants.TryInt64(loIdx, out var l0) && l0 == 0
                    && SemanticDefinitions.StructurallyEqual(loSrc, src))
                {
                    continue;
                }
            }

            return false;
        }

        return lo.Type is TypeConstraint.ManagedValue;
    }

    private static bool TryMatchHighWordOfAggregate(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        IList<SemanticStatement> blockStmts,
        int uptoIndex,
        out SemanticExpression aggregate)
    {
        aggregate = default!;
        var candidate = expr;
        if (candidate is SemanticExpression.Local loc)
        {
            if (singleDefs.TryGetValue(loc.Id, out var sDef))
            {
                candidate = sDef;
            }
            else
            {
                for (var k = uptoIndex - 1; k >= 0; k--)
                {
                    if (blockStmts[k] is SemanticStatement.Assign { Target: SemanticExpression.Local t, Value: var v } && t.Id == loc.Id)
                    {
                        candidate = v;
                        break;
                    }
                }
            }
        }

        if (candidate is SemanticExpression.RuntimeIntrinsic
            {
                Name: RegisterLanes.Load or "load.compound_part",
                Arguments: [var src, var idxArg, ..]
            }
            && SemanticConstants.TryInt64(idxArg, out var lane) && lane == 1
            && src.Type is TypeConstraint.ManagedValue)
        {
            aggregate = src;
            return true;
        }

        return false;
    }

    private static bool IsLowWordOrWholeOfSameAggregate(
        SemanticExpression loExpr,
        SemanticExpression aggregate,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs)
    {
        if (SemanticDefinitions.StructurallyEqual(loExpr, aggregate))
        {
            return true;
        }

        var deref = loExpr is SemanticExpression.Local l && singleDefs.TryGetValue(l.Id, out var d) ? d : loExpr;
        return deref is SemanticExpression.RuntimeIntrinsic
            {
                Name: RegisterLanes.Load or "load.compound_part",
                Arguments: [var src, var idxArg, ..]
            }
            && SemanticConstants.TryInt64(idxArg, out var lane) && lane == 0
            && SemanticDefinitions.StructurallyEqual(src, aggregate);
    }

    private static bool TryExtractBaseAndOffset(
        ImmutableArray<SemanticExpression> addrArgs,
        out SemanticExpression baseExpr,
        out long offset)
    {
        baseExpr = addrArgs[0];
        offset = 0;
        if (addrArgs.Length == 2 && !SemanticConstants.TryInt64(addrArgs[1], out offset))
        {
            return false;
        }

        if (UnifiedMemoryFacts.TryAddress(baseExpr, out var innerBase, out var baked))
        {
            baseExpr = innerBase;
            offset += baked;
        }

        return true;
    }

    private static (SemanticMethod Method, int Folded) FoldRegisterLaneStructReturnsAndEmbeds(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        IAbiLayoutClassifier? abi)
    {
        if (abi is null)
        {
            return (method, 0);
        }

        var laneBytes = method.Abi.PointerSize == 4 ? 4 : SemanticLayoutHelper.ResolvePointerSize(method, lookup, abi);
        var abiLayout = ValueTypeAbiLayout.For(TargetAbiDescriptor.For(method.Abi).Abi);
        var definitions = SemanticDefinitions.Collect(method);
        var context = method.Method.DeclaringType;
        var nextLocal = NextAvailableLocalId(method);
        SemanticValueStability? stability = null;
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            var output = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length + 4);
            var changed = false;

            for (var idx = 0; idx < block.Statements.Length; idx++)
            {
                var stmt = block.Statements[idx];

                // 1) `return insert.register_lane(insert.register_lane(Default(T), 0, lo), 1, hi)` 或单寄存器位域返回 `return bfi/bfxil(...)`
                if (stmt is SemanticStatement.Return { Value: SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi" or "arm64.bfxil" } singleBitPack } singleRetStmt
                    && (method.ReturnType switch
                    {
                        TypeConstraint.ManagedValue mv => mv,
                        TypeConstraint.Enum en when lookup.FindInstanceField(en.Type, 0, context) is { Key.Name: not "value__" } => new TypeConstraint.ManagedValue(en.Type, en.Evidence),
                        _ => null
                    }) is { } singleRetVt
                    && lookup.UnboxedInstanceSize(singleRetVt.Type, context) is > 0 and <= 8)
                {
                    var singleTmp = new SemanticExpression.Local(nextLocal++, null, singleRetVt, singleBitPack.Evidence);
                    var singleZero = new SemanticExpression.Constant(0L, new TypeConstraint.Integer(laneBytes * 8, Signedness.Unknown, singleBitPack.Evidence), singleBitPack.Evidence);
                    var singleBuilt = UnifiedMemoryFacts.ConstructFromLanes(singleBitPack, singleZero, singleTmp, singleRetVt, context, definitions, lookup, abi, singleBitPack.Evidence, laneBytes)
                        ?? TryDecomposeSingleRegisterBitfields(singleBitPack, singleTmp, singleRetVt, context, definitions, lookup, laneBytes, singleBitPack.Evidence);
                    if (singleBuilt is not null)
                    {
                        output.AddRange(singleBuilt.Value);
                        output.Add(singleRetStmt with { Value = singleTmp });
                        changed = true;
                        folded++;
                        continue;
                    }
                }

                if (stmt is SemanticStatement.Return { Value: SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Insert } retChain } retStmt
                    && ExtractRegisterLaneChain(retChain, method.ReturnType as TypeConstraint.ManagedValue, out var retVt, out var rLo, out var rHi, out var isDefaultSeed))
                {
                    var retSize = lookup.UnboxedInstanceSize(retVt.Type, context) ?? (laneBytes * 2);
                    if (!isDefaultSeed && (rLo is null || (retSize > laneBytes && rHi is null)))
                    {
                        output.Add(stmt);
                        continue;
                    }

                    var here = (stability ??= new SemanticValueStability(method)).CopyableDefinitionsAt(definitions, block.Id, idx);
                    var zero = new SemanticExpression.Constant(0L, new TypeConstraint.Integer(laneBytes * 8, Signedness.Unknown, retChain.Evidence), retChain.Evidence);
                    var effLo = rLo ?? zero;
                    var effHi = rHi ?? zero;
                    if (SemanticConstants.TryInt64(effLo, out var loZeroVal) && loZeroVal == 0
                        && (retSize <= laneBytes || (SemanticConstants.TryInt64(effHi, out var hiZeroVal) && hiZeroVal == 0)))
                    {
                        output.Add(retStmt with { Value = new SemanticExpression.RuntimeIntrinsic("Default", [], retVt, retChain.Evidence) });
                        changed = true;
                        folded++;
                        continue;
                    }

                    if (rLo is not null && rHi is not null
                        && (RegisterValueConstructionFolding.WholeOfLanePair(rLo, rHi, retVt.Type, lookup, context, here, laneBytes)
                            ?? TryMatchSameValueLanes(rLo, rHi, retVt.Type, block.Statements, idx, definitions, lookup, context, laneBytes)) is { } wholePair
                        && wholePair.Type is TypeConstraint.ManagedValue { Type: var wpKey }
                        && TypeKey.SameDefinition(wpKey, retVt.Type))
                    {
                        output.Add(retStmt with { Value = wholePair });
                        changed = true;
                        folded++;
                        continue;
                    }

                    var tmp = new SemanticExpression.Local(nextLocal++, null, retVt, retChain.Evidence);
                    if (UnifiedMemoryFacts.ConstructFromLanes(effLo, effHi, tmp, retVt, context, definitions, lookup, abi, retChain.Evidence, laneBytes) is { } built)
                    {
                        output.AddRange(built);
                        output.Add(retStmt with { Value = tmp });
                        changed = true;
                        folded++;
                        continue;
                    }
                }

                // 2) 语句内嵌最外层 `insert.register_lane(Default(T), ...)`（不深入 Lambda 体，Lambda 体交步骤 3 独立处理）
                var current = stmt;
                foreach (var chain in WalkNonLambdaExpressions(stmt)
                             .OfType<SemanticExpression.RuntimeIntrinsic>()
                             .Where(n => n.Name == RegisterLanes.Insert)
                             .ToList())
                {
                    if (!WalkNonLambdaExpressions(current).Any(n => ReferenceEquals(n, chain))
                        || WalkNonLambdaExpressions(current).OfType<SemanticExpression.RuntimeIntrinsic>()
                            .Any(o => o.Name == RegisterLanes.Insert && !ReferenceEquals(o, chain) && o.Arguments.Length > 0 && ReferenceEquals(o.Arguments[0], chain))
                        || !ExtractRegisterLaneChain(chain, null, out var embVt, out var eLo, out var eHi, out var embDefaultSeed)
                        || !abiLayout.IsTwoRegisterAggregate(abi.TryClassifyValueTypeReturn(embVt))
                        || ArrayAddressing.IsSpanType(embVt.Type)
                        || (!embDefaultSeed && (eLo is null || eHi is null)))
                    {
                        continue;
                    }

                    var here = (stability ??= new SemanticValueStability(method)).CopyableDefinitionsAt(definitions, block.Id, idx);
                    if (eLo is not null && eHi is not null
                        && (RegisterValueConstructionFolding.WholeOfLanePair(eLo, eHi, embVt.Type, lookup, context, here, laneBytes)
                            ?? TryMatchSameValueLanes(eLo, eHi, embVt.Type, block.Statements, idx, definitions, lookup, context, laneBytes)) is { } wholeEmb
                        && wholeEmb.Type is TypeConstraint.ManagedValue { Type: var weKey }
                        && TypeKey.SameDefinition(weKey, embVt.Type))
                    {
                        current = SemanticExpressionRewrite.Statement(current, n => ReferenceEquals(n, chain) ? wholeEmb : n);
                        changed = true;
                        folded++;
                        continue;
                    }

                    if ((eLo is not null && eLo is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant))
                        || (eHi is not null && eHi is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant)))
                    {
                        continue;
                    }

                    var tmp = new SemanticExpression.Local(nextLocal++, null, embVt, chain.Evidence);
                    var zero = new SemanticExpression.Constant(0L, new TypeConstraint.Integer(laneBytes * 8, Signedness.Unknown, chain.Evidence), chain.Evidence);
                    if (UnifiedMemoryFacts.ConstructFromLanes(eLo ?? zero, eHi ?? zero, tmp, embVt, context, definitions, lookup, abi, chain.Evidence, laneBytes) is { } builtEmb)
                    {
                        output.AddRange(builtEmb);
                        current = SemanticExpressionRewrite.Statement(current, n => ReferenceEquals(n, chain) ? tmp : n);
                        changed = true;
                        folded++;
                    }
                }

                // 3) 递归处理内嵌 Lambda 体（ConstructedValueTypeInLambdaDropsTheRegisterLanePack）
                var beforeLambda = folded;
                current = SemanticExpressionRewrite.Statement(current, expr =>
                {
                    if (expr is not SemanticExpression.Lambda lam)
                    {
                        return expr;
                    }

                    var lamRetType = lam.Type is TypeConstraint.ManagedValue
                        ? lam.Type
                        : (lam.DelegateType is { Name: var dn, Arguments: [.., var dRes] } && dn.StartsWith("Func`", StringComparison.Ordinal) && lookup.IsValueType(dRes, context) == true
                            ? new TypeConstraint.ManagedValue(dRes, lam.Evidence)
                            : new TypeConstraint.Unknown(lam.Evidence));
                    var nextBody = lam.Body;
                    if (!nextBody.IsDefaultOrEmpty)
                    {
                        var synthetic = new SemanticMethod(method.Method, true, lamRetType, lam.Parameters) { EntryBlockId = 0 };
                        synthetic.AddBlock(new SemanticBlock(0, nextBody));
                        var subRes = FoldRegisterLaneStructReturnsAndEmbeds(synthetic, lookup, abi);
                        if (subRes.Folded > 0)
                        {
                            folded += subRes.Folded;
                            nextBody = subRes.Method.Blocks[0].Statements;
                        }
                    }

                    var nextGraph = lam.Graph;
                    if (nextGraph is not null)
                    {
                        var gRes = FoldRegisterLaneStructReturnsAndEmbeds(nextGraph, lookup, abi);
                        if (gRes.Folded > 0)
                        {
                            folded += gRes.Folded;
                            nextGraph = gRes.Method;
                        }
                    }

                    return ReferenceEquals(nextBody, lam.Body) && ReferenceEquals(nextGraph, lam.Graph)
                        ? lam
                        : lam with { Body = nextBody, Graph = nextGraph };
                }, descendIntoLambdas: false);
                if (folded != beforeLambda)
                {
                    changed = true;
                }

                output.Add(current);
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

    private static bool ExtractRegisterLaneChain(
        SemanticExpression chain,
        TypeConstraint.ManagedValue? fallbackType,
        out TypeConstraint.ManagedValue structType,
        out SemanticExpression? low,
        out SemanticExpression? high,
        out bool isDefaultSeed)
    {
        structType = default!;
        low = null;
        high = null;
        isDefaultSeed = false;

        var cur = chain;
        while (cur is SemanticExpression.RuntimeIntrinsic
            {
                Name: RegisterLanes.Insert,
                Arguments: [var agg, var idxArg, var val]
            })
        {
            if (!SemanticConstants.TryInt64(idxArg, out var lane) || lane is not (0 or 1))
            {
                return false;
            }

            if (lane == 0) low ??= val;
            else high ??= val;
            cur = agg;
        }

        if (cur is SemanticExpression.RuntimeIntrinsic { Name: ("Default" or "Uninitialized") and var seedName, Arguments.Length: 0, Type: TypeConstraint.ManagedValue mv })
        {
            structType = mv;
            isDefaultSeed = seedName == "Default";
            return true;
        }

        if (fallbackType is not null
            && cur is SemanticExpression.RuntimeIntrinsic { Name: ("Default" or "Uninitialized") and var fbSeed, Arguments.Length: 0 })
        {
            structType = fallbackType;
            isDefaultSeed = fbSeed == "Default";
            return true;
        }

        return false;
    }

    private static (SemanticMethod Method, int Folded) FoldPiecewiseValueTypeIdentityCopies(
        SemanticMethod method,
        IInstanceFieldLookup lookup)
    {
        var context = method.Method.DeclaringType;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;

        foreach (var block in method.Blocks)
        {
            // 同块直线模式：`T tmp = default; tmp.f1 = src.f1; ...; tmp.fk = src.fk;` 紧跟读取且无逃逸/重改写 -> 直接替换为 `src`
            var singleDefs = SemanticDefinitions.Collect(method);
            var stmts = block.Statements.ToBuilder();
            var blockChanged = false;

            for (var i = 0; i < stmts.Count; i++)
            {
                if (stmts[i] is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local tmpLoc,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true } defVal
                    })
                {
                    continue;
                }

                var mv = (tmpLoc.Type as TypeConstraint.ManagedValue) ?? (defVal.Type as TypeConstraint.ManagedValue);
                if (mv is null || lookup.ValueTypeInstanceFields(mv.Type, context) is not { Length: > 0 } expectedParts)
                {
                    continue;
                }

                // 确保 tmpLoc 全方法仅在本块出现且未逃逸/未在别块写入
                if (method.Blocks.Any(b => b.Id != block.Id && b.Statements.SelectMany(SemanticExpressionWalk.All).Any(n => n is SemanticExpression.Local l && l.Id == tmpLoc.Id)))
                {
                    continue;
                }

                var fieldWrites = new List<(int StmtIndex, string FieldName, SemanticExpression SourceReceiver)>();
                var cursor = i + 1;
                while (cursor < stmts.Count && fieldWrites.Count < expectedParts.Length)
                {
                    if (stmts[cursor] is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local rLoc, Key.Name: var fName },
                            Value: var rawVal
                        }
                        && rLoc.Id == tmpLoc.Id)
                    {
                        var derefVal = rawVal is SemanticExpression.Local vl && singleDefs.TryGetValue(vl.Id, out var vd) ? vd : rawVal;
                        if (derefVal is SemanticExpression.Field { IsStatic: false, Receiver: { } srcRecv, Key.Name: var srcName }
                            && string.Equals(fName, srcName, StringComparison.Ordinal)
                            && !EvaluationEffects.AnyObservable(srcRecv))
                        {
                            fieldWrites.Add((cursor, fName, srcRecv));
                            cursor++;
                            continue;
                        }
                    }

                    break;
                }

                if (fieldWrites.Count != expectedParts.Length)
                {
                    continue;
                }

                var firstSrc = fieldWrites[0].SourceReceiver;
                if (firstSrc.Type is not TypeConstraint.ManagedValue { Type: var srcKey }
                    || !TypeKey.SameDefinition(srcKey, mv.Type)
                    || fieldWrites.Skip(1).Any(fw => !SemanticDefinitions.StructurallyEqual(fw.SourceReceiver, firstSrc)))
                {
                    continue;
                }

                var writtenNames = fieldWrites.Select(fw => fw.FieldName).ToHashSet(StringComparer.Ordinal);
                if (!expectedParts.All(p => writtenNames.Contains(p.Key.Name)))
                {
                    continue;
                }

                // 确认后续本块内 tmpLoc 无其它写入或取址，且 firstSrc 未被改写
                var valid = true;
                for (var rem = cursor; rem < stmts.Count; rem++)
                {
                    var rs = stmts[rem];
                    if (rs is SemanticStatement.Assign { Target: SemanticExpression.Local tl } && tl.Id == tmpLoc.Id)
                    {
                        valid = false;
                        break;
                    }

                    if (rs is SemanticStatement.Assign { Target: SemanticExpression.Field { Receiver: SemanticExpression.Local fl } } && fl.Id == tmpLoc.Id)
                    {
                        valid = false;
                        break;
                    }

                    if (SemanticExpressionWalk.All(rs).Any(n => n is SemanticExpression.AddressOf { Target: SemanticExpression.Local al } && al.Id == tmpLoc.Id))
                    {
                        valid = false;
                        break;
                    }

                    var wr = SemanticVariableWrites.Of(rs);
                    if (SemanticExpressionWalk.All(firstSrc).Any(n =>
                        (n is SemanticExpression.Local sl && wr.Locals.Contains(sl.Id))
                        || (n is SemanticExpression.Parameter sp && wr.Parameters.Contains(sp.Index))))
                    {
                        valid = false;
                        break;
                    }
                }

                if (!valid)
                {
                    continue;
                }

                for (var rem = cursor; rem < stmts.Count; rem++)
                {
                    stmts[rem] = SemanticExpressionRewrite.Statement(
                        stmts[rem],
                        expr => expr is SemanticExpression.Local l && l.Id == tmpLoc.Id ? firstSrc : expr);
                }

                for (var del = cursor - 1; del >= i; del--)
                {
                    stmts.RemoveAt(del);
                }

                blockChanged = true;
                folded++;
                i--;
            }

            if (blockChanged)
            {
                rewritten[block.Id] = block with { Statements = stmts.ToImmutable() };
            }
        }

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static int NextAvailableLocalId(SemanticMethod method)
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

    private static SemanticMethod PackZeroBaseInsertedFloatLanes(
        SemanticMethod method,
        IInstanceFieldLookup? lookup)
    {
        if (lookup is null)
        {
            return method;
        }

        var singleDefs = SemanticDefinitions.Collect(method);
        var context = method.Method.DeclaringType;
        var changedAny = false;

        static bool TryExtractInsertedFloatLanes(
            SemanticExpression expr,
            IReadOnlyDictionary<int, SemanticExpression> defs,
            Dictionary<int, SemanticExpression> lanes,
            out float baseSplat,
            int depth = 0)
        {
            baseSplat = 0f;
            if (depth > 8)
            {
                return false;
            }

            if (expr is SemanticExpression.Local loc && defs.TryGetValue(loc.Id, out var d))
            {
                return TryExtractInsertedFloatLanes(d, defs, lanes, out baseSplat, depth + 1);
            }

            if (UnifiedMemoryFacts.IsZeroOrDefaultExpression(expr)
                || expr is SemanticExpression.Constant { Value: 0f or 0.0 or 0 or 0L or 0U or 0UL })
            {
                baseSplat = 0f;
                return true;
            }

            if (expr is SemanticExpression.Constant { Value: float fConst })
            {
                baseSplat = fConst;
                return true;
            }

            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "insert.compound_part",
                    Arguments: [var vecBase, var laneArg, var laneVal]
                }
                && SemanticConstants.TryInt64(laneArg, out var k)
                && k is >= 0 and < 4
                && laneVal.Type is TypeConstraint.Float { Width: 32 }
                && !EvaluationEffects.AnyObservable(laneVal))
            {
                if (!TryExtractInsertedFloatLanes(vecBase, defs, lanes, out baseSplat, depth + 1))
                {
                    return false;
                }

                lanes[(int)k] = laneVal;
                return true;
            }

            return false;
        }

        var outBlocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var blk in method.Blocks)
        {
            var blkChanged = false;
            var stmts = blk.Statements.Select(st =>
            {
                if (st is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.compound",
                        Arguments: [var scVal, var scBase, var scOff]
                    } scStore
                    && scBase.Type is TypeConstraint.ManagedReference { Type: { } scOwner }
                    && SemanticConstants.TryInt64(scOff, out var scDisp)
                    && lookup.FindInstanceField(scOwner, scDisp, context) is { Type: TypeConstraint.ManagedValue { Type: var scFldVt } scFldType } scFldBinding
                    && lookup.UnboxedInstanceSize(scFldVt, context) is (8 or 12 or 16) and var scSize
                    && (scStore.AccessWidth <= 0 || scStore.AccessWidth == scSize))
                {
                    var scLanes = scSize / 4;
                    var scFields = BitSliceAlgebra.ResolveValueTypeFieldSpans(scFldVt, lookup, context, 8);
                    var scMap = new Dictionary<int, SemanticExpression>();
                    if (scFields.Length == scLanes
                        && scFields.All(f => f.ByteWidth == 4 && f.Type is TypeConstraint.Float { Width: 32 })
                        && TryExtractInsertedFloatLanes(scVal, singleDefs, scMap, out var scSplat)
                        && scMap.Count > 0
                        && scMap.Keys.All(idx => idx < scLanes))
                    {
                        var sf32 = new TypeConstraint.Float(32, scStore.Evidence);
                        var sArgs = ImmutableArray.CreateBuilder<SemanticExpression>(scLanes);
                        var sParams = ImmutableArray.CreateBuilder<TypeConstraint>(scLanes);
                        for (var si = 0; si < scLanes; si++)
                        {
                            sArgs.Add(scMap.TryGetValue(si, out var slv)
                                ? slv
                                : new SemanticExpression.Constant(scSplat, sf32, scStore.Evidence));
                            sParams.Add(sf32);
                        }

                        var builtStruct = new SemanticExpression.NewObject(
                            scFldVt,
                            sArgs.ToImmutable(),
                            scFldType,
                            scStore.Evidence,
                            sParams.ToImmutable());
                        var fieldTarget = new SemanticExpression.Field(
                            scFldBinding.Key,
                            scBase,
                            IsStatic: false,
                            scFldType,
                            scStore.Evidence);
                        blkChanged = true;
                        return (SemanticStatement)new SemanticStatement.Assign(fieldTarget, builtStruct, scStore.Evidence);
                    }
                }

                var next = SemanticExpressionRewrite.Statement(st, expr =>
                {
                    // `coerce<Vector3>(intFloatBits)`（如 `-8388608` = `0xFF800000` = `float.NegativeInfinity`）还原为首通道构造
                    if (expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "coerce",
                            Arguments: [var coerceArg],
                            Type: TypeConstraint.ManagedValue { Type: var cVtKey } cTargetVt
                        }
                        && SemanticConstants.TryInt64(coerceArg, out var cIntBits)
                        && cIntBits is >= int.MinValue and <= uint.MaxValue)
                    {
                        var cSize = lookup.UnboxedInstanceSize(cVtKey, context);
                        if (cSize is 8 or 12 or 16)
                        {
                            var cLanes = cSize.Value / 4;
                            var cFields = BitSliceAlgebra.ResolveValueTypeFieldSpans(cVtKey, lookup, context, 8);
                            if (cFields.Length == cLanes && cFields.All(f => f.ByteWidth == 4 && f.Type is TypeConstraint.Float { Width: 32 }))
                            {
                                var cf32 = new TypeConstraint.Float(32, expr.Evidence);
                                var lane0 = BitConverter.Int32BitsToSingle(unchecked((int)cIntBits));
                                var cArgs = ImmutableArray.CreateBuilder<SemanticExpression>(cLanes);
                                var cParams = ImmutableArray.CreateBuilder<TypeConstraint>(cLanes);
                                cArgs.Add(new SemanticExpression.Constant(lane0, cf32, expr.Evidence));
                                cParams.Add(cf32);
                                for (var ci = 1; ci < cLanes; ci++)
                                {
                                    cArgs.Add(new SemanticExpression.Constant(0f, cf32, expr.Evidence));
                                    cParams.Add(cf32);
                                }

                                return new SemanticExpression.NewObject(cVtKey, cArgs.ToImmutable(), cTargetVt, expr.Evidence, cParams.ToImmutable());
                            }
                        }
                    }

                    if (expr is not SemanticExpression.Unary
                        {
                            Operator: "cast" or "bit_cast" or "from_pointer",
                            Type: TypeConstraint.ManagedValue { Type: var vtKey } targetVt,
                            Operand: var inner
                        })
                    {
                        return expr;
                    }

                    while (inner is SemanticExpression.Unary { Operator: "cast" or "bit_cast" or "to_pointer" or "from_pointer", Operand: var sub })
                    {
                        inner = sub;
                    }

                    var size = lookup.UnboxedInstanceSize(vtKey, context);
                    if (size is not (8 or 12 or 16))
                    {
                        return expr;
                    }

                    var laneCount = size.Value / 4;
                    var fields = BitSliceAlgebra.ResolveValueTypeFieldSpans(vtKey, lookup, context, 8);
                    if (fields.Length != laneCount
                        || !fields.All(f => f.ByteWidth == 4 && f.Type is TypeConstraint.Float { Width: 32 }))
                    {
                        return expr;
                    }

                    var laneMap = new Dictionary<int, SemanticExpression>();
                    if (!TryExtractInsertedFloatLanes(inner, singleDefs, laneMap, out var splatDefault) || laneMap.Count == 0)
                    {
                        return expr;
                    }

                    if (laneMap.Keys.Any(idx => idx >= laneCount))
                    {
                        return expr;
                    }

                    var f32 = new TypeConstraint.Float(32, expr.Evidence);
                    var args = ImmutableArray.CreateBuilder<SemanticExpression>(laneCount);
                    var paramTypes = ImmutableArray.CreateBuilder<TypeConstraint>(laneCount);
                    for (var i = 0; i < laneCount; i++)
                    {
                        args.Add(laneMap.TryGetValue(i, out var lv)
                            ? lv
                            : new SemanticExpression.Constant(splatDefault, f32, expr.Evidence));
                        paramTypes.Add(f32);
                    }

                    return new SemanticExpression.NewObject(
                        vtKey,
                        args.ToImmutable(),
                        targetVt,
                        expr.Evidence,
                        paramTypes.ToImmutable());
                });

                if (!ReferenceEquals(next, st))
                {
                    blkChanged = true;
                }

                return next;
            }).ToImmutableArray();

            if (blkChanged)
            {
                changedAny = true;
                outBlocks.Add(blk with { Statements = stmts });
            }
            else
            {
                outBlocks.Add(blk);
            }
        }

        return changedAny ? SemanticReachability.WithBlocks(method, outBlocks) : method;
    }

    private static (SemanticMethod Method, int Folded) NarrowPackedFloatMemoryLoadLanes(
        SemanticMethod method,
        IInstanceFieldLookup? fields,
        IAbiLayoutClassifier? abi)
    {
        var pointerSize = abi?.PointerSize ?? TargetAbiDescriptor.For(method.Abi).PointerSize;
        var singleDefs = SemanticDefinitions.Collect(method);
        var stability = new SemanticValueStability(method);
        var f64LoadLocals = new Dictionary<int, (int BlockId, int StmtIdx, SemanticExpression.RuntimeIntrinsic Load)>();
        var nonLaneUsedLocals = new HashSet<int>();

        foreach (var blk in method.Blocks)
        {
            for (var i = 0; i < blk.Statements.Length; i++)
            {
                var st = blk.Statements[i];
                if (st is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local tgt,
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown",
                            Type: TypeConstraint.Float { Width: 64 },
                            Arguments.Length: 1 or 2
                        } f64Load
                    }
                    && singleDefs.ContainsKey(tgt.Id)
                    && !FrameByteIntervals.IsVolatileOrAcquireLoad(f64Load))
                {
                    f64LoadLocals[tgt.Id] = (blk.Id, i, f64Load);
                    continue;
                }

                foreach (var root in SemanticExpressionWalk.Roots(st))
                {
                    MarkNonLaneUses(root, insideLaneFirstArg: false, nonLaneUsedLocals);
                }
            }
        }

        static void MarkNonLaneUses(SemanticExpression expr, bool insideLaneFirstArg, HashSet<int> disq)
        {
            if (expr is SemanticExpression.Local loc)
            {
                if (!insideLaneFirstArg)
                {
                    disq.Add(loc.Id);
                }

                return;
            }

            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [var first, .. var rest]
                })
            {
                MarkNonLaneUses(first, insideLaneFirstArg: true, disq);
                foreach (var r in rest)
                {
                    MarkNonLaneUses(r, insideLaneFirstArg: false, disq);
                }

                return;
            }

            switch (expr)
            {
                case SemanticExpression.Unary u:
                    MarkNonLaneUses(u.Operand, false, disq);
                    break;
                case SemanticExpression.Binary b:
                    MarkNonLaneUses(b.Left, false, disq);
                    MarkNonLaneUses(b.Right, false, disq);
                    break;
                case SemanticExpression.Call c:
                    if (c.Receiver is not null) MarkNonLaneUses(c.Receiver, false, disq);
                    foreach (var a in c.Arguments) MarkNonLaneUses(a, false, disq);
                    if (c.StructureReturn is not null) MarkNonLaneUses(c.StructureReturn, false, disq);
                    if (c.HiddenMethodInfo is not null) MarkNonLaneUses(c.HiddenMethodInfo, false, disq);
                    break;
                case SemanticExpression.NewObject n:
                    foreach (var a in n.Arguments) MarkNonLaneUses(a, false, disq);
                    break;
                case SemanticExpression.ArrayElement ae:
                    MarkNonLaneUses(ae.Array, false, disq);
                    MarkNonLaneUses(ae.Index, false, disq);
                    if (ae.Second is not null) MarkNonLaneUses(ae.Second, false, disq);
                    if (!ae.ExtraIndices.IsDefaultOrEmpty) foreach (var ex in ae.ExtraIndices) MarkNonLaneUses(ex, false, disq);
                    break;
                case SemanticExpression.Field { Receiver: { } fr }:
                    MarkNonLaneUses(fr, false, disq);
                    break;
                case SemanticExpression.RuntimeIntrinsic ri:
                    foreach (var a in ri.Arguments) MarkNonLaneUses(a, false, disq);
                    if (ri.StructureReturn is not null) MarkNonLaneUses(ri.StructureReturn, false, disq);
                    break;
                case SemanticExpression.AddressOf ao:
                    MarkNonLaneUses(ao.Target, false, disq);
                    break;
                case SemanticExpression.Dereference df:
                    MarkNonLaneUses(df.Pointer, false, disq);
                    break;
            }
        }

        _ = fields;
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var blk in method.Blocks)
        {
            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
            var changed = false;

            for (var idx = 0; idx < blk.Statements.Length; idx++)
            {
                var st = blk.Statements[idx];
                var before = folded;
                var curIdx = idx;

                var next = SemanticExpressionRewrite.Statement(st, expr =>
                {
                    if (expr is not SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part",
                            Type: TypeConstraint.Float { Width: 32 },
                            Arguments: [var partSrc, var laneArg, ..]
                        } partIntr
                        || !SemanticConstants.TryInt64(laneArg, out var laneIdx)
                        || laneIdx is not (0 or 1))
                    {
                        return expr;
                    }

                    SemanticExpression.RuntimeIntrinsic? srcLoad = null;
                    if (partSrc is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown",
                            Type: TypeConstraint.Float { Width: 64 },
                            Arguments.Length: 1 or 2
                        } inlineLoad
                        && !FrameByteIntervals.IsVolatileOrAcquireLoad(inlineLoad))
                    {
                        srcLoad = inlineLoad;
                    }
                    else if (partSrc is SemanticExpression.Local tokLoc
                        && f64LoadLocals.TryGetValue(tokLoc.Id, out var info)
                        && !nonLaneUsedLocals.Contains(tokLoc.Id)
                        && stability.IsStableAt(tokLoc.Id, info.Load, blk.Id, curIdx))
                    {
                        srcLoad = info.Load;
                    }

                    if (srcLoad is null)
                    {
                        return expr;
                    }

                    long baseOff = 0;
                    if (srcLoad.Arguments.Length == 2
                        && !SymbolicAddressLattice.TryEvaluateConstantInt64(srcLoad.Arguments[1], singleDefs, out baseOff))
                    {
                        return expr;
                    }

                    var i64 = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, partIntr.Evidence);
                    folded++;
                    return new SemanticExpression.RuntimeIntrinsic(
                        "load.unknown",
                        [srcLoad.Arguments[0], new SemanticExpression.Constant(baseOff + laneIdx * 4L, i64, partIntr.Evidence)],
                        partIntr.Type,
                        partIntr.Evidence)
                    {
                        AccessWidth = 4
                    };
                });

                if (folded != before || !ReferenceEquals(next, st))
                {
                    changed = true;
                }

                stmts.Add(next);
            }

            if (changed)
            {
                rewritten[blk.Id] = blk with { Statements = stmts.ToImmutable() };
            }
        }

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), folded);
    }
}
