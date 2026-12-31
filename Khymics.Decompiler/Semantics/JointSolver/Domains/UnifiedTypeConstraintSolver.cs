using System.Collections.Generic;
using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Analyst;
using Khymics.Decompiler.Semantics.Fgs;
using Khymics.Decompiler.Structuring;
using static Khymics.Decompiler.Semantics.SemanticMethodWalk;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>
/// Domain 3: Unified Bidirectional Flow-Sensitive Hindley–Milner + Subtyping Type Constraint Solver,
/// Opaque/Ciphertext <c>SymbolicMetadataSlot</c> Reverse Unifier, Closed-Form RGCTX/LazyRGCTX &amp; TypeHandle Reducer,
/// and Shared Generic Field/Return Protocol Solver.
/// </summary>
public static partial class UnifiedTypeConstraintSolver
{
    public static (SemanticMethod Method, int Folded) SolveLocalTypes(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        bool useCatchFact = true)
    {
        ArgumentNullException.ThrowIfNull(method);
        var totalFolded = 0;
        if (useCatchFact)
        {
            var caught = CaughtExceptionSolver.Apply(method);
            if (caught.Folded > 0)
            {
                method = caught.Method;
                totalFolded += caught.Folded;
            }
        }

        var solved = LocalHmSolver.Apply(method, lookup, useCatchFact);
        if (solved.Folded > 0)
        {
            method = solved.Method;
            totalFolded += solved.Folded;
        }

        if (lookup is not null)
        {
            var enumsUnified = EnumPlaceholderSolver.Apply(method, lookup);
            if (!ReferenceEquals(enumsUnified, method))
            {
                method = enumsUnified;
                totalFolded++;
            }
        }

        var constCompound = ValueContextConstantSolver.FoldConstantCompoundParts(method, lookup);
        if (constCompound.Folded > 0)
        {
            method = constCompound.Method;
            totalFolded += constCompound.Folded;
        }

        return (method, totalFolded);
    }

    /// <summary>
    /// Polymorphic live-range web retyping after web splitting (<c>ControlFlowStructurer.SplitWebs</c> &amp; late convergence).
    /// Computes <c>CommonSupertype</c> defaulting strictly to CoreLib <c>System.Object</c> via <see cref="SemanticLayoutHelper.CoreLibAssembly"/>.
    /// </summary>
    public static (SemanticMethod Method, int Folded) RetypeWebs(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null,
        IAbiLayoutClassifier? abi = null)
    {
        var (retyped, folded) = WebRetypingSolver.Apply(method, lookup, abi);
        var synced = SynchronizeByRefDirections(retyped, lookup);
        if (!ReferenceEquals(synced, retyped))
        {
            folded++;
        }

        var enumBoxes = BoxingFacts.FoldBoxedEnumNewObjects(synced, lookup);
        if (enumBoxes.Folded > 0)
        {
            synced = enumBoxes.Method;
            folded += enumBoxes.Folded;
        }

        var constCompound = ValueContextConstantSolver.FoldConstantCompoundParts(synced, lookup);
        if (constCompound.Folded > 0)
        {
            synced = constCompound.Method;
            folded += constCompound.Folded;
        }

        return (synced, folded);
    }

    public static SemanticMethod SynchronizeByRefDirections(
        SemanticMethod method,
        IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is not IMethodReturnTypeLookup signatures)
        {
            return method;
        }

        return SemanticExpressionMap.Map(method, expr =>
        {
            if (expr is not SemanticExpression.Call
                {
                    Method: { } callee,
                    ParameterTypes.IsDefaultOrEmpty: false
                } call)
            {
                return expr;
            }

            var hasAnyByRef = false;
            for (var pIdx = 0; pIdx < call.ParameterTypes.Length; pIdx++)
            {
                if (call.ParameterTypes[pIdx] is TypeConstraint.ManagedByRef)
                {
                    hasAnyByRef = true;
                    break;
                }
            }

            if (!hasAnyByRef)
            {
                return expr;
            }

            var declared = signatures.MethodParameterTypes(callee)
                ?? signatures.MethodParameterTypesInScope(callee)
                ?? (call.UsageInstance is { } spec
                    ? signatures.MethodParameterTypesInScope(spec) ?? signatures.MethodParameterTypes(spec)
                    : null);
            if (declared is not { } declParams || declParams.Length != call.ParameterTypes.Length)
            {
                return expr;
            }

            ImmutableArray<TypeConstraint>.Builder? updated = null;
            for (var i = 0; i < declParams.Length; i++)
            {
                if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef currentByRef
                    && declParams[i] is TypeConstraint.ManagedByRef { Direction: var declDir }
                    && currentByRef.Direction != declDir)
                {
                    updated ??= call.ParameterTypes.ToBuilder();
                    updated[i] = currentByRef with { Direction = declDir };
                }
            }

            return updated is null ? expr : call with { ParameterTypes = updated.ToImmutable() };
        });
    }

    public static SemanticMethod RetypeSplitWebs(
        SemanticMethod before,
        SemanticMethod after,
        IInstanceFieldLookup? lookup = null) =>
        SplitWebNarrowingSolver.Apply(before, after, lookup);

    public static SemanticMethod StaleByRefLocals(SemanticMethod method) =>
        WebRetypingSolver.StaleByRefLocals(method);

    public static (SemanticMethod Method, int Retyped) RetypeConstantReferences(SemanticMethod method) =>
        ConstantReferenceSolver.Apply(method);

    public static SemanticMethod SolveReachingCallReturns(SemanticMethod method, IInstanceFieldLookup? lookup) =>
        ReachingCallReturnSolver.Apply(method, lookup);

    public static (SemanticMethod Method, int Folded) TypeValueContextConstants(
        SemanticMethod method,
        IInstanceFieldLookup? fields,
        IAbiLayoutClassifier? abi = null) =>
        ValueContextConstantSolver.Apply(method, fields, abi);

    public static SemanticMethod FoldReceiverDowncasts(
        SemanticMethod method,
        IInstanceFieldLookup? lookup) =>
        ReceiverDowncastSolver.Apply(method, lookup);

    public static (SemanticMethod Method, int Folded) UnifySymbolicMetadataSlots(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        INamedMethodResolver? namedResolver = null,
        IDelegateSignatureLookup? delegateSignatures = null) =>
        SymbolicMetadataSlotSolver.Apply(method, lookup, namedResolver, delegateSignatures);

    public static (SemanticMethod Method, int Folded) SolveRgctxSlots(
        SemanticMethod method,
        IStaticFieldLookup? lookup) =>
        RgctxSolver.Apply(method, lookup);

    internal static SemanticExpression.RuntimeIntrinsic? TypeSlot(
        SemanticExpression expression,
        MethodKey method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup lookup) =>
        RgctxSolver.TypeSlot(expression, method, definitions, lookup);

    public static (SemanticMethod Method, int Folded) SolveTypeHandles(SemanticMethod method) =>
        TypeHandleSolver.Apply(method);

    public static (SemanticMethod Method, int Folded) SolveGenericTypeofCalls(
        SemanticMethod method,
        INamedMethodResolver? resolver) =>
        GenericTypeofCallSolver.Apply(method, resolver);

    public static (SemanticMethod Method, int Folded) FoldInlineTypeHierarchyCasts(
        SemanticMethod method,
        IStaticFieldLookup? layout) =>
        InlineCastclassSolver.Apply(method, layout);

    public static (SemanticMethod Method, int Folded) SolveSharedGenericFields(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        IAbiLayoutClassifier? abi = null) =>
        SharedGenericFieldSolver.Apply(method, lookup, abi);

    internal static Func<SemanticExpression, SemanticExpression.Field?> JoinedFieldAddress(
        SemanticMethod method,
        IInstanceFieldLookup fields,
        IStaticFieldLookup layout,
        int pointerBytes) =>
        SharedGenericFieldSolver.JoinedFieldAddress(method, fields, layout, pointerBytes);

    public static (SemanticMethod Method, int Folded) SolveSharedGenericReturns(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null) =>
        JointSharedGenericsSolver.SolveSharedReturns(method, lookup);

    public static (SemanticMethod Method, int Folded) SolveBoxedInstanceCalls(SemanticMethod method) =>
        BoxingFacts.SolveBoxedInstanceCalls(method);

    public static (SemanticMethod Method, int Folded) SolveValueBoxes(
        SemanticMethod method,
        IStaticFieldLookup? layout,
        JumpTableRegistry? jumpTables = null) =>
        BoxingFacts.SolveValueBoxes(method, layout, jumpTables);

    private static SemanticMethod ReplaceMethodBlocks(SemanticMethod method, IEnumerable<SemanticBlock> blocks)
    {
        var updated = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in blocks)
        {
            updated.AddBlock(block);
        }
        updated.CopyMetadataFrom(method, copyDiagnostics: true);
        return updated;
    }

    
    private static class SymbolicMetadataSlotSolver
    {
        private enum SlotFormKind : byte
        {
            SymbolicAddress,
            TwoLevelGot,
            OneLevelPage,
            NamedCandidate
        }

        private readonly record struct SlotId(SlotFormKind Kind, ulong Base, long Offset, string? Name = null);

        public static (SemanticMethod Method, int Folded) Apply(
            SemanticMethod method,
            IInstanceFieldLookup? lookup,
            INamedMethodResolver? namedResolver,
            IDelegateSignatureLookup? delegateSignatures)
        {
            ArgumentNullException.ThrowIfNull(method);
            _ = namedResolver;
            var definitions = SemanticDefinitions.CollectSeeingThroughCopies(method);
            var allDefs = CollectAllLocalDefinitions(method);
            var staticLookup = lookup as IStaticFieldLookup;
            var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup);
            var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, lookup);

            var localSlots = new Dictionary<int, SlotId>();
            var exprSlots = new Dictionary<SemanticExpression, SlotId>(ReferenceEqualityComparer.Instance);
            IndexSymbolicSlots(method, definitions, allDefs, staticLookup, localSlots, exprSlots);
            if (localSlots.Count == 0 && exprSlots.Count == 0)
            {
                return (method, 0);
            }

            var constraints = new Dictionary<SlotId, TypeKey>();
            var conflicted = new HashSet<SlotId>();

            void Constrain(SlotId slot, TypeKey candidate)
            {
                candidate = PrintedGenericTypeKeys.Normalize(candidate);
                if (string.IsNullOrEmpty(candidate.Name)
                    || FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(candidate, out _)
                    || (candidate.Namespace == "System" && candidate.Name is "Object" or "Void" or "ValueType" or "Enum" or "Delegate" or "MulticastDelegate")
                    || conflicted.Contains(slot))
                {
                    return;
                }

                if (!constraints.TryGetValue(slot, out var existing))
                {
                    constraints[slot] = candidate;
                    return;
                }

                if (TypeKey.SameDefinition(existing, candidate) && existing.Arguments.Length == candidate.Arguments.Length)
                {
                    if (string.IsNullOrEmpty(existing.Assembly) && !string.IsNullOrEmpty(candidate.Assembly))
                    {
                        constraints[slot] = candidate;
                    }
                    return;
                }

                constraints.Remove(slot);
                conflicted.Add(slot);
            }

            bool TryGetSlot(SemanticExpression expr, out SlotId slot)
            {
                if (exprSlots.TryGetValue(expr, out slot))
                {
                    return true;
                }

                var cur = expr;
                for (var depth = 0; depth < 6; depth++)
                {
                    if (exprSlots.TryGetValue(cur, out slot))
                    {
                        return true;
                    }

                    if (cur is SemanticExpression.Local loc)
                    {
                        if (localSlots.TryGetValue(loc.Id, out slot))
                        {
                            return true;
                        }

                        if (definitions.TryGetValue(loc.Id, out var def))
                        {
                            cur = def;
                            continue;
                        }

                        break;
                    }

                    if (RuntimeTypeHandleFacts.InitializedClass(cur) is { } initKlass)
                    {
                        cur = initKlass;
                        continue;
                    }

                    if (cur is SemanticExpression.Unary { Operator: "cast" or "copy", Operand: var inner })
                    {
                        cur = inner;
                        continue;
                    }

                    break;
                }

                slot = default;
                return false;
            }

            // Track allocated locals: localId -> (SlotId, IsArray, LengthExpr?)
            var objectAllocLocals = new Dictionary<int, SlotId>();
            var arrayAllocLocals = new Dictionary<int, SlotId>();
            var castResultLocals = new Dictionary<int, SlotId>();
            var staticFieldBases = new Dictionary<int, SlotId>();

            foreach (var block in method.Blocks)
            {
                foreach (var stmt in block.Statements)
                {
                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs })
                    {
                        if (TryMatchObjectNew(rhs, TryGetSlot, out var objSlot))
                        {
                            objectAllocLocals[target.Id] = objSlot;
                        }
                        else if (rhs is SemanticExpression.Local srcObj && objectAllocLocals.TryGetValue(srcObj.Id, out var copiedObjSlot))
                        {
                            objectAllocLocals[target.Id] = copiedObjSlot;
                        }

                        if (TryMatchArrayNew(rhs, definitions, TryGetSlot, out var arrSlot))
                        {
                            arrayAllocLocals[target.Id] = arrSlot;
                            if (TryConcreteArrayType(target.Type, out var targetArrKey))
                            {
                                Constrain(arrSlot, targetArrKey);
                            }
                        }
                        else if (rhs is SemanticExpression.Local srcArr && arrayAllocLocals.TryGetValue(srcArr.Id, out var copiedArrSlot))
                        {
                            arrayAllocLocals[target.Id] = copiedArrSlot;
                            if (TryConcreteArrayType(target.Type, out var copiedArrKey))
                            {
                                Constrain(copiedArrSlot, copiedArrKey);
                            }
                        }

                        if (TryMatchIsInstOrCast(rhs, TryGetSlot, out var castSlot))
                        {
                            castResultLocals[target.Id] = castSlot;
                            if (TryConcreteNonObjectRef(target.Type, out var targetRefKey))
                            {
                                Constrain(castSlot, targetRefKey);
                            }
                        }
                        else if (rhs is SemanticExpression.Local srcCast && castResultLocals.TryGetValue(srcCast.Id, out var copiedCastSlot))
                        {
                            castResultLocals[target.Id] = copiedCastSlot;
                        }

                        if (staticLookup?.StaticFieldsDisplacement is { } sfDisp
                            && sfDisp > 0
                            && TryMatchStaticFieldsLoad(rhs, sfDisp, TryGetSlot, out var sfSlot))
                        {
                            staticFieldBases[target.Id] = sfSlot;
                        }
                        else if (rhs is SemanticExpression.Local srcSf && staticFieldBases.TryGetValue(srcSf.Id, out var copiedSfSlot))
                        {
                            staticFieldBases[target.Id] = copiedSfSlot;
                        }
                    }
                }
            }

            // Collect sinks across all statements:
            var staticObservations = new Dictionary<SlotId, List<(long Offset, int Width, TypeConstraint ObservedType)>>();
            var delegateCtorLocals = new HashSet<int>();
            var localSinkTypes = CollectLocalSinkTypes(method, lookup);

            foreach (var block in method.Blocks)
            {
                foreach (var stmt in block.Statements)
                {
                    // Check direct array/object allocation assigned to Field or Return:
                    if (stmt is SemanticStatement.Assign { Target: var sinkTarget, Value: var sinkValue })
                    {
                        if (TryMatchArrayNew(sinkValue, definitions, TryGetSlot, out var directArrSlot)
                            && TryConcreteArrayType(sinkTarget.Type, out var directArrKey))
                        {
                            Constrain(directArrSlot, directArrKey);
                        }
                        else if (sinkValue is SemanticExpression.Local arrLoc
                            && arrayAllocLocals.TryGetValue(arrLoc.Id, out var locArrSlot)
                            && TryConcreteArrayType(sinkTarget.Type, out var sinkArrKey))
                        {
                            Constrain(locArrSlot, sinkArrKey);
                        }

                        if (sinkValue is SemanticExpression.Local objLoc
                            && objectAllocLocals.TryGetValue(objLoc.Id, out var locObjSlot)
                            && TryConcreteDelegateType(sinkTarget.Type, lookup, delegateSignatures, method.Method.DeclaringType, out var sinkDelType))
                        {
                            Constrain(locObjSlot, sinkDelType);
                        }
                    }
                    else if (stmt is SemanticStatement.Return { Value: { } retVal })
                    {
                        if (TryMatchArrayNew(retVal, definitions, TryGetSlot, out var retArrSlot)
                            && TryConcreteArrayType(method.ReturnType, out var retArrKey))
                        {
                            Constrain(retArrSlot, retArrKey);
                        }
                        else if (retVal is SemanticExpression.Local retArrLoc
                            && arrayAllocLocals.TryGetValue(retArrLoc.Id, out var retLocArrSlot)
                            && TryConcreteArrayType(method.ReturnType, out var retLocArrKey))
                        {
                            Constrain(retLocArrSlot, retLocArrKey);
                        }

                        if (retVal is SemanticExpression.Local retObjLoc
                            && objectAllocLocals.TryGetValue(retObjLoc.Id, out var retObjSlot)
                            && TryConcreteDelegateType(method.ReturnType, lookup, delegateSignatures, method.Method.DeclaringType, out var retDelType))
                        {
                            Constrain(retObjSlot, retDelType);
                        }

                        if (retVal is SemanticExpression.Local retCastLoc
                            && castResultLocals.TryGetValue(retCastLoc.Id, out var retCastSlot)
                            && TryConcreteNonObjectRef(method.ReturnType, out var retCastKey))
                        {
                            Constrain(retCastSlot, retCastKey);
                        }
                    }
                    else if (stmt is SemanticStatement.StoreIntrinsic store)
                    {
                        // StaticFields store or Array element store!
                        if (staticLookup?.StaticFieldsDisplacement is { } sfDisp && sfDisp > 0
                            && TryExtractStoreBaseAndOffset(store, definitions, out var storeBase, out var storeOff, out var storeVal, out var storeWidth))
                        {
                            if ((storeBase is SemanticExpression.Local sfLoc && staticFieldBases.TryGetValue(sfLoc.Id, out var stSfSlot))
                                || TryMatchStaticFieldsLoad(storeBase, sfDisp, TryGetSlot, out stSfSlot))
                            {
                                if (!staticObservations.TryGetValue(stSfSlot, out var obs))
                                {
                                    staticObservations[stSfSlot] = obs = [];
                                }
                                obs.Add((storeOff, storeWidth, storeVal.Type));
                            }
                            else if (storeBase is SemanticExpression.Local arrBaseLoc
                                && arrayAllocLocals.TryGetValue(arrBaseLoc.Id, out var elemArrSlot))
                            {
                                var header = 4L * pointerSize;
                                if (storeOff >= header
                                    && TryInferArrayTypeFromElement(storeVal.Type, coreLib, out var inferredArrKey))
                                {
                                    Constrain(elemArrSlot, inferredArrKey);
                                }
                            }
                        }
                    }

                    foreach (var expr in SemanticExpressionWalk.All(stmt))
                    {
                        switch (expr)
                        {
                            case SemanticExpression.Call call:
                            {
                                // 1. ObjectNew(μ) + .ctor(obj, ...)
                                if (call.Receiver is SemanticExpression.Local ctorRecv
                                    && objectAllocLocals.TryGetValue(ctorRecv.Id, out var ctorObjSlot))
                                {
                                    var ctorName = call.Method?.Name ?? call.DisplayName;
                                    if (ctorName == ".ctor" || ctorName.EndsWith("::.ctor", StringComparison.Ordinal) || ctorName.EndsWith("..ctor", StringComparison.Ordinal))
                                    {
                                        if (call.Method is { DeclaringType: var ctorOwner }
                                            && !FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(ctorOwner, out _)
                                            && !(ctorOwner.Namespace == "System" && ctorOwner.Name is "Object" or "Delegate" or "MulticastDelegate"))
                                        {
                                            Constrain(ctorObjSlot, ctorOwner);
                                        }
                                        else if (call.Arguments.Length == 2)
                                        {
                                            delegateCtorLocals.Add(ctorRecv.Id);
                                            if (localSinkTypes.TryGetValue(ctorRecv.Id, out var sinkType)
                                                && TryConcreteDelegateType(sinkType, lookup, delegateSignatures, method.Method.DeclaringType, out var delKey))
                                            {
                                                Constrain(ctorObjSlot, delKey);
                                            }
                                        }
                                    }
                                }

                                // 2. IsInst/CastClass(obj, μ) receiver of member call
                                if (call.Receiver is SemanticExpression.Local castRecv
                                    && castResultLocals.TryGetValue(castRecv.Id, out var castCallSlot)
                                    && call.Method is { DeclaringType: var memberDecl }
                                    && !(memberDecl.Namespace == "System" && memberDecl.Name == "Object")
                                    && !FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(memberDecl, out _))
                                {
                                    Constrain(castCallSlot, memberDecl);
                                }

                                // 3. Arguments passed to typed parameters
                                if (!call.ParameterTypes.IsDefaultOrEmpty)
                                {
                                    for (var i = 0; i < Math.Min(call.Arguments.Length, call.ParameterTypes.Length); i++)
                                    {
                                        var pType = call.ParameterTypes[i];
                                        var arg = call.Arguments[i];
                                        if (arg is SemanticExpression.Local argLoc)
                                        {
                                            if (arrayAllocLocals.TryGetValue(argLoc.Id, out var argArrSlot)
                                                && TryConcreteArrayType(pType, out var paramArrKey))
                                            {
                                                Constrain(argArrSlot, paramArrKey);
                                            }
                                            if (objectAllocLocals.TryGetValue(argLoc.Id, out var argObjSlot)
                                                && TryConcreteDelegateType(pType, lookup, delegateSignatures, method.Method.DeclaringType, out var paramDelKey))
                                            {
                                                Constrain(argObjSlot, paramDelKey);
                                            }
                                            if (castResultLocals.TryGetValue(argLoc.Id, out var argCastSlot)
                                                && TryConcreteNonObjectRef(pType, out var paramCastKey))
                                            {
                                                Constrain(argCastSlot, paramCastKey);
                                            }
                                        }
                                        else if (TryMatchArrayNew(arg, definitions, TryGetSlot, out var inlineArrSlot)
                                            && TryConcreteArrayType(pType, out var inlineArrKey))
                                        {
                                            Constrain(inlineArrSlot, inlineArrKey);
                                        }
                                    }
                                }
                                break;
                            }

                            case SemanticExpression.RuntimeIntrinsic
                            {
                                Name: "call.unknown" or "call.indirect",
                                Arguments: [SemanticExpression.Local unknownRecv, _, _]
                            } unknownDelegateCtor
                                when objectAllocLocals.TryGetValue(unknownRecv.Id, out var unkObjSlot)
                                    && localSinkTypes.TryGetValue(unknownRecv.Id, out var unkSinkType)
                                    && TryConcreteDelegateType(unkSinkType, lookup, delegateSignatures, method.Method.DeclaringType, out var unkDelKey):
                            {
                                _ = unknownDelegateCtor;
                                delegateCtorLocals.Add(unknownRecv.Id);
                                Constrain(unkObjSlot, unkDelKey);
                                break;
                            }

                            case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local fieldRecv, Key.DeclaringType: var fOwner }
                                when castResultLocals.TryGetValue(fieldRecv.Id, out var fCastSlot)
                                    && !FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(fOwner, out _):
                            {
                                Constrain(fCastSlot, fOwner);
                                break;
                            }

                            case SemanticExpression.ArrayElement { Array: SemanticExpression.Local elemArrLoc, Type: var elemType }
                                when arrayAllocLocals.TryGetValue(elemArrLoc.Id, out var elemSlot)
                                    && TryInferArrayTypeFromElement(elemType, coreLib, out var elemArrKey):
                            {
                                Constrain(elemSlot, elemArrKey);
                                break;
                            }

                            case SemanticExpression.RuntimeIntrinsic
                            {
                                Name: "load.unknown" or "load.compound",
                                Arguments.Length: 1 or 2
                            } sfLoad when staticLookup?.StaticFieldsDisplacement is { } sfDisp && sfDisp > 0:
                            {
                                var loadOff = 0L;
                                if (sfLoad.Arguments.Length == 2 && !SemanticConstants.TryInt64(sfLoad.Arguments[1], out loadOff))
                                {
                                    break;
                                }

                                var baseExpr = sfLoad.Arguments[0];
                                if ((baseExpr is SemanticExpression.Local sfLoc && staticFieldBases.TryGetValue(sfLoc.Id, out var ldSfSlot))
                                    || TryMatchStaticFieldsLoad(baseExpr, sfDisp, TryGetSlot, out ldSfSlot))
                                {
                                    if (!staticObservations.TryGetValue(ldSfSlot, out var obs))
                                    {
                                        staticObservations[ldSfSlot] = obs = [];
                                    }
                                    obs.Add((loadOff, sfLoad.AccessWidth, sfLoad.Type));
                                }
                                break;
                            }
                        }
                    }
                }
            }

            // Solve StaticFields(μ) candidates:
            if (staticObservations.Count > 0 && staticLookup is not null && lookup is not null)
            {
                var candidateOwners = CollectStaticFieldCandidateOwners(method, lookup);
                foreach (var (slot, observations) in staticObservations)
                {
                    if (constraints.ContainsKey(slot) || conflicted.Contains(slot) || observations.Count == 0)
                    {
                        continue;
                    }

                    if (TryResolveUniqueStaticFieldOwner(method, lookup, staticLookup, candidateOwners, observations, pointerSize, out var resolvedOwner))
                    {
                        Constrain(slot, resolvedOwner);
                    }
                }
            }

            if (constraints.Count == 0)
            {
                return (method, 0);
            }

            // Rewrite all occurrences of solved SlotIds + fold StaticFields loads/stores + tag unbound ArrayNew / Delegate..ctor!
            var folded = 0;
            var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
            foreach (var block in method.Blocks)
            {
                var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                var blockChanged = false;
                foreach (var stmt in block.Statements)
                {
                    // Fold StoreIntrinsic on resolved StaticFields(μ):
                    if (stmt is SemanticStatement.StoreIntrinsic sfStore
                        && staticLookup?.StaticFieldsDisplacement is { } sfDisp && sfDisp > 0
                        && TryExtractStoreBaseAndOffset(sfStore, definitions, out var stBase, out var stOff, out var stVal, out _)
                        && (((stBase is SemanticExpression.Local sfLoc && staticFieldBases.TryGetValue(sfLoc.Id, out var solvedSfSlot))
                                || TryMatchStaticFieldsLoad(stBase, sfDisp, TryGetSlot, out solvedSfSlot))
                            && constraints.TryGetValue(solvedSfSlot, out var sfOwner)
                            && staticLookup.FindStaticField(sfOwner, stOff, method.Method.DeclaringType) is { } sfBinding))
                    {
                        var rewrittenVal = RewriteExpression(stVal, TryGetSlot, constraints, arrayAllocLocals, objectAllocLocals, delegateCtorLocals, staticFieldBases, staticLookup, method.Method.DeclaringType, ref folded);
                        var staticFieldExpr = new SemanticExpression.Field(sfBinding.Key, null, true, sfBinding.Type, sfStore.Evidence);
                        builder.Add(new SemanticStatement.Assign(staticFieldExpr, rewrittenVal, sfStore.Evidence));
                        folded++;
                        blockChanged = true;
                        continue;
                    }

                    var localFolded = 0;
                    var nextStmt = SemanticExpressionRewrite.Statement(
                        stmt,
                        node => RewriteExpression(
                            node,
                            TryGetSlot,
                            constraints,
                            arrayAllocLocals,
                            objectAllocLocals,
                            delegateCtorLocals,
                            staticFieldBases,
                            staticLookup,
                            method.Method.DeclaringType,
                            ref localFolded),
                        descendIntoLambdas: true);
                    if (!ReferenceEquals(nextStmt, stmt) || localFolded > 0)
                    {
                        folded += Math.Max(1, localFolded);
                        blockChanged = true;
                    }
                    builder.Add(nextStmt);
                }

                if (blockChanged)
                {
                    rewrittenBlocks[block.Id] = new SemanticBlock(block.Id, builder.ToImmutable(), block.ExceptionSuccessors);
                }
            }

            if (rewrittenBlocks.Count == 0)
            {
                return (method, 0);
            }

            return (SemanticReachability.KeepReachable(method, rewrittenBlocks), folded);
        }

        private static SemanticExpression RewriteExpression(
            SemanticExpression expression,
            TryGetSlotDelegate tryGetSlot,
            Dictionary<SlotId, TypeKey> constraints,
            Dictionary<int, SlotId> arrayAllocLocals,
            Dictionary<int, SlotId> objectAllocLocals,
            HashSet<int> delegateCtorLocals,
            Dictionary<int, SlotId> staticFieldBases,
            IStaticFieldLookup? staticLookup,
            TypeKey declaringContext,
            ref int folded)
        {
            // 1. Fold StaticFields(μ) load directly to static Field!
            if (staticLookup?.StaticFieldsDisplacement is { } sfDisp && sfDisp > 0
                && expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: 1 or 2,
                    MarksReference: false
                } sfLoad
                && (sfLoad.Arguments.Length == 1 || SemanticConstants.TryInt64(sfLoad.Arguments[1], out _)))
            {
                var off = sfLoad.Arguments.Length == 2 && SemanticConstants.TryInt64(sfLoad.Arguments[1], out var d) ? d : 0L;
                var baseExpr = sfLoad.Arguments[0];
                if (((baseExpr is SemanticExpression.Local sfLoc && staticFieldBases.TryGetValue(sfLoc.Id, out var sfSlot))
                        || TryMatchStaticFieldsLoad(baseExpr, sfDisp, tryGetSlot, out sfSlot))
                    && constraints.TryGetValue(sfSlot, out var sfOwner)
                    && staticLookup.FindStaticField(sfOwner, off, declaringContext) is { } sfBinding)
                {
                    folded++;
                    return new SemanticExpression.Field(sfBinding.Key, null, true, sfBinding.Type, sfLoad.Evidence);
                }
            }

            // 2. Replace direct symbolic metadata slot expression with resolved metadata.type:T!
            if (tryGetSlot(expression, out var exprSlot)
                && expression is SemanticExpression.RuntimeIntrinsic { IsSlotAddress: false }
                && expression is not SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.ClassInit or RuntimeOperation.ObjectNew or RuntimeOperation.ArrayNew }
                && constraints.TryGetValue(exprSlot, out var resolvedType))
            {
                var targetName = "metadata.type:" + TypeofName.Of(resolvedType);
                if (expression is not SemanticExpression.RuntimeIntrinsic existing
                    || existing.Name != targetName
                    || existing.UsageType != resolvedType)
                {
                    folded++;
                    return new SemanticExpression.RuntimeIntrinsic(
                        targetName,
                        [],
                        new TypeConstraint.ManagedReference(resolvedType, expression.Evidence),
                        expression.Evidence)
                    {
                        UsageType = resolvedType
                    };
                }
            }

            // 3. Tag unbound 2-arg SZArrayNew(resolvedType[], len) with RuntimeOperation.ArrayNew:
            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "call.indirect",
                    Operation: null,
                    Arguments: [var arrTypeArg, _]
                } rawArrCall
                && arrTypeArg is SemanticExpression.RuntimeIntrinsic { UsageType: { } usageArrType }
                && ManagedArrayType.IsArray(usageArrType)
                && !FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(usageArrType, out _))
            {
                folded++;
                return rawArrCall with { Operation = RuntimeOperation.ArrayNew };
            }

            // 4. Tag unbound 1-arg ObjectNew(resolvedType) with RuntimeOperation.ObjectNew:
            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "call.indirect",
                    Operation: null,
                    Arguments: [var objTypeArg]
                } rawObjCall
                && objTypeArg is SemanticExpression.RuntimeIntrinsic { UsageType: { } usageObjType }
                && !ManagedArrayType.IsArray(usageObjType)
                && !FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(usageObjType, out _))
            {
                folded++;
                return rawObjCall with { Operation = RuntimeOperation.ObjectNew };
            }

            // 5. Retype Delegate..ctor receiver & owner when ObjectNew(μ) solved to TDelegate:
            if (expression is SemanticExpression.Call
                {
                    Receiver: SemanticExpression.Local delRecv,
                    Arguments.Length: 2
                } delCtorCall
                && delegateCtorLocals.Contains(delRecv.Id)
                && objectAllocLocals.TryGetValue(delRecv.Id, out var delSlot)
                && constraints.TryGetValue(delSlot, out var resolvedDelegate))
            {
                var ctorName = delCtorCall.Method?.Name ?? delCtorCall.DisplayName;
                if ((ctorName == ".ctor" || ctorName.EndsWith("..ctor", StringComparison.Ordinal) || ctorName.EndsWith("::.ctor", StringComparison.Ordinal))
                    && delCtorCall.Method?.DeclaringType != resolvedDelegate)
                {
                    folded++;
                    return delCtorCall with
                    {
                        Method = new MethodKey(resolvedDelegate, ".ctor"),
                        Receiver = delRecv with { Type = new TypeConstraint.ManagedReference(resolvedDelegate, delRecv.Evidence) }
                    };
                }
            }

            // 6. Replace Slot_0x... TypeKey on Local / NewObject / NewArray / Unary:
            switch (expression)
            {
                case SemanticExpression.Local { Type: TypeConstraint.ManagedReference { Type: { } locType } } loc
                    when FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(locType, out var locVa)
                        && constraints.TryGetValue(new SlotId(SlotFormKind.SymbolicAddress, locVa, 0), out var solvedLocType):
                    folded++;
                    return loc with { Type = new TypeConstraint.ManagedReference(solvedLocType, loc.Evidence) };

                case SemanticExpression.Local loc2
                    when arrayAllocLocals.TryGetValue(loc2.Id, out var aSlot)
                        && constraints.TryGetValue(aSlot, out var solvedArr)
                        && loc2.Type is not TypeConstraint.ManagedReference { Type: var curArr } | (loc2.Type is TypeConstraint.ManagedReference { Type: { } ca } && FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(ca, out _)):
                    folded++;
                    return loc2 with { Type = new TypeConstraint.ManagedReference(solvedArr, loc2.Evidence) };

                case SemanticExpression.NewObject { ObjectType: var newObjType } created
                    when FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(newObjType, out var newObjVa)
                        && constraints.TryGetValue(new SlotId(SlotFormKind.SymbolicAddress, newObjVa, 0), out var solvedNewObj):
                    folded++;
                    return created with
                    {
                        ObjectType = solvedNewObj,
                        Type = new TypeConstraint.ManagedReference(solvedNewObj, created.Evidence)
                    };

                default:
                    return expression;
            }
        }

        private delegate bool TryGetSlotDelegate(SemanticExpression expression, out SlotId slot);

        private static Dictionary<int, List<SemanticExpression>> CollectAllLocalDefinitions(SemanticMethod method)
        {
            var map = new Dictionary<int, List<SemanticExpression>>();
            foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local loc, Value: var val })
                {
                    if (!map.TryGetValue(loc.Id, out var list))
                    {
                        map[loc.Id] = list = [];
                    }
                    list.Add(val);
                }
            }
            return map;
        }

        private static void IndexSymbolicSlots(
            SemanticMethod method,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            Dictionary<int, List<SemanticExpression>> allDefs,
            IStaticFieldLookup? staticLookup,
            Dictionary<int, SlotId> localSlots,
            Dictionary<SemanticExpression, SlotId> exprSlots)
        {
            // Pass 1: Identify GOT address loads & direct SymbolicMetadataSlot / candidate intrinsics
            var gotAddressLocals = new Dictionary<int, SlotId>();

            bool TryGotSlotSource(SemanticExpression expr, out SlotId id)
            {
                id = default;
                if (FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(expr, out var slotVa)
                    && expr is SemanticExpression.RuntimeIntrinsic { IsSlotAddress: true })
                {
                    id = new SlotId(SlotFormKind.SymbolicAddress, slotVa, 0);
                    return true;
                }

                if (expr is SemanticExpression.RuntimeIntrinsic { Name: var gotName }
                    && gotName.StartsWith("got.candidate:", StringComparison.Ordinal))
                {
                    id = new SlotId(SlotFormKind.NamedCandidate, 0, 0, gotName);
                    return true;
                }

                if (expr is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown",
                        Arguments: [var soleGotArg],
                        MarksReference: false
                    }
                    && SemanticConstants.TryInt64(SemanticDefinitions.Deref(soleGotArg, definitions), out var soleGotVal)
                    && soleGotVal >= 0x1000)
                {
                    id = new SlotId(SlotFormKind.TwoLevelGot, unchecked((ulong)soleGotVal), 0);
                    return true;
                }

                if (expr is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown",
                        Arguments: [var pageArg, var dispArg],
                        MarksReference: false
                    }
                    && SemanticConstants.TryInt64(SemanticDefinitions.Deref(pageArg, definitions), out var pageVal)
                    && pageVal >= 0x1000
                    && SemanticConstants.TryInt64(dispArg, out var gotDisp))
                {
                    id = new SlotId(SlotFormKind.TwoLevelGot, unchecked((ulong)(pageVal + gotDisp)), 0);
                    return true;
                }

                return false;
            }

            foreach (var (locId, defs) in allDefs)
            {
                if (defs.Count == 1 && TryGotSlotSource(defs[0], out var gotId))
                {
                    gotAddressLocals[locId] = gotId;
                }
            }

            bool TryDirectSlotExpr(SemanticExpression expr, bool inKlassConsumer, out SlotId slot)
            {
                slot = default;
                if (FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(expr, out var slotVa)
                    && expr is SemanticExpression.RuntimeIntrinsic { IsSlotAddress: false })
                {
                    slot = new SlotId(SlotFormKind.SymbolicAddress, slotVa, 0);
                    return true;
                }

                if (expr is SemanticExpression.RuntimeIntrinsic { Name: var candName, IsSlotAddress: false }
                    && candName.StartsWith("metadata.candidate:", StringComparison.Ordinal))
                {
                    slot = new SlotId(SlotFormKind.NamedCandidate, 0, 0, candName);
                    return true;
                }

                if (expr is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown",
                        Arguments.Length: 1 or 2,
                        MarksReference: false
                    } derefLoad
                    && (derefLoad.Arguments.Length == 1
                        || (SemanticConstants.TryInt64(derefLoad.Arguments[1], out var zeroDisp) && zeroDisp == 0)))
                {
                    var baseArg = derefLoad.Arguments[0];
                    if (baseArg is SemanticExpression.Local baseLoc && gotAddressLocals.TryGetValue(baseLoc.Id, out slot))
                    {
                        return true;
                    }
                    if (TryGotSlotSource(baseArg, out slot))
                    {
                        return true;
                    }
                }

                if (inKlassConsumer
                    && expr is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown",
                        Arguments: [var soleAddrArg],
                        MarksReference: false
                    }
                    && SemanticConstants.TryInt64(SemanticDefinitions.Deref(soleAddrArg, definitions), out var soleAddrVal)
                    && soleAddrVal >= 0x1000)
                {
                    slot = new SlotId(SlotFormKind.OneLevelPage, unchecked((ulong)soleAddrVal), 0);
                    return true;
                }

                if (inKlassConsumer
                    && expr is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown",
                        Arguments: [var pArg, var dArg],
                        MarksReference: false
                    }
                    && SemanticConstants.TryInt64(SemanticDefinitions.Deref(pArg, definitions), out var pVal)
                    && pVal >= 0x1000
                    && SemanticConstants.TryInt64(dArg, out var dVal))
                {
                    slot = new SlotId(SlotFormKind.OneLevelPage, unchecked((ulong)(pVal + dVal)), 0);
                    return true;
                }

                return false;
            }

            // Walk all expressions to mark exprSlots:
            var sfDisp = staticLookup?.StaticFieldsDisplacement ?? -1;
            foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
            {
                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (TryDirectSlotExpr(expr, inKlassConsumer: false, out var directSlot))
                    {
                        exprSlots[expr] = directSlot;
                    }

                    // Check 1-level page loads used directly in klass consumers:
                    switch (expr)
                    {
                        case SemanticExpression.RuntimeIntrinsic
                        {
                            Operation: RuntimeOperation.ObjectNew or RuntimeOperation.ArrayNew or RuntimeOperation.ClassInit or RuntimeOperation.IsInst or RuntimeOperation.CastClass,
                            Arguments.Length: >= 1
                        } opCall:
                        {
                            var klassIdx = opCall.Operation is RuntimeOperation.IsInst or RuntimeOperation.CastClass && opCall.Arguments.Length >= 2 ? 1 : 0;
                            var arg = SemanticDefinitions.Deref(opCall.Arguments[klassIdx], definitions);
                            if (TryDirectSlotExpr(arg, inKlassConsumer: true, out var kSlot))
                            {
                                exprSlots[arg] = kSlot;
                            }
                            break;
                        }
                        case SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown",
                            Arguments: [var sfBase, var sfOff]
                        } when sfDisp > 0 && SemanticConstants.TryInt64(sfOff, out var d) && d == sfDisp:
                        {
                            var unwrapped = SemanticDefinitions.Deref(sfBase, definitions);
                            if (TryDirectSlotExpr(unwrapped, inKlassConsumer: true, out var sfSlot))
                            {
                                exprSlots[unwrapped] = sfSlot;
                            }
                            break;
                        }
                    }
                }
            }

            // Propagate SlotIds through uniform local assignments & ClassInit(μ):
            var changed = true;
            for (var round = 0; round < 8 && changed; round++)
            {
                changed = false;
                foreach (var (locId, defs) in allDefs)
                {
                    if (localSlots.ContainsKey(locId) || defs.Count == 0)
                    {
                        continue;
                    }

                    SlotId? agreed = null;
                    var valid = true;
                    foreach (var def in defs)
                    {
                        var unwrapped = RuntimeTypeHandleFacts.InitializedClass(def) ?? def;
                        SlotId current;
                        if (exprSlots.TryGetValue(unwrapped, out var es))
                        {
                            current = es;
                        }
                        else if (unwrapped is SemanticExpression.Local srcLoc && localSlots.TryGetValue(srcLoc.Id, out var ls))
                        {
                            current = ls;
                        }
                        else
                        {
                            valid = false;
                            break;
                        }

                        if (agreed is null)
                        {
                            agreed = current;
                        }
                        else if (agreed.Value != current)
                        {
                            valid = false;
                            break;
                        }
                    }

                    if (valid && agreed is { } found)
                    {
                        localSlots[locId] = found;
                        changed = true;
                    }
                }
            }
        }

        private static bool TryMatchObjectNew(SemanticExpression expr, TryGetSlotDelegate tryGetSlot, out SlotId slot)
        {
            slot = default;
            if (expr is SemanticExpression.NewObject { ObjectType: var objType }
                && FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(objType, out var newObjVa))
            {
                slot = new SlotId(SlotFormKind.SymbolicAddress, newObjVa, 0);
                return true;
            }

            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Operation: RuntimeOperation.ObjectNew,
                    Arguments: [var klassArg, ..]
                }
                && tryGetSlot(klassArg, out slot))
            {
                return true;
            }

            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "call.indirect",
                    Operation: null,
                    Arguments: [var soleArg]
                }
                && tryGetSlot(soleArg, out slot))
            {
                return true;
            }

            return false;
        }

        private static bool TryMatchArrayNew(
            SemanticExpression expr,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            TryGetSlotDelegate tryGetSlot,
            out SlotId slot)
        {
            slot = default;
            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Operation: RuntimeOperation.ArrayNew,
                    Arguments: [var klassArg, _, ..]
                }
                && tryGetSlot(klassArg, out slot))
            {
                return true;
            }

            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "call.indirect",
                    Operation: null,
                    Arguments: [var rawKlass, var lenArg]
                }
                && tryGetSlot(rawKlass, out slot))
            {
                var unwrappedLen = SemanticDefinitions.Deref(lenArg, definitions);
                if (unwrappedLen.Type is TypeConstraint.Integer { Width: <= 32 }
                    || (SemanticConstants.TryInt64(unwrappedLen, out var cLen) && cLen is >= 0 and <= 1_048_576))
                {
                    return true;
                }
            }

            return false;
        }

        private static bool TryMatchIsInstOrCast(SemanticExpression expr, TryGetSlotDelegate tryGetSlot, out SlotId slot)
        {
            slot = default;
            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Operation: RuntimeOperation.IsInst or RuntimeOperation.CastClass,
                    Arguments: [_, var klassArg, ..]
                }
                && tryGetSlot(klassArg, out slot))
            {
                return true;
            }

            if (expr is SemanticExpression.Unary
                {
                    Operator: "as" or "cast" or "is",
                    Type: TypeConstraint.ManagedReference { Type: { } uType }
                }
                && FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(uType, out var slotVa))
            {
                slot = new SlotId(SlotFormKind.SymbolicAddress, slotVa, 0);
                return true;
            }

            return false;
        }

        private static bool TryMatchStaticFieldsLoad(
            SemanticExpression expr,
            long staticFieldsDisp,
            TryGetSlotDelegate tryGetSlot,
            out SlotId slot)
        {
            slot = default;
            return expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments: [var klassArg, var dispArg],
                    MarksReference: false
                }
                && SemanticConstants.TryInt64(dispArg, out var d)
                && d == staticFieldsDisp
                && tryGetSlot(klassArg, out slot);
        }

        private static bool TryExtractStoreBaseAndOffset(
            SemanticStatement.StoreIntrinsic store,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            out SemanticExpression baseExpr,
            out long offset,
            out SemanticExpression valueExpr,
            out int width)
        {
            baseExpr = default!;
            offset = 0;
            valueExpr = default!;
            width = store.AccessWidth;
            if (store.Name is not ("store.unknown" or "store.compound") || store.Arguments.Length < 2)
            {
                return false;
            }

            var valCount = store.KnownAddressStart ?? (store.Name == "store.unknown" ? 1 : FrameByteIntervals.ValueOperandCount(store));
            if (valCount != 1 || store.Arguments.Length - valCount is not (1 or 2))
            {
                return false;
            }

            valueExpr = store.Arguments[0];
            baseExpr = store.Arguments[1];
            if (store.Arguments.Length == 3 && !SemanticConstants.TryInt64(store.Arguments[2], out offset))
            {
                return false;
            }

            if (SemanticDefinitions.Deref(baseExpr, definitions) is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add",
                    Arguments: [var innerBase, var deltaArg]
                }
                && SemanticConstants.TryInt64(deltaArg, out var delta))
            {
                baseExpr = innerBase;
                offset += delta;
            }

            return offset >= 0;
        }

        private static bool TryConcreteArrayType(TypeConstraint constraint, out TypeKey arrayKey)
        {
            arrayKey = default;
            if (constraint is TypeConstraint.ManagedReference { Type: { } key }
                && ManagedArrayType.IsArray(key)
                && ManagedArrayType.TryElement(constraint, out var elem)
                && ManagedArrayType.KeyOf(elem) is { } elemKey
                && !FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(elemKey, out _)
                && !FactDbSemanticAdapters.IsBareTypeParameter(elemKey))
            {
                arrayKey = key;
                return true;
            }
            return false;
        }

        private static bool TryInferArrayTypeFromElement(TypeConstraint elemConstraint, string coreLib, out TypeKey arrayKey)
        {
            arrayKey = default;
            TypeKey? elemKey = elemConstraint switch
            {
                TypeConstraint.ManagedReference { Type: { } rk } when rk.FullName != "System.Object" => rk,
                TypeConstraint.ManagedValue { Type: var vk } => vk,
                TypeConstraint.Enum { Type: var ek } => ek,
                TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed } => new TypeKey(coreLib, "System", "Int32"),
                TypeConstraint.Integer { Width: 64, Signedness: Signedness.Signed } => new TypeKey(coreLib, "System", "Int64"),
                TypeConstraint.Float { Width: 32 } => new TypeKey(coreLib, "System", "Single"),
                TypeConstraint.Float { Width: 64 } => new TypeKey(coreLib, "System", "Double"),
                _ => null
            };
            if (elemKey is not { } validElem
                || FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(validElem, out _)
                || FactDbSemanticAdapters.IsBareTypeParameter(validElem))
            {
                return false;
            }

            arrayKey = validElem with { Name = validElem.Name + "[]" };
            return true;
        }

        private static bool TryConcreteNonObjectRef(TypeConstraint constraint, out TypeKey refKey)
        {
            refKey = default;
            if (constraint is TypeConstraint.ManagedReference { Type: { } key }
                && key.FullName is not ("System.Object" or "System.Array" or "System.ValueType" or "System.Enum")
                && !FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(key, out _)
                && !FactDbSemanticAdapters.IsBareTypeParameter(key))
            {
                refKey = key;
                return true;
            }
            return false;
        }

        private static bool TryConcreteDelegateType(
            TypeConstraint constraint,
            IInstanceFieldLookup? lookup,
            IDelegateSignatureLookup? delegateSignatures,
            TypeKey context,
            out TypeKey delegateKey)
        {
            delegateKey = default;
            if (!TryConcreteNonObjectRef(constraint, out var key)
                || (key.Namespace == "System" && key.Name is "Delegate" or "MulticastDelegate"))
            {
                return false;
            }

            var isDelegate = (delegateSignatures is not null
                    && (delegateSignatures.InvokeArity(key) is not null
                        || !delegateSignatures.InvokeParameterTypes(key).IsDefaultOrEmpty))
                || lookup?.IsAssignableTo(key, new TypeKey("mscorlib.dll", "System", "Delegate"), context) == true
                || key.Namespace == "System" && (key.Name.StartsWith("Action", StringComparison.Ordinal)
                    || key.Name.StartsWith("Func`", StringComparison.Ordinal)
                    || key.Name.StartsWith("Predicate`", StringComparison.Ordinal)
                    || key.Name.StartsWith("Comparison`", StringComparison.Ordinal)
                    || key.Name.StartsWith("EventHandler", StringComparison.Ordinal));
            if (!isDelegate)
            {
                return false;
            }

            delegateKey = key;
            return true;
        }

        private static Dictionary<int, TypeConstraint> CollectLocalSinkTypes(SemanticMethod method, IInstanceFieldLookup? lookup)
        {
            var sinks = new Dictionary<int, TypeConstraint>();
            var copies = new List<(int Src, int Dst)>();
            foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
            {
                switch (stmt)
                {
                    case SemanticStatement.Assign { Target: SemanticExpression.Local dst, Value: SemanticExpression.Local src }:
                        copies.Add((src.Id, dst.Id));
                        if (TryConcreteNonObjectRef(dst.Type, out _))
                        {
                            sinks.TryAdd(src.Id, dst.Type);
                        }
                        break;
                    case SemanticStatement.Assign { Target: var target, Value: SemanticExpression.Local src }
                        when target is not SemanticExpression.Local && TryConcreteNonObjectRef(target.Type, out _):
                        sinks.TryAdd(src.Id, target.Type);
                        break;
                    case SemanticStatement.Return { Value: SemanticExpression.Local retLoc }
                        when TryConcreteNonObjectRef(method.ReturnType, out _):
                        sinks.TryAdd(retLoc.Id, method.ReturnType);
                        break;
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } call)
                    {
                        for (var i = 0; i < Math.Min(call.Arguments.Length, call.ParameterTypes.Length); i++)
                        {
                            if (call.Arguments[i] is SemanticExpression.Local argLoc && TryConcreteNonObjectRef(call.ParameterTypes[i], out _))
                            {
                                sinks.TryAdd(argLoc.Id, call.ParameterTypes[i]);
                            }
                        }
                    }
                    else if (expr is SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: false } created)
                    {
                        for (var i = 0; i < Math.Min(created.Arguments.Length, created.ParameterTypes.Length); i++)
                        {
                            if (created.Arguments[i] is SemanticExpression.Local argLoc && TryConcreteNonObjectRef(created.ParameterTypes[i], out _))
                            {
                                sinks.TryAdd(argLoc.Id, created.ParameterTypes[i]);
                            }
                        }
                    }
                }
            }

            _ = lookup;
            for (var round = 0; round < 6; round++)
            {
                var changed = false;
                foreach (var (src, dst) in copies)
                {
                    if (!sinks.ContainsKey(src) && sinks.TryGetValue(dst, out var dstSink))
                    {
                        sinks[src] = dstSink;
                        changed = true;
                    }
                }
                if (!changed) break;
            }

            return sinks;
        }

        private static List<TypeKey> CollectStaticFieldCandidateOwners(SemanticMethod method, IInstanceFieldLookup lookup)
        {
            var seen = new HashSet<TypeKey>();
            var ordered = new List<TypeKey>();

            void AddCandidate(TypeKey key)
            {
                key = PrintedGenericTypeKeys.Normalize(key);
                if (string.IsNullOrEmpty(key.Name)
                    || ManagedArrayType.IsArray(key)
                    || FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(key, out _)
                    || FactDbSemanticAdapters.IsBareTypeParameter(key)
                    || FactDbSemanticAdapters.IsPrimitiveValueType(key))
                {
                    return;
                }
                if (seen.Add(key))
                {
                    ordered.Add(key);
                }
            }

            var decl = method.Method.DeclaringType;
            AddCandidate(decl);
            for (var cur = decl; lookup.DirectBaseType(cur) is { } parent && seen.Count < 64; cur = parent)
            {
                AddCandidate(parent);
            }

            if (ManagedArrayType.KeyOf(method.ReturnType) is { } retKey) AddCandidate(retKey);
            foreach (var p in method.Parameters)
            {
                if (ManagedArrayType.KeyOf(p.Type) is { } pKey) AddCandidate(pKey);
            }

            foreach (var expr in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All))
            {
                if (ManagedArrayType.KeyOf(expr.Type) is { } eKey) AddCandidate(eKey);
                switch (expr)
                {
                    case SemanticExpression.Call { Method: { } m }:
                        AddCandidate(m.DeclaringType);
                        break;
                    case SemanticExpression.Field { Key.DeclaringType: var fk }:
                        AddCandidate(fk);
                        break;
                    case SemanticExpression.NewObject { ObjectType: var no }:
                        AddCandidate(no);
                        break;
                    case SemanticExpression.RuntimeIntrinsic { UsageType: { } ut }:
                        AddCandidate(ut);
                        break;
                }
            }

            return ordered;
        }

        private static bool TryResolveUniqueStaticFieldOwner(
            SemanticMethod method,
            IInstanceFieldLookup lookup,
            IStaticFieldLookup staticLookup,
            List<TypeKey> candidates,
            List<(long Offset, int Width, TypeConstraint ObservedType)> observations,
            int pointerSize,
            out TypeKey resolved)
        {
            resolved = default;
            var distinctOffsets = observations.Select(o => o.Offset).Distinct().Count();
            var hasConcreteWitness = observations.Any(o =>
                ManagedArrayType.KeyOf(o.ObservedType) is { } k
                && !FactDbSemanticAdapters.IsPrimitiveValueType(k)
                && k.FullName is not ("System.Object" or "System.String")
                && !FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(k, out _));

            // Require structural evidence beyond a single untyped scalar at offset 0 unless matching DeclaringType's concrete field!
            var matches = new List<TypeKey>();
            foreach (var cand in candidates)
            {
                var allMatch = true;
                var anyConcreteFieldMatch = false;
                foreach (var (off, width, obsType) in observations)
                {
                    if (staticLookup.FindStaticField(cand, off, method.Method.DeclaringType) is not { } binding)
                    {
                        allMatch = false;
                        break;
                    }

                    if (!IsCompatibleStaticFieldObservation(binding.Type, width, obsType, lookup, method.Method.DeclaringType, pointerSize, out var concreteMatch))
                    {
                        allMatch = false;
                        break;
                    }
                    anyConcreteFieldMatch |= concreteMatch;
                }

                if (!allMatch)
                {
                    continue;
                }

                var isDeclaringType = TypeKey.SameDefinition(cand, method.Method.DeclaringType);
                if (distinctOffsets >= 2 || anyConcreteFieldMatch || (isDeclaringType && hasConcreteWitness))
                {
                    matches.Add(cand);
                }
            }

            if (matches.Count == 1)
            {
                resolved = matches[0];
                return true;
            }

            // If DeclaringType itself is among matches and has >= 2 distinct offsets matching its static layout, prefer DeclaringType only if unique at >= 2 offsets:
            var multiOffsetDeclaring = matches.Where(m => TypeKey.SameDefinition(m, method.Method.DeclaringType) && distinctOffsets >= 2).ToList();
            if (multiOffsetDeclaring.Count == 1 && matches.Count == 1)
            {
                resolved = multiOffsetDeclaring[0];
                return true;
            }

            return false;
        }

        private static bool IsCompatibleStaticFieldObservation(
            TypeConstraint declared,
            int accessWidth,
            TypeConstraint observed,
            IInstanceFieldLookup lookup,
            TypeKey context,
            int pointerSize,
            out bool concreteTypeMatch)
        {
            concreteTypeMatch = false;
            var expectedWidth = RuntimeStructureQueries.ValueByteSize(declared, lookup, context, pointerSize);
            if (accessWidth > 0 && expectedWidth > 0 && accessWidth != expectedWidth)
            {
                return false;
            }

            if (observed is TypeConstraint.Unknown)
            {
                return true;
            }

            if (declared is TypeConstraint.ManagedReference { Type: { } declRef }
                && observed is TypeConstraint.ManagedReference { Type: { } obsRef }
                && !FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(obsRef, out _))
            {
                if (TypeKey.SameDefinition(declRef, obsRef) || lookup.IsAssignableTo(obsRef, declRef, context) == true)
                {
                    concreteTypeMatch = declRef.FullName is not ("System.Object" or "System.String");
                    return true;
                }
                return obsRef.FullName == "System.Object";
            }

            if (declared is TypeConstraint.ManagedValue { Type: var declVal }
                && observed is TypeConstraint.ManagedValue { Type: var obsVal })
            {
                if (TypeKey.SameDefinition(declVal, obsVal))
                {
                    concreteTypeMatch = !FactDbSemanticAdapters.IsPrimitiveValueType(declVal);
                    return true;
                }
                return false;
            }

            if (declared is TypeConstraint.Enum { Type: var declEnum }
                && observed is TypeConstraint.Enum { Type: var obsEnum })
            {
                if (TypeKey.SameDefinition(declEnum, obsEnum))
                {
                    concreteTypeMatch = true;
                    return true;
                }
                return false;
            }

            if (declared is TypeConstraint.Float { Width: var dfw } && observed is TypeConstraint.Float { Width: var ofw })
            {
                return dfw == ofw;
            }

            if (declared is TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.ManagedReference
                && observed is TypeConstraint.Integer)
            {
                return true;
            }

            return TypeConstraintShape.Same(declared, observed);
        }
    }

    private static partial class ValueContextConstantSolver
    {
        private static bool IsSplattableOrConstant64(
            SemanticExpression source,
            IReadOnlyDictionary<int, SemanticExpression> defs)
        {
            var peeled = SemanticDefinitions.Deref(source, defs);
            while (peeled is SemanticExpression.Unary
                {
                    Operator: "cast" or "bit_cast" or "copy" or "zero_extend",
                    Operand: var inner
                })
            {
                peeled = SemanticDefinitions.Deref(inner, defs);
            }

            return peeled switch
            {
                SemanticExpression.Constant c => SemanticConstants.TryInt64(c, out _) || c.Value is float or double,
                SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.lane_splat" or "arm64.dup",
                    Arguments: [SemanticExpression.Constant splatElem, ..],
                    AccessWidth: var elemBytes
                } => (elemBytes is 1 or 2 or 4 or 8 && ValueImageDecoding.SplatElementBits(splatElem, elemBytes) is not null)
                    || (elemBytes == 0 && SemanticConstants.TryInt64(splatElem, out _)),
                _ => false
            };
        }

        private static (SemanticMethod Method, int Folded) InlineSharedConstantCompoundSinks(SemanticMethod method)
        {
            var definitions = SemanticDefinitions.Collect(method);
            var hasCandidate = false;
            foreach (var b in method.Blocks)
            {
                if (b.Id == method.EntryBlockId || b.Statements.Length is < 2 or > 6 || !b.ExceptionSuccessors.IsDefaultOrEmpty)
                {
                    continue;
                }

                if (b.Statements.Any(s => SemanticExpressionWalk.All(s).Any(e => e is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound_part",
                        Arguments: [SemanticExpression.Local { Id: var lid }, SemanticExpression.Constant lane, ..]
                    } && !definitions.ContainsKey(lid) && SemanticConstants.TryInt64(lane, out var l) && l is 0 or 1)))
                {
                    hasCandidate = true;
                    break;
                }
            }

            if (!hasCandidate)
            {
                return (method, 0);
            }

            var cfg = SemanticCfg.Build(method);
            if (cfg.HasUnresolvedIndirectBranch)
            {
                return (method, 0);
            }

            var rewritten = new Dictionary<int, SemanticBlock>();
            var folded = 0;
            foreach (var sink in method.Blocks)
            {
                if (sink.Id == method.EntryBlockId
                    || rewritten.ContainsKey(sink.Id)
                    || !sink.ExceptionSuccessors.IsDefaultOrEmpty
                    || sink.Statements.Length is < 2 or > 6
                    || sink.Statements[^1] is not (SemanticStatement.Branch or SemanticStatement.Return)
                    || !sink.Statements[..^1].All(s => s is SemanticStatement.Assign
                        {
                            Target: not SemanticExpression.Local and not SemanticExpression.Parameter
                        } or SemanticStatement.StoreIntrinsic))
                {
                    continue;
                }

                int? phiId = null;
                var multiPhi = false;
                foreach (var expr in sink.Statements.SelectMany(SemanticExpressionWalk.All))
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part",
                            Arguments: [SemanticExpression.Local { Id: var lid }, SemanticExpression.Constant lane, ..]
                        }
                        && !definitions.ContainsKey(lid)
                        && SemanticConstants.TryInt64(lane, out var l) && l is 0 or 1)
                    {
                        if (phiId is { } existing && existing != lid)
                        {
                            multiPhi = true;
                            break;
                        }

                        phiId = lid;
                    }
                }

                if (multiPhi || phiId is not { } targetPhi)
                {
                    continue;
                }

                var preds = cfg.PredecessorsOf(sink.Id);
                if (preds.Length < 2 || preds.Contains(sink.Id) || preds.Distinct().Count() != preds.Length)
                {
                    continue;
                }

                var validPreds = true;
                foreach (var predId in preds)
                {
                    if (rewritten.ContainsKey(predId)
                        || !cfg.Blocks.TryGetValue(predId, out var pred)
                        || !pred.ExceptionSuccessors.IsDefaultOrEmpty
                        || pred.Statements is not [.., SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var defId }, Value: var defVal }, SemanticStatement.Branch { TargetBlock: var tgt }]
                        || defId != targetPhi
                        || tgt != sink.Id
                        || !IsSplattableOrConstant64(defVal, definitions))
                    {
                        validPreds = false;
                        break;
                    }
                }

                if (!validPreds)
                {
                    continue;
                }

                foreach (var predId in preds)
                {
                    var pred = cfg.Blocks[predId];
                    var defAssign = (SemanticStatement.Assign)pred.Statements[^2];
                    var defVal = defAssign.Value;
                    var builder = ImmutableArray.CreateBuilder<SemanticStatement>(pred.Statements.Length - 1 + sink.Statements.Length);
                    for (var i = 0; i < pred.Statements.Length - 1; i++)
                    {
                        builder.Add(pred.Statements[i]);
                    }

                    foreach (var sinkStmt in sink.Statements)
                    {
                        builder.Add(SemanticExpressionRewrite.StatementReads(
                            sinkStmt,
                            e => e is SemanticExpression.Local loc && loc.Id == targetPhi ? defVal : e));
                    }

                    rewritten[predId] = pred with { Statements = builder.ToImmutable() };
                }

                folded += preds.Length;
            }

            if (folded == 0)
            {
                return (method, 0);
            }

            var guarded = SemanticDefUse.Guard(method, SemanticReachability.KeepReachable(method, rewritten), nameof(InlineSharedConstantCompoundSinks));
            return ReferenceEquals(guarded, method) ? (method, 0) : (guarded, folded);
        }
    }

}
