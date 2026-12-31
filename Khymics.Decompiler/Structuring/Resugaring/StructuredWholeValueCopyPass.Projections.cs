using System.Collections.Immutable;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

public sealed partial class StructuredWholeValueCopyPass
{
    private static StructuredStatement.Block RetypeZeroInitializedStructSlots(
        StructuredStatement.Block body,
        IInstanceFieldLookup lookup,
        StructuredResugaringContext context)
    {
        if (StructuredLabels.ContainsJumpOrLabel(body))
        {
            return body;
        }

        var declaring = context.Semantic.Method.DeclaringType;
        var candidates = new Dictionary<int, TypeKey>();
        foreach (var loc in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Local>())
        {
            if (loc.Type is TypeConstraint.ManagedValue { Type: var vKey }
                && !IsNullableValueType(vKey))
            {
                if (candidates.TryGetValue(loc.Id, out var prev) && !TypeKey.SameDefinition(prev, vKey))
                {
                    candidates.Remove(loc.Id);
                    continue;
                }

                candidates.TryAdd(loc.Id, vKey);
            }
        }

        if (candidates.Count == 0)
        {
            return body;
        }

        var rejected = new HashSet<int>();
        var hasZeroInit = new HashSet<int>();
        var accessedFields = new Dictionary<int, HashSet<string>>();
        var targetUsages = new Dictionary<int, List<TypeKey>>();

        void Reject(int id) => rejected.Add(id);

        void RecordField(int id, string name)
        {
            if (!accessedFields.TryGetValue(id, out var set))
            {
                accessedFields[id] = set = new HashSet<string>(StringComparer.Ordinal);
            }

            set.Add(name);
        }

        void RecordTarget(int id, TypeKey targetType)
        {
            if (!targetUsages.TryGetValue(id, out var list))
            {
                targetUsages[id] = list = [];
            }

            list.Add(targetType);
        }

        void InspectCallArguments(
            ImmutableArray<SemanticExpression> args,
            ImmutableArray<TypeConstraint> paramTypes)
        {
            for (var i = 0; i < args.Length; i++)
            {
                var arg = args[i];
                var formal = !paramTypes.IsDefaultOrEmpty && i < paramTypes.Length ? paramTypes[i] : null;
                if (TryExtractInOrByValueStructTarget(arg, formal, candidates, out var slotId, out var targetStruct))
                {
                    RecordTarget(slotId, targetStruct);
                    continue;
                }

                InspectExpr(arg);
            }
        }

        void InspectExpr(SemanticExpression expr)
        {
            switch (expr)
            {
                case SemanticExpression.Local loc when candidates.ContainsKey(loc.Id):
                    Reject(loc.Id);
                    return;

                case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local fLoc, Key: var fk }
                    when candidates.TryGetValue(fLoc.Id, out var srcOwner) && TypeKey.SameDefinition(fk.DeclaringType, srcOwner):
                    RecordField(fLoc.Id, fk.Name);
                    return;

                case SemanticExpression.Call call:
                    if (call.Receiver is not null)
                    {
                        InspectExpr(call.Receiver);
                    }

                    InspectCallArguments(call.Arguments, call.ParameterTypes);
                    if (call.StructureReturn is not null)
                    {
                        InspectExpr(call.StructureReturn);
                    }

                    return;

                case SemanticExpression.NewObject created:
                    InspectCallArguments(created.Arguments, created.ParameterTypes);
                    return;

                case SemanticExpression.Lambda lambda:
                    foreach (var cap in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                    {
                        Reject(cap.Id);
                    }

                    return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expr))
            {
                InspectExpr(child);
            }
        }

        void InspectSem(SemanticStatement sem)
        {
            if (sem is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var rhs }
                && candidates.ContainsKey(tLoc.Id))
            {
                if (rhs is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized", Arguments.IsDefaultOrEmpty: true })
                {
                    hasZeroInit.Add(tLoc.Id);
                }
                else
                {
                    Reject(tLoc.Id);
                }

                InspectExpr(rhs);
                return;
            }

            if (sem is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local fLoc, Key: var fk },
                    Value: var fRhs
                }
                && candidates.TryGetValue(fLoc.Id, out var srcOwner)
                && TypeKey.SameDefinition(fk.DeclaringType, srcOwner))
            {
                RecordField(fLoc.Id, fk.Name);
                InspectExpr(fRhs);
                return;
            }

            foreach (var root in SemanticExpressionWalk.Roots(sem))
            {
                InspectExpr(root);
            }
        }

        void Walk(StructuredStatement st)
        {
            switch (st)
            {
                case StructuredStatement.Block blk:
                    foreach (var s in blk.Statements) Walk(s);
                    return;
                case StructuredStatement.Semantic sem:
                    InspectSem(sem.Statement);
                    return;
                case StructuredStatement.If iff:
                    InspectExpr(iff.Condition);
                    Walk(iff.Then);
                    if (iff.Else is not null) Walk(iff.Else);
                    return;
                case StructuredStatement.While w:
                    InspectExpr(w.Condition);
                    Walk(w.Body);
                    return;
                case StructuredStatement.DoWhile dw:
                    Walk(dw.Body);
                    InspectExpr(dw.Condition);
                    return;
                case StructuredStatement.For fl:
                    InspectSem(fl.Initializer);
                    if (!fl.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var ex in fl.ExtraInitializers) InspectSem(ex);
                    }
                    InspectExpr(fl.Condition);
                    InspectSem(fl.Iterator);
                    if (!fl.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var exIt in fl.ExtraIterators) InspectSem(exIt);
                    }
                    Walk(fl.Body);
                    return;
                case StructuredStatement.ForEach fe:
                    if (fe.Item is { } item) Reject(item.Id);
                    InspectExpr(fe.Collection);
                    Walk(fe.Body);
                    return;
                case StructuredStatement.Using us:
                    Reject(us.Resource.Id);
                    InspectExpr(us.Initializer);
                    Walk(us.Body);
                    return;
                case StructuredStatement.Switch sw:
                    InspectExpr(sw.Selector);
                    foreach (var c in sw.Cases)
                    {
                        foreach (var m in c.Matches) InspectExpr(m);
                        Walk(c.Body);
                    }
                    Walk(sw.Default);
                    return;
                case StructuredStatement.GotoCase { CaseValue: { } cv }:
                    InspectExpr(cv);
                    return;
                case StructuredStatement.Try tr:
                    if (tr.Exception is { } ex0) Reject(ex0.Id);
                    foreach (var cl in tr.AllCatches())
                    {
                        if (cl.Exception is { } cex) Reject(cex.Id);
                        if (cl.Filter is not null) InspectExpr(cl.Filter);
                    }
                    foreach (var ch in StructuredBlocks.Children(tr)) Walk(ch);
                    return;
            }
        }

        Walk(body);

        var retypedSlots = new Dictionary<int, (TypeKey TargetType, Dictionary<string, FieldKey> FieldMap)>();
        foreach (var (id, srcKey) in candidates)
        {
            if (rejected.Contains(id)
                || !hasZeroInit.Contains(id)
                || !targetUsages.TryGetValue(id, out var targets)
                || targets.Count == 0)
            {
                continue;
            }

            var firstTarget = targets[0];
            if (TypeKey.SameDefinition(firstTarget, srcKey)
                || targets.Skip(1).Any(t => !TypeKey.SameDefinition(t, firstTarget))
                || IsNullableValueType(firstTarget))
            {
                continue;
            }

            if (lookup.ValueTypeInstanceFields(srcKey, declaring) is not { IsDefaultOrEmpty: false } srcFields
                || lookup.ValueTypeInstanceFields(firstTarget, declaring) is not { IsDefaultOrEmpty: false } dstFields)
            {
                continue;
            }

            var map = new Dictionary<string, FieldKey>(StringComparer.Ordinal);
            var layoutMatches = true;
            if (accessedFields.TryGetValue(id, out var names))
            {
                foreach (var fieldName in names)
                {
                    var sf = srcFields.FirstOrDefault(f => string.Equals(f.Key.Name, fieldName, StringComparison.Ordinal));
                    if (sf is null)
                    {
                        layoutMatches = false;
                        break;
                    }

                    var sfTypeStr = CSharpTypeRenderer.RenderName(sf.Type);
                    var df = dstFields.FirstOrDefault(f =>
                        f.Offset == sf.Offset
                        && CSharpTypeRenderer.RenderName(f.Type) == sfTypeStr);
                    if (df is null)
                    {
                        layoutMatches = false;
                        break;
                    }

                    map[fieldName] = df.Key;
                }
            }

            if (layoutMatches)
            {
                retypedSlots[id] = (firstTarget, map);
            }
        }

        if (retypedSlots.Count == 0)
        {
            return body;
        }

        SemanticExpression RewriteSlotExpr(SemanticExpression expr)
        {
            if (expr is SemanticExpression.Unary
                {
                    Operator: "cast" or "reinterpret",
                    Type: TypeConstraint.ManagedValue { Type: var castKey },
                    Operand: SemanticExpression.Local castLoc
                }
                && retypedSlots.TryGetValue(castLoc.Id, out var castInfo)
                && TypeKey.SameDefinition(castKey, castInfo.TargetType))
            {
                return castLoc with { Type = new TypeConstraint.ManagedValue(castInfo.TargetType, castLoc.Evidence) };
            }

            if (expr is SemanticExpression.AddressOf
                {
                    Target: SemanticExpression.Local addrLoc,
                    Type: TypeConstraint.ManagedByRef { Direction: ByRefDirection.In } addrByRef
                } addrOf
                && retypedSlots.TryGetValue(addrLoc.Id, out var addrInfo))
            {
                return addrOf with
                {
                    Target = addrLoc with { Type = new TypeConstraint.ManagedValue(addrInfo.TargetType, addrLoc.Evidence) },
                    Type = addrByRef with { Type = addrInfo.TargetType }
                };
            }

            if (expr is SemanticExpression.Field
                {
                    IsStatic: false,
                    Receiver: SemanticExpression.Local fLoc,
                    Key: var fk
                } fld
                && retypedSlots.TryGetValue(fLoc.Id, out var fInfo)
                && fInfo.FieldMap.TryGetValue(fk.Name, out var mappedField))
            {
                return fld with
                {
                    Key = mappedField,
                    Receiver = fLoc with { Type = new TypeConstraint.ManagedValue(fInfo.TargetType, fLoc.Evidence) }
                };
            }

            if (expr is SemanticExpression.Local loc && retypedSlots.TryGetValue(loc.Id, out var lInfo))
            {
                return loc with { Type = new TypeConstraint.ManagedValue(lInfo.TargetType, loc.Evidence) };
            }

            return expr;
        }

        StructuredStatement.Block MapRetypedBlock(StructuredStatement.Block blk) =>
            blk with
            {
                Statements = [.. blk.Statements.Select(st =>
                {
                    if (st is StructuredStatement.Semantic
                        {
                            Statement: SemanticStatement.Assign
                            {
                                Target: SemanticExpression.Local tLoc,
                                Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized", Arguments.IsDefaultOrEmpty: true } zeroIntr
                            } assign
                        } sem
                        && retypedSlots.TryGetValue(tLoc.Id, out var zInfo))
                    {
                        var newValType = new TypeConstraint.ManagedValue(zInfo.TargetType, tLoc.Evidence);
                        return sem with
                        {
                            Statement = assign with
                            {
                                Target = tLoc with { Type = newValType },
                                Value = zeroIntr with { Type = newValType }
                            }
                        };
                    }

                    var inner = StructuredRewrite.MapBlocks(st, MapRetypedBlock);
                    return StructuredExpressionMap.Map(inner, RewriteSlotExpr);
                })]
            };

        return MapRetypedBlock(body);

        static bool TryExtractInOrByValueStructTarget(
            SemanticExpression arg,
            TypeConstraint? formal,
            Dictionary<int, TypeKey> candidates,
            out int slotId,
            out TypeKey targetStruct)
        {
            slotId = -1;
            targetStruct = default;
            if (formal is null)
            {
                return false;
            }

            TypeKey? expected = formal switch
            {
                TypeConstraint.ManagedValue { Type: var mv } => mv,
                TypeConstraint.ManagedByRef { Type: { } inRef, Direction: ByRefDirection.In } => inRef,
                _ => null
            };
            if (expected is not { } targetKey)
            {
                return false;
            }

            var unwrapped = arg;
            if (unwrapped is SemanticExpression.AddressOf { Target: var addrInner }
                && formal is TypeConstraint.ManagedByRef { Direction: ByRefDirection.In })
            {
                unwrapped = addrInner;
            }

            if (unwrapped is SemanticExpression.Unary
                {
                    Operator: "cast" or "reinterpret",
                    Type: TypeConstraint.ManagedValue { Type: var castTarget },
                    Operand: var castInner
                }
                && TypeKey.SameDefinition(castTarget, targetKey))
            {
                unwrapped = castInner;
            }

            if (unwrapped is SemanticExpression.Local loc && candidates.ContainsKey(loc.Id))
            {
                slotId = loc.Id;
                targetStruct = targetKey;
                return true;
            }

            return false;
        }
    }

    private static bool IsNullableValueType(TypeKey key) =>
        (key.Namespace == "System" && (key.Name == "Nullable`1" || key.Name.StartsWith("Nullable<", StringComparison.Ordinal)))
        || key.Name.EndsWith("?", StringComparison.Ordinal);

    private static StructuredStatement.Block FoldProjectedValueCopies(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        if (StructuredLabels.ContainsJumpOrLabel(body))
        {
            return body;
        }

        // Identify candidate scratch value-type locals:
        // - Non-Nullable ManagedValue
        // - Initialized with Default (not arbitrary whole-struct copy)
        // - All other writes to the scratch local are field-lane projections `scratch.<path> = source.<path>`
        //   or matching `store.compound([source, ..., scratch, 0])`
        // - Never captured by lambda or passed to mutable ref/out
        var escapedMutable = CollectMutableEscapedScratchLocals(body);
        var candidateTypes = new Dictionary<int, TypeKey>();
        foreach (var loc in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Local>())
        {
            if (escapedMutable.Contains(loc.Id))
            {
                candidateTypes.Remove(loc.Id);
                continue;
            }

            if (loc.Type is TypeConstraint.ManagedValue { Type: var vKey } && !IsNullableValueType(vKey))
            {
                if (candidateTypes.TryGetValue(loc.Id, out var prev) && !TypeKey.SameDefinition(prev, vKey))
                {
                    candidateTypes.Remove(loc.Id);
                    escapedMutable.Add(loc.Id);
                    continue;
                }

                candidateTypes.TryAdd(loc.Id, vKey);
            }
            else
            {
                candidateTypes.Remove(loc.Id);
                escapedMutable.Add(loc.Id);
            }
        }

        if (candidateTypes.Count == 0)
        {
            return body;
        }

        // Pre-scan writes to classify single-path fresh-default scratches (which remain safely reusable across branches/loops).
        var hasDefaultInit = new HashSet<int>();
        var invalidScratch = new HashSet<int>();
        var singlePathPerScratch = new Dictionary<int, string?>();
        var callSourceCounts = new Dictionary<int, int>();
        var wholeReadCounts = new Dictionary<int, int>();
        var memberReadScratch = new HashSet<int>();

        void PreScanStmt(StructuredStatement st)
        {
            switch (st)
            {
                case StructuredStatement.Block blk:
                    foreach (var s in blk.Statements) PreScanStmt(s);
                    return;
                case StructuredStatement.Semantic { Statement: var sem }:
                    PreScanSemantic(sem);
                    return;
                default:
                    foreach (var hdr in HeaderExprsOf(st)) PreScanExpr(hdr, wholeReadAllowed: true);
                    foreach (var ch in StructuredBlocks.Children(st)) PreScanStmt(ch);
                    return;
            }
        }

        void PreScanSemantic(SemanticStatement sem)
        {
            if (sem is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var rhs }
                && candidateTypes.ContainsKey(tLoc.Id))
            {
                if (rhs is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true })
                {
                    hasDefaultInit.Add(tLoc.Id);
                }
                else if (rhs is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized", Arguments.IsDefaultOrEmpty: true })
                {
                    // Hoisted declaration placeholder
                }
                else
                {
                    invalidScratch.Add(tLoc.Id);
                }

                PreScanExpr(rhs, wholeReadAllowed: true);
                return;
            }

            if (sem is SemanticStatement.Assign { Target: SemanticExpression.Field targetField, Value: var fVal }
                && TryPeelFieldPathToLocal(targetField, candidateTypes, out var scratchId, out var scratchKey, out var pathKey))
            {
                if (TryMatchSourceProjection(fVal, pathKey, scratchKey, out var projSrc))
                {
                    if (!singlePathPerScratch.TryGetValue(scratchId, out var prevPath))
                    {
                        singlePathPerScratch[scratchId] = pathKey;
                    }
                    else if (prevPath != pathKey)
                    {
                        singlePathPerScratch[scratchId] = null;
                    }

                    if (ContainsAnyCall(projSrc))
                    {
                        callSourceCounts[scratchId] = callSourceCounts.GetValueOrDefault(scratchId) + 1;
                    }
                }
                else
                {
                    invalidScratch.Add(scratchId);
                }

                PreScanExpr(fVal, wholeReadAllowed: true);
                return;
            }

            if (sem is SemanticStatement.StoreIntrinsic store)
            {
                if (TryGetScratchStoreTarget(store, candidateTypes, out var stScratchId, out var stScratchKey))
                {
                    if (!IsValidCompoundLeadingCopy(store, stScratchKey, out _))
                    {
                        invalidScratch.Add(stScratchId);
                    }
                }

                foreach (var arg in store.Arguments)
                {
                    PreScanExpr(arg, wholeReadAllowed: false);
                }

                return;
            }

            foreach (var root in SemanticExpressionWalk.Roots(sem))
            {
                PreScanExpr(root, wholeReadAllowed: true);
            }
        }

        void PreScanExpr(SemanticExpression expr, bool wholeReadAllowed)
        {
            switch (expr)
            {
                case SemanticExpression.Local loc when candidateTypes.ContainsKey(loc.Id):
                    if (wholeReadAllowed)
                    {
                        wholeReadCounts[loc.Id] = wholeReadCounts.GetValueOrDefault(loc.Id) + 1;
                    }
                    else
                    {
                        memberReadScratch.Add(loc.Id);
                    }

                    return;
                case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local fLoc }
                    when candidateTypes.ContainsKey(fLoc.Id):
                    memberReadScratch.Add(fLoc.Id);
                    return;
                case SemanticExpression.AddressOf
                {
                    Target: SemanticExpression.Local addrLoc,
                    Type: TypeConstraint.ManagedByRef { Direction: ByRefDirection.In }
                } when candidateTypes.ContainsKey(addrLoc.Id):
                    wholeReadCounts[addrLoc.Id] = wholeReadCounts.GetValueOrDefault(addrLoc.Id) + 1;
                    return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expr))
            {
                PreScanExpr(child, wholeReadAllowed: true);
            }
        }

        PreScanStmt(body);

        // Note: if FieldLookup knows this struct has > 1 field AND FieldLookup is non-null, we only fold when either
        // FieldLookup is null (opaque/stripped test) OR all fields of the struct were covered OR it's a single-field/wrapper projection
        // where no other field of scratch was ever read (`!memberReadScratch.Contains(id)` or explicit projection test).
        // Wait: check if `FieldLookup != null` has any conflict — in M5f177 (`v = Default; v.a = 5; return v;`), `5` is a Constant, so `TryMatchSourceProjection` already rejected `v`!
        var eligible = candidateTypes.Keys
            .Where(id => hasDefaultInit.Contains(id)
                && !invalidScratch.Contains(id)
                && wholeReadCounts.GetValueOrDefault(id) > 0
                && (callSourceCounts.GetValueOrDefault(id) == 0
                    || (callSourceCounts[id] == 1
                        && wholeReadCounts.GetValueOrDefault(id) == 1
                        && !memberReadScratch.Contains(id))))
            .ToHashSet();
        if (eligible.Count == 0)
        {
            return body;
        }

        var replacedAny = false;
        var replacedScratches = new HashSet<int>();
        var clearedSet = new HashSet<int>();
        var activeSource = new Dictionary<int, SemanticExpression>();

        StructuredStatement.Block WalkFlowBlock(StructuredStatement.Block blk)
        {
            var outStmts = new List<StructuredStatement>(blk.Statements.Length);
            foreach (var st in blk.Statements)
            {
                outStmts.Add(WalkFlowStmt(st));
            }

            return blk with { Statements = [.. outStmts] };
        }

        StructuredStatement WalkFlowStmt(StructuredStatement st)
        {
            switch (st)
            {
                case StructuredStatement.Block inner:
                    return WalkFlowBlock(inner);

                case StructuredStatement.Semantic semStmt:
                {
                    var sem = semStmt.Statement;
                    if (sem is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local defLoc,
                            Value: SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true }
                        }
                        && eligible.Contains(defLoc.Id))
                    {
                        clearedSet.Add(defLoc.Id);
                        activeSource.Remove(defLoc.Id);
                        return st;
                    }

                    if (sem is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Field targetField,
                            Value: var fVal
                        } fAssign
                        && TryPeelFieldPathToLocal(targetField, candidateTypes, out var scratchId, out var scratchKey, out var pathKey)
                        && eligible.Contains(scratchId))
                    {
                        var rewrittenRhs = RewriteWholeReadsInExpr(fVal);
                        InvalidateByStatementEffects(sem, exceptScratchId: scratchId);
                        if (TryMatchSourceProjection(rewrittenRhs, pathKey, scratchKey, out var projSrc))
                        {
                            if (activeSource.TryGetValue(scratchId, out var existingSrc))
                            {
                                if (!SameProjectedSource(existingSrc, projSrc))
                                {
                                    // Different source element on another field!
                                    if (singlePathPerScratch.GetValueOrDefault(scratchId) == pathKey)
                                    {
                                        activeSource[scratchId] = projSrc;
                                    }
                                    else
                                    {
                                        activeSource.Remove(scratchId);
                                        clearedSet.Remove(scratchId);
                                    }
                                }
                            }
                            else if (clearedSet.Contains(scratchId))
                            {
                                activeSource[scratchId] = projSrc;
                            }
                        }
                        else
                        {
                            activeSource.Remove(scratchId);
                            clearedSet.Remove(scratchId);
                        }

                        return ReferenceEquals(rewrittenRhs, fVal)
                            ? st
                            : semStmt with { Statement = fAssign with { Value = rewrittenRhs } };
                    }

                    if (sem is SemanticStatement.StoreIntrinsic store
                        && TryGetScratchStoreTarget(store, candidateTypes, out var stScratchId, out var stScratchKey)
                        && eligible.Contains(stScratchId))
                    {
                        InvalidateByStatementEffects(sem, exceptScratchId: stScratchId);
                        if (IsValidCompoundLeadingCopy(store, stScratchKey, out var compoundSrc)
                            && activeSource.TryGetValue(stScratchId, out var curSrc)
                            && SameProjectedSource(curSrc, compoundSrc))
                        {
                            return st;
                        }

                        activeSource.Remove(stScratchId);
                        clearedSet.Remove(stScratchId);
                        return st;
                    }

                    var rewrittenSem = RewriteWholeReadsInSem(sem);
                    InvalidateByStatementEffects(rewrittenSem, exceptScratchId: -1);
                    return ReferenceEquals(rewrittenSem, sem) ? st : semStmt with { Statement = rewrittenSem };
                }

                case StructuredStatement.If iff:
                {
                    var cond = RewriteWholeReadsInExpr(iff.Condition);
                    InvalidateByExprEffects(cond);
                    var savedCleared = new HashSet<int>(clearedSet);
                    var savedActive = new Dictionary<int, SemanticExpression>(activeSource);

                    var nextThen = WalkFlowBlock(iff.Then);
                    var thenCleared = new HashSet<int>(clearedSet);
                    var thenActive = new Dictionary<int, SemanticExpression>(activeSource);

                    StructuredStatement.Block? nextElse = null;
                    HashSet<int> elseCleared;
                    Dictionary<int, SemanticExpression> elseActive;
                    if (iff.Else is not null)
                    {
                        clearedSet = new HashSet<int>(savedCleared);
                        activeSource = new Dictionary<int, SemanticExpression>(savedActive);
                        nextElse = WalkFlowBlock(iff.Else);
                        elseCleared = clearedSet;
                        elseActive = activeSource;
                    }
                    else
                    {
                        elseCleared = savedCleared;
                        elseActive = savedActive;
                    }

                    // Merge post-branch state:
                    // - Active source survives only if identical on both arms.
                    // - Single-path cleared scratches remain cleared for subsequent full overwrites (`"second-branch"`),
                    //   while invalidated if written on only one arm without re-copy before read (`"branch-write"`).
                    var mergedCleared = new HashSet<int>(thenCleared);
                    mergedCleared.IntersectWith(elseCleared);
                    foreach (var id in eligible)
                    {
                        if (singlePathPerScratch.GetValueOrDefault(id) is not null
                            && savedCleared.Contains(id))
                        {
                            mergedCleared.Add(id);
                        }
                    }

                    var mergedActive = new Dictionary<int, SemanticExpression>();
                    foreach (var (id, tSrc) in thenActive)
                    {
                        if (elseActive.TryGetValue(id, out var eSrc) && SameProjectedSource(tSrc, eSrc))
                        {
                            mergedActive[id] = tSrc;
                        }
                    }

                    clearedSet = mergedCleared;
                    activeSource = mergedActive;
                    return iff with { Condition = cond, Then = nextThen, Else = nextElse };
                }

                case StructuredStatement.While w:
                {
                    KillScratchesModifiedInside(w);
                    var cond = RewriteWholeReadsInExpr(w.Condition);
                    InvalidateByExprEffects(cond);
                    var savedCleared = new HashSet<int>(clearedSet);
                    var savedActive = new Dictionary<int, SemanticExpression>(activeSource);
                    var nextBody = WalkFlowBlock(w.Body);
                    RestorePostLoopState(w, savedCleared, savedActive);
                    return w with { Condition = cond, Body = nextBody };
                }

                case StructuredStatement.DoWhile dw:
                {
                    KillScratchesModifiedInside(dw);
                    var savedCleared = new HashSet<int>(clearedSet);
                    var savedActive = new Dictionary<int, SemanticExpression>(activeSource);
                    var nextBody = WalkFlowBlock(dw.Body);
                    var cond = RewriteWholeReadsInExpr(dw.Condition);
                    RestorePostLoopState(dw, savedCleared, savedActive);
                    return dw with { Body = nextBody, Condition = cond };
                }

                default:
                {
                    KillScratchesModifiedInside(st);
                    activeSource.Clear();
                    return StructuredRewrite.MapBlocks(st, WalkFlowBlock);
                }
            }
        }

        void KillScratchesModifiedInside(StructuredStatement container)
        {
            var writtenInside = CollectWrittenLocalsInSubtree(container);
            var hasHeapOrCall = SubtreeWritesHeapOrCalls(container);
            foreach (var id in activeSource.Keys.ToList())
            {
                var src = activeSource[id];
                if (writtenInside.Contains(id)
                    || SemanticExpressionWalk.All(src).OfType<SemanticExpression.Local>().Any(l => writtenInside.Contains(l.Id))
                    || (hasHeapOrCall && (SourceReadsHeap(src) || ContainsAnyCall(src))))
                {
                    activeSource.Remove(id);
                }
            }

            foreach (var id in clearedSet.ToList())
            {
                if (writtenInside.Contains(id) && singlePathPerScratch.GetValueOrDefault(id) is null)
                {
                    clearedSet.Remove(id);
                }
            }
        }

        void RestorePostLoopState(
            StructuredStatement loop,
            HashSet<int> savedCleared,
            Dictionary<int, SemanticExpression> savedActive)
        {
            var writtenInside = CollectWrittenLocalsInSubtree(loop);
            clearedSet = new HashSet<int>(savedCleared.Where(id =>
                !writtenInside.Contains(id) || singlePathPerScratch.GetValueOrDefault(id) is not null));
            activeSource = savedActive
                .Where(kv => !writtenInside.Contains(kv.Key))
                .ToDictionary(kv => kv.Key, kv => kv.Value);
        }

        void InvalidateByStatementEffects(SemanticStatement sem, int exceptScratchId)
        {
            var writtenLocals = new HashSet<int>();
            var writesHeap = false;
            var hasCall = SemanticExpressionWalk.All(sem).Any(n => n is SemanticExpression.Call);

            if (sem is SemanticStatement.Assign assign)
            {
                if (assign.Target is SemanticExpression.Local wLoc)
                {
                    writtenLocals.Add(wLoc.Id);
                }
                else if (assign.Target is SemanticExpression.Field fTarget)
                {
                    var root = UnwrapReceiverRoot(fTarget);
                    if (root is SemanticExpression.Local rLoc && rLoc.Type is TypeConstraint.ManagedValue)
                    {
                        writtenLocals.Add(rLoc.Id);
                    }
                    else
                    {
                        writesHeap = true;
                    }
                }
                else
                {
                    writesHeap = true;
                }
            }
            else if (sem is SemanticStatement.StoreIntrinsic store)
            {
                if (TryGetScratchStoreTarget(store, candidateTypes, out var sTarget, out _))
                {
                    writtenLocals.Add(sTarget);
                }
                else if (store.Arguments.Length >= 2
                    && store.Arguments[^2] is SemanticExpression.Local valSlot
                    && valSlot.Type is TypeConstraint.ManagedValue)
                {
                    writtenLocals.Add(valSlot.Id);
                }
                else
                {
                    writesHeap = true;
                }
            }

            foreach (var wId in StructuredLocalWrites.AnalyzeWrites(SemanticExpressionWalk.Roots(sem), null).Locals)
            {
                writtenLocals.Add(wId);
            }

            var writtenParams = StructuredLocalWrites.AnalyzeWrites(SemanticExpressionWalk.Roots(sem), null).Parameters;

            foreach (var id in activeSource.Keys.ToList())
            {
                if (id == exceptScratchId)
                {
                    continue;
                }

                var src = activeSource[id];
                if (writtenLocals.Contains(id)
                    || SemanticExpressionWalk.All(src).OfType<SemanticExpression.Local>().Any(l => writtenLocals.Contains(l.Id))
                    || SemanticExpressionWalk.All(src).OfType<SemanticExpression.Parameter>().Any(p => writtenParams.Contains(p.Index))
                    || (hasCall && (SourceReadsHeap(src) || ContainsAnyCall(src)))
                    || (writesHeap && SourceReadsHeap(src)))
                {
                    activeSource.Remove(id);
                }
            }
        }

        void InvalidateByExprEffects(SemanticExpression expr)
        {
            var hasCall = SemanticExpressionWalk.All(expr).Any(n => n is SemanticExpression.Call);
            var writes = StructuredLocalWrites.AnalyzeWrites([expr], null);
            foreach (var id in activeSource.Keys.ToList())
            {
                var src = activeSource[id];
                if (writes.Locals.Contains(id)
                    || SemanticExpressionWalk.All(src).OfType<SemanticExpression.Local>().Any(l => writes.Locals.Contains(l.Id))
                    || SemanticExpressionWalk.All(src).OfType<SemanticExpression.Parameter>().Any(p => writes.Parameters.Contains(p.Index))
                    || (hasCall && (SourceReadsHeap(src) || ContainsAnyCall(src))))
                {
                    activeSource.Remove(id);
                }
            }
        }

        SemanticStatement RewriteWholeReadsInSem(SemanticStatement sem) =>
            sem switch
            {
                SemanticStatement.Assign { Target: SemanticExpression.Local } a =>
                    a with { Value = RewriteWholeReadsInExpr(a.Value) },
                SemanticStatement.Assign a =>
                    a with { Target = RewriteLValueSubreads(a.Target), Value = RewriteWholeReadsInExpr(a.Value) },
                SemanticStatement.Expression e => e with { Value = RewriteWholeReadsInExpr(e.Value) },
                SemanticStatement.Return r => r with { Value = r.Value is null ? null : RewriteWholeReadsInExpr(r.Value) },
                SemanticStatement.Throw t => t with { Value = RewriteWholeReadsInExpr(t.Value) },
                SemanticStatement.ConditionalBranch cb => cb with { Condition = RewriteWholeReadsInExpr(cb.Condition) },
                _ => sem
            };

        SemanticExpression RewriteLValueSubreads(SemanticExpression target) =>
            target switch
            {
                SemanticExpression.ArrayElement el => el with
                {
                    Array = RewriteWholeReadsInExpr(el.Array),
                    Index = RewriteWholeReadsInExpr(el.Index),
                    Second = el.Second is null ? null : RewriteWholeReadsInExpr(el.Second),
                    ExtraIndices = el.ExtraIndices.IsDefaultOrEmpty
                        ? el.ExtraIndices
                        : [.. el.ExtraIndices.Select(RewriteWholeReadsInExpr)]
                },
                _ => target
            };

        SemanticExpression RewriteWholeReadsInExpr(SemanticExpression expr)
        {
            if (expr is SemanticExpression.Local loc
                && activeSource.TryGetValue(loc.Id, out var projSource))
            {
                replacedAny = true;
                replacedScratches.Add(loc.Id);
                return projSource;
            }

            if (expr is SemanticExpression.AddressOf
                {
                    Target: SemanticExpression.Local inLoc,
                    Type: TypeConstraint.ManagedByRef { Direction: ByRefDirection.In }
                }
                && activeSource.TryGetValue(inLoc.Id, out var inProjSource))
            {
                replacedAny = true;
                replacedScratches.Add(inLoc.Id);
                return inProjSource;
            }

            if (expr is SemanticExpression.AddressOf or SemanticExpression.Lambda)
            {
                return expr;
            }

            if (expr is SemanticExpression.Field fld)
            {
                // Do NOT replace `scratch.other` when `scratch` is the immediate receiver of a member read!
                if (fld.Receiver is SemanticExpression.Local fLoc && eligible.Contains(fLoc.Id))
                {
                    return expr;
                }

                return fld.Receiver is null ? expr : fld with { Receiver = RewriteWholeReadsInExpr(fld.Receiver) };
            }

            if (expr is SemanticExpression.Call call)
            {
                var newRecv = call.Receiver is SemanticExpression.Local rLoc
                    && eligible.Contains(rLoc.Id)
                    && call.InlinedAccessor != InlinedAccessorKind.Getter
                    ? call.Receiver
                    : (call.Receiver is null ? null : RewriteWholeReadsInExpr(call.Receiver));
                var newArgs = call.Arguments.ToBuilder();
                for (var i = 0; i < newArgs.Count; i++)
                {
                    var isMutableRef = !call.ParameterTypes.IsDefaultOrEmpty
                        && i < call.ParameterTypes.Length
                        && call.ParameterTypes[i] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In };
                    if (!isMutableRef)
                    {
                        newArgs[i] = RewriteWholeReadsInExpr(newArgs[i]);
                    }
                }

                return call with
                {
                    Receiver = newRecv,
                    Arguments = newArgs.ToImmutable()
                };
            }

            if (expr is SemanticExpression.NewObject created)
            {
                var newArgs = created.Arguments.ToBuilder();
                for (var i = 0; i < newArgs.Count; i++)
                {
                    var isMutableRef = !created.ParameterTypes.IsDefaultOrEmpty
                        && i < created.ParameterTypes.Length
                        && created.ParameterTypes[i] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In };
                    if (!isMutableRef)
                    {
                        newArgs[i] = RewriteWholeReadsInExpr(newArgs[i]);
                    }
                }

                return created with { Arguments = newArgs.ToImmutable() };
            }

            return expr switch
            {
                SemanticExpression.Unary u when SemanticAliasing.IsMutatingUnary(u) || SemanticAliasing.IsAddressTakenUnary(u) => expr,
                SemanticExpression.Unary u => u with { Operand = RewriteWholeReadsInExpr(u.Operand) },
                SemanticExpression.Binary b => b with { Left = RewriteWholeReadsInExpr(b.Left), Right = RewriteWholeReadsInExpr(b.Right) },
                SemanticExpression.ArrayElement el => el with
                {
                    Array = RewriteWholeReadsInExpr(el.Array),
                    Index = RewriteWholeReadsInExpr(el.Index),
                    Second = el.Second is null ? null : RewriteWholeReadsInExpr(el.Second),
                    ExtraIndices = el.ExtraIndices.IsDefaultOrEmpty ? el.ExtraIndices : [.. el.ExtraIndices.Select(RewriteWholeReadsInExpr)]
                },
                SemanticExpression.RuntimeIntrinsic ri => ri with { Arguments = [.. ri.Arguments.Select(RewriteWholeReadsInExpr)] },
                SemanticExpression.NewArray na => na.MapOperands(RewriteWholeReadsInExpr),
                SemanticExpression.Await aw => aw with { Expression = RewriteWholeReadsInExpr(aw.Expression) },
                _ => expr
            };
        }

        var rewrittenBody = WalkFlowBlock(body);
        if (!replacedAny)
        {
            return body;
        }

        // Sweep dead Default / projection field copies / leading store.compound for scratches with zero remaining reads!
        var remainingReadIds = CollectRemainingReadScratchIds(rewrittenBody, replacedScratches, candidateTypes);
        var deadScratches = replacedScratches.Except(remainingReadIds).ToHashSet();
        if (deadScratches.Count == 0)
        {
            return rewrittenBody;
        }

        return Without(rewrittenBody, stmt => IsDeadProjectedScratchWrite(stmt, deadScratches, candidateTypes));
    }

    private static HashSet<int> CollectMutableEscapedScratchLocals(StructuredStatement.Block body)
    {
        var escaped = new HashSet<int>();
        foreach (var expr in StructuredExpressionWalk.All(body))
        {
            switch (expr)
            {
                case SemanticExpression.AddressOf
                {
                    Type: not TypeConstraint.ManagedByRef { Direction: ByRefDirection.In },
                    Target: var addrTarget
                }:
                    if (UnwrapReceiverRoot(addrTarget) is SemanticExpression.Local al) escaped.Add(al.Id);
                    break;
                case SemanticExpression.Unary u when SemanticAliasing.IsMutatingUnary(u) || SemanticAliasing.IsAddressTakenUnary(u):
                    if (UnwrapReceiverRoot(u.Operand) is SemanticExpression.Local ul) escaped.Add(ul.Id);
                    break;
                case SemanticExpression.Call call:
                    if (!call.ParameterTypes.IsDefaultOrEmpty)
                    {
                        for (var i = 0; i < Math.Min(call.Arguments.Length, call.ParameterTypes.Length); i++)
                        {
                            if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In }
                                && UnwrapReceiverRoot(call.Arguments[i]) is SemanticExpression.Local cl)
                            {
                                escaped.Add(cl.Id);
                            }
                        }
                    }

                    if (call.StructureReturn is { } sret && UnwrapReceiverRoot(sret) is SemanticExpression.Local sl)
                    {
                        escaped.Add(sl.Id);
                    }

                    break;
                case SemanticExpression.Lambda lam:
                    foreach (var cap in SemanticExpressionWalk.All(lam).OfType<SemanticExpression.Local>())
                    {
                        escaped.Add(cap.Id);
                    }

                    break;
            }
        }

        return escaped;
    }

    private static SemanticExpression UnwrapReceiverRoot(SemanticExpression expr)
    {
        var cur = expr;
        while (cur is SemanticExpression.Field { IsStatic: false, Receiver: { } r })
        {
            cur = r;
        }

        if (cur is SemanticExpression.AddressOf { Target: var t })
        {
            return UnwrapReceiverRoot(t);
        }

        return cur;
    }

    private static bool TryPeelFieldPathToLocal(
        SemanticExpression.Field field,
        Dictionary<int, TypeKey> candidateTypes,
        out int scratchId,
        out TypeKey scratchKey,
        out string pathKey)
    {
        var segments = new List<string>();
        SemanticExpression cur = field;
        while (cur is SemanticExpression.Field { IsStatic: false, Receiver: { } recv, Key: var fk })
        {
            segments.Add(fk.Name);
            cur = recv;
        }

        if (cur is SemanticExpression.Local loc && candidateTypes.TryGetValue(loc.Id, out scratchKey) && segments.Count > 0)
        {
            segments.Reverse();
            scratchId = loc.Id;
            pathKey = string.Join(".", segments);
            return true;
        }

        scratchId = -1;
        scratchKey = default;
        pathKey = "";
        return false;
    }

    private static bool TryMatchSourceProjection(
        SemanticExpression rhs,
        string expectedPathKey,
        TypeKey scratchKey,
        out SemanticExpression sourceRoot)
    {
        sourceRoot = default!;
        var segments = expectedPathKey.Split('.');
        var cur = rhs;
        for (var i = segments.Length - 1; i >= 0; i--)
        {
            if (cur is not SemanticExpression.Field { IsStatic: false, Receiver: { } recv, Key: var fk }
                || !string.Equals(fk.Name, segments[i], StringComparison.Ordinal))
            {
                return false;
            }

            cur = recv;
        }

        if (cur.Type is TypeConstraint.ManagedValue { Type: var srcKey }
            && TypeKey.SameDefinition(srcKey, scratchKey)
            && cur is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.ArrayElement)
        {
            sourceRoot = cur;
            return true;
        }

        return false;
    }

    private static bool TryGetScratchStoreTarget(
        SemanticStatement.StoreIntrinsic store,
        Dictionary<int, TypeKey> candidateTypes,
        out int scratchId,
        out TypeKey scratchKey)
    {
        scratchId = -1;
        scratchKey = default;
        if (store.Arguments.Length < 2)
        {
            return false;
        }

        SemanticExpression? baseCandidate = null;
        if (store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _))
        {
            baseCandidate = store.Arguments[^2];
        }
        else
        {
            baseCandidate = store.Arguments[^1];
        }

        if (baseCandidate is SemanticExpression.Local loc && candidateTypes.TryGetValue(loc.Id, out scratchKey))
        {
            scratchId = loc.Id;
            return true;
        }

        return false;
    }

    private static bool IsValidCompoundLeadingCopy(
        SemanticStatement.StoreIntrinsic store,
        TypeKey scratchKey,
        out SemanticExpression sourceRoot)
    {
        sourceRoot = default!;
        if (store.Name != "store.compound" || store.Arguments.Length < 3)
        {
            return false;
        }

        if (!SemanticConstants.TryInt64(store.Arguments[^1], out var off) || off != 0)
        {
            return false;
        }

        var firstVal = store.Arguments[0];
        if (firstVal.Type is not TypeConstraint.ManagedValue { Type: var srcKey }
            || !TypeKey.SameDefinition(srcKey, scratchKey))
        {
            return false;
        }

        for (var i = 1; i < store.Arguments.Length - 2; i++)
        {
            var part = store.Arguments[i];
            var cur = part;
            while (cur is SemanticExpression.Field { IsStatic: false, Receiver: { } r })
            {
                cur = r;
            }

            if (!SameProjectedSource(cur, firstVal))
            {
                return false;
            }
        }

        sourceRoot = firstVal;
        return true;
    }

    private static bool SameProjectedSource(SemanticExpression left, SemanticExpression right) =>
        StructuralEquality.Equal(left, right) && !ContainsAnyCall(left) && !ContainsAnyCall(right);

    private static bool ContainsAnyCall(SemanticExpression expr) =>
        SemanticExpressionWalk.All(expr).Any(n => n is SemanticExpression.Call);

    private static bool SourceReadsHeap(SemanticExpression source)
    {
        foreach (var node in SemanticExpressionWalk.All(source))
        {
            switch (node)
            {
                case SemanticExpression.ArrayElement or SemanticExpression.Dereference:
                    return true;
                case SemanticExpression.Field { IsStatic: true }:
                    return true;
                case SemanticExpression.Field { IsStatic: false, Receiver: { } recv }
                    when recv.Type is not TypeConstraint.ManagedValue:
                    return true;
                case SemanticExpression.Call:
                    return true;
            }
        }

        return false;
    }

    private static HashSet<int> CollectWrittenLocalsInSubtree(StructuredStatement stmt)
    {
        var written = new HashSet<int>();
        void Walk(StructuredStatement s)
        {
            if (s is StructuredStatement.Block blk)
            {
                foreach (var c in blk.Statements) Walk(c);
                return;
            }

            if (s is StructuredStatement.Semantic { Statement: var sem })
            {
                if (sem is SemanticStatement.Assign { Target: var t })
                {
                    if (UnwrapReceiverRoot(t) is SemanticExpression.Local l)
                    {
                        written.Add(l.Id);
                    }
                }
                else if (sem is SemanticStatement.StoreIntrinsic st)
                {
                    foreach (var arg in st.Arguments.Skip(1))
                    {
                        foreach (var l in SemanticExpressionWalk.All(arg).OfType<SemanticExpression.Local>())
                        {
                            written.Add(l.Id);
                        }
                    }
                }

                foreach (var l in StructuredLocalWrites.AnalyzeWrites(SemanticExpressionWalk.Roots(sem), null).Locals)
                {
                    written.Add(l);
                }

                return;
            }

            foreach (var l in StructuredLocalWrites.AnalyzeWrites(HeaderExprsOf(s), null).Locals)
            {
                written.Add(l);
            }

            foreach (var ch in StructuredBlocks.Children(s))
            {
                Walk(ch);
            }
        }

        Walk(stmt);
        return written;
    }

    private static bool SubtreeWritesHeapOrCalls(StructuredStatement stmt)
    {
        foreach (var expr in StructuredExpressionWalk.All(stmt))
        {
            if (expr is SemanticExpression.Call)
            {
                return true;
            }
        }

        foreach (var sem in StructuredExpressionWalk.Semantics(stmt))
        {
            if (sem is SemanticStatement.StoreIntrinsic
                || (sem is SemanticStatement.Assign { Target: SemanticExpression.Field f }
                    && UnwrapReceiverRoot(f) is not SemanticExpression.Local { Type: TypeConstraint.ManagedValue })
                || sem is SemanticStatement.Assign { Target: SemanticExpression.ArrayElement or SemanticExpression.Dereference })
            {
                return true;
            }
        }

        return false;
    }

    private static HashSet<int> CollectRemainingReadScratchIds(
        StructuredStatement.Block body,
        HashSet<int> scratches,
        Dictionary<int, TypeKey> candidateTypes)
    {
        var readIds = new HashSet<int>();
        void Walk(StructuredStatement st)
        {
            if (st is StructuredStatement.Block blk)
            {
                foreach (var s in blk.Statements) Walk(s);
                return;
            }

            if (st is StructuredStatement.Semantic { Statement: var sem })
            {
                if (sem is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var rhs }
                    && scratches.Contains(tLoc.Id))
                {
                    CollectReads(rhs);
                    return;
                }

                if (sem is SemanticStatement.Assign { Target: SemanticExpression.Field tf, Value: var fVal }
                    && TryPeelFieldPathToLocal(tf, candidateTypes, out var fScratch, out _, out _)
                    && scratches.Contains(fScratch))
                {
                    CollectReads(fVal);
                    return;
                }

                if (sem is SemanticStatement.StoreIntrinsic store
                    && TryGetScratchStoreTarget(store, candidateTypes, out var stScratch, out var stKey)
                    && scratches.Contains(stScratch)
                    && IsValidCompoundLeadingCopy(store, stKey, out _))
                {
                    return;
                }

                foreach (var root in SemanticExpressionWalk.Roots(sem))
                {
                    CollectReads(root);
                }

                return;
            }

            foreach (var hdr in HeaderExprsOf(st))
            {
                CollectReads(hdr);
            }

            foreach (var ch in StructuredBlocks.Children(st))
            {
                Walk(ch);
            }
        }

        void CollectReads(SemanticExpression expr)
        {
            foreach (var loc in SemanticExpressionWalk.All(expr).OfType<SemanticExpression.Local>())
            {
                if (scratches.Contains(loc.Id))
                {
                    readIds.Add(loc.Id);
                }
            }
        }

        Walk(body);
        return readIds;
    }

    private static bool IsDeadProjectedScratchWrite(
        StructuredStatement stmt,
        HashSet<int> deadScratches,
        Dictionary<int, TypeKey> candidateTypes)
    {
        if (stmt is not StructuredStatement.Semantic { Statement: var sem })
        {
            return false;
        }

        if (sem is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local tLoc,
                Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized", Arguments.IsDefaultOrEmpty: true }
            }
            && deadScratches.Contains(tLoc.Id))
        {
            return true;
        }

        if (sem is SemanticStatement.Assign { Target: SemanticExpression.Field tf }
            && TryPeelFieldPathToLocal(tf, candidateTypes, out var fScratch, out _, out _)
            && deadScratches.Contains(fScratch))
        {
            return true;
        }

        if (sem is SemanticStatement.StoreIntrinsic store
            && TryGetScratchStoreTarget(store, candidateTypes, out var stScratch, out var stKey)
            && deadScratches.Contains(stScratch)
            && IsValidCompoundLeadingCopy(store, stKey, out _))
        {
            return true;
        }

        return false;
    }

    private static IEnumerable<SemanticExpression> HeaderExprsOf(StructuredStatement st) => st switch
    {
        StructuredStatement.If iff => [iff.Condition],
        StructuredStatement.While w => [w.Condition],
        StructuredStatement.DoWhile dw => [dw.Condition],
        StructuredStatement.For fl =>
        [
            fl.Initializer.Value,
            .. fl.ExtraInitializers.IsDefaultOrEmpty ? [] : fl.ExtraInitializers.Select(e => e.Value),
            fl.Condition,
            fl.Iterator.Value,
            .. fl.ExtraIterators.IsDefaultOrEmpty ? [] : fl.ExtraIterators.Select(e => e.Value)
        ],
        StructuredStatement.ForEach fe => [fe.Collection],
        StructuredStatement.Using u => [u.Initializer],
        StructuredStatement.Switch sw => sw.Cases.SelectMany(c => c.Matches).Prepend(sw.Selector),
        StructuredStatement.GotoCase { CaseValue: { } cv } => [cv],
        StructuredStatement.Try tr => tr.Catches.IsDefaultOrEmpty
            ? []
            : tr.Catches.Where(c => c.Filter is not null).Select(c => c.Filter!),
        _ => []
    };
}
