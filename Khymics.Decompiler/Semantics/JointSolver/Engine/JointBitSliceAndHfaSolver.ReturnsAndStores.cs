using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static partial class JointBitSliceAndHfaSolver
{
    private static bool HasLiveSplatUses(SemanticMethod current, SemanticMethod initial)
    {
        var currentReads = new HashSet<int>();
        var currentHasInlineSplat = false;
        foreach (var st in current.Blocks.SelectMany(b => b.Statements))
        {
            if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var rhs })
            {
                foreach (var n in SemanticExpressionWalk.All(rhs))
                {
                    if (n is SemanticExpression.Local l)
                    {
                        currentReads.Add(l.Id);
                    }
                    else if (n is SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat" or "arm64.dup" } && !ReferenceEquals(n, rhs))
                    {
                        currentHasInlineSplat = true;
                    }
                }

                continue;
            }

            foreach (var root in SemanticExpressionWalk.Roots(st))
            {
                foreach (var n in SemanticExpressionWalk.All(root))
                {
                    if (n is SemanticExpression.Local l)
                    {
                        currentReads.Add(l.Id);
                    }
                    else if (n is SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat" or "arm64.dup" })
                    {
                        currentHasInlineSplat = true;
                    }
                }
            }
        }

        if (currentHasInlineSplat)
        {
            return true;
        }

        var initialReads = new HashSet<int>();
        foreach (var st in initial.Blocks.SelectMany(b => b.Statements))
        {
            if (st is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var rhs })
            {
                foreach (var l in SemanticExpressionWalk.All(rhs).OfType<SemanticExpression.Local>())
                {
                    initialReads.Add(l.Id);
                }

                continue;
            }

            foreach (var root in SemanticExpressionWalk.Roots(st))
            {
                foreach (var l in SemanticExpressionWalk.All(root).OfType<SemanticExpression.Local>())
                {
                    initialReads.Add(l.Id);
                }
            }
        }

        foreach (var blk in current.Blocks)
        {
            for (var i = 0; i < blk.Statements.Length; i++)
            {
                if (blk.Statements[i] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local splatLoc,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat" or "arm64.dup" }
                    })
                {
                    if (currentReads.Contains(splatLoc.Id)
                        || (!initialReads.Contains(splatLoc.Id) && i == blk.Statements.Length - 1))
                    {
                        return true;
                    }
                }
            }
        }

        return false;
    }

    private static bool IsRedundantHighWordAfterWholeFieldAssign(
        SemanticMethod method,
        SemanticBlock currentBlock,
        IList<SemanticStatement> currentStmts,
        int storeIdx,
        SemanticExpression storeBase,
        long lowFieldOffset,
        SemanticExpression aggExpr,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        if (lookup is null || lowFieldOffset < 0)
        {
            return false;
        }

        var ownerOpt = storeBase.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } r } => (TypeKey?)r,
            TypeConstraint.ManagedValue { Type: var v } => v,
            _ => null
        };
        if (ownerOpt is not { } owner
            || lookup.FindInstanceField(owner, lowFieldOffset, context) is not { Key: var targetFieldKey })
        {
            return false;
        }

        bool IsMatchingWholeAssign(SemanticStatement st) =>
            st is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { IsStatic: false, Receiver: { } fRecv, Key: var fk },
                Value: var val
            }
            && fk.Name == targetFieldKey.Name
            && SemanticDefinitions.StructurallyEqual(fRecv, storeBase)
            && SemanticDefinitions.StructurallyEqual(val, aggExpr);

        bool Interferes(SemanticStatement st)
        {
            var wr = IsPureLaneReadAssign(st, out var laneTgtId)
                ? new SemanticVariableWrites([laneTgtId], [], false)
                : SemanticVariableWrites.Of(st);
            if (SemanticExpressionWalk.All(storeBase).Any(n =>
                    (n is SemanticExpression.Local l && wr.Locals.Contains(l.Id))
                    || (n is SemanticExpression.Parameter p && wr.Parameters.Contains(p.Index)))
                || SemanticExpressionWalk.All(aggExpr).Any(n =>
                    (n is SemanticExpression.Local l && wr.Locals.Contains(l.Id))
                    || (n is SemanticExpression.Parameter p && wr.Parameters.Contains(p.Index))))
            {
                return true;
            }

            if (st is SemanticStatement.StoreIntrinsic or SemanticStatement.MemoryFence)
            {
                return true;
            }

            if (st is SemanticStatement.Assign { Target: SemanticExpression.Field or SemanticExpression.ArrayElement })
            {
                return true;
            }

            return SemanticExpressionWalk.All(st).Any(n => n is SemanticExpression.Call);
        }

        for (var k = storeIdx - 1; k >= 0; k--)
        {
            if (IsMatchingWholeAssign(currentStmts[k]))
            {
                return true;
            }

            if (Interferes(currentStmts[k]))
            {
                return false;
            }
        }

        // 检查唯一前驱块末尾（`AHighWordStoreAfterAWholeFieldAssignInTheBlockBeforeIsDropped`）
        if (currentBlock.Id == method.EntryBlockId)
        {
            return false;
        }

        var preds = new List<SemanticBlock>();
        foreach (var blk in method.Blocks)
        {
            if (blk.ExceptionSuccessors.Contains(currentBlock.Id))
            {
                return false;
            }

            if (!blk.Statements.IsDefaultOrEmpty)
            {
                var last = blk.Statements[^1];
                var targets = last switch
                {
                    SemanticStatement.Branch br => br.TargetBlock == currentBlock.Id,
                    SemanticStatement.ConditionalBranch cbr => cbr.TrueBlock == currentBlock.Id || cbr.FalseBlock == currentBlock.Id,
                    _ => false
                };
                if (targets)
                {
                    preds.Add(blk);
                }
            }
        }

        if (preds.Count != 1)
        {
            return false;
        }

        var predStmts = preds[0].Statements;
        for (var k = predStmts.Length - 1; k >= 0; k--)
        {
            if (predStmts[k] is SemanticStatement.Branch or SemanticStatement.ConditionalBranch or SemanticStatement.IndirectBranch)
            {
                continue;
            }

            if (IsMatchingWholeAssign(predStmts[k]))
            {
                return true;
            }

            if (Interferes(predStmts[k]))
            {
                return false;
            }
        }

        return false;
    }

    private static SemanticExpression? TryMatchSameValueLanes(
        SemanticExpression rLo,
        SemanticExpression rHi,
        TypeKey structKey,
        ImmutableArray<SemanticStatement> blockStmts,
        int stmtIdx,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int laneBytes)
    {
        var dLo = rLo is SemanticExpression.Local l0 && singleDefs.TryGetValue(l0.Id, out var d0) && d0 is not SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" } ? d0 : rLo;
        var dHi = rHi is SemanticExpression.Local l1 && singleDefs.TryGetValue(l1.Id, out var d1) && d1 is not SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" } ? d1 : rHi;

        // 1) 同块前序刚构造出 `cLoc = new T(a0, a1)` 且两路完全匹配 `[rLo, rHi]`（ConstructedValueTypeInLambdaDropsTheRegisterLanePack）
        for (var k = stmtIdx - 1; k >= 0; k--)
        {
            var prev = blockStmts[k];
            if (prev is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local cLoc,
                    Value: SemanticExpression.NewObject { ObjectType: var cType, Arguments: [var a0, var a1] }
                }
                && TypeKey.SameDefinition(cType, structKey)
                && SemanticDefinitions.StructurallyEqual(a0, rLo)
                && SemanticDefinitions.StructurallyEqual(a1, rHi))
            {
                return cLoc.Type is TypeConstraint.ManagedValue
                    ? cLoc
                    : cLoc with { Type = new TypeConstraint.ManagedValue(structKey, cLoc.Evidence) };
            }

            var wr = SemanticVariableWrites.Of(prev);
            if (SemanticExpressionWalk.All(rLo).Concat(SemanticExpressionWalk.All(rHi)).Any(n =>
                    (n is SemanticExpression.Local l && wr.Locals.Contains(l.Id))
                    || (n is SemanticExpression.Parameter p && wr.Parameters.Contains(p.Index))))
            {
                break;
            }
        }

        // 2) `out` 或多定义局部 `wLoc : val T`：低字就是 `wLoc`（且在当前块未刚被赋以引用对象），高字是 `load.register_lane(wLoc, 1)` 或其偏移 8 唯一字段
        if (rLo is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var wVt } } wLoc
            && TypeKey.SameDefinition(wVt, structKey)
            && !IsAssignedReferenceBefore(blockStmts, stmtIdx, wLoc.Id))
        {
            if (dHi is SemanticExpression.RuntimeIntrinsic
                {
                    Name: RegisterLanes.Load or "load.compound_part",
                    Arguments: [var hiSrc, var hiIdxArg, ..]
                }
                && SemanticConstants.TryInt64(hiIdxArg, out var hiLane) && hiLane == 1
                && SemanticDefinitions.StructurallyEqual(hiSrc, wLoc))
            {
                return wLoc;
            }

            var twoFields = ResolveTwoWordStructFields(structKey, lookup, context, laneBytes);
            if (twoFields is var (f0, f1)
                && f0.Offset == 0 && f1.Offset == laneBytes
                && IsOwnMemberRead(dHi, wLoc, f1.Key.Name))
            {
                return wLoc;
            }
        }

        // 3) 两格都读取同一 `uLoc : val T` 各自对应偏移上的自身字段或同名 getter（UniqueLocalMentionedByLanesDropsTheRegisterLanePack）
        if (ResolveTwoWordStructFields(structKey, lookup, context, laneBytes) is var (p0, p1)
            && p0.Offset == 0 && p1.Offset == laneBytes
            && TryExtractOwnMemberReceiver(dLo, p0.Key.Name, out var recv0)
            && TryExtractOwnMemberReceiver(dHi, p1.Key.Name, out var recv1)
            && SemanticDefinitions.StructurallyEqual(recv0, recv1)
            && recv0.Type is TypeConstraint.ManagedValue { Type: var uVt }
            && TypeKey.SameDefinition(uVt, structKey)
            && !EvaluationEffects.AnyObservable(recv0))
        {
            return recv0;
        }

        return null;

        static bool IsAssignedReferenceBefore(ImmutableArray<SemanticStatement> stmts, int upto, int localId)
        {
            for (var k = upto - 1; k >= 0; k--)
            {
                if (stmts[k] is SemanticStatement.Assign { Target: SemanticExpression.Local t, Value: var v } && t.Id == localId)
                {
                    return v.Type is TypeConstraint.ManagedReference;
                }
            }

            return false;
        }

        static bool IsOwnMemberRead(SemanticExpression expr, SemanticExpression expectedRecv, string memberName) =>
            TryExtractOwnMemberReceiver(expr, memberName, out var r) && SemanticDefinitions.StructurallyEqual(r, expectedRecv);

        static bool TryExtractOwnMemberReceiver(SemanticExpression expr, string memberName, out SemanticExpression receiver)
        {
            receiver = default!;
            var cur = expr;
            while (cur is SemanticExpression.Unary
                {
                    Operator: "cast" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert",
                    Operand: var inner
                })
            {
                cur = inner;
            }

            if (cur is SemanticExpression.Field { IsStatic: false, Receiver: { } fRecv, Key.Name: var fn }
                && string.Equals(fn, memberName, StringComparison.Ordinal))
            {
                receiver = fRecv;
                return true;
            }

            if (cur is SemanticExpression.Call { Receiver: { } cRecv, Arguments.IsDefaultOrEmpty: true, Method: { Name: var mn } }
                && string.Equals(mn, "get_" + memberName, StringComparison.Ordinal))
            {
                receiver = cRecv;
                return true;
            }

            return false;
        }
    }

    private static (ValueTypeField First, ValueTypeField Second)? ResolveTwoWordStructFields(
        TypeKey structKey,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int laneBytes)
    {
        if (lookup.ValueTypeInstanceFields(structKey, context) is { Length: 2 } direct)
        {
            var ordered = direct.OrderBy(f => f.Offset).ToArray();
            return (ordered[0], ordered[1]);
        }

        var spans = BitSliceAlgebra.ResolveValueTypeFieldSpans(structKey, lookup, context, laneBytes);
        return spans.Length == 2
            ? (new ValueTypeField(spans[0].Field, spans[0].Offset, spans[0].Type),
                new ValueTypeField(spans[1].Field, spans[1].Offset, spans[1].Type))
            : null;
    }

    private static IEnumerable<SemanticExpression> WalkNonLambdaExpressions(SemanticStatement statement)
    {
        var insideLambda = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        foreach (var node in SemanticExpressionWalk.All(statement))
        {
            if (node is SemanticExpression.Lambda lam)
            {
                insideLambda.Add(lam);
                foreach (var st in lam.BodyStatements)
                {
                    foreach (var sub in SemanticExpressionWalk.All(st))
                    {
                        insideLambda.Add(sub);
                    }
                }
            }
        }

        foreach (var node in SemanticExpressionWalk.All(statement))
        {
            if (!insideLambda.Contains(node))
            {
                yield return node;
            }
        }
    }

    private static ImmutableArray<SemanticStatement>? TryDecomposeSingleRegisterBitfields(
        SemanticExpression bitPack,
        SemanticExpression.Local target,
        TypeConstraint.ManagedValue structType,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        int laneBytes,
        EvidenceSet evidence)
    {
        if (lookup.UnboxedInstanceSize(structType.Type, context) is not (> 0 and <= 8 and var structBytes))
        {
            return null;
        }

        var pieces = new List<(int Offset, int Width, SemanticExpression Value)>();
        if (!CollectRange(bitPack, 0, structBytes))
        {
            return null;
        }

        var assigns = ImmutableArray.CreateBuilder<SemanticStatement>(pieces.Count + 1);
        assigns.Add(new SemanticStatement.Assign(target, new SemanticExpression.RuntimeIntrinsic("Default", [], structType, evidence), evidence));
        foreach (var piece in pieces.OrderBy(p => p.Offset))
        {
            if (lookup.FindInstanceField(structType.Type, piece.Offset, context) is not { } field
                || UnifiedMemoryFacts.FieldByteWidth(field.Type, lookup, context, laneBytes) != piece.Width)
            {
                return null;
            }

            var val = TypeConstraintShape.Same(piece.Value.Type, field.Type)
                ? piece.Value
                : new SemanticExpression.Unary("cast", piece.Value, field.Type, piece.Value.Evidence);
            assigns.Add(new SemanticStatement.Assign(
                new SemanticExpression.Field(field.Key, target, false, field.Type, evidence),
                val,
                evidence));
        }

        return assigns.Count > 1 ? assigns.ToImmutable() : null;

        bool CollectRange(SemanticExpression expr, int start, int length)
        {
            if (length <= 0)
            {
                return true;
            }

            var cur = expr is SemanticExpression.Local loc && definitions.TryGetValue(loc.Id, out var d) ? d : expr;
            if (cur is SemanticExpression.RuntimeIntrinsic
                {
                    Name: ("arm64.bfi" or "arm64.bfxil") and var intrName,
                    Arguments: [var old, var src, var lsbArg, var widthArg]
                }
                && SemanticConstants.TryInt64(lsbArg, out var lsb)
                && SemanticConstants.TryInt64(widthArg, out var bitW)
                && lsb >= 0 && lsb % 8 == 0 && bitW > 0 && bitW % 8 == 0)
            {
                var insStart = intrName == "arm64.bfxil" ? 0 : (int)(lsb / 8);
                var insLen = (int)(bitW / 8);
                var srcExpr = intrName == "arm64.bfxil" && lsb > 0
                    ? new SemanticExpression.Binary(">>u", src, lsbArg, src.Type, cur.Evidence)
                    : src;
                if (insStart == start && insLen <= length)
                {
                    pieces.Add((start, insLen, srcExpr));
                    return CollectRange(old, start + insLen, length - insLen);
                }

                if (insStart > start && insStart + insLen == start + length)
                {
                    pieces.Add((insStart, insLen, srcExpr));
                    return CollectRange(old, start, insStart - start);
                }
            }

            if (cur is SemanticExpression.Binary { Operator: "<<" or "shl", Left: var shVal, Right: var shAmt }
                && SemanticConstants.TryInt64(shAmt, out var shBits)
                && shBits >= 0 && shBits % 8 == 0
                && (int)(shBits / 8) == start)
            {
                pieces.Add((start, length, shVal));
                return true;
            }

            if (start == 0 && SemanticConstants.TryInt64(cur, out var z) && z == 0)
            {
                return true;
            }

            return false;
        }
    }

    private static bool IsPureLaneReadAssign(SemanticStatement st, out int targetLocalId)
    {
        if (st is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local loc,
                Value: SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Load or "load.compound_part" }
            })
        {
            targetLocalId = loc.Id;
            return true;
        }

        targetLocalId = -1;
        return false;
    }

    private static IReadOnlyDictionary<int, SemanticExpression> UnboxDefinitions(IReadOnlyDictionary<int, SemanticExpression> singleDefs)
    {
        Dictionary<int, SemanticExpression>? copy = null;
        foreach (var (id, val) in singleDefs)
        {
            if (val is SemanticExpression.Unary { Operator: "box", Operand: var inner })
            {
                copy ??= new Dictionary<int, SemanticExpression>(singleDefs);
                copy[id] = inner;
            }
        }

        return copy ?? singleDefs;
    }

    private static bool HasAnyStatementDifference(SemanticMethod before, SemanticMethod after)
    {
        if (before.Blocks.Count != after.Blocks.Count)
        {
            return true;
        }

        for (var b = 0; b < before.Blocks.Count; b++)
        {
            var b1 = before.Blocks[b];
            var b2 = after.Blocks[b];
            if (b1.Id != b2.Id || b1.Statements.Length != b2.Statements.Length)
            {
                return true;
            }

            for (var s = 0; s < b1.Statements.Length; s++)
            {
                if (!Equals(b1.Statements[s], b2.Statements[s]))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static IAbiLayoutClassifier CreateFallbackAbiClassifier(IInstanceFieldLookup lookup, SemanticMethod method) =>
        new FallbackAbiClassifier(lookup, TargetAbiDescriptor.For(method.Abi).Abi, method.Method.DeclaringType);

    private static IValueTypePartLookup? CreateFallbackPartLookup(IInstanceFieldLookup? lookup) =>
        lookup is null ? null : new FallbackPartLookup(lookup);

    private sealed class FallbackAbiClassifier(IInstanceFieldLookup lookup, TargetAbi abiSpec, TypeKey context) : IAbiLayoutClassifier
    {
        public Disassembly.Aapcs64Type Classify(TypeConstraint type) =>
            TryClassifyValueTypeReturn(type) ?? Disassembly.Aapcs64Type.Pointer;

        public Disassembly.Aapcs64Type? TryClassifyValueTypeReturn(TypeConstraint type)
        {
            if (type is not TypeConstraint.ManagedValue { Type: var vt }
                || lookup.IsValueType(vt, context) == false
                || lookup.UnboxedInstanceSize(vt, context) is not (> 0 and var size))
            {
                return null;
            }

            if (size is 4 or 8 or 12 or 16
                && lookup.ValueTypeInstanceFields(vt, context) is { Length: >= 1 and <= 4 } members)
            {
                if (members.All(m => m.Type is TypeConstraint.Float { Width: 32 }) && members.Length * 4 == size)
                {
                    return Disassembly.Aapcs64Type.Hfa(Disassembly.Aapcs64TypeKind.Float32, members.Length);
                }

                if (members.All(m => m.Type is TypeConstraint.Float { Width: 64 }) && members.Length * 8 == size)
                {
                    return Disassembly.Aapcs64Type.Hfa(Disassembly.Aapcs64TypeKind.Float64, members.Length);
                }
            }

            return Metadata.ValueTypeAbiLayout.For(abiSpec).FromUnboxedSize(size);
        }
    }

    private sealed class FallbackPartLookup(IInstanceFieldLookup lookup) : IValueTypePartLookup, IInstanceFieldLookup
    {
        public InstanceFieldBinding? FindInstanceField(TypeKey owner, long offset, TypeKey? contextDeclaringType = null) =>
            lookup.FindInstanceField(owner, offset, contextDeclaringType);

        public bool? IsValueType(TypeKey owner, TypeKey? contextDeclaringType = null) =>
            lookup.IsValueType(owner, contextDeclaringType);

        public int? UnboxedInstanceSize(TypeKey owner, TypeKey? contextDeclaringType = null) =>
            lookup.UnboxedInstanceSize(owner, contextDeclaringType);

        public ImmutableArray<ValueTypeField>? ValueTypeInstanceFields(TypeKey owner, TypeKey? contextDeclaringType = null) =>
            lookup.ValueTypeInstanceFields(owner, contextDeclaringType);

        public InstanceFieldBinding? FindInstanceFieldByLayoutIndex(TypeKey owner, int index, TypeKey? contextDeclaringType = null)
        {
            if (lookup.ValueTypeInstanceFields(owner, contextDeclaringType) is { } fields)
            {
                var ordered = fields.OrderBy(f => f.Offset).ToArray();
                return index >= 0 && index < ordered.Length
                    ? new InstanceFieldBinding(ordered[index].Key, ordered[index].Type)
                    : null;
            }

            return null;
        }
    }
}
