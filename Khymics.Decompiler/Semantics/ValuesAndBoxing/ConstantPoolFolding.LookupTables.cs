using System.Buffers.Binary;
using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public static partial class ConstantPoolFolding
{
    private readonly record struct IndexUpperBound(SemanticExpression Index, int MaxValue);

    private static bool IsLookupTableReadOnly(IConstantMemoryReader memory, ulong address, int size)
    {
        var method = memory.GetType().GetMethod(nameof(IConstantMemoryReader.IsReadOnly), [typeof(ulong), typeof(int)]);
        return method is null || method.DeclaringType == typeof(IConstantMemoryReader)
            ? true
            : memory.IsReadOnly(address, size);
    }

    private static Dictionary<int, List<IndexUpperBound>> CollectBlockUpperBounds(
        SemanticMethod method,
        out Dictionary<int, List<int>> reachablePredecessors)
    {
        var blocksById = method.Blocks.ToDictionary(b => b.Id);
        var blockIds = blocksById.Keys.ToHashSet();
        var registry = SemanticReachability.CurrentRegistry;

        IEnumerable<int> Outgoing(SemanticBlock block)
        {
            foreach (var succ in SemanticReachability.StatementSuccessors(block))
            {
                yield return succ;
            }

            if (registry is not null
                && block.Statements.Any(s => s is SemanticStatement.IndirectBranch)
                && SemanticJumpTables.Targets(block, registry, blockIds) is { Count: > 0 } jtTargets)
            {
                foreach (var jtTarget in jtTargets)
                {
                    yield return jtTarget;
                }
            }
        }

        var reachable = new HashSet<int>();
        var worklist = new Stack<int>();
        worklist.Push(method.EntryBlockId);
        while (worklist.TryPop(out var cur))
        {
            if (!reachable.Add(cur) || !blocksById.TryGetValue(cur, out var blk))
            {
                continue;
            }

            foreach (var succ in Outgoing(blk))
            {
                worklist.Push(succ);
            }
        }

        reachablePredecessors = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            if (!reachable.Contains(block.Id))
            {
                continue;
            }

            foreach (var succ in Outgoing(block))
            {
                if (!reachablePredecessors.TryGetValue(succ, out var list))
                {
                    reachablePredecessors[succ] = list = [];
                }

                list.Add(block.Id);
            }
        }

        var direct = new Dictionary<int, List<IndexUpperBound>>();
        foreach (var block in method.Blocks)
        {
            if (!reachable.Contains(block.Id)
                || block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch)
            {
                continue;
            }

            if (ExtractUnsignedUpperBound(branch.Condition, onTrueEdge: true) is { } trueBound
                && reachablePredecessors.TryGetValue(branch.TrueBlock, out var tPreds) && tPreds.Count == 1)
            {
                (direct.TryGetValue(branch.TrueBlock, out var list) ? list : direct[branch.TrueBlock] = []).Add(trueBound);
            }

            if (ExtractUnsignedUpperBound(branch.Condition, onTrueEdge: false) is { } falseBound
                && reachablePredecessors.TryGetValue(branch.FalseBlock, out var fPreds) && fPreds.Count == 1)
            {
                (direct.TryGetValue(branch.FalseBlock, out var list) ? list : direct[branch.FalseBlock] = []).Add(falseBound);
            }
        }

        // Propagate bounds one hop along single-predecessor unconditional fallthrough chains (e.g. B1 -> B3 where B3 sets tableA).
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var block in method.Blocks)
            {
                if (!reachable.Contains(block.Id)
                    || !reachablePredecessors.TryGetValue(block.Id, out var preds)
                    || preds.Count != 1
                    || !direct.TryGetValue(preds[0], out var parentBounds)
                    || !blocksById.TryGetValue(preds[0], out var predBlk))
                {
                    continue;
                }

                // Only propagate if predBlk doesn't reassign any local inside the bound's index expression.
                var overwrittenLocals = predBlk.Statements
                    .OfType<SemanticStatement.Assign>()
                    .Select(a => a.Target)
                    .OfType<SemanticExpression.Local>()
                    .Select(l => l.Id)
                    .ToHashSet();

                foreach (var b in parentBounds)
                {
                    if (SemanticExpressionWalk.All(b.Index).OfType<SemanticExpression.Local>().Any(l => overwrittenLocals.Contains(l.Id)))
                    {
                        continue;
                    }

                    var curList = direct.TryGetValue(block.Id, out var existing) ? existing : direct[block.Id] = [];
                    if (!curList.Any(e => e.MaxValue == b.MaxValue && SemanticDefinitions.StructurallyEqual(e.Index, b.Index)))
                    {
                        curList.Add(b);
                        changed = true;
                    }
                }
            }
        }

        return direct;
    }

    private static void SinkSharedBoundedTableLoads(
        SemanticMethod method,
        Dictionary<int, List<IndexUpperBound>> upperBounds,
        Dictionary<int, List<int>> reachablePredecessors,
        IConstantMemoryReader memory,
        IAbiLayoutClassifier? abi,
        IInstanceFieldLookup? fields,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, SemanticBlock> rewritten,
        ref int folded)
    {
        var blocksById = method.Blocks.ToDictionary(b => b.Id);
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, fields, abi);
        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, fields);

        foreach (var joinBlock in method.Blocks)
        {
            if (!reachablePredecessors.TryGetValue(joinBlock.Id, out var preds)
                || preds.Count < 2
                || joinBlock.Statements.IsDefaultOrEmpty
                || joinBlock.Statements[0] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local resultLocal,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: var loadName } sharedLoad
                } sharedAssign
                || !IsRodataLoad(loadName, allowCompound: false))
            {
                continue;
            }

            var perPredFolded = new List<(int PredId, SemanticExpression FoldedValue)>(preds.Count);
            var allPredsFolded = true;

            foreach (var predId in preds)
            {
                var predBlock = rewritten.GetValueOrDefault(predId, blocksById[predId]);
                if (!predBlock.ExceptionSuccessors.SequenceEqual(joinBlock.ExceptionSuccessors)
                    || predBlock.Statements.LastOrDefault() is not SemanticStatement.Branch { TargetBlock: var tb }
                    || tb != joinBlock.Id
                    || !upperBounds.TryGetValue(predId, out var predBounds)
                    || predBounds.Count == 0)
                {
                    allPredsFolded = false;
                    break;
                }

                var predDefs = new Dictionary<int, SemanticExpression>(definitions);
                foreach (var pst in predBlock.Statements)
                {
                    if (pst is SemanticStatement.Assign { Target: SemanticExpression.Local pl, Value: var pv })
                    {
                        predDefs[pl.Id] = pv;
                    }
                }

                if (TryFoldBoundedRodataLoad(
                        sharedLoad,
                        resultLocal,
                        resultLocal.Type,
                        predBounds,
                        memory,
                        fields,
                        pointerSize,
                        coreLib,
                        predDefs) is not { } foldedForPred)
                {
                    allPredsFolded = false;
                    break;
                }

                perPredFolded.Add((predId, foldedForPred));
            }

            if (!allPredsFolded)
            {
                continue;
            }

            foreach (var (predId, foldedVal) in perPredFolded)
            {
                var predBlock = rewritten.GetValueOrDefault(predId, blocksById[predId]);
                var predStmts = predBlock.Statements.Insert(
                    predBlock.Statements.Length - 1,
                    new SemanticStatement.Assign(resultLocal, foldedVal, sharedAssign.Evidence));
                rewritten[predId] = predBlock with { Statements = predStmts };
                folded++;
            }

            var curJoin = rewritten.GetValueOrDefault(joinBlock.Id, joinBlock);
            rewritten[joinBlock.Id] = curJoin with { Statements = curJoin.Statements.RemoveAt(0) };
        }
    }

    private static IndexUpperBound? ExtractUnsignedUpperBound(SemanticExpression condition, bool onTrueEdge)
    {
        if (condition is SemanticExpression.Unary { Operator: "!", Operand: var inner })
        {
            return ExtractUnsignedUpperBound(inner, !onTrueEdge);
        }

        if (onTrueEdge && condition is SemanticExpression.Binary { Operator: "&&" or "&", Left: var andL, Right: var andR })
        {
            if (IsNonNegativeCheck(andL, out var nonNegA) && ExtractSignedUpperBound(andR, nonNegA) is { } sbA)
            {
                return sbA;
            }

            if (IsNonNegativeCheck(andR, out var nonNegB) && ExtractSignedUpperBound(andL, nonNegB) is { } sbB)
            {
                return sbB;
            }
        }

        if (!onTrueEdge && condition is SemanticExpression.Binary { Operator: "||" or "|", Left: var orL, Right: var orR })
        {
            var negL = new SemanticExpression.Unary("!", orL, orL.Type, orL.Evidence);
            var negR = new SemanticExpression.Unary("!", orR, orR.Type, orR.Evidence);
            if (IsNonNegativeCheck(negL, out var nonNegOrA) && ExtractSignedUpperBound(negR, nonNegOrA) is { } sbOrA)
            {
                return sbOrA;
            }

            if (IsNonNegativeCheck(negR, out var nonNegOrB) && ExtractSignedUpperBound(negL, nonNegOrB) is { } sbOrB)
            {
                return sbOrB;
            }
        }

        if (condition is not SemanticExpression.Binary { Operator: var op, Left: var left, Right: var right })
        {
            return null;
        }

        var effectiveOp = onTrueEdge ? op : op switch
        {
            ">" => "<=",
            ">u" => "<=u",
            ">=" => "<",
            ">=u" => "<u",
            "<" => ">=",
            "<u" => ">=u",
            "<=" => ">",
            "<=u" => ">u",
            _ => null
        };
        if (effectiveOp is null)
        {
            return null;
        }

        SemanticExpression idx;
        long limit;
        bool inclusive;
        if (SemanticConstants.TryInt64(right, out limit))
        {
            idx = left;
            if (effectiveOp is "<" or "<u")
            {
                inclusive = false;
            }
            else if (effectiveOp is "<=" or "<=u")
            {
                inclusive = true;
            }
            else
            {
                return null;
            }
        }
        else if (SemanticConstants.TryInt64(left, out limit))
        {
            idx = right;
            if (effectiveOp is ">" or ">u")
            {
                inclusive = false;
            }
            else if (effectiveOp is ">=" or ">=u")
            {
                inclusive = true;
            }
            else
            {
                return null;
            }
        }
        else
        {
            return null;
        }

        var maxVal = inclusive ? limit : limit - 1;
        return maxVal is >= 1 and <= 255
            ? new IndexUpperBound(PeelConversions(idx), (int)maxVal)
            : null;

        static bool IsNonNegativeCheck(SemanticExpression expr, out SemanticExpression index)
        {
            index = null!;
            if (expr is SemanticExpression.Unary { Operator: "!", Operand: var neg })
            {
                if (neg is SemanticExpression.Binary { Operator: "<", Left: var nl, Right: var nr }
                    && SemanticConstants.TryInt64(nr, out var nz) && nz == 0)
                {
                    index = PeelConversions(nl);
                    return true;
                }
            }

            if (expr is SemanticExpression.Binary { Operator: ">=", Left: var l, Right: var r }
                && SemanticConstants.TryInt64(r, out var z1) && z1 == 0)
            {
                index = PeelConversions(l);
                return true;
            }

            if (expr is SemanticExpression.Binary { Operator: "<=", Left: var l2, Right: var r2 }
                && SemanticConstants.TryInt64(l2, out var z2) && z2 == 0)
            {
                index = PeelConversions(r2);
                return true;
            }

            return false;
        }

        static IndexUpperBound? ExtractSignedUpperBound(SemanticExpression expr, SemanticExpression expectedIndex)
        {
            if (expr is SemanticExpression.Unary { Operator: "!", Operand: SemanticExpression.Binary { Operator: ">" or ">=" } negUpper })
            {
                var flipped = negUpper.Operator == ">" ? "<=" : "<";
                expr = negUpper with { Operator = flipped };
            }

            if (expr is not SemanticExpression.Binary { Operator: var sop, Left: var sl, Right: var sr })
            {
                return null;
            }

            long slim;
            bool sinc;
            SemanticExpression cand;
            if (sop is "<" or "<=" && SemanticConstants.TryInt64(sr, out slim))
            {
                cand = PeelConversions(sl);
                sinc = sop == "<=";
            }
            else if (sop is ">" or ">=" && SemanticConstants.TryInt64(sl, out slim))
            {
                cand = PeelConversions(sr);
                sinc = sop == ">=";
            }
            else
            {
                return null;
            }

            var smax = sinc ? slim : slim - 1;
            return smax is >= 1 and <= 255 && SemanticDefinitions.StructurallyEqual(cand, expectedIndex)
                ? new IndexUpperBound(expectedIndex, (int)smax)
                : null;
        }
    }

    private static SemanticStatement? TryFoldBoundedRodataTableStatement(
        SemanticStatement statement,
        List<IndexUpperBound>? blockBounds,
        IConstantMemoryReader memory,
        IAbiLayoutClassifier? abi,
        IInstanceFieldLookup? fields,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, fields, abi);
        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, fields);
        var localFolded = 0;

        SemanticExpression Walk(SemanticExpression expr, List<IndexUpperBound>? activeBounds, SemanticExpression? targetHint, TypeConstraint? expectedType)
        {
            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments: [var sCond, var sTrue, var sFalse]
                } select)
            {
                var trueBounds = ExtendBounds(activeBounds, ExtractUnsignedUpperBound(sCond, onTrueEdge: true));
                var falseBounds = ExtendBounds(activeBounds, ExtractUnsignedUpperBound(sCond, onTrueEdge: false));
                var nextTrue = Walk(sTrue, trueBounds, targetHint, expectedType);
                var nextFalse = Walk(sFalse, falseBounds, targetHint, expectedType);
                return ReferenceEquals(nextTrue, sTrue) && ReferenceEquals(nextFalse, sFalse)
                    ? expr
                    : select with { Arguments = [sCond, nextTrue, nextFalse] };
            }

            if (activeBounds is { Count: > 0 }
                && expr is SemanticExpression.RuntimeIntrinsic { Name: var name } load
                && IsRodataLoad(name, allowCompound: false)
                && TryFoldBoundedRodataLoad(load, targetHint, expectedType, activeBounds, memory, fields, pointerSize, coreLib, definitions) is { } tableExpr)
            {
                localFolded++;
                return tableExpr;
            }

            return expr switch
            {
                SemanticExpression.Unary u =>
                    Walk(u.Operand, activeBounds, targetHint, u.Type) is var nu && !ReferenceEquals(nu, u.Operand)
                        ? u with { Operand = nu }
                        : expr,
                SemanticExpression.Binary b =>
                    (Walk(b.Left, activeBounds, null, null), Walk(b.Right, activeBounds, null, null)) is var (nl, nr)
                    && (!ReferenceEquals(nl, b.Left) || !ReferenceEquals(nr, b.Right))
                        ? b with { Left = nl, Right = nr }
                        : expr,
                SemanticExpression.Call c =>
                    RewriteCallArgs(c, activeBounds) ?? expr,
                _ => expr
            };
        }

        SemanticExpression.Call? RewriteCallArgs(SemanticExpression.Call call, List<IndexUpperBound>? activeBounds)
        {
            var nextRecv = call.Receiver is { } r ? Walk(r, activeBounds, null, null) : null;
            ImmutableArray<SemanticExpression>.Builder? argsBuilder = null;
            for (var i = 0; i < call.Arguments.Length; i++)
            {
                var pType = !call.ParameterTypes.IsDefault && i < call.ParameterTypes.Length ? call.ParameterTypes[i] : null;
                var na = Walk(call.Arguments[i], activeBounds, null, pType);
                if (!ReferenceEquals(na, call.Arguments[i]))
                {
                    argsBuilder ??= call.Arguments.ToBuilder();
                    argsBuilder[i] = na;
                }
            }

            return !ReferenceEquals(nextRecv, call.Receiver) || argsBuilder is not null
                ? call with { Receiver = nextRecv, Arguments = argsBuilder is null ? call.Arguments : argsBuilder.ToImmutable() }
                : null;
        }

        static List<IndexUpperBound>? ExtendBounds(List<IndexUpperBound>? current, IndexUpperBound? added)
        {
            if (added is not { } bound)
            {
                return current;
            }

            if (current is null || current.Count == 0)
            {
                return [bound];
            }

            return [.. current, bound];
        }

        SemanticStatement rewrittenStmt = statement switch
        {
            SemanticStatement.Assign assign =>
                Walk(assign.Value, blockBounds, assign.Target, assign.Target.Type) is var nv && !ReferenceEquals(nv, assign.Value)
                    ? assign with { Value = nv }
                    : statement,
            SemanticStatement.Return { Value: { } retVal } ret =>
                Walk(retVal, blockBounds, null, method.ReturnType) is var nrv && !ReferenceEquals(nrv, retVal)
                    ? ret with { Value = nrv }
                    : statement,
            SemanticStatement.Expression exprStmt =>
                Walk(exprStmt.Value, blockBounds, null, null) is var nev && !ReferenceEquals(nev, exprStmt.Value)
                    ? exprStmt with { Value = nev }
                    : statement,
            _ => statement
        };

        if (localFolded == 0 || ReferenceEquals(rewrittenStmt, statement))
        {
            return null;
        }

        folded += localFolded;
        return rewrittenStmt;
    }

    private static SemanticExpression? TryFoldBoundedRodataLoad(
        SemanticExpression.RuntimeIntrinsic load,
        SemanticExpression? target,
        TypeConstraint? expectedType,
        List<IndexUpperBound> bounds,
        IConstantMemoryReader memory,
        IInstanceFieldLookup? fields,
        int pointerSize,
        string coreLib,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        // 1. Two-level relocated pointer table (`*(*(tableVa + idx * ptrSize))` in `.data.rel.ro` before slot dereference)
        if (fields is IUsageAddressLookup usages2
            && (load.Arguments.Length == 1
                || (load.Arguments.Length == 2 && SemanticConstants.TryInt64(SemanticDefinitions.Deref(load.Arguments[1], definitions), out var outerDisp) && outerDisp == 0)))
        {
            var innerCandidate = SemanticDefinitions.Deref(PeelConversions(load.Arguments[0]), definitions);
            if (innerCandidate is SemanticExpression.RuntimeIntrinsic { Name: var innerName } innerLoad
                && IsRodataLoad(innerName, allowCompound: false)
                && TryBaseAndScaledIndex(innerLoad.Arguments, definitions, out var ptrTableVa, out var ptrIndexExpr, out var ptrStride)
                && ptrStride == pointerSize
                && FindMatchingUpperBound(ptrIndexExpr, bounds, definitions) is { MaxValue: var ptrMaxVal }
                && TryBuildStringSlotLookup(ptrTableVa, ptrIndexExpr, ptrMaxVal + 1, pointerSize, coreLib, load.Evidence, memory, usages2) is { } twoLevelLookup)
            {
                return twoLevelLookup;
            }
        }

        if (!TryBaseAndScaledIndex(load.Arguments, definitions, out var baseAddress, out var indexExpr, out var stride))
        {
            return null;
        }

        if (FindMatchingUpperBound(indexExpr, bounds, definitions) is not { MaxValue: var maxVal })
        {
            return null;
        }

        var count = maxVal + 1;
        var totalBytes = count * stride;

        // 2. Single-level relocated pointer table (`*(tableVa + idx * ptrSize)` where each entry relocates to a StringLiteral usage slot)
        if (stride == pointerSize
            && fields is IUsageAddressLookup usages1
            && TryBuildStringSlotLookup(baseAddress, indexExpr, count, pointerSize, coreLib, load.Evidence, memory, usages1) is { } oneLevelLookup)
        {
            return oneLevelLookup;
        }

        if (!IsLookupTableReadOnly(memory, baseAddress, totalBytes)
            || !memory.TryRead(baseAddress, totalBytes, out var bytes)
            || bytes.Length < totalBytes)
        {
            return null;
        }

        // Guard: do not misinterpret an all-zero PIE relocated pointer table (`.data.rel.ro`) as `[0, 0, ...]` integers when usage lookup is absent.
        if (stride == pointerSize
            && AllZero(bytes.AsSpan(0, totalBytes))
            && memory.TryReadPointer(baseAddress, pointerSize, out var relocTarget)
            && relocTarget != 0)
        {
            return null;
        }

        var targetIsFpReg = target is SemanticExpression.Local { PreferredName: [var bank, >= '0' and <= '9', ..] }
            && bank is 'v' or 's' or 'd';
        var preferFloat = IsFloatTyped(load)
            || expectedType is TypeConstraint.Float
            || target?.Type is TypeConstraint.Float
            || targetIsFpReg;

        var entries = new SemanticExpression[count];
        TypeConstraint elemType;
        if (stride == 4 && preferFloat && TryDecodeAllFloat32(bytes, count, load.Evidence, entries))
        {
            elemType = new TypeConstraint.Float(32, load.Evidence);
        }
        else if (stride == 8 && preferFloat && TryDecodeAllFloat64(bytes, count, load.Evidence, entries))
        {
            elemType = new TypeConstraint.Float(64, load.Evidence);
        }
        else if (stride is 1 or 2 or 4 or 8)
        {
            // When load itself has no explicit integer type and context is not float, reject 4-byte tables whose entries look like IEEE-754 floats rather than integers.
            if (stride == 4 && !preferFloat && load.Type is not TypeConstraint.Integer && LooksLikeFloat32Table(bytes, count))
            {
                return null;
            }

            var signedness = stride == 1 ? Signedness.Unsigned : Signedness.Signed;
            elemType = new TypeConstraint.Integer(stride * 8, signedness, load.Evidence);
            for (var i = 0; i < count; i++)
            {
                var slice = bytes.AsSpan(i * stride, stride);
                object boxed = stride switch
                {
                    1 => (object)(int)slice[0],
                    2 => (object)(int)BinaryPrimitives.ReadInt16LittleEndian(slice),
                    4 => (object)BinaryPrimitives.ReadInt32LittleEndian(slice),
                    _ => (object)BinaryPrimitives.ReadInt64LittleEndian(slice)
                };
                entries[i] = new SemanticExpression.Constant(boxed, elemType, load.Evidence);
            }
        }
        else
        {
            return null;
        }

        return BuildConstLookupIntrinsic(indexExpr, entries, elemType, load.Evidence);

        static bool AllZero(ReadOnlySpan<byte> span)
        {
            foreach (var b in span)
            {
                if (b != 0)
                {
                    return false;
                }
            }

            return true;
        }

        static bool LooksLikeFloat32Table(byte[] raw, int n)
        {
            var hasLargeBits = false;
            for (var i = 0; i < n; i++)
            {
                var slice = raw.AsSpan(i * 4, 4);
                var intVal = BinaryPrimitives.ReadInt32LittleEndian(slice);
                if (Math.Abs((long)intVal) > 65536)
                {
                    hasLargeBits = true;
                }

                if (intVal != 0 && TryNiceFloat(slice) is null)
                {
                    return false;
                }
            }

            return hasLargeBits;
        }

        static bool TryDecodeAllFloat32(byte[] raw, int n, EvidenceSet ev, SemanticExpression[] output)
        {
            var f32Type = new TypeConstraint.Float(32, ev);
            for (var i = 0; i < n; i++)
            {
                if (TryTypedFloat(raw.AsSpan(i * 4, 4)) is not { } f)
                {
                    return false;
                }

                output[i] = new SemanticExpression.Constant(f, f32Type, ev);
            }

            return true;
        }

        static bool TryDecodeAllFloat64(byte[] raw, int n, EvidenceSet ev, SemanticExpression[] output)
        {
            var f64Type = new TypeConstraint.Float(64, ev);
            for (var i = 0; i < n; i++)
            {
                if (TryNiceDouble(raw.AsSpan(i * 8, 8)) is not { } d)
                {
                    return false;
                }

                output[i] = new SemanticExpression.Constant(d, f64Type, ev);
            }

            return true;
        }
    }

    private static SemanticExpression? TryBuildStringSlotLookup(
        ulong ptrTableVa,
        SemanticExpression indexExpr,
        int count,
        int pointerSize,
        string coreLib,
        EvidenceSet evidence,
        IConstantMemoryReader memory,
        IUsageAddressLookup usages)
    {
        var totalBytes = count * pointerSize;
        if (!IsLookupTableReadOnly(memory, ptrTableVa, totalBytes))
        {
            return null;
        }

        var strTypeKey = new TypeKey(coreLib, "System", "String");
        var strConstraint = new TypeConstraint.ManagedReference(strTypeKey, evidence);
        var strEntries = new SemanticExpression[count];
        for (var i = 0; i < count; i++)
        {
            var entryVa = ptrTableVa + (ulong)(i * pointerSize);
            if (!memory.TryReadPointer(entryVa, pointerSize, out var slotVa)
                || slotVa == 0
                || usages.FindUsageAt(slotVa) is not { Kind: MetadataUsageKind.StringLiteral, Constant: string sVal })
            {
                return null;
            }

            strEntries[i] = new SemanticExpression.Constant(sVal, strConstraint, evidence);
        }

        return BuildConstLookupIntrinsic(indexExpr, strEntries, strConstraint, evidence);
    }

    private static SemanticExpression BuildConstLookupIntrinsic(
        SemanticExpression indexExpr,
        SemanticExpression[] entries,
        TypeConstraint elementType,
        EvidenceSet evidence)
    {
        var args = ImmutableArray.CreateBuilder<SemanticExpression>(entries.Length + 1);
        args.Add(indexExpr);
        for (var i = 0; i < entries.Length; i++)
        {
            args.Add(entries[i]);
        }

        return new SemanticExpression.RuntimeIntrinsic("const.lookup", args.ToImmutable(), elementType, evidence);
    }

    private static IndexUpperBound? FindMatchingUpperBound(
        SemanticExpression indexExpr,
        List<IndexUpperBound> bounds,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var peeledRawIndex = PeelConversions(indexExpr);
        var resolvedIndex = PeelConversions(SemanticDefinitions.Deref(peeledRawIndex, definitions));
        foreach (var bound in bounds)
        {
            var peeledRawBound = PeelConversions(bound.Index);
            if (SameIndexExpression(peeledRawIndex, peeledRawBound))
            {
                return bound;
            }

            var resolvedBound = PeelConversions(SemanticDefinitions.Deref(peeledRawBound, definitions));
            if (SameIndexExpression(resolvedIndex, resolvedBound))
            {
                return bound;
            }
        }

        return null;
    }

    private static bool TryBaseAndScaledIndex(
        ImmutableArray<SemanticExpression> args,
        IReadOnlyDictionary<int, SemanticExpression> defs,
        out ulong baseAddr,
        out SemanticExpression idx,
        out int elementStride)
    {
        baseAddr = 0;
        idx = null!;
        elementStride = 0;
        SemanticExpression scaled;
        if (args.Length == 2)
        {
            if (TryConstant(SemanticDefinitions.Deref(args[0], defs)) is { } b2)
            {
                baseAddr = b2;
                scaled = SemanticDefinitions.Deref(args[1], defs);
            }
            else if (TryConstant(SemanticDefinitions.Deref(args[1], defs)) is { } b2r)
            {
                baseAddr = b2r;
                scaled = SemanticDefinitions.Deref(args[0], defs);
            }
            else
            {
                return false;
            }
        }
        else if (args.Length == 1
            && SemanticDefinitions.Deref(args[0], defs) is var singleArg
            && (singleArg is SemanticExpression.Binary { Operator: "+", Left: var l, Right: var r }
                || (singleArg is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var pl, var pr] } && (l = pl) is not null && (r = pr) is not null)))
        {
            if (TryConstant(SemanticDefinitions.Deref(l, defs)) is { } bl)
            {
                baseAddr = bl;
                scaled = SemanticDefinitions.Deref(r, defs);
            }
            else if (TryConstant(SemanticDefinitions.Deref(r, defs)) is { } br)
            {
                baseAddr = br;
                scaled = SemanticDefinitions.Deref(l, defs);
            }
            else
            {
                return false;
            }
        }
        else
        {
            return false;
        }

        scaled = PeelConversions(scaled);
        if (scaled is SemanticExpression.Binary { Operator: "<<", Left: var sLeft, Right: var sRight }
            && SemanticConstants.TryInt64(sRight, out var shift)
            && shift is >= 0 and <= 3)
        {
            idx = PeelConversions(sLeft);
            elementStride = 1 << (int)shift;
            return true;
        }

        if (scaled is SemanticExpression.Binary { Operator: "*" or "*i", Left: var mLeft, Right: var mRight })
        {
            if (SemanticConstants.TryInt64(mRight, out var mr) && mr is 1 or 2 or 4 or 8)
            {
                idx = PeelConversions(mLeft);
                elementStride = (int)mr;
                return true;
            }

            if (SemanticConstants.TryInt64(mLeft, out var ml) && ml is 1 or 2 or 4 or 8)
            {
                idx = PeelConversions(mRight);
                elementStride = (int)ml;
                return true;
            }
        }

        return false;
    }

    private static bool SameIndexExpression(SemanticExpression a, SemanticExpression b)
    {
        if (SemanticDefinitions.StructurallyEqual(a, b))
        {
            return true;
        }

        return (a, b) switch
        {
            (SemanticExpression.Local la, SemanticExpression.Local lb) => la.Id == lb.Id,
            (SemanticExpression.Parameter pa, SemanticExpression.Parameter pb) => pa.Index == pb.Index,
            (SemanticExpression.Field fa, SemanticExpression.Field fb) =>
                fa.IsStatic == fb.IsStatic
                && FieldKey.TokenCompatibleEquals(fa.Key, fb.Key)
                && (fa.Receiver is null && fb.Receiver is null
                    || fa.Receiver is not null && fb.Receiver is not null && SameIndexExpression(fa.Receiver, fb.Receiver)),
            _ => false
        };
    }
}
