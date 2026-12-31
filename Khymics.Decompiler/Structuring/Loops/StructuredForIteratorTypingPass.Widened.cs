using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

public sealed partial class StructuredForIteratorTypingPass
{
    private static StructuredStatement.Block NarrowWidenedIntegers(
        StructuredStatement.Block body,
        StructuredResugaringContext context,
        HashSet<int> disallowed)
    {
        body = NarrowMathMinMaxOverExtendedInts(body);
        body = NarrowIndexOnlyWidenedLocals(body, disallowed);
        body = NarrowWidenedCounterAndSelectLocals(body, context, disallowed);
        return body;
    }

    private static StructuredStatement.Block NarrowMathMinMaxOverExtendedInts(StructuredStatement.Block body)
    {
        var changed = false;
        var rewritten = (StructuredStatement.Block)StructuredExpressionMap.Map(body, expr =>
        {
            if (expr is not SemanticExpression.Call
                {
                    Receiver: null,
                    DisplayName: "Min" or "Max",
                    Method: { DeclaringType: { Namespace: "System", Name: "Math" } },
                    Arguments: [var a0, var a1],
                    Type: TypeConstraint.Integer { Width: 64, Signedness: not Signedness.Unsigned, IsCharacter: false }
                } call)
            {
                return expr;
            }

            if (!TryUnwrapAtomicInt32(a0, out var n0) || !TryUnwrapAtomicInt32(a1, out var n1))
            {
                return expr;
            }

            var i32 = new TypeConstraint.Integer(32, Signedness.Signed, call.Evidence);
            changed = true;
            return call with
            {
                Arguments = [n0, n1],
                Type = i32,
                ParameterTypes = call.ParameterTypes.IsDefaultOrEmpty ? call.ParameterTypes : [i32, i32]
            };
        });

        return changed ? rewritten : body;
    }

    private static bool TryUnwrapAtomicInt32(SemanticExpression expr, out SemanticExpression narrowed)
    {
        if (expr.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed, IsCharacter: false })
        {
            narrowed = expr;
            return true;
        }

        if (expr is SemanticExpression.Constant constant
            && SemanticConstants.TryInt64(constant, out var rawVal)
            && rawVal is >= int.MinValue and <= int.MaxValue
            && expr.Type is TypeConstraint.Integer { IsCharacter: false })
        {
            var i32 = new TypeConstraint.Integer(32, Signedness.Signed, constant.Evidence);
            narrowed = new SemanticExpression.Constant((int)rawVal, i32, constant.Evidence);
            return true;
        }

        if (expr is SemanticExpression.Unary
            {
                Operator: "sign_extend" or "int_convert" or "cast",
                Operand: var inner
            }
            && inner.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed, IsCharacter: false })
        {
            narrowed = inner;
            return true;
        }

        if (expr is SemanticExpression.Unary
            {
                Operator: "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "cast",
                Operand: var narrowInner
            }
            && narrowInner.Type is TypeConstraint.Integer { Width: < 32, IsCharacter: false })
        {
            var i32 = new TypeConstraint.Integer(32, Signedness.Signed, expr.Evidence);
            narrowed = new SemanticExpression.Unary("int_convert", narrowInner, i32, expr.Evidence);
            return true;
        }

        narrowed = default!;
        return false;
    }

    private static StructuredStatement.Block NarrowIndexOnlyWidenedLocals(
        StructuredStatement.Block body,
        HashSet<int> disallowed)
    {
        var realDefs = new Dictionary<int, List<SemanticStatement.Assign>>();
        var nonAssignWritten = new HashSet<int>();
        var candidateLocals = new Dictionary<int, SemanticExpression.Local>();

        void ScanDefs(StructuredStatement stmt)
        {
            switch (stmt)
            {
                case StructuredStatement.Block blk:
                    foreach (var s in blk.Statements) ScanDefs(s);
                    return;
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local loc } assign }:
                    if (assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized", Arguments.IsEmpty: true })
                    {
                        return;
                    }

                    if (loc.Type is TypeConstraint.Integer { Width: 64, IsCharacter: false })
                    {
                        candidateLocals.TryAdd(loc.Id, loc);
                        if (!realDefs.TryGetValue(loc.Id, out var list))
                        {
                            realDefs[loc.Id] = list = [];
                        }

                        list.Add(assign);
                    }
                    else
                    {
                        nonAssignWritten.Add(loc.Id);
                    }

                    foreach (var written in StructuredLocalWrites.AnalyzeWrites([assign.Value], null).Locals)
                    {
                        nonAssignWritten.Add(written);
                    }

                    return;
            }

            var roots = ImmediateHeaderReads(stmt);
            foreach (var written in StructuredLocalWrites.AnalyzeWrites(
                roots,
                stmt is StructuredStatement.Semantic sem ? sem.Statement : null).Locals)
            {
                nonAssignWritten.Add(written);
            }

            foreach (var child in StructuredBlocks.Children(stmt))
            {
                ScanDefs(child);
            }
        }

        ScanDefs(body);
        if (candidateLocals.Count == 0)
        {
            return body;
        }

        var narrowedDefs = new Dictionary<int, SemanticExpression>();
        foreach (var (id, loc) in candidateLocals)
        {
            if (disallowed.Contains(id)
                || nonAssignWritten.Contains(id)
                || !realDefs.TryGetValue(id, out var defs)
                || defs.Count != 1)
            {
                continue;
            }

            var singleRhs = defs[0].Value;
            if (UsesLocal(singleRhs, id) || !TryNarrowIndexSingleDef(singleRhs, loc.Evidence, out var narrowedRhs))
            {
                continue;
            }

            var readCount = 0;
            var allSubscriptReads = true;
            void CheckSubscriptExpr(SemanticExpression expr, bool direct1DSubscript)
            {
                if (!allSubscriptReads)
                {
                    return;
                }

                if (expr is SemanticExpression.Local l && l.Id == id)
                {
                    if (!direct1DSubscript)
                    {
                        allSubscriptReads = false;
                        return;
                    }

                    readCount++;
                    return;
                }

                if (direct1DSubscript
                    && expr is SemanticExpression.Unary
                    {
                        Operator: "truncate" or "cast" or "int_convert",
                        Type: TypeConstraint.Integer { Width: 32, IsCharacter: false },
                        Operand: SemanticExpression.Local innerLoc
                    }
                    && innerLoc.Id == id)
                {
                    readCount++;
                    return;
                }

                if (expr is SemanticExpression.ArrayElement el)
                {
                    CheckSubscriptExpr(el.Array, false);
                    var is1D = el.Second is null && el.ExtraIndices.IsDefaultOrEmpty;
                    CheckSubscriptExpr(el.Index, is1D);
                    if (el.Second is not null)
                    {
                        CheckSubscriptExpr(el.Second, false);
                    }

                    if (!el.ExtraIndices.IsDefaultOrEmpty)
                    {
                        foreach (var extra in el.ExtraIndices)
                        {
                            CheckSubscriptExpr(extra, false);
                        }
                    }

                    return;
                }

                foreach (var child in SemanticExpressionWalk.Children(expr))
                {
                    CheckSubscriptExpr(child, false);
                }
            }

            void WalkStmtReads(StructuredStatement st)
            {
                if (!allSubscriptReads)
                {
                    return;
                }

                if (st is StructuredStatement.Block blk)
                {
                    foreach (var s in blk.Statements) WalkStmtReads(s);
                    return;
                }

                if (st is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Expression
                        {
                            Value: SemanticExpression.RuntimeIntrinsic { Name: "__test.keep_alive__" }
                        }
                    })
                {
                    return;
                }

                if (st is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var aVal }
                    }
                    && tLoc.Id == id)
                {
                    CheckSubscriptExpr(aVal, false);
                    return;
                }

                foreach (var root in ImmediateHeaderReads(st))
                {
                    CheckSubscriptExpr(root, false);
                }

                foreach (var ch in StructuredBlocks.Children(st))
                {
                    WalkStmtReads(ch);
                }
            }

            WalkStmtReads(body);
            if (allSubscriptReads && readCount > 0)
            {
                narrowedDefs[id] = narrowedRhs;
            }
        }

        if (narrowedDefs.Count == 0)
        {
            return body;
        }

        return RewriteNarrowedIndexLocals(body, narrowedDefs);

        static bool TryNarrowIndexSingleDef(SemanticExpression rhs, EvidenceSet evidence, out SemanticExpression narrowed)
        {
            var i32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
            if (rhs is SemanticExpression.Unary
                {
                    Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" or "cast",
                    Operand: var inner
                })
            {
                if (inner.Type is TypeConstraint.Enum { Underlying.Width: <= 32 })
                {
                    narrowed = new SemanticExpression.Unary("cast", inner, i32, rhs.Evidence);
                    return true;
                }

                if (inner.Type is TypeConstraint.Integer { Width: 32, IsCharacter: false } int32)
                {
                    narrowed = int32.Signedness == Signedness.Signed
                        ? inner
                        : new SemanticExpression.Unary("cast", inner, i32, rhs.Evidence);
                    return true;
                }

                if (inner.Type is TypeConstraint.Integer { Width: < 32, IsCharacter: false })
                {
                    narrowed = new SemanticExpression.Unary("int_convert", inner, i32, rhs.Evidence);
                    return true;
                }

                narrowed = default!;
                return false;
            }

            if (rhs is SemanticExpression.Binary { Operator: ("+" or "-") and var op, Left: var left, Right: var right }
                && TryUnwrapAtomicInt32(left, out var l32)
                && TryUnwrapAtomicInt32(right, out var r32))
            {
                narrowed = new SemanticExpression.Binary(op, l32, r32, i32, rhs.Evidence);
                return true;
            }

            narrowed = default!;
            return false;
        }

        static StructuredStatement.Block RewriteNarrowedIndexLocals(
            StructuredStatement.Block root,
            Dictionary<int, SemanticExpression> narrowedDefs)
        {
            SemanticExpression MapExpr(SemanticExpression expr)
            {
                if (expr is SemanticExpression.Unary
                    {
                        Operator: "truncate" or "cast" or "int_convert",
                        Type: TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed, IsCharacter: false },
                        Operand: SemanticExpression.Local uLoc
                    }
                    && narrowedDefs.ContainsKey(uLoc.Id))
                {
                    return uLoc with { Type = new TypeConstraint.Integer(32, Signedness.Signed, uLoc.Evidence) };
                }

                if (expr is SemanticExpression.Local loc && narrowedDefs.ContainsKey(loc.Id))
                {
                    return loc with { Type = new TypeConstraint.Integer(32, Signedness.Signed, loc.Evidence) };
                }

                return expr;
            }

            StructuredStatement.Block MapBlock(StructuredStatement.Block blk) =>
                blk with
                {
                    Statements = [.. blk.Statements.Select(st =>
                    {
                        if (st is StructuredStatement.Semantic
                            {
                                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local tLoc } assign
                            } sem
                            && narrowedDefs.TryGetValue(tLoc.Id, out var newRhs))
                        {
                            var i32 = new TypeConstraint.Integer(32, Signedness.Signed, tLoc.Evidence);
                            var newTarget = tLoc with { Type = i32 };
                            var mappedVal = assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized", Arguments.IsEmpty: true } uninit
                                ? uninit with { Type = i32 }
                                : SemanticExpressionMap.Map(newRhs, MapExpr);
                            return sem with { Statement = assign with { Target = newTarget, Value = mappedVal } };
                        }

                        var childrenMapped = StructuredRewrite.MapBlocks(st, MapBlock);
                        return StructuredExpressionMap.Map(childrenMapped, MapExpr);
                    })]
                };

            return MapBlock(root);
        }
    }

    private readonly record struct ValueInterval(Int128 Min, Int128 Max)
    {
        public static ValueInterval Wide => new(long.MinValue, long.MaxValue);
        public static ValueInterval Int32 => new(int.MinValue, int.MaxValue);
        public bool FitsInt32 => Min >= int.MinValue && Max <= int.MaxValue;
    }

    private static StructuredStatement.Block NarrowWidenedCounterAndSelectLocals(
        StructuredStatement.Block body,
        StructuredResugaringContext context,
        HashSet<int> disallowed)
    {
        var realDefs = new Dictionary<int, List<SemanticStatement.Assign>>();
        var nonAssignWritten = new HashSet<int>();
        var candidateLocals = new Dictionary<int, SemanticExpression.Local>();
        var loopConditionsForLocal = new Dictionary<int, List<SemanticExpression>>();

        void CollectCandidates(StructuredStatement stmt, List<SemanticExpression> enclosingLoopConds)
        {
            switch (stmt)
            {
                case StructuredStatement.Block blk:
                    foreach (var s in blk.Statements) CollectCandidates(s, enclosingLoopConds);
                    return;
                case StructuredStatement.While w:
                    enclosingLoopConds.Add(w.Condition);
                    CollectCandidates(w.Body, enclosingLoopConds);
                    enclosingLoopConds.RemoveAt(enclosingLoopConds.Count - 1);
                    foreach (var written in StructuredLocalWrites.AnalyzeWrites([w.Condition], null).Locals)
                    {
                        nonAssignWritten.Add(written);
                    }
                    return;
                case StructuredStatement.DoWhile dw:
                    enclosingLoopConds.Add(dw.Condition);
                    CollectCandidates(dw.Body, enclosingLoopConds);
                    enclosingLoopConds.RemoveAt(enclosingLoopConds.Count - 1);
                    foreach (var written in StructuredLocalWrites.AnalyzeWrites([dw.Condition], null).Locals)
                    {
                        nonAssignWritten.Add(written);
                    }
                    return;
                case StructuredStatement.For fl:
                    CollectCandidates(new StructuredStatement.Semantic(fl.Initializer, fl.Evidence), enclosingLoopConds);
                    if (!fl.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var ex in fl.ExtraInitializers)
                        {
                            CollectCandidates(new StructuredStatement.Semantic(ex, fl.Evidence), enclosingLoopConds);
                        }
                    }

                    enclosingLoopConds.Add(fl.Condition);
                    CollectCandidates(new StructuredStatement.Semantic(fl.Iterator, fl.Evidence), enclosingLoopConds);
                    if (!fl.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var exIt in fl.ExtraIterators)
                        {
                            CollectCandidates(new StructuredStatement.Semantic(exIt, fl.Evidence), enclosingLoopConds);
                        }
                    }

                    CollectCandidates(fl.Body, enclosingLoopConds);
                    enclosingLoopConds.RemoveAt(enclosingLoopConds.Count - 1);
                    foreach (var written in StructuredLocalWrites.AnalyzeWrites([fl.Condition], null).Locals)
                    {
                        nonAssignWritten.Add(written);
                    }
                    return;
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local loc } assign }:
                    if (assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized", Arguments.IsEmpty: true })
                    {
                        return;
                    }

                    if (loc.Type is TypeConstraint.Integer { Width: 64, Signedness: not Signedness.Unsigned, IsCharacter: false })
                    {
                        candidateLocals.TryAdd(loc.Id, loc);
                        if (!realDefs.TryGetValue(loc.Id, out var list))
                        {
                            realDefs[loc.Id] = list = [];
                        }

                        list.Add(assign);
                        if (enclosingLoopConds.Count > 0)
                        {
                            if (!loopConditionsForLocal.TryGetValue(loc.Id, out var condList))
                            {
                                loopConditionsForLocal[loc.Id] = condList = [];
                            }

                            foreach (var lc in enclosingLoopConds)
                            {
                                if (!condList.Contains(lc))
                                {
                                    condList.Add(lc);
                                }
                            }
                        }
                    }
                    else
                    {
                        nonAssignWritten.Add(loc.Id);
                    }

                    foreach (var written in StructuredLocalWrites.AnalyzeWrites([assign.Value], null).Locals)
                    {
                        nonAssignWritten.Add(written);
                    }
                    return;
            }

            foreach (var written in StructuredLocalWrites.AnalyzeWrites(
                ImmediateHeaderReads(stmt),
                stmt is StructuredStatement.Semantic sem ? sem.Statement : null).Locals)
            {
                nonAssignWritten.Add(written);
            }

            foreach (var ch in StructuredBlocks.Children(stmt))
            {
                CollectCandidates(ch, enclosingLoopConds);
            }
        }

        CollectCandidates(body, []);
        var readCounts = StructuredExpressionWalk.CountLocals(body);
        var active = candidateLocals.Keys
            .Where(id => !disallowed.Contains(id)
                && !nonAssignWritten.Contains(id)
                && realDefs.TryGetValue(id, out var defs)
                && defs.Count >= 1
                && readCounts.GetValueOrDefault(id) > defs.Count)
            .ToHashSet();
        if (active.Count == 0)
        {
            return body;
        }

        var returnType = context.BodyReturnType ?? context.Semantic.ReturnType;
        var narrowReturn = returnType is TypeConstraint.Integer { Width: <= 32, IsCharacter: false };

        var fitsInt32 = new HashSet<int>();
        var onlyLow32 = new HashSet<int>();
        while (active.Count > 0)
        {
            fitsInt32 = ComputeFitsInt32Locals(active, realDefs, loopConditionsForLocal);
            onlyLow32 = ComputeOnlyLow32Locals(body, active, realDefs, narrowReturn);

            var rejected = new HashSet<int>();
            foreach (var id in active)
            {
                if (onlyLow32.Contains(id))
                {
                    continue;
                }

                if (!fitsInt32.Contains(id) || HasInvalidWholeValueUse(body, id, active, fitsInt32, returnType))
                {
                    rejected.Add(id);
                }
            }

            if (rejected.Count == 0)
            {
                break;
            }

            active.ExceptWith(rejected);
        }

        if (active.Count == 0)
        {
            return body;
        }

        return ApplyWidenedNarrowing(body, active, onlyLow32);
    }

    private static HashSet<int> ComputeFitsInt32Locals(
        HashSet<int> active,
        Dictionary<int, List<SemanticStatement.Assign>> realDefs,
        Dictionary<int, List<SemanticExpression>> loopConditionsForLocal)
    {
        var fits = new HashSet<int>();
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var id in active)
            {
                if (fits.Contains(id) || !realDefs.TryGetValue(id, out var defs))
                {
                    continue;
                }

                var hasNonSelfInit = false;
                var hasConstantStep = false;
                var allDirectOrSelectFit = true;
                var allInitOrStepFit = true;
                foreach (var def in defs)
                {
                    var rhs = def.Value;
                    if (TryConstantStep(rhs, id, out var stepDelta)
                        && stepDelta != 0
                        && stepDelta >= int.MinValue
                        && stepDelta <= int.MaxValue)
                    {
                        hasConstantStep = true;
                        allDirectOrSelectFit = false;
                        continue;
                    }

                    var interval = EvalInterval(rhs, id, fits, out var mentionsSelfInSelectOnly);
                    if (!interval.FitsInt32)
                    {
                        allDirectOrSelectFit = false;
                        allInitOrStepFit = false;
                        break;
                    }

                    if (!mentionsSelfInSelectOnly)
                    {
                        hasNonSelfInit = true;
                    }
                    else
                    {
                        // `num = cselect(cond, intVal, num)` keeps range within Int32 when non-self defs fit Int32.
                    }
                }

                if (allDirectOrSelectFit && hasNonSelfInit)
                {
                    fits.Add(id);
                    changed = true;
                    continue;
                }

                if (allInitOrStepFit
                    && hasNonSelfInit
                    && hasConstantStep
                    && loopConditionsForLocal.TryGetValue(id, out var loopConds)
                    && loopConds.Any(cond => ConditionBoundsLocalInInt32(cond, id, fits)))
                {
                    fits.Add(id);
                    changed = true;
                }
            }
        }

        return fits;
    }

    private static bool ConditionBoundsLocalInInt32(
        SemanticExpression condition,
        int localId,
        HashSet<int> fitsInt32)
    {
        if (condition is SemanticExpression.Binary { Operator: "&&" or "||" } logic)
        {
            return ConditionBoundsLocalInInt32(logic.Left, localId, fitsInt32)
                || ConditionBoundsLocalInInt32(logic.Right, localId, fitsInt32);
        }

        if (condition is SemanticExpression.Unary { Operator: "!" } neg)
        {
            return ConditionBoundsLocalInInt32(neg.Operand, localId, fitsInt32);
        }

        if (condition is not SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" or "!=" or "==" } cmp)
        {
            return false;
        }

        if (IsLocalOrTruncatedLocal(cmp.Left, localId) && !UsesLocal(cmp.Right, localId))
        {
            return EvalInterval(cmp.Right, -1, fitsInt32, out _).FitsInt32;
        }

        if (IsLocalOrTruncatedLocal(cmp.Right, localId) && !UsesLocal(cmp.Left, localId))
        {
            return EvalInterval(cmp.Left, -1, fitsInt32, out _).FitsInt32;
        }

        return false;

        static bool IsLocalOrTruncatedLocal(SemanticExpression expr, int id) =>
            (expr is SemanticExpression.Local l && l.Id == id)
            || (expr is SemanticExpression.Unary { Operator: "truncate" or "cast" or "int_convert", Operand: SemanticExpression.Local il } && il.Id == id);
    }

    private static bool TryConstantStep(SemanticExpression expr, int localId, out long delta)
    {
        delta = 0;
        if (expr is not SemanticExpression.Binary { Operator: "+" or "-" } bin)
        {
            return false;
        }

        if (bin.Left is SemanticExpression.Local lLeft && lLeft.Id == localId
            && SemanticConstants.TryInt64(bin.Right, out var rc))
        {
            if (bin.Operator == "-" && rc == long.MinValue)
            {
                return false;
            }

            delta = bin.Operator == "-" ? -rc : rc;
            return true;
        }

        if (bin.Operator == "+"
            && bin.Right is SemanticExpression.Local lRight && lRight.Id == localId
            && SemanticConstants.TryInt64(bin.Left, out var lc))
        {
            delta = lc;
            return true;
        }

        return false;
    }

    private static ValueInterval EvalInterval(
        SemanticExpression expr,
        int selfLocalId,
        HashSet<int> fitsInt32,
        out bool mentionsSelfInSelectOnly)
    {
        mentionsSelfInSelectOnly = false;
        if (expr is SemanticExpression.Constant c && SemanticConstants.TryInt64(c, out var cv))
        {
            return new ValueInterval(cv, cv);
        }

        if (IsNonNegativeClrCount(expr) || IsLowMaskedNonNegativeClrCount(expr, out _))
        {
            return new ValueInterval(0, int.MaxValue);
        }

        if (expr is SemanticExpression.Local loc)
        {
            if (loc.Id == selfLocalId)
            {
                mentionsSelfInSelectOnly = true;
                return new ValueInterval(0, 0);
            }

            if (fitsInt32.Contains(loc.Id)
                || loc.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed, IsCharacter: false })
            {
                return ValueInterval.Int32;
            }

            if (loc.Type is TypeConstraint.Integer { Width: < 32, Signedness: Signedness.Signed, IsCharacter: false } sNarrow)
            {
                return new ValueInterval(-(1L << (sNarrow.Width - 1)), (1L << (sNarrow.Width - 1)) - 1);
            }

            if (loc.Type is TypeConstraint.Integer { Width: <= 16, Signedness: Signedness.Unsigned })
            {
                var w = ((TypeConstraint.Integer)loc.Type).Width;
                return new ValueInterval(0, (1L << w) - 1);
            }

            return ValueInterval.Wide;
        }

        if (expr.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed, IsCharacter: false })
        {
            return ValueInterval.Int32;
        }

        if (expr is SemanticExpression.Unary { Operator: "sign_extend" or "int_convert" or "cast", Operand: var inner }
            && inner.Type is TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Signed, IsCharacter: false })
        {
            return EvalInterval(inner, selfLocalId, fitsInt32, out mentionsSelfInSelectOnly);
        }

        if (expr is SemanticExpression.Unary { Operator: "truncate", Type: TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed, IsCharacter: false } })
        {
            return ValueInterval.Int32;
        }

        if (expr is SemanticExpression.Binary { Operator: "&", Left: var mLeft, Right: var mRight })
        {
            if ((SemanticConstants.TryInt64(mRight, out var mr) && mr == uint.MaxValue)
                || (SemanticConstants.TryInt64(mLeft, out var ml) && ml == uint.MaxValue))
            {
                return new ValueInterval(0, uint.MaxValue);
            }
        }

        if (expr is SemanticExpression.Binary { Operator: ("+" or "-") and var op, Left: var bLeft, Right: var bRight }
            && expr.Type is TypeConstraint.Integer { Width: 32 or 64, Signedness: not Signedness.Unsigned, IsCharacter: false })
        {
            var lInt = EvalInterval(bLeft, -1, fitsInt32, out _);
            var rInt = EvalInterval(bRight, -1, fitsInt32, out _);
            if (lInt == ValueInterval.Wide || rInt == ValueInterval.Wide)
            {
                return ValueInterval.Wide;
            }

            var lo = op == "+" ? lInt.Min + rInt.Min : lInt.Min - rInt.Max;
            var hi = op == "+" ? lInt.Max + rInt.Max : lInt.Max - rInt.Min;
            return new ValueInterval(lo, hi);
        }

        if (expr is SemanticExpression.RuntimeIntrinsic { Arguments: [_, var whenTrue, var whenFalse] } sel
            && SemanticSubstitution.IsSelect(sel.Name))
        {
            var tHasSelf = whenTrue is SemanticExpression.Local tl && tl.Id == selfLocalId;
            var fHasSelf = whenFalse is SemanticExpression.Local fl && fl.Id == selfLocalId;
            if (tHasSelf && fHasSelf)
            {
                return ValueInterval.Wide;
            }

            if (tHasSelf)
            {
                mentionsSelfInSelectOnly = true;
                return EvalInterval(whenFalse, -1, fitsInt32, out _);
            }

            if (fHasSelf)
            {
                mentionsSelfInSelectOnly = true;
                return EvalInterval(whenTrue, -1, fitsInt32, out _);
            }

            var tInt = EvalInterval(whenTrue, selfLocalId, fitsInt32, out var ts);
            var fInt = EvalInterval(whenFalse, selfLocalId, fitsInt32, out var fs);
            mentionsSelfInSelectOnly = ts || fs;
            return new ValueInterval(Int128.Min(tInt.Min, fInt.Min), Int128.Max(tInt.Max, fInt.Max));
        }

        return ValueInterval.Wide;
    }

    private static bool IsNonNegativeClrCount(SemanticExpression expr)
    {
        var peeled = Peel(expr);
        return peeled is SemanticExpression.Field
            {
                Key.Name: "Length" or "_size",
                Type: TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed }
            }
            || peeled is SemanticExpression.Call
            {
                DisplayName: "get_Length" or "get_Count",
                Type: TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed }
            };
    }

    private static bool IsLowMaskedNonNegativeClrCount(SemanticExpression expr, out SemanticExpression countExpr)
    {
        countExpr = default!;
        if (expr is not SemanticExpression.Binary { Operator: "&", Left: var left, Right: var right })
        {
            return false;
        }

        if (SemanticConstants.TryInt64(right, out var mr) && mr == uint.MaxValue && IsNonNegativeClrCount(left))
        {
            countExpr = Peel(left);
            return true;
        }

        if (SemanticConstants.TryInt64(left, out var ml) && ml == uint.MaxValue && IsNonNegativeClrCount(right))
        {
            countExpr = Peel(right);
            return true;
        }

        return false;
    }

    private static HashSet<int> ComputeOnlyLow32Locals(
        StructuredStatement.Block body,
        HashSet<int> active,
        Dictionary<int, List<SemanticStatement.Assign>> realDefs,
        bool narrowReturn)
    {
        var low32 = new HashSet<int>(active);
        var changed = true;
        while (changed && low32.Count > 0)
        {
            changed = false;
            foreach (var id in low32.ToList())
            {
                if (!realDefs.TryGetValue(id, out var defs)
                    || defs.Any(d => !IsMod32ExactExpr(d.Value, low32)))
                {
                    low32.Remove(id);
                    changed = true;
                    continue;
                }

                if (!AllReadsAreLow32Only(body, id, low32, narrowReturn, out var hasExplicitNarrowRead)
                    || (defs.Count > 1 && !hasExplicitNarrowRead && !defs.Any(d => TryConstantStep(d.Value, id, out _))))
                {
                    low32.Remove(id);
                    changed = true;
                }
            }
        }

        return low32;
    }

    private static bool IsMod32ExactExpr(SemanticExpression expr, HashSet<int> low32Locals)
    {
        if (expr is SemanticExpression.Constant c && SemanticConstants.TryInt64(c, out _))
        {
            return true;
        }

        if (expr is SemanticExpression.Local loc)
        {
            return low32Locals.Contains(loc.Id)
                || loc.Type is TypeConstraint.Integer { Width: <= 32, IsCharacter: false };
        }

        if (expr.Type is TypeConstraint.Integer { Width: <= 32, IsCharacter: false })
        {
            return true;
        }

        if (IsLowMaskedNonNegativeClrCount(expr, out _))
        {
            return true;
        }

        if (expr is SemanticExpression.Unary
            {
                Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" or "cast" or "truncate",
                Operand: var inner
            })
        {
            return inner.Type is TypeConstraint.Integer { Width: <= 32, IsCharacter: false }
                || IsMod32ExactExpr(inner, low32Locals);
        }

        if (expr is SemanticExpression.Binary
            {
                Operator: "+" or "-" or "*",
                Type: TypeConstraint.Integer { Width: 32 or 64, IsCharacter: false },
                Left: var left,
                Right: var right
            })
        {
            return IsMod32ExactExpr(left, low32Locals) && IsMod32ExactExpr(right, low32Locals);
        }

        if (expr is SemanticExpression.Binary
            {
                Operator: "<<",
                Type: TypeConstraint.Integer { Width: 32 or 64, IsCharacter: false },
                Left: var shLeft,
                Right: var shRight
            }
            && SemanticConstants.TryInt64(shRight, out var shAmt)
            && shAmt is >= 0 and < 32)
        {
            return IsMod32ExactExpr(shLeft, low32Locals);
        }

        if (expr is SemanticExpression.RuntimeIntrinsic { Arguments: [_, var wt, var wf] } sel
            && SemanticSubstitution.IsSelect(sel.Name))
        {
            return IsMod32ExactExpr(wt, low32Locals) && IsMod32ExactExpr(wf, low32Locals);
        }

        return false;
    }

    private static bool AllReadsAreLow32Only(
        StructuredStatement.Block body,
        int targetId,
        HashSet<int> low32Locals,
        bool narrowReturn,
        out bool hasExplicitNarrowRead)
    {
        var ok = true;
        var explicitNarrow = false;
        WalkStmt(body);
        hasExplicitNarrowRead = explicitNarrow;
        return ok;

        void WalkExpr(SemanticExpression expr, bool inLow32Context, bool fromExplicitNarrow = false)
        {
            if (!ok)
            {
                return;
            }

            if (expr is SemanticExpression.Local l && l.Id == targetId)
            {
                if (!inLow32Context || l.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned })
                {
                    ok = false;
                }
                else if (fromExplicitNarrow)
                {
                    explicitNarrow = true;
                }
                return;
            }

            if (expr is SemanticExpression.Unary
                {
                    Operator: "truncate" or "cast" or "int_convert",
                    Type: TypeConstraint.Integer { Width: <= 32, IsCharacter: false },
                    Operand: var truncOperand
                })
            {
                WalkExpr(truncOperand, inLow32Context: true, fromExplicitNarrow: true);
                return;
            }

            if (inLow32Context
                && expr is SemanticExpression.Binary
                {
                    Operator: "+" or "-" or "*",
                    Type: TypeConstraint.Integer { Width: 32 or 64, IsCharacter: false },
                    Left: var mLeft,
                    Right: var mRight
                })
            {
                WalkExpr(mLeft, inLow32Context: true, fromExplicitNarrow);
                WalkExpr(mRight, inLow32Context: true, fromExplicitNarrow);
                return;
            }

            if (inLow32Context
                && expr is SemanticExpression.RuntimeIntrinsic { Arguments: [var cond, var wt, var wf] } sel
                && SemanticSubstitution.IsSelect(sel.Name))
            {
                WalkExpr(cond, inLow32Context: false);
                WalkExpr(wt, inLow32Context: true, fromExplicitNarrow);
                WalkExpr(wf, inLow32Context: true, fromExplicitNarrow);
                return;
            }

            if (inLow32Context
                && expr is SemanticExpression.Binary
                {
                    Operator: "<<",
                    Type: TypeConstraint.Integer { Width: 32 or 64, IsCharacter: false },
                    Left: var lshLhs,
                    Right: var lshRhs
                }
                && SemanticConstants.TryInt64(lshRhs, out var lshAmt)
                && lshAmt is >= 0 and < 32)
            {
                WalkExpr(lshLhs, inLow32Context: true, fromExplicitNarrow);
                return;
            }

            if (expr is SemanticExpression.Binary { Operator: "<<" or ">>" or ">>u", Left: var shLhs, Right: var shRhs })
            {
                WalkExpr(shLhs, inLow32Context: false);
                WalkExpr(shRhs, inLow32Context: true);
                return;
            }

            if (expr is SemanticExpression.ArrayElement el)
            {
                WalkExpr(el.Array, inLow32Context: false);
                var is1D = el.Second is null && el.ExtraIndices.IsDefaultOrEmpty;
                WalkExpr(el.Index, inLow32Context: is1D);
                if (el.Second is not null)
                {
                    WalkExpr(el.Second, inLow32Context: false);
                }

                if (!el.ExtraIndices.IsDefaultOrEmpty)
                {
                    foreach (var ex in el.ExtraIndices)
                    {
                        WalkExpr(ex, inLow32Context: false);
                    }
                }
                return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expr))
            {
                WalkExpr(child, inLow32Context: false);
            }
        }

        void WalkAssign(SemanticStatement.Assign assign)
        {
            if (assign.Target is SemanticExpression.Local tLoc)
            {
                if (low32Locals.Contains(tLoc.Id))
                {
                    // Validated by IsMod32ExactExpr; only check non-Mod32 condition subtrees (like select conditions).
                    WalkMod32DefConditions(assign.Value);
                    return;
                }

                WalkExpr(assign.Value, inLow32Context: false);
                return;
            }

            WalkExpr(assign.Target, inLow32Context: false);
            WalkExpr(assign.Value, inLow32Context: false);
        }

        void WalkMod32DefConditions(SemanticExpression defExpr)
        {
            if (defExpr is SemanticExpression.RuntimeIntrinsic { Arguments: [var cond, var wt, var wf] } sel
                && SemanticSubstitution.IsSelect(sel.Name))
            {
                WalkExpr(cond, inLow32Context: false);
                WalkMod32DefConditions(wt);
                WalkMod32DefConditions(wf);
                return;
            }

            if (defExpr is SemanticExpression.Binary { Operator: "+" or "-" or "*", Left: var l, Right: var r })
            {
                WalkMod32DefConditions(l);
                WalkMod32DefConditions(r);
                return;
            }

            if (defExpr is SemanticExpression.Binary { Operator: "<<", Left: var sl })
            {
                WalkMod32DefConditions(sl);
            }
        }

        void WalkStmt(StructuredStatement st)
        {
            if (!ok)
            {
                return;
            }

            switch (st)
            {
                case StructuredStatement.Block blk:
                    foreach (var s in blk.Statements) WalkStmt(s);
                    return;
                case StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "__test.keep_alive__" }
                    }
                }:
                    return;
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign }:
                    WalkAssign(assign);
                    return;
                case StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: { } retVal } }:
                    WalkExpr(retVal, inLow32Context: narrowReturn, fromExplicitNarrow: narrowReturn);
                    return;
                case StructuredStatement.For fl:
                    WalkAssign(fl.Initializer);
                    if (!fl.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var ex in fl.ExtraInitializers) WalkAssign(ex);
                    }
                    WalkExpr(fl.Condition, inLow32Context: false);
                    WalkAssign(fl.Iterator);
                    if (!fl.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var exIt in fl.ExtraIterators) WalkAssign(exIt);
                    }
                    WalkStmt(fl.Body);
                    return;
            }

            foreach (var root in ImmediateHeaderReads(st))
            {
                WalkExpr(root, inLow32Context: false);
            }

            foreach (var ch in StructuredBlocks.Children(st))
            {
                WalkStmt(ch);
            }
        }
    }

    private static bool HasInvalidWholeValueUse(
        StructuredStatement.Block body,
        int targetId,
        HashSet<int> active,
        HashSet<int> fitsInt32,
        TypeConstraint? returnType = null)
    {
        var invalid = false;
        WalkStmt(body);
        return invalid;

        void CheckExpr(SemanticExpression expr, SemanticExpression? parent)
        {
            if (invalid)
            {
                return;
            }

            if (expr is SemanticExpression.Local l && l.Id == targetId)
            {
                if (l.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned })
                {
                    invalid = true;
                    return;
                }

                if (parent is SemanticExpression.Binary bin)
                {
                    if (bin.Operator is "<<" or ">>" or ">>u")
                    {
                        if (ReferenceEquals(bin.Left, expr))
                        {
                            invalid = true;
                        }
                        return;
                    }

                    if (bin.Operator is "/" or "/u" or "%" or "%u")
                    {
                        invalid = true;
                        return;
                    }

                    if (bin.Operator is "<" or "<=" or ">" or ">=" or "==" or "!=")
                    {
                        var other = ReferenceEquals(bin.Left, expr) ? bin.Right : bin.Left;
                        if (other.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                            || !EvalInterval(other, -1, fitsInt32, out _).FitsInt32)
                        {
                            invalid = true;
                        }
                        return;
                    }

                    if (bin.Operator is "+" or "-" or "*")
                    {
                        if (bin.Type is not TypeConstraint.Integer { Width: 32 or 64, Signedness: not Signedness.Unsigned, IsCharacter: false })
                        {
                            invalid = true;
                        }
                        return;
                    }

                    invalid = true;
                    return;
                }

                return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expr))
            {
                CheckExpr(child, expr);
            }
        }

        void CheckAssign(SemanticStatement.Assign assign)
        {
            if (assign.Target is SemanticExpression.Local tLoc && active.Contains(tLoc.Id))
            {
                // Assignment into an active narrowed local is validated by fitsInt32 / onlyLow32; still check select conditions.
                if (assign.Value is SemanticExpression.RuntimeIntrinsic { Arguments: [var cond, _, _] } sel
                    && SemanticSubstitution.IsSelect(sel.Name))
                {
                    CheckExpr(cond, sel);
                }
                return;
            }

            if (assign.Target is not SemanticExpression.Local)
            {
                CheckExpr(assign.Target, null);
            }

            CheckExpr(assign.Value, null);
        }

        void WalkStmt(StructuredStatement st)
        {
            if (invalid)
            {
                return;
            }

            switch (st)
            {
                case StructuredStatement.Block blk:
                    foreach (var s in blk.Statements) WalkStmt(s);
                    return;
                case StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "__test.keep_alive__" }
                    }
                }:
                    return;
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign }:
                    CheckAssign(assign);
                    return;
                case StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: { } retVal } }:
                    if (retVal is SemanticExpression.Local rLoc && rLoc.Id == targetId
                        && returnType is TypeConstraint.Integer { Signedness: Signedness.Unsigned } or TypeConstraint.Integer { IsCharacter: true })
                    {
                        invalid = true;
                        return;
                    }
                    CheckExpr(retVal, null);
                    return;
                case StructuredStatement.For fl:
                    CheckAssign(fl.Initializer);
                    if (!fl.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var ex in fl.ExtraInitializers) CheckAssign(ex);
                    }
                    CheckExpr(fl.Condition, null);
                    CheckAssign(fl.Iterator);
                    if (!fl.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var exIt in fl.ExtraIterators) CheckAssign(exIt);
                    }
                    WalkStmt(fl.Body);
                    return;
            }

            foreach (var root in ImmediateHeaderReads(st))
            {
                CheckExpr(root, null);
            }

            foreach (var ch in StructuredBlocks.Children(st))
            {
                WalkStmt(ch);
            }
        }
    }

    private static StructuredStatement.Block ApplyWidenedNarrowing(
        StructuredStatement.Block root,
        HashSet<int> accepted,
        HashSet<int> onlyLow32)
    {
        TypeConstraint.Integer Int32(EvidenceSet ev) => new(32, Signedness.Signed, ev);

        SemanticExpression RewriteNarrowedValueExpr(SemanticExpression expr, bool wrapLow32Constant)
        {
            var i32 = Int32(expr.Evidence);
            if (expr is SemanticExpression.Constant c && SemanticConstants.TryInt64(c, out var raw))
            {
                if (wrapLow32Constant || raw is >= int.MinValue and <= int.MaxValue)
                {
                    return new SemanticExpression.Constant(unchecked((int)raw), i32, c.Evidence);
                }

                return expr;
            }

            if (IsLowMaskedNonNegativeClrCount(expr, out var countExpr))
            {
                return RewriteGeneralExpr(countExpr);
            }

            if (expr is SemanticExpression.Local l && accepted.Contains(l.Id))
            {
                return l with { Type = Int32(l.Evidence) };
            }

            if (expr is SemanticExpression.Unary
                {
                    Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" or "cast" or "truncate",
                    Operand: var inner
                } convUnary)
            {
                var mappedInner = RewriteNarrowedValueExpr(inner, wrapLow32Constant);
                if (mappedInner.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed, IsCharacter: false })
                {
                    return mappedInner;
                }

                if (mappedInner.Type is TypeConstraint.Integer { Width: < 32, IsCharacter: false })
                {
                    return new SemanticExpression.Unary("int_convert", mappedInner, i32, expr.Evidence);
                }

                return convUnary with { Operand = RewriteGeneralExpr(inner) };
            }

            if (expr is SemanticExpression.Binary
                {
                    Operator: ("+" or "-" or "*") and var op,
                    Left: var left,
                    Right: var right
                })
            {
                return new SemanticExpression.Binary(
                    op,
                    RewriteNarrowedValueExpr(left, wrapLow32Constant),
                    RewriteNarrowedValueExpr(right, wrapLow32Constant),
                    i32,
                    expr.Evidence);
            }

            if (expr is SemanticExpression.Binary
                {
                    Operator: "<<",
                    Left: var shLeft2,
                    Right: var shRight2
                }
                && SemanticConstants.TryInt64(shRight2, out var shAmt2)
                && shAmt2 is >= 0 and < 32)
            {
                return new SemanticExpression.Binary(
                    "<<",
                    RewriteNarrowedValueExpr(shLeft2, wrapLow32Constant),
                    new SemanticExpression.Constant((int)shAmt2, i32, shRight2.Evidence),
                    i32,
                    expr.Evidence);
            }

            if (expr is SemanticExpression.RuntimeIntrinsic { Arguments: [var cond, var wt, var wf] } sel
                && SemanticSubstitution.IsSelect(sel.Name))
            {
                return sel with
                {
                    Arguments =
                    [
                        RewriteGeneralExpr(cond),
                        RewriteNarrowedValueExpr(wt, wrapLow32Constant),
                        RewriteNarrowedValueExpr(wf, wrapLow32Constant)
                    ],
                    Type = i32
                };
            }

            return RewriteGeneralExpr(expr);
        }

        SemanticExpression RewriteGeneralExpr(SemanticExpression expr)
        {
            if (expr is SemanticExpression.Local l && accepted.Contains(l.Id))
            {
                return l with { Type = Int32(l.Evidence) };
            }

            if (expr is SemanticExpression.Unary
                {
                    Operator: "truncate" or "cast" or "int_convert",
                    Type: TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed, IsCharacter: false },
                    Operand: var truncOp
                })
            {
                if (truncOp is SemanticExpression.Local tl && accepted.Contains(tl.Id))
                {
                    return tl with { Type = Int32(tl.Evidence) };
                }

                if (truncOp is SemanticExpression.RuntimeIntrinsic { Arguments: [_, var wt, var wf] } sel
                    && SemanticSubstitution.IsSelect(sel.Name)
                    && (ContainsAcceptedLocal(wt, accepted) || ContainsAcceptedLocal(wf, accepted)))
                {
                    return RewriteNarrowedValueExpr(sel, wrapLow32Constant: true);
                }
            }

            if (expr is SemanticExpression.Unary
                {
                    Operator: "sign_extend" or "int_convert" or "cast",
                    Type: TypeConstraint.Integer { Width: 64 },
                    Operand: SemanticExpression.Local extLoc
                } extUnary
                && accepted.Contains(extLoc.Id))
            {
                return extUnary with { Operand = extLoc with { Type = Int32(extLoc.Evidence) } };
            }

            if (expr is SemanticExpression.ArrayElement el)
            {
                var is1D = el.Second is null && el.ExtraIndices.IsDefaultOrEmpty;
                var newIdx = is1D && ContainsAcceptedLocal(el.Index, accepted)
                    ? RewriteNarrowedValueExpr(el.Index, wrapLow32Constant: true)
                    : RewriteGeneralExpr(el.Index);
                return el with
                {
                    Array = RewriteGeneralExpr(el.Array),
                    Index = newIdx,
                    Second = el.Second is null ? null : RewriteGeneralExpr(el.Second),
                    ExtraIndices = el.ExtraIndices.IsDefaultOrEmpty
                        ? el.ExtraIndices
                        : [.. el.ExtraIndices.Select(RewriteGeneralExpr)]
                };
            }

            if (expr is SemanticExpression.Binary
                {
                    Operator: "<" or "<=" or ">" or ">=" or "==" or "!=",
                    Left: var cLeft,
                    Right: var cRight
                } cmp
                && (IsAcceptedDirect(cLeft, accepted) || IsAcceptedDirect(cRight, accepted)))
            {
                var lNarrow = TryNarrowComparisonSide(cLeft);
                var rNarrow = TryNarrowComparisonSide(cRight);
                if (lNarrow is not null && rNarrow is not null)
                {
                    return cmp with { Left = lNarrow, Right = rNarrow };
                }
            }

            if (expr is SemanticExpression.Binary
                {
                    Operator: "*",
                    Type: TypeConstraint.Integer { Width: 64 } wideMulType,
                    Left: var mLeft,
                    Right: var mRight
                } mulBin
                && (IsAcceptedDirect(mLeft, accepted) || IsAcceptedDirect(mRight, accepted)))
            {
                return mulBin with
                {
                    Left = WrapWideIfNarrowed(RewriteGeneralExpr(mLeft), wideMulType),
                    Right = WrapWideIfNarrowed(RewriteGeneralExpr(mRight), wideMulType)
                };
            }

            if (expr is SemanticExpression.Binary
                {
                    Operator: "+" or "-",
                    Type: TypeConstraint.Integer { Width: 64 },
                    Left: var aLeft,
                    Right: var aRight
                } addBin
                && (IsAcceptedDirect(aLeft, accepted) || IsAcceptedDirect(aRight, accepted)))
            {
                var lTry = TryNarrowComparisonSide(aLeft);
                var rTry = TryNarrowComparisonSide(aRight);
                if (lTry is not null && rTry is not null)
                {
                    return addBin with { Left = lTry, Right = rTry, Type = Int32(addBin.Evidence) };
                }
            }

            return expr switch
            {
                SemanticExpression.Unary u => u with { Operand = RewriteGeneralExpr(u.Operand) },
                SemanticExpression.Binary b => b with { Left = RewriteGeneralExpr(b.Left), Right = RewriteGeneralExpr(b.Right) },
                SemanticExpression.Call c => c with
                {
                    Receiver = c.Receiver is null ? null : RewriteGeneralExpr(c.Receiver),
                    Arguments = [.. c.Arguments.Select(RewriteGeneralExpr)],
                    StructureReturn = c.StructureReturn is null ? null : RewriteGeneralExpr(c.StructureReturn)
                },
                SemanticExpression.RuntimeIntrinsic r => r with
                {
                    Arguments = [.. r.Arguments.Select(RewriteGeneralExpr)],
                    StructureReturn = r.StructureReturn is null ? null : RewriteGeneralExpr(r.StructureReturn)
                },
                SemanticExpression.Field f => f with { Receiver = f.Receiver is null ? null : RewriteGeneralExpr(f.Receiver) },
                SemanticExpression.NewObject n => n with { Arguments = [.. n.Arguments.Select(RewriteGeneralExpr)] },
                SemanticExpression.NewArray na => na.MapOperands(RewriteGeneralExpr),
                SemanticExpression.AddressOf ao => ao with { Target = RewriteGeneralExpr(ao.Target) },
                SemanticExpression.Dereference d => d with { Pointer = RewriteGeneralExpr(d.Pointer) },
                SemanticExpression.StackAlloc sa => sa with { Count = RewriteGeneralExpr(sa.Count) },
                SemanticExpression.Await aw => aw with { Expression = RewriteGeneralExpr(aw.Expression) },
                _ => expr
            };
        }

        SemanticExpression? TryNarrowComparisonSide(SemanticExpression side)
        {
            if (side is SemanticExpression.Local l && accepted.Contains(l.Id))
            {
                return l with { Type = Int32(l.Evidence) };
            }

            if (TryUnwrapAtomicInt32(side, out var atomic))
            {
                return RewriteGeneralExpr(atomic);
            }

            return null;
        }

        SemanticExpression WrapWideIfNarrowed(SemanticExpression operand, TypeConstraint wideType) =>
            operand.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed, IsCharacter: false }
                ? new SemanticExpression.Unary("sign_extend", operand, wideType, operand.Evidence)
                : operand;

        SemanticStatement.Assign RewriteAssign(SemanticStatement.Assign assign)
        {
            if (assign.Target is SemanticExpression.Local tLoc && accepted.Contains(tLoc.Id))
            {
                var i32 = Int32(tLoc.Evidence);
                var newTarget = tLoc with { Type = i32 };
                if (assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized", Arguments.IsEmpty: true } uninit)
                {
                    return assign with { Target = newTarget, Value = uninit with { Type = i32 } };
                }

                var wrapLow32 = onlyLow32.Contains(tLoc.Id);
                return assign with
                {
                    Target = newTarget,
                    Value = RewriteNarrowedValueExpr(assign.Value, wrapLow32)
                };
            }

            return assign with
            {
                Target = RewriteGeneralExpr(assign.Target),
                Value = RewriteGeneralExpr(assign.Value)
            };
        }

        StructuredStatement.Block RewriteBlock(StructuredStatement.Block blk) =>
            blk with { Statements = [.. blk.Statements.Select(RewriteStmt)] };

        StructuredStatement RewriteStmt(StructuredStatement st) => st switch
        {
            StructuredStatement.Block b => RewriteBlock(b),
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign a } s => s with { Statement = RewriteAssign(a) },
            StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: { } rv } r } s =>
                s with { Statement = r with { Value = RewriteGeneralExpr(rv) } },
            StructuredStatement.Semantic s => StructuredExpressionMap.Map(s, RewriteGeneralExpr),
            StructuredStatement.If iff => iff with
            {
                Condition = RewriteGeneralExpr(iff.Condition),
                Then = RewriteBlock(iff.Then),
                Else = iff.Else is null ? null : RewriteBlock(iff.Else)
            },
            StructuredStatement.While w => w with
            {
                Condition = RewriteGeneralExpr(w.Condition),
                Body = RewriteBlock(w.Body)
            },
            StructuredStatement.DoWhile dw => dw with
            {
                Condition = RewriteGeneralExpr(dw.Condition),
                Body = RewriteBlock(dw.Body)
            },
            StructuredStatement.For fl => fl with
            {
                Initializer = RewriteAssign(fl.Initializer),
                ExtraInitializers = fl.ExtraInitializers.IsDefaultOrEmpty
                    ? fl.ExtraInitializers
                    : [.. fl.ExtraInitializers.Select(RewriteAssign)],
                Condition = RewriteGeneralExpr(fl.Condition),
                Iterator = RewriteAssign(fl.Iterator),
                ExtraIterators = fl.ExtraIterators.IsDefaultOrEmpty
                    ? fl.ExtraIterators
                    : [.. fl.ExtraIterators.Select(RewriteAssign)],
                Body = RewriteBlock(fl.Body)
            },
            StructuredStatement.ForEach fe => fe with
            {
                Collection = RewriteGeneralExpr(fe.Collection),
                Body = RewriteBlock(fe.Body)
            },
            StructuredStatement.Using u => u with
            {
                Initializer = RewriteGeneralExpr(u.Initializer),
                Body = RewriteBlock(u.Body)
            },
            StructuredStatement.Switch sw => sw with
            {
                Selector = RewriteGeneralExpr(sw.Selector),
                Cases = [.. sw.Cases.Select(c => c with
                {
                    Matches = [.. c.Matches.Select(RewriteGeneralExpr)],
                    Body = RewriteBlock(c.Body)
                })],
                Default = RewriteBlock(sw.Default)
            },
            StructuredStatement.GotoCase { CaseValue: { } cv } gc => gc with { CaseValue = RewriteGeneralExpr(cv) },
            StructuredStatement.Try tr => tr with
            {
                Body = RewriteBlock(tr.Body),
                Handler = RewriteBlock(tr.Handler),
                Catches = tr.Catches.IsDefaultOrEmpty
                    ? tr.Catches
                    : [.. tr.Catches.Select(c => c with
                    {
                        Filter = c.Filter is null ? null : RewriteGeneralExpr(c.Filter),
                        Body = RewriteBlock(c.Body)
                    })],
                Finally = tr.Finally is null ? null : RewriteBlock(tr.Finally)
            },
            _ => st
        };

        return RewriteBlock(root);

        static bool IsAcceptedDirect(SemanticExpression expr, HashSet<int> accepted) =>
            (expr is SemanticExpression.Local l && accepted.Contains(l.Id))
            || (expr is SemanticExpression.Unary { Operator: "sign_extend" or "truncate" or "cast" or "int_convert", Operand: SemanticExpression.Local ul }
                && accepted.Contains(ul.Id));

        static bool ContainsAcceptedLocal(SemanticExpression expr, HashSet<int> accepted) =>
            SemanticExpressionWalk.All(expr).Any(n => n is SemanticExpression.Local l && accepted.Contains(l.Id));
    }

    private static IEnumerable<SemanticExpression> ImmediateHeaderReads(StructuredStatement st) => st switch
    {
        StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var aVal } } => [aVal],
        StructuredStatement.Semantic sem => SemanticExpressionWalk.Roots(sem.Statement),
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
