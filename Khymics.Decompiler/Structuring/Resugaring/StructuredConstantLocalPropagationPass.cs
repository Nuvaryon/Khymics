using System.Collections.Immutable;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 只赋一次、值是数值 / 字串字面量、之后从未改写的局部，把字面量回填到各个读处并删掉声明。
///
/// clang 会把多处出现的同一个常量放进常量池、装进一个寄存器复用（<c>fmov d8, #500.0</c> 然后
/// 十几处 <c>str d8</c>），结构化之后就成了 <c>double num = 500.0;</c> 加一串 <c>num</c>。源码里写的是
/// 字面量本身。单次使用的已经由 <see cref="ExpressionInliningPass"/> 内联，这里补多次使用的那一类。
/// 只动纯读：被当赋值目标、<c>++</c>/<c>--</c> 操作数、byref 实参的都算改写，不碰。
///
/// 赋了不止一次、但每次都是同一个字面量（值与类型都相同）的局部同理：clang 把各臂里同一个常数实参合并成汇合处的 φ
/// （ChainOffer.RefreshChainState 三个臂里都是 <c>text3 = "%"</c>，汇合处 <c>text2.Replace(text3, text)</c>）。
/// 每次读时 C# 都能证明已赋值（<see cref="StructuredDefiniteAssignment"/>），读到的就只能是那个字面量。声明占位
/// （<c>v = Uninitialized()</c>）不算写——它发射成不带初值的声明，定值分析也不把它当写。
/// </summary>
public sealed class StructuredConstantLocalPropagationPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);

        var capturedSymbols = context.Semantic.Locals.Symbols.Values
            .Where(sym => sym.IsCaptured)
            .Select(sym => sym.Id)
            .ToHashSet();
        body = FoldWidthMasks(body);
        var gotoPaths = CollectGotoPaths(body);
        var state = new Scan(gotoPaths);
        state.Block(body, [], loopDepth: 0);
        // 没有读的常量写不是这里的事（留给 UnusedAssign 按它的规矩判）。
        var propagate = state.Constants
            .Where(entry => !capturedSymbols.Contains(entry.Key)
                && state.Writes.GetValueOrDefault(entry.Key) == 1
                && (context.AllowSingleUseInlining
                    ? state.Reads.GetValueOrDefault(entry.Key) > 0
                    : state.Reads.GetValueOrDefault(entry.Key) > 1)
                && !state.Mutated.Contains(entry.Key)
                && !state.ReadOutsideDominance.Contains(entry.Key))
            .ToDictionary(entry => entry.Key, entry => (SemanticExpression)entry.Value);
        var repeated = state.Constants
            .Where(entry => !capturedSymbols.Contains(entry.Key)
                && state.Writes.GetValueOrDefault(entry.Key) > 1
                && state.Reads.GetValueOrDefault(entry.Key) > 0
                && !state.Mutated.Contains(entry.Key))
            .Select(entry => entry.Key)
            .ToHashSet();
        if (repeated.Count > 0)
        {
            var unproven = StructuredDefiniteAssignment.Unproven(body, repeated, out var supported);
            foreach (var id in supported ? repeated.Except(unproven) : [])
            {
                propagate[id] = state.Constants[id];
            }
        }

        foreach (var (id, lenInfo) in state.ArrayLengths)
        {
            if (capturedSymbols.Contains(id)
                || propagate.ContainsKey(id)
                || state.Writes.GetValueOrDefault(id) != 1
                || state.Reads.GetValueOrDefault(id) <= 0
                || state.Mutated.Contains(id)
                || state.ReadOutsideDominance.Contains(id)
                || state.MaxReadLoopDepth.GetValueOrDefault(id) > lenInfo.DefLoopDepth
                || !IsImmutableArrayOwner(lenInfo.ArrayReceiver, state)
                || !ImmediatelyEvaluatesLocal(lenInfo.Site, id))
            {
                continue;
            }

            propagate[id] = lenInfo.Expression;
        }

        foreach (var (id, copyInfo) in state.LocalCopies)
        {
            var srcId = copyInfo.Source.Id;
            var effectiveSrcType = copyInfo.Source.Type is TypeConstraint.Conflict
                && state.SingleAssignRhsType.TryGetValue(srcId, out var rhsSrcType)
                && rhsSrcType is not null
                    ? rhsSrcType
                    : copyInfo.Source.Type;
            if (capturedSymbols.Contains(id)
                || capturedSymbols.Contains(srcId)
                || propagate.ContainsKey(id)
                || state.Writes.GetValueOrDefault(id) != 1
                || state.Reads.GetValueOrDefault(id) <= 0
                || state.Mutated.Contains(id)
                || state.ReadOutsideDominance.Contains(id)
                || state.ReadByStoreIntrinsic.Contains(id)
                || state.Mutated.Contains(srcId)
                || state.Writes.GetValueOrDefault(srcId) > 1
                || state.SourceModifiedAfterCopy.Contains(id)
                || (state.DefLoopDepth.TryGetValue(srcId, out var srcDepth)
                    && srcDepth > 0
                    && state.MaxReadLoopDepth.GetValueOrDefault(id) > srcDepth)
                || !AreCopyTypesCompatible(copyInfo.TargetType, effectiveSrcType, state.UsedInOverloadOrReceiver.Contains(id)))
            {
                continue;
            }

            propagate[id] = ReferenceEquals(effectiveSrcType, copyInfo.Source.Type)
                ? copyInfo.Source
                : copyInfo.Source with { Type = effectiveSrcType };
        }

        if (propagate.Count > 1)
        {
            foreach (var key in propagate.Keys.ToList())
            {
                var cur = propagate[key];
                for (var step = 0; step < 8 && cur is SemanticExpression.Local nextLoc && propagate.TryGetValue(nextLoc.Id, out var deeper); step++)
                {
                    if (deeper is SemanticExpression.Local dl && dl.Id == key)
                    {
                        break;
                    }

                    cur = deeper;
                }

                propagate[key] = cur;
            }
        }

        var rewritten = propagate.Count == 0 ? body : RewriteBlock(body, propagate);
        return FoldStackedIntegerOffsets(rewritten);
    }

    private static bool IsImmutableArrayOwner(SemanticExpression receiver, Scan state) =>
        receiver switch
        {
            SemanticExpression.Parameter param =>
                param.Type is not TypeConstraint.ManagedByRef && !state.MutatedParameters.Contains(param.Index),
            SemanticExpression.Local local =>
                local.Type is not TypeConstraint.ManagedByRef
                && state.Writes.GetValueOrDefault(local.Id) == 1
                && !state.Mutated.Contains(local.Id)
                && !state.ReadOutsideDominance.Contains(local.Id),
            _ => false
        };

    private static bool ImmediatelyEvaluatesLocal((StructuredStatement.Block Block, int Index) site, int localId)
    {
        if (site.Index + 1 >= site.Block.Statements.Length)
        {
            return false;
        }

        var next = site.Block.Statements[site.Index + 1];
        return next switch
        {
            StructuredStatement.Semantic sem => UnconditionallyEvaluates(sem.Statement, localId),
            StructuredStatement.If cond => UnconditionallyEvaluatesExpr(cond.Condition, localId),
            StructuredStatement.While loop => UnconditionallyEvaluatesExpr(loop.Condition, localId),
            StructuredStatement.Switch sw => UnconditionallyEvaluatesExpr(sw.Selector, localId),
            StructuredStatement.For loop =>
                UnconditionallyEvaluates(loop.Initializer, localId) || UnconditionallyEvaluatesExpr(loop.Condition, localId),
            StructuredStatement.ForEach loop => UnconditionallyEvaluatesExpr(loop.Collection, localId),
            StructuredStatement.Using scope => UnconditionallyEvaluatesExpr(scope.Initializer, localId),
            _ => false
        };

        static bool UnconditionallyEvaluates(SemanticStatement stmt, int id) =>
            stmt switch
            {
                SemanticStatement.Assign assign =>
                    (assign.Target is not SemanticExpression.Local && UnconditionallyEvaluatesExpr(assign.Target, id))
                    || UnconditionallyEvaluatesExpr(assign.Value, id),
                SemanticStatement.Expression expr => UnconditionallyEvaluatesExpr(expr.Value, id),
                SemanticStatement.Return { Value: { } val } => UnconditionallyEvaluatesExpr(val, id),
                SemanticStatement.Throw thr => UnconditionallyEvaluatesExpr(thr.Value, id),
                SemanticStatement.ConditionalBranch br => UnconditionallyEvaluatesExpr(br.Condition, id),
                SemanticStatement.StoreIntrinsic st => st.Arguments.Any(a => UnconditionallyEvaluatesExpr(a, id)),
                _ => false
            };

        static bool UnconditionallyEvaluatesExpr(SemanticExpression expr, int id) =>
            expr switch
            {
                SemanticExpression.Local loc => loc.Id == id,
                SemanticExpression.Unary u => UnconditionallyEvaluatesExpr(u.Operand, id),
                SemanticExpression.Binary { Operator: "&&" or "||" } sc => UnconditionallyEvaluatesExpr(sc.Left, id),
                SemanticExpression.Binary b => UnconditionallyEvaluatesExpr(b.Left, id) || UnconditionallyEvaluatesExpr(b.Right, id),
                SemanticExpression.Field { Receiver: { } r } => UnconditionallyEvaluatesExpr(r, id),
                SemanticExpression.ArrayElement el =>
                    UnconditionallyEvaluatesExpr(el.Array, id)
                    || UnconditionallyEvaluatesExpr(el.Index, id)
                    || (el.Second is { } s && UnconditionallyEvaluatesExpr(s, id))
                    || (!el.ExtraIndices.IsDefaultOrEmpty && el.ExtraIndices.Any(x => UnconditionallyEvaluatesExpr(x, id))),
                SemanticExpression.Call call =>
                    (call.Receiver is { } cr && UnconditionallyEvaluatesExpr(cr, id))
                    || call.Arguments.Any(a => UnconditionallyEvaluatesExpr(a, id)),
                SemanticExpression.NewObject no => no.Arguments.Any(a => UnconditionallyEvaluatesExpr(a, id)),
                SemanticExpression.NewArray na =>
                    UnconditionallyEvaluatesExpr(na.Length, id)
                    || (!na.ExtraLengths.IsDefaultOrEmpty && na.ExtraLengths.Any(x => UnconditionallyEvaluatesExpr(x, id)))
                    || (!na.Elements.IsDefaultOrEmpty && na.Elements.Any(x => UnconditionallyEvaluatesExpr(x, id))),
                SemanticExpression.RuntimeIntrinsic ri when SemanticSubstitution.IsSelect(ri.Name) && ri.Arguments.Length > 0 =>
                    UnconditionallyEvaluatesExpr(ri.Arguments[0], id),
                SemanticExpression.RuntimeIntrinsic ri => ri.Arguments.Any(a => UnconditionallyEvaluatesExpr(a, id)),
                _ => false
            };
    }

    internal static StructuredStatement.Block FoldStackedIntegerOffsets(StructuredStatement.Block body) =>
        (StructuredStatement.Block)StructuredExpressionMap.Map(body, FoldSingleOffsetNode);

    private static SemanticExpression FoldSingleOffsetNode(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: "+" or "-" } outer)
        {
            return expression;
        }

        var outerKind = ClassifyIntegerOffsetType(outer.Type);
        if (outerKind.Kind == 0)
        {
            return expression;
        }

        SemanticExpression? baseExpr = null;
        SemanticExpression.Constant? constTemplate = null;
        Int128 d1 = 0;
        Int128 d2 = 0;

        if (outer.Left is SemanticExpression.Binary { Operator: "+" or "-" } leftInner
            && ClassifyIntegerOffsetType(leftInner.Type) == outerKind
            && outer.Right is SemanticExpression.Constant rightConst
            && SemanticConstants.TryInt64(rightConst, out var c2Right))
        {
            d2 = outer.Operator == "-" ? -(Int128)c2Right : c2Right;
            if (leftInner.Right is SemanticExpression.Constant innerRightConst
                && SemanticConstants.TryInt64(innerRightConst, out var c1Right))
            {
                baseExpr = leftInner.Left;
                constTemplate = rightConst;
                d1 = leftInner.Operator == "-" ? -(Int128)c1Right : c1Right;
            }
            else if (leftInner.Operator == "+"
                     && leftInner.Left is SemanticExpression.Constant innerLeftConst
                     && SemanticConstants.TryInt64(innerLeftConst, out var c1Left))
            {
                baseExpr = leftInner.Right;
                constTemplate = rightConst;
                d1 = c1Left;
            }
        }
        else if (outer.Operator == "+"
                 && outer.Left is SemanticExpression.Constant leftConst
                 && SemanticConstants.TryInt64(leftConst, out var c2Left)
                 && outer.Right is SemanticExpression.Binary { Operator: "+" or "-" } rightInner
                 && ClassifyIntegerOffsetType(rightInner.Type) == outerKind)
        {
            d2 = c2Left;
            if (rightInner.Right is SemanticExpression.Constant innerRightConst
                && SemanticConstants.TryInt64(innerRightConst, out var c1Right))
            {
                baseExpr = rightInner.Left;
                constTemplate = innerRightConst;
                d1 = rightInner.Operator == "-" ? -(Int128)c1Right : c1Right;
            }
            else if (rightInner.Operator == "+"
                     && rightInner.Left is SemanticExpression.Constant innerLeftConst
                     && SemanticConstants.TryInt64(innerLeftConst, out var c1Left))
            {
                baseExpr = rightInner.Right;
                constTemplate = innerLeftConst;
                d1 = c1Left;
            }
        }

        if (baseExpr is null
            || constTemplate is null
            || baseExpr.Type is TypeConstraint.Float or TypeConstraint.Integer { Width: < 32 } or TypeConstraint.Integer { IsCharacter: true })
        {
            return expression;
        }

        var sum = d1 + d2;
        Int128 minVal = outerKind.Width == 64 ? long.MinValue : int.MinValue;
        Int128 maxVal = outerKind.Width == 64 ? long.MaxValue : int.MaxValue;
        if (sum < minVal || sum > maxVal)
        {
            return expression;
        }

        if (sum == 0)
        {
            return baseExpr;
        }

        if (sum < 0 && -sum > maxVal)
        {
            return expression;
        }

        var op = sum < 0 ? "-" : "+";
        var absVal = (long)(sum < 0 ? -sum : sum);
        object rawVal = outerKind.Width == 64 && constTemplate.Value is long or ulong
            ? absVal
            : (int)absVal;
        return new SemanticExpression.Binary(
            op,
            baseExpr,
            new SemanticExpression.Constant(rawVal, constTemplate.Type, constTemplate.Evidence),
            outer.Type,
            outer.Evidence);
    }

    private static (int Kind, int Width) ClassifyIntegerOffsetType(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Integer { Width: (32 or 64) and var w, IsCharacter: false } => (1, w),
            TypeConstraint.Unknown => (2, 32),
            TypeConstraint.Conflict conflict when !ContainsFloat(conflict) => (2, 32),
            _ => (0, 0)
        };

    private static bool ContainsFloat(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Float => true,
            TypeConstraint.Conflict c => ContainsFloat(c.Left) || ContainsFloat(c.Right),
            _ => false
        };

    /// <summary>
    /// 一遍扫描：每个局部的写次数、首个字面量写、被改写的、以及"有读不在写的支配范围内"的。
    /// 支配按结构判：写在块 B 第 i 句，读必须落在 B 的第 j 句（j &gt; i）之内（含嵌套），
    /// 且第 i 句之后到读之间没有 goto 的落点（从标签进来的路径没走过那句写）。
    /// 循环里先读后写、写在 if 一臂而读在另一臂 / 之后，都不算被支配。
    /// </summary>
    private readonly record struct ArrayLengthInfo(
        SemanticExpression Expression,
        SemanticExpression ArrayReceiver,
        (StructuredStatement.Block Block, int Index) Site,
        int DefLoopDepth);

    private readonly record struct LocalCopyInfo(
        SemanticExpression.Local Source,
        TypeConstraint TargetType,
        (StructuredStatement.Block Block, int Index) Site);

    private static bool AreCopyTypesCompatible(TypeConstraint target, TypeConstraint source, bool usedInOverloadOrReceiver)
    {
        if (target is TypeConstraint.ManagedByRef or TypeConstraint.Conflict
            || source is TypeConstraint.ManagedByRef or TypeConstraint.Conflict)
        {
            return false;
        }

        if (target is TypeConstraint.Unknown && source is TypeConstraint.Unknown)
        {
            return true;
        }

        if (target is TypeConstraint.Unknown || source is TypeConstraint.Unknown)
        {
            return false;
        }

        if (CSharpTypeRenderer.RenderName(target) == CSharpTypeRenderer.RenderName(source))
        {
            return true;
        }

        return !usedInOverloadOrReceiver
            && target is TypeConstraint.Integer { Width: 32, IsCharacter: false }
            && source is TypeConstraint.Integer { Width: 16, Signedness: Signedness.Unsigned, IsCharacter: true };
    }

    private static StructuredStatement.Block FoldWidthMasks(StructuredStatement.Block body)
    {
        var singleRhsTypes = new Dictionary<int, TypeConstraint?>();
        void CollectDefs(StructuredStatement stmt)
        {
            switch (stmt)
            {
                case StructuredStatement.Block blk:
                    foreach (var child in blk.Statements) CollectDefs(child);
                    return;
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local loc, Value: var rhs } }:
                    if (rhs is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized", Arguments.Length: 0 })
                    {
                        return;
                    }

                    singleRhsTypes[loc.Id] = singleRhsTypes.ContainsKey(loc.Id) ? null : rhs.Type;
                    return;
            }

            foreach (var childBlk in StructuredBlocks.Children(stmt))
            {
                CollectDefs(childBlk);
            }
        }

        CollectDefs(body);
        var changed = false;
        var mapped = (StructuredStatement.Block)StructuredExpressionMap.Map(body, expr =>
        {
            if (expr is not SemanticExpression.Binary { Operator: "&", Left: var left, Right: var right })
            {
                return expr;
            }

            SemanticExpression? valueOperand = null;
            long maskValue = 0;
            if (SemanticConstants.TryInt64(right, out var rMask))
            {
                valueOperand = left;
                maskValue = rMask;
            }
            else if (SemanticConstants.TryInt64(left, out var lMask))
            {
                valueOperand = right;
                maskValue = lMask;
            }

            if (valueOperand is null || maskValue <= 0)
            {
                return expr;
            }

            if (!TryUnwrapUnsignedNarrowValue(valueOperand, singleRhsTypes, out var unwrapped, out var widthBits))
            {
                return expr;
            }

            var fullMask = (1L << widthBits) - 1L;
            if ((maskValue & fullMask) != fullMask)
            {
                return expr;
            }

            changed = true;
            return unwrapped;
        });

        return changed ? mapped : body;

        static bool TryUnwrapUnsignedNarrowValue(
            SemanticExpression expr,
            Dictionary<int, TypeConstraint?> rhsTypes,
            out SemanticExpression unwrapped,
            out int widthBits)
        {
            var cur = expr;
            while (cur is SemanticExpression.Unary
                {
                    Operator: "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "cast",
                    Operand: var inner
                }
                && (inner.Type is TypeConstraint.Integer { Width: <= 16, Signedness: Signedness.Unsigned }
                    || (inner is SemanticExpression.Local innerLoc
                        && rhsTypes.TryGetValue(innerLoc.Id, out var innerRhs)
                        && innerRhs is TypeConstraint.Integer { Width: <= 16, Signedness: Signedness.Unsigned })))
            {
                cur = inner;
            }

            if (cur.Type is TypeConstraint.Integer { Width: (8 or 16) and var directW, Signedness: Signedness.Unsigned })
            {
                unwrapped = cur;
                widthBits = directW;
                return true;
            }

            if (cur is SemanticExpression.Local loc
                && rhsTypes.TryGetValue(loc.Id, out var rhsType)
                && rhsType is TypeConstraint.Integer { Width: (8 or 16) and var rhsW, Signedness: Signedness.Unsigned })
            {
                unwrapped = cur;
                widthBits = rhsW;
                return true;
            }

            unwrapped = expr;
            widthBits = 0;
            return false;
        }
    }

    private static Dictionary<string, List<(StructuredStatement.Block Block, int Index)[]>> CollectGotoPaths(StructuredStatement.Block root)
    {
        var result = new Dictionary<string, List<(StructuredStatement.Block Block, int Index)[]>>(StringComparer.Ordinal);
        var path = new List<(StructuredStatement.Block Block, int Index)>();
        WalkBlock(root);
        return result;

        void WalkBlock(StructuredStatement.Block blk)
        {
            for (var i = 0; i < blk.Statements.Length; i++)
            {
                path.Add((blk, i));
                WalkStmt(blk.Statements[i]);
                path.RemoveAt(path.Count - 1);
            }
        }

        void WalkStmt(StructuredStatement st)
        {
            if (st is StructuredStatement.Goto gt)
            {
                if (!result.TryGetValue(gt.TargetLabel, out var list))
                {
                    result[gt.TargetLabel] = list = [];
                }

                list.Add([.. path]);
                return;
            }

            if (st is StructuredStatement.Block inner)
            {
                WalkBlock(inner);
                return;
            }

            foreach (var child in StructuredBlocks.Children(st))
            {
                WalkBlock(child);
            }
        }
    }

    private sealed class Scan(Dictionary<string, List<(StructuredStatement.Block Block, int Index)[]>> gotoPaths)
    {
        public Dictionary<int, int> Writes { get; } = [];

        public Dictionary<int, TypeConstraint?> SingleAssignRhsType { get; } = [];

        public Dictionary<int, int> DefLoopDepth { get; } = [];

        public Dictionary<int, SemanticExpression.Constant> Constants { get; } = [];

        public Dictionary<int, ArrayLengthInfo> ArrayLengths { get; } = [];

        public Dictionary<int, LocalCopyInfo> LocalCopies { get; } = [];

        public HashSet<int> SourceModifiedAfterCopy { get; } = [];

        public HashSet<int> ReadByStoreIntrinsic { get; } = [];

        public HashSet<int> UsedInOverloadOrReceiver { get; } = [];

        public HashSet<int> Mutated { get; } = [];

        public HashSet<int> MutatedParameters { get; } = [];

        public HashSet<int> ReadOutsideDominance { get; } = [];

        public Dictionary<int, int> Reads { get; } = [];

        public Dictionary<int, int> MaxReadLoopDepth { get; } = [];

        private readonly Dictionary<int, (StructuredStatement.Block Block, int Index)> _writeSite = [];
        private readonly Dictionary<int, List<int>> _copiesBySource = [];

        public void Block(StructuredStatement.Block block, List<(StructuredStatement.Block Block, int Index)> path, int loopDepth)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                path.Add((block, index));
                Statement(block.Statements[index], path, loopDepth);
                path.RemoveAt(path.Count - 1);
            }
        }

        private void Statement(StructuredStatement statement, List<(StructuredStatement.Block Block, int Index)> path, int loopDepth)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic { Statement: var semantic }:
                    Semantic(semantic, path, loopDepth);
                    break;
                case StructuredStatement.Block block:
                    Block(block, path, loopDepth);
                    break;
                case StructuredStatement.If conditional:
                    Expression(conditional.Condition, path, loopDepth);
                    Block(conditional.Then, path, loopDepth);
                    if (conditional.Else is { } otherwise)
                    {
                        Block(otherwise, path, loopDepth);
                    }

                    break;
                case StructuredStatement.While loop:
                    // 条件在体之后也会再算：先按体扫，再扫条件，才能发现"循环里先读后写"。
                    Expression(loop.Condition, path, loopDepth + 1);
                    Block(loop.Body, path, loopDepth + 1);
                    Expression(loop.Condition, path, loopDepth + 1);
                    break;
                case StructuredStatement.DoWhile loop:
                    Block(loop.Body, path, loopDepth + 1);
                    Expression(loop.Condition, path, loopDepth + 1);
                    Block(loop.Body, path, loopDepth + 1);
                    break;
                case StructuredStatement.For loop:
                    if (loop.Initializer.Target is SemanticExpression.Local induction)
                    {
                        Mutated.Add(induction.Id);
                    }

                    Semantic(loop.Initializer, path, loopDepth);
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraInitializers)
                        {
                            if (extra.Target is SemanticExpression.Local extraInit)
                            {
                                Mutated.Add(extraInit.Id);
                            }

                            Semantic(extra, path, loopDepth);
                        }
                    }

                    Expression(loop.Condition, path, loopDepth + 1);
                    Block(loop.Body, path, loopDepth + 1);
                    Semantic(loop.Iterator, path, loopDepth + 1);
                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraIterators)
                        {
                            if (extra.Target is SemanticExpression.Local extraStep)
                            {
                                Mutated.Add(extraStep.Id);
                            }

                            Semantic(extra, path, loopDepth + 1);
                        }
                    }

                    Expression(loop.Condition, path, loopDepth + 1);
                    break;
                case StructuredStatement.ForEach loop:
                    Expression(loop.Collection, path, loopDepth);
                    if (loop.Item is { } item)
                    {
                        Mutated.Add(item.Id);
                    }

                    Block(loop.Body, path, loopDepth + 1);
                    break;
                case StructuredStatement.Using scope:
                    Expression(scope.Initializer, path, loopDepth);
                    Mutated.Add(scope.Resource.Id);
                    Block(scope.Body, path, loopDepth);
                    break;
                case StructuredStatement.GotoCase { CaseValue: { } label }:
                    Expression(label, path, loopDepth);
                    break;
                case StructuredStatement.Switch selection:
                    Expression(selection.Selector, path, loopDepth);
                    foreach (var caseItem in selection.Cases)
                    {
                        foreach (var match in caseItem.Matches)
                        {
                            Expression(match, path, loopDepth);
                        }

                        Block(caseItem.Body, path, loopDepth);
                    }

                    Block(selection.Default, path, loopDepth);
                    break;
                case StructuredStatement.Try guarded:
                    Block(guarded.Body, path, loopDepth);
                    foreach (var clause in guarded.AllCatches())
                    {
                        if (clause.Exception is { } ex)
                        {
                            Mutated.Add(ex.Id);
                        }

                        if (clause.Filter is { } filter)
                        {
                            Expression(filter, path, loopDepth);
                        }

                        Block(clause.Body, path, loopDepth);
                    }

                    if (guarded.EffectiveFinally is { } fin)
                    {
                        Block(fin, path, loopDepth);
                    }

                    break;
            }
        }

        private void Semantic(SemanticStatement statement, List<(StructuredStatement.Block Block, int Index)> path, int loopDepth)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter targetParam })
            {
                MutatedParameters.Add(targetParam.Index);
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
            {
                // 声明占位不是写（发射成不带初值的声明）。
                if (assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized", Arguments.Length: 0 })
                {
                    return;
                }

                Expression(assign.Value, path, loopDepth);
                Writes[target.Id] = Writes.GetValueOrDefault(target.Id) + 1;
                SingleAssignRhsType[target.Id] = Writes[target.Id] == 1 ? assign.Value.Type : null;
                DefLoopDepth.TryAdd(target.Id, loopDepth);
                InvalidateCopiesFrom(target.Id);
                if (assign.Value is SemanticExpression.Constant { Value: not null } constant
                    && IsLiteralValue(constant.Value)
                    && !Constants.ContainsKey(target.Id)
                    && path.Count > 0)
                {
                    Constants[target.Id] = constant;
                    _writeSite[target.Id] = path[^1];
                }
                else if (TryExtractArrayLengthExpression(assign.Value, out var arrReceiver)
                         && !ArrayLengths.ContainsKey(target.Id)
                         && !Constants.ContainsKey(target.Id)
                         && Writes[target.Id] == 1
                         && path.Count > 0)
                {
                    var site = path[^1];
                    ArrayLengths[target.Id] = new ArrayLengthInfo(assign.Value, arrReceiver, site, loopDepth);
                    _writeSite[target.Id] = site;
                }
                else if (assign.Value is SemanticExpression.Local srcLocal
                         && srcLocal.Id != target.Id
                         && !LocalCopies.ContainsKey(target.Id)
                         && !Constants.ContainsKey(target.Id)
                         && !ArrayLengths.ContainsKey(target.Id)
                         && Writes[target.Id] == 1
                         && path.Count > 0)
                {
                    var site = path[^1];
                    LocalCopies[target.Id] = new LocalCopyInfo(srcLocal, target.Type, site);
                    _writeSite[target.Id] = site;
                    if (!_copiesBySource.TryGetValue(srcLocal.Id, out var dependents))
                    {
                        _copiesBySource[srcLocal.Id] = dependents = [];
                    }

                    dependents.Add(target.Id);
                }
                else if (assign.Value is not SemanticExpression.Constant again
                    || !Constants.TryGetValue(target.Id, out var first)
                    || !SameConstantValue(first.Value, again.Value)
                    || CSharpTypeRenderer.RenderName(first.Type) != CSharpTypeRenderer.RenderName(again.Type))
                {
                    Mutated.Add(target.Id);
                }

                return;
            }

            switch (statement)
            {
                case SemanticStatement.Assign other:
                    if (UnwrapValueMemberRoot(other.Target) is { } mutatedStructRoot)
                    {
                        Mutated.Add(mutatedStructRoot.Id);
                        InvalidateCopiesFrom(mutatedStructRoot.Id);
                    }

                    Expression(other.Target, path, loopDepth);
                    Expression(other.Value, path, loopDepth);
                    break;
                case SemanticStatement.StoreIntrinsic store:
                    foreach (var argument in store.Arguments)
                    {
                        foreach (var loc in SemanticExpressionWalk.All(argument).OfType<SemanticExpression.Local>())
                        {
                            ReadByStoreIntrinsic.Add(loc.Id);
                        }

                        Expression(argument, path, loopDepth);
                    }

                    foreach (var addrArg in store.Arguments.Skip(1))
                    {
                        foreach (var addrLoc in SemanticExpressionWalk.All(addrArg).OfType<SemanticExpression.Local>())
                        {
                            Mutated.Add(addrLoc.Id);
                            InvalidateCopiesFrom(addrLoc.Id);
                        }
                    }

                    break;
                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        Expression(root, path, loopDepth);
                    }

                    break;
            }
        }

        private void InvalidateCopiesFrom(int sourceId)
        {
            if (_copiesBySource.TryGetValue(sourceId, out var dependents))
            {
                foreach (var dep in dependents)
                {
                    SourceModifiedAfterCopy.Add(dep);
                }
            }
        }

        private static SemanticExpression.Local? UnwrapValueMemberRoot(SemanticExpression target)
        {
            var cur = target;
            while (cur is SemanticExpression.Field { IsStatic: false, Receiver: { } recv })
            {
                if (recv.Type is TypeConstraint.ManagedReference)
                {
                    return null;
                }

                cur = recv;
            }

            return !ReferenceEquals(cur, target) && cur is SemanticExpression.Local loc ? loc : null;
        }

        private static bool TryExtractArrayLengthExpression(
            SemanticExpression value,
            out SemanticExpression arrayReceiver)
        {
            arrayReceiver = null!;
            if (IsArrayLengthField(value, out arrayReceiver))
            {
                return true;
            }

            if (value is SemanticExpression.Binary { Operator: "+" or "-", Type: TypeConstraint.Integer { Width: >= 32, IsCharacter: false } } bin)
            {
                if (IsArrayLengthField(bin.Left, out arrayReceiver)
                    && bin.Right is SemanticExpression.Constant { Type: TypeConstraint.Integer }
                    && SemanticConstants.TryInt64(bin.Right, out _))
                {
                    return true;
                }

                if (bin.Operator == "+"
                    && bin.Left is SemanticExpression.Constant { Type: TypeConstraint.Integer }
                    && SemanticConstants.TryInt64(bin.Left, out _)
                    && IsArrayLengthField(bin.Right, out arrayReceiver))
                {
                    return true;
                }
            }

            return false;

            static bool IsArrayLengthField(SemanticExpression expr, out SemanticExpression recv)
            {
                if (expr is SemanticExpression.Field
                    {
                        IsStatic: false,
                        Key: { Name: "Length", DeclaringType: var owner },
                        Receiver: { } r and (SemanticExpression.Parameter or SemanticExpression.Local)
                    }
                    && (owner is { Namespace: "System", Name: "Array" } || ManagedArrayType.RankOf(owner.Name) >= 1))
                {
                    recv = r;
                    return true;
                }

                recv = null!;
                return false;
            }
        }

        /// <summary>读：记下不在写支配范围内的；被 <c>++</c>/<c>--</c>、byref 实参、lambda 体内改写的算改写。</summary>
        private void Expression(SemanticExpression expression, List<(StructuredStatement.Block Block, int Index)> path, int loopDepth)
        {
            foreach (var node in SemanticExpressionWalk.All(expression))
            {
                switch (node)
                {
                    case SemanticExpression.Local local:
                        Reads[local.Id] = Reads.GetValueOrDefault(local.Id) + 1;
                        if (loopDepth > MaxReadLoopDepth.GetValueOrDefault(local.Id))
                        {
                            MaxReadLoopDepth[local.Id] = loopDepth;
                        }

                        if (!Dominated(local.Id, path))
                        {
                            ReadOutsideDominance.Add(local.Id);
                        }

                        break;
                    case SemanticExpression.Unary unary
                        when SemanticAliasing.IsMutatingUnary(unary) || SemanticAliasing.IsAddressTakenUnary(unary):
                        if (SemanticAliasing.UnwrapAddressRoot(unary.Operand) is SemanticExpression.Local unaryLocal)
                        {
                            Mutated.Add(unaryLocal.Id);
                        }
                        else if (SemanticAliasing.UnwrapAddressRoot(unary.Operand) is SemanticExpression.Parameter unaryParam)
                        {
                            MutatedParameters.Add(unaryParam.Index);
                        }

                        break;
                    case SemanticExpression.AddressOf addressOf:
                        if (SemanticAliasing.UnwrapAddressRoot(addressOf.Target) is SemanticExpression.Local addrLocal)
                        {
                            Mutated.Add(addrLocal.Id);
                        }
                        else if (SemanticAliasing.UnwrapAddressRoot(addressOf.Target) is SemanticExpression.Parameter addrParam)
                        {
                            MutatedParameters.Add(addrParam.Index);
                        }

                        break;
                    case SemanticExpression.Field { Receiver: SemanticExpression.Local fieldRecvLoc }:
                        UsedInOverloadOrReceiver.Add(fieldRecvLoc.Id);
                        break;
                    case SemanticExpression.Call call:
                        if (call.Receiver is SemanticExpression.Local anyCallRecv)
                        {
                            UsedInOverloadOrReceiver.Add(anyCallRecv.Id);
                        }

                        foreach (var callArg in call.Arguments)
                        {
                            if (callArg is SemanticExpression.Local directArgLoc)
                            {
                                UsedInOverloadOrReceiver.Add(directArgLoc.Id);
                            }
                        }

                        if (call.Receiver is SemanticExpression.Local recvLocal
                            && recvLocal.Type is TypeConstraint.ManagedValue
                            && call.InlinedAccessor != InlinedAccessorKind.Getter)
                        {
                            Mutated.Add(recvLocal.Id);
                            InvalidateCopiesFrom(recvLocal.Id);
                        }

                        if (call.StructureReturn is SemanticExpression.Local sretLocal)
                        {
                            Mutated.Add(sretLocal.Id);
                            InvalidateCopiesFrom(sretLocal.Id);
                        }

                        for (var index = 0; index < call.Arguments.Length; index++)
                        {
                            var isByRef = call.ParameterTypes.IsDefaultOrEmpty || index >= call.ParameterTypes.Length
                                ? call.Arguments[index].Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef
                                : call.ParameterTypes[index] is TypeConstraint.ManagedByRef;
                            if (isByRef)
                            {
                                if (call.Arguments[index] is SemanticExpression.Local byRef)
                                {
                                    Mutated.Add(byRef.Id);
                                    InvalidateCopiesFrom(byRef.Id);
                                }
                                else if (call.Arguments[index] is SemanticExpression.Parameter byRefParam)
                                {
                                    MutatedParameters.Add(byRefParam.Index);
                                }
                            }
                        }

                        break;
                    case SemanticExpression.NewObject created:
                        foreach (var ctorArg in created.Arguments)
                        {
                            if (ctorArg is SemanticExpression.Local directCtorLoc)
                            {
                                UsedInOverloadOrReceiver.Add(directCtorLoc.Id);
                            }
                        }

                        for (var index = 0; index < created.Arguments.Length; index++)
                        {
                            var isByRef = created.ParameterTypes.IsDefaultOrEmpty || index >= created.ParameterTypes.Length
                                ? created.Arguments[index].Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef
                                : created.ParameterTypes[index] is TypeConstraint.ManagedByRef;
                            if (isByRef)
                            {
                                if (created.Arguments[index] is SemanticExpression.Local byRef)
                                {
                                    Mutated.Add(byRef.Id);
                                    InvalidateCopiesFrom(byRef.Id);
                                }
                                else if (created.Arguments[index] is SemanticExpression.Parameter byRefParam)
                                {
                                    MutatedParameters.Add(byRefParam.Index);
                                }
                            }
                        }

                        break;
                    case SemanticExpression.Lambda lambda:
                        foreach (var captured in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                        {
                            Mutated.Add(captured.Id);
                        }

                        foreach (var capturedP in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Parameter>())
                        {
                            MutatedParameters.Add(capturedP.Index);
                        }

                        break;
                }
            }
        }

        /// <summary>读点的路径要经过写所在的块、且在写那一句之后。写还没见到（读在前）也不算。</summary>
        private bool Dominated(int localId, List<(StructuredStatement.Block Block, int Index)> path)
        {
            // 还没见到字面量写就先读到了：读在写之前，不受支配（不是候选的局部记进去也无妨）。
            if (!_writeSite.TryGetValue(localId, out var site))
            {
                return false;
            }

            foreach (var (block, index) in path)
            {
                if (ReferenceEquals(block, site.Block))
                {
                    if (index <= site.Index)
                    {
                        return false;
                    }

                    // 写和读之间有 goto 的落点：除非从 site.Index + 1 起直到首个外部可达标签前的闭区间内所有标签都仅由区间内部跳入。
                    var labels = new List<string>();
                    for (var between = site.Index + 1; between <= index; between++)
                    {
                        StructuredLabels.CollectLabels(block.Statements[between], labels);
                    }

                    if (labels.Count == 0)
                    {
                        return true;
                    }

                    return IsClosedPostWriteWindow(site.Block, site.Index, index);
                }
            }

            return false;
        }

        private bool IsClosedPostWriteWindow(StructuredStatement.Block siteBlock, int writeIndex, int readIndex)
        {
            var firstForeign = siteBlock.Statements.Length;
            var scratch = new List<string>();
            for (var pos = writeIndex + 1; pos < siteBlock.Statements.Length; pos++)
            {
                scratch.Clear();
                StructuredLabels.CollectLabels(siteBlock.Statements[pos], scratch);
                if (scratch.Any(lbl => HasGotoOutsideSuffix(lbl, siteBlock, writeIndex)))
                {
                    firstForeign = pos;
                    break;
                }
            }

            if (readIndex >= firstForeign)
            {
                return false;
            }

            for (var pos = writeIndex + 1; pos < firstForeign; pos++)
            {
                scratch.Clear();
                StructuredLabels.CollectLabels(siteBlock.Statements[pos], scratch);
                foreach (var lbl in scratch)
                {
                    if (!gotoPaths.TryGetValue(lbl, out var jumps))
                    {
                        continue;
                    }

                    foreach (var jumpPath in jumps)
                    {
                        var inClosedInterval = false;
                        foreach (var (blk, idx) in jumpPath)
                        {
                            if (ReferenceEquals(blk, siteBlock) && idx > writeIndex && idx < firstForeign)
                            {
                                inClosedInterval = true;
                                break;
                            }
                        }

                        if (!inClosedInterval)
                        {
                            return false;
                        }
                    }
                }
            }

            return true;
        }

        private bool HasGotoOutsideSuffix(string label, StructuredStatement.Block siteBlock, int writeIndex)
        {
            if (!gotoPaths.TryGetValue(label, out var jumps))
            {
                return false;
            }

            foreach (var jumpPath in jumps)
            {
                var inSuffix = false;
                foreach (var (blk, idx) in jumpPath)
                {
                    if (ReferenceEquals(blk, siteBlock) && idx > writeIndex)
                    {
                        inSuffix = true;
                        break;
                    }
                }

                if (!inSuffix)
                {
                    return true;
                }
            }

            return false;
        }
    }

    private static bool SameConstantValue(object? left, object? right) =>
        (left, right) switch
        {
            (float a, float b) => BitConverter.SingleToInt32Bits(a) == BitConverter.SingleToInt32Bits(b),
            (double a, double b) => BitConverter.DoubleToInt64Bits(a) == BitConverter.DoubleToInt64Bits(b),
            _ => Equals(left, right)
        };

    private static bool IsLiteralValue(object value) =>
        value is string or double or float or long or ulong or int or uint or short or ushort or byte or sbyte or bool or char;

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        IReadOnlyDictionary<int, SemanticExpression> propagate)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local declared }
                }
                && propagate.ContainsKey(declared.Id))
            {
                continue;
            }

            output.Add(RewriteStatement(statement, propagate));
        }

        return StructuredStatementFactory.Block(output);
    }

    private static StructuredStatement RewriteStatement(
        StructuredStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> propagate)
    {
        SemanticExpression Substitute(SemanticExpression expression) =>
            expression is SemanticExpression.Local local && propagate.TryGetValue(local.Id, out var replacement)
                ? replacement is SemanticExpression.Constant constant
                    ? constant with { Evidence = constant.Evidence.Union(local.Evidence) }
                    : replacement
                : expression;

        SemanticStatement RewriteSemantic(SemanticStatement semantic) =>
            SemanticExpressionRewrite.StatementReads(semantic, Substitute);

        return statement switch
        {
            StructuredStatement.Semantic semantic => semantic with { Statement = RewriteSemantic(semantic.Statement) },
            StructuredStatement.Block nested => RewriteBlock(nested, propagate),
            StructuredStatement.If conditional => new StructuredStatement.If(
                SemanticExpressionRewrite.Expression(conditional.Condition, Substitute),
                RewriteBlock(conditional.Then, propagate),
                conditional.Else is { } otherwise ? RewriteBlock(otherwise, propagate) : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with
            {
                Condition = SemanticExpressionRewrite.Expression(loop.Condition, Substitute),
                Body = RewriteBlock(loop.Body, propagate)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Condition = SemanticExpressionRewrite.Expression(loop.Condition, Substitute),
                Body = RewriteBlock(loop.Body, propagate)
            },
            StructuredStatement.For loop => loop with
            {
                Initializer = (SemanticStatement.Assign)RewriteSemantic(loop.Initializer),
                ExtraInitializers = loop.ExtraInitializers.IsDefaultOrEmpty
                    ? loop.ExtraInitializers
                    : [.. loop.ExtraInitializers.Select(init => (SemanticStatement.Assign)RewriteSemantic(init))],
                Condition = SemanticExpressionRewrite.Expression(loop.Condition, Substitute),
                Iterator = (SemanticStatement.Assign)RewriteSemantic(loop.Iterator),
                ExtraIterators = loop.ExtraIterators.IsDefaultOrEmpty
                    ? loop.ExtraIterators
                    : [.. loop.ExtraIterators.Select(iter => (SemanticStatement.Assign)RewriteSemantic(iter))],
                Body = RewriteBlock(loop.Body, propagate)
            },
            StructuredStatement.ForEach loop => loop with
            {
                Collection = SemanticExpressionRewrite.Expression(loop.Collection, Substitute),
                Body = RewriteBlock(loop.Body, propagate)
            },
            StructuredStatement.Using scope => scope with
            {
                Initializer = SemanticExpressionRewrite.Expression(scope.Initializer, Substitute),
                Body = RewriteBlock(scope.Body, propagate)
            },
            StructuredStatement.GotoCase jumped when jumped.CaseValue is not null => jumped with
            {
                CaseValue = SemanticExpressionRewrite.Expression(jumped.CaseValue, Substitute)
            },
            StructuredStatement.Switch selection => selection with
            {
                Selector = SemanticExpressionRewrite.Expression(selection.Selector, Substitute),
                Cases = selection.Cases
                    .Select(item => item with
                    {
                        Matches = [.. item.Matches.Select(match => SemanticExpressionRewrite.Expression(match, Substitute))],
                        Body = RewriteBlock(item.Body, propagate)
                    })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default, propagate)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, propagate),
                Handler = RewriteBlock(guarded.Handler, propagate),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with
                    {
                        Filter = clause.Filter is { } f ? SemanticExpressionRewrite.Expression(f, Substitute) : null,
                        Body = RewriteBlock(clause.Body, propagate)
                    })],
                Finally = guarded.Finally is { } fin ? RewriteBlock(fin, propagate) : null
            },
            _ => statement
        };
    }
}
