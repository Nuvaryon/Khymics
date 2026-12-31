using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 删掉支配条件已经证明成立的恒等赋值。
///
/// <c>if (x == C) { x = C; 工作 }</c> 里那次写是编译器在汇合边抄立即数，
/// 源码没有。只认局部 == 立即数；不绑脚本，跟 Unity / metadata 版本无关。
/// </summary>
public sealed class StructuredDominatedIdentityAssignPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body, ImmutableDictionary<int, long>.Empty);
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        ImmutableDictionary<int, long> proven)
    {
        var output = new List<StructuredStatement>();
        var current = proven;
        foreach (var statement in StructuredBlocks.Flatten(block).Statements)
        {
            if (IsProvenIdentity(statement, current)
                || IsSelfAssign(statement)
                || output.Count > 0 && RewritesWholeAssignment(output[^1], statement))
            {
                continue;
            }

            output.Add(RewriteNested(statement, current));
            current = Invalidate(statement, current);
        }

        return StructuredStatementFactory.Block(output);
    }

    private static StructuredStatement RewriteNested(
        StructuredStatement statement,
        ImmutableDictionary<int, long> proven) =>
        statement switch
        {
            StructuredStatement.Block nested => RewriteBlock(nested, proven),
            StructuredStatement.If conditional => RewriteIf(conditional, proven),
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body, LoopProven(loop, proven)) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body, LoopProven(loop, proven)) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body, LoopProven(loop, proven)) },
            StructuredStatement.ForEach loop => loop with { Body = RewriteBlock(loop.Body, LoopProven(loop, proven)) },
            StructuredStatement.Using scope => scope with { Body = RewriteBlock(scope.Body, proven.Remove(scope.Resource.Id)) },
            StructuredStatement.Switch selection => RewriteSwitch(selection, proven),
            StructuredStatement.Try guarded => RewriteTry(guarded, proven),
            _ => statement
        };

    private static StructuredStatement.Switch RewriteSwitch(
        StructuredStatement.Switch selection,
        ImmutableDictionary<int, long> proven)
    {
        var armProven = ContainsLabelOrGotoCase(selection) ? ImmutableDictionary<int, long>.Empty : proven;
        return selection with
        {
            Cases = selection.Cases
                .Select(item => item with { Body = RewriteBlock(item.Body, armProven) })
                .ToImmutableArray(),
            Default = RewriteBlock(selection.Default, armProven)
        };
    }

    private static bool ContainsLabelOrGotoCase(StructuredStatement.Switch selection) =>
        StructuredLabels.ContainsLabel(selection)
        || selection.Cases.Any(item => ContainsOwnGotoCase(item.Body))
        || ContainsOwnGotoCase(selection.Default);

    private static bool ContainsOwnGotoCase(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.GotoCase => true,
            StructuredStatement.Switch => false,
            _ => StructuredBlocks.Children(statement).Any(child => child.Statements.Any(ContainsOwnGotoCase))
        };

    private static ImmutableDictionary<int, long> LoopProven(
        StructuredStatement loop,
        ImmutableDictionary<int, long> proven)
    {
        if (proven.Count == 0 || StructuredLabels.ContainsLabel(loop))
        {
            return ImmutableDictionary<int, long>.Empty;
        }

        var mutated = MutatedOf(loop);
        if (mutated.Anything)
        {
            return ImmutableDictionary<int, long>.Empty;
        }

        var next = proven;
        foreach (var id in mutated.Locals)
        {
            next = next.Remove(id);
        }

        if (loop is StructuredStatement.ForEach { Item: { } item })
        {
            next = next.Remove(item.Id);
        }

        return next;
    }

    private static StructuredStatement.Try RewriteTry(
        StructuredStatement.Try guarded,
        ImmutableDictionary<int, long> proven)
    {
        var bodyProven = StructuredLabels.ContainsLabel(guarded.Body)
            ? ImmutableDictionary<int, long>.Empty
            : proven;
        var handlerBaseProven = StructuredLabels.ContainsLabel(guarded)
            ? ImmutableDictionary<int, long>.Empty
            : LoopProven(guarded.Body, proven);

        var rewrittenBody = RewriteBlock(guarded.Body, bodyProven);

        var singleHandlerProven = handlerBaseProven;
        if (guarded.Exception is { } ex)
        {
            singleHandlerProven = singleHandlerProven.Remove(ex.Id);
        }

        var rewrittenHandler = RewriteBlock(guarded.Handler, singleHandlerProven);

        ImmutableArray<StructuredStatement.CatchClause> rewrittenCatches;
        var afterCatchesProven = handlerBaseProven;
        if (guarded.Catches.IsDefault)
        {
            rewrittenCatches = guarded.Catches;
        }
        else
        {
            var builder = ImmutableArray.CreateBuilder<StructuredStatement.CatchClause>(guarded.Catches.Length);
            var filterProven = handlerBaseProven;
            foreach (var clause in guarded.Catches)
            {
                if (clause.Filter is { } filter)
                {
                    filterProven = InvalidateExpression(filter, filterProven);
                    afterCatchesProven = InvalidateExpression(filter, afterCatchesProven);
                }

                if (clause.Exception is { } cx)
                {
                    afterCatchesProven = afterCatchesProven.Remove(cx.Id);
                }

                var clauseProven = clause.Exception is { } exLocal
                    ? filterProven.Remove(exLocal.Id)
                    : filterProven;
                builder.Add(clause with { Body = RewriteBlock(clause.Body, clauseProven) });
                afterCatchesProven = Invalidate(clause.Body, afterCatchesProven);
            }

            rewrittenCatches = builder.MoveToImmutable();
        }

        StructuredStatement.Block? rewrittenFinally = null;
        if (guarded.Finally is { } fin)
        {
            var finallyProven = Invalidate(guarded.Handler, afterCatchesProven);
            if (guarded.Exception is { } lex)
            {
                finallyProven = finallyProven.Remove(lex.Id);
            }

            rewrittenFinally = RewriteBlock(fin, finallyProven);
        }

        return guarded with
        {
            Body = rewrittenBody,
            Handler = rewrittenHandler,
            Catches = rewrittenCatches,
            Finally = rewrittenFinally
        };
    }

    private static ImmutableDictionary<int, long> InvalidateExpression(
        SemanticExpression expression,
        ImmutableDictionary<int, long> proven)
    {
        if (proven.Count == 0)
        {
            return proven;
        }

        var mutated = StructuredLocalWrites.MutatedVariablesOf(
            new SemanticStatement.Expression(expression, expression.Evidence));
        if (mutated.Anything)
        {
            return ImmutableDictionary<int, long>.Empty;
        }

        var next = proven;
        foreach (var id in mutated.Locals)
        {
            next = next.Remove(id);
        }

        return next;
    }

    private static StructuredStatement.If RewriteIf(
        StructuredStatement.If conditional,
        ImmutableDictionary<int, long> proven)
    {
        var thenProven = proven;
        var elseProven = proven;
        if (TryEquality(conditional.Condition, out var local, out var value, out var negated))
        {
            if (negated)
            {
                elseProven = proven.SetItem(local, value);
            }
            else
            {
                thenProven = proven.SetItem(local, value);
            }
        }

        return new StructuredStatement.If(
            conditional.Condition,
            RewriteBlock(conditional.Then, thenProven),
            conditional.Else is { } otherwise ? RewriteBlock(otherwise, elseProven) : null,
            conditional.Evidence);
    }

    private static bool TryEquality(
        SemanticExpression condition,
        out int local,
        out long value,
        out bool negated)
    {
        local = 0;
        value = 0;
        negated = false;
        while (condition is SemanticExpression.Unary { Operator: "!" } unary)
        {
            negated = !negated;
            condition = unary.Operand;
        }

        if (condition is not SemanticExpression.Binary binary
            || binary.Operator is not ("==" or "!=" or "eq" or "ne"))
        {
            return false;
        }

        negated ^= binary.Operator is "!=" or "ne";
        if (binary.Left is SemanticExpression.Local left
            && left.Type is not (TypeConstraint.Float or TypeConstraint.ManagedByRef)
            && SemanticConstants.TryInt64(IntegerWidthMasks.PeelWidening(binary.Right), out value))
        {
            local = left.Id;
            return true;
        }

        if (binary.Right is SemanticExpression.Local right
            && right.Type is not (TypeConstraint.Float or TypeConstraint.ManagedByRef)
            && SemanticConstants.TryInt64(IntegerWidthMasks.PeelWidening(binary.Left), out value))
        {
            local = right.Id;
            return true;
        }

        return false;
    }

    private static bool IsProvenIdentity(
        StructuredStatement statement,
        ImmutableDictionary<int, long> proven) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local,
                Value: { } value
            }
        }
        && local.Type is not (TypeConstraint.Float or TypeConstraint.ManagedByRef)
        && proven.TryGetValue(local.Id, out var expected)
        && SemanticConstants.TryInt64(IntegerWidthMasks.PeelWidening(value), out var written)
        && written == expected;

    private static bool IsSelfAssign(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Target: SemanticExpression.Local destination,
                Value: SemanticExpression.Local source
            }
        }
        && destination.Id == source.Id;

    /// <summary>
    /// 整颗赋值 <c>T = S</c> 之后紧跟的 <c>T.f = S.f</c> / <c>T.f = T.f</c> 什么也没改：两寄存器返回的值（x0 + x1）分两次写回，
    /// 前一次已经收成整颗，后一次（x1 那半）收成了一个字段（FortuneManager
    /// <c>rewards_state[num] = true; rewards_state[num].fakeValue = rewards_state[num].fakeValue;</c>）。
    /// T 是不含调用的左值；读的是 S.f 时 S 得是局部 / 形参（写 T 改不了它），读的是 T.f 时 S 是什么都行（刚写进去的就是它）。
    /// </summary>
    private static bool RewritesWholeAssignment(StructuredStatement previous, StructuredStatement statement) =>
        previous is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign { Target: var whole } assigned
        }
        && statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { IsStatic: false, Receiver: { } written } target,
                Value: SemanticExpression.Field { IsStatic: false, Receiver: { } read } source
            }
        }
        && Model.FieldKey.TokenCompatibleEquals(target.Key, source.Key)
        && IsPureLvalue(whole)
        && StructuralEquality.Equal(written, whole)
        && (StructuralEquality.Equal(read, whole)
            || assigned.Value is SemanticExpression.Local or SemanticExpression.Parameter
                && !StructuralEquality.Equal(whole, assigned.Value)
                && StructuralEquality.Equal(read, assigned.Value));

    private static bool IsPureLvalue(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Field { Receiver: null } => true,
            SemanticExpression.Field { Receiver: { } receiver } => IsPureLvalue(receiver),
            SemanticExpression.ArrayElement element => IsPureLvalue(element.Array)
                && IsPureIndex(element.Index)
                && (element.Second is null || IsPureIndex(element.Second))
                && (element.ExtraIndices.IsDefaultOrEmpty || element.ExtraIndices.All(IsPureIndex)),
            _ => false
        };

    private static bool IsPureIndex(SemanticExpression index) =>
        SemanticExpressionWalk.All(index).All(node => node switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Field field => !field.IsStatic && field.Receiver is not null,
            SemanticExpression.Unary unary => unary.Operator is not (
                "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec"
                or "&" or "ref" or "out" or "byref" or "address_of" or "addressof"
                or "*" or "deref" or "unbox" or "unbox_any" or "checked_cast" or "box"),
            SemanticExpression.Binary binary => binary.Operator is not (
                "/" or "%" or "/u" or "%u" or "sdiv" or "udiv" or "srem" or "urem" or "div.un" or "rem.un"),
            _ => false
        });

    private static ImmutableDictionary<int, long> Invalidate(
        StructuredStatement statement,
        ImmutableDictionary<int, long> proven)
    {
        if (proven.Count == 0)
        {
            return proven;
        }

        if (statement is StructuredStatement.Label || StructuredLabels.ContainsLabel(statement))
        {
            return ImmutableDictionary<int, long>.Empty;
        }

        var mutated = MutatedOf(statement);
        if (mutated.Anything)
        {
            return ImmutableDictionary<int, long>.Empty;
        }

        var next = proven;
        foreach (var id in mutated.Locals)
        {
            next = next.Remove(id);
        }

        return next;
    }

    private static (HashSet<int> Locals, HashSet<int> Parameters, bool Anything) MutatedOf(StructuredStatement root)
    {
        var locals = new HashSet<int>();
        var parameters = new HashSet<int>();
        var anything = false;
        void AddSemantic(SemanticStatement statement)
        {
            var m = StructuredLocalWrites.MutatedVariablesOf(statement);
            anything |= m.Anything;
            locals.UnionWith(m.Locals);
            parameters.UnionWith(m.Parameters);
        }

        void AddExpr(SemanticExpression? expression)
        {
            if (expression is not null)
            {
                AddSemantic(new SemanticStatement.Expression(expression, expression.Evidence));
            }
        }

        void Visit(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic sem:
                    AddSemantic(sem.Statement);
                    break;
                case StructuredStatement.Block block:
                    foreach (var s in block.Statements)
                    {
                        Visit(s);
                    }

                    break;
                case StructuredStatement.If branch:
                    AddExpr(branch.Condition);
                    Visit(branch.Then);
                    if (branch.Else is { } els)
                    {
                        Visit(els);
                    }

                    break;
                case StructuredStatement.While loop:
                    AddExpr(loop.Condition);
                    Visit(loop.Body);
                    break;
                case StructuredStatement.DoWhile loop:
                    Visit(loop.Body);
                    AddExpr(loop.Condition);
                    break;
                case StructuredStatement.For loop:
                    AddSemantic(loop.Initializer);
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var e in loop.ExtraInitializers)
                        {
                            AddSemantic(e);
                        }
                    }

                    AddExpr(loop.Condition);
                    AddSemantic(loop.Iterator);
                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var e in loop.ExtraIterators)
                        {
                            AddSemantic(e);
                        }
                    }

                    Visit(loop.Body);
                    break;
                case StructuredStatement.ForEach loop:
                    AddExpr(loop.Collection);
                    if (loop.Item is { } item)
                    {
                        locals.Add(item.Id);
                    }

                    Visit(loop.Body);
                    break;
                case StructuredStatement.Using scope:
                    AddExpr(scope.Initializer);
                    locals.Add(scope.Resource.Id);
                    Visit(scope.Body);
                    break;
                case StructuredStatement.Switch selection:
                    AddExpr(selection.Selector);
                    foreach (var caseItem in selection.Cases)
                    {
                        if (!caseItem.Matches.IsDefaultOrEmpty)
                        {
                            foreach (var m in caseItem.Matches)
                            {
                                AddExpr(m);
                            }
                        }

                        Visit(caseItem.Body);
                    }

                    Visit(selection.Default);
                    break;
                case StructuredStatement.GotoCase gotoCase:
                    AddExpr(gotoCase.CaseValue);
                    break;
                case StructuredStatement.Try guarded:
                    Visit(guarded.Body);
                    if (guarded.Exception is { } ex)
                    {
                        locals.Add(ex.Id);
                    }

                    Visit(guarded.Handler);
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var c in guarded.Catches)
                        {
                            AddExpr(c.Filter);
                            if (c.Exception is { } cx)
                            {
                                locals.Add(cx.Id);
                            }

                            Visit(c.Body);
                        }
                    }

                    if (guarded.Finally is { } fin)
                    {
                        Visit(fin);
                    }

                    break;
            }
        }

        Visit(root);
        return (locals, parameters, anything);
    }
}
