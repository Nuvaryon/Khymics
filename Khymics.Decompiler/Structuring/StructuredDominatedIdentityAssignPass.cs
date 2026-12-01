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
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body, proven) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body, proven) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body, proven) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = RewriteBlock(item.Body, proven) })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default, proven)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, proven),
                Handler = RewriteBlock(guarded.Handler, proven)
            },
            _ => statement
        };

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
            && SemanticConstants.TryInt64(IntegerWidthMasks.PeelWidening(binary.Right), out value))
        {
            local = left.Id;
            return true;
        }

        if (binary.Right is SemanticExpression.Local right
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
        && target.Key == source.Key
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
                && (element.Second is null || IsPureIndex(element.Second)),
            _ => false
        };

    private static bool IsPureIndex(SemanticExpression index) =>
        SemanticExpressionWalk.All(index).All(node => node is SemanticExpression.Constant
            or SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Field
            or SemanticExpression.Unary
            or SemanticExpression.Binary);

    private static ImmutableDictionary<int, long> Invalidate(
        StructuredStatement statement,
        ImmutableDictionary<int, long> proven)
    {
        if (statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                }
            })
        {
            return proven.Remove(local.Id);
        }

        return proven;
    }
}
