using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把 <c>if (c) { do S while (c) }</c> 收成 <c>while (c) S</c>。
///
/// il2cpp（2020–6000）把源码 <c>while (n &lt; k)</c> 编成先测一次再
/// <c>do … while</c>。结构化之后就是包着 do-while 的同条件 if。
/// 整数上 <c>n &lt;= k</c> 与 <c>n &lt; k+1</c> 等价，也收。
/// 不绑循环变量名、脚本或 Unity 版本。
/// </summary>
public sealed class StructuredGuardedDoWhilePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body);
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block) =>
        StructuredStatementFactory.Block(block.Statements.Select(Rewrite));

    private static StructuredStatement Rewrite(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.If { Else: null } conditional
                when TrySingleDoWhile(conditional.Then, out var loop)
                    && SameGuard(conditional.Condition, loop.Condition) =>
                new StructuredStatement.While(
                    loop.Condition,
                    RewriteBlock(loop.Body),
                    conditional.Evidence.Union(loop.Evidence)),
            StructuredStatement.Block nested => RewriteBlock(nested),
            StructuredStatement.If conditional => new StructuredStatement.If(
                conditional.Condition,
                RewriteBlock(conditional.Then),
                conditional.Else is { } otherwise ? RewriteBlock(otherwise) : null,
                conditional.Evidence),
            _ => StructuredRewrite.MapBlocks(statement, RewriteBlock)
        };

    private static bool SameGuard(SemanticExpression left, SemanticExpression right)
    {
        left = Peel(left);
        right = Peel(right);
        return StructuredEquality.Same(left, right)
            || EquivalentIntegerBound(left, right);
    }

    private static bool EquivalentIntegerBound(SemanticExpression left, SemanticExpression right)
    {
        if (left is not SemanticExpression.Binary first
            || right is not SemanticExpression.Binary second
            || !IsRelational(first.Operator)
            || !IsRelational(second.Operator)
            || first.Left.Type is not TypeConstraint.Integer { Signedness: var s1 and (Signedness.Signed or Signedness.Unsigned), Width: var w1 and > 1, IsCharacter: var c1 }
            || second.Left.Type is not TypeConstraint.Integer { Signedness: var s2 and (Signedness.Signed or Signedness.Unsigned), Width: var w2 and > 1, IsCharacter: var c2 }
            || s1 != s2
            || w1 != w2
            || c1 != c2
            || !StructuredEquality.Same(Peel(first.Left), Peel(second.Left))
            || !SemanticConstants.TryInt64(first.Right, out var leftBound)
            || !SemanticConstants.TryInt64(second.Right, out var rightBound))
        {
            return false;
        }

        var unsigned = s1 == Signedness.Unsigned;
        return Bound(first.Operator, leftBound, unsigned, w1) is { } firstBound
            && Bound(second.Operator, rightBound, unsigned, w1) is { } secondBound
            && firstBound.Upper == secondBound.Upper
            && firstBound.Exclusive == secondBound.Exclusive;
    }

    /// <summary>
    /// then 里只能有这一句 do-while。嵌套 Block 摊平；ABI 占位句跳过。
    /// </summary>
    private static bool TrySingleDoWhile(
        StructuredStatement.Block then,
        out StructuredStatement.DoWhile loop)
    {
        loop = null!;
        StructuredStatement.DoWhile? found = null;
        foreach (var statement in FlattenTop(then))
        {
            if (statement is StructuredStatement.Semantic { Statement: var semantic }
                && SemanticAbi.IsPlaceholderStatement(semantic))
            {
                continue;
            }

            if (statement is StructuredStatement.DoWhile candidate && found is null)
            {
                found = candidate;
                continue;
            }

            return false;
        }

        if (found is null)
        {
            return false;
        }

        loop = found;
        return true;
    }

    private static IEnumerable<StructuredStatement> FlattenTop(StructuredStatement.Block block)
    {
        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Block nested)
            {
                foreach (var child in FlattenTop(nested))
                {
                    yield return child;
                }
            }
            else
            {
                yield return statement;
            }
        }
    }

    private static (bool Upper, long Exclusive)? Bound(string op, long value, bool unsigned, int width)
    {
        var minValue = unsigned
            ? 0L
            : width >= 64 ? long.MinValue : -(1L << (width - 1));
        var maxValue = unsigned
            ? (width >= 63 ? long.MaxValue : (1L << width) - 1)
            : (width >= 64 ? long.MaxValue : (1L << (width - 1)) - 1);
        return op switch
        {
            "<" => (true, value),
            "<=" when value < maxValue => (true, value + 1),
            ">" => (false, value),
            ">=" when value > minValue => (false, value - 1),
            _ => null
        };
    }

    private static bool IsRelational(string op) =>
        op is "<" or "<=" or ">" or ">=";

    private static SemanticExpression Peel(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary unary
            && unary.Type is TypeConstraint.Integer { Width: var dw and > 0, Signedness: var ds and (Signedness.Signed or Signedness.Unsigned), IsCharacter: var dc }
            && unary.Operand.Type is TypeConstraint.Integer { Width: var sw and > 0, Signedness: var ss and (Signedness.Signed or Signedness.Unsigned), IsCharacter: var sc }
            && ds == ss
            && dc == sc
            && dw >= sw
            && (unary.Operator is "int_convert" or "sign_extend" or "cast" && ds == Signedness.Signed
                || unary.Operator is "uint_convert" or "zero_extend" or "cast" && ds == Signedness.Unsigned))
        {
            expression = unary.Operand;
        }

        return expression;
    }
}
