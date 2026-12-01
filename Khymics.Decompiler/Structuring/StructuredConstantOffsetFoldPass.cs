using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 整数上叠在一起的常数偏移合成一个：<c>i - 1 + 1</c> 是 <c>i</c>，<c>num29 - 2 + 3</c> 是 <c>num29 + 1</c>。
/// 偏置计数改基（<see cref="InductionRebasePass"/>）、单次使用内联都会把 <c>t = i - 1</c> 代进 <c>t + 1</c>，代完不再化简
/// （UIButton 的 <c>hitTestCorners[i - 1 + 1]</c>、CameraBloom 的 <c>num4 - 3 - 1 + 1 + 1</c>，全量约三十处）。
/// <para>
/// 模 2^n 下 <c>(x ± a) ± b</c> 恒等于 <c>x ± (a ± b)</c>，前提是两次运算同宽：内外两层都是同一位宽的整数（加减与符号无关，
/// 符号定没定都一样；合出来的节点取外层的类型）或都还没定型（Conflict / 未知，寄存器运算本来同宽）才合。带 f 的浮点运算、类型是浮点 / 托管引用的不动；合出来的偏移
/// 超出 int 范围的不动。判据只看运算符、常数与类型。
/// </para>
/// </summary>
public sealed class StructuredConstantOffsetFoldPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return StructuredExpressionWalk.All(body).Any(node => Fold(node) is not null)
            ? StructuredExpressionMap.Map(body, node => Fold(node) ?? node)
            : body;
    }

    /// <summary>两层偏移合成一层；不是两层同宽的整数常数偏移时给 null。自底向上走，更长的链由里往外一层层合。</summary>
    internal static SemanticExpression? Fold(SemanticExpression expression)
    {
        if (Offset(expression) is not ({ } outer, var inner, var outerConstant, var b)
            || Offset(inner) is not ({ } nested, var root, _, var a)
            || !SameWidth(outer.Type, nested.Type))
        {
            return null;
        }

        var sum = (Int128)a + b;
        // 排除 int.MinValue：Abs(int.MinValue) == 2147483648 强转回 int 会回绕为 -2147483648，导致 `- 2147483648` 翻号！
        if (sum <= int.MinValue || sum > int.MaxValue)
        {
            return null;
        }

        var magnitude = (long)Int128.Abs(sum);
        return sum == 0
            ? root
            : new SemanticExpression.Binary(
                sum > 0 ? "+" : "-",
                root,
                // 装箱的整数种类照外层那个常数（立即数从哪种寄存器来的痕迹），值换成合出来的偏移。
                outerConstant with
                {
                    Value = outerConstant.Value switch
                    {
                        int => (int)magnitude,
                        uint => (uint)magnitude,
                        ulong => (ulong)magnitude,
                        _ => (object)magnitude
                    }
                },
                outer.Type,
                outer.Evidence);
    }

    /// <summary><c>x + c</c> / <c>c + x</c> / <c>x - c</c>（c 是整数常数）：给出运算本身、x、那个常数与带符号的偏移。</summary>
    private static (SemanticExpression.Binary Sum, SemanticExpression Root, SemanticExpression.Constant Constant, long Offset)? Offset(
        SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: "+" or "-" } sum
            || !IsIntegerOperation(sum.Type))
        {
            return null;
        }

        return (sum.Operator, sum.Left, sum.Right) switch
        {
            ("+", var left, SemanticExpression.Constant right) when IsInteger(right, out var value) => (sum, left, right, value),
            ("+", SemanticExpression.Constant left, var right) when IsInteger(left, out var value) => (sum, right, left, value),
            ("-", var left, SemanticExpression.Constant right) when IsInteger(right, out var value) && value != long.MinValue => (sum, left, right, -value),
            _ => null
        };
    }

    private static bool IsInteger(SemanticExpression.Constant constant, out long value)
    {
        value = 0;
        return constant.Value is not (null or bool or char or float or double or decimal or string)
            && constant.Type is not TypeConstraint.Float
            && SemanticConstants.TryInt64(constant, out value);
    }

    /// <summary>运算是整数运算：节点类型是整数，或还没定型（不带 f 的 +/- 本来就是整数 / 地址运算）。</summary>
    private static bool IsIntegerOperation(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: > 1 } or TypeConstraint.Conflict or TypeConstraint.Unknown;

    private static bool SameWidth(TypeConstraint outer, TypeConstraint inner) =>
        (outer, inner) switch
        {
            (TypeConstraint.Integer left, TypeConstraint.Integer right) => left.Width == right.Width,
            (TypeConstraint.Conflict or TypeConstraint.Unknown, TypeConstraint.Conflict or TypeConstraint.Unknown) => true,
            _ => false
        };
}
