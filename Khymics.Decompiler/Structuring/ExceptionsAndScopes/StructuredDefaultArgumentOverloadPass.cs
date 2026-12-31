using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 内联掉的默认实参重载折回。Unity 的 <c>Mathf.SmoothDamp(c, t, ref v, smoothTime)</c> 本体是补上 <c>Mathf.Infinity, Time.deltaTime</c>
/// 再调全参版本；clang 把它内联了，调用方剩下 <c>Mathf.SmoothDamp(c, t, ref v, smoothTime, float.PositiveInfinity, Time.deltaTime)</c>（g2 22 处）。
/// 尾部实参正是某个较短重载补上的那几个固定值（同一个常量、同一个无参静态调用 / 静态字段 / 固定分配）时换成那个重载：调的还是同一个方法，
/// 尾部那几个都在头几个实参之后、按实参次序求值，换过去次序不变。判据见 <see cref="IInlinedAccessorPolicy.FindShortOverloads"/>，取形参最少的那个。
/// 放在最后一次内联之后：那时尾部的 <c>Time.deltaTime</c> 才代进了实参。不折进正在反编译的方法自己——那个较短重载自己的本体就是这次调用，
/// 折了成自己调自己（g2 AudioManager.PlayClipAtPosition 的两参版本）。较短重载的形参类型要与这次调用头几个实参的形参类型逐个相同
/// （<c>M(string a) =&gt; M(a, 0)</c> 时 <c>M(obj, 0)</c> 写成 <c>M(obj)</c> 就编不过）；查不到的不折。
/// </summary>
public sealed class StructuredDefaultArgumentOverloadPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (context.FieldLookup is not IInlinedAccessorPolicy policy)
        {
            return body;
        }

        var current = context.Semantic.Method;
        return StructuredExpressionMap.Map(body, expression => Shorten(expression, current, policy));
    }

    private static SemanticExpression Shorten(SemanticExpression expression, Model.MethodKey current, IInlinedAccessorPolicy policy)
    {
        if (expression is not SemanticExpression.Call { Dispatch: CallDispatch.Direct, Method: { } callee, StructureReturn: null } call)
        {
            return expression;
        }

        foreach (var overload in policy.FindShortOverloads(callee, call.Receiver is null, call.Arguments.Length, current.DeclaringType))
        {
            if (overload.Parameters + overload.Tail.Length == call.Arguments.Length
                && !InlinedAccessorBodies.SameMethod(overload.Method, current)
                && !overload.ParameterTypes.IsDefault
                && overload.ParameterTypes.Length == overload.Parameters
                && !call.ParameterTypes.IsDefaultOrEmpty
                && call.ParameterTypes.Length == call.Arguments.Length
                && overload.ParameterTypes.Select((type, index) => SameType(type, call.ParameterTypes[index])).All(same => same)
                && overload.Tail.Select((fixedValue, index) => EqualFixedValue(
                    Normalized(call.Arguments[overload.Parameters + index]),
                    Normalized(fixedValue))).All(same => same))
            {
                return call with
                {
                    Method = overload.Method,
                    DisplayName = overload.Method.Name,
                    Arguments = call.Arguments[..overload.Parameters],
                    ParameterTypes = call.ParameterTypes.IsDefaultOrEmpty ? call.ParameterTypes : call.ParameterTypes[..overload.Parameters]
                };
            }
        }

        return expression;
    }

    private static bool EqualFixedValue(SemanticExpression actual, SemanticExpression expected)
    {
        if (actual is SemanticExpression.Constant { Value: float leftFloat }
            && expected is SemanticExpression.Constant { Value: float rightFloat })
        {
            return BitConverter.SingleToInt32Bits(leftFloat) == BitConverter.SingleToInt32Bits(rightFloat);
        }

        if (actual is SemanticExpression.Constant { Value: double leftDouble }
            && expected is SemanticExpression.Constant { Value: double rightDouble })
        {
            return BitConverter.DoubleToInt64Bits(leftDouble) == BitConverter.DoubleToInt64Bits(rightDouble);
        }

        return StructuralEquality.Equal(actual, expected);
    }

    /// <summary>形参类型相同：同一种约束、同宽同符号、同一个类型键、同一引用方向（不比证据——两边是各自解析出来的）。</summary>
    private static bool SameType(TypeConstraint left, TypeConstraint right) =>
        (left, right) switch
        {
            (TypeConstraint.Float l, TypeConstraint.Float r) => l.Width == r.Width,
            (TypeConstraint.Integer l, TypeConstraint.Integer r) => l.Width == r.Width && l.Signedness == r.Signedness && l.IsCharacter == r.IsCharacter,
            (TypeConstraint.Enum { Type: { } l }, TypeConstraint.Enum { Type: { } r }) => l.ToString() == r.ToString(),
            (TypeConstraint.ManagedValue { Type: { } l }, TypeConstraint.ManagedValue { Type: { } r }) => l.ToString() == r.ToString(),
            (TypeConstraint.ManagedReference { Type: { } l }, TypeConstraint.ManagedReference { Type: { } r }) => l.ToString() == r.ToString(),
            (TypeConstraint.ManagedByRef { Type: { } l } leftReference, TypeConstraint.ManagedByRef { Type: { } r } rightReference) =>
                leftReference.Direction == rightReference.Direction && l.ToString() == r.ToString(),
            _ => false
        };

    /// <summary>
    /// 去掉窄转换；浮点定型、值还是寄存器位的常量写成浮点值（提升出来的重载本体里 +Inf 还是 <c>0x7F800000</c>，调用方那边已折成 Infinity）。
    /// </summary>
    private static SemanticExpression Normalized(SemanticExpression value) =>
        InlinedAccessorBodies.PeelConversions(value) is SemanticExpression.Constant { Type: TypeConstraint.Float { Width: var width }, Value: not (float or double) } constant
        && SemanticConstants.TryInt64(constant, out var bits)
            ? constant with { Value = width == 64 ? BitConverter.Int64BitsToDouble(bits) : (object)BitConverter.Int32BitsToSingle(unchecked((int)bits)) }
            : InlinedAccessorBodies.PeelConversions(value);
}
