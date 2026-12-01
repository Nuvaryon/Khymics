using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// Unity 向量之间的隐式转换被内联成逐分量构造：<c>new Vector2(p.x, p.y)</c>（p 是 Vector3，源码是把 p 交给 Vector2 形参，
/// trench 的 <c>Physics2D.Raycast(position, right, …)</c>）、<c>new Vector3(v.x, v.y, 0f)</c>（v 是 Vector2）、Vector4 与 Vector2 / Vector3 互转。
/// 写回那次转换（<c>op_Implicit</c>，发射成 <c>(Vector2)p</c>）；同一类型的逐分量构造就是 p 本身。目标多出的分量必须是 +0f（Unity 的转换补 0），
/// 每个分量按序取自同一个 p，p 求值不写任何东西才收（多读的几次只是同一个值）。
/// </summary>
public sealed class StructuredVectorConversionPass : IStructuredResugaringPass
{
    private static readonly string[] Components = ["x", "y", "z", "w"];

    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return StructuredExpressionMap.Map(body, Convert);
    }

    private static SemanticExpression Convert(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue target } created
            || !created.Members.IsDefaultOrEmpty
            || Width(created.ObjectType) is not { } width
            || created.Arguments.Length != width
            || created.Arguments[0] is not SemanticExpression.Field { Receiver: { Type: TypeConstraint.ManagedValue { Type: var sourceType } } source }
            || Width(sourceType) is not { } sourceWidth
            || !StructuredRemainderPass.ReadsOnly(source))
        {
            return expression;
        }

        for (var index = 0; index < width; index++)
        {
            var matches = index < sourceWidth
                ? created.Arguments[index] is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } component
                    && component.Key.Name == Components[index]
                    && TypeKey.SameDefinition(component.Key.DeclaringType, sourceType)
                    && StructuralEquality.Equal(receiver, source)
                : IsPositiveZero(created.Arguments[index]);
            if (!matches)
            {
                return expression;
            }
        }

        if (width == sourceWidth)
        {
            return source;
        }

        // 运算符声明在哪个类型上：Vector2 ↔ Vector3 在 Vector2 里，涉及 Vector4 的在 Vector4 里。
        var owner = width == 4 || sourceWidth == 4
            ? width == 4 ? created.ObjectType : sourceType
            : width == 2 ? created.ObjectType : sourceType;
        return new SemanticExpression.Call(
            new MethodKey(owner, "op_Implicit"),
            "op_Implicit",
            null,
            [source],
            CallDispatch.Direct,
            target,
            created.Evidence,
            [source.Type]);
    }

    private static int? Width(TypeKey type) =>
        type.Namespace == "UnityEngine"
            ? type.Name switch
            {
                "Vector2" => 2,
                "Vector3" => 3,
                "Vector4" => 4,
                _ => null
            }
            : null;

    private static bool IsPositiveZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Type: TypeConstraint.Float, Value: var value }
        && value switch
        {
            float single => BitConverter.SingleToInt32Bits(single) == 0,
            double wide => BitConverter.DoubleToInt64Bits(wide) == 0,
            not null => SemanticConstants.TryInt64(value, out var bits) && bits == 0,
            _ => false
        };
}
