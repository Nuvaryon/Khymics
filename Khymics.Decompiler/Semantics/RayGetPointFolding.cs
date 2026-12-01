using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record RayGetPointFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 <c>ray.origin + ray.direction * t</c> 收成 <c>ray.GetPoint(t)</c>。
///
/// Unity 的 <c>Ray.GetPoint</c> 就是这一式，il2cpp 内联之后只剩向量加减。
/// 认的是同一接收者上的 origin / direction，不是某个游戏方法。
/// </summary>
public static class RayGetPointFolding
{
    public static RayGetPointFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var folded = 0;
        var rewritten = SemanticExpressionMap.Map(method, expression =>
        {
            if (TryGetPoint(expression) is not { } point)
            {
                return expression;
            }

            folded++;
            return point;
        });
        return folded == 0
            ? new RayGetPointFoldingResult(method, 0)
            : new RayGetPointFoldingResult(rewritten, folded);
    }

    private static SemanticExpression? TryGetPoint(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: "+" or "+f" } add)
        {
            return null;
        }

        if (TryOrigin(add.Left, out var ray, out var origin)
            && TryScaledDirection(add.Right, ray, out var distance))
        {
            return GetPoint(origin, ray, distance, expression);
        }

        if (TryOrigin(add.Right, out ray, out origin)
            && TryScaledDirection(add.Left, ray, out distance))
        {
            return GetPoint(origin, ray, distance, expression);
        }

        return null;
    }

    private static bool TryScaledDirection(
        SemanticExpression expression,
        SemanticExpression ray,
        out SemanticExpression distance)
    {
        distance = default!;
        if (expression is not SemanticExpression.Binary { Operator: "*" or "*f" } mul)
        {
            return false;
        }

        if (TryDirection(mul.Left, ray) && IsScale(mul.Right))
        {
            distance = mul.Right;
            return true;
        }

        if (TryDirection(mul.Right, ray) && IsScale(mul.Left))
        {
            distance = mul.Left;
            return true;
        }

        return false;
    }

    private static bool TryOrigin(
        SemanticExpression expression,
        out SemanticExpression ray,
        out SemanticExpression origin)
    {
        origin = expression;
        return TryNamedAccess(expression, "origin", out ray);
    }

    private static bool TryDirection(SemanticExpression expression, SemanticExpression ray) =>
        TryNamedAccess(expression, "direction", out var other) && Same(ray, other);

    private static bool TryNamedAccess(
        SemanticExpression expression,
        string name,
        out SemanticExpression receiver)
    {
        receiver = default!;
        switch (expression)
        {
            case SemanticExpression.Call call
                when IsName(call.Method?.Name ?? call.DisplayName, name)
                    && call.Receiver is { } fromCall
                    && (call.Arguments.IsDefaultOrEmpty || call.Arguments.Length == 0):
                receiver = fromCall;
                return true;
            case SemanticExpression.Field { Receiver: { } fromField } field
                when IsName(field.Key.Name, name):
                receiver = fromField;
                return true;
            default:
                return false;
        }
    }

    private static bool IsName(string actual, string expected) =>
        actual.Equals(expected, StringComparison.Ordinal)
        || actual.Equals("get_" + expected, StringComparison.Ordinal);

    private static bool IsScale(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Float or TypeConstraint.Integer
        || expression is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Constant;

    private static SemanticExpression GetPoint(
        SemanticExpression origin,
        SemanticExpression ray,
        SemanticExpression distance,
        SemanticExpression expression)
    {
        TypeKey? declared = ray.Type is TypeConstraint.ManagedValue managed
            ? managed.Type
            : null;
        var type = origin.MethodType()
            ?? declared
            ?? new TypeKey("UnityEngine.CoreModule.dll", "UnityEngine", "Ray");
        return new SemanticExpression.Call(
            new MethodKey(type, "GetPoint"),
            "GetPoint",
            ray,
            [distance],
            CallDispatch.Direct,
            expression.Type,
            expression.Evidence);
    }

    private static TypeKey? MethodType(this SemanticExpression expression) =>
        expression is SemanticExpression.Call { Method: { } method }
            ? method.DeclaringType
            : expression is SemanticExpression.Field field
                ? field.Key.DeclaringType
                : null;

    private static bool Same(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Call first, SemanticExpression.Call second) =>
                first.DisplayName == second.DisplayName
                && ((first.Receiver is null && second.Receiver is null)
                    || first.Receiver is { } leftReceiver
                    && second.Receiver is { } rightReceiver
                    && Same(leftReceiver, rightReceiver)),
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key.Name == second.Key.Name
                && ((first.Receiver is null && second.Receiver is null)
                    || first.Receiver is { } leftField
                    && second.Receiver is { } rightField
                    && Same(leftField, rightField)),
            _ => false
        };
}
