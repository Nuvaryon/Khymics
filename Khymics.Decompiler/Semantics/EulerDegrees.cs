using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// <c>Quaternion.Euler</c> 的度数实参从弧度还原。<c>Euler(x, y, z)</c> 就是 <c>Internal_FromEulerRad(new Vector3(x, y, z) * Deg2Rad)</c>；
/// 内联之后乘 Deg2Rad 分进了各分量（<c>new Vector3(a * Deg2Rad, b * -Deg2Rad, …)</c>：取负的度数，clang 把负号挪进了常数），
/// 常量分量被预先算成了弧度（<c>180f * Deg2Rad</c> 成了 π）。乘的是 ±Deg2Rad 就除回；常量弧度只在「某个整度或半度（单精度）乘 Deg2Rad
/// 恰好得到它」时还原，往返不精确的不动——写回的 Euler 算出来的弧度每一位都与原来相同。
/// </summary>
internal static class EulerDegrees
{
    /// <summary><c>Mathf.Deg2Rad</c>（单精度，<c>PI * 2F / 360F</c>）。</summary>
    private const float Deg2Rad = (float)(Math.PI * 2.0 / 360.0);

    /// <summary>
    /// 一个弧度分量对应的度数；不是乘 ±Deg2Rad、也不是能精确往返的常量时为 null。
    /// <paramref name="radian"/> 给局部读一个机会：它装着某个度数乘 Deg2Rad（几次内联的 Euler 共用的那一份）时返回那个度数。
    /// </summary>
    public static SemanticExpression? Component(SemanticExpression component, Func<SemanticExpression.Local, SemanticExpression?>? radian = null) =>
        component switch
        {
            SemanticExpression.Binary { Operator: "*" or "*f", Left: var left, Right: var right } =>
                IsDeg2Rad(right) ? left
                : IsDeg2Rad(left) ? right
                : IsNegatedDeg2Rad(right) ? Negate(left)
                : IsNegatedDeg2Rad(left) ? Negate(right)
                : null,
            SemanticExpression.Unary { Operator: "-", Operand: var operand } => Component(operand, radian) is { } degrees ? Negate(degrees) : null,
            // 两臂都是度数的选择（`Euler(c ? -60f : 30f, 0f, 0f)`，clang 把乘 Deg2Rad 提前算进了两臂）。
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse] } select =>
                Component(whenTrue, radian) is { } first && Component(whenFalse, radian) is { } second
                    ? select with { Arguments = [condition, first, second], Type = first.Type }
                    : null,
            SemanticExpression.Constant constant => ConstantDegrees(constant),
            SemanticExpression.Local local => radian?.Invoke(local),
            _ => null
        };

    /// <summary>整颗向量乘 Deg2Rad（<c>v * Deg2Rad</c>、<c>Deg2Rad * v</c>，向量乘标量的运算符）时的那颗度数向量；不是时为 null。</summary>
    public static SemanticExpression? Whole(SemanticExpression vector) =>
        vector switch
        {
            SemanticExpression.Call { Method.Name: "op_Multiply", Receiver: null, Arguments: [var left, var right] } =>
                IsDeg2Rad(right) ? left : IsDeg2Rad(left) ? right : null,
            // `fmul v.4s` 乘一颗 Deg2Rad 广播出来的常量（认成了逐分量的 Scale）是同一回事。
            SemanticExpression.Call { Method.Name: "Scale", Receiver: null, Arguments: [var scaled, var by] } =>
                IsDeg2RadSplat(by) ? scaled : IsDeg2RadSplat(scaled) ? by : null,
            // clang 把两臂的 Euler 并成一次 Internal_FromEulerRad。
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse] } select =>
                WholeOrLanes(whenTrue) is { } first && WholeOrLanes(whenFalse) is { } second
                    ? select with { Arguments = [condition, first, second], Type = first.Type }
                    : null,
            _ => null
        };

    /// <summary>一臂是折好的常量（<c>new Vector3(0f, 3.1415927f, 0f)</c>，clang 把 180f * Deg2Rad 算好了）：逐分量换回度数。</summary>
    private static SemanticExpression? WholeOrLanes(SemanticExpression vector)
    {
        if (Whole(vector) is { } whole)
        {
            return whole;
        }

        if (vector is not SemanticExpression.NewObject { Arguments: { IsDefaultOrEmpty: false } lanes } created)
        {
            return null;
        }

        var degrees = lanes.Select(lane => Component(lane)).ToArray();
        return degrees.All(lane => lane is not null) ? created with { Arguments = [.. degrees.Select(lane => lane!)] } : null;
    }

    private static bool IsDeg2RadSplat(SemanticExpression vector) =>
        vector is SemanticExpression.NewObject { Arguments: { IsDefaultOrEmpty: false } lanes } && lanes.All(IsDeg2Rad);

    /// <summary>常量分量：单精度弧度（浮点数或按位存放）对应的度数；整数位型的 0（xzr 清零，<c>UInt64/i32=0</c>）就是 0f 度。</summary>
    private static SemanticExpression? ConstantDegrees(SemanticExpression.Constant constant) =>
        constant.Value is not float && SemanticConstants.TryInt64(constant.Value!, out var bits) && bits == 0
            ? Degree(0f, constant)
            : Single(constant) is { } radians && Degrees(radians) is { } degrees
                ? Degree(degrees, constant)
                : null;

    private static SemanticExpression.Constant Degree(float degrees, SemanticExpression.Constant source) =>
        new(degrees, new TypeConstraint.Float(32, source.Evidence), source.Evidence);

    /// <summary>
    /// 弧度恰好是某个半度的整数倍（整度也是）乘 Deg2Rad（单精度）的结果时，那个度数；0 就是 0（保留符号）。
    /// 只认这一个候选：单精度弧度除回去离那个度数远不到四分之一度。
    /// </summary>
    public static float? Degrees(float radians)
    {
        if (!float.IsFinite(radians))
        {
            return null;
        }

        var degrees = (float)(Math.Round(radians / (double)Deg2Rad * 2) / 2);
        return (float)(degrees * Deg2Rad) == radians ? degrees : null;
    }

    /// <summary>常量的单精度值：单精度浮点数，或类型是 32 位浮点、按位存放的整数（<c>UInt64/Float=0x40490FDB</c>）。</summary>
    private static float? Single(SemanticExpression.Constant constant) =>
        constant.Value switch
        {
            float single => single,
            { } value when constant.Type is TypeConstraint.Float { Width: 32 } && SemanticConstants.TryInt64(value, out var bits) =>
                BitConverter.Int32BitsToSingle(unchecked((int)bits)),
            _ => null
        };

    /// <summary><c>Mathf.Deg2Rad</c> 本身，或恰好等于它的单精度常量（差一位就不是：写回的 Euler 乘的是真正的 Deg2Rad）。</summary>
    private static bool IsDeg2Rad(SemanticExpression expression) =>
        expression is SemanticExpression.Field { Key: { Name: "Deg2Rad", DeclaringType: { Namespace: "UnityEngine", Name: "Mathf" } } }
        || expression is SemanticExpression.Constant constant && Single(constant) == Deg2Rad;

    private static bool IsNegatedDeg2Rad(SemanticExpression expression) =>
        expression is SemanticExpression.Unary { Operator: "-", Operand: var operand } && IsDeg2Rad(operand)
        || expression is SemanticExpression.Constant constant && Single(constant) == -Deg2Rad;

    private static SemanticExpression Negate(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.Unary { Operator: "-", Operand: var operand } => operand,
            SemanticExpression.Constant { Value: float single } constant => constant with { Value = -single },
            _ => new SemanticExpression.Unary("-", value, value.Type, value.Evidence)
        };
}
