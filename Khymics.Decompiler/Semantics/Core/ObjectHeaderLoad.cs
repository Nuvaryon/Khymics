using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 读对象头：64 位 <c>Il2CppObject</c> 的 <c>klass</c> 在偏移 0。接收者是托管引用（类实例 / 数组），位移缺失或为 0；值类型字段可以从 0 起排，那种不算。
/// 没有 C# 对应物，虚 / 接口派发读 vtable 之前才用它。
/// </summary>
internal static class ObjectHeaderLoad
{
    public static bool Is(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: { IsDefaultOrEmpty: false } arguments
            })
        {
            return false;
        }

        if (arguments[0].Type is not TypeConstraint.ManagedReference || IsInteriorPointer(arguments[0]))
        {
            return false;
        }

        return arguments.Length == 1
            || arguments.Length >= 2 && IsZero(arguments[1]);
    }

    /// <summary>
    /// <c>ptr.add(k, obj)</c>（k ≠ 0）：对象内部的地址，类型虽然还挂着托管引用，读它读的是偏移 k 处的字段，不是对象头。
    /// </summary>
    private static bool IsInteriorPointer(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.sub", Arguments: var parts }
        && parts.Any(part => SemanticConstants.TryInt64(part, out var offset) && offset != 0);

    private static bool IsZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: byte or sbyte or short or ushort or int or uint or long or ulong }
        && SemanticConstants.TryInt64(expression, out var value)
        && value == 0;
}
