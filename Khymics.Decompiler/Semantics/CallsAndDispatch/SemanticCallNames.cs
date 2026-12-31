using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 从已经折过或还没折的调用上取出方法名。il2cpp 里同一句源码可能是
/// <c>Call</c>，也可能是 <c>call.unknown(..., metadata.method::T::Name)</c>。
/// </summary>
internal static class SemanticCallNames
{
    public static string? MethodName(SemanticExpression? expression)
    {
        switch (expression)
        {
            case SemanticExpression.Call call:
                return Simple(call.DisplayName) ?? Simple(call.Method?.Name);
            case SemanticExpression.RuntimeIntrinsic intrinsic
                when FactDbVirtualDispatchResolver.TryParseUsageName(
                    intrinsic.Name,
                    out _,
                    out _,
                    out var method):
                return Simple(method);
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "call.indirect"
            } call:
                for (var index = call.Arguments.Length - 1; index >= 0; index--)
                {
                    if (MethodName(call.Arguments[index]) is { } inner)
                    {
                        return inner;
                    }
                }

                return null;
            case SemanticExpression.Field { Key.Name: { } name }:
                return Simple(name);
            default:
                return null;
        }
    }

    public static string? MethodName(SemanticStatement statement) =>
        MethodName(statement switch
        {
            SemanticStatement.Assign assign => assign.Value,
            SemanticStatement.Expression expression => expression.Value,
            SemanticStatement.Return { Value: { } value } => value,
            _ => null
        });

    public static SemanticExpression? InstanceReceiver(SemanticExpression expression)
    {
        switch (expression)
        {
            case SemanticExpression.Call { Receiver: { } receiver }:
                return receiver;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "call.indirect",
                Arguments.Length: > 0
            } call:
                foreach (var argument in call.Arguments)
                {
                    if (argument is SemanticExpression.RuntimeIntrinsic intrinsic
                        && (intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal)
                            || FactDbVirtualDispatchResolver.TryParseUsageName(
                                intrinsic.Name,
                                out _,
                                out _,
                                out _)))
                    {
                        continue;
                    }

                    return argument;
                }

                return call.Arguments[0];
            default:
                return expression;
        }
    }

    public static bool IsMethod(SemanticExpression? expression, params string[] names)
    {
        var method = MethodName(expression);
        if (method is null)
        {
            return false;
        }

        foreach (var name in names)
        {
            if (string.Equals(method, name, StringComparison.Ordinal)
                || string.Equals(method, "get_" + name, StringComparison.Ordinal))
            {
                return true;
            }
        }

        return false;
    }

    private static string? Simple(string? name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return null;
        }

        var tick = name.IndexOf('`');
        if (tick >= 0)
        {
            name = name[..tick];
        }

        var token = name.IndexOf('[');
        if (token >= 0)
        {
            name = name[..token];
        }

        var separator = name.LastIndexOf("::", StringComparison.Ordinal);
        if (separator >= 0)
        {
            name = name[(separator + 2)..];
        }

        // 泛型方法的显示名带类型实参：`AwaitUnsafeOnCompleted<TaskAwaiter, Foo.<Init>d__2>`。先把 `<…>` 摘掉，
        // 否则按最后一个 '.' 切会切进类型实参里。开头的 '<' 是编译器生成名（`<Foo>b__0`），不动。
        var generic = name.IndexOf('<');
        if (generic > 0 && name.EndsWith('>'))
        {
            name = name[..generic];
        }

        var dot = name.LastIndexOf('.');
        return dot >= 0 ? name[(dot + 1)..] : name;
    }
}
