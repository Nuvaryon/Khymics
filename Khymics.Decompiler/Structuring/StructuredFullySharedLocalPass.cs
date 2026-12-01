using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 局部的类型里还写着完全共享的占位（<c>__Il2CppFullySharedGenericType</c>，发射成 T），可这个方法没有类型形参：T 是这次调用的实例，调用点说得出来。
/// <list type="bullet">
/// <item><c>Job&lt;T&gt; job; …; RegisterJob&lt;PathResult&gt;(job);</c>：泛型方法的类型实参就是 T。</item>
/// <item><c>T y = default(T); EqualityComparer&lt;object&gt;.Default.Equals(ref x, y);</c>（内联的 <c>EqualsDefault</c>，完全共享的代码按地址传）：同一次调用的另一个实参说得出 T，比较器也是这个实例。</item>
/// </list>
/// </summary>
public sealed class StructuredFullySharedLocalPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (PrintedGenericTypeKeys.TypeParametersInScope(context.Semantic.Method))
        {
            return body;
        }

        var closed = new Dictionary<int, TypeConstraint>();
        foreach (var call in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Call>())
        {
            var placeholders = call.Arguments.OfType<SemanticExpression.Local>().Where(local => Mentions(local.Type)).ToList();
            if (placeholders.Count == 0)
            {
                continue;
            }

            if (call.Method is { Arguments: [var stated] } && !Mentions(stated))
            {
                foreach (var local in placeholders)
                {
                    closed[local.Id] = Substitute(local.Type, stated);
                }

                continue;
            }

            if (call.Arguments.OfType<SemanticExpression.Local>().FirstOrDefault(local => local.Type is TypeConstraint.ManagedValue && !Mentions(local.Type)) is { Type: TypeConstraint.ManagedValue { Type: var sibling } })
            {
                foreach (var local in placeholders)
                {
                    closed[local.Id] = new TypeConstraint.ManagedValue(sibling, local.Evidence);
                }

            }
        }

        if (closed.Count == 0)
        {
            return body;
        }

        return StructuredExpressionMap.Map(body, node => node switch
        {
            SemanticExpression.Local local when closed.TryGetValue(local.Id, out var type) => local with { Type = type },
            SemanticExpression.Call { Method.DeclaringType: var shared, Receiver: { } receiver, Method: { } method } call
                when Shared(shared)
                     && call.Arguments.OfType<SemanticExpression.Local>().FirstOrDefault(local => closed.ContainsKey(local.Id)) is { Type: TypeConstraint.ManagedValue { Type: var instance } } =>
                call with
                {
                    Receiver = ClosedStatic(receiver, instance),
                    Method = method with { DeclaringType = Closed(shared, instance) },
                    ParameterTypes = default
                },
            _ => node
        });
    }

    /// <summary>实例从静态取值来（<c>EqualityComparer&lt;T&gt;.Default</c>）：类型上的实参一起闭合。</summary>
    private static SemanticExpression ClosedStatic(SemanticExpression receiver, TypeKey instance) =>
        receiver is SemanticExpression.Call { Method: { DeclaringType: var shared } method, Receiver: null } getter && Shared(shared)
            ? getter with { Method = method with { DeclaringType = Closed(shared, instance) } }
            : receiver;

    /// <summary>类型的唯一实参还是共享的那份：占位，或发射成 object 的引用共享。</summary>
    private static bool Shared(TypeKey type) =>
        type.Arguments switch
        {
            [var argument] => IsPlaceholder(argument) || argument is { Namespace: "System", Name: "Object" },
            [] => type.Name.EndsWith("`1", StringComparison.Ordinal),
            _ => false
        };

    private static TypeKey Closed(TypeKey shared, TypeKey instance) => shared with { GenericArguments = [instance] };

    private static bool Mentions(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedValue { Type: var key } => Mentions(key),
            TypeConstraint.ManagedReference { Type: { } key } => Mentions(key),
            _ => false
        };

    private static bool Mentions(TypeKey key) =>
        IsPlaceholder(key) || key.Arguments.Any(Mentions);

    private static bool IsPlaceholder(TypeKey key) =>
        key.Name == FullySharedGenericAbi.AnyTypeName || FactDbSemanticAdapters.IsBareTypeParameter(key);

    private static TypeConstraint Substitute(TypeConstraint type, TypeKey stated) =>
        type switch
        {
            TypeConstraint.ManagedValue { Type: var key } value => value with { Type = Substitute(key, stated) },
            TypeConstraint.ManagedReference { Type: { } key } reference => reference with { Type = Substitute(key, stated) },
            _ => type
        };

    private static TypeKey Substitute(TypeKey key, TypeKey stated) =>
        IsPlaceholder(key)
            ? stated
            : key.Arguments.IsEmpty
                ? key
                : key with { GenericArguments = [.. key.Arguments.Select(argument => Substitute(argument, stated))] };
}
