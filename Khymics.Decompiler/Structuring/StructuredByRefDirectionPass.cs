using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 调用处 byref 实参的方向（<c>ref</c> / <c>out</c> / <c>in</c>）按被调方法 metadata 的形参属性定（PARAM_ATTRIBUTE_OUT / IN）。
/// 共享泛型实例化的调用点签名里常常没有 byref（<c>TryGetData&lt;object&gt;</c> 的 <c>Il2CppObject**</c>），实参是字段 / 栈槽地址时
/// 各趟只能先标成 ref：<c>data.TryGetData&lt;List&lt;int&gt;&gt;("…", ref ids)</c>，而声明是 <c>out T data</c>——ref 要求实参先有确定值，
/// 局部就多出一句 <c>List&lt;int&gt; ids = default(List&lt;int&gt;);</c>，读法也和源码不同；<c>in</c> 形参写成 <c>ref</c> 编译不过。
/// 只改已经是 byref 的形参的方向；查不到签名、元数对不上的不动。判据只用 metadata 的形参属性。
/// </summary>
public sealed class StructuredByRefDirectionPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (context.FieldLookup is not IMethodReturnTypeLookup lookup
            || !StructuredExpressionWalk.All(body).Any(expression => IsByRefCall(expression)))
        {
            return body;
        }

        return StructuredExpressionMap.Map(body, expression => Synchronize(expression, lookup));
    }

    private static bool IsByRefCall(SemanticExpression expression) =>
        expression is SemanticExpression.Call { Method: not null, ParameterTypes.IsDefaultOrEmpty: false } call
        && call.ParameterTypes.Any(type => type is TypeConstraint.ManagedByRef);

    private static SemanticExpression Synchronize(SemanticExpression expression, IMethodReturnTypeLookup lookup)
    {
        if (!IsByRefCall(expression)
            || expression is not SemanticExpression.Call { Method: { } method } call
            || lookup.MethodParameterTypes(method) is not { } declared
            || declared.Length != call.ParameterTypes.Length)
        {
            return expression;
        }

        ImmutableArray<TypeConstraint>.Builder? builder = null;
        for (var index = 0; index < declared.Length; index++)
        {
            if (call.ParameterTypes[index] is TypeConstraint.ManagedByRef current
                && declared[index] is TypeConstraint.ManagedByRef { Direction: var direction }
                && current.Direction != direction)
            {
                builder ??= call.ParameterTypes.ToBuilder();
                builder[index] = current with { Direction = direction };
            }
        }

        return builder is null ? expression : call with { ParameterTypes = builder.ToImmutable() };
    }
}
