using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 成员声明在 D 上，接收者的静态类型却是 D 的基类或接口：源码在这里转换过（<c>((Registerations&lt;T&gt;)value).TheObjs</c>），isinst / castclass 的检查被内联或并掉了，
/// 局部按赋值定成了基类。层次由 metadata 证明，查不出就不动；<c>this</c> 和基类调用不算。
/// </summary>
public static class ReceiverDowncastFolding
{
    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        var changed = false;
        SemanticExpression Cast(SemanticExpression receiver, TypeKey declared)
        {
            changed = true;
            return new SemanticExpression.Unary("cast", receiver, new TypeConstraint.ManagedReference(declared, receiver.Evidence), receiver.Evidence);
        }

        bool Narrower(SemanticExpression receiver, TypeKey declared) =>
            receiver is not (SemanticExpression.Parameter { Index: -1 } or SemanticExpression.Unary { Operator: "cast" or "as" })
            && receiver.Type is TypeConstraint.ManagedReference { Type: { } held }
            && !TypeKey.SameDefinition(held, declared)
            && lookup.IsAssignableTo(held, declared, context) != true
            && lookup.IsAssignableTo(declared, held, context) == true;

        var closed = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .Select(node => node.Type is TypeConstraint.ManagedReference { Type: { IsConstructed: true } type } ? type : (TypeKey?)null)
            .OfType<TypeKey>()
            .Where(type => !type.Arguments.Any(SharedGenericUseFolding.IsSystemObject))
            .Distinct()
            .ToList();

        // 共享代码里成员键上的声明类型可能是占位（`Registerations<object>`）或未带实参的开放泛型定义（`Serializer`1`）：
        // 方法里已经有写明实参的同一泛型（`Serializer<T>`、`new Registerations<T>()`）就按它转；
        // 若连唯一闭合实例也找不到且声明类型是未闭合的开放泛型定义，绝不插开放转型（发射端会补成 `<object>`，运行期抛 InvalidCastException）。
        static bool IsUnclosedGeneric(TypeKey key) =>
            key.Name.Contains('`', StringComparison.Ordinal) && key.Arguments.IsDefaultOrEmpty;

        TypeKey? Stated(TypeKey declared)
        {
            if ((declared.Arguments.Any(SharedGenericUseFolding.IsSystemObject) || IsUnclosedGeneric(declared))
                && closed.Where(type => TypeKey.SameDefinition(type, declared)).ToList() is [var only])
            {
                return only;
            }

            return IsUnclosedGeneric(declared) ? null : declared;
        }

        // 值类型在偏移 0 处被提前折成首字段的调用接收者（如完全共享枚举器栈槽上的 `enumerator._list.Dispose()`）：
        // 若首字段类型确定不可赋给被调方法声明类型（List<T> 不实现 IDisposable），而值类型宿主本身正是（或实现）该声明类型，
        // 按 ECMA-335 调用接收者实为该值类型宿主本身。
        bool TryUnwrapZeroOffsetValueFieldReceiver(SemanticExpression receiver, TypeKey declared, out SemanticExpression unwrapped)
        {
            unwrapped = receiver;
            if (receiver is not SemanticExpression.Field { IsStatic: false, Receiver: { } host, Key: var fieldKey, Type: var fieldType }
                || host.Type is not TypeConstraint.ManagedValue { Type: var hostType }
                || lookup.IsValueType(hostType, context) != true
                || lookup.FindInstanceField(hostType, 0, context) is not { Key.Name: var zeroFieldName }
                || !string.Equals(zeroFieldName, fieldKey.Name, StringComparison.Ordinal)
                || ManagedArrayType.KeyOf(fieldType) is not { } fieldTypeKey
                || lookup.IsAssignableTo(fieldTypeKey, declared, context) != false)
            {
                return false;
            }

            if (TypeKey.SameDefinition(hostType, declared)
                || lookup.IsAssignableTo(hostType, declared, context) == true)
            {
                changed = true;
                unwrapped = host;
                return true;
            }

            return false;
        }

        var result = SemanticExpressionMap.Map(method, expression => expression switch
        {
            SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key.DeclaringType: var declared } field
                when Narrower(receiver, declared) && Stated(declared) is { } target =>
                field with { Receiver = Cast(receiver, target) },
            SemanticExpression.Call { Receiver: { } receiver, Method.DeclaringType: var declared } call
                when TryUnwrapZeroOffsetValueFieldReceiver(receiver, declared, out var host) =>
                call with { Receiver = host },
            SemanticExpression.Call { Receiver: { } receiver, Method.DeclaringType: var declared, Dispatch: not CallDispatch.Base } call
                when Narrower(receiver, declared) && Stated(declared) is { } target =>
                call with { Receiver = Cast(receiver, target) },
            _ => expression
        });
        return changed ? result : method;
    }
}
