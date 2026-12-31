using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record InlinedForwarderFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 内联掉的转发方法折回调用。源码编得过，一次在使用处调不到的调用（C# 可访问性）就只能是经一个调得到的方法转来的：
/// clang 把只有一句转发的方法内联了，二进制里剩下对 internal / private / 私有嵌套类方法的直接调用。
/// Mirror 的 <c>reader.ReadVector3()</c>（<c>=&gt; reader.ReadBlittable&lt;Vector3&gt;()</c>，ReadBlittable 是 internal；
/// sanandreas 的网络同步代码两百多处）、Yodo1 的 <c>Yodo1JSON.Serialize(o)</c>（<c>=&gt; Serializer.Serialize(o)</c>，Serializer 是私有嵌套类）。
/// <para>
/// 判据（<see cref="IInlinedAccessorPolicy.CanCallDirectly"/> / <see cref="IInlinedAccessorPolicy.FindForwarder"/>）：被调方法在当前类型里
/// 调不到；找到的转发方法本体恰好一句把自己的形参原样、各用一次转给被调方法的那次直接调用（同一实例化），非虚、调得到。
/// 换成对它的调用，实参按它的形参从原调用里取。转发方法的本体就是这一次调用，换过去机器码一样（接收者的空检查也一样：
/// 实例转发方法的 this 与扩展方法的头一个形参都是原来的接收者）。
/// </para>
/// <para>
/// 调用方拿到的被调实例可能走隐藏的返回缓冲（完全泛型共享：sanandreas 里 <c>reader.ReadBlittable&lt;float&gt;()</c> 调的是共享实现，
/// 结果写进 <see cref="SemanticExpression.Call.StructureReturn"/>）。缓冲只说明值落在哪里，与调的是哪个方法无关：换成转发方法照样带着它。
/// </para>
/// </summary>
public static class InlinedForwarderFolding
{
    public static InlinedForwarderFoldingResult Apply(SemanticMethod method, object? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is not IInlinedAccessorPolicy policy)
        {
            return new InlinedForwarderFoldingResult(method, 0);
        }

        var current = method.Method;
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var count = folded;
                var next = SemanticExpressionRewrite.Statement(statements[index], expression => Rewrite(expression, current, policy, definitions, ref count));
                folded = count;
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new InlinedForwarderFoldingResult(method, 0)
            : new InlinedForwarderFoldingResult(SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        MethodKey current,
        IInlinedAccessorPolicy policy,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        if (expression is not SemanticExpression.Call { Method: { } callee } call
            || policy.CanCallDirectly(callee, current.DeclaringType, call.Receiver?.Type)
            || policy.FindForwarder(callee, call.Receiver is null, call.Arguments.Length, call.Type, call.Dispatch, current.DeclaringType) is not { } forwarder)
        {
            return expression;
        }

        SemanticExpression Source(int position) => position < 0 ? call.Receiver! : call.Arguments[position];
        TypeConstraint SourceType(int position) =>
            position < 0 ? call.Receiver!.Type : call.ParameterTypes[position];
        var forwardedArguments = forwarder.Sources.Select(Source).ToImmutableArray();
        // 转发包装的形参类型往往比私有目标更窄（如 BinaryPrefs.SetString(string, string) 转发到 AddKey(string, object)）：
        // 若调用点实参类型与该公开转发包装的形参大类冲突（如 int / bool / double / 装箱值 传给 string），
        // 绝不能硬套该转发包装，保留原调用交由后续带实参类型匹配的 PublicWrapper 还原为 SetInt / SetBool / SetDouble。
        var declaredParameters = (policy as IMethodReturnTypeLookup)?.MethodParameterTypes(forwarder.Method);
        if (declaredParameters is { IsDefaultOrEmpty: false } paramTypes
            && paramTypes.Length == forwardedArguments.Length
            && !AreArgumentsCompatible(forwardedArguments, paramTypes, definitions))
        {
            return expression;
        }

        folded++;
        return new SemanticExpression.Call(
            forwarder.Method,
            forwarder.Method.Name,
            forwarder.IsStatic ? null : call.Receiver,
            forwardedArguments,
            forwarder.IsStatic ? CallDispatch.Direct : call.Dispatch,
            call.Type,
            call.Evidence,
            call.ParameterTypes.IsDefault || call.ParameterTypes.Length != call.Arguments.Length
                ? default
                : MergeForwardedParameterTypes(forwarder.Sources, SourceType, declaredParameters),
            call.StructureReturn);
    }

    private static ImmutableArray<TypeConstraint> MergeForwardedParameterTypes(
        ImmutableArray<int> sources,
        Func<int, TypeConstraint> sourceType,
        ImmutableArray<TypeConstraint>? declaredParameters)
    {
        var hasDeclared = declaredParameters is { IsDefaultOrEmpty: false } resolved && resolved.Length == sources.Length;
        var builder = ImmutableArray.CreateBuilder<TypeConstraint>(sources.Length);
        for (var i = 0; i < sources.Length; i++)
        {
            var src = sourceType(sources[i]);
            if (hasDeclared && !SameTypeShape(src, declaredParameters!.Value[i]))
            {
                builder.Add(declaredParameters.Value[i]);
            }
            else
            {
                builder.Add(src);
            }
        }

        return builder.MoveToImmutable();
    }

    private static bool SameTypeShape(TypeConstraint left, TypeConstraint right) =>
        (left, right) switch
        {
            (TypeConstraint.ManagedReference a, TypeConstraint.ManagedReference b) => a.Type.Equals(b.Type),
            (TypeConstraint.ManagedValue a, TypeConstraint.ManagedValue b) => a.Type.Equals(b.Type),
            (TypeConstraint.ManagedByRef a, TypeConstraint.ManagedByRef b) => a.Type.Equals(b.Type),
            (TypeConstraint.Integer a, TypeConstraint.Integer b) => a.Width == b.Width && a.Signedness == b.Signedness,
            (TypeConstraint.Float a, TypeConstraint.Float b) => a.Width == b.Width,
            (TypeConstraint.Enum a, TypeConstraint.Enum b) => a.Type.Equals(b.Type),
            _ => left.GetType() == right.GetType()
        };

    private static bool AreArgumentsCompatible(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> parameterTypes,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        for (var i = 0; i < arguments.Length; i++)
        {
            var actual = arguments[i];
            var declared = parameterTypes[i];
            var resolved = SemanticDefinitions.Deref(actual, definitions);
            var isBoxed = resolved is SemanticExpression.RuntimeIntrinsic intrinsic
                && (intrinsic.Operation == RuntimeOperation.Box
                    || intrinsic.Name is "box" or "value.box");
            var isString = !isBoxed
                && (resolved is SemanticExpression.Constant { Value: string }
                    || actual.Type is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "String" } }
                    || resolved.Type is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "String" } });
            var isBool = resolved is SemanticExpression.Constant { Value: bool }
                || actual.Type is TypeConstraint.Integer { Width: 1 }
                || resolved.Type is TypeConstraint.Integer { Width: 1 };
            var isFloat = resolved is SemanticExpression.Constant { Value: float or double }
                || actual.Type is TypeConstraint.Float
                || resolved.Type is TypeConstraint.Float;
            var isNonZeroInt = resolved is SemanticExpression.Constant { Value: sbyte or byte or short or ushort or int or uint or long or ulong }
                && !(SemanticConstants.TryInt64(resolved, out var v) && v == 0);

            if (declared is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "String" } }
                && (isBoxed || isBool || isFloat || isNonZeroInt))
            {
                return false;
            }

            if (declared is TypeConstraint.Float { Width: var declaredFloatWidth })
            {
                var isDouble = resolved is SemanticExpression.Constant { Value: double }
                    || actual.Type is TypeConstraint.Float { Width: 64 }
                    || resolved.Type is TypeConstraint.Float { Width: 64 };
                if (isBoxed || isString || isBool || (declaredFloatWidth == 32 && isDouble))
                {
                    return false;
                }
            }

            if (declared is TypeConstraint.Integer { Width: 1 } && (isBoxed || isString || isFloat))
            {
                return false;
            }

            if (declared is TypeConstraint.Integer { Width: > 1 }
                && (isBoxed || isString || isFloat || resolved is SemanticExpression.Constant { Value: bool }))
            {
                return false;
            }
        }

        return true;
    }
}
