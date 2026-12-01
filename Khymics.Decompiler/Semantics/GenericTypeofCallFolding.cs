using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// <c>recv.M(typeof(T), args…) as T</c> → <c>recv.M&lt;T&gt;(args…)</c>。
/// 引擎 / 框架里的泛型便捷重载多半就是这一行（<c>AddComponent&lt;T&gt;() => AddComponent(typeof(T)) as T</c>、
/// <c>Resources.Load&lt;T&gt;(path)</c>、<c>FindObjectOfType&lt;T&gt;()</c>…）；il2cpp 给每个实例化单独出一份体，
/// LTO 把它内联进调用方之后调用点只剩非泛型那份加一次 isinst。这里只按 metadata 事实回推：声明类型上确有一个
/// 同名、一个类型参数、少一个形参、静态性相同的重载，且它其余形参与非泛型那份逐位对得上，才写回泛型调用。
/// 不看方法名、不看程序集，所以对任何按这个惯例写的库都成立。
/// </summary>
public static class GenericTypeofCallFolding
{
    public static (SemanticMethod Method, int Folded) Apply(SemanticMethod method, INamedMethodResolver? resolver)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (resolver is null)
        {
            return (method, 0);
        }

        var definitions = SemanticDefinitions.Collect(method);
        var uses = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                SemanticSubstitution.CountUses(statement, uses);
            }
        }

        var cache = new Dictionary<MethodKey, IReadOnlyList<DispatchMethodInfo>>();

        // 第一遍：找候选。调用结果多半先落在一个局部，`as` 再读它（`x = AddComponent(typeof(T)); r = x as T`）；
        // 该局部的每一次读都得是同一个 `as`，改写成泛型调用后 x 本身就是 T。
        var viaLocal = new Dictionary<int, (SemanticExpression.Call Generic, TypeConstraint Type, int AsUses)>();
        var rejected = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                SemanticExpressionMap.Map(statement, expression =>
                {
                    if (expression is SemanticExpression.Unary
                        {
                            Operator: "as" or "cast",
                            Operand: SemanticExpression.Local local,
                            Type: TypeConstraint.ManagedReference { Type: not null } asType
                        }
                        && !rejected.Contains(local.Id)
                        && definitions.TryGetValue(local.Id, out var definition)
                        && definition is SemanticExpression.Call defined)
                    {
                        if (viaLocal.TryGetValue(local.Id, out var known))
                        {
                            if (TypesAgree(known.Type, asType))
                            {
                                viaLocal[local.Id] = (known.Generic, known.Type, known.AsUses + 1);
                            }
                            else
                            {
                                viaLocal.Remove(local.Id);
                                rejected.Add(local.Id);
                            }
                        }
                        else if (TryFoldCall(defined, asType, method.Method, definitions, resolver, cache, out var generic))
                        {
                            viaLocal[local.Id] = (generic, asType, 1);
                        }
                        else
                        {
                            rejected.Add(local.Id);
                        }
                    }

                    return expression;
                });
            }
        }

        foreach (var (id, candidate) in viaLocal.ToArray())
        {
            if (candidate.AsUses != uses.GetValueOrDefault(id))
            {
                viaLocal.Remove(id);
            }
        }

        // 第二遍：改写。直接 `M(typeof(T)) as T` 就地换；经局部的把定义换成泛型调用、局部定成 T、`as` 去掉。
        var folded = 0;
        var rebuilt = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters);
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: SemanticExpression.Call } assign
                    && viaLocal.TryGetValue(assigned.Id, out var chosen))
                {
                    folded++;
                    statements.Add(assign with
                    {
                        Target = assigned with { Type = chosen.Type },
                        Value = chosen.Generic
                    });
                    continue;
                }

                statements.Add(SemanticExpressionMap.Map(statement, expression =>
                {
                    switch (expression)
                    {
                        case SemanticExpression.Unary { Operand: SemanticExpression.Local operand } unary
                            when viaLocal.TryGetValue(operand.Id, out var through) && unary.Operator is "as" or "cast":
                            return operand with { Type = through.Type };
                        case SemanticExpression.Local local when viaLocal.TryGetValue(local.Id, out var retyped):
                            return local with { Type = retyped.Type };
                        case SemanticExpression.Unary
                        {
                            Operator: "as" or "cast",
                            Operand: SemanticExpression.Call call,
                            Type: TypeConstraint.ManagedReference { Type: not null } asType
                        } when TryFoldCall(call, asType, method.Method, definitions, resolver, cache, out var generic):
                            folded++;
                            return generic;
                        default:
                            return expression;
                    }
                }));
            }

            rebuilt.AddBlock(new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors));
        }

        if (folded == 0)
        {
            return (method, 0);
        }

        rebuilt.EntryBlockId = method.EntryBlockId;
        foreach (var diagnostic in method.Diagnostics.Items)
        {
            rebuilt.Diagnostics.Add(diagnostic);
        }

        return (rebuilt, folded);
    }

    private static bool TypesAgree(TypeConstraint left, TypeConstraint right) =>
        KeyOf(left) is { } l && KeyOf(right) is { } r && SameType(l, r);

    private static bool TryFoldCall(
        SemanticExpression.Call call,
        TypeConstraint.ManagedReference asType,
        MethodKey current,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        INamedMethodResolver resolver,
        Dictionary<MethodKey, IReadOnlyList<DispatchMethodInfo>> cache,
        out SemanticExpression.Call generic)
    {
        generic = call;
        if (call.Method is not { } key
            || asType.Type is not { } target
            || key.GenericArity != 0
            || key.IsConstructed
            || call.Dispatch is CallDispatch.LocalFunction
            || call.StructureReturn is not null)
        {
            return false;
        }

        // 实参里恰好一个 typeof(T)（可能先落在局部里），且 T 就是 as 的目标。
        var typeArgument = -1;
        for (var index = 0; index < call.Arguments.Length; index++)
        {
            if (!TryTypeof(call.Arguments[index], definitions, out var argumentType))
            {
                continue;
            }

            if (typeArgument >= 0 || !SameType(argumentType, target))
            {
                return false;
            }

            typeArgument = index;
        }

        if (typeArgument < 0)
        {
            return false;
        }

        if (!cache.TryGetValue(key, out var overloads))
        {
            var declaring = key.DeclaringType;
            var fullName = string.IsNullOrEmpty(declaring.Namespace) ? declaring.Name : $"{declaring.Namespace}.{declaring.Name}";
            overloads = resolver.ResolveNamedMethods($"metadata.method:{declaring.Assembly}:{fullName}::{key.Name}");
            cache[key] = overloads;
        }

        DispatchMethodInfo? candidate = null;
        foreach (var overload in overloads)
        {
            if (overload.Method.GenericArity != 1
                || overload.ParameterCount != call.Arguments.Length - 1
                || overload.IsStatic is { } isStatic && isStatic != (call.Receiver is null)
                || !ParametersLineUp(call, typeArgument, overload))
            {
                continue;
            }

            if (candidate is not null)
            {
                Trace(key, target, overloads, "多个候选");
                return false;
            }

            candidate = overload;
        }

        if (candidate is null)
        {
            Trace(key, target, overloads, "没有候选");
            return false;
        }

        // 正在反编译的就是这个泛型便捷包装：再写成 M<T>() 是对自身递归。
        // 只挡当前方法；调用方内联进来的同一形状照常收。
        if (IsCurrentMethod(current, candidate.Method))
        {
            Trace(key, target, overloads, "当前方法自身");
            return false;
        }

        var remaining = ImmutableArray.CreateBuilder<SemanticExpression>(call.Arguments.Length - 1);
        var parameterTypes = call.ParameterTypes.IsDefaultOrEmpty || call.ParameterTypes.Length != call.Arguments.Length
            ? null
            : ImmutableArray.CreateBuilder<TypeConstraint>(call.Arguments.Length - 1);
        for (var index = 0; index < call.Arguments.Length; index++)
        {
            if (index == typeArgument)
            {
                continue;
            }

            remaining.Add(call.Arguments[index]);
            parameterTypes?.Add(call.ParameterTypes[index]);
        }

        generic = call with
        {
            Method = candidate.Method with { GenericArguments = [target] },
            Arguments = remaining.MoveToImmutable(),
            ParameterTypes = parameterTypes?.MoveToImmutable() ?? default,
            Type = asType
        };
        return true;
    }

    private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_GENERIC_TYPEOF") == "1";

    private static void Trace(MethodKey key, TypeKey target, IReadOnlyList<DispatchMethodInfo> overloads, string reason)
    {
        if (!s_trace)
        {
            return;
        }

        var listed = string.Join(
            "; ",
            overloads.Select(overload =>
                $"{overload.Name}`{overload.Method.GenericArity}({overload.ParameterCount}) static={overload.IsStatic}"));
        Console.Error.WriteLine($"[generic-typeof] {key} typeof({target.Namespace}.{target.Name}): {reason}; 重载: [{listed}]");
    }

    /// <summary>
    /// 非泛型那份去掉 typeof 位之后，其余形参与泛型重载逐位同型；泛型形参（没有程序集的占位 <c>T</c>）接受任何实参。
    /// 两边都缺形参类型时按个数放行——个数与静态性已经对上。
    /// </summary>
    private static bool ParametersLineUp(SemanticExpression.Call call, int typeArgument, DispatchMethodInfo overload)
    {
        if (overload.ParameterTypes.IsDefaultOrEmpty
            || call.ParameterTypes.IsDefaultOrEmpty
            || call.ParameterTypes.Length != call.Arguments.Length)
        {
            return true;
        }

        var position = 0;
        for (var index = 0; index < call.ParameterTypes.Length; index++)
        {
            if (index == typeArgument)
            {
                continue;
            }

            var declared = overload.ParameterTypes[position++];
            if (IsGenericParameter(declared))
            {
                continue;
            }

            if (!SameConstraint(declared, call.ParameterTypes[index]))
            {
                return false;
            }
        }

        return true;
    }

    private static bool IsGenericParameter(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { } key } && string.IsNullOrEmpty(key.Assembly)
        || type is TypeConstraint.ManagedValue { Type: { } valueKey } && string.IsNullOrEmpty(valueKey.Assembly);

    private static bool SameConstraint(TypeConstraint left, TypeConstraint right)
    {
        var leftKey = KeyOf(left);
        var rightKey = KeyOf(right);
        if (leftKey is { } l && rightKey is { } r)
        {
            return SameType(l, r);
        }

        return leftKey is null && rightKey is null && left.GetType() == right.GetType();
    }

    private static TypeKey? KeyOf(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference { Type: { } key } => key,
        TypeConstraint.ManagedValue { Type: { } key } => key,
        _ => null
    };

    private static bool TryTypeof(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out TypeKey type)
    {
        type = default;
        if (expression is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var definition))
        {
            expression = definition;
        }

        if (expression is SemanticExpression.Unary unary)
        {
            expression = unary.Operand;
            if (expression is SemanticExpression.Local inner
                && definitions.TryGetValue(inner.Id, out var innerDefined))
            {
                expression = innerDefined;
            }
        }

        // usage 槽读出来的 typeof 常包着一层 `metadata.type:T(metadata.type:T(slot…))`，实参不为空也照认。
        if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic
            || !FactDbVirtualDispatchResolver.TryParseTypeUsageName(intrinsic.Name, out var assembly, out var fullName)
            || FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName) is not { } key)
        {
            return false;
        }

        type = key;
        return true;
    }

    /// <summary>字面量与签名两边的程序集名可能一个带 .dll 一个不带、或一边为空：只比命名空间 + 名字。</summary>
    private static bool SameType(TypeKey left, TypeKey right) =>
        string.Equals(left.Namespace, right.Namespace, StringComparison.Ordinal)
        && string.Equals(left.Name, right.Name, StringComparison.Ordinal);

    /// <summary>
    /// 当前方法就是候选泛型重载：token 对得上，或同类型同名且当前已是泛型/膨胀。
    /// 膨胀实例的 Name 有时写成 <c>M&lt;T&gt;</c>，GenericArity 仍是 0。
    /// </summary>
    private static bool IsCurrentMethod(MethodKey current, MethodKey candidate)
    {
        if (!TypeKey.SameDefinition(current.DeclaringType, candidate.DeclaringType))
        {
            return false;
        }

        if (current.Token is { } left && candidate.Token is { } right)
        {
            return left == right;
        }

        return NamesMatch(current, candidate)
            && (current.GenericArity == candidate.GenericArity
                || current.IsConstructed
                || current.GenericArity == 1);
    }

    private static bool NamesMatch(MethodKey current, MethodKey candidate)
    {
        if (string.Equals(current.Name, candidate.Name, StringComparison.Ordinal))
        {
            return true;
        }

        return current.Name.StartsWith(candidate.Name + "<", StringComparison.Ordinal)
            || candidate.Name.StartsWith(current.Name + "<", StringComparison.Ordinal);
    }
}
