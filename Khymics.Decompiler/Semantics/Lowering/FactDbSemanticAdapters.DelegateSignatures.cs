using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 委托 <c>Invoke</c> 的签名按 metadata 里那个方法定义取：委托是 runtime-implemented，但 <c>Invoke</c> 仍是委托类型上的一个
/// 普通方法定义，形参类型、返回类型都在（2020–6000 都如此）。
/// 形参或返回值是类型形参（泛型委托 <c>DOGetter&lt;T&gt;</c> 的 <c>T Invoke()</c>）时按委托实例的类型实参代换：位置取元数据里
/// 形参的 num，不看名字（<c>Action&lt;T1, T2&gt;</c> 的形参就叫 T1、T2，按名字当下标两个都错位），实参是基元时落成标量。
/// 不代换就接不回返回值：<c>DOGetter&lt;Rect&gt;</c> 返回的 Rect 在 s0–s3 上，返回类型不定，后三个分量成了没人定义的寄存器。
/// 实参自己还是形参或共享占位（泛型方法体里的 <c>DOGetter&lt;T&gt;</c>）时 ABI 说不清，整份照旧不给。
/// </summary>
public sealed partial class FactDbSemanticAdapters
{
    /// <summary>
    /// 委托类型上唯一的 <c>Invoke</c> 的形参类型与返回类型（void 时为 null）。类型认不出、<c>Invoke</c> 不唯一、
    /// 形参表不全或有说不清的形参类型时返回 null。
    /// </summary>
    public (ImmutableArray<TypeConstraint> Parameters, TypeConstraint? Return)? MetadataDelegateInvoke(TypeKey delegateType)
    {
        // 带着实参查：打印形的键（名字上没写元数）去掉实参就和同名的非泛型委托（Action / Action`1）成了同一把键。
        if ((MatchUniqueType(delegateType) ?? (delegateType.IsConstructed ? MatchUniqueType(delegateType.Definition) : null)) is not { } definition)
        {
            return null;
        }

        var invokes = _facts.Methods.Values
            .Where(method => method.CanRewrite
                && method.Value.DeclaringTypeIndex == definition.Index
                && method.Value.Name == "Invoke")
            .ToArray();
        if (invokes is not [var invoke])
        {
            return null;
        }

        var arguments = delegateType.Arguments.All(argument => IsConcreteTypeArgument(argument, 0)) ? delegateType.Arguments : [];
        TypeConstraint Close(int typeIndex)
        {
            if (!_facts.TypeModels.TryGetValue(typeIndex, out var model) || !model.CanRewrite)
            {
                return ResolveType(typeIndex, invoke.Evidence);
            }

            if (model.Value.Kind is 0x13 or 0x1E)
            {
                // Invoke 自己不是泛型方法，MVAR 不该出现；VAR 落到实例的第几个实参由 num 定。
                if (model.Value.Kind != 0x13 || TypeParameterPosition(model.Value) is not { } slot || slot >= arguments.Length)
                {
                    return new TypeConstraint.Unknown(invoke.Evidence);
                }

                var closed = ClosedConstraint(arguments[slot], invoke.Evidence);
                return model.Value.ByRef ? WrapByRef(closed, model.Value.Attributes, invoke.Evidence) : closed;
            }

            // 嵌在泛型实例 / 数组里的（`Nullable<T>`、`List<T>`、`T[]`）：ResolveType 把形参按位置写成 T / T1，按同一套位置代换；
            // 代不进去的（位置查不到、写成全局下标的）还带着形参，说不清就不给。
            if (!arguments.IsEmpty && MentionsTypeParameter(model.Value, 0))
            {
                var substituted = SubstituteTypeParameters(ResolveType(typeIndex, invoke.Evidence), arguments);
                return ManagedTypeOf(substituted) is { } key && MentionsTypeParameterKey(key, 0)
                    ? new TypeConstraint.Unknown(invoke.Evidence)
                    : substituted;
            }

            return ResolveType(typeIndex, invoke.Evidence);
        }

        var indices = invoke.Value.ParameterTypeIndices.IsDefault ? [] : invoke.Value.ParameterTypeIndices;
        if (indices.Length != Math.Max(0, invoke.Value.Parameters.Count))
        {
            return null;
        }

        var parameters = indices
            .Select((typeIndex, slot) => RefineParameterByRefDirection(invoke.Value, slot, typeIndex, Close(typeIndex)))
            .ToImmutableArray();
        if (parameters.Any(parameter => parameter is TypeConstraint.Unknown))
        {
            return null;
        }

        var returned = invoke.Value.ReturnTypeIndex is { } returnIndex ? Close(returnIndex) : null;
        if (returned is TypeConstraint.Unknown)
        {
            return null;
        }

        return (parameters, returned is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } } ? null : returned);
    }

    /// <summary>实参是查得到定义的具体类型（数组看元素、泛型实例看各实参）；形参、共享占位、认不出的名字都不算。</summary>
    private bool IsConcreteTypeArgument(TypeKey key, int depth)
    {
        if (depth >= 8 || FullySharedGenericAbi.IsFullySharedGenericType(key))
        {
            return false;
        }

        if (ManagedArrayType.RankOf(key.Name) is var rank and >= 1)
        {
            return IsConcreteTypeArgument(key with { Name = key.Name[..^ManagedArrayType.RankSuffix(rank).Length] }, depth + 1);
        }

        return TypeDefinitionOf(key) is not null && key.Arguments.All(argument => IsConcreteTypeArgument(argument, depth + 1));
    }

    private static bool MentionsTypeParameterKey(TypeKey key, int depth)
    {
        if (depth >= 8)
        {
            return true;
        }

        if (ManagedArrayType.RankOf(key.Name) is var rank and >= 1)
        {
            return MentionsTypeParameterKey(key with { Name = key.Name[..^ManagedArrayType.RankSuffix(rank).Length] }, depth + 1);
        }

        return SharedGenericUseFolding.IsTypeParameter(key) || key.Arguments.Any(argument => MentionsTypeParameterKey(argument, depth + 1));
    }
}
