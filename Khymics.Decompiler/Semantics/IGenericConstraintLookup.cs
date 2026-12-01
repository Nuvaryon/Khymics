using System.Collections.Immutable;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 统一的作用域泛型形参解析与 ECMA-334/335 泛型约束验证接口。
/// 由元数据适配器实现，供双向类型求解器、调用实例化校验与 HIR 合法化器共同消费，
/// 彻底杜绝非法泛型实参（如 <c>Nullable&lt;object&gt;</c>、违反 <c>where T : struct/class/new()/IBase</c>）。
/// </summary>
public interface IGenericConstraintLookup
{
    /// <summary>在给定方法/类型作用域内解析裸类型形参键，返回带所有者与约束的作用域形参。</summary>
    ScopedGenericParameter? ResolveScopedParameter(TypeKey parameter, MethodKey? scope = null);

    /// <summary>返回泛型类型定义（含外层继承的类型形参）按位置排好的全部作用域形参。</summary>
    ImmutableArray<ScopedGenericParameter> TypeParametersOf(TypeKey genericType);

    /// <summary>返回泛型方法定义按位置排好的全部方法级作用域形参。</summary>
    ImmutableArray<ScopedGenericParameter> MethodParametersOf(MethodKey method);

    /// <summary>校验候选类型实参是否满足单个作用域泛型形参的约束（struct / class / new() / 基类 / 接口）。</summary>
    bool SatisfiesConstraint(ScopedGenericParameter parameter, TypeKey candidateArgument, TypeKey? context = null);

    /// <summary>校验一组类型实参是否满足泛型类型定义的全部约束。</summary>
    bool SatisfiesTypeArguments(TypeKey genericType, ImmutableArray<TypeKey> arguments, TypeKey? context = null);

    /// <summary>校验一组类型实参是否满足泛型方法定义的全部约束。</summary>
    bool SatisfiesMethodTypeArguments(MethodKey method, ImmutableArray<TypeKey> arguments, TypeKey? context = null);
}
