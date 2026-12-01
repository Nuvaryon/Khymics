using System.Collections.Immutable;

namespace Khymics.Decompiler.Model;

/// <summary>
/// 泛型类型形参的作用域所有者（ECMA-335 II.9.1 / II.22.20）。
/// 用显式作用域与槽位替代裸字符串 <c>TypeKey("", "", "T")</c>，避免外层类型 <c>Outer&lt;T&gt;</c>、
/// 宿主方法 <c>M&lt;T&gt;</c> 与被调方法 <c>Callee&lt;T&gt;</c> 的同名形参碰撞或错绑约束。
/// </summary>
public enum GenericParameterOwnerKind : byte
{
    Unknown = 0,
    EnclosingType = 1,
    EnclosingMethod = 2,
    CalleeMethod = 3
}

/// <summary>
/// ECMA-335 II.23.1.7 <c>GenericParamAttributes</c> 标志位（Unity 2020–6000 统一）。
/// </summary>
[Flags]
public enum GenericParameterConstraintFlags : ushort
{
    None = 0x0000,
    Covariant = 0x0001,
    Contravariant = 0x0002,
    VarianceMask = 0x0003,
    ReferenceTypeConstraint = 0x0004,
    NotNullableValueTypeConstraint = 0x0008,
    DefaultConstructorConstraint = 0x0010,
    SpecialConstraintMask = 0x001C
}

/// <summary>
/// 带完整词法作用域、槽位下标、ECMA-335 特殊约束标志与基类/接口约束列表的规范泛型形参。
/// </summary>
public readonly record struct ScopedGenericParameter(
    GenericParameterOwnerKind OwnerKind,
    int Position,
    string Name,
    int? GlobalParameterIndex = null,
    TypeKey? OwnerType = null,
    MethodKey? OwnerMethod = null,
    GenericParameterConstraintFlags Flags = GenericParameterConstraintFlags.None,
    ImmutableArray<TypeKey> TypeConstraints = default)
{
    public ImmutableArray<TypeKey> Constraints =>
        TypeConstraints.IsDefault ? [] : TypeConstraints;

    public bool IsCovariant => (Flags & GenericParameterConstraintFlags.Covariant) != 0;

    public bool IsContravariant => (Flags & GenericParameterConstraintFlags.Contravariant) != 0;

    public bool HasReferenceTypeConstraint =>
        (Flags & GenericParameterConstraintFlags.ReferenceTypeConstraint) != 0;

    public bool HasValueTypeConstraint =>
        (Flags & GenericParameterConstraintFlags.NotNullableValueTypeConstraint) != 0;

    public bool HasDefaultConstructorConstraint =>
        (Flags & GenericParameterConstraintFlags.DefaultConstructorConstraint) != 0;

    /// <summary>
    /// 判断两个作用域泛型形参是否指向同一声明容器的同一位置（严格区分外层类型形参与方法形参）。
    /// </summary>
    public bool SameDefinition(ScopedGenericParameter other)
    {
        if (GlobalParameterIndex is { } leftGlobal && other.GlobalParameterIndex is { } rightGlobal)
        {
            return leftGlobal == rightGlobal;
        }

        if (OwnerKind != other.OwnerKind || Position != other.Position)
        {
            return false;
        }

        return OwnerKind switch
        {
            GenericParameterOwnerKind.EnclosingType =>
                OwnerType is { } lt && other.OwnerType is { } rt && TypeKey.SameDefinition(lt, rt),
            GenericParameterOwnerKind.EnclosingMethod or GenericParameterOwnerKind.CalleeMethod =>
                OwnerMethod is { } lm && other.OwnerMethod is { } rm && lm.Equals(rm),
            _ => string.Equals(Name, other.Name, StringComparison.Ordinal)
        };
    }

    public TypeKey ToBareTypeKey() => new(string.Empty, string.Empty, Name);
}
