using System.Globalization;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Analysis.Origins;

/// <summary>调用之后一颗寄存器在返回值里的角色。</summary>
public enum ResultRoleKind
{
    /// <summary>说不清：返回类型没解出，或值类型的布局事实不足。</summary>
    Unknown,

    /// <summary>这颗寄存器确定不承载返回值：返回类型不占它（void、标量不占 x1、任何返回值都不占 x2–x17 / v4 以上）。调用之后它里面没有可读的值。</summary>
    None,

    /// <summary>返回值整颗在这颗寄存器里（标量、引用、不超过 8 字节的聚合在 x0；float / double 在 v0）。</summary>
    Whole,

    /// <summary>HFA 的第 <see cref="ResultRole.Index"/> 个元素（在 v<sub>Index</sub>），元素 <see cref="ResultRole.Width"/> 位。</summary>
    Element,

    /// <summary>9–16 字节非 HFA 聚合的第 <see cref="ResultRole.Index"/> 个 8 字节（x0 / x1）。</summary>
    Word
}

public readonly record struct ResultRole(ResultRoleKind Kind, int Index = 0, int Width = 0)
{
    public static ResultRole Unknown => default;

    public static ResultRole None => new(ResultRoleKind.None);

    /// <summary>承载返回值的一部分（整颗 / 元素 / 第几格）。</summary>
    public bool Carries => Kind is ResultRoleKind.Whole or ResultRoleKind.Element or ResultRoleKind.Word;
}

/// <summary>
/// AAPCS64 的返回规则（§6.9：结果的放法与同类型首个实参相同；HFA 每个元素一颗 v 寄存器，不超过 16 字节的其余聚合在 x0、x1，
/// 更大的经 x8 间接返回）。只是 ABI 的表：给返回类型和寄存器，答这颗寄存器装的是返回值的哪一部分。
/// 值类型的布局由 <see cref="IAbiLayoutClassifier.TryClassifyValueTypeReturn"/> 验收，事实不足时是 <see cref="ResultRoleKind.Unknown"/>，不猜；
/// 「确定不承载」（<see cref="ResultRoleKind.None"/>）只在 ABI 说得死的时候给：结果只可能在 x0、x1、v0–v3 里，其余寄存器对任何返回类型都不承载。
/// </summary>
public static class CallResultRoles
{
    public static ResultRole Of(TypeConstraint? returnType, string register, IAbiLayoutClassifier? abi)
    {
        if (Register(register) is not var (vector, number))
        {
            return ResultRole.Unknown;
        }

        // 结果寄存器只有 x0、x1（通用）和 v0–v3（FP / SIMD）：别的寄存器不管返回什么都不承载。
        if (number > (vector ? 3 : 1))
        {
            return ResultRole.None;
        }

        switch (returnType)
        {
            case TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } }:
                return ResultRole.None;
            case TypeConstraint.Float { Width: var width }:
                return vector && number == 0 ? new ResultRole(ResultRoleKind.Whole, 0, width) : ResultRole.None;
            case TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer:
                return !vector && number == 0 ? new ResultRole(ResultRoleKind.Whole) : ResultRole.None;
            case TypeConstraint.ManagedValue managed when abi?.TryClassifyValueTypeReturn(managed) is { } layout:
                if (layout.IsHomogeneousFloatingAggregate)
                {
                    return vector && number < layout.HomogeneousElementCount
                        ? new ResultRole(ResultRoleKind.Element, number, layout.HomogeneousElementKind == Aapcs64TypeKind.Float64 ? 64 : 32)
                        : ResultRole.None;
                }

                if (vector)
                {
                    return layout.Kind is Aapcs64TypeKind.Float32 or Aapcs64TypeKind.Float64 && number == 0
                        ? new ResultRole(ResultRoleKind.Whole, 0, layout.Kind == Aapcs64TypeKind.Float64 ? 64 : 32)
                        : ResultRole.None;
                }

                if (ValueTypeAbiLayout.IsTwoRegisterAggregate(layout))
                {
                    return number <= 1 ? new ResultRole(ResultRoleKind.Word, number, 64) : ResultRole.None;
                }

                return number == 0 && layout.Size <= 8 && layout.Kind is not (Aapcs64TypeKind.Void or Aapcs64TypeKind.Float32 or Aapcs64TypeKind.Float64 or Aapcs64TypeKind.Vector128)
                    ? new ResultRole(ResultRoleKind.Whole)
                    : ResultRole.None;
            case TypeConstraint.ManagedValue:
                return ResultRole.Unknown;
            default:
                return ResultRole.Unknown;
        }
    }

    /// <summary>寄存器名 → (是不是 FP / SIMD 寄存器, 号)：<c>x0</c> / <c>w0</c> 是通用寄存器，<c>v0</c> / <c>q0</c> / <c>d0</c> / <c>s0</c> 是 FP。</summary>
    public static (bool Vector, int Number)? Register(string register)
    {
        if (register.Length < 2
            || !int.TryParse(register.AsSpan(1), NumberStyles.None, CultureInfo.InvariantCulture, out var number))
        {
            return null;
        }

        return register[0] switch
        {
            'x' or 'w' => (false, number),
            'v' or 'q' or 'd' or 's' => (true, number),
            _ => null
        };
    }
}
