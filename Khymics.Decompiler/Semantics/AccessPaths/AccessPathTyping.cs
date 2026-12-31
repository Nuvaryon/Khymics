using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 一次访存的种类 / 宽度能不能就是对某个托管槽的整颗读写。对不上的（64 位读压在两个
/// 相邻 32 位字段上、整数读 float 的位、struct 只读一段）不是字段访问，必须拒绝。
/// </summary>
internal static class AccessPathTyping
{
    public static bool Fits(TypeConstraint slot, TypeConstraint access, int pointerSize = 8) => slot switch
    {
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.FunctionPointer => access switch
        {
            TypeConstraint.Unknown => true,
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.FunctionPointer => true,
            TypeConstraint.Integer { Width: var bits } when bits == (pointerSize > 0 ? pointerSize : 8) * 8 => true,
            _ => false
        },
        TypeConstraint.Integer integer => IntegerFits(integer.Width, access),
        TypeConstraint.Enum { Type: var enumKey, Underlying: var underlying } =>
            (access is TypeConstraint.ManagedValue { Type: var accessedVal } && AccessPathFacts.SameType(accessedVal, enumKey))
            || IntegerFits(underlying.Width, access),
        TypeConstraint.Float { Width: var width } => access switch
        {
            TypeConstraint.Unknown => true,
            TypeConstraint.Float { Width: var accessed } => accessed == width,
            _ => false
        },
        TypeConstraint.ManagedValue { Type: var key } =>
            access is TypeConstraint.ManagedValue { Type: var accessed } && AccessPathFacts.SameType(accessed, key)
            || access is TypeConstraint.Enum { Type: var accessedEnum } && AccessPathFacts.SameType(accessedEnum, key),
        _ => false
    };

    /// <summary>
    /// <c>ldrb/ldrh/ldr w</c> 的结果在寄存器里抬到 32 位，字段可以更窄；64 位访问必须正好是
    /// 64 位槽，否则可能是两个相邻字段被一次 <c>ldr x</c> 读出。
    /// </summary>
    private static bool IntegerFits(int width, TypeConstraint access) => access switch
    {
        TypeConstraint.Unknown => true,
        TypeConstraint.Integer { Width: var accessed } when accessed <= 32 => width <= 32,
        TypeConstraint.Integer { Width: var accessed } => accessed == width,
        TypeConstraint.Enum { Underlying.Width: var accessed } when accessed <= 32 => width <= 32,
        TypeConstraint.Enum { Underlying.Width: var accessed } => accessed == width,
        _ => false
    };
}
