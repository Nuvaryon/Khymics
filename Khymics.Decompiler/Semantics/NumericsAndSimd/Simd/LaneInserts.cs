using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 按 lane 拼出来的向量值（<c>insert.compound_part(底座, k, x)</c> 一层套一层）上按字节位置取一段。
/// 插入的下标 k 以那次插入自己的 lane 宽为单位（ARM ARM：<c>INS Vd.Ts[i], …</c> 的 i 数的是 Ts 宽的元素——
/// <c>mov v4.d[1], v0.d[0]</c> 写的是字节 8..16，<c>mov v4.s[1], v1.s[0]</c> 写的是字节 4..8），降层把这个宽度记在插入上。
/// 按「第几个 4 字节格」来问的趟（宽写按字段切、HFA 打包）拿自己的格号直接去比 k，8 字节的插入就错位：
/// Cinemachine <c>CameraState.Default</c> 把 <c>(zero.y, zero.z | identity.x, identity.y)</c> 拼进 q4 再一次写 16 字节，
/// 第 1 格（zero.z）读成了 d 插入的那一格（identity.x），第 2、3 格解不出。这里一律换算成字节区间。
/// </summary>
internal static class LaneInserts
{
    public const string Write = "insert.compound_part";

    public const string Read = "load.compound_part";

    /// <summary>
    /// 一次插入的 lane 字节宽：降层按目的寄存器的元素记在插入上；没记时按插入值的宽度，但从别的寄存器取出来的 lane
    /// （<c>load.compound_part</c>）类型照抄那颗寄存器整体，不可信。不知道为 0。
    /// </summary>
    public static int UnitBytes(SemanticExpression.RuntimeIntrinsic insert, int pointerSize = 8) =>
        insert.AccessWidth > 0
            ? insert.AccessWidth
            : insert.Arguments is [_, _, SemanticExpression.RuntimeIntrinsic { Name: Read, AccessWidth: 0 }]
                ? 0
                : insert.Arguments is [_, _, var value] ? ValueBytes(value, pointerSize) : 0;

    /// <summary>值的字节宽：访存带宽度时按它，否则按标量类型。不知道为 0。</summary>
    public static int ValueBytes(SemanticExpression value, int pointerSize = 8) => value switch
    {
        SemanticExpression.RuntimeIntrinsic { AccessWidth: > 0 and var bytes } => bytes,
        _ => value.Type switch
        {
            TypeConstraint.Float { Width: var bits } => bits / 8,
            TypeConstraint.Integer { Width: var bits and (32 or 64) } => bits / 8,
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => pointerSize,
            _ => 0
        }
    };

    /// <summary>
    /// 一次按 lane 取值（<c>load.compound_part(v, k)</c>）的 lane 字节宽：降层记在读上的按它（<c>mov v6.d[1], v3.d[1]</c> 取的是 8 字节一格），
    /// 没记的一律按 4 字节一格数（降层的口径；类型常照抄源寄存器整体，不能拿来量）。
    /// </summary>
    public static int ReadUnitBytes(SemanticExpression.RuntimeIntrinsic read) =>
        read.AccessWidth > 0 ? read.AccessWidth : InstanceOffsetFields.Float32Stride;

    public enum Reach
    {
        /// <summary>这串插入没碰这一段：值在底座里。</summary>
        Untouched,

        /// <summary>这一段正好是一次插入的值，或它里面对齐的一截。</summary>
        Piece,

        /// <summary>被插入盖住了一部分，或对不齐：说不出是哪颗值。</summary>
        Mixed
    }

    /// <summary>
    /// 插入链 <paramref name="chain"/> 上字节 <c>[offset, offset + width)</c> 的值。只看 <paramref name="chain"/> 本身这一串嵌套的插入，
    /// 不顺着局部往下追。单位不明的插入按提问的宽度当单位（与旧口径一致）。
    /// </summary>
    public static Reach At(SemanticExpression chain, int offset, int width, EvidenceSet evidence, out SemanticExpression? piece)
    {
        piece = null;
        var current = chain;
        for (var depth = 0; depth < 16; depth++)
        {
            if (current is not SemanticExpression.RuntimeIntrinsic { Name: Write, Arguments: [var host, var index, var inserted] } insert
                || !SemanticConstants.TryInt64(index, out var lane)
                || lane < 0)
            {
                return Reach.Untouched;
            }

            var unit = UnitBytes(insert) is > 0 and var known ? known : width;
            var start = lane * unit;
            if (start + unit <= offset || offset + width <= start)
            {
                current = host;
                continue;
            }

            if (start == offset && unit == width)
            {
                piece = inserted;
                return Reach.Piece;
            }

            if (start <= offset && offset + width <= start + unit && (offset - start) % width == 0)
            {
                piece = Part(inserted, unit, (offset - start) / width, width, evidence);
                return Reach.Piece;
            }

            return Reach.Mixed;
        }

        return Reach.Mixed;
    }

    /// <summary>
    /// 一颗 <paramref name="unit"/> 字节的值里第 <paramref name="part"/> 段 <paramref name="width"/> 字节。那颗值本身是从别的寄存器按
    /// <paramref name="unit"/> 字节一格取的第 k 格（<c>mov v6.d[1], v3.d[1]</c>）时，直接写成那颗寄存器按 <paramref name="width"/> 字节数的格：
    /// 套着写的话，只按一种宽度数下标的趟会把里面那层的格号读错。
    /// </summary>
    public static SemanticExpression Part(SemanticExpression whole, int unit, long part, int width, EvidenceSet evidence)
    {
        if (whole is SemanticExpression.RuntimeIntrinsic { Name: Read, AccessWidth: var element, Arguments: [var source, var selected] }
            && element == unit
            && SemanticConstants.TryInt64(selected, out var wide)
            && wide >= 0)
        {
            (whole, part) = (source, wide * (unit / width) + part);
        }

        TypeConstraint type = width is 4 or 8
            ? new TypeConstraint.Float(width * 8, evidence)
            : new TypeConstraint.Integer(width * 8, Signedness.Unknown, evidence);
        return new SemanticExpression.RuntimeIntrinsic(
            Read,
            [whole, new SemanticExpression.Constant(part, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence)],
            type,
            evidence)
        {
            AccessWidth = width
        };
    }
}
