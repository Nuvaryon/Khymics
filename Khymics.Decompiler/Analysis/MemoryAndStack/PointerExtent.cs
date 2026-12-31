namespace Khymics.Decompiler.Analysis;

/// <summary>
/// 被调方经某个传参寄存器收到的指针 p 碰到 [p, p + <see cref="Bytes"/>)（按它自己的机器码，见 <c>Pipeline.ElfPointerExtent</c>）；
/// <see cref="InX0"/> / <see cref="InX1"/>：<c>ret</c> 时那颗返回寄存器里可能还是 p + 这个位移（调用方用了那颗结果就得另算）。
/// </summary>
public readonly record struct PointerExtent(long Bytes, long? InX0 = null, long? InX1 = null)
{
    public bool MayReturn => InX0 is not null || InX1 is not null;
}
