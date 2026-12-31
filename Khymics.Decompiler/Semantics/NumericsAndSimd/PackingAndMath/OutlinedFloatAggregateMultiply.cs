using Khymics.Decompiler.Binary;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 认出 clang / il2cpp 描出去的 16×float / 64 字节矩阵乘法叶子。
///
/// AAPCS64：<c>x0</c> 是左矩阵地址，<c>x1</c> 是右矩阵地址，<c>x8</c> 是 sret 结果。
/// 叶子只做 SIMD <c>ldp</c> / <c>fmul</c>（或 <c>fmla</c>）/ <c>fadd</c> / <c>stp</c>，没有
/// <c>bl</c>，也没有进 script.json——<c>Matrix4x4.operator *</c> 经常被描成这种无名函数。
/// 只认体形状和 ABI，不绑类型名、游戏或 Unity 版本。
/// </summary>
public static class OutlinedFloatAggregateMultiply
{
    public const int AggregateBytes = 64;

    private const uint Ret = 0xD65F03C0;
    private const int MaximumInstructions = 64;

    public static bool TryMatch(IBinaryImage image, ulong entry, ulong? end = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        if (image.Architecture != BinaryArchitecture.AArch64)
        {
            return false;
        }

        if (!image.TryReadUInt32(entry, out var first) || !IsSimdPairTransfer(first))
        {
            return false;
        }

        var limit = end is { } bound && bound > entry
            ? Math.Min(MaximumInstructions, (int)((bound - entry) / 4))
            : MaximumInstructions;
        var loadX0 = new Coverage();
        var loadX1 = new Coverage();
        var storeX8 = new Coverage();
        var multiplies = 0;
        var adds = 0;
        var sawReturn = false;
        for (var index = 0; index < limit; index++)
        {
            var address = entry + (ulong)(index * 4);
            if (!image.TryReadUInt32(address, out var word))
            {
                return false;
            }

            if (word == Ret)
            {
                sawReturn = true;
                break;
            }

            if (IsControlTransfer(word))
            {
                return false;
            }

            if (IsSimdPairTransfer(word) && TryPairAccess(word, out var pair))
            {
                if (pair.Load)
                {
                    if (pair.Base == 0)
                    {
                        loadX0.Add(pair.Offset, pair.Width);
                    }
                    else if (pair.Base == 1)
                    {
                        loadX1.Add(pair.Offset, pair.Width);
                    }
                    else
                    {
                        return false;
                    }
                }
                else if (pair.Base == 8)
                {
                    storeX8.Add(pair.Offset, pair.Width);
                }
                else
                {
                    return false;
                }

                continue;
            }

            if (IsVectorMultiply(word))
            {
                multiplies++;
                if (IsFusedMultiplyAdd(word))
                {
                    adds++;
                }

                continue;
            }

            if (IsVectorAdd(word))
            {
                adds++;
                continue;
            }

            if (IsBenign(word))
            {
                continue;
            }

            return false;
        }

        return sawReturn
            && multiplies >= 8
            && adds >= 4
            && loadX0.Covers(AggregateBytes)
            && loadX1.Covers(AggregateBytes)
            && storeX8.Covers(AggregateBytes);
    }

    /// <summary><c>bl</c> / <c>b</c> / 条件跳 / 间接跳：乘法叶子是直线。</summary>
    private static bool IsControlTransfer(uint word)
    {
        var opcode = word >> 26;
        if (opcode is 0b100101 or 0b000101)
        {
            return true;
        }

        var top = word >> 24;
        if (top is 0x54 or 0x34 or 0x35 or 0xB4 or 0xB5)
        {
            return true;
        }

        return (word & 0xFFFFFC1F) is 0xD61F0000 or 0xD63F0000;
    }

    /// <summary>SIMD&amp;FP <c>ldp</c>/<c>stp</c> 无符号位移：bits 29–23 = <c>1011010</c>。</summary>
    private static bool IsSimdPairTransfer(uint word) =>
        ((word >> 23) & 0x7F) == 0x5A && (word >> 30) <= 2;

    private static bool TryPairAccess(uint word, out PairAccess access)
    {
        access = default;
        var opc = word >> 30;
        if (opc > 2)
        {
            return false;
        }

        var scale = 4 << (int)opc;
        access = new PairAccess(
            Base: (int)((word >> 5) & 31),
            Offset: (int)((word >> 15) & 127) * scale,
            Width: scale * 2,
            Load: ((word >> 22) & 1) != 0);
        return true;
    }

    /// <summary>
    /// <c>fmul</c> / <c>fmla</c> 的 4s 向量或按元素形。FMLA 一次就算乘也算加。
    /// </summary>
    private static bool IsVectorMultiply(uint word) =>
        (word & 0xFF20FC00) is 0x4F009000 or 0x4F001000
        || (word & 0xFFE0FC00) is 0x4E209C00 or 0x4E20CC00;

    private static bool IsFusedMultiplyAdd(uint word) =>
        (word & 0xFF20FC00) == 0x4F001000
        || (word & 0xFFE0FC00) == 0x4E20CC00;

    private static bool IsVectorAdd(uint word) =>
        (word & 0xFFE0FC00) is 0x4E20D400 or 0x4EA0D400;

    private static bool IsBenign(uint word) =>
        word is 0xD503201F or 0xD503233F or 0xD50323BF;

    private readonly record struct PairAccess(int Base, int Offset, int Width, bool Load);

    private struct Coverage
    {
        private int _mask;

        public void Add(int offset, int width)
        {
            if (offset < 0 || offset >= AggregateBytes)
            {
                return;
            }

            var span = Math.Min(width, AggregateBytes - offset);
            for (var index = 0; index < span; index += 4)
            {
                _mask |= 1 << ((offset + index) / 4);
            }
        }

        public readonly bool Covers(int bytes) =>
            bytes == AggregateBytes && _mask == unchecked((int)0xFFFF);
    }
}
