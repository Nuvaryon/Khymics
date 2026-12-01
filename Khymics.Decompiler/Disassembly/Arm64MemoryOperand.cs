namespace Khymics.Decompiler.Disassembly;

/// <summary>按指令字直接认读写的立即数位移，用在不值得完整解码的快速扫描上。范围宁大勿小。</summary>
internal static class Arm64MemoryOperand
{
    /// <summary>
    /// 基址挪过之后（<c>add x8, x0, #位移</c>、<c>str x1, [x19, #0x88]!</c>）还有相对它的读写，算它后面这么大一段。
    /// </summary>
    private const int AddressedSpan = 256;

    /// <summary>这条指令按「基址 + 立即数」读写或取址的字节范围。不是这种指令返回 <see langword="false"/>。</summary>
    public static bool TryRange(uint word, out long start, out int width)
    {
        (start, width) = (0, 0);
        var simd = (word >> 26) & 1;
        if ((word & 0x3B000000) == 0x39000000)
        {
            // LDR / STR（无符号立即数）
            var scale = Scale(word, simd);
            start = (long)((word >> 10) & 0xFFF) << scale;
            width = 1 << scale;
            return true;
        }

        if ((word & 0x3B200000) == 0x38000000)
        {
            // LDUR / STUR 与前后变址
            start = (int)((word >> 12) & 0x1FF) << 23 >> 23;
            width = (word >> 10 & 1) == 1 && !OnStack(word) ? AddressedSpan : 1 << Scale(word, simd);
            return true;
        }

        if ((word & 0x3A000000) == 0x28000000)
        {
            // LDP / STP
            var opc = (int)(word >> 30);
            var scale = simd == 1 ? 2 + opc : opc == 2 ? 3 : 2;
            start = (long)((int)((word >> 15) & 0x7F) << 25 >> 25) << scale;
            width = (word >> 23 & 3) != 2 && !OnStack(word) ? AddressedSpan : 2 << scale;
            return true;
        }

        if ((word & 0xFF800000) == 0x91000000)
        {
            // ADD Xd, Xn, #imm
            start = (long)((word >> 10) & 0xFFF) << ((word >> 22 & 1) == 1 ? 12 : 0);
            width = AddressedSpan;
            return true;
        }

        return false;
    }

    private static bool OnStack(uint word) => (word >> 5 & 0x1F) == 31;

    private static int Scale(uint word, uint simd)
    {
        var size = (int)(word >> 30);
        return simd == 1 && (word >> 23 & 1) == 1 ? 4 : size;
    }
}
