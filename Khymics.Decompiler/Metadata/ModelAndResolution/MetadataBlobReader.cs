namespace Khymics.Decompiler.Metadata;

/// <summary>
/// 默认值数据段的读法，对齐 il2cpp <c>utils/MemoryRead.cpp</c> 与
/// <c>vm-utils/BlobReader.cpp</c>。
///
/// v29 起 I4／U4／字符串长度不再是定宽 4 字节，而是压缩整数：小值 1 字节，
/// 有符号数再做一次 zigzag。按 I4 硬切 4 字节会把 <c>Grab = 15</c> 读成几亿的垃圾。
/// </summary>
public static class MetadataBlobReader
{
    /// <summary>
    /// 压缩无符号整数。1／2／4／5 字节，外加 <c>0xFE</c>／<c>0xFF</c> 两个特殊值。
    /// </summary>
    public static bool TryReadCompressedUInt32(
        ReadOnlySpan<byte> span,
        out uint value,
        out int consumed)
    {
        value = 0;
        consumed = 0;
        if (span.IsEmpty)
        {
            return false;
        }

        var first = span[0];
        if ((first & 0x80) == 0)
        {
            value = first;
            consumed = 1;
            return true;
        }

        if ((first & 0xC0) == 0x80)
        {
            if (span.Length < 2)
            {
                return false;
            }

            value = (uint)((first & ~0x80) << 8) | span[1];
            consumed = 2;
            return true;
        }

        if ((first & 0xE0) == 0xC0)
        {
            if (span.Length < 4)
            {
                return false;
            }

            value = (uint)((first & ~0xC0) << 24)
                | ((uint)span[1] << 16)
                | ((uint)span[2] << 8)
                | span[3];
            consumed = 4;
            return true;
        }

        if (first == 0xF0)
        {
            if (span.Length < 5)
            {
                return false;
            }

            value = System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(span[1..]);
            consumed = 5;
            return true;
        }

        if (first == 0xFE)
        {
            value = uint.MaxValue - 1;
            consumed = 1;
            return true;
        }

        if (first == 0xFF)
        {
            value = uint.MaxValue;
            consumed = 1;
            return true;
        }

        return false;
    }

    /// <summary>
    /// 压缩有符号整数：先读压缩无符号，再 zigzag。
    /// <c>0, 2, 4, 6, …</c> 解出来是 <c>0, 1, 2, 3, …</c>；<c>0x0A</c> 是 5
    /// （Unity 的 <c>ForceMode.Acceleration</c>）。
    /// </summary>
    public static bool TryReadCompressedInt32(
        ReadOnlySpan<byte> span,
        out int value,
        out int consumed)
    {
        value = 0;
        if (!TryReadCompressedUInt32(span, out var encoded, out consumed))
        {
            return false;
        }

        if (encoded == uint.MaxValue)
        {
            value = int.MinValue;
            return true;
        }

        var negative = (encoded & 1) != 0;
        encoded >>= 1;
        value = negative ? -(int)(encoded + 1) : (int)encoded;
        return true;
    }

    /// <summary>
    /// 按 <c>Il2CppTypeEnum</c> 从 blob 读一个常量。
    /// <paramref name="compressedScalars"/> 为真时 I4／U4／字符串长度走压缩整数
    /// （il2cpp 2021+／metadata v29+）。
    /// </summary>
    public static object? Read(ReadOnlySpan<byte> span, int kind, bool compressedScalars)
    {
        if (span.IsEmpty)
        {
            return null;
        }

        return kind switch
        {
            0x02 => span[0] != 0,
            0x03 when span.Length >= 2 => (char)Read16(span),
            0x04 => unchecked((sbyte)span[0]),
            0x05 => span[0],
            0x06 when span.Length >= 2 => unchecked((short)Read16(span)),
            0x07 when span.Length >= 2 => Read16(span),
            0x08 => compressedScalars
                ? TryReadCompressedInt32(span, out var signed, out _) ? signed : null
                : span.Length >= 4 ? unchecked((int)Read32(span)) : null,
            0x09 => compressedScalars
                ? TryReadCompressedUInt32(span, out var unsigned, out _) ? unsigned : null
                : span.Length >= 4 ? Read32(span) : null,
            0x0A when span.Length >= 8 => unchecked((long)Read64(span)),
            0x0B when span.Length >= 8 => Read64(span),
            0x0C when span.Length >= 4 => BitConverter.UInt32BitsToSingle(Read32(span)),
            0x0D when span.Length >= 8 => BitConverter.UInt64BitsToDouble(Read64(span)),
            0x0E => Text(span, compressedScalars),
            _ => null
        };
    }

    private static ushort Read16(ReadOnlySpan<byte> span) =>
        System.Buffers.Binary.BinaryPrimitives.ReadUInt16LittleEndian(span);

    private static uint Read32(ReadOnlySpan<byte> span) =>
        System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(span);

    private static ulong Read64(ReadOnlySpan<byte> span) =>
        System.Buffers.Binary.BinaryPrimitives.ReadUInt64LittleEndian(span);

    /// <summary>
    /// 字符串：长度（v29+ 压缩，更早 4 字节）后面跟非 \0 结尾的 UTF-8。
    /// 长度 -1 是 null。
    /// </summary>
    private static string? Text(ReadOnlySpan<byte> span, bool compressed)
    {
        int length;
        int header;
        if (compressed)
        {
            if (!TryReadCompressedInt32(span, out length, out header))
            {
                return null;
            }
        }
        else
        {
            if (span.Length < 4)
            {
                return null;
            }

            length = unchecked((int)Read32(span));
            header = 4;
        }

        return length < 0
            ? null
            : length > span.Length - header
                ? null
                : System.Text.Encoding.UTF8.GetString(span.Slice(header, length));
    }
}
