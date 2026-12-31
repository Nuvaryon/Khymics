using System.Buffers.Binary;
using System.Text;

namespace Khymics.Decompiler.Binary;

public static class BinaryFileReads
{
    private static readonly UTF8Encoding StrictUtf8 = new(false, true);

    public static uint ReadUInt32AtFileOffset(this IBinaryImage image, ulong fileOffset)
    {
        ArgumentNullException.ThrowIfNull(image);
        var bytes = image.ReadFileBytes(fileOffset, 4).Span;
        return image.IsLittleEndian
            ? BinaryPrimitives.ReadUInt32LittleEndian(bytes)
            : BinaryPrimitives.ReadUInt32BigEndian(bytes);
    }

    public static ulong ReadUInt64AtFileOffset(this IBinaryImage image, ulong fileOffset)
    {
        ArgumentNullException.ThrowIfNull(image);
        var bytes = image.ReadFileBytes(fileOffset, 8).Span;
        return image.IsLittleEndian
            ? BinaryPrimitives.ReadUInt64LittleEndian(bytes)
            : BinaryPrimitives.ReadUInt64BigEndian(bytes);
    }

    public static string ReadCStringAtFileOffset(
        this IBinaryImage image,
        ulong fileOffset,
        int maximumBytes = 4096)
    {
        ArgumentNullException.ThrowIfNull(image);
        if (maximumBytes <= 0)
        {
            throw new ArgumentOutOfRangeException(nameof(maximumBytes), "字符串读取上限必须大于零。");
        }

        var availableSpan = ReadMaxAvailablePrefix(image, fileOffset, maximumBytes);
        if (availableSpan.IsEmpty)
        {
            throw new InvalidDataException($"文件偏移 0x{fileOffset:X} 的字符串起点越界。");
        }

        var terminator = availableSpan.IndexOf((byte)0);
        if (terminator < 0)
        {
            throw new InvalidDataException($"文件偏移 0x{fileOffset:X} 的 C 字符串在允许范围内没有 NUL 终止符。");
        }

        try
        {
            return StrictUtf8.GetString(availableSpan[..terminator]);
        }
        catch (DecoderFallbackException error)
        {
            throw new InvalidDataException($"文件偏移 0x{fileOffset:X} 的 C 字符串不是合法 UTF-8。", error);
        }
    }

    public static uint ReadUInt32(this IBinaryImage image, ulong virtualAddress)
    {
        ArgumentNullException.ThrowIfNull(image);
        return image.TryReadUInt32(virtualAddress, out var value)
            ? value
            : throw new InvalidDataException($"无法读取虚拟地址 0x{virtualAddress:X} 处的 u32。");
    }

    public static ulong ReadUInt64(this IBinaryImage image, ulong virtualAddress)
    {
        ArgumentNullException.ThrowIfNull(image);
        return image.TryReadUInt64(virtualAddress, out var value)
            ? value
            : throw new InvalidDataException($"无法读取虚拟地址 0x{virtualAddress:X} 处的 u64。");
    }

    public static bool TryReadUInt16(this IBinaryImage image, ulong virtualAddress, out ushort value)
    {
        ArgumentNullException.ThrowIfNull(image);
        if (!image.TryReadBytes(virtualAddress, 2, out var bytes))
        {
            value = 0;
            return false;
        }

        value = image.IsLittleEndian
            ? BinaryPrimitives.ReadUInt16LittleEndian(bytes.Span)
            : BinaryPrimitives.ReadUInt16BigEndian(bytes.Span);
        return true;
    }

    public static string ReadCString(
        this IBinaryImage image,
        ulong virtualAddress,
        int maximumBytes = 4096)
    {
        ArgumentNullException.ThrowIfNull(image);
        return image.TryReadCString(virtualAddress, out var value, maximumBytes) && value is not null
            ? value
            : throw new InvalidDataException($"无法读取虚拟地址 0x{virtualAddress:X} 处的 C 字符串。");
    }

    private static ReadOnlySpan<byte> ReadMaxAvailablePrefix(IBinaryImage image, ulong fileOffset, int maximumBytes)
    {
        try
        {
            return image.ReadFileBytes(fileOffset, maximumBytes).Span;
        }
        catch (InvalidDataException)
        {
            // 文件尾不足 maximumBytes 时二分探测可用长度，避免把有效短字符串误判为越界。
            var low = 0;
            var high = maximumBytes;
            ReadOnlyMemory<byte> best = ReadOnlyMemory<byte>.Empty;
            while (low + 1 < high)
            {
                var mid = low + ((high - low) / 2);
                try
                {
                    best = image.ReadFileBytes(fileOffset, mid);
                    low = mid;
                }
                catch (InvalidDataException)
                {
                    high = mid;
                }
            }

            return best.Span;
        }
    }
}
