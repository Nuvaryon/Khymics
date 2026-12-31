using System.Buffers.Binary;
using System.Text;

namespace Khymics.Decompiler.Binary;

internal sealed class EndianView
{
    private static readonly UTF8Encoding StrictUtf8 = new(false, true);
    private readonly ReadOnlyMemory<byte> _data;
    private readonly bool _isLittleEndian;

    public EndianView(ReadOnlyMemory<byte> data, bool isLittleEndian)
    {
        _data = data;
        _isLittleEndian = isLittleEndian;
    }

    public int Length => _data.Length;

    public bool IsLittleEndian => _isLittleEndian;

    public ReadOnlyMemory<byte> Memory => _data;

    public ReadOnlySpan<byte> Slice(ulong offset, ulong size, string context)
    {
        if (offset > (ulong)_data.Length || size > (ulong)_data.Length - offset)
        {
            throw new InvalidDataException(
                $"{context} 越过文件边界：offset=0x{offset:X}，size=0x{size:X}，file=0x{_data.Length:X}");
        }

        return _data.Span.Slice(checked((int)offset), checked((int)size));
    }

    public ReadOnlyMemory<byte> SliceMemory(ulong offset, ulong size, string context)
    {
        _ = Slice(offset, size, context);
        return _data.Slice(checked((int)offset), checked((int)size));
    }

    public byte U8(ulong offset, string context) => Slice(offset, 1, context)[0];

    public ushort U16(ulong offset, string context)
    {
        var span = Slice(offset, 2, context);
        return _isLittleEndian
            ? BinaryPrimitives.ReadUInt16LittleEndian(span)
            : BinaryPrimitives.ReadUInt16BigEndian(span);
    }

    public uint U32(ulong offset, string context)
    {
        var span = Slice(offset, 4, context);
        return _isLittleEndian
            ? BinaryPrimitives.ReadUInt32LittleEndian(span)
            : BinaryPrimitives.ReadUInt32BigEndian(span);
    }

    public int I32(ulong offset, string context)
    {
        var span = Slice(offset, 4, context);
        return _isLittleEndian
            ? BinaryPrimitives.ReadInt32LittleEndian(span)
            : BinaryPrimitives.ReadInt32BigEndian(span);
    }

    public ulong U64(ulong offset, string context)
    {
        var span = Slice(offset, 8, context);
        return _isLittleEndian
            ? BinaryPrimitives.ReadUInt64LittleEndian(span)
            : BinaryPrimitives.ReadUInt64BigEndian(span);
    }

    public long I64(ulong offset, string context)
    {
        var span = Slice(offset, 8, context);
        return _isLittleEndian
            ? BinaryPrimitives.ReadInt64LittleEndian(span)
            : BinaryPrimitives.ReadInt64BigEndian(span);
    }

    public string ReadUtf8CString(
        ulong offset,
        ulong exclusiveEnd,
        int maximumBytes,
        string context)
    {
        if (maximumBytes <= 0)
        {
            throw new ArgumentOutOfRangeException(nameof(maximumBytes), "字符串读取上限必须大于零。");
        }

        if (exclusiveEnd > (ulong)_data.Length || offset >= exclusiveEnd)
        {
            throw new InvalidDataException($"{context} 的字符串起点或终点越界。");
        }

        var available = exclusiveEnd - offset;
        var length = Math.Min(available, checked((ulong)maximumBytes));
        var bytes = Slice(offset, length, context);
        var terminator = bytes.IndexOf((byte)0);
        if (terminator < 0)
        {
            throw new InvalidDataException($"{context} 在允许范围内没有 NUL 终止符。");
        }

        try
        {
            return StrictUtf8.GetString(bytes[..terminator]);
        }
        catch (DecoderFallbackException error)
        {
            throw new InvalidDataException($"{context} 不是合法 UTF-8。", error);
        }
    }

    public bool TryReadUtf8CString(
        ulong offset,
        ulong exclusiveEnd,
        int maximumBytes,
        out string? value)
    {
        if (maximumBytes <= 0)
        {
            throw new ArgumentOutOfRangeException(nameof(maximumBytes), "字符串读取上限必须大于零。");
        }

        value = null;
        if (exclusiveEnd > (ulong)_data.Length || offset >= exclusiveEnd)
        {
            return false;
        }

        var length = Math.Min(exclusiveEnd - offset, checked((ulong)maximumBytes));
        var bytes = _data.Span.Slice(checked((int)offset), checked((int)length));
        var terminator = bytes.IndexOf((byte)0);
        if (terminator < 0 || !System.Text.Unicode.Utf8.IsValid(bytes[..terminator]))
        {
            return false;
        }

        value = StrictUtf8.GetString(bytes[..terminator]);
        return true;
    }
}
