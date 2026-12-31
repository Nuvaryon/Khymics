using System.Buffers.Binary;
using System.Text;

namespace Khymics.Decompiler.Binary;

internal sealed class LittleEndianView
{
    private static readonly UTF8Encoding StrictUtf8 = new(false, true);
    private readonly ReadOnlyMemory<byte> _data;

    public LittleEndianView(ReadOnlyMemory<byte> data)
    {
        _data = data;
    }

    public int Length => _data.Length;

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

    public ushort U16(ulong offset, string context) =>
        BinaryPrimitives.ReadUInt16LittleEndian(Slice(offset, 2, context));

    public uint U32(ulong offset, string context) =>
        BinaryPrimitives.ReadUInt32LittleEndian(Slice(offset, 4, context));

    public int I32(ulong offset, string context) =>
        BinaryPrimitives.ReadInt32LittleEndian(Slice(offset, 4, context));

    public ulong U64(ulong offset, string context) =>
        BinaryPrimitives.ReadUInt64LittleEndian(Slice(offset, 8, context));

    public long I64(ulong offset, string context) =>
        BinaryPrimitives.ReadInt64LittleEndian(Slice(offset, 8, context));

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

    /// <summary>
    /// 与 <see cref="ReadUtf8CString"/> 同样的判定（越界、范围内没有 NUL、不是合法 UTF-8 都读不成），读不成返回 false 而不抛：
    /// 全镜像扫描里读不成是常态，靠异常的话几千次就是几百毫秒。
    /// </summary>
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
