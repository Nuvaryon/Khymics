using System.Collections.Immutable;

namespace Khymics.Decompiler.Dynamic;

/// <summary>生成确定性的零值、低值、边界值和高值探针。</summary>
public static class ProbeCorpus
{
    public static ulong Scalar(ProbeCase probeCase, int ordinal, int width)
    {
        if (ordinal < 0 || width is <= 0 or > 64)
        {
            throw new ArgumentOutOfRangeException(
                ordinal < 0 ? nameof(ordinal) : nameof(width));
        }

        var mask = width == 64 ? ulong.MaxValue : (1UL << width) - 1;
        var sign = 1UL << (width - 1);
        return probeCase switch
        {
            ProbeCase.Z => 0,
            ProbeCase.L => checked((ulong)ordinal + 1) & mask,
            ProbeCase.B => (ordinal % 4) switch
            {
                0 => 0UL,
                1 => sign - 1,
                2 => sign,
                _ => mask
            },
            ProbeCase.H => (mask - checked((ulong)ordinal % Math.Min(mask, 31UL))) & mask,
            _ => throw new ArgumentOutOfRangeException(nameof(probeCase))
        };
    }

    public static byte[] SentinelBytes(ProbeCase probeCase, int size)
    {
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(size);
        var bytes = new byte[size];
        for (var index = 0; index < size; index++)
        {
            bytes[index] = probeCase switch
            {
                ProbeCase.Z => 0,
                ProbeCase.L => (byte)((index % 31) + 1),
                ProbeCase.B => (index % 4) switch
                {
                    0 => (byte)0x00,
                    1 => (byte)0x7f,
                    2 => (byte)0x80,
                    _ => (byte)0xff
                },
                ProbeCase.H => (byte)(0xff - index % 31),
                _ => throw new ArgumentOutOfRangeException(nameof(probeCase))
            };
        }

        return bytes;
    }

    public static ImmutableArray<ProbeRegisterValue> Registers(
        ProbeCase probeCase,
        IEnumerable<string> names,
        int width) =>
        names.Select((name, index) =>
                new ProbeRegisterValue(name, Scalar(probeCase, index, width)))
            .ToImmutableArray();
}
