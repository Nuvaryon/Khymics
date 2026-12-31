using System.Buffers.Binary;
using System.Text;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Binary;

public static partial class EhFrameReader
{
    private static uint ReadU32(ReadOnlySpan<byte> data, bool isLittleEndian) =>
        isLittleEndian
            ? BinaryPrimitives.ReadUInt32LittleEndian(data)
            : BinaryPrimitives.ReadUInt32BigEndian(data);

    private static ulong ReadEncodedAddress(
        ReadOnlySpan<byte> data,
        ref int cursor,
        int end,
        byte encoding,
        int pointerSize,
        ulong fieldAddress,
        IBinaryImage image,
        ulong? functionStart = null,
        ulong? dataRelBase = null)
    {
        if (encoding == OmitEncoding)
        {
            throw new InvalidDataException("遇到 DW_EH_PE_omit。");
        }

        var isLittleEndian = image.IsLittleEndian;
        var format = encoding & 0x0F;
        var signed = format is 0x09 or 0x0A or 0x0B or 0x0C;
        ulong unsignedValue = 0;
        long signedValue = 0;
        if (format == 0x01)
        {
            unsignedValue = ReadUleb128(data, ref cursor, end, "DW_EH_PE_uleb128");
        }
        else if (format == 0x09)
        {
            signedValue = ReadSleb128(data, ref cursor, end, "DW_EH_PE_sleb128");
        }
        else
        {
            var width = EncodedWidth(format, pointerSize);
            var bytes = ReadBytes(data, ref cursor, end, width, "DW_EH_PE value");
            if (signed)
            {
                signedValue = width switch
                {
                    2 => isLittleEndian ? BinaryPrimitives.ReadInt16LittleEndian(bytes) : BinaryPrimitives.ReadInt16BigEndian(bytes),
                    4 => isLittleEndian ? BinaryPrimitives.ReadInt32LittleEndian(bytes) : BinaryPrimitives.ReadInt32BigEndian(bytes),
                    8 => isLittleEndian ? BinaryPrimitives.ReadInt64LittleEndian(bytes) : BinaryPrimitives.ReadInt64BigEndian(bytes),
                    _ => throw new InvalidDataException("不支持的有符号 DW_EH_PE 宽度。")
                };
            }
            else
            {
                unsignedValue = width switch
                {
                    2 => isLittleEndian ? BinaryPrimitives.ReadUInt16LittleEndian(bytes) : BinaryPrimitives.ReadUInt16BigEndian(bytes),
                    4 => isLittleEndian ? BinaryPrimitives.ReadUInt32LittleEndian(bytes) : BinaryPrimitives.ReadUInt32BigEndian(bytes),
                    8 => isLittleEndian ? BinaryPrimitives.ReadUInt64LittleEndian(bytes) : BinaryPrimitives.ReadUInt64BigEndian(bytes),
                    _ => throw new InvalidDataException("不支持的无符号 DW_EH_PE 宽度。")
                };
            }
        }

        // LSB DWARF EH 规范（libgcc unwind-pe.h / LLVM libunwind）：
        // 原始编码值为 0 表示 NULL，不叠加 pcrel/datarel/funcrel 基址也不做 indirect 解引用！
        // 否则 FDE 里原始 0 的 LSDA 字段会被加上 fieldAddress，在去节表 ELF 下被误当成有效 LSDA 解析。
        var isRawZero = signed ? signedValue == 0 : unsignedValue == 0;
        if (isRawZero)
        {
            return 0;
        }

        var application = encoding & 0x70;
        ulong value;
        if (application == 0)
        {
            if (signed && signedValue < 0)
            {
                throw new InvalidDataException("绝对 DW_EH_PE 地址为负数。");
            }

            value = signed ? checked((ulong)signedValue) : unsignedValue;
        }
        else if (application == 0x10)
        {
            value = signed
                ? AddSigned(fieldAddress, signedValue)
                : checked(fieldAddress + unsignedValue);
        }
        else if (application is 0x20 or 0x30 or 0x40)
        {
            // textrel (0x20) / datarel (0x30) / funcrel (0x40)：必须有明确的对应段基址，有节表却缺失对应节时不猜测；
            // 仅在去节表（image.Sections.IsEmpty）时回退到可执行/只读段。
            ulong? relBase = application switch
            {
                0x20 => ResolveTextRelBase(image),
                0x30 => dataRelBase ?? ResolveDataRelBase(image),
                _ => functionStart
            };
            if (relBase is not { } baseAddress || baseAddress == 0)
            {
                throw new InvalidDataException(
                    $"不支持的 DW_EH_PE 相对基址 0x{application:X2}。");
            }

            value = signed
                ? AddSigned(baseAddress, signedValue)
                : checked(baseAddress + unsignedValue);
        }
        else
        {
            throw new InvalidDataException(
                $"不支持的 DW_EH_PE 相对基址 0x{application:X2}。");
        }

        if ((encoding & 0x80) != 0)
        {
            try
            {
                // AArch64 RELA 二进制的 GOT / .data.rel.ro 槽盘面为 0，真实目标在重定位表里：
                // 先查 ReadRelocatedPointer，读不到再回退 ReadPointer。
                value = image.TryGetRelocationTarget(value, out var relocated)
                    ? relocated
                    : image.ReadPointer(value);
            }
            catch (InvalidDataException error)
            {
                throw new InvalidDataException("DW_EH_PE_indirect 目标不可读。", error);
            }
        }

        return value;
    }

    private static ulong? ResolveTextRelBase(IBinaryImage image)
    {
        var section = image.FindNamedSection(".text")
            ?? image.FindNamedSection("__text");
        if (section is not null)
        {
            return section.VirtualAddress;
        }

        if (!image.Sections.IsEmpty)
        {
            return null;
        }

        return image.ExecutableMemoryRanges.FirstOrDefault()?.VirtualAddress;
    }

    private static ulong? ResolveDataRelBase(IBinaryImage image)
    {
        var section = image.FindNamedSection(".got")
            ?? image.FindNamedSection(".got.plt")
            ?? image.FindNamedSection("__got");
        if (section is not null)
        {
            return section.VirtualAddress;
        }

        if (!image.Sections.IsEmpty)
        {
            return null;
        }

        if (image is ElfImage elf && elf.RelroSegment is { } relro)
        {
            return relro.VirtualAddress;
        }

        return image.ReadableMemoryRanges.FirstOrDefault(r => !r.IsExecutable)?.VirtualAddress;
    }

    private static void SkipEncodedValue(
        ReadOnlySpan<byte> data,
        ref int cursor,
        int end,
        byte encoding,
        int pointerSize)
    {
        if (encoding == OmitEncoding)
        {
            return;
        }

        if ((encoding & 0x70) == 0x50)
        {
            throw new InvalidDataException("暂不支持 DW_EH_PE_aligned 的补齐规则。");
        }

        var format = encoding & 0x0F;
        if (format == 0x01)
        {
            _ = ReadUleb128(data, ref cursor, end, "DW_EH_PE_uleb128");
            return;
        }

        if (format == 0x09)
        {
            _ = ReadSleb128(data, ref cursor, end, "DW_EH_PE_sleb128");
            return;
        }

        _ = ReadBytes(
            data,
            ref cursor,
            end,
            EncodedWidth(format, pointerSize),
            "DW_EH_PE value");
    }

    private static int EncodedWidth(int format, int pointerSize) =>
        format switch
        {
            0x00 => pointerSize,
            0x02 or 0x0A => 2,
            0x03 or 0x0B => 4,
            0x04 or 0x0C => 8,
            _ => throw new InvalidDataException(
                $"不支持的 DW_EH_PE 数据格式 0x{format:X2}。")
        };

    private static byte ReadByte(
        ReadOnlySpan<byte> data,
        ref int cursor,
        int end,
        string context)
    {
        if (cursor < 0 || cursor >= end || cursor >= data.Length)
        {
            throw new InvalidDataException($"{context} 被截断。");
        }

        return data[cursor++];
    }

    private static ReadOnlySpan<byte> ReadBytes(
        ReadOnlySpan<byte> data,
        ref int cursor,
        int end,
        int count,
        string context)
    {
        if (count < 0
            || cursor < 0
            || end > data.Length
            || cursor > end
            || count > end - cursor)
        {
            throw new InvalidDataException($"{context} 被截断。");
        }

        var result = data.Slice(cursor, count);
        cursor += count;
        return result;
    }

    private static string ReadAsciiCString(
        ReadOnlySpan<byte> data,
        ref int cursor,
        int end,
        string context)
    {
        if (cursor < 0 || cursor > end || end > data.Length)
        {
            throw new InvalidDataException($"{context} 的范围无效。");
        }

        var remaining = data[cursor..end];
        var terminator = remaining.IndexOf((byte)0);
        if (terminator < 0)
        {
            throw new InvalidDataException($"{context} 没有 NUL 终止符。");
        }

        var text = remaining[..terminator];
        if (text.IndexOfAnyInRange((byte)0x80, byte.MaxValue) >= 0)
        {
            throw new InvalidDataException($"{context} 不是 ASCII。");
        }

        cursor += terminator + 1;
        return Encoding.ASCII.GetString(text);
    }

    private static ulong ReadUleb128(
        ReadOnlySpan<byte> data,
        ref int cursor,
        int end,
        string context)
    {
        ulong value = 0;
        for (var shift = 0; shift < 64; shift += 7)
        {
            var current = ReadByte(data, ref cursor, end, context);
            var payload = checked((ulong)(current & 0x7F));
            if (shift == 63 && payload > 1)
            {
                throw new InvalidDataException($"{context} 溢出 64 位。");
            }

            value |= payload << shift;
            if ((current & 0x80) == 0)
            {
                return value;
            }
        }

        throw new InvalidDataException($"{context} 超过 64 位。");
    }

    private static long ReadSleb128(
        ReadOnlySpan<byte> data,
        ref int cursor,
        int end,
        string context)
    {
        ulong value = 0;
        var shift = 0;
        byte current;
        do
        {
            if (shift >= 64)
            {
                throw new InvalidDataException($"{context} 超过 64 位。");
            }

            current = ReadByte(data, ref cursor, end, context);
            var payload = checked((ulong)(current & 0x7F));
            if (shift == 63 && payload is not 0 and not 0x7F)
            {
                throw new InvalidDataException($"{context} 溢出 64 位。");
            }

            value |= payload << shift;
            shift += 7;
        }
        while ((current & 0x80) != 0);

        if (shift < 64 && (current & 0x40) != 0)
        {
            value |= ulong.MaxValue << shift;
        }

        return unchecked((long)value);
    }

    private static ulong AddSigned(ulong basis, long delta)
    {
        if (delta >= 0)
        {
            return checked(basis + (ulong)delta);
        }

        var magnitude = checked((ulong)(-(delta + 1)) + 1);
        if (magnitude > basis)
        {
            throw new InvalidDataException("DW_EH_PE_pcrel 结果小于零。");
        }

        return basis - magnitude;
    }

    private static void Warn(
        List<DecompilerDiagnostic> diagnostics,
        string code,
        string message,
        ulong? address) =>
        diagnostics.Add(new DecompilerDiagnostic(code, DiagnosticSeverity.Warning, message, address));
}
