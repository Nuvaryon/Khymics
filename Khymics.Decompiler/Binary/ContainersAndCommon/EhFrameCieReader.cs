using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Binary;

public static partial class EhFrameReader
{
    private static EhFrameCie ParseCie(
        ReadOnlySpan<byte> data,
        int entryStart,
        int contentStart,
        ref int entryEnd,
        int pointerSize,
        bool isLittleEndian,
        List<DecompilerDiagnostic> diagnostics,
        ulong sectionAddress)
    {
        var cursor = contentStart;
        var version = ReadByte(data, ref cursor, entryEnd, "CIE version");
        var augmentation = ReadAsciiCString(data, ref cursor, entryEnd, "CIE augmentation");
        if (version is not 1 and not 3 and not 4)
        {
            Warn(
                diagnostics,
                "EH_CIE_VERSION",
                $"暂不支持 CIE version {version}；相关 FDE 不作为事实。",
                checked(sectionAddress + (ulong)entryStart));
            return new EhFrameCie(
                checked((ulong)entryStart),
                version,
                augmentation,
                null);
        }

        if (version == 4)
        {
            // DWARF 4 §6.4.1：CIE v4 在 augmentation 之后多了 address_size 与 segment_selector_size 两个字节。
            _ = ReadByte(data, ref cursor, entryEnd, "CIE v4 address_size");
            _ = ReadByte(data, ref cursor, entryEnd, "CIE v4 segment_selector_size");
        }

        _ = ReadUleb128(data, ref cursor, entryEnd, "CIE code alignment");
        _ = ReadSleb128(data, ref cursor, entryEnd, "CIE data alignment");
        if (version == 1)
        {
            _ = ReadByte(data, ref cursor, entryEnd, "CIE return register");
        }
        else
        {
            _ = ReadUleb128(data, ref cursor, entryEnd, "CIE return register");
        }

        byte? encoding = 0;
        byte? lsdaEncoding = null;
        if (augmentation.Length != 0 && !augmentation.StartsWith('z'))
        {
            Warn(
                diagnostics,
                "EH_CIE_AUGMENTATION",
                $"CIE augmentation“{augmentation}”不带 z，字段位置不能可靠确定。",
                checked(sectionAddress + (ulong)entryStart));
            encoding = null;
        }
        else if (augmentation.StartsWith('z'))
        {
            var augmentationLength = ReadUleb128(
                data,
                ref cursor,
                entryEnd,
                "CIE augmentation length");
            if (augmentationLength > checked((ulong)(entryEnd - cursor)))
            {
                // Self-heal off-by-1..4 CIE length headers when the immediately following FDE at augmentationEnd
                // has an exact DWARF CIE back-pointer pointing back to entryStart.
                if (augmentationLength <= (ulong)(data.Length - cursor))
                {
                    var candidateEnd = cursor + checked((int)augmentationLength);
                    if (candidateEnd - entryEnd is >= 1 and <= 4
                        && candidateEnd + 8 <= data.Length
                        && ReadU32(data[candidateEnd..], isLittleEndian) is > 0 and var nextLen
                        && nextLen <= (uint)(data.Length - (candidateEnd + 4))
                        && ReadU32(data[(candidateEnd + 4)..], isLittleEndian) == (uint)((candidateEnd + 4) - entryStart))
                    {
                        entryEnd = candidateEnd;
                    }
                }

                if (augmentationLength > checked((ulong)(entryEnd - cursor)))
                {
                    throw new InvalidDataException("CIE augmentation data 越界。");
                }
            }

            var augmentationEnd = cursor + checked((int)augmentationLength);
            var unknownAugmentation = false;
            foreach (var code in augmentation.AsSpan(1))
            {
                switch (code)
                {
                    case 'L':
                        lsdaEncoding = ReadByte(
                            data,
                            ref cursor,
                            augmentationEnd,
                            "CIE LSDA encoding");
                        break;
                    case 'P':
                        var personalityEncoding = ReadByte(
                            data,
                            ref cursor,
                            augmentationEnd,
                            "CIE personality encoding");
                        SkipEncodedValue(
                            data,
                            ref cursor,
                            augmentationEnd,
                            personalityEncoding,
                            pointerSize);
                        break;
                    case 'R':
                        encoding = ReadByte(
                            data,
                            ref cursor,
                            augmentationEnd,
                            "CIE FDE encoding");
                        break;
                    case 'S':
                    // AArch64 Pointer Authentication B-key ('B') 与 MTE ('G') 标志：不带额外载荷字节。
                    case 'B':
                    case 'G':
                        break;
                    default:
                        Warn(
                            diagnostics,
                            "EH_CIE_AUGMENTATION",
                            $"未知 CIE augmentation 字符“{code}”；相关 FDE 不作为事实。",
                            checked(sectionAddress + (ulong)entryStart));
                        encoding = null;
                        cursor = augmentationEnd;
                        unknownAugmentation = true;
                        break;
                }

                if (unknownAugmentation)
                {
                    break;
                }
            }

            if (cursor > augmentationEnd)
            {
                throw new InvalidDataException("CIE augmentation data 读取越界。");
            }
        }

        if (encoding == OmitEncoding)
        {
            Warn(
                diagnostics,
                "EH_FDE_OMIT",
                "CIE 声明省略 FDE 指针编码，无法建立函数边界。",
                checked(sectionAddress + (ulong)entryStart));
            encoding = null;
        }

        if (lsdaEncoding == OmitEncoding)
        {
            lsdaEncoding = null;
        }

        return new EhFrameCie(
            checked((ulong)entryStart),
            version,
            augmentation,
            encoding,
            lsdaEncoding);
    }
}
