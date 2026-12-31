using System.Buffers.Binary;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Binary;

public static partial class EhFrameReader
{
    private const byte OmitEncoding = 0xFF;

    public static EhFrameParseResult Parse(IBinaryImage image)
    {
        ArgumentNullException.ThrowIfNull(image);
        ulong sectionAddress;
        ReadOnlySpan<byte> data;
        var isProgramHeaderDerived = false;
        var section = image.FindNamedSection(".eh_frame") ?? image.FindNamedSection("__eh_frame");
        if (section is { IsNoBits: false, Size: > 0 }
            && image.TryReadBytes(section.VirtualAddress, checked((int)Math.Min(section.Size, (ulong)int.MaxValue)), out var sectionBytes))
        {
            sectionAddress = section.VirtualAddress;
            data = sectionBytes.Span;
        }
        else if (image is ElfImage elfImage && TryLocateEhFrameFromProgramHeader(elfImage, out sectionAddress, out var mapped))
        {
            data = mapped.Span;
            isProgramHeaderDerived = true;
        }
        else
        {
            return EhFrameParseResult.Empty;
        }

        var isLittleEndian = image.IsLittleEndian;
        var diagnostics = new List<DecompilerDiagnostic>();
        var cies = new Dictionary<int, EhFrameCie>();
        var fdes = new List<EhFrameFde>();
        var position = 0;
        var terminatedCleanly = false;

        while (position <= data.Length - 4)
        {
            var entryStart = position;
            var length = ReadU32(data[position..], isLittleEndian);
            position += 4;
            if (length == 0)
            {
                terminatedCleanly = true;
                break;
            }

            if (length == uint.MaxValue)
            {
                Warn(
                    diagnostics,
                    "EH_DWARF64",
                    ".eh_frame 出现 DWARF64 长度项；最小解析器不会猜测其布局。",
                    checked(sectionAddress + (ulong)entryStart));
                break;
            }

            if (length > int.MaxValue || length > data.Length - position)
            {
                Warn(
                    diagnostics,
                    "EH_TRUNCATED",
                    ".eh_frame 项长度越过节边界，后续项无法可靠定位。",
                    checked(sectionAddress + (ulong)entryStart));
                break;
            }

            var entryEnd = position + checked((int)length);
            if (entryEnd - position < 4)
            {
                Warn(
                    diagnostics,
                    "EH_SHORT_ENTRY",
                    ".eh_frame 项短于 CIE/FDE 标识字段，已跳过。",
                    checked(sectionAddress + (ulong)entryStart));
                position = entryEnd;
                continue;
            }

            var idField = position;
            var ciePointer = ReadU32(data[idField..], isLittleEndian);
            try
            {
                if (ciePointer == 0)
                {
                        var cie = ParseCie(
                            data,
                            entryStart,
                            idField + 4,
                            ref entryEnd,
                            image.PointerSize,
                            isLittleEndian,
                            diagnostics,
                            sectionAddress);
                        cies[entryStart] = cie;
                }
                else
                {
                    ParseFde(
                        data,
                        entryStart,
                        idField,
                        ciePointer,
                        entryEnd,
                        sectionAddress,
                        image,
                        cies,
                        fdes,
                        diagnostics);
                }
            }
            catch (InvalidDataException error)
            {
                Warn(
                    diagnostics,
                    "EH_MALFORMED",
                    $".eh_frame 项无法确定：{error.Message}",
                    checked(sectionAddress + (ulong)entryStart));
            }
            catch (OverflowException error)
            {
                Warn(
                    diagnostics,
                    "EH_MALFORMED",
                    $".eh_frame 项发生整数溢出：{error.Message}",
                    checked(sectionAddress + (ulong)entryStart));
            }

            position = entryEnd;
        }

        if ((!isProgramHeaderDerived || !terminatedCleanly)
            && position < data.Length
            && data[position..].IndexOfAnyExcept((byte)0) >= 0)
        {
            Warn(
                diagnostics,
                "EH_TRAILING_DATA",
                ".eh_frame 终止项之后仍有非零数据；未把它当作函数边界。",
                checked(sectionAddress + (ulong)position));
        }

        return new EhFrameParseResult(
            [.. cies.Values.OrderBy(item => item.EntryOffset)],
            [.. fdes.OrderBy(item => item.StartAddress)],
            [.. diagnostics]);
    }

    /// <summary>去节表二进制回退：从 <c>PT_GNU_EH_FRAME</c> (<c>.eh_frame_hdr</c>) 读取 <c>eh_frame_ptr</c>。</summary>
    private static bool TryLocateEhFrameFromProgramHeader(
        ElfImage image,
        out ulong ehFrameAddress,
        out ReadOnlyMemory<byte> ehFrameData)
    {
        ehFrameAddress = 0;
        ehFrameData = default;
        if (image.EhFrameHeaderSegment is not { FileSize: >= 8 } hdr)
        {
            return false;
        }

        try
        {
            var hdrBytes = image.ReadFileBytes(hdr.FileOffset, checked((int)Math.Min(hdr.FileSize, 64UL))).Span;
            if (hdrBytes[0] != 1)
            {
                return false;
            }

            var ehFramePtrEnc = hdrBytes[1];
            var cursor = 4;
            var resolvedAddress = ReadEncodedAddress(
                hdrBytes,
                ref cursor,
                hdrBytes.Length,
                ehFramePtrEnc,
                image.PointerSize,
                hdr.VirtualAddress + 4,
                image,
                dataRelBase: hdr.VirtualAddress);
            ehFrameAddress = resolvedAddress;
            var seg = image.LoadSegments.FirstOrDefault(s => s.ContainsFileAddress(resolvedAddress));
            if (seg is null)
            {
                return false;
            }

            var remaining = seg.FileSize - (ehFrameAddress - seg.VirtualAddress);
            var avail = checked((int)Math.Min(remaining, (ulong)int.MaxValue));
            ehFrameData = image.ReadBytes(ehFrameAddress, avail);
            return true;
        }
        catch (Exception ex) when (ex is InvalidDataException or OverflowException)
        {
            return false;
        }
    }

    private static void ParseFde(
        ReadOnlySpan<byte> data,
        int entryStart,
        int idField,
        uint ciePointer,
        int entryEnd,
        ulong sectionAddress,
        IBinaryImage image,
        Dictionary<int, EhFrameCie> cies,
        List<EhFrameFde> fdes,
        List<DecompilerDiagnostic> diagnostics)
    {
        if (ciePointer > checked((uint)idField))
        {
            throw new InvalidDataException("FDE 的 CIE 回指越过节起点。");
        }

        var cieOffset = idField - checked((int)ciePointer);
        if (!cies.TryGetValue(cieOffset, out var cie))
        {
            Warn(
                diagnostics,
                "EH_CIE_MISSING",
                $"FDE 回指的 CIE 0x{cieOffset:X} 尚未确认，已跳过。",
                checked(sectionAddress + (ulong)entryStart));
            return;
        }

        if (!cie.FdePointerEncoding.HasValue)
        {
            Warn(
                diagnostics,
                "EH_FDE_ENCODING",
                "FDE 的指针编码未确认，已跳过该边界。",
                checked(sectionAddress + (ulong)entryStart));
            return;
        }

        var cursor = idField + 4;
        var encoding = cie.FdePointerEncoding.Value;
        var fieldAddress = checked(sectionAddress + (ulong)cursor);
        var start = ReadEncodedAddress(
            data,
            ref cursor,
            entryEnd,
            encoding,
            image.PointerSize,
            fieldAddress,
            image);

        var rangeEncoding = checked((byte)(encoding & 0x0F));
        var range = ReadEncodedAddress(
            data,
            ref cursor,
            entryEnd,
            rangeEncoding,
            image.PointerSize,
            0,
            image);

        ulong? lsda = null;
        if (cie.Augmentation.StartsWith('z'))
        {
            var augmentationLength = ReadUleb128(
                data,
                ref cursor,
                entryEnd,
                "FDE augmentation length");
            if (augmentationLength > checked((ulong)(entryEnd - cursor)))
            {
                throw new InvalidDataException("FDE augmentation data 越界。");
            }

            var augmentationEnd = cursor + checked((int)augmentationLength);

            // FDE augmentation data 里只有 'L' 会写入内容（'P'/'R' 只出现在 CIE 侧），
            // 所以带 'L' 时首个字段就是本函数的 LSDA 指针。
            if (cie.LsdaEncoding.HasValue && cursor < augmentationEnd)
            {
                var lsdaFieldAddress = checked(sectionAddress + (ulong)cursor);
                var pointer = ReadEncodedAddress(
                    data,
                    ref cursor,
                    augmentationEnd,
                    cie.LsdaEncoding.Value,
                    image.PointerSize,
                    lsdaFieldAddress,
                    image);
                if (pointer != 0)
                {
                    lsda = pointer;
                }
            }

            cursor = augmentationEnd;
        }

        if (range == 0)
        {
            return;
        }

        if (range > ulong.MaxValue - start)
        {
            throw new InvalidDataException("FDE 起点与范围相加溢出。");
        }

        fdes.Add(new EhFrameFde(
            checked((ulong)entryStart),
            checked((ulong)cieOffset),
            start,
            range,
            lsda));
    }
}
