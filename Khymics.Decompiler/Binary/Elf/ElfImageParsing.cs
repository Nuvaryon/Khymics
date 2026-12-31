using System.Collections.Immutable;

namespace Khymics.Decompiler.Binary;

public sealed partial class ElfImage
{
    private ImmutableArray<ElfLoadSegment> ParseLoadSegments(HeaderLayout header)
    {
        if (header.ProgramCount == 0)
        {
            return [];
        }

        if (header.ProgramOffset == 0)
        {
            throw new InvalidDataException("e_phnum 非零但 e_phoff 为零。");
        }

        var minimum = Class == ElfClass.Elf64 ? 56 : 32;
        ValidateTable(
            header.ProgramOffset,
            header.ProgramEntrySize,
            header.ProgramCount,
            minimum,
            "program header");

        var result = ImmutableArray.CreateBuilder<ElfLoadSegment>();
        for (var index = 0; index < header.ProgramCount; index++)
        {
            var at = checked(header.ProgramOffset + (ulong)index * header.ProgramEntrySize);
            var pType = _view.U32(at, "program header p_type");
            if (pType != LoadProgramHeader
                && pType != DynamicProgramHeader
                && pType != GnuEhFrameProgramHeader
                && pType != GnuRelroProgramHeader)
            {
                continue;
            }

            ulong fileOffset;
            ulong virtualAddress;
            ulong fileSize;
            ulong memorySize;
            ulong alignment;
            uint flags;
            if (Class == ElfClass.Elf64)
            {
                flags = _view.U32(at + 4, "PT p_flags");
                fileOffset = _view.U64(at + 8, "PT p_offset");
                virtualAddress = _view.U64(at + 16, "PT p_vaddr");
                fileSize = _view.U64(at + 32, "PT p_filesz");
                memorySize = _view.U64(at + 40, "PT p_memsz");
                alignment = _view.U64(at + 48, "PT p_align");
            }
            else
            {
                fileOffset = _view.U32(at + 4, "PT p_offset");
                virtualAddress = _view.U32(at + 8, "PT p_vaddr");
                fileSize = _view.U32(at + 16, "PT p_filesz");
                memorySize = _view.U32(at + 20, "PT p_memsz");
                flags = _view.U32(at + 24, "PT p_flags");
                alignment = _view.U32(at + 28, "PT p_align");
            }

            if (pType == DynamicProgramHeader)
            {
                DynamicSegment = new ElfLoadSegment(virtualAddress, fileOffset, fileSize, memorySize, (ElfSegmentPermissions)(flags & 7), alignment);
                continue;
            }

            if (pType == GnuEhFrameProgramHeader)
            {
                EhFrameHeaderSegment = new ElfLoadSegment(virtualAddress, fileOffset, fileSize, memorySize, (ElfSegmentPermissions)(flags & 7), alignment);
                continue;
            }

            if (pType == GnuRelroProgramHeader)
            {
                RelroSegment = new ElfLoadSegment(virtualAddress, fileOffset, fileSize, memorySize, (ElfSegmentPermissions)(flags & 7), alignment);
                continue;
            }

            if (fileSize > memorySize)
            {
                throw new InvalidDataException($"PT_LOAD[{index}] 的 p_filesz 大于 p_memsz。");
            }

            _ = _view.Slice(fileOffset, fileSize, $"PT_LOAD[{index}]");
            EnsureAddDoesNotOverflow(virtualAddress, memorySize, $"PT_LOAD[{index}] VA");
            result.Add(new ElfLoadSegment(
                virtualAddress,
                fileOffset,
                fileSize,
                memorySize,
                (ElfSegmentPermissions)(flags & 7),
                alignment));
        }

        return [.. result.OrderBy(segment => segment.VirtualAddress)];
    }

    private ImmutableArray<ElfSection> ParseSections(HeaderLayout header)
    {
        if (header.SectionCount == 0)
        {
            return [];
        }

        if (header.SectionOffset == 0)
        {
            throw new InvalidDataException("e_shnum 非零但 e_shoff 为零。");
        }

        var minimum = Class == ElfClass.Elf64 ? 64 : 40;
        ValidateTable(
            header.SectionOffset,
            header.SectionEntrySize,
            header.SectionCount,
            minimum,
            "section header");
        if (header.SectionNamesIndex >= header.SectionCount)
        {
            throw new InvalidDataException("e_shstrndx 超过 section header 数量。");
        }

        var raw = new RawSection[header.SectionCount];
        for (var index = 0; index < raw.Length; index++)
        {
            var at = checked(header.SectionOffset + (ulong)index * header.SectionEntrySize);
            raw[index] = ReadRawSection(at);
            if (raw[index].Type != ElfSectionType.NoBits)
            {
                _ = _view.Slice(raw[index].FileOffset, raw[index].Size, $"section[{index}]");
            }

            EnsureAddDoesNotOverflow(raw[index].Address, raw[index].Size, $"section[{index}] VA");
        }

        RawSection? names = null;
        if (header.SectionNamesIndex == 0)
        {
            Diagnostics.Warn(
                "ELF_SECTION_NAMES",
                "ELF 没有 section name string table；节名称保持为空。");
        }
        else
        {
            names = raw[header.SectionNamesIndex];
            if (names.Type != ElfSectionType.StringTable)
            {
                throw new InvalidDataException("e_shstrndx 指向的不是字符串表。");
            }
        }

        var result = ImmutableArray.CreateBuilder<ElfSection>(raw.Length);
        for (var index = 0; index < raw.Length; index++)
        {
            var item = raw[index];
            string name;
            if (item.NameOffset == 0 || names is null)
            {
                name = string.Empty;
            }
            else
            {
                if (item.NameOffset >= names.Size)
                {
                    throw new InvalidDataException($"section[{index}] 的名称偏移越过 shstrtab。");
                }

                name = _view.ReadUtf8CString(
                    checked(names.FileOffset + item.NameOffset),
                    checked(names.FileOffset + names.Size),
                    4096,
                    $"section[{index}] 名称");
            }

            result.Add(new ElfSection(
                index,
                name,
                item.Type,
                item.Flags,
                item.Address,
                item.FileOffset,
                item.Size,
                item.Link,
                item.Info,
                item.Alignment,
                item.EntrySize));
        }

        return result.MoveToImmutable();
    }

    private RawSection ReadRawSection(ulong at)
    {
        var name = _view.U32(at, "section sh_name");
        var type = (ElfSectionType)_view.U32(at + 4, "section sh_type");
        if (Class == ElfClass.Elf64)
        {
            return new RawSection(
                name,
                type,
                _view.U64(at + 8, "section sh_flags"),
                _view.U64(at + 16, "section sh_addr"),
                _view.U64(at + 24, "section sh_offset"),
                _view.U64(at + 32, "section sh_size"),
                _view.U32(at + 40, "section sh_link"),
                _view.U32(at + 44, "section sh_info"),
                _view.U64(at + 48, "section sh_addralign"),
                _view.U64(at + 56, "section sh_entsize"));
        }

        return new RawSection(
            name,
            type,
            _view.U32(at + 8, "section sh_flags"),
            _view.U32(at + 12, "section sh_addr"),
            _view.U32(at + 16, "section sh_offset"),
            _view.U32(at + 20, "section sh_size"),
            _view.U32(at + 24, "section sh_link"),
            _view.U32(at + 28, "section sh_info"),
            _view.U32(at + 32, "section sh_addralign"),
            _view.U32(at + 36, "section sh_entsize"));
    }

    private ulong MapVirtualRange(ulong virtualAddress, ulong size)
    {
        if (!TryMapVirtualRange(virtualAddress, size, out var offset))
        {
            throw new InvalidDataException(
                $"虚拟地址范围 0x{virtualAddress:X}+0x{size:X} 不在同一文件映射 PT_LOAD 段内。");
        }

        return offset;
    }

    private bool TryMapVirtualRange(ulong virtualAddress, ulong size, out ulong fileOffset)
    {
        foreach (var segment in LoadSegments)
        {
            if (virtualAddress < segment.VirtualAddress)
            {
                continue;
            }

            var delta = virtualAddress - segment.VirtualAddress;
            if (delta > segment.FileSize || size > segment.FileSize - delta)
            {
                continue;
            }

            fileOffset = checked(segment.FileOffset + delta);
            return true;
        }

        fileOffset = 0;
        return false;
    }

    private void ValidateTable(
        ulong offset,
        ushort entrySize,
        int count,
        int minimumEntrySize,
        string context)
    {
        if (entrySize < minimumEntrySize)
        {
            throw new InvalidDataException(
                $"{context} 项大小 {entrySize} 小于最低要求 {minimumEntrySize}。");
        }

        var byteCount = checked((ulong)entrySize * (ulong)count);
        _ = _view.Slice(offset, byteCount, context);
    }

    private static void EnsureAddDoesNotOverflow(ulong start, ulong size, string context)
    {
        if (size > ulong.MaxValue - start)
        {
            throw new InvalidDataException($"{context} 的起点与长度相加溢出。");
        }
    }

    private sealed record HeaderLayout(
        ulong EntryPoint,
        ulong ProgramOffset,
        ushort ProgramEntrySize,
        int ProgramCount,
        ulong SectionOffset,
        ushort SectionEntrySize,
        int SectionCount,
        int SectionNamesIndex);

    private sealed record RawSection(
        uint NameOffset,
        ElfSectionType Type,
        ulong Flags,
        ulong Address,
        ulong FileOffset,
        ulong Size,
        uint Link,
        uint Info,
        ulong Alignment,
        ulong EntrySize);
}
