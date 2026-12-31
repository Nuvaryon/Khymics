using System.Collections.Immutable;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Binary;

public sealed partial class ElfImage : IBinaryImage
{
    private const uint LoadProgramHeader = 1;
    private const uint DynamicProgramHeader = 2;
    private const uint GnuEhFrameProgramHeader = 0x6474E550u;
    private const uint GnuRelroProgramHeader = 0x6474E552u;
    private readonly EndianView _view;
    private readonly Lazy<ImmutableArray<BinaryFunctionBounds>> _functionBounds;
    private ImmutableArray<BinaryMemoryRange> _memoryRanges;
    private ImmutableArray<BinarySectionRange> _sectionRanges;
    private ImmutableArray<BinarySymbol> _binarySymbols;
    private ImmutableArray<BinarySymbol> _exports;
    private ImmutableArray<BinarySymbol> _imports;

    private ElfImage(byte[] data, string sourceName)
    {
        SourceName = sourceName;
        var isLittleEndian = data.Length <= 5 || data[5] != 2;
        _view = new EndianView(data, isLittleEndian);
        IsLittleEndian = isLittleEndian;
        Diagnostics = new DiagnosticBag();

        ValidateIdentification();
        Class = (ElfClass)_view.U8(4, "ELF class");
        Machine = ParseMachine(_view.U16(18, "ELF machine"));
        ValidateHeaderVersion();
        ValidateMachineClass();

        var header = ReadHeaderLayout();
        EntryPoint = header.EntryPoint;
        LoadSegments = ParseLoadSegments(header);
        Sections = ParseSections(header);
        BuildNativeIndexes();
        BuildBinaryViews();
        _functionBounds = new Lazy<ImmutableArray<BinaryFunctionBounds>>(
            () => [.. EhFrameReader.Parse(this).Fdes.Select(fde => new BinaryFunctionBounds(fde.StartAddress, fde.EndAddress, fde.LsdaAddress))]);
    }

    public BinaryFormat Format => BinaryFormat.Elf;

    public BinaryArchitecture Architecture => Machine switch
    {
        ElfMachine.Arm => BinaryArchitecture.Arm32,
        ElfMachine.AArch64 => BinaryArchitecture.AArch64,
        ElfMachine.X86 => BinaryArchitecture.X86,
        ElfMachine.X64 => BinaryArchitecture.X64,
        ElfMachine.RiscV => Class == ElfClass.Elf64 ? BinaryArchitecture.RiscV64 : BinaryArchitecture.RiscV32,
        _ => BinaryArchitecture.Unknown
    };

    public string SourceName { get; }

    public ElfClass Class { get; }

    public ElfMachine Machine { get; }

    public int PointerSize => Class == ElfClass.Elf64 ? 8 : 4;

    public bool IsLittleEndian { get; }

    public ulong EntryPoint { get; }

    public ImmutableArray<ElfLoadSegment> LoadSegments { get; }

    public ElfLoadSegment? DynamicSegment { get; private set; }

    public ElfLoadSegment? EhFrameHeaderSegment { get; private set; }

    public ElfLoadSegment? RelroSegment { get; private set; }

    public ImmutableArray<ElfSection> Sections { get; }

    ImmutableArray<BinarySectionRange> IBinaryImage.Sections => _sectionRanges;

    public ImmutableArray<BinaryMemoryRange> MemoryRanges => _memoryRanges;

    public ImmutableArray<BinaryMemoryRange> ReadableMemoryRanges =>
        [.. _memoryRanges.Where(range => range.IsReadable)];

    public ImmutableArray<BinaryMemoryRange> ExecutableMemoryRanges =>
        [.. _memoryRanges.Where(range => range.IsExecutable)];

    public ImmutableArray<BinarySymbol> Exports => _exports;

    public ImmutableArray<BinarySymbol> Imports => _imports;

    public IEnumerable<ulong> RelocatedSlotAddresses => _relocationsByOffset.Keys;

    public IEnumerable<ulong> RelocationAddresses => RelocatedSlotAddresses;

    public DiagnosticBag Diagnostics { get; }

    public BinarySectionRange? FindNamedSection(string name)
    {
        var section = FindSection(name);
        return section is null
            ? null
            : new BinarySectionRange(
                section.Name,
                section.Address,
                section.Size,
                IsReadable: (section.Flags & 0x2UL) != 0,
                IsWritable: (section.Flags & 0x1UL) != 0,
                IsExecutable: (section.Flags & 0x4UL) != 0,
                IsNoBits: section.Type == ElfSectionType.NoBits);
    }

    public ImmutableArray<BinarySymbol> Symbols => _binarySymbols;

    public bool IsReadableVirtualAddress(ulong virtualAddress) =>
        _memoryRanges.Any(range => range.IsReadable && range.ContainsMemoryAddress(virtualAddress));

    public bool IsExecutableVirtualAddress(ulong virtualAddress) =>
        _memoryRanges.Any(range => range.IsExecutable && range.ContainsMemoryAddress(virtualAddress));

    public bool HasRelocation(ulong address) =>
        _relocationsByOffset.ContainsKey(address) || _importsByGotSlot.ContainsKey(address);

    public bool HasRelocationAt(ulong address) => HasRelocation(address);

    public bool TryFindSymbol(string name, out BinarySymbol? symbol, bool allowLeadingUnderscore = true) =>
        BinaryImageSupport.TryFindSymbol(_binarySymbols, name, out symbol, allowLeadingUnderscore);

    public ImmutableArray<BinaryFunctionBounds> EnumerateFunctionBounds() => _functionBounds.Value;

    public bool TryGetFunctionUnwindBounds(ulong address, out BinaryFunctionBounds bounds) =>
        BinaryImageSupport.TryGetFunctionUnwindBounds(EnumerateFunctionBounds(), address, out bounds);

    public IEnumerable<ulong> EnumerateFunctionStarts() =>
        EnumerateFunctionBounds().Select(item => item.StartAddress).Distinct();

    private void BuildBinaryViews()
    {
        _memoryRanges =
        [
            .. LoadSegments.Select(seg => new BinaryMemoryRange(
                seg.VirtualAddress,
                seg.FileOffset,
                seg.FileSize,
                seg.MemorySize,
                seg.IsReadable,
                seg.IsWritable,
                seg.IsExecutable))
        ];

        _sectionRanges =
        [
            .. Sections.Select(section => new BinarySectionRange(
                section.Name,
                section.Address,
                section.Size,
                IsReadable: (section.Flags & 0x2UL) != 0,
                IsWritable: (section.Flags & 0x1UL) != 0,
                IsExecutable: (section.Flags & 0x4UL) != 0,
                IsNoBits: section.Type == ElfSectionType.NoBits))
        ];

        var seen = new HashSet<(string Name, ulong Value, ushort SectionIndex)>();
        var syms = ImmutableArray.CreateBuilder<BinarySymbol>();
        foreach (var s in _dynamicSymbols.Concat(_staticSymbols))
        {
            if (seen.Add((s.Name, s.Value, s.SectionIndex)))
            {
                syms.Add(new BinarySymbol(s.Name, s.Value, s.Size, IsImported: s.SectionIndex == 0, RawName: s.Name));
            }
        }

        _binarySymbols = syms.ToImmutable();
        _exports =
        [
            .. _binarySymbols.Where(s => !string.IsNullOrEmpty(s.Name) && !s.IsImported && s.VirtualAddress != 0)
        ];
        _imports =
        [
            .. _binarySymbols.Where(s => !string.IsNullOrEmpty(s.Name) && s.IsImported)
        ];
    }

    public static ElfImage Load(string path)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(path);
        // 读进来的数组只归这个映像，不再复制：大镜像上那是又一个上百 MB 的临时数组。
        return new ElfImage(File.ReadAllBytes(path), Path.GetFullPath(path));
    }

    public static ElfImage Parse(ReadOnlyMemory<byte> data, string sourceName = "<memory>") =>
        new(data.ToArray(), sourceName);

    public ElfSection? FindSection(string name)
    {
        ArgumentNullException.ThrowIfNull(name);
        return Sections.FirstOrDefault(section =>
            string.Equals(section.Name, name, StringComparison.Ordinal));
    }

    public ReadOnlyMemory<byte> ReadSection(ElfSection section)
    {
        ArgumentNullException.ThrowIfNull(section);
        if (section.Type == ElfSectionType.NoBits)
        {
            throw new InvalidDataException($"节 {section.Name} 是 SHT_NOBITS，没有文件内容。");
        }

        return _view.SliceMemory(section.FileOffset, section.Size, $"节 {section.Name}");
    }

    public ReadOnlyMemory<byte> ReadFileBytes(ulong fileOffset, int size)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(size);
        return _view.SliceMemory(fileOffset, checked((ulong)size), "文件读取");
    }

    public ReadOnlyMemory<byte> ReadBytes(ulong virtualAddress, int size)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(size);
        if (!TryMapVirtualRange(virtualAddress, checked((ulong)size), out var offset))
        {
            throw new InvalidDataException(
                $"虚拟地址范围 0x{virtualAddress:X}+0x{size:X} 不在同一文件映射 PT_LOAD 段内。");
        }

        return _view.SliceMemory(offset, checked((ulong)size), "虚拟地址读取");
    }

    public bool TryReadBytes(ulong virtualAddress, int size, out ReadOnlyMemory<byte> bytes)
    {
        if (size < 0 || !TryMapVirtualRange(virtualAddress, checked((ulong)size), out var offset))
        {
            bytes = ReadOnlyMemory<byte>.Empty;
            return false;
        }

        bytes = _view.SliceMemory(offset, checked((ulong)size), "虚拟地址读取");
        return true;
    }

    public uint ReadUInt32(ulong virtualAddress) =>
        _view.U32(MapVirtualRange(virtualAddress, 4), "虚拟地址 u32");

    public ulong ReadUInt64(ulong virtualAddress) =>
        _view.U64(MapVirtualRange(virtualAddress, 8), "虚拟地址 u64");

    public ulong ReadPointer(ulong virtualAddress) =>
        PointerSize == 8 ? ReadUInt64(virtualAddress) : ReadUInt32(virtualAddress);

    public bool TryReadUInt32(ulong virtualAddress, out uint value)
    {
        if (!TryMapVirtualRange(virtualAddress, 4, out var offset))
        {
            value = 0;
            return false;
        }

        value = _view.U32(offset, "虚拟地址 u32");
        return true;
    }

    public bool TryReadUInt64(ulong virtualAddress, out ulong value)
    {
        if (!TryMapVirtualRange(virtualAddress, 8, out var offset))
        {
            value = 0;
            return false;
        }

        value = _view.U64(offset, "虚拟地址 u64");
        return true;
    }

    public string ReadCString(ulong virtualAddress, int maximumBytes = 4096)
    {
        var segment = LoadSegments.FirstOrDefault(item => item.ContainsFileAddress(virtualAddress));
        if (segment is null)
        {
            throw new InvalidDataException($"字符串地址 0x{virtualAddress:X} 不在文件映射 PT_LOAD 段内。");
        }

        var offset = checked(segment.FileOffset + (virtualAddress - segment.VirtualAddress));
        var end = checked(segment.FileOffset + segment.FileSize);
        return _view.ReadUtf8CString(offset, end, maximumBytes, "ELF C 字符串");
    }

    public bool TryReadCString(ulong virtualAddress, out string? value, int maximumBytes = 4096)
    {
        // 判定同 ReadCString，但不靠异常：registration 发现按重定位逐条试模块名，读不成的成千上万。
        var segment = LoadSegments.FirstOrDefault(item => item.ContainsFileAddress(virtualAddress));
        if (segment is null)
        {
            value = null;
            return false;
        }

        var offset = checked(segment.FileOffset + (virtualAddress - segment.VirtualAddress));
        var end = checked(segment.FileOffset + segment.FileSize);
        return _view.TryReadUtf8CString(offset, end, maximumBytes, out value);
    }

    public bool TryVirtualAddressToFileOffset(ulong virtualAddress, out ulong fileOffset) =>
        TryMapVirtualRange(virtualAddress, 1, out fileOffset);

    public bool TryFileOffsetToVirtualAddress(ulong fileOffset, out ulong virtualAddress)
    {
        foreach (var segment in LoadSegments)
        {
            if (!segment.ContainsFileOffset(fileOffset))
            {
                continue;
            }

            virtualAddress = checked(segment.VirtualAddress + (fileOffset - segment.FileOffset));
            return true;
        }

        virtualAddress = 0;
        return false;
    }

    public bool IsReadOnlyVirtualAddress(ulong virtualAddress)
    {
        if (RelroSegment is { } relro && relro.ContainsMemoryAddress(virtualAddress))
        {
            return true;
        }

        var segment = LoadSegments.FirstOrDefault(item => item.ContainsMemoryAddress(virtualAddress));
        return segment is not null && segment.IsReadable && !segment.IsWritable;
    }

    private void ValidateIdentification()
    {
        var ident = _view.Slice(0, 16, "ELF e_ident");
        if (!ident[..4].SequenceEqual("\u007FELF"u8))
        {
            throw new InvalidDataException("文件 magic 不是 ELF。");
        }

        if (ident[4] != (byte)ElfClass.Elf32 && ident[4] != (byte)ElfClass.Elf64)
        {
            throw new InvalidDataException($"不支持的 ELF class：{ident[4]}。");
        }

        if (ident[5] is not (1 or 2))
        {
            throw new InvalidDataException($"不支持的 ELF EI_DATA={ident[5]}。");
        }

        if (ident[6] != 1)
        {
            throw new InvalidDataException($"ELF identification version 非 1：{ident[6]}。");
        }
    }

    private void ValidateHeaderVersion()
    {
        var version = _view.U32(20, "ELF e_version");
        if (version != 1)
        {
            throw new InvalidDataException($"ELF header version 非 1：{version}。");
        }
    }

    private static ElfMachine ParseMachine(ushort value) =>
        value switch
        {
            (ushort)ElfMachine.X86 => ElfMachine.X86,
            (ushort)ElfMachine.Arm => ElfMachine.Arm,
            (ushort)ElfMachine.AArch64 => ElfMachine.AArch64,
            (ushort)ElfMachine.X64 => ElfMachine.X64,
            (ushort)ElfMachine.RiscV => ElfMachine.RiscV,
            _ => throw new InvalidDataException($"不支持的 ELF machine：{value}。")
        };

    private void ValidateMachineClass()
    {
        var valid = Machine switch
        {
            ElfMachine.Arm or ElfMachine.X86 => Class == ElfClass.Elf32,
            ElfMachine.AArch64 or ElfMachine.X64 => Class == ElfClass.Elf64,
            ElfMachine.RiscV => Class is ElfClass.Elf32 or ElfClass.Elf64,
            _ => false
        };
        if (!valid)
        {
            throw new InvalidDataException($"ELF machine {Machine} 与 {Class} 不匹配。");
        }
    }

    private HeaderLayout ReadHeaderLayout()
    {
        var is64 = Class == ElfClass.Elf64;
        var minimumHeaderSize = is64 ? 64 : 52;
        var headerSize = _view.U16(is64 ? 52UL : 40UL, "ELF e_ehsize");
        if (headerSize < minimumHeaderSize)
        {
            throw new InvalidDataException($"ELF header 太短：{headerSize}，至少需要 {minimumHeaderSize}。");
        }

        var programOffset = is64 ? _view.U64(32, "ELF e_phoff") : _view.U32(28, "ELF e_phoff");
        var sectionOffset = is64 ? _view.U64(40, "ELF e_shoff") : _view.U32(32, "ELF e_shoff");
        var programEntrySize = _view.U16(is64 ? 54UL : 42UL, "ELF e_phentsize");
        int programCount = _view.U16(is64 ? 56UL : 44UL, "ELF e_phnum");
        var sectionEntrySize = _view.U16(is64 ? 58UL : 46UL, "ELF e_shentsize");
        int sectionCount = _view.U16(is64 ? 60UL : 48UL, "ELF e_shnum");
        int namesIndex = _view.U16(is64 ? 62UL : 50UL, "ELF e_shstrndx");

        // ELF 规范扩展编号（PN_XNUM / SHN_XINDEX / e_shnum==0）：真实计数存放在第 0 个 section header 里。
        var needsExtended = programCount == ushort.MaxValue
            || namesIndex == ushort.MaxValue
            || (sectionOffset != 0 && sectionCount == 0);
        if (needsExtended)
        {
            var minShEnt = is64 ? 64 : 40;
            if (sectionOffset == 0 || sectionEntrySize < minShEnt)
            {
                throw new InvalidDataException("ELF 声明了扩展节/段编号，但缺少合法的第 0 个 section header。");
            }

            var sh0 = ReadRawSection(sectionOffset);
            if (sectionCount == 0)
            {
                sectionCount = checked((int)sh0.Size);
            }

            if (programCount == ushort.MaxValue)
            {
                programCount = checked((int)sh0.Info);
            }

            if (namesIndex == ushort.MaxValue)
            {
                namesIndex = checked((int)sh0.Link);
            }
        }

        if (sectionCount == 0 && namesIndex != 0)
        {
            throw new InvalidDataException("没有 section header 时 e_shstrndx 必须为零。");
        }

        var entryPoint = is64 ? _view.U64(24, "ELF e_entry") : _view.U32(24, "ELF e_entry");
        return new HeaderLayout(
            entryPoint,
            programOffset,
            programEntrySize,
            programCount,
            sectionOffset,
            sectionEntrySize,
            sectionCount,
            namesIndex);
    }
}
