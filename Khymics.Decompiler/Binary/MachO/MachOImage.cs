using System.Buffers.Binary;
using System.Collections.Immutable;
using System.Text;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Binary;

/// <summary>
/// iOS / macOS Mach-O（32/64 位、LE/BE）与 Fat / Fat64 Universal（<c>UnityFramework</c>）镜像解析器，
/// 实现 <see cref="IBinaryImage"/>：支持 <c>LC_SEGMENT(_64)</c>、<c>LC_SYMTAB</c>、<c>LC_DYSYMTAB</c>、
/// <c>LC_DYLD_CHAINED_FIXUPS</c>、<c>LC_DYLD_INFO(_ONLY)</c>、<c>LC_FUNCTION_STARTS</c>、<c>LC_MAIN</c> 与 <c>LC_UNIXTHREAD</c>。
/// </summary>
public sealed class MachOImage : IBinaryImage
{
    private const uint Magic64Le = 0xFEEDFACFu;
    private const uint Magic32Le = 0xFEEDFACEu;
    private const uint Magic64Be = 0xCFFAEDFEu;
    private const uint Magic32Be = 0xCEFAEDFEu;
    private const uint FatMagicBe = 0xCAFEBABEu;
    private const uint Fat64MagicBe = 0xCAFEBABFu;

    private const uint LcSegment = 0x01u;
    private const uint LcSymtab = 0x02u;
    private const uint LcUnixThread = 0x05u;
    private const uint LcDysymtab = 0x0Bu;
    private const uint LcSegment64 = 0x19u;
    private const uint LcDyldInfo = 0x22u;
    private const uint LcDyldInfoOnly = 0x80000022u;
    private const uint LcFunctionStarts = 0x26u;
    private const uint LcMain = 0x80000028u;
    private const uint LcDyldChainedFixups = 0x80000034u;

    private const uint CpuTypeArm64 = 0x0100000Cu;
    private const uint CpuTypeArm64_32 = 0x0200000Cu;
    private const uint CpuTypeX64 = 0x01000007u;
    private const uint CpuTypeArm = 0x0000000Cu;
    private const uint CpuTypeX86 = 0x00000007u;

    private readonly EndianView _view;
    private readonly ImmutableArray<MachOSegment> _segments;
    private readonly ImmutableArray<MachOSectionInfo> _machOSections;
    private readonly ImmutableArray<BinarySectionRange> _sections;
    private readonly ImmutableArray<BinaryMemoryRange> _memoryRanges;
    private readonly ImmutableArray<BinarySymbol> _symbols;
    private readonly Dictionary<ulong, ulong> _relocatedPointers = [];
    private readonly Dictionary<ulong, string> _importsByGotSlot = [];
    private readonly ImmutableArray<ulong> _functionStarts;
    private readonly Lazy<ImmutableArray<BinaryFunctionBounds>> _functionBounds;

    private sealed record MachOSegment(
        string Name,
        ulong VirtualAddress,
        ulong VirtualSize,
        ulong FileOffset,
        ulong FileSize,
        uint InitProt)
    {
        public bool IsReadable => (InitProt & 1u) != 0;
        public bool IsWritable => (InitProt & 2u) != 0;
        public bool IsExecutable => (InitProt & 4u) != 0;
    }

    private sealed record MachOSectionInfo(
        string Name,
        string SegmentName,
        ulong VirtualAddress,
        ulong Size,
        uint Flags,
        uint Reserved1,
        uint Reserved2,
        uint FileOffset = 0);

    private MachOImage(byte[] raw, string sourceName, BinaryArchitecture preferredArchitecture)
    {
        SourceName = sourceName;
        Diagnostics = new DiagnosticBag();

        var slice = UnwrapFatSlice(raw, preferredArchitecture);
        if (slice.Length < 28)
        {
            throw new InvalidDataException("Mach-O 文件太短，无法解析头部。");
        }

        var magicLe = BinaryPrimitives.ReadUInt32LittleEndian(slice.AsSpan(0, 4));
        bool isLittleEndian;
        int headerSize;
        switch (magicLe)
        {
            case Magic64Le:
                isLittleEndian = true;
                PointerSize = 8;
                headerSize = 32;
                break;
            case Magic32Le:
                isLittleEndian = true;
                PointerSize = 4;
                headerSize = 28;
                break;
            case Magic64Be:
                isLittleEndian = false;
                PointerSize = 8;
                headerSize = 32;
                break;
            case Magic32Be:
                isLittleEndian = false;
                PointerSize = 4;
                headerSize = 28;
                break;
            default:
                throw new InvalidDataException($"不支持的 Mach-O magic：0x{magicLe:X8}。");
        }

        if (slice.Length < headerSize)
        {
            throw new InvalidDataException($"Mach-O 头部被截断：需要 {headerSize} 字节。");
        }

        _view = new EndianView(slice, isLittleEndian);
        IsLittleEndian = isLittleEndian;

        var cpuType = _view.U32(4, "cputype");
        Architecture = MapCpuType(cpuType);
        var ncmds = _view.U32(16, "ncmds");
        var sizeofcmds = _view.U32(20, "sizeofcmds");

        var segments = ImmutableArray.CreateBuilder<MachOSegment>();
        var machOSections = ImmutableArray.CreateBuilder<MachOSectionInfo>();
        var sections = ImmutableArray.CreateBuilder<BinarySectionRange>();
        var memoryRanges = ImmutableArray.CreateBuilder<BinaryMemoryRange>();

        ulong cmdOffset = (ulong)headerSize;
        var cmdEnd = Math.Min((ulong)_view.Length, (ulong)headerSize + sizeofcmds);
        ulong textVmAddr = 0;
        ulong mainEntryOffset = 0;
        ulong unixThreadEntry = 0;
        (uint SymOff, uint NSyms, uint StrOff, uint StrSize)? symtab = null;
        (uint IndirectSymOff, uint NIndirectSyms)? dysymtab = null;
        (uint DataOff, uint DataSize)? functionStartsCmd = null;
        (uint DataOff, uint DataSize)? chainedFixupsCmd = null;
        (uint RebaseOff, uint RebaseSize, uint BindOff, uint BindSize, uint WeakBindOff, uint WeakBindSize, uint LazyBindOff, uint LazyBindSize)? dyldInfoCmd = null;

        for (uint i = 0; i < ncmds && cmdOffset + 8 <= cmdEnd; i++)
        {
            var cmd = _view.U32(cmdOffset, "load_command.cmd");
            var cmdSize = _view.U32(cmdOffset + 4, "load_command.cmdsize");
            if (cmdSize < 8 || cmdOffset + cmdSize > cmdEnd)
            {
                break;
            }

            if (cmd == LcSegment64 && cmdSize >= 72)
            {
                var segName = ReadFixedAscii(cmdOffset + 8, 16);
                var vmAddr = _view.U64(cmdOffset + 24, "vmaddr");
                var vmSize = _view.U64(cmdOffset + 32, "vmsize");
                var fileOff = _view.U64(cmdOffset + 40, "fileoff");
                var fileSize = _view.U64(cmdOffset + 48, "filesize");
                var initProt = _view.U32(cmdOffset + 60, "initprot");
                var nsects = _view.U32(cmdOffset + 64, "nsects");
                var seg = new MachOSegment(segName, vmAddr, vmSize, fileOff, fileSize, initProt);
                segments.Add(seg);
                memoryRanges.Add(new BinaryMemoryRange(vmAddr, fileOff, fileSize, vmSize, seg.IsReadable, seg.IsWritable, seg.IsExecutable));
                if (segName == "__TEXT")
                {
                    textVmAddr = vmAddr;
                }

                var secOff = cmdOffset + 72;
                for (uint s = 0; s < nsects && secOff + 80 <= cmdOffset + cmdSize; s++, secOff += 80)
                {
                    var secName = ReadFixedAscii(secOff, 16);
                    var secSegName = ReadFixedAscii(secOff + 16, 16);
                    var secAddr = _view.U64(secOff + 32, "sect.addr");
                    var secSize = _view.U64(secOff + 40, "sect.size");
                    var secFileOff = _view.U32(secOff + 48, "sect.offset");
                    var secFlags = _view.U32(secOff + 64, "sect.flags");
                    var reserved1 = _view.U32(secOff + 68, "sect.reserved1");
                    var reserved2 = _view.U32(secOff + 72, "sect.reserved2");
                    var isZeroFill = (secFlags & 0xFFu) is 0x01u or 0x0Cu;
                    machOSections.Add(new MachOSectionInfo(secName, secSegName, secAddr, secSize, secFlags, reserved1, reserved2, secFileOff));
                    sections.Add(new BinarySectionRange(secName, secAddr, secSize, seg.IsReadable, seg.IsWritable, seg.IsExecutable, isZeroFill));
                }
            }
            else if (cmd == LcSegment && cmdSize >= 56)
            {
                var segName = ReadFixedAscii(cmdOffset + 8, 16);
                var vmAddr = _view.U32(cmdOffset + 24, "vmaddr");
                var vmSize = _view.U32(cmdOffset + 28, "vmsize");
                var fileOff = _view.U32(cmdOffset + 32, "fileoff");
                var fileSize = _view.U32(cmdOffset + 36, "filesize");
                var initProt = _view.U32(cmdOffset + 44, "initprot");
                var nsects = _view.U32(cmdOffset + 48, "nsects");
                var seg = new MachOSegment(segName, vmAddr, vmSize, fileOff, fileSize, initProt);
                segments.Add(seg);
                memoryRanges.Add(new BinaryMemoryRange(vmAddr, fileOff, fileSize, vmSize, seg.IsReadable, seg.IsWritable, seg.IsExecutable));
                if (segName == "__TEXT")
                {
                    textVmAddr = vmAddr;
                }

                var secOff = cmdOffset + 56;
                for (uint s = 0; s < nsects && secOff + 68 <= cmdOffset + cmdSize; s++, secOff += 68)
                {
                    var secName = ReadFixedAscii(secOff, 16);
                    var secSegName = ReadFixedAscii(secOff + 16, 16);
                    var secAddr = _view.U32(secOff + 32, "sect.addr");
                    var secSize = _view.U32(secOff + 36, "sect.size");
                    var secFileOff = _view.U32(secOff + 40, "sect.offset");
                    var secFlags = _view.U32(secOff + 56, "sect.flags");
                    var reserved1 = _view.U32(secOff + 60, "sect.reserved1");
                    var reserved2 = _view.U32(secOff + 64, "sect.reserved2");
                    var isZeroFill = (secFlags & 0xFFu) is 0x01u or 0x0Cu;
                    machOSections.Add(new MachOSectionInfo(secName, secSegName, secAddr, secSize, secFlags, reserved1, reserved2, secFileOff));
                    sections.Add(new BinarySectionRange(secName, secAddr, secSize, seg.IsReadable, seg.IsWritable, seg.IsExecutable, isZeroFill));
                }
            }
            else if (cmd == LcSymtab && cmdSize >= 24)
            {
                symtab = (
                    _view.U32(cmdOffset + 8, "symoff"),
                    _view.U32(cmdOffset + 12, "nsyms"),
                    _view.U32(cmdOffset + 16, "stroff"),
                    _view.U32(cmdOffset + 20, "strsize"));
            }
            else if (cmd == LcDysymtab && cmdSize >= 64)
            {
                dysymtab = (
                    _view.U32(cmdOffset + 56, "indirectsymoff"),
                    _view.U32(cmdOffset + 60, "nindirectsyms"));
            }
            else if (cmd == LcMain && cmdSize >= 16)
            {
                mainEntryOffset = _view.U64(cmdOffset + 8, "entryoff");
            }
            else if (cmd == LcUnixThread && cmdSize >= 16 && unixThreadEntry == 0)
            {
                unixThreadEntry = ParseUnixThreadEntryPoint(cmdOffset, cmdSize);
            }
            else if (cmd == LcFunctionStarts && cmdSize >= 16)
            {
                functionStartsCmd = (
                    _view.U32(cmdOffset + 8, "function_starts.dataoff"),
                    _view.U32(cmdOffset + 12, "function_starts.datasize"));
            }
            else if (cmd == LcDyldChainedFixups && cmdSize >= 16)
            {
                chainedFixupsCmd = (
                    _view.U32(cmdOffset + 8, "chained_fixups.dataoff"),
                    _view.U32(cmdOffset + 12, "chained_fixups.datasize"));
            }
            else if (cmd is LcDyldInfo or LcDyldInfoOnly && cmdSize >= 48)
            {
                dyldInfoCmd = (
                    _view.U32(cmdOffset + 8, "rebase_off"),
                    _view.U32(cmdOffset + 12, "rebase_size"),
                    _view.U32(cmdOffset + 16, "bind_off"),
                    _view.U32(cmdOffset + 20, "bind_size"),
                    _view.U32(cmdOffset + 24, "weak_bind_off"),
                    _view.U32(cmdOffset + 28, "weak_bind_size"),
                    _view.U32(cmdOffset + 32, "lazy_bind_off"),
                    _view.U32(cmdOffset + 36, "lazy_bind_size"));
            }

            cmdOffset += cmdSize;
        }

        _segments = segments.ToImmutable();
        _machOSections = machOSections.ToImmutable();
        _sections = sections.ToImmutable();
        _memoryRanges = memoryRanges.ToImmutable();

        if (textVmAddr == 0 && _segments.Length > 0)
        {
            textVmAddr = _segments[0].VirtualAddress;
        }

        EntryPoint = mainEntryOffset != 0 ? textVmAddr + mainEntryOffset : unixThreadEntry;

        var symbols = ImmutableArray.CreateBuilder<BinarySymbol>();
        var symtabNamesByIndex = new List<string?>();
        if (symtab is { } st && st.SymOff < (ulong)_view.Length && st.StrOff < (ulong)_view.Length)
        {
            var strEnd = Math.Min((ulong)_view.Length, (ulong)st.StrOff + st.StrSize);
            var nlistSize = PointerSize == 8 ? 16UL : 12UL;
            var limit = Math.Min(st.NSyms, 500_000u);
            for (uint i = 0; i < limit; i++)
            {
                var nlistOff = (ulong)st.SymOff + (ulong)i * nlistSize;
                if (nlistOff + nlistSize > (ulong)_view.Length)
                {
                    break;
                }

                var strx = _view.U32(nlistOff, "n_strx");
                var nType = _view.U8(nlistOff + 4, "n_type");
                var nValue = PointerSize == 8
                    ? _view.U64(nlistOff + 8, "n_value")
                    : _view.U32(nlistOff + 8, "n_value");

                string? name = null;
                if (strx != 0)
                {
                    var strPos = (ulong)st.StrOff + strx;
                    if (strPos < strEnd)
                    {
                        _view.TryReadUtf8CString(strPos, strEnd, 4096, out name);
                    }
                }

                symtabNamesByIndex.Add(name);

                if (strx == 0 || (nType & 0xE0) != 0 || string.IsNullOrEmpty(name))
                {
                    continue;
                }

                // N_UNDF == 0x00（N_TYPE 掩码 0x0E）；外部导入符号在带预绑定或延迟桩时 n_value 可非零。
                var isImported = (nType & 0x0E) == 0;
                symbols.Add(new BinarySymbol(name, nValue, 0, IsImported: isImported, RawName: name));
            }
        }

        _symbols = symbols.ToImmutable();

        if (dysymtab is { } dt)
        {
            ParseIndirectSymbols(dt.IndirectSymOff, dt.NIndirectSyms, symtabNamesByIndex);
        }

        if (dyldInfoCmd is { } di)
        {
            ParseDyldInfo(di);
        }

        if (chainedFixupsCmd is { } cf)
        {
            ParseChainedFixups(cf.DataOff, cf.DataSize, textVmAddr);
        }

        _functionStarts = functionStartsCmd is { } fs
            ? ParseFunctionStarts(fs.DataOff, fs.DataSize, textVmAddr)
            : [];
        _functionBounds = new Lazy<ImmutableArray<BinaryFunctionBounds>>(ComputeFunctionBounds);
    }

    public BinaryFormat Format => BinaryFormat.MachO;

    public BinaryArchitecture Architecture { get; }

    public string SourceName { get; }

    public int PointerSize { get; }

    public bool IsLittleEndian { get; }

    public ulong EntryPoint { get; }

    public DiagnosticBag Diagnostics { get; }

    public ImmutableArray<BinarySymbol> Symbols => _symbols;

    public ImmutableArray<BinarySymbol> Exports =>
        [.. _symbols.Where(symbol => !symbol.IsImported && symbol.VirtualAddress != 0)];

    public ImmutableArray<BinarySymbol> Imports =>
        [.. _symbols.Where(symbol => symbol.IsImported)];

    public ImmutableArray<BinaryMemoryRange> MemoryRanges => _memoryRanges;

    public ImmutableArray<BinaryMemoryRange> ReadableMemoryRanges =>
        [.. _memoryRanges.Where(range => range.IsReadable)];

    public ImmutableArray<BinaryMemoryRange> ExecutableMemoryRanges =>
        [.. _memoryRanges.Where(range => range.IsExecutable)];

    public ImmutableArray<BinarySectionRange> Sections => _sections;

    public IEnumerable<ulong> RelocatedSlotAddresses =>
        _relocatedPointers.Keys.Concat(_importsByGotSlot.Keys).Distinct();

    public IEnumerable<ulong> RelocationAddresses => RelocatedSlotAddresses;

    public static MachOImage Load(string path) =>
        Load(path, BinaryArchitecture.Unknown);

    public static MachOImage Load(string path, BinaryArchitecture preferredArchitecture)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(path);
        return new MachOImage(File.ReadAllBytes(path), Path.GetFullPath(path), preferredArchitecture);
    }

    public static MachOImage Parse(ReadOnlyMemory<byte> data, string sourceName = "<memory>") =>
        Parse(data, sourceName, BinaryArchitecture.Unknown);

    public static MachOImage Parse(
        ReadOnlyMemory<byte> data,
        string sourceName,
        BinaryArchitecture preferredArchitecture) =>
        new(data.ToArray(), sourceName, preferredArchitecture);

    public ReadOnlyMemory<byte> ReadFileBytes(ulong fileOffset, int size)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(size);
        return _view.SliceMemory(fileOffset, checked((ulong)size), "Mach-O 文件读取");
    }

    public ReadOnlyMemory<byte> ReadBytes(ulong virtualAddress, int size)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(size);
        if (!TryMapRange(virtualAddress, checked((ulong)size), out var offset))
        {
            throw new InvalidDataException($"Mach-O 虚拟地址 0x{virtualAddress:X}+0x{size:X} 不在任何段文件映射内。");
        }

        return _view.SliceMemory(offset, checked((ulong)size), "Mach-O 读取");
    }

    public bool TryReadBytes(ulong virtualAddress, int size, out ReadOnlyMemory<byte> bytes)
    {
        if (size < 0 || !TryMapRange(virtualAddress, checked((ulong)size), out var offset))
        {
            bytes = ReadOnlyMemory<byte>.Empty;
            return false;
        }

        bytes = _view.SliceMemory(offset, checked((ulong)size), "Mach-O 读取");
        return true;
    }

    public bool TryReadUInt32(ulong virtualAddress, out uint value)
    {
        if (!TryMapRange(virtualAddress, 4, out var offset))
        {
            value = 0;
            return false;
        }

        value = _view.U32(offset, "Mach-O u32");
        return true;
    }

    public bool TryReadUInt64(ulong virtualAddress, out ulong value)
    {
        if (!TryMapRange(virtualAddress, 8, out var offset))
        {
            value = 0;
            return false;
        }

        value = _view.U64(offset, "Mach-O u64");
        return true;
    }

    public bool TryReadPointer(ulong virtualAddress, out ulong value)
    {
        if (PointerSize == 8)
        {
            return TryReadUInt64(virtualAddress, out value);
        }

        if (TryReadUInt32(virtualAddress, out var lo))
        {
            value = lo;
            return true;
        }

        value = 0;
        return false;
    }

    public ulong ReadPointer(ulong virtualAddress) =>
        TryReadPointer(virtualAddress, out var value)
            ? value
            : throw new InvalidDataException($"无法读取 Mach-O 指针 0x{virtualAddress:X}。");

    public bool TryReadRelocatedPointer(ulong virtualAddress, out ulong value)
    {
        if (TryGetRelocationTarget(virtualAddress, out value))
        {
            return true;
        }

        // Chained bind 槽在盘面上编码了导入 ordinal 与 tag 位，绝不能把带标签的原始字直接当静态地址返回。
        if (_importsByGotSlot.ContainsKey(virtualAddress))
        {
            value = 0;
            return true;
        }

        if (TryReadPointer(virtualAddress, out value))
        {
            return true;
        }

        if (IsMappedMemoryRange(virtualAddress, (ulong)PointerSize))
        {
            value = 0;
            return true;
        }

        value = 0;
        return false;
    }

    public ulong ReadRelocatedPointer(ulong virtualAddress) =>
        TryReadRelocatedPointer(virtualAddress, out var value)
            ? value
            : throw new InvalidDataException($"无法读取 Mach-O 重定位指针 0x{virtualAddress:X}（不在任何段内）。");

    public bool TryReadCString(ulong virtualAddress, out string? value, int maximumBytes = 4096)
    {
        foreach (var seg in _segments)
        {
            if (virtualAddress >= seg.VirtualAddress && virtualAddress - seg.VirtualAddress < seg.FileSize)
            {
                var off = seg.FileOffset + (virtualAddress - seg.VirtualAddress);
                var end = Math.Min((ulong)_view.Length, seg.FileOffset + seg.FileSize);
                return _view.TryReadUtf8CString(off, end, maximumBytes, out value);
            }
        }

        value = null;
        return false;
    }

    public bool TryVirtualAddressToFileOffset(ulong virtualAddress, out ulong fileOffset) =>
        TryMapRange(virtualAddress, 1, out fileOffset);

    public bool IsReadOnlyVirtualAddress(ulong virtualAddress) =>
        _segments.Any(s =>
            virtualAddress >= s.VirtualAddress
            && virtualAddress - s.VirtualAddress < s.VirtualSize
            && s.IsReadable
            && !s.IsWritable);

    public bool HasRelocation(ulong address) =>
        _relocatedPointers.ContainsKey(address) || _importsByGotSlot.ContainsKey(address);

    public bool HasRelocationAt(ulong address) => HasRelocation(address);

    public bool IsReadableVirtualAddress(ulong virtualAddress) =>
        _memoryRanges.Any(range => range.IsReadable && range.ContainsMemoryAddress(virtualAddress));

    public bool IsExecutableVirtualAddress(ulong virtualAddress) =>
        _memoryRanges.Any(range => range.IsExecutable && range.ContainsMemoryAddress(virtualAddress));

    public bool TryFindSymbol(string name, out BinarySymbol? symbol, bool allowLeadingUnderscore = true) =>
        BinaryImageSupport.TryFindSymbol(_symbols, name, out symbol, allowLeadingUnderscore);

    public bool TryGetRelocationTarget(ulong address, out ulong target) =>
        _relocatedPointers.TryGetValue(address, out target);

    public bool TryGetImportForGotSlot(ulong address, out string? symbol) =>
        _importsByGotSlot.TryGetValue(address, out symbol);

    public BinarySectionRange? FindNamedSection(string name) =>
        _sections.FirstOrDefault(s => string.Equals(s.Name, name, StringComparison.Ordinal));

    public ImmutableArray<BinaryFunctionBounds> EnumerateFunctionBounds() => _functionBounds.Value;

    public bool TryGetFunctionUnwindBounds(ulong address, out BinaryFunctionBounds bounds) =>
        BinaryImageSupport.TryGetFunctionUnwindBounds(EnumerateFunctionBounds(), address, out bounds);

    public IEnumerable<ulong> EnumerateFunctionStarts() =>
        EnumerateFunctionBounds().Select(b => b.StartAddress).Distinct();

    private ImmutableArray<BinaryFunctionBounds> ComputeFunctionBounds()
    {
        var ehFdes = FindNamedSection("__eh_frame") is not null
            ? EhFrameReader.Parse(this).Fdes
            : [];

        if (_functionStarts.IsDefaultOrEmpty)
        {
            return [.. ehFdes.Select(f => new BinaryFunctionBounds(f.StartAddress, f.EndAddress, f.LsdaAddress))];
        }

        var lsdaByStart = new Dictionary<ulong, EhFrameFde>();
        foreach (var fde in ehFdes)
        {
            lsdaByStart.TryAdd(fde.StartAddress, fde);
        }

        var textSec = FindNamedSection("__text");
        var textSeg = _segments.FirstOrDefault(s => s.Name == "__TEXT");
        var defaultEnd = textSec is not null && textSec.Size > 0
            ? checked(textSec.VirtualAddress + textSec.Size)
            : textSeg is not null
                ? checked(textSeg.VirtualAddress + textSeg.VirtualSize)
                : 0UL;

        var result = ImmutableArray.CreateBuilder<BinaryFunctionBounds>(_functionStarts.Length);
        var coveredStarts = new HashSet<ulong>();
        for (var i = 0; i < _functionStarts.Length; i++)
        {
            var start = _functionStarts[i];
            var end = i + 1 < _functionStarts.Length
                ? _functionStarts[i + 1]
                : (lsdaByStart.TryGetValue(start, out var fdeForLast)
                    ? fdeForLast.EndAddress
                    : defaultEnd);
            if (end <= start)
            {
                continue;
            }

            lsdaByStart.TryGetValue(start, out var fde);
            coveredStarts.Add(start);
            result.Add(new BinaryFunctionBounds(start, end, fde?.LsdaAddress));
        }

        foreach (var fde in ehFdes)
        {
            if (coveredStarts.Add(fde.StartAddress))
            {
                result.Add(new BinaryFunctionBounds(fde.StartAddress, fde.EndAddress, fde.LsdaAddress));
            }
        }

        return [.. result.OrderBy(item => item.StartAddress)];
    }

    private ulong ParseUnixThreadEntryPoint(ulong cmdOffset, ulong cmdSize)
    {
        var flavor = _view.U32(cmdOffset + 8, "thread.flavor");
        var stateOffset = cmdOffset + 16;
        if (Architecture == BinaryArchitecture.AArch64 && flavor == 6 && stateOffset + 264 <= cmdOffset + cmdSize)
        {
            return _view.U64(stateOffset + 256, "ARM_THREAD_STATE64.pc");
        }

        if (Architecture == BinaryArchitecture.X64 && flavor == 4 && stateOffset + 136 <= cmdOffset + cmdSize)
        {
            return _view.U64(stateOffset + 128, "x86_THREAD_STATE64.rip");
        }

        if (Architecture == BinaryArchitecture.Arm32 && flavor == 1 && stateOffset + 64 <= cmdOffset + cmdSize)
        {
            return _view.U32(stateOffset + 60, "ARM_THREAD_STATE.pc");
        }

        if (Architecture == BinaryArchitecture.X86 && flavor == 1 && stateOffset + 44 <= cmdOffset + cmdSize)
        {
            return _view.U32(stateOffset + 40, "x86_THREAD_STATE32.eip");
        }

        return 0;
    }

    private ImmutableArray<ulong> ParseFunctionStarts(uint dataOff, uint dataSize, ulong textVmAddr)
    {
        if (dataSize == 0 || (ulong)dataOff > (ulong)_view.Length || dataSize > (ulong)_view.Length - dataOff)
        {
            return [];
        }

        var span = _view.Slice(dataOff, dataSize, "LC_FUNCTION_STARTS");
        var cursor = 0;
        var current = textVmAddr;
        var starts = new List<ulong>();
        while (cursor < span.Length)
        {
            var delta = ReadUleb128(span, ref cursor);
            if (delta == 0)
            {
                break;
            }

            current = checked(current + delta);
            starts.Add(current);
        }

        return [.. starts.Distinct().Order()];
    }

    private void ParseIndirectSymbols(uint indirectSymOff, uint nIndirectSyms, List<string?> symtabNamesByIndex)
    {
        if (nIndirectSyms == 0 || symtabNamesByIndex.Count == 0 || (ulong)indirectSymOff >= (ulong)_view.Length)
        {
            return;
        }

        var maxEntries = Math.Min(nIndirectSyms, (uint)(((ulong)_view.Length - indirectSymOff) / 4));
        foreach (var sec in _machOSections)
        {
            var secType = sec.Flags & 0xFFu;
            ulong stride;
            if (secType is 0x06u or 0x07u) // S_NON_LAZY_SYMBOL_POINTERS / S_LAZY_SYMBOL_POINTERS
            {
                stride = (ulong)PointerSize;
            }
            else if (secType == 0x08u) // S_SYMBOL_STUBS
            {
                stride = sec.Reserved2 > 0
                    ? sec.Reserved2
                    : (Architecture == BinaryArchitecture.X64 ? 6UL : 12UL);
            }
            else
            {
                continue;
            }

            if (stride == 0 || sec.Size < stride)
            {
                continue;
            }

            var count = sec.Size / stride;
            for (ulong j = 0; j < count; j++)
            {
                var indIdx = sec.Reserved1 + j;
                if (indIdx >= maxEntries)
                {
                    break;
                }

                var symIdx = _view.U32(indirectSymOff + indIdx * 4, "indirectsym");
                // INDIRECT_SYMBOL_LOCAL (0x80000000) / INDIRECT_SYMBOL_ABS (0x40000000)
                if ((symIdx & 0xC0000000u) != 0 || symIdx >= (uint)symtabNamesByIndex.Count)
                {
                    continue;
                }

                var name = symtabNamesByIndex[(int)symIdx];
                if (!string.IsNullOrEmpty(name))
                {
                    _importsByGotSlot.TryAdd(sec.VirtualAddress + j * stride, name);
                }
            }
        }
    }

    private void ParseDyldInfo((uint RebaseOff, uint RebaseSize, uint BindOff, uint BindSize, uint WeakBindOff, uint WeakBindSize, uint LazyBindOff, uint LazyBindSize) info)
    {
        if (info.RebaseSize > 0 && (ulong)info.RebaseOff + info.RebaseSize <= (ulong)_view.Length)
        {
            ExecuteRebaseOpcodes(_view.Slice(info.RebaseOff, info.RebaseSize, "LC_DYLD_INFO rebase"));
        }

        if (info.BindSize > 0 && (ulong)info.BindOff + info.BindSize <= (ulong)_view.Length)
        {
            ExecuteBindOpcodes(_view.Slice(info.BindOff, info.BindSize, "LC_DYLD_INFO bind"), isLazy: false);
        }

        if (info.WeakBindSize > 0 && (ulong)info.WeakBindOff + info.WeakBindSize <= (ulong)_view.Length)
        {
            ExecuteBindOpcodes(_view.Slice(info.WeakBindOff, info.WeakBindSize, "LC_DYLD_INFO weak_bind"), isLazy: false);
        }

        if (info.LazyBindSize > 0 && (ulong)info.LazyBindOff + info.LazyBindSize <= (ulong)_view.Length)
        {
            ExecuteBindOpcodes(_view.Slice(info.LazyBindOff, info.LazyBindSize, "LC_DYLD_INFO lazy_bind"), isLazy: true);
        }
    }

    private void ExecuteRebaseOpcodes(ReadOnlySpan<byte> opcodes)
    {
        var cursor = 0;
        var segIndex = 0;
        ulong segOffset = 0;
        var ptrSize = (ulong)PointerSize;

        while (cursor < opcodes.Length)
        {
            var rawOp = opcodes[cursor++];
            var opcode = rawOp & 0xF0;
            var imm = rawOp & 0x0F;
            switch (opcode)
            {
                case 0x00: // REBASE_OPCODE_DONE
                    return;
                case 0x10: // REBASE_OPCODE_SET_TYPE_IMM
                    break;
                case 0x20: // REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB
                    segIndex = imm;
                    segOffset = ReadUleb128(opcodes, ref cursor);
                    break;
                case 0x30: // REBASE_OPCODE_ADD_ADDR_ULEB
                    segOffset = unchecked(segOffset + ReadUleb128(opcodes, ref cursor));
                    break;
                case 0x40: // REBASE_OPCODE_ADD_ADDR_IMM_SCALED
                    segOffset = unchecked(segOffset + (ulong)imm * ptrSize);
                    break;
                case 0x50: // REBASE_OPCODE_DO_REBASE_IMM_TIMES
                    for (var i = 0; i < imm; i++)
                    {
                        RecordDyldRebase(segIndex, segOffset);
                        segOffset += ptrSize;
                    }
                    break;
                case 0x60: // REBASE_OPCODE_DO_REBASE_ULEB_TIMES
                {
                    var count = Math.Min(ReadUleb128(opcodes, ref cursor), 1_000_000UL);
                    for (ulong i = 0; i < count; i++)
                    {
                        RecordDyldRebase(segIndex, segOffset);
                        segOffset += ptrSize;
                    }
                    break;
                }
                case 0x70: // REBASE_OPCODE_DO_REBASE_ADD_ADDR_ULEB
                    RecordDyldRebase(segIndex, segOffset);
                    segOffset = unchecked(segOffset + ptrSize + ReadUleb128(opcodes, ref cursor));
                    break;
                case 0x80: // REBASE_OPCODE_DO_REBASE_ULEB_TIMES_SKIPPING_ULEB
                {
                    var count = Math.Min(ReadUleb128(opcodes, ref cursor), 1_000_000UL);
                    var skip = ReadUleb128(opcodes, ref cursor);
                    for (ulong i = 0; i < count; i++)
                    {
                        RecordDyldRebase(segIndex, segOffset);
                        segOffset = unchecked(segOffset + ptrSize + skip);
                    }
                    break;
                }
                default:
                    return;
            }
        }
    }

    private void RecordDyldRebase(int segIndex, ulong segOffset)
    {
        if ((uint)segIndex >= (uint)_segments.Length)
        {
            return;
        }

        var slotVa = checked(_segments[segIndex].VirtualAddress + segOffset);
        if (TryReadPointer(slotVa, out var target))
        {
            _relocatedPointers[slotVa] = target;
        }
    }

    private void ExecuteBindOpcodes(ReadOnlySpan<byte> opcodes, bool isLazy)
    {
        var cursor = 0;
        var segIndex = 0;
        ulong segOffset = 0;
        var symName = string.Empty;
        var ptrSize = (ulong)PointerSize;

        while (cursor < opcodes.Length)
        {
            var rawOp = opcodes[cursor++];
            var opcode = rawOp & 0xF0;
            var imm = rawOp & 0x0F;
            switch (opcode)
            {
                case 0x00: // BIND_OPCODE_DONE
                    if (!isLazy)
                    {
                        return;
                    }
                    break;
                case 0x10: // BIND_OPCODE_SET_DYLIB_ORDINAL_IMM
                case 0x30: // BIND_OPCODE_SET_DYLIB_SPECIAL_IMM
                case 0x50: // BIND_OPCODE_SET_TYPE_IMM
                    break;
                case 0x20: // BIND_OPCODE_SET_DYLIB_ORDINAL_ULEB
                    _ = ReadUleb128(opcodes, ref cursor);
                    break;
                case 0x40: // BIND_OPCODE_SET_SYMBOL_TRAILING_FLAGS_IMM
                    symName = ReadUtf8CString(opcodes, ref cursor);
                    break;
                case 0x60: // BIND_OPCODE_SET_ADDEND_SLEB
                    _ = ReadSleb128(opcodes, ref cursor);
                    break;
                case 0x70: // BIND_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB
                    segIndex = imm;
                    segOffset = ReadUleb128(opcodes, ref cursor);
                    break;
                case 0x80: // BIND_OPCODE_ADD_ADDR_ULEB
                    segOffset = unchecked(segOffset + ReadUleb128(opcodes, ref cursor));
                    break;
                case 0x90: // BIND_OPCODE_DO_BIND
                    RecordDyldBind(segIndex, segOffset, symName);
                    segOffset += ptrSize;
                    break;
                case 0xA0: // BIND_OPCODE_DO_BIND_ADD_ADDR_ULEB
                    RecordDyldBind(segIndex, segOffset, symName);
                    segOffset = unchecked(segOffset + ptrSize + ReadUleb128(opcodes, ref cursor));
                    break;
                case 0xB0: // BIND_OPCODE_DO_BIND_ADD_ADDR_IMM_SCALED
                    RecordDyldBind(segIndex, segOffset, symName);
                    segOffset = unchecked(segOffset + ptrSize + (ulong)imm * ptrSize);
                    break;
                case 0xC0: // BIND_OPCODE_DO_BIND_ULEB_TIMES_SKIPPING_ULEB
                {
                    var count = Math.Min(ReadUleb128(opcodes, ref cursor), 1_000_000UL);
                    var skip = ReadUleb128(opcodes, ref cursor);
                    for (ulong i = 0; i < count; i++)
                    {
                        RecordDyldBind(segIndex, segOffset, symName);
                        segOffset = unchecked(segOffset + ptrSize + skip);
                    }
                    break;
                }
                default:
                    return;
            }
        }
    }

    private void RecordDyldBind(int segIndex, ulong segOffset, string symName)
    {
        if (string.IsNullOrEmpty(symName) || (uint)segIndex >= (uint)_segments.Length)
        {
            return;
        }

        var slotVa = checked(_segments[segIndex].VirtualAddress + segOffset);
        _importsByGotSlot[slotVa] = symName;
    }

    private void ParseChainedFixups(uint dataOff, uint dataSize, ulong imageBase)
    {
        if (dataSize < 28 || (ulong)dataOff + dataSize > (ulong)_view.Length)
        {
            return;
        }

        var startsOffset = _view.U32(dataOff + 4, "chained.starts_offset");
        var importsOffset = _view.U32(dataOff + 8, "chained.imports_offset");
        var symbolsOffset = _view.U32(dataOff + 12, "chained.symbols_offset");
        var importsCount = Math.Min(_view.U32(dataOff + 16, "chained.imports_count"), 500_000u);
        var importsFormat = _view.U32(dataOff + 20, "chained.imports_format");
        var symbolsFormat = _view.U32(dataOff + 24, "chained.symbols_format");

        var dataEnd = (ulong)dataOff + dataSize;
        var symbolsBase = (ulong)dataOff + symbolsOffset;
        var importNames = new string?[importsCount];
        if (symbolsFormat == 0 && symbolsBase < dataEnd)
        {
            var entryStride = importsFormat switch
            {
                1 => 4UL,  // DYLD_CHAINED_IMPORT
                2 => 8UL,  // DYLD_CHAINED_IMPORT_ADDEND
                3 => 16UL, // DYLD_CHAINED_IMPORT_ADDEND64
                _ => 0UL
            };
            if (entryStride > 0)
            {
                var importsBase = (ulong)dataOff + importsOffset;
                for (uint i = 0; i < importsCount; i++)
                {
                    var off = importsBase + i * entryStride;
                    if (off + entryStride > dataEnd)
                    {
                        break;
                    }

                    uint nameOffset;
                    if (importsFormat is 1 or 2)
                    {
                        var val = _view.U32(off, "chained_import");
                        nameOffset = (val >> 9) & 0x7FFFFFu;
                    }
                    else
                    {
                        var val = _view.U64(off, "chained_import_64");
                        nameOffset = (uint)(val >> 32);
                    }

                    var strPos = symbolsBase + nameOffset;
                    if (strPos < dataEnd && _view.TryReadUtf8CString(strPos, dataEnd, 4096, out var sym))
                    {
                        importNames[i] = sym;
                    }
                }
            }
        }

        var startsBase = (ulong)dataOff + startsOffset;
        if (startsBase + 4 > dataEnd)
        {
            return;
        }

        var segCount = _view.U32(startsBase, "chained.seg_count");
        for (uint segIdx = 0; segIdx < segCount && segIdx < (uint)_segments.Length; segIdx++)
        {
            var segInfoPtrOff = startsBase + 4 + segIdx * 4;
            if (segInfoPtrOff + 4 > dataEnd)
            {
                break;
            }

            var segInfoRel = _view.U32(segInfoPtrOff, "chained.seg_info_offset");
            if (segInfoRel == 0)
            {
                continue;
            }

            var segInfoOff = startsBase + segInfoRel;
            if (segInfoOff + 22 > dataEnd)
            {
                continue;
            }

            var pageSize = _view.U16(segInfoOff + 4, "chained.page_size");
            var pointerFormat = _view.U16(segInfoOff + 6, "chained.pointer_format");
            var pageCount = _view.U16(segInfoOff + 20, "chained.page_count");
            if (pageSize == 0 || pageCount == 0)
            {
                continue;
            }

            if (pointerFormat is not (1 or 2 or 3 or 6 or 9 or 12))
            {
                Diagnostics.Warn(
                    "MACHO_CHAINED_FORMAT",
                    $"暂不支持的 LC_DYLD_CHAINED_FIXUPS pointer_format={pointerFormat}。",
                    _segments[(int)segIdx].VirtualAddress);
                continue;
            }

            var seg = _segments[(int)segIdx];
            var pageStartsOff = segInfoOff + 22;
            for (uint pageIdx = 0; pageIdx < pageCount; pageIdx++)
            {
                var psOff = pageStartsOff + pageIdx * 2;
                if (psOff + 2 > dataEnd)
                {
                    break;
                }

                var pageStart = _view.U16(psOff, "chained.page_start");
                if (pageStart == 0xFFFF) // DYLD_CHAINED_PTR_START_NONE
                {
                    continue;
                }

                var pageBaseVa = checked(seg.VirtualAddress + (ulong)pageIdx * pageSize);
                if ((pageStart & 0x8000) != 0) // DYLD_CHAINED_PTR_START_MULTI
                {
                    var subIdx = (uint)(pageStart & 0x7FFF);
                    for (var guard = 0; guard < 1024; guard++)
                    {
                        var subOff = pageStartsOff + (subIdx + (uint)guard) * 2;
                        if (subOff + 2 > dataEnd)
                        {
                            break;
                        }

                        var sub = _view.U16(subOff, "chained.page_start.multi");
                        WalkChainedFixupChain(seg, pageBaseVa + (uint)(sub & 0x7FFF), pointerFormat, imageBase, importNames);
                        if ((sub & 0x8000) != 0) // DYLD_CHAINED_PTR_START_LAST
                        {
                            break;
                        }
                    }
                }
                else
                {
                    WalkChainedFixupChain(seg, pageBaseVa + pageStart, pointerFormat, imageBase, importNames);
                }
            }
        }
    }

    private void WalkChainedFixupChain(
        MachOSegment seg,
        ulong slotVa,
        ushort pointerFormat,
        ulong imageBase,
        string?[] importNames)
    {
        var segEnd = seg.VirtualAddress + seg.FileSize;
        for (var step = 0; step < 65536 && slotVa >= seg.VirtualAddress && slotVa < segEnd; step++)
        {
            ulong nextStrideBytes;
            if (pointerFormat == 3) // DYLD_CHAINED_PTR_32
            {
                if (!TryReadUInt32(slotVa, out var raw32))
                {
                    break;
                }

                var isBind = (raw32 >> 31) != 0;
                var next = (raw32 >> 26) & 0x1Fu;
                nextStrideBytes = (ulong)next * 4UL;
                if (isBind)
                {
                    var ordinal = raw32 & 0xFFFFFu;
                    if (ordinal < (uint)importNames.Length && !string.IsNullOrEmpty(importNames[ordinal]))
                    {
                        _importsByGotSlot[slotVa] = importNames[ordinal]!;
                    }
                }
                else
                {
                    var target = raw32 & 0x3FFFFFFUL;
                    _relocatedPointers[slotVa] = target;
                }
            }
            else
            {
                if (!TryReadUInt64(slotVa, out var raw64))
                {
                    break;
                }

                if (pointerFormat is 2 or 6) // DYLD_CHAINED_PTR_64 / DYLD_CHAINED_PTR_64_OFFSET
                {
                    var isBind = ((raw64 >> 63) & 1UL) != 0;
                    var next = (raw64 >> 51) & 0xFFFUL;
                    nextStrideBytes = next * 4UL;
                    if (isBind)
                    {
                        var ordinal = raw64 & 0xFFFFFFUL;
                        if (ordinal < (ulong)importNames.Length && !string.IsNullOrEmpty(importNames[ordinal]))
                        {
                            _importsByGotSlot[slotVa] = importNames[ordinal]!;
                        }
                    }
                    else
                    {
                        var target = raw64 & 0xFFFFFFFFFUL;
                        var high8 = (raw64 >> 36) & 0xFFUL;
                        var resolved = pointerFormat == 6
                            ? imageBase + target
                            : (high8 << 56) | target;
                        _relocatedPointers[slotVa] = resolved;
                    }
                }
                else // ARM64E (1), ARM64E_USERLAND (9), ARM64E_USERLAND24 (12)
                {
                    var isAuth = ((raw64 >> 63) & 1UL) != 0;
                    var isBind = ((raw64 >> 62) & 1UL) != 0;
                    var next = (raw64 >> 51) & 0x7FFUL;
                    nextStrideBytes = next * (pointerFormat == 1 ? 8UL : 4UL);
                    if (isBind)
                    {
                        var ordinalMask = pointerFormat == 12 ? 0xFFFFFFUL : 0xFFFFUL;
                        var ordinal = raw64 & ordinalMask;
                        if (ordinal < (ulong)importNames.Length && !string.IsNullOrEmpty(importNames[ordinal]))
                        {
                            _importsByGotSlot[slotVa] = importNames[ordinal]!;
                        }
                    }
                    else if (isAuth)
                    {
                        var target = raw64 & 0xFFFFFFFFUL;
                        _relocatedPointers[slotVa] = imageBase + target;
                    }
                    else
                    {
                        var target = raw64 & 0x7FFFFFFFFFFUL;
                        var high8 = (raw64 >> 43) & 0xFFUL;
                        var resolved = pointerFormat == 1
                            ? (high8 << 56) | target
                            : (high8 << 56) | (imageBase + target);
                        _relocatedPointers[slotVa] = resolved;
                    }
                }
            }

            if (nextStrideBytes == 0)
            {
                break;
            }

            slotVa += nextStrideBytes;
        }
    }

    private bool IsMappedMemoryRange(ulong virtualAddress, ulong size)
    {
        foreach (var seg in _segments)
        {
            if (virtualAddress < seg.VirtualAddress)
            {
                continue;
            }

            var delta = virtualAddress - seg.VirtualAddress;
            if (delta <= seg.VirtualSize && size <= seg.VirtualSize - delta)
            {
                return true;
            }
        }

        return false;
    }

    private bool TryMapRange(ulong virtualAddress, ulong size, out ulong fileOffset)
    {
        foreach (var seg in _segments)
        {
            if (virtualAddress < seg.VirtualAddress)
            {
                continue;
            }

            var delta = virtualAddress - seg.VirtualAddress;
            if (delta > seg.FileSize || size > seg.FileSize - delta)
            {
                continue;
            }

            if (!SafeNumerics.TryAddUInt64(seg.FileOffset, delta, out var off))
            {
                continue;
            }

            var viewLen = (ulong)_view.Length;
            if (off <= viewLen && size <= viewLen - off)
            {
                fileOffset = off;
                return true;
            }
        }

        // 部分紧凑重排或独立节偏移的 Mach-O 镜像（如段 filesize 小于节虚拟偏移，节头显式给出 file offset）：
        // 按非零填充节的显式 FileOffset 兜底映射。
        foreach (var sec in _machOSections)
        {
            var isZeroFill = (sec.Flags & 0xFFu) is 0x01u or 0x0Cu;
            if (isZeroFill || sec.FileOffset == 0 || virtualAddress < sec.VirtualAddress)
            {
                continue;
            }

            var delta = virtualAddress - sec.VirtualAddress;
            if (delta > sec.Size || size > sec.Size - delta)
            {
                continue;
            }

            if (!SafeNumerics.TryAddUInt64(sec.FileOffset, delta, out var secOff))
            {
                continue;
            }

            var viewLen = (ulong)_view.Length;
            if (secOff <= viewLen && size <= viewLen - secOff)
            {
                fileOffset = secOff;
                return true;
            }
        }

        fileOffset = 0;
        return false;
    }

    private string ReadFixedAscii(ulong offset, int maxLen)
    {
        var bytes = _view.Slice(offset, (ulong)maxLen, "Mach-O fixed ascii");
        var zero = bytes.IndexOf((byte)0);
        return Encoding.ASCII.GetString(zero < 0 ? bytes : bytes[..zero]);
    }

    private static BinaryArchitecture MapCpuType(uint cpuType) =>
        cpuType switch
        {
            CpuTypeArm64 or CpuTypeArm64_32 => BinaryArchitecture.AArch64,
            CpuTypeX64 => BinaryArchitecture.X64,
            CpuTypeArm => BinaryArchitecture.Arm32,
            CpuTypeX86 => BinaryArchitecture.X86,
            _ => BinaryArchitecture.Unknown
        };

    private static ulong ReadUleb128(ReadOnlySpan<byte> data, ref int cursor)
    {
        ulong result = 0;
        var shift = 0;
        while (cursor < data.Length)
        {
            var b = data[cursor++];
            if (shift < 64)
            {
                result |= (ulong)(b & 0x7F) << shift;
            }

            shift += 7;
            if ((b & 0x80) == 0 || shift >= 70)
            {
                break;
            }
        }

        return result;
    }

    private static long ReadSleb128(ReadOnlySpan<byte> data, ref int cursor)
    {
        ulong result = 0;
        var shift = 0;
        byte b = 0;
        while (cursor < data.Length)
        {
            b = data[cursor++];
            if (shift < 64)
            {
                result |= (ulong)(b & 0x7F) << shift;
            }

            shift += 7;
            if ((b & 0x80) == 0 || shift >= 70)
            {
                break;
            }
        }

        if (shift < 64 && (b & 0x40) != 0)
        {
            result |= ulong.MaxValue << shift;
        }

        return unchecked((long)result);
    }

    private static string ReadUtf8CString(ReadOnlySpan<byte> data, ref int cursor)
    {
        if (cursor >= data.Length)
        {
            return string.Empty;
        }

        var rem = data[cursor..];
        var zero = rem.IndexOf((byte)0);
        if (zero < 0)
        {
            cursor = data.Length;
            return Encoding.UTF8.GetString(rem);
        }

        cursor += zero + 1;
        return Encoding.UTF8.GetString(rem[..zero]);
    }

    private static byte[] UnwrapFatSlice(byte[] raw, BinaryArchitecture preferredArchitecture)
    {
        if (raw.Length < 8)
        {
            return raw;
        }

        var magicBe = BinaryPrimitives.ReadUInt32BigEndian(raw.AsSpan(0, 4));
        if (magicBe != FatMagicBe && magicBe != Fat64MagicBe)
        {
            return raw;
        }

        var isFat64 = magicBe == Fat64MagicBe;
        var entrySize = isFat64 ? 32UL : 20UL;
        var nfat = BinaryPrimitives.ReadUInt32BigEndian(raw.AsSpan(4, 4));
        if (nfat is 0 or > 64)
        {
            return raw;
        }

        (ulong Offset, ulong Size, int Rank)? best = null;
        for (uint i = 0; i < nfat; i++)
        {
            var at = 8UL + i * entrySize;
            if (at + entrySize > (ulong)raw.Length)
            {
                break;
            }

            var cpu = BinaryPrimitives.ReadUInt32BigEndian(raw.AsSpan((int)at, 4));
            ulong offset;
            ulong size;
            if (isFat64)
            {
                offset = BinaryPrimitives.ReadUInt64BigEndian(raw.AsSpan((int)at + 8, 8));
                size = BinaryPrimitives.ReadUInt64BigEndian(raw.AsSpan((int)at + 16, 8));
            }
            else
            {
                offset = BinaryPrimitives.ReadUInt32BigEndian(raw.AsSpan((int)at + 8, 4));
                size = BinaryPrimitives.ReadUInt32BigEndian(raw.AsSpan((int)at + 12, 4));
            }

            if (size == 0 || offset > (ulong)raw.Length || size > (ulong)raw.Length - offset || size > int.MaxValue)
            {
                continue;
            }

            var arch = MapCpuType(cpu);
            if (preferredArchitecture != BinaryArchitecture.Unknown && arch == preferredArchitecture)
            {
                return raw.AsSpan((int)offset, (int)size).ToArray();
            }

            var rank = arch switch
            {
                BinaryArchitecture.AArch64 => 4,
                BinaryArchitecture.X64 => 3,
                BinaryArchitecture.Arm32 => 2,
                BinaryArchitecture.X86 => 1,
                _ => 0
            };
            if (best is null || rank > best.Value.Rank)
            {
                best = (offset, size, rank);
            }
        }

        return best is { } chosen
            ? raw.AsSpan((int)chosen.Offset, (int)chosen.Size).ToArray()
            : raw;
    }
}
