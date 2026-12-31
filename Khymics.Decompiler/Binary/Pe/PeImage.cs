using System.Collections.Immutable;
using System.Text;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Binary;

/// <summary>
/// Windows PE32 / PE32+（<c>GameAssembly.dll</c>）原生镜像解析器，实现 <see cref="IBinaryImage"/>：
/// 支持 DOS/NT 头、节表 VA/RVA↔文件偏移映射、导出表（含 forwarder RVA）、导入表（IAT &amp; Delay-Load）、
/// <c>.pdata</c>（<c>RUNTIME_FUNCTION</c>）与基址重定位表。
/// </summary>
public sealed class PeImage : IBinaryImage
{
    private readonly LittleEndianView _view;
    private readonly ImmutableArray<PeSection> _sections;
    private readonly ImmutableArray<BinarySectionRange> _sectionRanges;
    private readonly ImmutableArray<BinaryMemoryRange> _memoryRanges;
    private readonly Dictionary<ulong, string> _importsByIatSlot = [];
    private readonly Dictionary<ulong, ulong> _relocatedPointers = [];
    private readonly ImmutableArray<BinarySymbol> _symbols;
    private readonly ImmutableArray<BinaryFunctionBounds> _runtimeFunctions;
    private readonly Lazy<ImmutableArray<BinaryFunctionBounds>> _functionBounds;

    private sealed record PeSection(
        string Name,
        ulong VirtualAddress,
        ulong VirtualSize,
        ulong RawOffset,
        ulong RawSize,
        uint Characteristics)
    {
        public bool IsReadable => (Characteristics & 0x40000000u) != 0;
        public bool IsWritable => (Characteristics & 0x80000000u) != 0;
        public bool IsExecutable => (Characteristics & 0x20000000u) != 0;
        public bool IsNoBits => RawSize == 0 && VirtualSize > 0;
        public ulong MappedSize => Math.Max(VirtualSize, RawSize);
    }

    private PeImage(byte[] data, string sourceName)
    {
        SourceName = sourceName;
        _view = new LittleEndianView(data);
        Diagnostics = new DiagnosticBag();

        if (_view.Length < 64 || _view.U16(0, "MZ") != 0x5A4D)
        {
            throw new InvalidDataException("文件 magic 不是 PE (MZ)。");
        }

        var peOffset = (ulong)_view.U32(0x3C, "e_lfanew");
        if (peOffset + 24 > (ulong)_view.Length || _view.U32(peOffset, "PE signature") != 0x00004550u)
        {
            throw new InvalidDataException("无效的 PE\\0\\0 签名。");
        }

        var coff = peOffset + 4;
        var machine = _view.U16(coff, "COFF Machine");
        Architecture = machine switch
        {
            0x014C => BinaryArchitecture.X86,
            0x8664 => BinaryArchitecture.X64,
            0x01C4 => BinaryArchitecture.Arm32,
            0xAA64 => BinaryArchitecture.AArch64,
            _ => BinaryArchitecture.Unknown
        };
        var sectionCount = _view.U16(coff + 2, "NumberOfSections");
        var optionalHeaderSize = _view.U16(coff + 16, "SizeOfOptionalHeader");
        var opt = coff + 20;
        var optMagic = _view.U16(opt, "OptionalHeader Magic");
        var isPe64 = optMagic switch
        {
            0x020B => true,
            0x010B => false,
            _ => throw new InvalidDataException($"不支持的 PE OptionalHeader magic：0x{optMagic:X4}。")
        };
        PointerSize = isPe64 ? 8 : 4;
        ImageBase = isPe64 ? _view.U64(opt + 24, "ImageBase") : _view.U32(opt + 28, "ImageBase");
        var entryRva = _view.U32(opt + 16, "AddressOfEntryPoint");
        EntryPoint = entryRva == 0 ? 0 : ImageBase + entryRva;

        var minOptionalHeader = isPe64 ? 112UL : 96UL;
        var dataDirOffset = opt + minOptionalHeader;
        var dataDirCount = optionalHeaderSize >= minOptionalHeader
            ? (isPe64 ? _view.U32(opt + 108, "NumberOfRvaAndSizes") : _view.U32(opt + 92, "NumberOfRvaAndSizes"))
            : 0u;

        var sectionTable = opt + optionalHeaderSize;
        var sections = ImmutableArray.CreateBuilder<PeSection>(sectionCount);
        var sectionRanges = ImmutableArray.CreateBuilder<BinarySectionRange>(sectionCount);
        var memoryRanges = ImmutableArray.CreateBuilder<BinaryMemoryRange>(sectionCount);
        for (var i = 0; i < sectionCount; i++)
        {
            var at = sectionTable + (ulong)i * 40;
            var nameBytes = _view.Slice(at, 8, "Section Name");
            var zero = nameBytes.IndexOf((byte)0);
            var name = Encoding.ASCII.GetString(zero < 0 ? nameBytes : nameBytes[..zero]);
            var vSize = _view.U32(at + 8, "VirtualSize");
            var vAddr = _view.U32(at + 12, "VirtualAddress");
            var rawSize = _view.U32(at + 16, "SizeOfRawData");
            var rawOff = _view.U32(at + 20, "PointerToRawData");
            var chars = _view.U32(at + 36, "Characteristics");
            var sec = new PeSection(name, ImageBase + vAddr, vSize, rawOff, rawSize, chars);
            sections.Add(sec);
            sectionRanges.Add(new BinarySectionRange(
                sec.Name,
                sec.VirtualAddress,
                sec.MappedSize,
                sec.IsReadable,
                sec.IsWritable,
                sec.IsExecutable,
                sec.IsNoBits));
            memoryRanges.Add(new BinaryMemoryRange(
                sec.VirtualAddress,
                sec.RawOffset,
                sec.RawSize,
                sec.MappedSize,
                sec.IsReadable,
                sec.IsWritable,
                sec.IsExecutable));
        }

        _sections = sections.MoveToImmutable();
        _sectionRanges = sectionRanges.MoveToImmutable();
        _memoryRanges = memoryRanges.MoveToImmutable();

        var symbols = ImmutableArray.CreateBuilder<BinarySymbol>();
        if (dataDirCount > 0 && dataDirOffset + 8 <= opt + optionalHeaderSize)
        {
            ParseExports(_view.U32(dataDirOffset, "Export RVA"), _view.U32(dataDirOffset + 4, "Export Size"), symbols);
        }

        if (dataDirCount > 1 && dataDirOffset + 16 <= opt + optionalHeaderSize)
        {
            ParseImports(_view.U32(dataDirOffset + 8, "Import RVA"), _view.U32(dataDirOffset + 12, "Import Size"), symbols);
        }

        if (dataDirCount > 3 && dataDirOffset + 32 <= opt + optionalHeaderSize)
        {
            _runtimeFunctions = ParseRuntimeFunctions(
                _view.U32(dataDirOffset + 24, "Exception RVA"),
                _view.U32(dataDirOffset + 28, "Exception Size"));
        }
        else
        {
            _runtimeFunctions = [];
        }

        if (dataDirCount > 5 && dataDirOffset + 48 <= opt + optionalHeaderSize)
        {
            ParseBaseRelocations(_view.U32(dataDirOffset + 40, "Reloc RVA"), _view.U32(dataDirOffset + 44, "Reloc Size"));
        }

        if (dataDirCount > 13 && dataDirOffset + 112 <= opt + optionalHeaderSize)
        {
            ParseDelayImports(_view.U32(dataDirOffset + 104, "DelayImport RVA"), _view.U32(dataDirOffset + 108, "DelayImport Size"), symbols);
        }

        _symbols = symbols.ToImmutable();
        _functionBounds = new Lazy<ImmutableArray<BinaryFunctionBounds>>(ComputeFunctionBounds);
    }

    public BinaryFormat Format => BinaryFormat.Pe;

    public BinaryArchitecture Architecture { get; }

    public string SourceName { get; }

    public int PointerSize { get; }

    public bool IsLittleEndian => true;

    public ulong ImageBase { get; }

    public ulong EntryPoint { get; }

    public DiagnosticBag Diagnostics { get; }

    public ImmutableArray<BinarySymbol> Symbols => _symbols;

    public ImmutableArray<BinarySymbol> Exports =>
        [.. _symbols.Where(symbol => !symbol.IsImported && (symbol.VirtualAddress != 0 || !string.IsNullOrEmpty(symbol.ForwarderName)))];

    public ImmutableArray<BinarySymbol> Imports =>
        [.. _symbols.Where(symbol => symbol.IsImported)];

    public ImmutableArray<BinaryMemoryRange> MemoryRanges => _memoryRanges;

    public ImmutableArray<BinaryMemoryRange> ReadableMemoryRanges =>
        [.. _memoryRanges.Where(range => range.IsReadable)];

    public ImmutableArray<BinaryMemoryRange> ExecutableMemoryRanges =>
        [.. _memoryRanges.Where(range => range.IsExecutable)];

    public ImmutableArray<BinarySectionRange> Sections => _sectionRanges;

    public ImmutableArray<BinaryFunctionBounds> RuntimeFunctions => _runtimeFunctions;

    public IEnumerable<ulong> RelocatedSlotAddresses =>
        _relocatedPointers.Keys.Concat(_importsByIatSlot.Keys).Distinct();

    public IEnumerable<ulong> RelocationAddresses => RelocatedSlotAddresses;

    public static PeImage Load(string path) => new(File.ReadAllBytes(path), Path.GetFullPath(path));

    public static PeImage Parse(ReadOnlyMemory<byte> data, string sourceName = "<memory>") => new(data.ToArray(), sourceName);

    public ReadOnlyMemory<byte> ReadFileBytes(ulong fileOffset, int size)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(size);
        return _view.SliceMemory(fileOffset, checked((ulong)size), "PE 文件读取");
    }

    public ReadOnlyMemory<byte> ReadBytes(ulong virtualAddress, int size)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(size);
        if (!TryMapRange(virtualAddress, checked((ulong)size), out var offset))
        {
            throw new InvalidDataException($"PE 虚拟地址 0x{virtualAddress:X}+0x{size:X} 不在任何节文件映射内。");
        }

        return _view.SliceMemory(offset, checked((ulong)size), "PE 读取");
    }

    public bool TryReadBytes(ulong virtualAddress, int size, out ReadOnlyMemory<byte> bytes)
    {
        if (size < 0 || !TryMapRange(virtualAddress, checked((ulong)size), out var offset))
        {
            bytes = ReadOnlyMemory<byte>.Empty;
            return false;
        }

        bytes = _view.SliceMemory(offset, checked((ulong)size), "PE 读取");
        return true;
    }

    public bool TryReadUInt32(ulong virtualAddress, out uint value)
    {
        if (!TryMapRange(virtualAddress, 4, out var offset))
        {
            value = 0;
            return false;
        }

        value = _view.U32(offset, "PE u32");
        return true;
    }

    public bool TryReadUInt64(ulong virtualAddress, out ulong value)
    {
        if (!TryMapRange(virtualAddress, 8, out var offset))
        {
            value = 0;
            return false;
        }

        value = _view.U64(offset, "PE u64");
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
            : throw new InvalidDataException($"无法读取 PE 指针 0x{virtualAddress:X}。");

    public bool TryReadRelocatedPointer(ulong virtualAddress, out ulong value)
    {
        if (TryGetRelocationTarget(virtualAddress, out value))
        {
            return true;
        }

        if (TryReadPointer(virtualAddress, out value))
        {
            return true;
        }

        // 已映射的零填充/BSS 区间（VirtualSize > RawSize）在运行时为零，未映射地址必须返回 false。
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
            : throw new InvalidDataException($"无法读取 PE 重定位指针 0x{virtualAddress:X}（不在任何已映射节内）。");

    public bool TryReadCString(ulong virtualAddress, out string? value, int maximumBytes = 4096)
    {
        foreach (var section in _sections)
        {
            if (virtualAddress >= section.VirtualAddress && virtualAddress - section.VirtualAddress < section.RawSize)
            {
                var off = section.RawOffset + (virtualAddress - section.VirtualAddress);
                var end = Math.Min((ulong)_view.Length, section.RawOffset + section.RawSize);
                return _view.TryReadUtf8CString(off, end, maximumBytes, out value);
            }
        }

        value = null;
        return false;
    }

    public bool TryVirtualAddressToFileOffset(ulong virtualAddress, out ulong fileOffset) =>
        TryMapRange(virtualAddress, 1, out fileOffset);

    public bool IsReadOnlyVirtualAddress(ulong virtualAddress) =>
        _sections.Any(s =>
            virtualAddress >= s.VirtualAddress
            && virtualAddress - s.VirtualAddress < s.MappedSize
            && s.IsReadable
            && !s.IsWritable);

    public bool HasRelocation(ulong address) =>
        _relocatedPointers.ContainsKey(address) || _importsByIatSlot.ContainsKey(address);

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
        _importsByIatSlot.TryGetValue(address, out symbol);

    public BinarySectionRange? FindNamedSection(string name)
    {
        var section = _sections.FirstOrDefault(s => string.Equals(s.Name, name, StringComparison.Ordinal));
        return section is null
            ? null
            : new BinarySectionRange(
                section.Name,
                section.VirtualAddress,
                section.MappedSize,
                section.IsReadable,
                section.IsWritable,
                section.IsExecutable,
                section.IsNoBits);
    }

    public ImmutableArray<BinaryFunctionBounds> EnumerateFunctionBounds() => _functionBounds.Value;

    public bool TryGetFunctionUnwindBounds(ulong address, out BinaryFunctionBounds bounds) =>
        BinaryImageSupport.TryGetFunctionUnwindBounds(EnumerateFunctionBounds(), address, out bounds);

    public IEnumerable<ulong> EnumerateFunctionStarts() =>
        EnumerateFunctionBounds().Select(item => item.StartAddress).Distinct();

    private ImmutableArray<BinaryFunctionBounds> ComputeFunctionBounds()
    {
        if (!_runtimeFunctions.IsDefaultOrEmpty)
        {
            return _runtimeFunctions;
        }

        if (FindNamedSection(".eh_frame") is not null)
        {
            return
            [
                .. EhFrameReader.Parse(this).Fdes
                    .Select(fde => new BinaryFunctionBounds(fde.StartAddress, fde.EndAddress, fde.LsdaAddress))
            ];
        }

        return [];
    }

    private bool IsMappedMemoryRange(ulong virtualAddress, ulong size)
    {
        foreach (var section in _sections)
        {
            if (virtualAddress < section.VirtualAddress)
            {
                continue;
            }

            var delta = virtualAddress - section.VirtualAddress;
            if (delta <= section.MappedSize && size <= section.MappedSize - delta)
            {
                return true;
            }
        }

        return false;
    }

    private bool TryMapRange(ulong virtualAddress, ulong size, out ulong fileOffset)
    {
        foreach (var section in _sections)
        {
            if (virtualAddress < section.VirtualAddress)
            {
                continue;
            }

            var delta = virtualAddress - section.VirtualAddress;
            if (delta > section.RawSize || size > section.RawSize - delta)
            {
                continue;
            }

            if (!SafeNumerics.TryAddUInt64(section.RawOffset, delta, out var off))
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

        fileOffset = 0;
        return false;
    }

    private void ParseExports(uint rva, uint size, ImmutableArray<BinarySymbol>.Builder symbols)
    {
        if (rva == 0 || size < 40 || !TryMapRange(ImageBase + rva, 40, out var dirOff))
        {
            return;
        }

        var numFunctions = _view.U32(dirOff + 20, "NumberOfFunctions");
        var numNames = _view.U32(dirOff + 24, "NumberOfNames");
        var funcsRva = _view.U32(dirOff + 28, "AddressOfFunctions");
        var namesRva = _view.U32(dirOff + 32, "AddressOfNames");
        var ordsRva = _view.U32(dirOff + 36, "AddressOfNameOrdinals");
        var limit = Math.Min(numNames, 200_000u);
        for (uint i = 0; i < limit; i++)
        {
            if (!TryReadUInt32(ImageBase + namesRva + i * 4, out var nameRva)
                || !TryMapRange(ImageBase + ordsRva + i * 2, 2, out var ordOff))
            {
                break;
            }

            var ord = _view.U16(ordOff, "Export ordinal");
            if (ord >= numFunctions || !TryReadUInt32(ImageBase + funcsRva + (ulong)ord * 4, out var funcRva) || funcRva == 0)
            {
                continue;
            }

            if (TryReadCString(ImageBase + nameRva, out var name) && !string.IsNullOrEmpty(name))
            {
                var isForwarder = (ulong)funcRva >= rva && (ulong)funcRva < (ulong)rva + size;
                if (isForwarder)
                {
                    TryReadCString(ImageBase + funcRva, out var forwarder);
                    symbols.Add(new BinarySymbol(name, VirtualAddress: 0, Size: 0, IsImported: false, ForwarderName: forwarder));
                }
                else
                {
                    symbols.Add(new BinarySymbol(name, ImageBase + funcRva, 0, IsImported: false));
                }
            }
        }
    }

    private void ParseImports(uint rva, uint size, ImmutableArray<BinarySymbol>.Builder symbols)
    {
        if (rva == 0 || size < 20)
        {
            return;
        }

        for (ulong delta = 0; delta + 20 <= size; delta += 20)
        {
            if (!TryMapRange(ImageBase + rva + delta, 20, out var descOff))
            {
                break;
            }

            var iltRva = _view.U32(descOff, "OriginalFirstThunk");
            var iatRva = _view.U32(descOff + 16, "FirstThunk");
            if (iltRva == 0 && iatRva == 0)
            {
                break;
            }

            var lookupRva = iltRva != 0 ? iltRva : iatRva;
            var stride = (ulong)PointerSize;
            var ordinalFlag = PointerSize == 8 ? 1UL << 63 : 1UL << 31;
            for (ulong idx = 0; idx < 65536; idx++)
            {
                if (!TryReadPointer(ImageBase + lookupRva + idx * stride, out var entry) || entry == 0)
                {
                    break;
                }

                if ((entry & ordinalFlag) != 0)
                {
                    continue;
                }

                var hintNameVa = ImageBase + (entry & 0x7FFFFFFFUL);
                if (TryReadCString(hintNameVa + 2, out var name) && !string.IsNullOrEmpty(name))
                {
                    var slotVa = ImageBase + iatRva + idx * stride;
                    _importsByIatSlot.TryAdd(slotVa, name);
                    symbols.Add(new BinarySymbol(name, slotVa, 0, IsImported: true));
                }
            }
        }
    }

    private void ParseDelayImports(uint rva, uint size, ImmutableArray<BinarySymbol>.Builder symbols)
    {
        if (rva == 0 || size < 32)
        {
            return;
        }

        var stride = (ulong)PointerSize;
        var ordinalFlag = PointerSize == 8 ? 1UL << 63 : 1UL << 31;
        for (ulong delta = 0; delta + 32 <= size; delta += 32)
        {
            if (!TryMapRange(ImageBase + rva + delta, 32, out var descOff))
            {
                break;
            }

            var grAttrs = _view.U32(descOff, "ImgDelayDescr.grAttrs");
            var szName = _view.U32(descOff + 4, "ImgDelayDescr.szName");
            var pIat = _view.U32(descOff + 12, "ImgDelayDescr.pIAT");
            var pInt = _view.U32(descOff + 16, "ImgDelayDescr.pINT");
            if (szName == 0 && pIat == 0 && pInt == 0)
            {
                break;
            }

            var isRva = (grAttrs & 1u) != 0;
            var lookupVa = isRva ? ImageBase + pInt : pInt;
            var iatBaseVa = isRva ? ImageBase + pIat : pIat;
            if (lookupVa == 0 || iatBaseVa == 0)
            {
                continue;
            }

            for (ulong idx = 0; idx < 65536; idx++)
            {
                if (!TryReadPointer(lookupVa + idx * stride, out var entry) || entry == 0)
                {
                    break;
                }

                if ((entry & ordinalFlag) != 0)
                {
                    continue;
                }

                var hintNameVa = isRva ? ImageBase + (entry & 0x7FFFFFFFUL) : entry;
                if (TryReadCString(hintNameVa + 2, out var name) && !string.IsNullOrEmpty(name))
                {
                    var slotVa = iatBaseVa + idx * stride;
                    _importsByIatSlot.TryAdd(slotVa, name);
                    symbols.Add(new BinarySymbol(name, slotVa, 0, IsImported: true));
                }
            }
        }
    }

    private ImmutableArray<BinaryFunctionBounds> ParseRuntimeFunctions(uint rva, uint size)
    {
        if (rva == 0 || size == 0)
        {
            return [];
        }

        var bounds = ImmutableArray.CreateBuilder<BinaryFunctionBounds>();
        if (Architecture == BinaryArchitecture.X64)
        {
            for (ulong delta = 0; delta + 12 <= size; delta += 12)
            {
                if (!TryMapRange(ImageBase + rva + delta, 12, out var off))
                {
                    break;
                }

                var beginRva = _view.U32(off, "RUNTIME_FUNCTION.BeginAddress");
                var endRva = _view.U32(off + 4, "RUNTIME_FUNCTION.EndAddress");
                var unwindRva = _view.U32(off + 8, "RUNTIME_FUNCTION.UnwindInfoAddress");
                if (beginRva == 0 && endRva == 0)
                {
                    continue;
                }

                if (endRva > beginRva)
                {
                    bounds.Add(new BinaryFunctionBounds(
                        ImageBase + beginRva,
                        ImageBase + endRva,
                        UnwindInfoAddress: unwindRva != 0 ? ImageBase + unwindRva : null));
                }
            }
        }
        else if (Architecture is BinaryArchitecture.AArch64 or BinaryArchitecture.Arm32)
        {
            var unitBytes = Architecture == BinaryArchitecture.AArch64 ? 4UL : 2UL;
            for (ulong delta = 0; delta + 8 <= size; delta += 8)
            {
                if (!TryMapRange(ImageBase + rva + delta, 8, out var off))
                {
                    break;
                }

                var rawBegin = _view.U32(off, "RUNTIME_FUNCTION.BeginAddress");
                var unwindData = _view.U32(off + 4, "RUNTIME_FUNCTION.UnwindData");
                if (rawBegin == 0 && unwindData == 0)
                {
                    continue;
                }

                var beginRva = Architecture == BinaryArchitecture.Arm32 ? (rawBegin & ~1u) : rawBegin;
                var flag = unwindData & 3u;
                ulong lenBytes = 0;
                ulong? unwindVa = null;
                if (flag is 1 or 2)
                {
                    lenBytes = ((unwindData >> 2) & 0x7FFu) * unitBytes;
                }
                else
                {
                    var xdataRva = unwindData & ~3u;
                    if (xdataRva != 0)
                    {
                        unwindVa = ImageBase + xdataRva;
                        if (TryReadUInt32(unwindVa.Value, out var xdata0))
                        {
                            lenBytes = (xdata0 & 0x3FFFFu) * unitBytes;
                        }
                    }
                }

                if (lenBytes > 0)
                {
                    bounds.Add(new BinaryFunctionBounds(
                        ImageBase + beginRva,
                        ImageBase + beginRva + lenBytes,
                        UnwindInfoAddress: unwindVa));
                }
            }
        }

        return [.. bounds.OrderBy(item => item.StartAddress)];
    }

    private void ParseBaseRelocations(uint rva, uint size)
    {
        if (rva == 0 || size < 8)
        {
            return;
        }

        ulong pos = 0;
        while (pos + 8 <= size)
        {
            if (!TryMapRange(ImageBase + rva + pos, 8, out var blockOff))
            {
                break;
            }

            var pageRva = _view.U32(blockOff, "Reloc PageRVA");
            var blockSize = _view.U32(blockOff + 4, "Reloc BlockSize");
            if (blockSize < 8 || pos + blockSize > size)
            {
                break;
            }

            var count = (blockSize - 8) / 2;
            for (uint i = 0; i < count; i++)
            {
                if (!TryMapRange(ImageBase + rva + pos + 8 + i * 2, 2, out var entryOff))
                {
                    break;
                }

                var entry = _view.U16(entryOff, "Reloc Entry");
                var kind = entry >> 12;
                var off = entry & 0x0FFFu;
                // IMAGE_REL_BASED_HIGHLOW (3) / IMAGE_REL_BASED_DIR64 (10)
                if (kind is 3 or 10)
                {
                    var slotVa = ImageBase + pageRva + off;
                    if (TryReadPointer(slotVa, out var target))
                    {
                        _relocatedPointers[slotVa] = target;
                    }
                }
            }

            pos += blockSize;
        }
    }
}
