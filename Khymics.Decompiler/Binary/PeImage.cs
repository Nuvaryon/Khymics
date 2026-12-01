using System.Collections.Immutable;
using System.Text;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Binary;

/// <summary>
/// Windows PE32 / PE32+（<c>GameAssembly.dll</c>）原生镜像解析器，实现 <see cref="IBinaryImage"/>：
/// 支持 DOS/NT 头、节表 VA/RVA↔文件偏移映射、导出表、导入表（IAT）与基址重定位表。
/// </summary>
public sealed class PeImage : IBinaryImage
{
    private readonly LittleEndianView _view;
    private readonly ImmutableArray<PeSection> _sections;
    private readonly Dictionary<ulong, string> _importsByIatSlot = [];
    private readonly Dictionary<ulong, ulong> _relocatedPointers = [];
    private readonly ImmutableArray<BinarySymbol> _symbols;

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
            sections.Add(new PeSection(name, ImageBase + vAddr, vSize, rawOff, rawSize, chars));
        }

        _sections = sections.MoveToImmutable();

        var symbols = ImmutableArray.CreateBuilder<BinarySymbol>();
        if (dataDirCount > 0 && dataDirOffset + 8 <= opt + optionalHeaderSize)
        {
            ParseExports(_view.U32(dataDirOffset, "Export RVA"), _view.U32(dataDirOffset + 4, "Export Size"), symbols);
        }

        if (dataDirCount > 1 && dataDirOffset + 16 <= opt + optionalHeaderSize)
        {
            ParseImports(_view.U32(dataDirOffset + 8, "Import RVA"), _view.U32(dataDirOffset + 12, "Import Size"), symbols);
        }

        if (dataDirCount > 5 && dataDirOffset + 48 <= opt + optionalHeaderSize)
        {
            ParseBaseRelocations(_view.U32(dataDirOffset + 40, "Reloc RVA"), _view.U32(dataDirOffset + 44, "Reloc Size"));
        }

        _symbols = symbols.ToImmutable();
    }

    public BinaryFormat Format => BinaryFormat.Pe;

    public BinaryArchitecture Architecture { get; }

    public string SourceName { get; }

    public int PointerSize { get; }

    public ulong ImageBase { get; }

    public ulong EntryPoint { get; }

    public DiagnosticBag Diagnostics { get; }

    public ImmutableArray<BinarySymbol> Symbols => _symbols;

    public static PeImage Load(string path) => new(File.ReadAllBytes(path), Path.GetFullPath(path));

    public static PeImage Parse(ReadOnlyMemory<byte> data, string sourceName = "<memory>") => new(data.ToArray(), sourceName);

    public ReadOnlyMemory<byte> ReadBytes(ulong virtualAddress, int size)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(size);
        if (!TryMapRange(virtualAddress, checked((ulong)size), out var offset))
        {
            throw new InvalidDataException($"PE 虚拟地址 0x{virtualAddress:X}+0x{size:X} 不在任何节文件映射内。");
        }

        return _view.SliceMemory(offset, checked((ulong)size), "PE 读取");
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

    public ulong ReadRelocatedPointer(ulong virtualAddress) =>
        TryGetRelocationTarget(virtualAddress, out var target)
            ? target
            : TryReadPointer(virtualAddress, out var value) ? value : 0;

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

    public bool TryGetRelocationTarget(ulong address, out ulong target) =>
        _relocatedPointers.TryGetValue(address, out target);

    public bool TryGetImportForGotSlot(ulong address, out string? symbol) =>
        _importsByIatSlot.TryGetValue(address, out symbol);

    public BinarySectionRange? FindNamedSection(string name)
    {
        var section = _sections.FirstOrDefault(s => string.Equals(s.Name, name, StringComparison.Ordinal));
        return section is null
            ? null
            : new BinarySectionRange(section.Name, section.VirtualAddress, section.MappedSize, section.IsReadable, section.IsWritable, section.IsExecutable);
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
            if (ord >= numFunctions || !TryReadUInt32(ImageBase + funcsRva + (ulong)ord * 4, out var funcRva))
            {
                continue;
            }

            if (TryReadCString(ImageBase + nameRva, out var name) && !string.IsNullOrEmpty(name))
            {
                symbols.Add(new BinarySymbol(name, ImageBase + funcRva, 0, IsImported: false));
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
                    _importsByIatSlot[slotVa] = name;
                    symbols.Add(new BinarySymbol(name, slotVa, 0, IsImported: true));
                }
            }
        }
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
