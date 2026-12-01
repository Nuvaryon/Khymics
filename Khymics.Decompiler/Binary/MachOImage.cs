using System.Buffers.Binary;
using System.Collections.Immutable;
using System.Text;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Binary;

/// <summary>
/// iOS / macOS Mach-O 64-bit 与 Fat Universal（<c>UnityFramework</c>）镜像解析器，实现 <see cref="IBinaryImage"/>：
/// 支持 Fat 切片挑选（优先 AArch64，次选 X64）、<c>LC_SEGMENT_64</c>、节表、<c>LC_SYMTAB</c> 与 <c>LC_MAIN</c>。
/// </summary>
public sealed class MachOImage : IBinaryImage
{
    private const uint Magic64 = 0xFEEDFACFu;
    private const uint FatMagicBe = 0xCAFEBABEu;
    private const uint FatMagicLe = 0xBEBAFECAu;
    private const uint LcSymtab = 0x02u;
    private const uint LcSegment64 = 0x19u;
    private const uint LcMain = 0x80000028u;
    private const uint CpuTypeArm64 = 0x0100000Cu;
    private const uint CpuTypeX64 = 0x01000007u;

    private readonly LittleEndianView _view;
    private readonly ImmutableArray<MachOSegment> _segments;
    private readonly ImmutableArray<BinarySectionRange> _sections;
    private readonly ImmutableArray<BinarySymbol> _symbols;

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

    private MachOImage(byte[] raw, string sourceName)
    {
        SourceName = sourceName;
        Diagnostics = new DiagnosticBag();

        var slice = UnwrapFatSlice(raw);
        _view = new LittleEndianView(slice);
        if (_view.Length < 32 || _view.U32(0, "Mach-O magic") != Magic64)
        {
            throw new InvalidDataException("当前 Mach-O 解析器仅接受 64 位 little-endian Mach-O（或含 64 位切片的 Fat 镜像）。");
        }

        var cpuType = _view.U32(4, "cputype");
        Architecture = cpuType switch
        {
            CpuTypeArm64 => BinaryArchitecture.AArch64,
            CpuTypeX64 => BinaryArchitecture.X64,
            _ => BinaryArchitecture.Unknown
        };
        var ncmds = _view.U32(16, "ncmds");
        var sizeofcmds = _view.U32(20, "sizeofcmds");

        var segments = ImmutableArray.CreateBuilder<MachOSegment>();
        var sections = ImmutableArray.CreateBuilder<BinarySectionRange>();
        var symbols = ImmutableArray.CreateBuilder<BinarySymbol>();

        ulong cmdOffset = 32;
        var cmdEnd = Math.Min((ulong)_view.Length, 32UL + sizeofcmds);
        ulong textVmAddr = 0;
        ulong mainEntryOffset = 0;
        (uint SymOff, uint NSyms, uint StrOff, uint StrSize)? symtab = null;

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
                if (segName == "__TEXT")
                {
                    textVmAddr = vmAddr;
                }

                var secOff = cmdOffset + 72;
                for (uint s = 0; s < nsects && secOff + 80 <= cmdOffset + cmdSize; s++, secOff += 80)
                {
                    var secName = ReadFixedAscii(secOff, 16);
                    var secAddr = _view.U64(secOff + 32, "sect.addr");
                    var secSize = _view.U64(secOff + 40, "sect.size");
                    sections.Add(new BinarySectionRange(secName, secAddr, secSize, seg.IsReadable, seg.IsWritable, seg.IsExecutable));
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
            else if (cmd == LcMain && cmdSize >= 16)
            {
                mainEntryOffset = _view.U64(cmdOffset + 8, "entryoff");
            }

            cmdOffset += cmdSize;
        }

        _segments = segments.ToImmutable();
        _sections = sections.ToImmutable();
        EntryPoint = mainEntryOffset != 0 ? textVmAddr + mainEntryOffset : 0;

        if (symtab is { } st && st.SymOff < (ulong)_view.Length && st.StrOff < (ulong)_view.Length)
        {
            var strEnd = Math.Min((ulong)_view.Length, (ulong)st.StrOff + st.StrSize);
            var limit = Math.Min(st.NSyms, 500_000u);
            for (uint i = 0; i < limit; i++)
            {
                var nlistOff = (ulong)st.SymOff + (ulong)i * 16;
                if (nlistOff + 16 > (ulong)_view.Length)
                {
                    break;
                }

                var strx = _view.U32(nlistOff, "n_strx");
                var nType = _view.U8(nlistOff + 4, "n_type");
                var nValue = _view.U64(nlistOff + 8, "n_value");
                if (strx == 0 || (nType & 0xE0) != 0)
                {
                    continue;
                }

                var strPos = (ulong)st.StrOff + strx;
                if (strPos < strEnd && _view.TryReadUtf8CString(strPos, strEnd, 4096, out var name) && !string.IsNullOrEmpty(name))
                {
                    symbols.Add(new BinarySymbol(name, nValue, 0, IsImported: nValue == 0));
                }
            }
        }

        _symbols = symbols.ToImmutable();
    }

    public BinaryFormat Format => BinaryFormat.MachO;

    public BinaryArchitecture Architecture { get; }

    public string SourceName { get; }

    public int PointerSize => 8;

    public ulong EntryPoint { get; }

    public DiagnosticBag Diagnostics { get; }

    public ImmutableArray<BinarySymbol> Symbols => _symbols;

    public static MachOImage Load(string path) => new(File.ReadAllBytes(path), Path.GetFullPath(path));

    public static MachOImage Parse(ReadOnlyMemory<byte> data, string sourceName = "<memory>") => new(data.ToArray(), sourceName);

    public ReadOnlyMemory<byte> ReadBytes(ulong virtualAddress, int size)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(size);
        if (!TryMapRange(virtualAddress, checked((ulong)size), out var offset))
        {
            throw new InvalidDataException($"Mach-O 虚拟地址 0x{virtualAddress:X}+0x{size:X} 不在任何 LC_SEGMENT_64 映射内。");
        }

        return _view.SliceMemory(offset, checked((ulong)size), "Mach-O 读取");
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

    public bool TryReadPointer(ulong virtualAddress, out ulong value) => TryReadUInt64(virtualAddress, out value);

    public ulong ReadPointer(ulong virtualAddress) =>
        TryReadUInt64(virtualAddress, out var value)
            ? value
            : throw new InvalidDataException($"无法读取 Mach-O 指针 0x{virtualAddress:X}。");

    public ulong ReadRelocatedPointer(ulong virtualAddress) =>
        TryReadUInt64(virtualAddress, out var value) ? value : 0;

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

    public bool TryGetRelocationTarget(ulong address, out ulong target)
    {
        target = 0;
        return false;
    }

    public bool TryGetImportForGotSlot(ulong address, out string? symbol)
    {
        symbol = null;
        return false;
    }

    public BinarySectionRange? FindNamedSection(string name) =>
        _sections.FirstOrDefault(s => string.Equals(s.Name, name, StringComparison.Ordinal));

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

        fileOffset = 0;
        return false;
    }

    private string ReadFixedAscii(ulong offset, int maxLen)
    {
        var bytes = _view.Slice(offset, (ulong)maxLen, "Mach-O fixed ascii");
        var zero = bytes.IndexOf((byte)0);
        return Encoding.ASCII.GetString(zero < 0 ? bytes : bytes[..zero]);
    }

    private static byte[] UnwrapFatSlice(byte[] raw)
    {
        if (raw.Length < 8)
        {
            return raw;
        }

        var magic = BinaryPrimitives.ReadUInt32LittleEndian(raw);
        if (magic != FatMagicLe && magic != FatMagicBe)
        {
            return raw;
        }

        var nfat = BinaryPrimitives.ReadUInt32BigEndian(raw.AsSpan(4, 4));
        (uint Offset, uint Size)? fallback = null;
        for (uint i = 0; i < nfat && 8 + (i + 1) * 20 <= (uint)raw.Length; i++)
        {
            var at = (int)(8 + i * 20);
            var cpu = BinaryPrimitives.ReadUInt32BigEndian(raw.AsSpan(at, 4));
            var offset = BinaryPrimitives.ReadUInt32BigEndian(raw.AsSpan(at + 8, 4));
            var size = BinaryPrimitives.ReadUInt32BigEndian(raw.AsSpan(at + 12, 4));
            if ((ulong)offset + size > (ulong)raw.Length)
            {
                continue;
            }

            if (cpu == CpuTypeArm64)
            {
                return raw.AsSpan((int)offset, (int)size).ToArray();
            }

            if (cpu == CpuTypeX64 || fallback is null)
            {
                fallback = (offset, size);
            }
        }

        return fallback is { } chosen
            ? raw.AsSpan((int)chosen.Offset, (int)chosen.Size).ToArray()
            : raw;
    }
}
