using System.Buffers.Binary;
using System.Collections.Immutable;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Binary;

public enum BinaryFormat
{
    Elf,
    Pe,
    MachO
}

public enum BinaryArchitecture
{
    Unknown = 0,
    Arm32,
    AArch64,
    X86,
    X64,
    RiscV32,
    RiscV64
}

public sealed record BinaryMemoryRange(
    ulong VirtualAddress,
    ulong FileOffset,
    ulong FileSize,
    ulong MemorySize,
    bool IsReadable,
    bool IsWritable,
    bool IsExecutable)
{
    public ulong VirtualSize => MemorySize;

    public bool ContainsMemoryAddress(ulong address) =>
        address >= VirtualAddress && address - VirtualAddress < MemorySize;

    public bool ContainsFileAddress(ulong address) =>
        address >= VirtualAddress && address - VirtualAddress < FileSize;
}

public sealed record BinaryFunctionBounds(
    ulong StartAddress,
    ulong EndAddress,
    ulong? LsdaAddress = null,
    ulong? UnwindInfoAddress = null)
{
    public bool Contains(ulong address) =>
        EndAddress > StartAddress
        && address >= StartAddress
        && address - StartAddress < (EndAddress - StartAddress);
}

public sealed record BinarySectionRange(
    string Name,
    ulong VirtualAddress,
    ulong Size,
    bool IsReadable,
    bool IsWritable,
    bool IsExecutable,
    bool IsNoBits = false);

public sealed record BinarySymbol(
    string Name,
    ulong VirtualAddress,
    ulong Size,
    bool IsImported = false,
    string? ForwarderName = null,
    string? RawName = null)
{
    public string NormalizedName =>
        Name.Length > 1 && Name[0] == '_' ? Name[1..] : Name;
}

public readonly record struct BinarySniffResult(
    BinaryFormat Format,
    BinaryArchitecture Architecture,
    int PointerSize,
    bool IsLittleEndian,
    bool IsFatContainer = false,
    ImmutableArray<BinaryArchitecture> FatArchitectures = default);

/// <summary>
/// 统一可执行镜像抽象（ELF / PE-COFF / Mach-O）：解除核心会话、元数据发现、重定位与反汇编层对单一
/// Android AArch64 <see cref="ElfImage"/> 的硬耦合，为 Windows (<c>GameAssembly.dll</c>)、
/// iOS/macOS (<c>UnityFramework</c>) 及多架构二进制提供统一内存/符号/重定位/展开视图。
/// </summary>
public interface IBinaryImage
{
    BinaryFormat Format { get; }

    BinaryArchitecture Architecture { get; }

    string SourceName { get; }

    int PointerSize { get; }

    ulong EntryPoint { get; }

    DiagnosticBag Diagnostics { get; }

    ReadOnlyMemory<byte> ReadBytes(ulong virtualAddress, int size);

    bool TryReadUInt32(ulong virtualAddress, out uint value);

    bool TryReadUInt64(ulong virtualAddress, out ulong value);

    bool TryReadPointer(ulong virtualAddress, out ulong value);

    ulong ReadPointer(ulong virtualAddress);

    ulong ReadRelocatedPointer(ulong virtualAddress);

    bool TryReadCString(ulong virtualAddress, out string? value, int maximumBytes = 4096);

    bool TryVirtualAddressToFileOffset(ulong virtualAddress, out ulong fileOffset);

    bool IsReadOnlyVirtualAddress(ulong virtualAddress);

    bool TryGetRelocationTarget(ulong address, out ulong target);

    bool TryGetImportForGotSlot(ulong address, out string? symbol);

    BinarySectionRange? FindNamedSection(string name);

    ImmutableArray<BinarySymbol> Symbols { get; }

    bool IsLittleEndian => true;

    ImmutableArray<BinaryMemoryRange> MemoryRanges => [];

    ImmutableArray<BinaryMemoryRange> ReadableMemoryRanges =>
        [.. MemoryRanges.Where(range => range.IsReadable)];

    ImmutableArray<BinaryMemoryRange> ExecutableMemoryRanges =>
        [.. MemoryRanges.Where(range => range.IsExecutable)];

    ImmutableArray<BinarySectionRange> Sections => [];

    ImmutableArray<BinarySymbol> Exports =>
        [.. Symbols.Where(symbol => !symbol.IsImported && (symbol.VirtualAddress != 0 || !string.IsNullOrEmpty(symbol.ForwarderName)))];

    ImmutableArray<BinarySymbol> Imports =>
        [.. Symbols.Where(symbol => symbol.IsImported)];

    IEnumerable<ulong> RelocatedSlotAddresses => [];

    IEnumerable<ulong> RelocationAddresses => RelocatedSlotAddresses;

    bool IsReadableVirtualAddress(ulong virtualAddress) =>
        MemoryRanges.Any(range => range.IsReadable && range.ContainsMemoryAddress(virtualAddress));

    bool IsExecutableVirtualAddress(ulong virtualAddress) =>
        MemoryRanges.Any(range => range.IsExecutable && range.ContainsMemoryAddress(virtualAddress));

    bool HasRelocation(ulong address) =>
        TryGetRelocationTarget(address, out _) || TryGetImportForGotSlot(address, out _);

    bool HasRelocationAt(ulong address) => HasRelocation(address);

    bool TryReadBytes(ulong virtualAddress, int size, out ReadOnlyMemory<byte> bytes)
    {
        if (size < 0)
        {
            bytes = ReadOnlyMemory<byte>.Empty;
            return false;
        }

        try
        {
            bytes = ReadBytes(virtualAddress, size);
            return true;
        }
        catch (InvalidDataException)
        {
            bytes = ReadOnlyMemory<byte>.Empty;
            return false;
        }
    }

    ReadOnlyMemory<byte> ReadFileBytes(ulong fileOffset, int size) =>
        throw new NotSupportedException($"{GetType().Name} 不支持按文件偏移直接读取。");

    bool TryReadRelocatedPointer(ulong virtualAddress, out ulong value)
    {
        if (TryGetRelocationTarget(virtualAddress, out value))
        {
            return true;
        }

        return TryReadPointer(virtualAddress, out value);
    }

    bool TryFindSymbol(string name, out BinarySymbol? symbol, bool allowLeadingUnderscore = true) =>
        BinaryImageSupport.TryFindSymbol(Symbols, name, out symbol, allowLeadingUnderscore);

    ImmutableArray<BinaryFunctionBounds> EnumerateFunctionBounds() => [];

    bool TryGetFunctionUnwindBounds(ulong address, out BinaryFunctionBounds bounds) =>
        BinaryImageSupport.TryGetFunctionUnwindBounds(EnumerateFunctionBounds(), address, out bounds);

    IEnumerable<ulong> EnumerateFunctionStarts() =>
        EnumerateFunctionBounds().Select(item => item.StartAddress).Distinct();
}

internal static class BinaryImageSupport
{
    public static bool TryFindSymbol(
        ImmutableArray<BinarySymbol> symbols,
        string name,
        out BinarySymbol? symbol,
        bool allowLeadingUnderscore)
    {
        ArgumentException.ThrowIfNullOrEmpty(name);
        symbol = null;
        BinarySymbol? exactFallback = null;
        BinarySymbol? underscoreDefined = null;
        BinarySymbol? underscoreFallback = null;
        var alt = allowLeadingUnderscore
            ? (name[0] == '_' ? (name.Length > 1 ? name[1..] : null) : "_" + name)
            : null;

        foreach (var item in symbols)
        {
            if (string.Equals(item.Name, name, StringComparison.Ordinal))
            {
                if (!item.IsImported && item.VirtualAddress != 0)
                {
                    symbol = item;
                    return true;
                }

                exactFallback ??= item;
            }
            else if (alt is not null && string.Equals(item.Name, alt, StringComparison.Ordinal))
            {
                if (!item.IsImported && item.VirtualAddress != 0)
                {
                    underscoreDefined ??= item;
                }
                else
                {
                    underscoreFallback ??= item;
                }
            }
        }

        symbol = exactFallback ?? underscoreDefined ?? underscoreFallback;
        return symbol is not null;
    }

    public static bool TryGetFunctionUnwindBounds(
        ImmutableArray<BinaryFunctionBounds> sortedOrUnsortedBounds,
        ulong address,
        out BinaryFunctionBounds bounds)
    {
        foreach (var item in sortedOrUnsortedBounds)
        {
            if (item.Contains(address))
            {
                bounds = item;
                return true;
            }
        }

        bounds = default!;
        return false;
    }
}

/// <summary>按文件魔数自动识别并加载 ELF、PE/COFF（Windows）或 Mach-O/Fat（iOS/macOS）二进制镜像。</summary>
public static class BinaryImageLoader
{
    public static IBinaryImage Load(string path) =>
        Load(path, BinaryArchitecture.Unknown);

    public static IBinaryImage Load(string path, BinaryArchitecture preferredArchitecture)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(path);
        var bytes = File.ReadAllBytes(path);
        return Parse(bytes, Path.GetFullPath(path), preferredArchitecture);
    }

    public static IBinaryImage Parse(ReadOnlyMemory<byte> data, string sourceName = "<memory>") =>
        Parse(data, sourceName, BinaryArchitecture.Unknown);

    public static IBinaryImage Parse(
        ReadOnlyMemory<byte> data,
        string sourceName,
        BinaryArchitecture preferredArchitecture)
    {
        var span = data.Span;
        if (span.Length >= 4 && span[..4].SequenceEqual("\u007FELF"u8))
        {
            return ElfImage.Parse(data, sourceName);
        }

        if (span.Length >= 2 && span[0] == (byte)'M' && span[1] == (byte)'Z')
        {
            return PeImage.Parse(data, sourceName);
        }

        if (span.Length >= 4)
        {
            var magic = BinaryPrimitives.ReadUInt32LittleEndian(span);
            if (magic is 0xFEEDFACF or 0xFEEDFACE or 0xCFFAEDFE or 0xCEFAEDFE)
            {
                return MachOImage.Parse(data, sourceName, preferredArchitecture);
            }

            if (magic is 0xBEBAFECA or 0xCAFEBABE or 0xBFBAFECA or 0xCAFEBABF)
            {
                if (TrySniffFatMachO(span, out _))
                {
                    return MachOImage.Parse(data, sourceName, preferredArchitecture);
                }
            }
        }

        throw new InvalidDataException($"无法识别的二进制镜像格式：{sourceName}。");
    }

    public static bool TrySniff(ReadOnlySpan<byte> header, out BinarySniffResult result)
    {
        result = default;
        if (header.Length >= 20 && header[..4].SequenceEqual("\u007FELF"u8))
        {
            var eiClass = header[4];
            var eiData = header[5];
            if (eiClass is not (1 or 2) || eiData is not (1 or 2))
            {
                return false;
            }

            var isLittleEndian = eiData == 1;
            var pointerSize = eiClass == 2 ? 8 : 4;
            var machine = isLittleEndian
                ? BinaryPrimitives.ReadUInt16LittleEndian(header.Slice(18, 2))
                : BinaryPrimitives.ReadUInt16BigEndian(header.Slice(18, 2));
            var arch = machine switch
            {
                3 => BinaryArchitecture.X86,
                40 => BinaryArchitecture.Arm32,
                62 => BinaryArchitecture.X64,
                183 => BinaryArchitecture.AArch64,
                243 => eiClass == 2 ? BinaryArchitecture.RiscV64 : BinaryArchitecture.RiscV32,
                _ => BinaryArchitecture.Unknown
            };
            if (arch == BinaryArchitecture.Unknown)
            {
                return false;
            }

            result = new BinarySniffResult(BinaryFormat.Elf, arch, pointerSize, isLittleEndian);
            return true;
        }

        if (header.Length >= 64 && header[0] == (byte)'M' && header[1] == (byte)'Z')
        {
            var peOffset = BinaryPrimitives.ReadUInt32LittleEndian(header.Slice(0x3C, 4));
            if ((ulong)peOffset + 26 <= (ulong)header.Length)
            {
                return TryParsePeHeader(header.Slice((int)peOffset, 26), out result);
            }

            return false;
        }

        if (header.Length >= 8)
        {
            var magicLe = BinaryPrimitives.ReadUInt32LittleEndian(header[..4]);
            if (magicLe is 0xFEEDFACF or 0xFEEDFACE or 0xCFFAEDFE or 0xCEFAEDFE)
            {
                var isLittleEndian = magicLe is 0xFEEDFACF or 0xFEEDFACE;
                var pointerSize = magicLe is 0xFEEDFACF or 0xCFFAEDFE ? 8 : 4;
                var cpu = isLittleEndian
                    ? BinaryPrimitives.ReadUInt32LittleEndian(header.Slice(4, 4))
                    : BinaryPrimitives.ReadUInt32BigEndian(header.Slice(4, 4));
                var arch = MapMachOCpuType(cpu);
                if (arch == BinaryArchitecture.Unknown)
                {
                    return false;
                }

                result = new BinarySniffResult(BinaryFormat.MachO, arch, pointerSize, isLittleEndian);
                return true;
            }

            if (TrySniffFatMachO(header, out result))
            {
                return true;
            }
        }

        return false;
    }

    public static bool TrySniffFile(string path, out BinarySniffResult result)
    {
        result = default;
        if (string.IsNullOrWhiteSpace(path) || !File.Exists(path))
        {
            return false;
        }

        try
        {
            using var stream = new FileStream(path, FileMode.Open, FileAccess.Read, FileShare.ReadWrite);
            Span<byte> header = stackalloc byte[4096];
            var read = stream.Read(header);
            if (read < 8)
            {
                return false;
            }

            var slice = header[..read];
            if (TrySniff(slice, out result))
            {
                return true;
            }

            // PE 的 e_lfanew 可能超过前 4KB（例如大 DOS stub / 签名块），按偏移补读 26 字节确认。
            if (read >= 64 && slice[0] == (byte)'M' && slice[1] == (byte)'Z')
            {
                var peOffset = BinaryPrimitives.ReadUInt32LittleEndian(slice.Slice(0x3C, 4));
                if ((long)peOffset + 26 <= stream.Length)
                {
                    Span<byte> peHeader = stackalloc byte[26];
                    stream.Position = peOffset;
                    var peRead = stream.Read(peHeader);
                    if (peRead == 26)
                    {
                        return TryParsePeHeader(peHeader, out result);
                    }
                }
            }

            return false;
        }
        catch (IOException)
        {
            return false;
        }
        catch (UnauthorizedAccessException)
        {
            return false;
        }
    }

    private static bool TryParsePeHeader(ReadOnlySpan<byte> peHeader, out BinarySniffResult result)
    {
        result = default;
        if (peHeader.Length < 26 || BinaryPrimitives.ReadUInt32LittleEndian(peHeader[..4]) != 0x00004550u)
        {
            return false;
        }

        var machine = BinaryPrimitives.ReadUInt16LittleEndian(peHeader.Slice(4, 2));
        var arch = machine switch
        {
            0x014C => BinaryArchitecture.X86,
            0x8664 => BinaryArchitecture.X64,
            0x01C4 => BinaryArchitecture.Arm32,
            0xAA64 => BinaryArchitecture.AArch64,
            _ => BinaryArchitecture.Unknown
        };
        if (arch == BinaryArchitecture.Unknown)
        {
            return false;
        }

        var optMagic = BinaryPrimitives.ReadUInt16LittleEndian(peHeader.Slice(24, 2));
        var pointerSize = optMagic switch
        {
            0x020B => 8,
            0x010B => 4,
            _ => 0
        };
        if (pointerSize == 0)
        {
            return false;
        }

        result = new BinarySniffResult(BinaryFormat.Pe, arch, pointerSize, IsLittleEndian: true);
        return true;
    }

    private static bool TrySniffFatMachO(ReadOnlySpan<byte> header, out BinarySniffResult result)
    {
        result = default;
        if (header.Length < 8)
        {
            return false;
        }

        var magicBe = BinaryPrimitives.ReadUInt32BigEndian(header[..4]);
        if (magicBe is not (0xCAFEBABEu or 0xCAFEBABFu))
        {
            return false;
        }

        var isFat64 = magicBe == 0xCAFEBABFu;
        var entrySize = isFat64 ? 32 : 20;
        var nfat = BinaryPrimitives.ReadUInt32BigEndian(header.Slice(4, 4));
        // 拒绝 Java .class (0xCAFEBABE + minor/major version) 及畸形超长 fat header。
        if (nfat is 0 or > 64)
        {
            return false;
        }

        var headerEnd = 8UL + (ulong)nfat * (ulong)entrySize;
        if (header.Length < 8 + entrySize)
        {
            return false;
        }

        var arches = ImmutableArray.CreateBuilder<BinaryArchitecture>((int)nfat);
        BinaryArchitecture bestArch = BinaryArchitecture.Unknown;
        var bestRank = -1;

        for (uint i = 0; i < nfat; i++)
        {
            var at = 8 + (int)i * entrySize;
            if (at + entrySize > header.Length)
            {
                break;
            }

            var cpu = BinaryPrimitives.ReadUInt32BigEndian(header.Slice(at, 4));
            if (!IsKnownMachOCpuType(cpu))
            {
                return false;
            }

            ulong sliceOffset;
            ulong sliceSize;
            if (isFat64)
            {
                sliceOffset = BinaryPrimitives.ReadUInt64BigEndian(header.Slice(at + 8, 8));
                sliceSize = BinaryPrimitives.ReadUInt64BigEndian(header.Slice(at + 16, 8));
            }
            else
            {
                sliceOffset = BinaryPrimitives.ReadUInt32BigEndian(header.Slice(at + 8, 4));
                sliceSize = BinaryPrimitives.ReadUInt32BigEndian(header.Slice(at + 12, 4));
            }

            if (sliceSize == 0 || sliceOffset < headerEnd)
            {
                return false;
            }

            var arch = MapMachOCpuType(cpu);
            arches.Add(arch);
            var rank = arch switch
            {
                BinaryArchitecture.AArch64 => 4,
                BinaryArchitecture.X64 => 3,
                BinaryArchitecture.Arm32 => 2,
                BinaryArchitecture.X86 => 1,
                _ => 0
            };
            if (rank > bestRank)
            {
                bestRank = rank;
                bestArch = arch;
            }
        }

        if (arches.Count == 0 || bestArch == BinaryArchitecture.Unknown)
        {
            return false;
        }

        var pointerSize = bestArch is BinaryArchitecture.AArch64 or BinaryArchitecture.X64 or BinaryArchitecture.RiscV64 ? 8 : 4;
        result = new BinarySniffResult(
            BinaryFormat.MachO,
            bestArch,
            pointerSize,
            IsLittleEndian: true,
            IsFatContainer: true,
            FatArchitectures: arches.ToImmutable());
        return true;
    }

    private static bool IsKnownMachOCpuType(uint cpuType) =>
        cpuType is 0x0100000Cu or 0x0200000Cu or 0x01000007u or 0x0000000Cu or 0x00000007u or 0x00000012u or 0x01000012u;

    private static BinaryArchitecture MapMachOCpuType(uint cpuType) =>
        cpuType switch
        {
            0x0100000Cu or 0x0200000Cu => BinaryArchitecture.AArch64,
            0x01000007u => BinaryArchitecture.X64,
            0x0000000Cu => BinaryArchitecture.Arm32,
            0x00000007u => BinaryArchitecture.X86,
            _ => BinaryArchitecture.Unknown
        };
}
