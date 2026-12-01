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

public sealed record BinarySectionRange(
    string Name,
    ulong VirtualAddress,
    ulong Size,
    bool IsReadable,
    bool IsWritable,
    bool IsExecutable);

public sealed record BinarySymbol(
    string Name,
    ulong VirtualAddress,
    ulong Size,
    bool IsImported = false);

/// <summary>
/// 统一可执行镜像抽象（ELF / PE-COFF / Mach-O）：解除核心会话、元数据发现、重定位与反汇编层对单一
/// Android AArch64 <see cref="ElfImage"/> 的硬耦合，为 Windows (<c>GameAssembly.dll</c>)、
/// iOS/macOS (<c>UnityFramework</c>) 及多架构二进制提供统一内存/符号/重定位视图。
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
}

/// <summary>按文件魔数自动识别并加载 ELF、PE/COFF（Windows）或 Mach-O/Fat（iOS/macOS）二进制镜像。</summary>
public static class BinaryImageLoader
{
    public static IBinaryImage Load(string path)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(path);
        var bytes = File.ReadAllBytes(path);
        return Parse(bytes, Path.GetFullPath(path));
    }

    public static IBinaryImage Parse(ReadOnlyMemory<byte> data, string sourceName = "<memory>")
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
            var magic = System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(span);
            if (magic is 0xFEEDFACF or 0xFEEDFACE or 0xBEBAFECA or 0xCAFEBABE or 0xBFBAFECA or 0xCAFEBABF)
            {
                return MachOImage.Parse(data, sourceName);
            }
        }

        throw new InvalidDataException($"无法识别的二进制镜像格式：{sourceName}。");
    }
}
