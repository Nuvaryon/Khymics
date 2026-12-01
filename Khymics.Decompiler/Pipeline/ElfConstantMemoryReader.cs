using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Pipeline;

/// <summary>按虚拟地址从当前 ELF 读 rodata。读不到就返回 false，折叠层保持 <c>load.unknown</c>。</summary>
internal sealed class ElfConstantMemoryReader(ElfImage image) : IConstantMemoryReader
{
    private readonly ElfImage _image = image ?? throw new ArgumentNullException(nameof(image));

    /// <summary>
    /// 镜像里第一个装载进内存的节的起点：它前面是 ELF 头和程序头表，不是程序的数据。第一个装载段从文件偏移 0 映起，那一段「读得到」，
    /// 但没有哪条指令经数据指针去读它——落在这里的「地址」其实是空指针 / 小整数（一格还没填值的指针，读出来是 0）。
    /// 照读的话 <c>*(T*)0</c> 就成了 ELF 魔数（game_9 一格是 0 的字符串槽：<c>return (string)13073.374f</c>，0x464C457F 正是 "\x7fELF"）。
    /// 没有节表的镜像量不出，为 0（不设限）。
    /// </summary>
    private readonly ulong _firstData = image.Sections
        .Where(section => section.Address != 0 && (section.Flags & Allocated) != 0)
        .Select(section => section.Address)
        .DefaultIfEmpty(0UL)
        .Min();

    /// <summary>SHF_ALLOC。</summary>
    private const ulong Allocated = 0x2;

    public bool TryRead(ulong address, int size, out byte[] data)
    {
        data = [];
        if (size <= 0 || address < _firstData)
        {
            return false;
        }

        try
        {
            data = _image.ReadBytes(address, size).ToArray();
            return data.Length == size;
        }
        catch (Exception exception) when (
            exception is InvalidDataException or ArgumentOutOfRangeException or ArgumentException)
        {
            data = [];
            return false;
        }
    }

    public bool IsReadOnly(ulong address, int size) =>
        size > 0
        && address >= _firstData
        && (_image.LoadSegments.Any(segment =>
                !segment.IsWritable
                && segment.ContainsFileAddress(address)
                && segment.ContainsFileAddress(address + (ulong)size - 1))
            || (_image.RelroSegment is { } relro
                && relro.ContainsFileAddress(address)
                && relro.ContainsFileAddress(address + (ulong)size - 1)));

    public bool TryReadPointer(ulong address, out ulong target)
    {
        // 有重定位项的格按重定位算（RELATIVE 的 addend 就是目标地址）；没有的按文件原文读。
        if (_image.TryGetRelocationTarget(address, out target))
        {
            return true;
        }

        target = 0;
        if (!TryRead(address, 8, out var bytes) || bytes.Length < 8)
        {
            return false;
        }

        target = System.Buffers.Binary.BinaryPrimitives.ReadUInt64LittleEndian(bytes);
        return true;
    }
}
