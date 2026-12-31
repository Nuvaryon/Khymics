using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Pipeline;

/// <summary>按虚拟地址从当前二进制镜像读 rodata。读不到就返回 false，折叠层保持 <c>load.unknown</c>。</summary>
internal sealed class ElfConstantMemoryReader(IBinaryImage image) : IConstantMemoryReader
{
    private readonly IBinaryImage _image = image ?? throw new ArgumentNullException(nameof(image));

    /// <summary>
    /// 镜像里第一个装载进内存的节的起点：它前面是二进制文件头（ELF/PE/Mach-O）和段表，不是程序的数据。第一个装载段从文件偏移 0 映起，那一段「读得到」，
    /// 但没有哪条指令经数据指针去读它——落在这里的「地址」其实是空指针 / 小整数（一格还没填值的指针，读出来是 0）。
    /// 照读的话 <c>*(T*)0</c> 就成了文件魔数（game_9 一格是 0 的字符串槽：<c>return (string)13073.374f</c>，0x464C457F 正是 "\x7fELF"）。
    /// 没有节表的镜像量不出，为 0（不设限）。
    /// </summary>
    private readonly ulong _firstData = image.Sections
        .Where(section => section.VirtualAddress != 0 && section.IsReadable)
        .Select(section => section.VirtualAddress)
        .DefaultIfEmpty(0UL)
        .Min();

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
        && address <= ulong.MaxValue - (ulong)(size - 1)
        && _image.IsReadOnlyVirtualAddress(address)
        && _image.IsReadOnlyVirtualAddress(address + (ulong)(size - 1));

    public bool TryReadPointer(ulong address, out ulong target)
    {
        // 有重定位项的格按重定位算（RELATIVE / FIXUP 的目标地址）；没有的按镜像指针宽度与字节序原文读。
        if (_image.TryGetRelocationTarget(address, out target))
        {
            return true;
        }

        if (address < _firstData)
        {
            target = 0;
            return false;
        }

        return _image.TryReadPointer(address, out target);
    }
}
