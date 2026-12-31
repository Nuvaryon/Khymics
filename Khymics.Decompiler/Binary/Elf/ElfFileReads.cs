namespace Khymics.Decompiler.Binary;

public sealed partial class ElfImage
{
    public uint ReadUInt32AtFileOffset(ulong fileOffset) =>
        _view.U32(fileOffset, "文件偏移 u32");

    public ulong ReadUInt64AtFileOffset(ulong fileOffset) =>
        _view.U64(fileOffset, "文件偏移 u64");

    public string ReadCStringAtFileOffset(ulong fileOffset, int maximumBytes = 4096) =>
        _view.ReadUtf8CString(
            fileOffset,
            checked((ulong)_view.Length),
            maximumBytes,
            "文件偏移 C 字符串");

    public bool TryReadPointer(ulong virtualAddress, out ulong value)
    {
        if (PointerSize == 8)
        {
            return TryReadUInt64(virtualAddress, out value);
        }

        if (TryReadUInt32(virtualAddress, out var value32))
        {
            value = value32;
            return true;
        }

        value = 0;
        return false;
    }
}
