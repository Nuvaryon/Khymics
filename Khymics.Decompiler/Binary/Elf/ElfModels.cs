namespace Khymics.Decompiler.Binary;

public enum ElfClass
{
    Invalid = 0,
    Elf32 = 1,
    Elf64 = 2
}

public enum ElfMachine
{
    Unknown = 0,
    X86 = 3,
    Arm = 40,
    X64 = 62,
    AArch64 = 183,
    RiscV = 243
}

[Flags]
public enum ElfSegmentPermissions
{
    None = 0,
    Execute = 1,
    Write = 2,
    Read = 4
}

public enum ElfSectionType : uint
{
    Null = 0,
    ProgramBits = 1,
    SymbolTable = 2,
    StringTable = 3,
    Rela = 4,
    NoBits = 8,
    Rel = 9,
    DynamicSymbols = 11,
    Relr = 19,
    AndroidRel = 0x60000001u,
    AndroidRela = 0x60000002u,
    GnuRelr = 0x6FFFFF00u
}

public readonly record struct ElfAddressRange(ulong Start, ulong Size)
{
    public bool Contains(ulong address) =>
        address >= Start && address - Start < Size;
}

public sealed record ElfLoadSegment(
    ulong VirtualAddress,
    ulong FileOffset,
    ulong FileSize,
    ulong MemorySize,
    ElfSegmentPermissions Permissions,
    ulong Alignment)
{
    public bool IsReadable => Permissions.HasFlag(ElfSegmentPermissions.Read);

    public bool IsWritable => Permissions.HasFlag(ElfSegmentPermissions.Write);

    public bool IsExecutable => Permissions.HasFlag(ElfSegmentPermissions.Execute);

    public bool ContainsMemoryAddress(ulong address) =>
        address >= VirtualAddress && address - VirtualAddress < MemorySize;

    public bool ContainsFileAddress(ulong address) =>
        address >= VirtualAddress && address - VirtualAddress < FileSize;

    public bool ContainsFileOffset(ulong offset) =>
        offset >= FileOffset && offset - FileOffset < FileSize;
}

public sealed record ElfSection(
    int Index,
    string Name,
    ElfSectionType Type,
    ulong Flags,
    ulong Address,
    ulong FileOffset,
    ulong Size,
    uint Link,
    uint Info,
    ulong Alignment,
    ulong EntrySize)
{
    public ElfAddressRange AddressRange => new(Address, Size);
}

public sealed record ElfSymbol(
    int Index,
    string Name,
    ulong Value,
    ulong Size,
    byte Info,
    byte Other,
    ushort SectionIndex);

public sealed record ElfRelocation(
    string SectionName,
    ulong Offset,
    ulong Info,
    uint Type,
    uint SymbolIndex,
    string? SymbolName,
    long? Addend,
    ulong SymbolValue = 0)
{
    public bool HasExplicitAddend => Addend.HasValue;
}
