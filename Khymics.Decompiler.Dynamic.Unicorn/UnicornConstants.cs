namespace Khymics.Decompiler.Dynamic.Unicorn;

internal enum UcArchitecture
{
    Arm = 1,
    Arm64 = 2
}

[Flags]
internal enum UcMode
{
    LittleEndian = 0,
    Arm = 0,
    Thumb = 1 << 4,
    BigEndian = 1 << 30
}

internal enum UcError
{
    Ok = 0,
    NoMemory,
    Architecture,
    Handle,
    Mode,
    Version,
    ReadUnmapped,
    WriteUnmapped,
    FetchUnmapped,
    Hook,
    InvalidInstruction,
    Map,
    WriteProtected,
    ReadProtected,
    FetchProtected,
    Argument,
    ReadUnaligned,
    WriteUnaligned,
    FetchUnaligned,
    HookExists,
    Resource,
    Exception,
    Overflow
}

[Flags]
internal enum UcHookType
{
    Code = 1 << 2,
    ReadUnmapped = 1 << 4,
    WriteUnmapped = 1 << 5,
    FetchUnmapped = 1 << 6,
    ReadProtected = 1 << 7,
    WriteProtected = 1 << 8,
    FetchProtected = 1 << 9,
    MemoryRead = 1 << 10,
    MemoryWrite = 1 << 11,
    MemoryReadAfter = 1 << 13,
    MemoryUnmapped = ReadUnmapped | WriteUnmapped | FetchUnmapped,
    MemoryProtected = ReadProtected | WriteProtected | FetchProtected
}

internal enum UcMemoryType
{
    Read = 16,
    Write = 17,
    Fetch = 18,
    ReadUnmapped = 19,
    WriteUnmapped = 20,
    FetchUnmapped = 21,
    WriteProtected = 22,
    ReadProtected = 23,
    FetchProtected = 24,
    ReadAfter = 25
}

internal enum UcQuery
{
    Timeout = 4
}

internal static class UcRegister
{
    public const int Arm64X29 = 1;
    public const int Arm64X30 = 2;
    public const int Arm64Sp = 4;
    public const int Arm64W0 = 168;
    public const int Arm64X0 = 199;
    public const int Arm64Pc = 260;

    public const int ArmLr = 10;
    public const int ArmPc = 11;
    public const int ArmSp = 12;
    public const int ArmR0 = 66;
}
