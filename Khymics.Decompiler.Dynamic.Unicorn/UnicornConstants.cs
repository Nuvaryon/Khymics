namespace Khymics.Decompiler.Dynamic.Unicorn;

internal enum UcArchitecture
{
    Arm = 1,
    Arm64 = 2,
    X86 = 4
}

[Flags]
internal enum UcMode
{
    LittleEndian = 0,
    Arm = 0,
    Mode16 = 1 << 1,
    Mode32 = 1 << 2,
    Mode64 = 1 << 3,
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
    // ARM64 (Unicorn v2 uc_arm64_reg)
    public const int Arm64X29 = 1;
    public const int Arm64X30 = 2;
    public const int Arm64Nzcv = 3;
    public const int Arm64Sp = 4;
    public const int Arm64Wsp = 5;
    public const int Arm64Wzr = 6;
    public const int Arm64Xzr = 7;
    public const int Arm64D0 = 40;
    public const int Arm64Q0 = 104;
    public const int Arm64S0 = 136;
    public const int Arm64W0 = 168;
    public const int Arm64X0 = 199;
    public const int Arm64V0 = 228;
    public const int Arm64Pc = 260;

    // ARM32 (Unicorn v2 uc_arm_reg)
    public const int ArmCpsr = 3;
    public const int ArmLr = 10;
    public const int ArmPc = 11;
    public const int ArmSp = 12;
    public const int ArmD0 = 14;
    public const int ArmR0 = 66;
    public const int ArmS0 = 79;

    // X86 / X64 (Unicorn v2 uc_x86_reg)
    public const int X86Eax = 19;
    public const int X86Ebp = 20;
    public const int X86Ebx = 21;
    public const int X86Ecx = 22;
    public const int X86Edi = 23;
    public const int X86Edx = 24;
    public const int X86Eflags = 25;
    public const int X86Eip = 26;
    public const int X86Esi = 29;
    public const int X86Esp = 30;
    public const int X86Rax = 35;
    public const int X86Rbp = 36;
    public const int X86Rbx = 37;
    public const int X86Rcx = 38;
    public const int X86Rdi = 39;
    public const int X86Rdx = 40;
    public const int X86Rip = 41;
    public const int X86Rsi = 43;
    public const int X86Rsp = 44;
    public const int X86R8 = 106;
    public const int X86R9 = 107;
    public const int X86R10 = 108;
    public const int X86R11 = 109;
    public const int X86R12 = 110;
    public const int X86R13 = 111;
    public const int X86R14 = 112;
    public const int X86R15 = 113;
    public const int X86Xmm0 = 122;
}
