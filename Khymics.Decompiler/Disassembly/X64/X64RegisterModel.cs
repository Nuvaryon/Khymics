using System.Collections.Immutable;

namespace Khymics.Decompiler.Disassembly;

internal static class X64RegisterModel
{
    private static readonly string[] Names64 =
        ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"];
    private static readonly string[] Names32 =
        ["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d"];
    private static readonly string[] Names16 =
        ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di", "r8w", "r9w", "r10w", "r11w", "r12w", "r13w", "r14w", "r15w"];
    private static readonly string[] Names8Low =
        ["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b", "r11b", "r12b", "r13b", "r14b", "r15b"];
    private static readonly string[] Names8High =
        ["ah", "ch", "dh", "bh"];

    public static Register Rip { get; } =
        new("rip", 64, RegisterClass.GeneralPurpose, -1) { CanonicalNameOverride = "rip" };

    public static Register Rflags { get; } =
        new("rflags", 4, RegisterClass.Flags, -1) { CanonicalNameOverride = "rflags" };

    public static Register Gpr64(int index) => Gpr(index, 64, hasRex: true);
    public static Register Gpr32(int index) => Gpr(index, 32, hasRex: true);

    public static Register Gpr(int index, int widthBits, bool hasRex = true)
    {
        index &= 0xF;
        if (widthBits == 8 && !hasRex && index is >= 4 and <= 7)
        {
            var canon = Names64[index - 4];
            return new Register(Names8High[index - 4], 8, RegisterClass.GeneralPurpose, index - 4, ElementIndex: 1, ElementWidth: 8)
            {
                CanonicalNameOverride = canon
            };
        }

        var name = widthBits switch
        {
            64 => Names64[index],
            32 => Names32[index],
            16 => Names16[index],
            8 => Names8Low[index],
            _ => Names64[index]
        };
        var cls = index == 4 ? RegisterClass.StackPointer : RegisterClass.GeneralPurpose;
        return new Register(name, widthBits, cls, index)
        {
            CanonicalNameOverride = Names64[index]
        };
    }

    public static Register Xmm(int index, int widthBits = 128)
    {
        index &= 0x1F;
        return new Register($"xmm{index}", widthBits, RegisterClass.Vector, index)
        {
            CanonicalNameOverride = $"xmm{index}"
        };
    }

    public static Register Ymm(int index)
    {
        index &= 0x1F;
        return new Register($"ymm{index}", 256, RegisterClass.Vector, index)
        {
            CanonicalNameOverride = $"xmm{index}"
        };
    }

    public static (ConditionCode Code, string JccSuffix, string CondAttr) MapCondition(byte cc) =>
        (cc & 0xF) switch
        {
            0x0 => (ConditionCode.Vs, "o", "vs"),
            0x1 => (ConditionCode.Vc, "no", "vc"),
            0x2 => (ConditionCode.Cc, "b", "b"),
            0x3 => (ConditionCode.Cs, "ae", "ae"),
            0x4 => (ConditionCode.Eq, "e", "eq"),
            0x5 => (ConditionCode.Ne, "ne", "ne"),
            0x6 => (ConditionCode.Ls, "be", "be"),
            0x7 => (ConditionCode.Hi, "a", "a"),
            0x8 => (ConditionCode.Mi, "s", "mi"),
            0x9 => (ConditionCode.Pl, "ns", "pl"),
            0xA => (ConditionCode.None, "p", "p"),
            0xB => (ConditionCode.None, "np", "np"),
            0xC => (ConditionCode.Lt, "l", "l"),
            0xD => (ConditionCode.Ge, "ge", "ge"),
            0xE => (ConditionCode.Le, "le", "le"),
            _ => (ConditionCode.Gt, "g", "gt")
        };

    public static readonly ImmutableArray<string> SysVIntArgNames =
        ["rdi", "rsi", "rdx", "rcx", "r8", "r9"];

    public static readonly ImmutableArray<string> Win64IntArgNames =
        ["rcx", "rdx", "r8", "r9"];
}
