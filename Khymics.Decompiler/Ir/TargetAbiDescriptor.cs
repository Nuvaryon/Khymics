using System.Collections.Immutable;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Ir;

public enum AbiRegisterDomain
{
    Unknown = 0,
    Integer,
    Float,
    SimdVector,
    Flags,
    StackPointer
}

public readonly record struct AbiRegisterInfo(
    string CanonicalName,
    int WidthBits,
    AbiRegisterDomain Domain,
    int PreservedWidthBits = 0);

/// <summary>
/// 纯数据级的 ABI 寄存器与布局描述符（按 <see cref="TargetAbi"/> 索引）：
/// 放在 <c>Ir/</c> 层供 <c>Disassembly/</c> 与 <c>Analysis/</c> 共用，彻底解除 <c>Analysis</c> 对 <c>Disassembly</c> 的反向依赖，
/// 并保持 <c>Model/</c> 边界不变。
/// </summary>
public sealed class TargetAbiDescriptor
{
    private readonly HashSet<string> _stackPointerNames;
    private readonly HashSet<string> _flagsNames;
    private readonly HashSet<string> _returnNames;
    private readonly HashSet<string> _secondaryReturnNames;
    private readonly Dictionary<string, string> _canonicalArgMap;

    private TargetAbiDescriptor(
        TargetAbi abi,
        ImmutableArray<AbiRegisterInfo> callerSavedRegisters,
        ImmutableArray<AbiRegisterInfo> partialCalleeSavedRegisters,
        ImmutableArray<string> callArgumentRegisters,
        ImmutableArray<string> exceptionPersonalityRegisters,
        ImmutableArray<string> defaultReturnRegisters,
        ImmutableArray<string> secondaryReturnRegisters,
        string intReturnRegister,
        string? secondIntReturnRegister,
        string floatReturnRegister,
        string? dedicatedIndirectReturnRegister,
        int indirectReturnInputIndex,
        string stackPointerRegister,
        string framePointerRegister,
        string flagsRegister,
        int vectorRegisterWidthBits,
        bool implicitZeroExtend32To64,
        IEnumerable<string> stackPointerAliases,
        IEnumerable<string> flagsAliases,
        Dictionary<string, string> canonicalArgMap)
    {
        Abi = abi;
        CallerSavedRegisters = callerSavedRegisters;
        PartialCalleeSavedRegisters = partialCalleeSavedRegisters;
        CallArgumentRegisters = callArgumentRegisters;
        ExceptionPersonalityRegisters = exceptionPersonalityRegisters;
        DefaultReturnRegisters = defaultReturnRegisters;
        SecondaryReturnRegisters = secondaryReturnRegisters;
        IntReturnRegister = intReturnRegister;
        SecondIntReturnRegister = secondIntReturnRegister;
        FloatReturnRegister = floatReturnRegister;
        DedicatedIndirectReturnRegister = dedicatedIndirectReturnRegister;
        IndirectReturnInputIndex = indirectReturnInputIndex;
        StackPointerRegister = stackPointerRegister;
        FramePointerRegister = framePointerRegister;
        FlagsRegister = flagsRegister;
        VectorRegisterWidthBits = vectorRegisterWidthBits;
        ImplicitZeroExtend32To64 = implicitZeroExtend32To64;
        _stackPointerNames = new HashSet<string>(stackPointerAliases, StringComparer.OrdinalIgnoreCase);
        _flagsNames = new HashSet<string>(flagsAliases, StringComparer.OrdinalIgnoreCase);
        _returnNames = new HashSet<string>(defaultReturnRegisters, StringComparer.OrdinalIgnoreCase);
        if (!string.IsNullOrEmpty(intReturnRegister))
        {
            _returnNames.Add(intReturnRegister);
        }

        if (!string.IsNullOrEmpty(secondIntReturnRegister))
        {
            _returnNames.Add(secondIntReturnRegister);
        }

        if (!string.IsNullOrEmpty(floatReturnRegister))
        {
            _returnNames.Add(floatReturnRegister);
        }

        _secondaryReturnNames = new HashSet<string>(secondaryReturnRegisters, StringComparer.OrdinalIgnoreCase);
        _canonicalArgMap = canonicalArgMap;
    }

    public TargetAbi Abi { get; }
    public TargetArchitecture Architecture => Abi.Architecture;
    public int PointerSize => Abi.PointerSize;
    public int PointerBits => Abi.PointerSize * 8;
    public ImmutableArray<AbiRegisterInfo> CallerSavedRegisters { get; }
    public ImmutableArray<AbiRegisterInfo> PartialCalleeSavedRegisters { get; }
    public ImmutableArray<string> CallArgumentRegisters { get; }
    public ImmutableArray<string> ExceptionPersonalityRegisters { get; }
    public ImmutableArray<string> DefaultReturnRegisters { get; }
    public ImmutableArray<string> SecondaryReturnRegisters { get; }
    public string IntReturnRegister { get; }
    public string? SecondIntReturnRegister { get; }
    public string FloatReturnRegister { get; }
    public string? DedicatedIndirectReturnRegister { get; }
    public int IndirectReturnInputIndex { get; }
    public string StackPointerRegister { get; }
    public string FramePointerRegister { get; }
    public string FlagsRegister { get; }
    public int VectorRegisterWidthBits { get; }
    public bool ImplicitZeroExtend32To64 { get; }

    public static TargetAbiDescriptor Aapcs64 { get; } = Build(TargetAbi.Aapcs64);
    public static TargetAbiDescriptor AppleArm64 { get; } = Build(TargetAbi.AppleArm64);
    public static TargetAbiDescriptor WinArm64 { get; } = Build(TargetAbi.WinArm64);
    public static TargetAbiDescriptor Aapcs32 { get; } = Build(TargetAbi.Aapcs32);
    public static TargetAbiDescriptor Win64 { get; } = Build(TargetAbi.Win64);
    public static TargetAbiDescriptor SysV_x64 { get; } = Build(TargetAbi.SysV_x64);
    public static TargetAbiDescriptor X86_Cdecl { get; } = Build(TargetAbi.X86_Cdecl);
    public static TargetAbiDescriptor X86_Stdcall { get; } = Build(TargetAbi.X86_Stdcall);
    public static TargetAbiDescriptor RiscV_LP64D { get; } = Build(TargetAbi.RiscV_LP64D);
    public static TargetAbiDescriptor RiscV_ILP32D { get; } = Build(TargetAbi.RiscV_ILP32D);

    public static TargetAbiDescriptor For(TargetAbi? abi)
    {
        if (abi is null)
        {
            return Aapcs64;
        }

        if (ReferenceEquals(abi, TargetAbi.Aapcs64)) return Aapcs64;
        if (ReferenceEquals(abi, TargetAbi.AppleArm64)) return AppleArm64;
        if (ReferenceEquals(abi, TargetAbi.WinArm64)) return WinArm64;
        if (ReferenceEquals(abi, TargetAbi.Aapcs32)) return Aapcs32;
        if (ReferenceEquals(abi, TargetAbi.Win64)) return Win64;
        if (ReferenceEquals(abi, TargetAbi.SysV_x64)) return SysV_x64;
        if (ReferenceEquals(abi, TargetAbi.X86_Cdecl)) return X86_Cdecl;
        if (ReferenceEquals(abi, TargetAbi.X86_Stdcall)) return X86_Stdcall;
        if (ReferenceEquals(abi, TargetAbi.RiscV_LP64D)) return RiscV_LP64D;
        if (ReferenceEquals(abi, TargetAbi.RiscV_ILP32D)) return RiscV_ILP32D;

        return Build(abi);
    }

    public bool IsStackPointerRegister(string? register) =>
        !string.IsNullOrWhiteSpace(register) && _stackPointerNames.Contains(register.Trim());

    public bool IsFlagsRegister(string? register) =>
        !string.IsNullOrWhiteSpace(register) && _flagsNames.Contains(register.Trim());

    public bool IsReturnRegister(string? register) =>
        !string.IsNullOrWhiteSpace(register) && _returnNames.Contains(register.Trim());

    public bool IsSecondaryReturnRegister(string? register) =>
        !string.IsNullOrWhiteSpace(register) && _secondaryReturnNames.Contains(register.Trim());

    public string? CanonicalArgumentRegister(string? register)
    {
        if (string.IsNullOrWhiteSpace(register))
        {
            return null;
        }

        return _canonicalArgMap.TryGetValue(register.Trim().ToLowerInvariant(), out var canonical)
            ? canonical
            : null;
    }

    public bool IsGeneralPurposeRegister(string? register) =>
        TryClassifyRegister(register, out var info) && info.Domain == AbiRegisterDomain.Integer;

    public bool IsVectorOrFloatRegister(string? register) =>
        TryClassifyRegister(register, out var info)
        && info.Domain is AbiRegisterDomain.Float or AbiRegisterDomain.SimdVector;

    public char? ClassifyRegisterFile(string? register)
    {
        if (!TryClassifyRegister(register, out var info))
        {
            return null;
        }

        return info.Domain switch
        {
            AbiRegisterDomain.Integer or AbiRegisterDomain.StackPointer => 'r',
            AbiRegisterDomain.Float or AbiRegisterDomain.SimdVector => 'v',
            AbiRegisterDomain.Flags => 'f',
            _ => null
        };
    }

    public bool TryClassifyRegister(string? register, out AbiRegisterInfo info)
    {
        info = default;
        if (string.IsNullOrWhiteSpace(register))
        {
            return false;
        }

        var trimmed = register.Trim().ToLowerInvariant();
        if (_stackPointerNames.Contains(trimmed))
        {
            var spWidth = trimmed == "spl"
                ? 8
                : trimmed is "wsp" or "esp"
                    ? 32
                    : PointerBits;
            info = new AbiRegisterInfo(StackPointerRegister, spWidth, AbiRegisterDomain.StackPointer);
            return true;
        }

        if (_flagsNames.Contains(trimmed))
        {
            var canonFlags = Architecture == TargetArchitecture.Arm32 && trimmed == "fpscr"
                ? "fpscr"
                : FlagsRegister;
            info = new AbiRegisterInfo(canonFlags, 4, AbiRegisterDomain.Flags);
            return true;
        }

        switch (Architecture)
        {
            case TargetArchitecture.Arm64:
                return TryClassifyArm64Register(trimmed, out info);
            case TargetArchitecture.Arm32:
                return TryClassifyArm32Register(trimmed, out info);
            case TargetArchitecture.X64:
            case TargetArchitecture.X86:
                return TryClassifyX86FamilyRegister(trimmed, PointerBits, out info);
            case TargetArchitecture.RiscV64:
            case TargetArchitecture.RiscV32:
                return TryClassifyRiscVRegister(trimmed, PointerBits, out info);
            default:
                return false;
        }
    }

    public int? TryGetOperandRegisterWidth(string? operandText)
    {
        if (string.IsNullOrWhiteSpace(operandText))
        {
            return null;
        }

        var first = operandText.Split(',')[0].Trim();
        if (first.Length == 0 || first[0] == '[' || first[0] == '#')
        {
            return null;
        }

        var space = first.IndexOf(' ');
        if (space > 0)
        {
            first = first[..space];
        }

        return TryClassifyRegister(first, out var info) ? info.WidthBits : null;
    }

    private static bool TryClassifyArm64Register(string reg, out AbiRegisterInfo info)
    {
        info = default;
        if (reg is "xzr" or "wzr")
        {
            info = new AbiRegisterInfo(reg, reg[0] == 'w' ? 32 : 64, AbiRegisterDomain.Integer);
            return true;
        }

        if (reg is "lr" or "fp")
        {
            info = new AbiRegisterInfo(reg == "lr" ? "x30" : "x29", 64, AbiRegisterDomain.Integer);
            return true;
        }

        if (reg.Length >= 2 && reg[0] is 'x' or 'w'
            && int.TryParse(reg.AsSpan(1), out var gpIndex) && gpIndex is >= 0 and <= 30)
        {
            info = new AbiRegisterInfo($"x{gpIndex}", reg[0] == 'w' ? 32 : 64, AbiRegisterDomain.Integer);
            return true;
        }

        if (reg.Length >= 2 && reg[0] is 'v' or 'q' or 'd' or 's' or 'h' or 'b'
            && int.TryParse(reg.AsSpan(1), out var vecIndex) && vecIndex is >= 0 and <= 31)
        {
            var width = reg[0] switch
            {
                'b' => 8,
                'h' => 16,
                's' => 32,
                'd' => 64,
                _ => 128
            };
            var domain = width <= 64 ? AbiRegisterDomain.Float : AbiRegisterDomain.SimdVector;
            info = new AbiRegisterInfo($"v{vecIndex}", width, domain);
            return true;
        }

        return false;
    }

    private static bool TryClassifyArm32Register(string reg, out AbiRegisterInfo info)
    {
        info = default;
        switch (reg)
        {
            case "lr" or "r14":
                info = new AbiRegisterInfo("lr", 32, AbiRegisterDomain.Integer);
                return true;
            case "pc" or "r15":
                info = new AbiRegisterInfo("pc", 32, AbiRegisterDomain.Integer);
                return true;
            case "fp" or "r11":
                info = new AbiRegisterInfo("r11", 32, AbiRegisterDomain.Integer);
                return true;
            case "ip" or "r12":
                info = new AbiRegisterInfo("r12", 32, AbiRegisterDomain.Integer);
                return true;
        }

        if (reg.Length >= 2 && reg[0] == 'r'
            && int.TryParse(reg.AsSpan(1), out var gpIndex) && gpIndex is >= 0 and <= 12)
        {
            info = new AbiRegisterInfo($"r{gpIndex}", 32, AbiRegisterDomain.Integer);
            return true;
        }

        if (reg.Length >= 2 && reg[0] == 's'
            && int.TryParse(reg.AsSpan(1), out var sIndex) && sIndex is >= 0 and <= 31)
        {
            info = new AbiRegisterInfo($"s{sIndex}", 32, AbiRegisterDomain.Float);
            return true;
        }

        if (reg.Length >= 2 && reg[0] == 'd'
            && int.TryParse(reg.AsSpan(1), out var dIndex) && dIndex is >= 0 and <= 31)
        {
            info = new AbiRegisterInfo($"d{dIndex}", 64, AbiRegisterDomain.Float);
            return true;
        }

        if (reg.Length >= 2 && reg[0] == 'q'
            && int.TryParse(reg.AsSpan(1), out var qIndex) && qIndex is >= 0 and <= 15)
        {
            info = new AbiRegisterInfo($"q{qIndex}", 128, AbiRegisterDomain.SimdVector);
            return true;
        }

        return false;
    }

    private static bool TryClassifyX86FamilyRegister(string reg, int pointerBits, out AbiRegisterInfo info)
    {
        info = default;
        if (reg.StartsWith("xmm", StringComparison.Ordinal)
            && int.TryParse(reg.AsSpan(3), out var xmmIdx) && xmmIdx is >= 0 and <= 31)
        {
            info = new AbiRegisterInfo($"xmm{xmmIdx}", 128, AbiRegisterDomain.Float);
            return true;
        }

        if (reg.StartsWith("ymm", StringComparison.Ordinal)
            && int.TryParse(reg.AsSpan(3), out var ymmIdx) && ymmIdx is >= 0 and <= 31)
        {
            info = new AbiRegisterInfo($"xmm{ymmIdx}", 256, AbiRegisterDomain.SimdVector);
            return true;
        }

        if (reg.StartsWith("zmm", StringComparison.Ordinal)
            && int.TryParse(reg.AsSpan(3), out var zmmIdx) && zmmIdx is >= 0 and <= 31)
        {
            info = new AbiRegisterInfo($"xmm{zmmIdx}", 512, AbiRegisterDomain.SimdVector);
            return true;
        }

        if (reg.StartsWith("st", StringComparison.Ordinal)
            && reg.Length == 3 && reg[2] is >= '0' and <= '7')
        {
            info = new AbiRegisterInfo(reg, 80, AbiRegisterDomain.Float);
            return true;
        }

        (string Canonical, int Width)? gp = reg switch
        {
            "rax" => ("rax", 64),
            "eax" => (pointerBits == 64 ? "rax" : "eax", 32),
            "ax" => (pointerBits == 64 ? "rax" : "eax", 16),
            "al" or "ah" => (pointerBits == 64 ? "rax" : "eax", 8),

            "rcx" => ("rcx", 64),
            "ecx" => (pointerBits == 64 ? "rcx" : "ecx", 32),
            "cx" => (pointerBits == 64 ? "rcx" : "ecx", 16),
            "cl" or "ch" => (pointerBits == 64 ? "rcx" : "ecx", 8),

            "rdx" => ("rdx", 64),
            "edx" => (pointerBits == 64 ? "rdx" : "edx", 32),
            "dx" => (pointerBits == 64 ? "rdx" : "edx", 16),
            "dl" or "dh" => (pointerBits == 64 ? "rdx" : "edx", 8),

            "rbx" => ("rbx", 64),
            "ebx" => (pointerBits == 64 ? "rbx" : "ebx", 32),
            "bx" => (pointerBits == 64 ? "rbx" : "ebx", 16),
            "bl" or "bh" => (pointerBits == 64 ? "rbx" : "ebx", 8),

            "rbp" => ("rbp", 64),
            "ebp" => (pointerBits == 64 ? "rbp" : "ebp", 32),
            "bp" => (pointerBits == 64 ? "rbp" : "ebp", 16),
            "bpl" => ("rbp", 8),

            "rsi" => ("rsi", 64),
            "esi" => (pointerBits == 64 ? "rsi" : "esi", 32),
            "si" => (pointerBits == 64 ? "rsi" : "esi", 16),
            "sil" => ("rsi", 8),

            "rdi" => ("rdi", 64),
            "edi" => (pointerBits == 64 ? "rdi" : "edi", 32),
            "di" => (pointerBits == 64 ? "rdi" : "edi", 16),
            "dil" => ("rdi", 8),

            "rip" => ("rip", 64),
            "eip" => ("eip", 32),
            _ => null
        };
        if (gp is { } found)
        {
            info = new AbiRegisterInfo(found.Canonical, found.Width, AbiRegisterDomain.Integer);
            return true;
        }

        if (pointerBits == 64 && reg.Length >= 2 && reg[0] == 'r')
        {
            var suffix = reg[^1];
            var numSpan = suffix is 'd' or 'w' or 'b' ? reg.AsSpan(1, reg.Length - 2) : reg.AsSpan(1);
            if (int.TryParse(numSpan, out var rNum) && rNum is >= 8 and <= 15)
            {
                var width = suffix switch
                {
                    'd' => 32,
                    'w' => 16,
                    'b' => 8,
                    _ => 64
                };
                info = new AbiRegisterInfo($"r{rNum}", width, AbiRegisterDomain.Integer);
                return true;
            }
        }

        return false;
    }

    private static bool TryClassifyRiscVRegister(string reg, int pointerBits, out AbiRegisterInfo info)
    {
        info = default;
        if (reg is "ra" or "gp" or "tp" or "zero" or "fp"
            || (reg.Length >= 2 && reg[0] is 'x' or 'a' or 't' or 's' && int.TryParse(reg.AsSpan(1), out _)))
        {
            info = new AbiRegisterInfo(reg, pointerBits, AbiRegisterDomain.Integer);
            return true;
        }

        if (reg.Length >= 2 && reg[0] == 'f')
        {
            info = new AbiRegisterInfo(reg, 64, AbiRegisterDomain.Float);
            return true;
        }

        return false;
    }

    private static TargetAbiDescriptor Build(TargetAbi abi)
    {
        var spec = TargetAbiSpec.From(abi);
        var argMap = new Dictionary<string, string>(StringComparer.OrdinalIgnoreCase);

        switch (abi.Architecture)
        {
            case TargetArchitecture.Arm64:
            {
                var callerSaved = ImmutableArray.CreateBuilder<AbiRegisterInfo>(44);
                for (var i = 0; i <= 18; i++)
                {
                    callerSaved.Add(new AbiRegisterInfo($"x{i}", 64, AbiRegisterDomain.Integer));
                }

                callerSaved.Add(new AbiRegisterInfo("x30", 64, AbiRegisterDomain.Integer));
                for (var i = 0; i <= 7; i++)
                {
                    callerSaved.Add(new AbiRegisterInfo($"v{i}", 128, AbiRegisterDomain.SimdVector));
                }

                for (var i = 16; i <= 31; i++)
                {
                    callerSaved.Add(new AbiRegisterInfo($"v{i}", 128, AbiRegisterDomain.SimdVector));
                }

                callerSaved.Add(new AbiRegisterInfo("nzcv", 4, AbiRegisterDomain.Flags));

                var partialSaved = ImmutableArray.CreateBuilder<AbiRegisterInfo>(8);
                for (var i = 8; i <= 15; i++)
                {
                    partialSaved.Add(new AbiRegisterInfo($"v{i}", 128, AbiRegisterDomain.SimdVector, PreservedWidthBits: 64));
                }

                for (var i = 0; i <= 8; i++)
                {
                    argMap[$"x{i}"] = $"x{i}";
                    argMap[$"w{i}"] = $"x{i}";
                }

                for (var i = 0; i <= 7; i++)
                {
                    var canon = $"v{i}";
                    argMap[$"v{i}"] = canon;
                    argMap[$"q{i}"] = canon;
                    argMap[$"d{i}"] = canon;
                    argMap[$"s{i}"] = canon;
                    argMap[$"h{i}"] = canon;
                    argMap[$"b{i}"] = canon;
                }

                return new TargetAbiDescriptor(
                    abi,
                    callerSaved.ToImmutable(),
                    partialSaved.ToImmutable(),
                    [.. Enumerable.Range(0, 8).Select(i => $"x{i}"), .. Enumerable.Range(0, 8).Select(i => $"v{i}"), "x8"],
                    ["x0", "x1"],
                    ["x0", "v0"],
                    ["x1", "v1", "v2", "v3"],
                    "x0",
                    "x1",
                    "v0",
                    "x8",
                    16,
                    "sp",
                    "x29",
                    "nzcv",
                    128,
                    implicitZeroExtend32To64: true,
                    ["sp", "wsp"],
                    ["nzcv"],
                    argMap);
            }

            case TargetArchitecture.Arm32:
            {
                var callerSaved = ImmutableArray.CreateBuilder<AbiRegisterInfo>(58);
                for (var i = 0; i <= 3; i++)
                {
                    callerSaved.Add(new AbiRegisterInfo($"r{i}", 32, AbiRegisterDomain.Integer));
                    argMap[$"r{i}"] = $"r{i}";
                }

                callerSaved.Add(new AbiRegisterInfo("r12", 32, AbiRegisterDomain.Integer));
                callerSaved.Add(new AbiRegisterInfo("lr", 32, AbiRegisterDomain.Integer));
                for (var i = 0; i <= 15; i++)
                {
                    callerSaved.Add(new AbiRegisterInfo($"s{i}", 32, AbiRegisterDomain.Float));
                    argMap[$"s{i}"] = $"s{i}";
                }

                for (var i = 0; i <= 7; i++)
                {
                    callerSaved.Add(new AbiRegisterInfo($"d{i}", 64, AbiRegisterDomain.Float));
                    argMap[$"d{i}"] = $"d{i}";
                }

                for (var i = 16; i <= 31; i++)
                {
                    callerSaved.Add(new AbiRegisterInfo($"d{i}", 64, AbiRegisterDomain.Float));
                }

                for (var i = 0; i <= 3; i++)
                {
                    callerSaved.Add(new AbiRegisterInfo($"q{i}", 128, AbiRegisterDomain.SimdVector));
                }

                for (var i = 8; i <= 15; i++)
                {
                    callerSaved.Add(new AbiRegisterInfo($"q{i}", 128, AbiRegisterDomain.SimdVector));
                }

                callerSaved.Add(new AbiRegisterInfo("cpsr", 4, AbiRegisterDomain.Flags));

                return new TargetAbiDescriptor(
                    abi,
                    callerSaved.ToImmutable(),
                    [],
                    [.. Enumerable.Range(0, 4).Select(i => $"r{i}"), .. Enumerable.Range(0, 16).Select(i => $"s{i}")],
                    ["r0", "r1"],
                    ["r0", "s0", "d0"],
                    ["r1", "s1", "s2", "s3", "d1", "d2", "d3"],
                    "r0",
                    "r1",
                    "s0",
                    null,
                    -1,
                    "sp",
                    "r11",
                    "cpsr",
                    128,
                    implicitZeroExtend32To64: false,
                    ["sp", "r13"],
                    ["cpsr", "apsr", "apsr_nzcv", "fpscr"],
                    argMap);
            }

            case TargetArchitecture.X64 when abi.DataModel == TargetDataModel.LLP64
                || string.Equals(abi.CallingConvention, "Win64", StringComparison.OrdinalIgnoreCase):
            {
                ImmutableArray<AbiRegisterInfo> callerSaved =
                [
                    new("rax", 64, AbiRegisterDomain.Integer),
                    new("rcx", 64, AbiRegisterDomain.Integer),
                    new("rdx", 64, AbiRegisterDomain.Integer),
                    new("r8", 64, AbiRegisterDomain.Integer),
                    new("r9", 64, AbiRegisterDomain.Integer),
                    new("r10", 64, AbiRegisterDomain.Integer),
                    new("r11", 64, AbiRegisterDomain.Integer),
                    new("xmm0", 128, AbiRegisterDomain.Float),
                    new("xmm1", 128, AbiRegisterDomain.Float),
                    new("xmm2", 128, AbiRegisterDomain.Float),
                    new("xmm3", 128, AbiRegisterDomain.Float),
                    new("xmm4", 128, AbiRegisterDomain.Float),
                    new("xmm5", 128, AbiRegisterDomain.Float),
                    new("rflags", 4, AbiRegisterDomain.Flags)
                ];
                argMap["rcx"] = "rcx"; argMap["ecx"] = "rcx"; argMap["cx"] = "rcx"; argMap["cl"] = "rcx";
                argMap["rdx"] = "rdx"; argMap["edx"] = "rdx"; argMap["dx"] = "rdx"; argMap["dl"] = "rdx";
                argMap["r8"] = "r8"; argMap["r8d"] = "r8"; argMap["r8w"] = "r8"; argMap["r8b"] = "r8";
                argMap["r9"] = "r9"; argMap["r9d"] = "r9"; argMap["r9w"] = "r9"; argMap["r9b"] = "r9";
                for (var i = 0; i <= 3; i++)
                {
                    argMap[$"xmm{i}"] = $"xmm{i}";
                    argMap[$"ymm{i}"] = $"xmm{i}";
                }

                return new TargetAbiDescriptor(
                    abi,
                    callerSaved,
                    [],
                    ["rcx", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3"],
                    ["rax"],
                    ["rax", "xmm0"],
                    [],
                    "rax",
                    null,
                    "xmm0",
                    null,
                    -1,
                    "rsp",
                    "rbp",
                    "rflags",
                    128,
                    implicitZeroExtend32To64: true,
                    ["rsp", "esp", "sp", "spl"],
                    ["rflags", "eflags", "flags"],
                    argMap);
            }

            case TargetArchitecture.X64:
            {
                var callerSaved = ImmutableArray.CreateBuilder<AbiRegisterInfo>(26);
                foreach (var name in new[] { "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11" })
                {
                    callerSaved.Add(new AbiRegisterInfo(name, 64, AbiRegisterDomain.Integer));
                }

                for (var i = 0; i <= 15; i++)
                {
                    callerSaved.Add(new AbiRegisterInfo($"xmm{i}", 128, AbiRegisterDomain.Float));
                }

                callerSaved.Add(new AbiRegisterInfo("rflags", 4, AbiRegisterDomain.Flags));

                argMap["rdi"] = "rdi"; argMap["edi"] = "rdi"; argMap["di"] = "rdi"; argMap["dil"] = "rdi";
                argMap["rsi"] = "rsi"; argMap["esi"] = "rsi"; argMap["si"] = "rsi"; argMap["sil"] = "rsi";
                argMap["rdx"] = "rdx"; argMap["edx"] = "rdx"; argMap["dx"] = "rdx"; argMap["dl"] = "rdx";
                argMap["rcx"] = "rcx"; argMap["ecx"] = "rcx"; argMap["cx"] = "rcx"; argMap["cl"] = "rcx";
                argMap["r8"] = "r8"; argMap["r8d"] = "r8"; argMap["r8w"] = "r8"; argMap["r8b"] = "r8";
                argMap["r9"] = "r9"; argMap["r9d"] = "r9"; argMap["r9w"] = "r9"; argMap["r9b"] = "r9";
                for (var i = 0; i <= 7; i++)
                {
                    argMap[$"xmm{i}"] = $"xmm{i}";
                    argMap[$"ymm{i}"] = $"xmm{i}";
                }

                return new TargetAbiDescriptor(
                    abi,
                    callerSaved.ToImmutable(),
                    [],
                    ["rdi", "rsi", "rdx", "rcx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7"],
                    ["rax", "rdx"],
                    ["rax", "rdx", "xmm0"],
                    ["rdx", "xmm1"],
                    "rax",
                    "rdx",
                    "xmm0",
                    null,
                    -1,
                    "rsp",
                    "rbp",
                    "rflags",
                    128,
                    implicitZeroExtend32To64: true,
                    ["rsp", "esp", "sp", "spl"],
                    ["rflags", "eflags", "flags"],
                    argMap);
            }

            case TargetArchitecture.X86:
            {
                ImmutableArray<AbiRegisterInfo> callerSaved =
                [
                    new("eax", 32, AbiRegisterDomain.Integer),
                    new("ecx", 32, AbiRegisterDomain.Integer),
                    new("edx", 32, AbiRegisterDomain.Integer),
                    new("st0", 80, AbiRegisterDomain.Float),
                    new("eflags", 4, AbiRegisterDomain.Flags)
                ];

                return new TargetAbiDescriptor(
                    abi,
                    callerSaved,
                    [],
                    [],
                    ["eax", "edx"],
                    ["eax", "edx", "st0"],
                    ["edx"],
                    "eax",
                    "edx",
                    "st0",
                    null,
                    -1,
                    "esp",
                    "ebp",
                    "eflags",
                    0,
                    implicitZeroExtend32To64: false,
                    ["esp", "sp"],
                    ["eflags", "flags"],
                    argMap);
            }

            default:
            {
                foreach (var reg in spec.IntArgumentRegisters)
                {
                    argMap[reg] = reg;
                }

                foreach (var reg in spec.FloatArgumentRegisters)
                {
                    argMap[reg] = reg;
                }

                return new TargetAbiDescriptor(
                    abi,
                    [],
                    [],
                    [.. spec.IntArgumentRegisters, .. spec.FloatArgumentRegisters],
                    spec.SecondIntReturnRegister is null
                        ? [spec.IntReturnRegister]
                        : [spec.IntReturnRegister, spec.SecondIntReturnRegister],
                    [spec.IntReturnRegister, spec.FloatReturnRegister],
                    spec.SecondIntReturnRegister is null ? [] : [spec.SecondIntReturnRegister],
                    spec.IntReturnRegister,
                    spec.SecondIntReturnRegister,
                    spec.FloatReturnRegister,
                    spec.IndirectReturnRegister == spec.IntReturnRegister ? null : spec.IndirectReturnRegister,
                    -1,
                    spec.StackPointerRegister,
                    spec.FramePointerRegister,
                    "flags",
                    abi.PointerSize == 8 ? 128 : 64,
                    implicitZeroExtend32To64: false,
                    [spec.StackPointerRegister],
                    ["flags"],
                    argMap);
            }
        }
    }
}
