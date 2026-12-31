using Khymics.Decompiler.Binary;

namespace Khymics.Decompiler.Model;

public enum TargetArchitecture
{
    Arm64 = 0,
    AArch64 = Arm64,
    Arm32 = 1,
    X64 = 2,
    X86 = 3,
    RiscV32 = 4,
    RiscV64 = 5
}

public enum TargetEndianness
{
    Little,
    Big
}

public enum TargetDataModel
{
    ILP32,
    LP64,
    LLP64
}

public sealed record TargetAbi(
    TargetArchitecture Architecture,
    int PointerSize,
    TargetEndianness Endianness,
    string CallingConvention)
{
    public TargetDataModel DataModel { get; init; } =
        PointerSize == 4 ? TargetDataModel.ILP32 : TargetDataModel.LP64;

    public int LongSizeBytes => DataModel == TargetDataModel.LP64 ? 8 : 4;

    public int ObjectHeaderBytes => checked(PointerSize * 2);

    public bool IsLittleEndian => Endianness == TargetEndianness.Little;

    public int InstructionAlignment => TargetAbiSpec.InstructionAlignmentFor(Architecture);

    public TargetAbiSpec ToSpec(bool isWindowsX86 = false) =>
        TargetAbiSpec.From(this, isWindowsX86);

    public static TargetAbi Aapcs64 { get; } =
        new(TargetArchitecture.Arm64, 8, TargetEndianness.Little, "AAPCS64")
        {
            DataModel = TargetDataModel.LP64
        };

    public static TargetAbi AppleArm64 { get; } =
        new(TargetArchitecture.Arm64, 8, TargetEndianness.Little, "AppleARM64")
        {
            DataModel = TargetDataModel.LP64
        };

    public static TargetAbi WinArm64 { get; } =
        new(TargetArchitecture.Arm64, 8, TargetEndianness.Little, "WinARM64")
        {
            DataModel = TargetDataModel.LLP64
        };

    public static TargetAbi Aapcs32 { get; } =
        new(TargetArchitecture.Arm32, 4, TargetEndianness.Little, "AAPCS32")
        {
            DataModel = TargetDataModel.ILP32
        };

    public static TargetAbi Win64 { get; } =
        new(TargetArchitecture.X64, 8, TargetEndianness.Little, "Win64")
        {
            DataModel = TargetDataModel.LLP64
        };

    public static TargetAbi SysV_x64 { get; } =
        new(TargetArchitecture.X64, 8, TargetEndianness.Little, "SysV_x64")
        {
            DataModel = TargetDataModel.LP64
        };

    public static TargetAbi X86_Cdecl { get; } =
        new(TargetArchitecture.X86, 4, TargetEndianness.Little, "x86_cdecl")
        {
            DataModel = TargetDataModel.ILP32
        };

    public static TargetAbi X86_Stdcall { get; } =
        new(TargetArchitecture.X86, 4, TargetEndianness.Little, "x86_stdcall")
        {
            DataModel = TargetDataModel.ILP32
        };

    public static TargetAbi RiscV_LP64D { get; } =
        new(TargetArchitecture.RiscV64, 8, TargetEndianness.Little, "RV64_LP64D")
        {
            DataModel = TargetDataModel.LP64
        };

    public static TargetAbi RiscV_ILP32D { get; } =
        new(TargetArchitecture.RiscV32, 4, TargetEndianness.Little, "RV32_ILP32D")
        {
            DataModel = TargetDataModel.ILP32
        };
}

public sealed record TargetAbiSpec(
    TargetAbi Abi,
    int Int64AlignmentBytes,
    int DoubleAlignmentBytes,
    IReadOnlyList<string> IntArgumentRegisters,
    IReadOnlyList<string> FloatArgumentRegisters,
    string IntReturnRegister,
    string? SecondIntReturnRegister,
    string FloatReturnRegister,
    string? IndirectReturnRegister,
    string StackPointerRegister,
    string FramePointerRegister,
    int StackAlignmentBytes,
    int ShadowSpaceBytes,
    bool SupportsHomogeneousFloatAggregate,
    int MaxDirectAggregateReturnBytes,
    bool RequirePowerOfTwoAggregateReturn,
    int IntArgBaseIndex,
    int FloatArgBaseIndex)
{
    public int PointerSize => Abi.PointerSize;

    public TargetDataModel DataModel => Abi.DataModel;

    public int LongSizeBytes => Abi.LongSizeBytes;

    public int ObjectHeaderBytes => Abi.ObjectHeaderBytes;

    public bool IsLittleEndian => Abi.IsLittleEndian;

    public int InstructionAlignment => Abi.InstructionAlignment;

    public static TargetAbiSpec Aapcs64 { get; } = From(TargetAbi.Aapcs64);

    public static TargetAbiSpec ForPointerSize(int pointerSize) =>
        pointerSize == 4 ? From(TargetAbi.Aapcs32) : Aapcs64;

    public static TargetAbiSpec From(BinaryFormat format, BinaryArchitecture architecture, bool isLittleEndian = true)
    {
        var endian = isLittleEndian ? TargetEndianness.Little : TargetEndianness.Big;
        TargetAbi abi = (format, architecture) switch
        {
            (BinaryFormat.MachO, BinaryArchitecture.AArch64) => TargetAbi.AppleArm64,
            (BinaryFormat.Pe, BinaryArchitecture.AArch64) => TargetAbi.WinArm64,
            (_, BinaryArchitecture.AArch64) => TargetAbi.Aapcs64,
            (_, BinaryArchitecture.Arm32) => TargetAbi.Aapcs32,
            (BinaryFormat.Pe, BinaryArchitecture.X64) => TargetAbi.Win64,
            (_, BinaryArchitecture.X64) => TargetAbi.SysV_x64,
            (_, BinaryArchitecture.X86) => TargetAbi.X86_Cdecl,
            (_, BinaryArchitecture.RiscV64) => TargetAbi.RiscV_LP64D,
            (_, BinaryArchitecture.RiscV32) => TargetAbi.RiscV_ILP32D,
            _ => TargetAbi.Aapcs64
        };
        if (abi.Endianness != endian)
        {
            abi = abi with { Endianness = endian };
        }

        return From(abi, isWindowsX86: format == BinaryFormat.Pe && architecture == BinaryArchitecture.X86);
    }

    public static TargetAbiSpec From(TargetAbi abi, bool isWindowsX86 = false)
    {
        ArgumentNullException.ThrowIfNull(abi);
        return abi.Architecture switch
        {
            TargetArchitecture.Arm64 => new TargetAbiSpec(
                abi,
                Int64AlignmentBytes: 8,
                DoubleAlignmentBytes: 8,
                IntArgumentRegisters: ["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"],
                FloatArgumentRegisters: ["v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7"],
                IntReturnRegister: "x0",
                SecondIntReturnRegister: "x1",
                FloatReturnRegister: "v0",
                IndirectReturnRegister: "x8",
                StackPointerRegister: "sp",
                FramePointerRegister: "x29",
                StackAlignmentBytes: 16,
                ShadowSpaceBytes: 0,
                SupportsHomogeneousFloatAggregate: true,
                MaxDirectAggregateReturnBytes: 16,
                RequirePowerOfTwoAggregateReturn: false,
                IntArgBaseIndex: 0,
                FloatArgBaseIndex: 8),

            TargetArchitecture.Arm32 => new TargetAbiSpec(
                abi,
                Int64AlignmentBytes: 8,
                DoubleAlignmentBytes: 8,
                IntArgumentRegisters: ["r0", "r1", "r2", "r3"],
                FloatArgumentRegisters: ["s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "s12", "s13", "s14", "s15"],
                IntReturnRegister: "r0",
                SecondIntReturnRegister: "r1",
                FloatReturnRegister: "s0",
                IndirectReturnRegister: "r0",
                StackPointerRegister: "sp",
                FramePointerRegister: "r11",
                StackAlignmentBytes: 8,
                ShadowSpaceBytes: 0,
                SupportsHomogeneousFloatAggregate: true,
                MaxDirectAggregateReturnBytes: 4,
                RequirePowerOfTwoAggregateReturn: false,
                IntArgBaseIndex: 0,
                FloatArgBaseIndex: 4),

            TargetArchitecture.X64 when abi.DataModel == TargetDataModel.LLP64
                || string.Equals(abi.CallingConvention, "Win64", StringComparison.OrdinalIgnoreCase) => new TargetAbiSpec(
                abi,
                Int64AlignmentBytes: 8,
                DoubleAlignmentBytes: 8,
                IntArgumentRegisters: ["rcx", "rdx", "r8", "r9"],
                FloatArgumentRegisters: ["xmm0", "xmm1", "xmm2", "xmm3"],
                IntReturnRegister: "rax",
                SecondIntReturnRegister: null,
                FloatReturnRegister: "xmm0",
                IndirectReturnRegister: "rcx",
                StackPointerRegister: "rsp",
                FramePointerRegister: "rbp",
                StackAlignmentBytes: 16,
                ShadowSpaceBytes: 32,
                SupportsHomogeneousFloatAggregate: false,
                MaxDirectAggregateReturnBytes: 8,
                RequirePowerOfTwoAggregateReturn: true,
                IntArgBaseIndex: 0,
                FloatArgBaseIndex: 4),

            TargetArchitecture.X64 => new TargetAbiSpec(
                abi,
                Int64AlignmentBytes: 8,
                DoubleAlignmentBytes: 8,
                IntArgumentRegisters: ["rdi", "rsi", "rdx", "rcx", "r8", "r9"],
                FloatArgumentRegisters: ["xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7"],
                IntReturnRegister: "rax",
                SecondIntReturnRegister: "rdx",
                FloatReturnRegister: "xmm0",
                IndirectReturnRegister: "rdi",
                StackPointerRegister: "rsp",
                FramePointerRegister: "rbp",
                StackAlignmentBytes: 16,
                ShadowSpaceBytes: 0,
                SupportsHomogeneousFloatAggregate: false,
                MaxDirectAggregateReturnBytes: 16,
                RequirePowerOfTwoAggregateReturn: false,
                IntArgBaseIndex: 0,
                FloatArgBaseIndex: 6),

            TargetArchitecture.X86 => new TargetAbiSpec(
                abi,
                Int64AlignmentBytes: isWindowsX86 ? 8 : 4,
                DoubleAlignmentBytes: isWindowsX86 ? 8 : 4,
                IntArgumentRegisters: [],
                FloatArgumentRegisters: [],
                IntReturnRegister: "eax",
                SecondIntReturnRegister: "edx",
                FloatReturnRegister: "st0",
                IndirectReturnRegister: null,
                StackPointerRegister: "esp",
                FramePointerRegister: "ebp",
                StackAlignmentBytes: isWindowsX86 ? 4 : 16,
                ShadowSpaceBytes: 0,
                SupportsHomogeneousFloatAggregate: false,
                MaxDirectAggregateReturnBytes: isWindowsX86 ? 8 : 4,
                RequirePowerOfTwoAggregateReturn: isWindowsX86,
                IntArgBaseIndex: 0,
                FloatArgBaseIndex: 0),

            TargetArchitecture.RiscV64 => new TargetAbiSpec(
                abi,
                Int64AlignmentBytes: 8,
                DoubleAlignmentBytes: 8,
                IntArgumentRegisters: ["a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7"],
                FloatArgumentRegisters: ["fa0", "fa1", "fa2", "fa3", "fa4", "fa5", "fa6", "fa7"],
                IntReturnRegister: "a0",
                SecondIntReturnRegister: "a1",
                FloatReturnRegister: "fa0",
                IndirectReturnRegister: "a0",
                StackPointerRegister: "sp",
                FramePointerRegister: "s0",
                StackAlignmentBytes: 16,
                ShadowSpaceBytes: 0,
                SupportsHomogeneousFloatAggregate: false,
                MaxDirectAggregateReturnBytes: 16,
                RequirePowerOfTwoAggregateReturn: false,
                IntArgBaseIndex: 0,
                FloatArgBaseIndex: 8),

            TargetArchitecture.RiscV32 => new TargetAbiSpec(
                abi,
                Int64AlignmentBytes: 8,
                DoubleAlignmentBytes: 8,
                IntArgumentRegisters: ["a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7"],
                FloatArgumentRegisters: ["fa0", "fa1", "fa2", "fa3", "fa4", "fa5", "fa6", "fa7"],
                IntReturnRegister: "a0",
                SecondIntReturnRegister: "a1",
                FloatReturnRegister: "fa0",
                IndirectReturnRegister: "a0",
                StackPointerRegister: "sp",
                FramePointerRegister: "s0",
                StackAlignmentBytes: 16,
                ShadowSpaceBytes: 0,
                SupportsHomogeneousFloatAggregate: false,
                MaxDirectAggregateReturnBytes: 8,
                RequirePowerOfTwoAggregateReturn: false,
                IntArgBaseIndex: 0,
                FloatArgBaseIndex: 8),

            _ => throw new ArgumentOutOfRangeException(nameof(abi), $"未支持的架构：{abi.Architecture}")
        };
    }

    public static int InstructionAlignmentFor(TargetArchitecture architecture) => architecture switch
    {
        TargetArchitecture.Arm64 or TargetArchitecture.RiscV64 or TargetArchitecture.RiscV32 => 4,
        TargetArchitecture.Arm32 => 2,
        _ => 1
    };

    public static int InstructionAlignmentFor(BinaryArchitecture architecture) => architecture switch
    {
        BinaryArchitecture.AArch64 or BinaryArchitecture.RiscV64 or BinaryArchitecture.RiscV32 => 4,
        BinaryArchitecture.Arm32 => 2,
        _ => 1
    };
}
