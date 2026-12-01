namespace Khymics.Decompiler.Model;

public enum TargetArchitecture
{
    Arm64,
    Arm32,
    X64
}

public enum TargetEndianness
{
    Little,
    Big
}

public sealed record TargetAbi(
    TargetArchitecture Architecture,
    int PointerSize,
    TargetEndianness Endianness,
    string CallingConvention)
{
    public static TargetAbi Aapcs64 { get; } =
        new(TargetArchitecture.Arm64, 8, TargetEndianness.Little, "AAPCS64");

    public static TargetAbi Aapcs32 { get; } =
        new(TargetArchitecture.Arm32, 4, TargetEndianness.Little, "AAPCS32");
}
