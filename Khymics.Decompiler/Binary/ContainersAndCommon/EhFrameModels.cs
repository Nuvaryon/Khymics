using System.Collections.Immutable;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Binary;

public sealed record EhFrameCie(
    ulong EntryOffset,
    byte Version,
    string Augmentation,
    byte? FdePointerEncoding,
    byte? LsdaEncoding = null);

public sealed record EhFrameFde(
    ulong EntryOffset,
    ulong CieOffset,
    ulong StartAddress,
    ulong AddressRange,
    ulong? LsdaAddress = null)
{
    public ulong EndAddress => checked(StartAddress + AddressRange);

    public bool Contains(ulong address) =>
        address >= StartAddress && address - StartAddress < AddressRange;
}

public sealed record EhFrameParseResult(
    ImmutableArray<EhFrameCie> Cies,
    ImmutableArray<EhFrameFde> Fdes,
    ImmutableArray<DecompilerDiagnostic> Diagnostics)
{
    public static EhFrameParseResult Empty { get; } = new([], [], []);
}
