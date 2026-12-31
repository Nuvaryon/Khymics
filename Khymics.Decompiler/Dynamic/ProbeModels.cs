using System.Collections.Immutable;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Dynamic;

public enum ProbeCase
{
    /// <summary>全零标量与空指针。</summary>
    Z,
    /// <summary>有效指针链与低幅标量。</summary>
    L,
    /// <summary>关键字节/位翻转与边界标量。</summary>
    B,
    /// <summary>最小布局对象头与高幅标量。</summary>
    H
}

[Flags]
public enum ProbeMemoryPermissions
{
    None = 0,
    Read = 1,
    Write = 2,
    Execute = 4
}

public enum MemoryAccessKind
{
    Read,
    Write
}

public enum CallKind
{
    Direct,
    Indirect
}

public enum StopReason
{
    Returned,
    ReturnMarker,
    NativeLibraryUnavailable,
    InstructionBudgetExceeded,
    WallClockBudgetExceeded,
    UnmappedPageBudgetExceeded,
    CallBudgetExceeded,
    CallDepthExceeded,
    MemoryBudgetExceeded,
    TraceBudgetExceeded,
    UnmappedMemory,
    ProtectedMemory,
    InvalidInstruction,
    PltReturnStub,
    InterpreterUnsupported,
    Cancelled,
    Fault
}

public static class StopReasonExtensions
{
    public static bool IsSuccessful(this StopReason reason) =>
        reason is StopReason.Returned or StopReason.ReturnMarker;

    public static bool IsBudgetExceeded(this StopReason reason) =>
        reason is StopReason.InstructionBudgetExceeded
            or StopReason.WallClockBudgetExceeded
            or StopReason.UnmappedPageBudgetExceeded
            or StopReason.CallBudgetExceeded
            or StopReason.CallDepthExceeded
            or StopReason.MemoryBudgetExceeded
            or StopReason.TraceBudgetExceeded;
}

public sealed record ProbeConfig
{
    public static ProbeConfig Default { get; } = new();

    public int InstructionBudget { get; init; } = 100_000;
    public TimeSpan WallClockBudget { get; init; } = TimeSpan.FromMilliseconds(250);
    public int UnmappedPageBudget { get; init; }
    public int CallBudget { get; init; } = 256;
    public int CallDepthBudget { get; init; } = 32;
    public long MemoryBudgetBytes { get; init; } = 32L * 1024 * 1024;
    public int TraceEntryBudget { get; init; } = 250_000;
    public int StackSizeBytes { get; init; } = 1024 * 1024;
    public bool AllowSyntheticZeroPages { get; init; }

    public void Validate()
    {
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(InstructionBudget);
        ArgumentOutOfRangeException.ThrowIfNegative(UnmappedPageBudget);
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(CallBudget);
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(CallDepthBudget);
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(MemoryBudgetBytes);
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(TraceEntryBudget);
        ArgumentOutOfRangeException.ThrowIfLessThan(StackSizeBytes, 4096);
        if (WallClockBudget <= TimeSpan.Zero)
        {
            throw new ArgumentOutOfRangeException(
                nameof(WallClockBudget),
                "墙钟预算必须大于零。");
        }

        if (AllowSyntheticZeroPages && UnmappedPageBudget == 0)
        {
            throw new ArgumentException("启用零填页时，未映射页预算必须大于零。");
        }
    }
}

public sealed record ProbeSegment(
    string Name,
    ulong Address,
    byte[] Data,
    ProbeMemoryPermissions Permissions,
    ulong MemorySize = 0,
    bool IsPlt = false)
{
    public ulong EffectiveSize => MemorySize == 0 ? checked((ulong)Data.Length) : MemorySize;
}

public sealed record SentinelSlot(
    string Name,
    ulong Address,
    int Size,
    byte[] InitialData,
    bool Writable = true)
{
    public bool Contains(ulong value) =>
        Size > 0 && value >= Address && value - Address < (ulong)Size;
}

public sealed record ProbeRegisterValue(string Name, ulong Value);

public sealed record ProbeRequest(
    ulong EntryAddress,
    TargetAbi Abi,
    ProbeCase Case,
    ImmutableArray<ProbeSegment> Segments,
    ImmutableArray<SentinelSlot> Sentinels,
    ImmutableArray<ProbeRegisterValue> Registers,
    string ImageHash,
    string ProfileHash,
    bool Arm32Thumb = false,
    bool ExpectsReturnValue = true)
{
    public static ProbeRequest Create(
        ulong entryAddress,
        TargetAbi abi,
        ProbeCase probeCase,
        IEnumerable<ProbeSegment> segments,
        IEnumerable<SentinelSlot>? sentinels,
        IEnumerable<ProbeRegisterValue>? registers,
        string imageHash,
        string profileHash,
        bool arm32Thumb = false,
        bool expectsReturnValue = true) =>
        new(
            entryAddress,
            abi,
            probeCase,
            segments.ToImmutableArray(),
            sentinels?.ToImmutableArray() ?? [],
            registers?.ToImmutableArray() ?? [],
            imageHash,
            profileHash,
            arm32Thumb,
            expectsReturnValue);
}

public sealed record MemoryAccess(
    ulong InstructionAddress,
    ulong Address,
    int Size,
    MemoryAccessKind Kind,
    ulong? Value = null,
    string? ValueExpression = null);

public sealed record CallObservation(
    ulong InstructionAddress,
    ulong Target,
    CallKind Kind,
    int Depth);

public sealed record RawTrace(
    ProbeCase Case,
    ImmutableArray<ulong> ExecutedAddresses,
    ImmutableArray<MemoryAccess> MemoryAccesses,
    ImmutableArray<CallObservation> Calls,
    ulong? ReturnValue,
    string? ReturnExpression,
    StopReason StopReason,
    bool UsedSyntheticZeroPage,
    bool HitPltReturnStub,
    int InstructionCount,
    long PeakMappedBytes,
    string? Diagnostic = null)
{
    public static RawTrace Empty(
        ProbeCase probeCase,
        StopReason reason,
        string? diagnostic = null) =>
        new(
            probeCase,
            [],
            [],
            [],
            null,
            null,
            reason,
            false,
            reason == StopReason.PltReturnStub,
            0,
            0,
            diagnostic);
}

public sealed record ProbeAvailability(bool IsAvailable, string? Reason)
{
    public static ProbeAvailability Available { get; } = new(true, null);
}

public interface IProbeExecutor
{
    string Name { get; }

    ProbeAvailability Availability { get; }

    ValueTask<RawTrace> ExecuteAsync(
        ProbeRequest request,
        ProbeConfig config,
        CancellationToken cancellationToken = default);
}
