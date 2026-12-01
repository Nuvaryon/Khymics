using System.Diagnostics;

namespace Khymics.Decompiler.Dynamic;

/// <summary>所有执行后端共用的硬预算计数器。</summary>
public sealed class ProbeBudgetGuard
{
    private readonly ProbeConfig _config;
    private readonly CancellationToken _cancellationToken;
    private readonly Stopwatch _clock = Stopwatch.StartNew();
    private int _callDepth;
    private int _callCount;
    private int _instructionCount;
    private int _traceEntries;
    private int _unmappedPages;
    private long _mappedBytes;

    public ProbeBudgetGuard(
        ProbeConfig config,
        CancellationToken cancellationToken = default)
    {
        config.Validate();
        _config = config;
        _cancellationToken = cancellationToken;
    }

    public StopReason? FailureReason { get; private set; }

    public int InstructionCount => _instructionCount;

    public long PeakMappedBytes { get; private set; }

    public bool ConsumeInstruction(int traceEntries = 1)
    {
        if (!CheckExternalStop())
        {
            return false;
        }

        if (_instructionCount >= _config.InstructionBudget)
        {
            return Fail(StopReason.InstructionBudgetExceeded);
        }

        _instructionCount++;
        return ConsumeTraceEntries(traceEntries);
    }

    public bool ConsumeTraceEntries(int count)
    {
        if (count < 0)
        {
            throw new ArgumentOutOfRangeException(nameof(count));
        }

        if (count > _config.TraceEntryBudget - _traceEntries)
        {
            return Fail(StopReason.TraceBudgetExceeded);
        }

        _traceEntries += count;
        return true;
    }

    public bool ReserveMemory(long byteCount)
    {
        if (byteCount < 0)
        {
            throw new ArgumentOutOfRangeException(nameof(byteCount));
        }

        if (byteCount > _config.MemoryBudgetBytes - _mappedBytes)
        {
            return Fail(StopReason.MemoryBudgetExceeded);
        }

        _mappedBytes += byteCount;
        PeakMappedBytes = Math.Max(PeakMappedBytes, _mappedBytes);
        return true;
    }

    public void ReleaseMemory(long byteCount)
    {
        if (byteCount < 0 || byteCount > _mappedBytes)
        {
            throw new ArgumentOutOfRangeException(nameof(byteCount));
        }

        _mappedBytes -= byteCount;
    }

    public bool ConsumeUnmappedPage()
    {
        if (_unmappedPages >= _config.UnmappedPageBudget)
        {
            return Fail(StopReason.UnmappedPageBudgetExceeded);
        }

        _unmappedPages++;
        return true;
    }

    public bool EnterCall()
    {
        if (_callCount >= _config.CallBudget)
        {
            return Fail(StopReason.CallBudgetExceeded);
        }

        if (_callDepth >= _config.CallDepthBudget)
        {
            return Fail(StopReason.CallDepthExceeded);
        }

        _callCount++;
        _callDepth++;
        return true;
    }

    public void LeaveCall()
    {
        if (_callDepth > 0)
        {
            _callDepth--;
        }
    }

    public int CallDepth => _callDepth;

    public bool CheckExternalStop()
    {
        if (FailureReason is not null)
        {
            return false;
        }

        if (_cancellationToken.IsCancellationRequested)
        {
            return Fail(StopReason.Cancelled);
        }

        return _clock.Elapsed <= _config.WallClockBudget
            || Fail(StopReason.WallClockBudgetExceeded);
    }

    public bool Fail(StopReason reason)
    {
        FailureReason ??= reason;
        return false;
    }
}
