using Khymics.Decompiler.Dynamic;

namespace Khymics.Decompiler.Dynamic.Unicorn;

internal sealed partial class UnicornSession
{
    private void OnCode(
        IntPtr engine,
        ulong address,
        uint size,
        IntPtr userData)
    {
        try
        {
            if (address == _layout.ReturnMarker)
            {
                StopFromCallback(engine, StopReason.ReturnMarker);
                return;
            }

            if (!_budget.ConsumeInstruction())
            {
                StopFromCallback(engine, _budget.FailureReason!.Value);
                return;
            }

            _currentAddress = address;
            _addresses.Add(address);
            var flow = ArmCallDecoder.Decode(_engine, _request, address, size);
            if (flow.IsReturn)
            {
                if (IsPltAddress(address))
                {
                    _hitPlt = true;
                    StopFromCallback(engine, StopReason.PltReturnStub);
                    return;
                }

                _budget.LeaveCall();
            }

            if (!flow.IsCall)
            {
                return;
            }

            if (!_budget.EnterCall() || !_budget.ConsumeTraceEntries(1))
            {
                StopFromCallback(engine, _budget.FailureReason!.Value);
                return;
            }

            _calls.Add(new(
                address,
                flow.Target,
                flow.Kind,
                _budget.CallDepth));
        }
        catch (Exception exception)
        {
            FailCallback(engine, exception);
        }
    }

    private void OnMemory(
        IntPtr engine,
        UcMemoryType type,
        ulong address,
        int size,
        long value,
        IntPtr userData)
    {
        try
        {
            var kind = type switch
            {
                UcMemoryType.Write => MemoryAccessKind.Write,
                UcMemoryType.ReadAfter => MemoryAccessKind.Read,
                _ => (MemoryAccessKind?)null
            };
            if (kind is null)
            {
                return;
            }

            if (size <= 0 || !_budget.ConsumeTraceEntries(1))
            {
                StopFromCallback(
                    engine,
                    _budget.FailureReason ?? StopReason.Fault);
                return;
            }

            ulong? bits = size <= sizeof(ulong) ? unchecked((ulong)value) : null;
            _accesses.Add(new(
                _currentAddress,
                address,
                size,
                kind.Value,
                bits));
        }
        catch (Exception exception)
        {
            FailCallback(engine, exception);
        }
    }

    private bool OnInvalidMemory(
        IntPtr engine,
        UcMemoryType type,
        ulong address,
        int size,
        long value,
        IntPtr userData)
    {
        try
        {
            if (type is UcMemoryType.ReadProtected
                or UcMemoryType.WriteProtected
                or UcMemoryType.FetchProtected)
            {
                StopFromCallback(engine, StopReason.ProtectedMemory);
                return false;
            }

            if (type == UcMemoryType.FetchUnmapped
                || !_config.AllowSyntheticZeroPages)
            {
                StopFromCallback(engine, StopReason.UnmappedMemory);
                return false;
            }

            if (!_budget.ConsumeUnmappedPage()
                || !_budget.ReserveMemory(checked((long)UnicornMemoryMap.PageSize)))
            {
                StopFromCallback(engine, _budget.FailureReason!.Value);
                return false;
            }

            var page = UnicornMemoryMap.AlignDown(address);
            var error = UnicornNative.MemoryMap(
                _engine,
                page,
                checked((nuint)UnicornMemoryMap.PageSize),
                (uint)(ProbeMemoryPermissions.Read | ProbeMemoryPermissions.Write));
            if (error != UcError.Ok)
            {
                StopFromCallback(engine, StopReason.UnmappedMemory);
                _diagnostic = $"零填页映射失败：{error}。";
                return false;
            }

            _usedZeroPage = true;
            return true;
        }
        catch (Exception exception)
        {
            FailCallback(engine, exception);
            return false;
        }
    }

    private bool IsPltAddress(ulong address) =>
        _request.Segments.Any(segment =>
            (segment.IsPlt
                || segment.Name.Contains("plt", StringComparison.OrdinalIgnoreCase))
            && address >= segment.Address
            && address - segment.Address < segment.EffectiveSize);

    private void FailCallback(IntPtr engine, Exception exception)
    {
        _diagnostic = $"Unicorn hook 异常：{exception.Message}";
        StopFromCallback(engine, StopReason.Fault);
    }

    private void StopFromCallback(IntPtr engine, StopReason reason)
    {
        _explicitStop ??= reason;
        _ = UnicornNative.Stop(engine);
    }
}
