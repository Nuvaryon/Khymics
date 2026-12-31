using System.Collections.Immutable;
using Khymics.Decompiler.Dynamic;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Dynamic.Unicorn;

internal sealed partial class UnicornSession : IDisposable
{
    private readonly SafeUnicornHandle _engine;
    private readonly ProbeRequest _request;
    private readonly ProbeConfig _config;
    private readonly ProbeBudgetGuard _budget;
    private readonly UnicornRuntimeLayout _layout;
    private readonly UnicornMemoryMap _map;
    private readonly List<ulong> _addresses = [];
    private readonly List<MemoryAccess> _accesses = [];
    private readonly List<CallObservation> _calls = [];
    private readonly List<nuint> _hooks = [];
    private readonly UnicornNative.CodeHook _codeHook;
    private readonly UnicornNative.MemoryHook _memoryHook;
    private readonly UnicornNative.InvalidMemoryHook _invalidMemoryHook;
    private StopReason? _explicitStop;
    private string? _diagnostic;
    private ulong _currentAddress;
    private bool _usedZeroPage;
    private bool _hitPlt;

    public UnicornSession(
        SafeUnicornHandle engine,
        ProbeRequest request,
        ProbeConfig config,
        ProbeBudgetGuard budget,
        UnicornRuntimeLayout layout,
        UnicornMemoryMap map)
    {
        _engine = engine;
        _request = request;
        _config = config;
        _budget = budget;
        _layout = layout;
        _map = map;
        _codeHook = OnCode;
        _memoryHook = OnMemory;
        _invalidMemoryHook = OnInvalidMemory;
    }

    public RawTrace Run()
    {
        InstallHooks();
        var begin = _request.Arm32Thumb
            ? _request.EntryAddress | 1UL
            : _request.EntryAddress;
        var until = checked(
            _layout.ReturnMarker + (ulong)UnicornRequestSupport.ReturnMarkerBytes(_request).Length);
        var timeout = checked((ulong)Math.Max(
            1,
            Math.Ceiling(_config.WallClockBudget.TotalMilliseconds * 1000)));
        var error = UnicornNative.Emulate(
            _engine,
            begin,
            until,
            timeout,
            0);

        var reason = ResolveStopReason(error);
        ulong? returnValue = null;
        if (reason.IsSuccessful() && _request.ExpectsReturnValue)
        {
            var intReturnReg = TargetAbiDescriptor.For(_request.Abi).IntReturnRegister;
            if (UnicornRequestSupport.TryGetRegister(_request, intReturnReg, out var returnRegister)
                && UnicornNative.RegisterRead(_engine, returnRegister, out var value) == UcError.Ok)
            {
                returnValue = _request.Abi.PointerSize == 4 ? value & uint.MaxValue : value;
            }
        }

        return new(
            _request.Case,
            _addresses.ToImmutableArray(),
            _accesses.ToImmutableArray(),
            _calls.ToImmutableArray(),
            returnValue,
            BehaviorDigestBuilder.NormalizeValue(_request, returnValue),
            reason,
            _usedZeroPage,
            _hitPlt,
            _budget.InstructionCount,
            _budget.PeakMappedBytes,
            _diagnostic ?? ErrorDiagnostic(error));
    }

    public void Dispose()
    {
        foreach (var hook in _hooks)
        {
            _ = UnicornNative.DeleteHook(_engine, hook);
        }

        _engine.Dispose();
    }

    private void InstallHooks()
    {
        UnicornNative.ThrowIfError(
            UnicornNative.AddCodeHook(
                _engine,
                out var code,
                UcHookType.Code,
                _codeHook,
                IntPtr.Zero,
                1,
                0),
            "uc_hook_add(code)");
        _hooks.Add(code);

        UnicornNative.ThrowIfError(
            UnicornNative.AddMemoryHook(
                _engine,
                out var memory,
                UcHookType.MemoryReadAfter | UcHookType.MemoryWrite,
                _memoryHook,
                IntPtr.Zero,
                1,
                0),
            "uc_hook_add(memory)");
        _hooks.Add(memory);

        UnicornNative.ThrowIfError(
            UnicornNative.AddInvalidMemoryHook(
                _engine,
                out var invalid,
                UcHookType.MemoryUnmapped | UcHookType.MemoryProtected,
                _invalidMemoryHook,
                IntPtr.Zero,
                1,
                0),
            "uc_hook_add(invalid-memory)");
        _hooks.Add(invalid);
    }

    private StopReason ResolveStopReason(UcError error)
    {
        if (_explicitStop is not null)
        {
            return _explicitStop.Value;
        }

        if (_budget.FailureReason is not null)
        {
            return _budget.FailureReason.Value;
        }

        if (error == UcError.Ok)
        {
            if (UnicornNative.Query(_engine, UcQuery.Timeout, out var timedOut) == UcError.Ok
                && timedOut != 0)
            {
                _budget.Fail(StopReason.WallClockBudgetExceeded);
                return StopReason.WallClockBudgetExceeded;
            }

            if (!_budget.CheckExternalStop())
            {
                return _budget.FailureReason!.Value;
            }

            return StopReason.Fault;
        }

        return error switch
        {
            UcError.ReadUnmapped or UcError.WriteUnmapped or UcError.FetchUnmapped =>
                StopReason.UnmappedMemory,
            UcError.ReadProtected or UcError.WriteProtected or UcError.FetchProtected =>
                StopReason.ProtectedMemory,
            UcError.InvalidInstruction => StopReason.InvalidInstruction,
            UcError.Resource or UcError.NoMemory => StopReason.MemoryBudgetExceeded,
            _ => StopReason.Fault
        };
    }

    private static string? ErrorDiagnostic(UcError error) =>
        error == UcError.Ok ? null : $"Unicorn 停止码：{error}。";
}
