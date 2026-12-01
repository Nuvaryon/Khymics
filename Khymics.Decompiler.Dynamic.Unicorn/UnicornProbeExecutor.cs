using Khymics.Decompiler.Dynamic;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Dynamic.Unicorn;

public sealed class UnicornProbeExecutor : IProbeExecutor
{
    private readonly string _version;

    public UnicornProbeExecutor()
    {
        if (UnicornNative.TryGetVersion(out var version, out var reason))
        {
            _version = version;
            Availability = ProbeAvailability.Available;
        }
        else
        {
            _version = version;
            Availability = new(false, reason);
        }
    }

    public string Name => $"unicorn-c-api/{_version}";

    public ProbeAvailability Availability { get; }

    public ValueTask<RawTrace> ExecuteAsync(
        ProbeRequest request,
        ProbeConfig config,
        CancellationToken cancellationToken = default)
    {
        ArgumentNullException.ThrowIfNull(request);
        ArgumentNullException.ThrowIfNull(config);
        if (!Availability.IsAvailable)
        {
            return ValueTask.FromResult(RawTrace.Empty(
                request.Case,
                StopReason.NativeLibraryUnavailable,
                Availability.Reason));
        }

        if (cancellationToken.IsCancellationRequested)
        {
            return ValueTask.FromResult(RawTrace.Empty(
                request.Case,
                StopReason.Cancelled));
        }

        SafeUnicornHandle? engine = null;
        try
        {
            config.Validate();
            UnicornRequestSupport.Validate(request);
            var budget = new ProbeBudgetGuard(config, cancellationToken);
            var layout = UnicornMemoryMap.CreateLayout(request, config);
            var (architecture, mode) = UnicornRequestSupport.GetArchitecture(request);
            engine = UnicornNative.Open(architecture, mode);
            var map = BuildMap(request, layout);
            if (!map.Apply(engine, budget))
            {
                return ValueTask.FromResult(RawTrace.Empty(
                    request.Case,
                    budget.FailureReason ?? StopReason.MemoryBudgetExceeded));
            }

            InitializeRegisters(engine, request, layout);
            var session = new UnicornSession(engine, request, config, budget, layout);
            engine = null;
            using (session)
            {
                return ValueTask.FromResult(session.Run());
            }
        }
        catch (Exception exception) when (
            exception is DllNotFoundException
                or EntryPointNotFoundException
                or BadImageFormatException)
        {
            return ValueTask.FromResult(RawTrace.Empty(
                request.Case,
                StopReason.NativeLibraryUnavailable,
                exception.Message));
        }
        catch (Exception exception) when (
            exception is UnicornException
                or ArgumentException
                or OverflowException
                or InvalidOperationException)
        {
            return ValueTask.FromResult(RawTrace.Empty(
                request.Case,
                StopReason.Fault,
                exception.Message));
        }
        finally
        {
            engine?.Dispose();
        }
    }

    private static UnicornMemoryMap BuildMap(
        ProbeRequest request,
        UnicornRuntimeLayout layout)
    {
        var map = new UnicornMemoryMap();
        foreach (var segment in request.Segments)
        {
            map.Add(
                segment.Address,
                segment.EffectiveSize,
                segment.Permissions,
                segment.Data);
        }

        foreach (var slot in request.Sentinels)
        {
            var permissions = ProbeMemoryPermissions.Read;
            if (slot.Writable)
            {
                permissions |= ProbeMemoryPermissions.Write;
            }

            map.Add(
                slot.Address,
                checked((ulong)slot.Size),
                permissions,
                slot.InitialData);
        }

        map.Add(
            layout.StackBase,
            layout.StackSize,
            ProbeMemoryPermissions.Read | ProbeMemoryPermissions.Write);
        map.Add(
            layout.ReturnMarker,
            UnicornMemoryMap.PageSize,
            ProbeMemoryPermissions.Read | ProbeMemoryPermissions.Execute,
            UnicornRequestSupport.ReturnMarkerBytes(request));
        return map;
    }

    private static void InitializeRegisters(
        SafeUnicornHandle engine,
        ProbeRequest request,
        UnicornRuntimeLayout layout)
    {
        foreach (var register in request.Registers)
        {
            if (!UnicornRequestSupport.TryGetRegister(request, register.Name, out var id))
            {
                throw new ArgumentException($"不支持探针寄存器 {register.Name}。");
            }

            var value = request.Abi.PointerSize == 4
                ? register.Value & uint.MaxValue
                : register.Value;
            UnicornNative.ThrowIfError(
                UnicornNative.RegisterWrite(engine, id, ref value),
                $"uc_reg_write({register.Name})");
        }

        var stack = layout.StackTop;
        var link = request.Arm32Thumb
            ? layout.ReturnMarker | 1UL
            : layout.ReturnMarker;
        var stackRegister = request.Abi.Architecture == TargetArchitecture.Arm64
            ? UcRegister.Arm64Sp
            : UcRegister.ArmSp;
        var linkRegister = request.Abi.Architecture == TargetArchitecture.Arm64
            ? UcRegister.Arm64X30
            : UcRegister.ArmLr;
        UnicornNative.ThrowIfError(
            UnicornNative.RegisterWrite(engine, stackRegister, ref stack),
            "uc_reg_write(sp)");
        UnicornNative.ThrowIfError(
            UnicornNative.RegisterWrite(engine, linkRegister, ref link),
            "uc_reg_write(lr)");
    }
}
