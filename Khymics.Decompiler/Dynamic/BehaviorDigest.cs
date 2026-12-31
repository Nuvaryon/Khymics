using System.Collections.Immutable;
using System.Globalization;
using System.Security.Cryptography;
using System.Text;
using System.Text.RegularExpressions;

namespace Khymics.Decompiler.Dynamic;

public sealed record NormalizedMemoryAccess(
    string Instruction,
    string Location,
    int Size,
    string ValueExpression,
    MemoryAccessKind Kind);

public sealed record NormalizedCall(
    string Instruction,
    string Target,
    CallKind Kind,
    int Depth);

public sealed record NormalizedRegisterInput(
    string Name,
    string ValueExpression);

public sealed record BehaviorDigest(
    ProbeCase Case,
    string EntryPoint,
    ulong EntryAddress,
    ImmutableArray<NormalizedMemoryAccess> Reads,
    ImmutableArray<NormalizedMemoryAccess> Writes,
    string ReturnExpression,
    ImmutableArray<NormalizedCall> DirectCalls,
    ImmutableArray<NormalizedCall> IndirectCalls,
    string PathHash,
    string ConfigHash,
    string ProfileHash,
    string ImageHash,
    StopReason StopReason,
    bool UsedSyntheticZeroPage,
    bool HitPltReturnStub,
    bool BudgetExceeded,
    string StabilityFingerprint,
    string DigestHash)
{
    public ImmutableArray<NormalizedRegisterInput> InputRegisters { get; init; } = [];

    public bool IsPromotionEligible =>
        StopReason.IsSuccessful()
        && !UsedSyntheticZeroPage
        && !HitPltReturnStub
        && !BudgetExceeded;
}

public static partial class BehaviorDigestBuilder
{
    public const string Schema = "il2cpp-dynamic-digest/2";

    public static BehaviorDigest Build(
        ProbeRequest request,
        ProbeConfig config,
        RawTrace trace)
    {
        ArgumentNullException.ThrowIfNull(request);
        ArgumentNullException.ThrowIfNull(config);
        ArgumentNullException.ThrowIfNull(trace);
        config.Validate();
        if (request.Case != trace.Case)
        {
            throw new ArgumentException("请求与轨迹的探针类型不一致。", nameof(trace));
        }

        var accesses = trace.MemoryAccesses
            .Select(access => NormalizeAccess(request, access))
            .ToImmutableArray();
        var calls = trace.Calls
            .Select(call => NormalizeCall(request, call))
            .ToImmutableArray();
        var reads = accesses.Where(item => item.Kind == MemoryAccessKind.Read).ToImmutableArray();
        var writes = accesses.Where(item => item.Kind == MemoryAccessKind.Write).ToImmutableArray();
        var direct = calls.Where(item => item.Kind == CallKind.Direct).ToImmutableArray();
        var indirect = calls.Where(item => item.Kind == CallKind.Indirect).ToImmutableArray();
        var result = !string.IsNullOrWhiteSpace(trace.ReturnExpression)
            ? trace.ReturnExpression!
            : NormalizeValue(request, trace.ReturnValue);
        var pathHash = Hash(string.Join(
            "\n",
            trace.ExecutedAddresses.Select(value => NormalizeCodeAddress(request, value))));
        var configHash = ComputeConfigHash(config);
        var profileHash = NormalizeHash(request.ProfileHash);
        var imageHash = NormalizeHash(request.ImageHash);
        var entryPoint = NormalizeCodeAddress(request, request.EntryAddress);
        var budgetExceeded = trace.StopReason.IsBudgetExceeded()
            || trace.InstructionCount > config.InstructionBudget
            || trace.PeakMappedBytes > config.MemoryBudgetBytes;
        var inputRegisters = request.Registers
            .Select(reg => new NormalizedRegisterInput(
                reg.Name.Trim(),
                NormalizeValue(request, reg.Value)))
            .ToImmutableArray();

        var stableText = CanonicalBehavior(
            reads,
            writes,
            result,
            direct,
            indirect,
            pathHash,
            configHash,
            profileHash,
            imageHash,
            entryPoint,
            request.EntryAddress,
            trace.StopReason,
            trace.UsedSyntheticZeroPage,
            trace.HitPltReturnStub,
            budgetExceeded,
            inputRegisters);
        var stabilityFingerprint = Hash(stableText);
        var digestHash = Hash($"{Schema}\ncase={request.Case}\n{stableText}");
        return new(
            request.Case,
            entryPoint,
            request.EntryAddress,
            reads,
            writes,
            result,
            direct,
            indirect,
            pathHash,
            configHash,
            profileHash,
            imageHash,
            trace.StopReason,
            trace.UsedSyntheticZeroPage,
            trace.HitPltReturnStub,
            budgetExceeded,
            stabilityFingerprint,
            digestHash)
        {
            InputRegisters = inputRegisters
        };
    }

    public static string ComputeConfigHash(ProbeConfig config)
    {
        config.Validate();
        var text = FormattableString.Invariant(
            $"{Schema}\nins={config.InstructionBudget}\nwall={config.WallClockBudget.Ticks}\npages={config.UnmappedPageBudget}\ncalls={config.CallBudget}\ndepth={config.CallDepthBudget}\nmem={config.MemoryBudgetBytes}\ntrace={config.TraceEntryBudget}\nstack={config.StackSizeBytes}\nzero={config.AllowSyntheticZeroPages}");
        return Hash(text);
    }

    public static bool Verify(BehaviorDigest digest)
    {
        ArgumentNullException.ThrowIfNull(digest);
        if (digest.Reads.IsDefault
            || digest.Writes.IsDefault
            || digest.DirectCalls.IsDefault
            || digest.IndirectCalls.IsDefault
            || (!digest.InputRegisters.IsDefault
                && digest.InputRegisters.Any(item =>
                    item is null
                    || string.IsNullOrWhiteSpace(item.Name)
                    || string.IsNullOrWhiteSpace(item.ValueExpression)))
            || string.IsNullOrWhiteSpace(digest.EntryPoint)
            || string.IsNullOrWhiteSpace(digest.ReturnExpression)
            || string.IsNullOrWhiteSpace(digest.PathHash)
            || string.IsNullOrWhiteSpace(digest.ConfigHash)
            || string.IsNullOrWhiteSpace(digest.ProfileHash)
            || string.IsNullOrWhiteSpace(digest.ImageHash)
            || string.IsNullOrWhiteSpace(digest.StabilityFingerprint)
            || string.IsNullOrWhiteSpace(digest.DigestHash))
        {
            return false;
        }

        var canonical = CanonicalBehavior(
            digest.Reads,
            digest.Writes,
            digest.ReturnExpression,
            digest.DirectCalls,
            digest.IndirectCalls,
            digest.PathHash,
            digest.ConfigHash,
            digest.ProfileHash,
            digest.ImageHash,
            digest.EntryPoint,
            digest.EntryAddress,
            digest.StopReason,
            digest.UsedSyntheticZeroPage,
            digest.HitPltReturnStub,
            digest.BudgetExceeded,
            digest.InputRegisters);
        return string.Equals(
                digest.StabilityFingerprint,
                Hash(canonical),
                StringComparison.Ordinal)
            && string.Equals(
                digest.DigestHash,
                Hash($"{Schema}\ncase={digest.Case}\n{canonical}"),
                StringComparison.Ordinal);
    }

    public static string NormalizeAddress(ProbeRequest request, ulong value)
    {
        foreach (var slot in request.Sentinels
                     .OrderBy(item => item.Address)
                     .ThenBy(item => item.Name, StringComparer.Ordinal))
        {
            if (slot.Contains(value))
            {
                return $"slot:{slot.Name}+0x{value - slot.Address:x}";
            }
        }

        return $"abs:0x{value:x}";
    }

    public static string NormalizeValue(ProbeRequest request, ulong? value)
    {
        if (value is null)
        {
            return "void";
        }

        var address = NormalizeAddress(request, value.Value);
        return address.StartsWith("slot:", StringComparison.Ordinal)
            ? address
            : $"const:0x{value.Value:x}";
    }

    public static string ComputeStructuralFingerprint(BehaviorDigest digest)
    {
        ArgumentNullException.ThrowIfNull(digest);
        static string AccessText(IEnumerable<NormalizedMemoryAccess> values) =>
            string.Join(
                ";",
                values.Select(value =>
                    $"{value.Instruction}|{value.Location}|{value.Size}|" +
                    $"{NormalizeStructuralExpression(value.ValueExpression)}|{value.Kind}"));
        static string CallText(IEnumerable<NormalizedCall> values) =>
            string.Join(
                ";",
                values.Select(value =>
                    $"{value.Instruction}|{NormalizeStructuralCallTarget(value.Target, value.Kind)}|{value.Kind}|{value.Depth}"));

        var reads = digest.Reads.IsDefault ? [] : digest.Reads;
        var writes = digest.Writes.IsDefault ? [] : digest.Writes;
        var direct = digest.DirectCalls.IsDefault ? [] : digest.DirectCalls;
        var indirect = digest.IndirectCalls.IsDefault ? [] : digest.IndirectCalls;
        var canonical = $"reads={AccessText(reads)}\nwrites={AccessText(writes)}" +
            $"\nreturn={NormalizeStructuralExpression(digest.ReturnExpression)}\ndirect={CallText(direct)}" +
            $"\nindirect={CallText(indirect)}\npath={digest.PathHash}" +
            $"\nconfig={digest.ConfigHash}\nprofile={NormalizeHash(digest.ProfileHash)}\nimage={NormalizeHash(digest.ImageHash)}" +
            $"\nentry={digest.EntryPoint}\nentry-va=0x{digest.EntryAddress:x}" +
            $"\nstop={digest.StopReason}\nzero={digest.UsedSyntheticZeroPage}\nplt={digest.HitPltReturnStub}" +
            $"\nbudget={digest.BudgetExceeded}";
        return Hash(canonical);
    }

    internal static string NormalizeStructuralCallTarget(string? target, CallKind kind)
    {
        if (string.IsNullOrWhiteSpace(target))
        {
            return string.Empty;
        }

        if (kind == CallKind.Indirect)
        {
            return NormalizeStructuralExpression(target);
        }

        return target;
    }

    internal static string NormalizeStructuralExpression(string? expression)
    {
        if (string.IsNullOrWhiteSpace(expression))
        {
            return string.Empty;
        }

        var normalized = ConstLiteralRegex().Replace(expression, "const");
        return AbsLiteralRegex().Replace(normalized, "abs");
    }

    internal static string Hash(string text)
    {
        var bytes = SHA256.HashData(Encoding.UTF8.GetBytes(text));
        return Convert.ToHexStringLower(bytes);
    }

    private static NormalizedMemoryAccess NormalizeAccess(
        ProbeRequest request,
        MemoryAccess access) =>
        new(
            NormalizeCodeAddress(request, access.InstructionAddress),
            NormalizeAddress(request, access.Address),
            access.Size,
            string.IsNullOrWhiteSpace(access.ValueExpression)
                ? NormalizeValue(request, access.Value)
                : access.ValueExpression!,
            access.Kind);

    private static NormalizedCall NormalizeCall(
        ProbeRequest request,
        CallObservation call) =>
        new(
            NormalizeCodeAddress(request, call.InstructionAddress),
            call.Kind == CallKind.Direct
                ? NormalizeCodeAddress(request, call.Target)
                : NormalizeValue(request, call.Target),
            call.Kind,
            call.Depth);

    private static string NormalizeCodeAddress(ProbeRequest request, ulong value)
    {
        foreach (var segment in request.Segments
                     .OrderBy(item => item.Address)
                     .ThenBy(item => item.Name, StringComparer.Ordinal))
        {
            if (value >= segment.Address && value - segment.Address < segment.EffectiveSize)
            {
                return $"image:{segment.Name}+0x{value - segment.Address:x}";
            }
        }

        return $"va:0x{value.ToString("x", CultureInfo.InvariantCulture)}";
    }

    private static string CanonicalBehavior(
        ImmutableArray<NormalizedMemoryAccess> reads,
        ImmutableArray<NormalizedMemoryAccess> writes,
        string result,
        ImmutableArray<NormalizedCall> direct,
        ImmutableArray<NormalizedCall> indirect,
        string pathHash,
        string configHash,
        string profileHash,
        string imageHash,
        string entryPoint,
        ulong entryAddress,
        StopReason reason,
        bool usedZeroPage,
        bool hitPlt,
        bool budgetExceeded,
        ImmutableArray<NormalizedRegisterInput> inputRegisters = default)
    {
        static string AccessText(IEnumerable<NormalizedMemoryAccess> values) =>
            string.Join(
                ";",
                values.Select(value =>
                    $"{value.Instruction}|{value.Location}|{value.Size}|" +
                    $"{value.ValueExpression}|{value.Kind}"));
        static string CallText(IEnumerable<NormalizedCall> values) =>
            string.Join(
                ";",
                values.Select(value =>
                    $"{value.Instruction}|{value.Target}|{value.Kind}|{value.Depth}"));

        var inputsLine = inputRegisters.IsDefaultOrEmpty
            ? string.Empty
            : $"\ninputs={string.Join(";", inputRegisters.Select(r => $"{r.Name}={r.ValueExpression}"))}";
        return $"reads={AccessText(reads)}\nwrites={AccessText(writes)}" +
            $"\nreturn={result}\ndirect={CallText(direct)}" +
            $"\nindirect={CallText(indirect)}\npath={pathHash}" +
            $"\nconfig={configHash}\nprofile={profileHash}\nimage={imageHash}" +
            $"\nentry={entryPoint}\nentry-va=0x{entryAddress:x}" +
            $"\nstop={reason}\nzero={usedZeroPage}\nplt={hitPlt}" +
            $"\nbudget={budgetExceeded}{inputsLine}";
    }

    internal static string NormalizeHash(string value) =>
        string.IsNullOrWhiteSpace(value) ? "none" : value.Trim().ToLowerInvariant();

    [GeneratedRegex(@"(?<![A-Za-z0-9_])const:0x[0-9a-fA-F]+\b")]
    private static partial Regex ConstLiteralRegex();

    [GeneratedRegex(@"(?<![A-Za-z0-9_])abs:0x[0-9a-fA-F]+\b")]
    private static partial Regex AbsLiteralRegex();
}
