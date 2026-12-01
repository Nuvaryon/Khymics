using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Dynamic;

public sealed record DifferentialMismatch(string Component, string Expected, string Actual);

public sealed record DifferentialProbeResult(
    BehaviorDigest Native,
    BehaviorDigest Interpreted,
    ImmutableArray<DifferentialMismatch> Mismatches)
{
    public bool IsEquivalent => Mismatches.Length == 0;
}

public sealed class DifferentialProbeRunner(
    IProbeExecutor nativeExecutor,
    MachineIrInterpreter? interpreter = null)
{
    private readonly IProbeExecutor _nativeExecutor = nativeExecutor;
    private readonly MachineIrInterpreter _interpreter = interpreter ?? new();

    public async ValueTask<DifferentialProbeResult> RunAsync(
        MachineMethod method,
        ProbeRequest request,
        ProbeConfig config,
        CancellationToken cancellationToken = default)
    {
        var nativeTrace = await _nativeExecutor.ExecuteAsync(
            request,
            config,
            cancellationToken);
        var interpretedTrace = _interpreter.Execute(
            method,
            request,
            config,
            cancellationToken);
        var reconciled = ReconcileExpressions(nativeTrace, interpretedTrace);
        return Compare(
            BehaviorDigestBuilder.Build(request, config, reconciled),
            BehaviorDigestBuilder.Build(request, config, interpretedTrace));
    }

    public static DifferentialProbeResult Compare(
        BehaviorDigest native,
        BehaviorDigest interpreted)
    {
        var mismatches = ImmutableArray.CreateBuilder<DifferentialMismatch>();
        if (!(native.StopReason.IsSuccessful() && interpreted.StopReason.IsSuccessful()))
        {
            mismatches.Add(new DifferentialMismatch(
                "stop",
                $"successful:{native.StopReason}",
                $"successful:{interpreted.StopReason}"));
        }
        AddIfDifferent(
            mismatches,
            "reads",
            Join(native.Reads),
            Join(interpreted.Reads));
        AddIfDifferent(
            mismatches,
            "writes",
            Join(native.Writes),
            Join(interpreted.Writes));
        AddIfDifferent(
            mismatches,
            "return",
            native.ReturnExpression,
            interpreted.ReturnExpression);
        AddIfDifferent(
            mismatches,
            "direct-calls",
            Join(native.DirectCalls),
            Join(interpreted.DirectCalls));
        AddIfDifferent(
            mismatches,
            "indirect-calls",
            Join(native.IndirectCalls),
            Join(interpreted.IndirectCalls));
        AddIfDifferent(
            mismatches,
            "path",
            native.PathHash,
            interpreted.PathHash);
        AddIfDifferent(
            mismatches,
            "safety",
            $"{native.UsedSyntheticZeroPage}/{native.HitPltReturnStub}/{native.BudgetExceeded}",
            $"{interpreted.UsedSyntheticZeroPage}/{interpreted.HitPltReturnStub}/" +
                $"{interpreted.BudgetExceeded}");
        return new(native, interpreted, mismatches.ToImmutable());
    }

    private static RawTrace ReconcileExpressions(
        RawTrace native,
        RawTrace interpreted)
    {
        var returnExpression = native.ReturnValue == interpreted.ReturnValue
            && !string.IsNullOrWhiteSpace(interpreted.ReturnExpression)
            ? interpreted.ReturnExpression
            : native.ReturnExpression;
        var accesses = native.MemoryAccesses;
        if (native.MemoryAccesses.Length == interpreted.MemoryAccesses.Length
            && native.MemoryAccesses.Zip(interpreted.MemoryAccesses).All(pair =>
                pair.First.Address == pair.Second.Address
                && pair.First.Size == pair.Second.Size
                && pair.First.Kind == pair.Second.Kind
                && pair.First.Value == pair.Second.Value))
        {
            accesses = native.MemoryAccesses.Zip(
                    interpreted.MemoryAccesses,
                    (observed, expected) => observed with
                    {
                        ValueExpression = expected.ValueExpression
                    })
                .ToImmutableArray();
        }

        return native with
        {
            ReturnExpression = returnExpression,
            MemoryAccesses = accesses
        };
    }

    private static void AddIfDifferent(
        ImmutableArray<DifferentialMismatch>.Builder mismatches,
        string component,
        string expected,
        string actual)
    {
        if (!string.Equals(expected, actual, StringComparison.Ordinal))
        {
            mismatches.Add(new(component, expected, actual));
        }
    }

    private static string Join<T>(IEnumerable<T> values) =>
        string.Join("\n", values);
}
