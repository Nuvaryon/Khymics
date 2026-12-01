using System.Text.Json;

namespace Khymics.Decompiler.Verification;

public enum DecompilerCore
{
    PythonOracle,
    CSharp
}

public static class CoreCutover
{
    public static CutoverDecision EvaluateAndWrite(
        string benchmarkPath,
        string manifestPath)
    {
        var benchmark = BenchmarkArtifacts.ReadBenchmark(benchmarkPath);
        var decision = CutoverGate.EvaluateLayered(
            CutoverGate.FrozenBaseline(),
            benchmark);
        BenchmarkArtifacts.WriteManifest(
            manifestPath,
            CutoverGate.CreateManifest(benchmark, decision));
        return decision;
    }

    public static DecompilerCore Resolve(
        string benchmarkPath,
        string manifestPath)
    {
        if (!File.Exists(benchmarkPath) || !File.Exists(manifestPath))
        {
            return DecompilerCore.PythonOracle;
        }

        try
        {
            var benchmark = BenchmarkArtifacts.ReadBenchmark(benchmarkPath);
            var manifest = JsonSerializer.Deserialize<CutoverManifest>(
                File.ReadAllText(manifestPath),
                new JsonSerializerOptions
                {
                    PropertyNamingPolicy = JsonNamingPolicy.CamelCase
                });
            if (manifest is null
                || !string.Equals(
                    manifest.Schema,
                    CutoverManifest.CurrentSchema,
                    StringComparison.Ordinal)
                || !manifest.Accepted
                || !string.Equals(manifest.SelectedCore, "csharp", StringComparison.Ordinal)
                || !string.Equals(
                    manifest.BenchmarkInputFingerprint,
                    benchmark.InputFingerprint,
                    StringComparison.OrdinalIgnoreCase)
                || !string.Equals(
                    manifest.BenchmarkOutputFingerprint,
                    benchmark.OutputFingerprint,
                    StringComparison.OrdinalIgnoreCase))
            {
                return DecompilerCore.PythonOracle;
            }

            var decision = CutoverGate.EvaluateLayered(
                CutoverGate.FrozenBaseline(),
                benchmark);
            return decision.Accepted
                ? DecompilerCore.CSharp
                : DecompilerCore.PythonOracle;
        }
        catch (Exception exception) when (
            exception is IOException
                or UnauthorizedAccessException
                or JsonException
                or InvalidDataException
                or ArgumentException
                or InvalidOperationException
                or OverflowException
                or NullReferenceException)
        {
            return DecompilerCore.PythonOracle;
        }
    }
}
