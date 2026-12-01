using System.Buffers.Binary;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using System.Text.Json.Serialization;

namespace Khymics.Decompiler.Verification;

public static class BenchmarkArtifacts
{
    private static readonly JsonSerializerOptions JsonOptions = new()
    {
        PropertyNamingPolicy = JsonNamingPolicy.CamelCase,
        WriteIndented = true,
        Converters = { new JsonStringEnumConverter() }
    };

    public static LayeredBenchmarkResult Seal(LayeredBenchmarkResult result)
    {
        ArgumentNullException.ThrowIfNull(result);
        var normalized = Normalize(result with { OutputFingerprint = string.Empty });
        return normalized with
        {
            OutputFingerprint = Hash(Serialize(normalized))
        };
    }

    public static bool Verify(LayeredBenchmarkResult result)
    {
        ArgumentNullException.ThrowIfNull(result);
        if (!string.Equals(
                result.Schema,
                LayeredBenchmarkResult.CurrentSchema,
                StringComparison.Ordinal))
        {
            return false;
        }

        if (result.Coverage is null
            || result.Recall is null
            || result.Profiles is null
            || result.Metadata is null
            || result.Arm is null
            || result.Semantics is null
            || result.Emission is null
            || result.Methods is null
            || result.CorpusFingerprint is null
            || result.InputFingerprint is null
            || result.OutputFingerprint is null)
        {
            return false;
        }

        string expected;
        try
        {
            expected = Seal(result).OutputFingerprint;
        }
        catch (ArgumentException)
        {
            return false;
        }

        return string.Equals(
            expected,
            result.OutputFingerprint,
            StringComparison.OrdinalIgnoreCase);
    }

    public static LayeredBenchmarkResult ReadBenchmark(string path)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(path);
        var result = JsonSerializer.Deserialize<LayeredBenchmarkResult>(
            File.ReadAllText(path),
            JsonOptions) ?? throw new InvalidDataException("分层基准文件为空。");
        if (!Verify(result))
        {
            throw new InvalidDataException("分层基准 schema 或输出指纹无效。");
        }

        return result;
    }

    public static void WriteBenchmark(string path, LayeredBenchmarkResult result) =>
        WriteAtomic(path, Serialize(Seal(result)) + "\n");

    public static void WriteManifest(string path, CutoverManifest manifest)
    {
        ArgumentNullException.ThrowIfNull(manifest);
        if (!string.Equals(
                manifest.Schema,
                CutoverManifest.CurrentSchema,
                StringComparison.Ordinal))
        {
            throw new ArgumentException("切换清单 schema 无效。", nameof(manifest));
        }

        if (manifest.Accepted
            != string.Equals(manifest.SelectedCore, "csharp", StringComparison.Ordinal))
        {
            throw new ArgumentException("切换清单的 accepted 与 selectedCore 不一致。", nameof(manifest));
        }

        WriteAtomic(path, JsonSerializer.Serialize(manifest, JsonOptions) + "\n");
    }

    public static string ComputeInputFingerprint(
        IEnumerable<string> paths,
        IEnumerable<string>? descriptors = null)
    {
        ArgumentNullException.ThrowIfNull(paths);
        using var hash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        var fileHashes = new List<byte[]>();
        foreach (var path in paths.Select(Path.GetFullPath).Distinct(StringComparer.Ordinal))
        {
            using var stream = File.OpenRead(path);
            fileHashes.Add(SHA256.HashData(stream));
        }

        foreach (var fileHash in fileHashes.OrderBy(
                     value => Convert.ToHexString(value),
                     StringComparer.Ordinal))
        {
            hash.AppendData(fileHash);
        }

        if (descriptors is not null)
        {
            Span<byte> length = stackalloc byte[sizeof(int)];
            foreach (var descriptor in descriptors.Order(StringComparer.Ordinal))
            {
                var bytes = Encoding.UTF8.GetBytes(descriptor);
                BinaryPrimitives.WriteInt32LittleEndian(length, bytes.Length);
                hash.AppendData(length);
                hash.AppendData(bytes);
            }
        }

        return Convert.ToHexStringLower(hash.GetHashAndReset());
    }

    private static LayeredBenchmarkResult Normalize(LayeredBenchmarkResult result) =>
        result with
        {
            Coverage = Sorted(result.Coverage),
            Recall = Sorted(result.Recall),
            Profiles = Sorted(result.Profiles),
            Metadata = Sorted(result.Metadata),
            Arm = Sorted(result.Arm),
            Semantics = Sorted(result.Semantics),
            Emission = Sorted(result.Emission),
            Methods = result.Methods
                .OrderBy(item => item.Method, StringComparer.Ordinal)
                .ThenBy(item => item.DecodedInstructions)
                .ToArray(),
            CorpusFingerprint = result.CorpusFingerprint.ToLowerInvariant(),
            InputFingerprint = result.InputFingerprint.ToLowerInvariant(),
            OutputFingerprint = result.OutputFingerprint.ToLowerInvariant()
        };

    private static IReadOnlyDictionary<string, T> Sorted<T>(
        IReadOnlyDictionary<string, T> values)
    {
        var result = new SortedDictionary<string, T>(StringComparer.Ordinal);
        foreach (var item in values)
        {
            result.Add(item.Key, item.Value);
        }

        return result;
    }

    private static string Serialize(LayeredBenchmarkResult result) =>
        JsonSerializer.Serialize(result, JsonOptions);

    private static string Hash(string value) =>
        Convert.ToHexStringLower(
            SHA256.HashData(Encoding.UTF8.GetBytes(value)));

    private static void WriteAtomic(string path, string contents)
    {
        var fullPath = Path.GetFullPath(path);
        var directory = Path.GetDirectoryName(fullPath)
            ?? throw new ArgumentException("输出路径没有父目录。", nameof(path));
        Directory.CreateDirectory(directory);
        var temporary = Path.Combine(
            directory,
            $".{Path.GetFileName(path)}.{Environment.ProcessId}.{Guid.NewGuid():N}.tmp");
        try
        {
            File.WriteAllText(temporary, contents, new UTF8Encoding(false));
            File.Move(temporary, fullPath, overwrite: true);
        }
        finally
        {
            File.Delete(temporary);
        }
    }
}
