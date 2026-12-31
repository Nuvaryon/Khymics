using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using System.Text.Json.Serialization;

namespace Khymics.Decompiler.Dynamic;

public readonly record struct ProbeCacheKey
{
    public ProbeCacheKey(string value)
    {
        ArgumentNullException.ThrowIfNull(value);
        if (value.Length != 64 || value.Any(character => !Uri.IsHexDigit(character)))
        {
            throw new ArgumentException("缓存键必须是 64 位 SHA256 十六进制字符串。", nameof(value));
        }

        Value = value.ToLowerInvariant();
    }

    public string Value { get; }

    public static ProbeCacheKey Create(
        ProbeRequest request,
        ProbeConfig config,
        string executorId,
        string irSchema = "machine-ir/1")
    {
        ArgumentNullException.ThrowIfNull(request);
        ArgumentNullException.ThrowIfNull(config);
        ArgumentException.ThrowIfNullOrWhiteSpace(request.ImageHash);
        ArgumentException.ThrowIfNullOrWhiteSpace(request.ProfileHash);
        ArgumentException.ThrowIfNullOrWhiteSpace(executorId);
        ArgumentException.ThrowIfNullOrWhiteSpace(irSchema);
        var canonical = FormattableString.Invariant(
            $"cache=il2cpp-probe-cache/1\nimage={request.ImageHash.Trim().ToLowerInvariant()}\nentry=0x{request.EntryAddress:x}\nprofile={request.ProfileHash.Trim().ToLowerInvariant()}\narch={request.Abi.Architecture}\npointer={request.Abi.PointerSize}\nendian={request.Abi.Endianness}\nthumb={request.Arm32Thumb}\nret={request.ExpectsReturnValue}\ncc={request.Abi.CallingConvention}\ndm={request.Abi.DataModel}\ncase={request.Case}\nconfig={BehaviorDigestBuilder.ComputeConfigHash(config)}\nrequest={ComputeRequestHash(request)}\nexecutor={executorId}\nir={irSchema}");
        return new(BehaviorDigestBuilder.Hash(canonical));
    }

    public override string ToString() => Value;

    private static string ComputeRequestHash(ProbeRequest request)
    {
        var text = new StringBuilder();
        foreach (var segment in request.Segments)
        {
            text.Append(FormattableString.Invariant(
                $"s={segment.Name.Length}:{segment.Name}:0x{segment.Address:x}:{segment.EffectiveSize}:{(int)segment.Permissions}:{segment.IsPlt}:"));
            text.Append(Convert.ToHexStringLower(SHA256.HashData(segment.Data)));
            text.Append('\n');
        }

        foreach (var slot in request.Sentinels)
        {
            text.Append(FormattableString.Invariant(
                $"m={slot.Name.Length}:{slot.Name}:0x{slot.Address:x}:{slot.Size}:{slot.Writable}:"));
            text.Append(Convert.ToHexStringLower(SHA256.HashData(slot.InitialData)));
            text.Append('\n');
        }

        foreach (var register in request.Registers)
        {
            text.Append(FormattableString.Invariant(
                $"r={register.Name.Length}:{register.Name}:0x{register.Value:x}\n"));
        }

        return BehaviorDigestBuilder.Hash(text.ToString());
    }
}

public interface IProbeCache
{
    ValueTask<BehaviorDigest?> ReadAsync(
        ProbeCacheKey key,
        CancellationToken cancellationToken = default);

    ValueTask WriteAsync(
        ProbeCacheKey key,
        BehaviorDigest digest,
        CancellationToken cancellationToken = default);
}

public sealed class FileProbeCache : IProbeCache
{
    private const string Schema = "il2cpp-probe-cache/1";
    private static readonly JsonSerializerOptions JsonOptions = new()
    {
        PropertyNamingPolicy = JsonNamingPolicy.CamelCase,
        WriteIndented = true,
        DefaultIgnoreCondition = JsonIgnoreCondition.WhenWritingNull
    };
    private readonly string _root;

    public FileProbeCache(string root)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(root);
        _root = Path.GetFullPath(root);
    }

    public async ValueTask<BehaviorDigest?> ReadAsync(
        ProbeCacheKey key,
        CancellationToken cancellationToken = default)
    {
        var path = GetPath(key);
        if (!File.Exists(path))
        {
            return null;
        }

        try
        {
            await using var stream = new FileStream(
                path,
                FileMode.Open,
                FileAccess.Read,
                FileShare.Read,
                16 * 1024,
                FileOptions.Asynchronous | FileOptions.SequentialScan);
            var envelope = await JsonSerializer.DeserializeAsync<CacheEnvelope>(
                stream,
                JsonOptions,
                cancellationToken);
            return envelope is not null
                && string.Equals(envelope.Schema, Schema, StringComparison.Ordinal)
                && string.Equals(envelope.Key, key.Value, StringComparison.Ordinal)
                && envelope.Digest is not null
                && BehaviorDigestBuilder.Verify(envelope.Digest)
                ? envelope.Digest
                : null;
        }
        catch (JsonException)
        {
            return null;
        }
        catch (IOException)
        {
            return null;
        }
        catch (InvalidOperationException)
        {
            return null;
        }
        catch (NullReferenceException)
        {
            return null;
        }
    }

    public async ValueTask WriteAsync(
        ProbeCacheKey key,
        BehaviorDigest digest,
        CancellationToken cancellationToken = default)
    {
        ArgumentNullException.ThrowIfNull(digest);
        var path = GetPath(key);
        var directory = Path.GetDirectoryName(path)!;
        Directory.CreateDirectory(directory);
        var temporary = Path.Combine(
            directory,
            $".{Path.GetFileName(path)}.{Environment.ProcessId}.{Guid.NewGuid():N}.tmp");
        try
        {
            await using (var stream = new FileStream(
                temporary,
                FileMode.CreateNew,
                FileAccess.Write,
                FileShare.None,
                16 * 1024,
                FileOptions.Asynchronous | FileOptions.WriteThrough))
            {
                await JsonSerializer.SerializeAsync(
                    stream,
                    new CacheEnvelope(Schema, key.Value, digest),
                    JsonOptions,
                    cancellationToken);
                await stream.FlushAsync(cancellationToken);
                stream.Flush(flushToDisk: true);
            }

            File.Move(temporary, path, overwrite: true);
        }
        finally
        {
            File.Delete(temporary);
        }
    }

    private string GetPath(ProbeCacheKey key)
    {
        if (string.IsNullOrWhiteSpace(key.Value))
        {
            throw new ArgumentException("缓存键不能使用默认值。", nameof(key));
        }

        return Path.Combine(_root, key.Value[..2], $"{key.Value}.json");
    }

    private sealed record CacheEnvelope(
        string Schema,
        string Key,
        BehaviorDigest Digest);
}
