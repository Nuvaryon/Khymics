namespace Khymics.Decompiler.Dynamic;

public sealed record CachedProbeResult(
    ProbeCacheKey Key,
    BehaviorDigest Digest,
    bool FromCache);

public sealed class CachedProbeRunner(
    IProbeExecutor executor,
    IProbeCache cache,
    string irSchema = "machine-ir/1")
{
    private readonly IProbeExecutor _executor = executor;
    private readonly IProbeCache _cache = cache;
    private readonly string _irSchema = irSchema;

    public async ValueTask<CachedProbeResult> RunAsync(
        ProbeRequest request,
        ProbeConfig config,
        CancellationToken cancellationToken = default)
    {
        var key = ProbeCacheKey.Create(
            request,
            config,
            _executor.Name,
            _irSchema);
        var cached = await _cache.ReadAsync(key, cancellationToken);
        if (cached is not null)
        {
            return new(key, cached, FromCache: true);
        }

        var trace = await _executor.ExecuteAsync(request, config, cancellationToken);
        var digest = BehaviorDigestBuilder.Build(request, config, trace);
        if (trace.StopReason.IsSuccessful())
        {
            await _cache.WriteAsync(key, digest, cancellationToken);
        }

        return new(key, digest, FromCache: false);
    }
}
