using System.Collections.Concurrent;
using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Profiles;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Dynamic;

public sealed record DynamicHelperProbeCandidate(
    ulong Address,
    CodegenHelperProfile Helper,
    SourceRuleMatch SourceRule,
    HelperEffect Effects);

public sealed record DynamicHelperProbeReport(
    bool ExecutorAvailable,
    string? UnavailableReason,
    ImmutableArray<RuntimeFactEvidence> Evidence,
    ImmutableArray<RuntimeFact> Facts,
    ImmutableArray<RuntimeCandidate> Candidates,
    ImmutableArray<HelperAddressBinding> Bindings);

public sealed class DynamicHelperProber(
    IProbeExecutor executor,
    IProbeCache? cache = null,
    ProbeConfig? config = null,
    HelperProbeRequestFactory? requestFactory = null,
    FactPromoter? promoter = null)
{
    private readonly IProbeExecutor _executor =
        executor ?? throw new ArgumentNullException(nameof(executor));
    private readonly IProbeCache _cache = cache ?? new MemoryProbeCache();
    private readonly ProbeConfig _config = config ?? ProbeConfig.Default;
    private readonly HelperProbeRequestFactory _requestFactory = requestFactory ?? new HelperProbeRequestFactory();
    private readonly FactPromoter _promoter = promoter ?? new FactPromoter();

    public async ValueTask<DynamicHelperProbeReport> ProbeAsync(
        IBinaryImage image,
        SourceProfileBundle profile,
        IEnumerable<DynamicHelperProbeCandidate> candidates,
        string? imageHash = null,
        CancellationToken cancellationToken = default)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(profile);
        ArgumentNullException.ThrowIfNull(candidates);
        _config.Validate();

        if (!_executor.Availability.IsAvailable)
        {
            return new DynamicHelperProbeReport(
                ExecutorAvailable: false,
                UnavailableReason: _executor.Availability.Reason,
                Evidence: [],
                Facts: [],
                Candidates: [],
                Bindings: []);
        }

        var segments = ProbeSegmentFactory.FromImage(image);
        var resolvedImageHash = string.IsNullOrWhiteSpace(imageHash)
            ? ProbeSegmentFactory.ComputeImageHash(image)
            : imageHash.Trim().ToLowerInvariant();
        var layout = new LayoutAcceptance(
            profile.ContentHash,
            Accepted: true,
            Note: $"profile:{profile.UnityVersion}");

        var cachedRunner = new CachedProbeRunner(_executor, _cache);
        var campaignRunner = new ProbeCampaignRunner(cachedRunner, _promoter);

        var evidence = ImmutableArray.CreateBuilder<RuntimeFactEvidence>();
        var facts = ImmutableArray.CreateBuilder<RuntimeFact>();
        var rejected = ImmutableArray.CreateBuilder<RuntimeCandidate>();
        var bindings = ImmutableArray.CreateBuilder<HelperAddressBinding>();

        foreach (var candidate in candidates
                     .OrderBy(item => item.Address)
                     .ThenBy(item => item.SourceRule.RuleId, StringComparer.Ordinal))
        {
            cancellationToken.ThrowIfCancellationRequested();
            var (abi, arm32Thumb, normalizedEntry) =
                ProbeSegmentFactory.ResolveAbiAndEntry(image, candidate.Address);
            var template = HelperProbeTemplateFactory.FromProfile(candidate.Helper, abi);
            var requests = _requestFactory.Create(
                template,
                normalizedEntry,
                abi,
                segments,
                resolvedImageHash,
                profile.ContentHash,
                arm32Thumb);
            var campaign = await campaignRunner.RunAsync(
                requests,
                _config,
                candidate.SourceRule,
                layout,
                cancellationToken);
            var digests = campaign.Probes
                .Select(probe => probe.Digest)
                .ToImmutableArray();
            evidence.Add(new RuntimeFactEvidence(
                candidate.SourceRule,
                layout,
                digests));

            if (campaign.Promotion.IsFact && campaign.Promotion.Fact is { } fact)
            {
                facts.Add(fact);
                if (RuntimeEvidence.TryCreateHelperBinding(
                        fact,
                        candidate.Effects,
                        out var binding))
                {
                    bindings.Add(binding);
                }
            }
            else if (campaign.Promotion.Candidate is { } candidateResult)
            {
                rejected.Add(candidateResult);
            }
        }

        return new DynamicHelperProbeReport(
            ExecutorAvailable: true,
            UnavailableReason: null,
            Evidence: evidence.ToImmutable(),
            Facts: facts.ToImmutable(),
            Candidates: rejected.ToImmutable(),
            Bindings: bindings.ToImmutable());
    }

    public static ImmutableArray<DynamicHelperProbeCandidate> DiscoverCandidatesFromSymbols(
        IBinaryImage image,
        SourceProfileBundle profile)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(profile);
        var helpersByOp = new Dictionary<RuntimeOperation, CodegenHelperProfile>();
        foreach (var helper in profile.Helper.Helpers
                     .OrderBy(item => item.Name, StringComparer.Ordinal)
                     .ThenBy(item => item.Declaration, StringComparer.Ordinal))
        {
            if (HelperOperationMap.FromName(helper.Name) is { } op
                && !helpersByOp.ContainsKey(op))
            {
                helpersByOp[op] = helper;
            }
        }

        if (helpersByOp.Count == 0)
        {
            return [];
        }

        var result = ImmutableArray.CreateBuilder<DynamicHelperProbeCandidate>();
        var seenAddresses = new HashSet<ulong>();
        foreach (var symbol in image.Symbols
                     .Where(sym => !sym.IsImported && sym.VirtualAddress != 0)
                     .OrderBy(sym => sym.VirtualAddress)
                     .ThenBy(sym => sym.Name, StringComparer.Ordinal))
        {
            var probeAddr = image.Architecture == BinaryArchitecture.Arm32
                ? symbol.VirtualAddress & ~1UL
                : symbol.VirtualAddress;
            if (!image.IsExecutableVirtualAddress(probeAddr))
            {
                continue;
            }

            var op = HelperOperationMap.FromName(symbol.Name)
                ?? HelperOperationMap.FromName(symbol.NormalizedName);
            if (op is null || !helpersByOp.TryGetValue(op.Value, out var helper))
            {
                continue;
            }

            if (!seenAddresses.Add(symbol.VirtualAddress))
            {
                continue;
            }

            var rule = new SourceRuleMatch(
                helper.Name,
                op.Value.CanonicalName(),
                IsExplicit: true,
                Matched: true);
            result.Add(new DynamicHelperProbeCandidate(
                symbol.VirtualAddress,
                helper,
                rule,
                HelperOperationMap.DefaultEffects(op.Value)));
        }

        return result.ToImmutable();
    }

    private sealed class MemoryProbeCache : IProbeCache
    {
        private readonly ConcurrentDictionary<string, BehaviorDigest> _entries =
            new(StringComparer.Ordinal);

        public ValueTask<BehaviorDigest?> ReadAsync(
            ProbeCacheKey key,
            CancellationToken cancellationToken = default) =>
            ValueTask.FromResult(_entries.GetValueOrDefault(key.Value));

        public ValueTask WriteAsync(
            ProbeCacheKey key,
            BehaviorDigest digest,
            CancellationToken cancellationToken = default)
        {
            _entries[key.Value] = digest;
            return ValueTask.CompletedTask;
        }
    }
}
