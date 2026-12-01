using System.Collections.Immutable;

namespace Khymics.Decompiler.Dynamic;

public sealed record ProbeCampaignResult(
    ImmutableArray<CachedProbeResult> Probes,
    FactPromotionResult Promotion);

public sealed class ProbeCampaignRunner(
    CachedProbeRunner probes,
    FactPromoter? promoter = null)
{
    private readonly CachedProbeRunner _probes =
        probes ?? throw new ArgumentNullException(nameof(probes));
    private readonly FactPromoter _promoter = promoter ?? new FactPromoter();

    public async ValueTask<ProbeCampaignResult> RunAsync(
        IEnumerable<ProbeRequest> requests,
        ProbeConfig config,
        SourceRuleMatch? sourceRule,
        LayoutAcceptance? layout,
        CancellationToken cancellationToken = default)
    {
        ArgumentNullException.ThrowIfNull(requests);
        ArgumentNullException.ThrowIfNull(config);
        var ordered = requests.OrderBy(request => request.Case).ToArray();
        var results = ImmutableArray.CreateBuilder<CachedProbeResult>(ordered.Length);
        foreach (var request in ordered)
        {
            cancellationToken.ThrowIfCancellationRequested();
            results.Add(await _probes.RunAsync(request, config, cancellationToken));
        }

        var immutable = results.ToImmutable();
        return new ProbeCampaignResult(
            immutable,
            _promoter.Promote(
                sourceRule,
                layout,
                immutable.Select(result => result.Digest)));
    }
}
