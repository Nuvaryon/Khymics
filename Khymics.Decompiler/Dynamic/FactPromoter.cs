using System.Collections.Immutable;

namespace Khymics.Decompiler.Dynamic;

public sealed record SourceRuleMatch(
    string RuleId,
    string SemanticId,
    bool IsExplicit,
    bool Matched);

public sealed record LayoutAcceptance(
    string ProfileHash,
    bool Accepted,
    string Note);

public enum RuntimeCandidateReason
{
    SourceRuleMissing,
    SourceRuleRejected,
    LayoutRejected,
    ProfileMismatch,
    MissingProbeCases,
    UnstableAcrossProbes,
    UnsafeObservation,
    ConflictingContext
}

public sealed record RuntimeCandidate(
    string RuleId,
    string SemanticId,
    RuntimeCandidateReason Reason,
    string Note,
    ImmutableArray<BehaviorDigest> Digests);

public sealed record RuntimeFact(
    string RuleId,
    string SemanticId,
    string EntryPoint,
    ulong EntryAddress,
    string ImageHash,
    string ProfileHash,
    string ConfigHash,
    string StabilityFingerprint,
    ImmutableArray<BehaviorDigest> Digests);

public sealed record FactPromotionResult(
    RuntimeFact? Fact,
    RuntimeCandidate? Candidate)
{
    public bool IsFact => Fact is not null;
}

public sealed class FactPromoter
{
    private static readonly ProbeCase[] RequiredCases =
        [ProbeCase.Z, ProbeCase.L, ProbeCase.B, ProbeCase.H];

    public FactPromotionResult Promote(
        SourceRuleMatch? sourceRule,
        LayoutAcceptance? layout,
        IEnumerable<BehaviorDigest> observations)
    {
        ArgumentNullException.ThrowIfNull(observations);
        var digests = observations
            .OrderBy(item => item.Case)
            .ToImmutableArray();
        var ruleId = sourceRule?.RuleId ?? "missing";
        var semanticId = sourceRule?.SemanticId ?? "unknown";

        if (sourceRule is null
            || !sourceRule.IsExplicit
            || string.IsNullOrWhiteSpace(sourceRule.RuleId)
            || string.IsNullOrWhiteSpace(sourceRule.SemanticId))
        {
            return Reject(
                ruleId,
                semanticId,
                RuntimeCandidateReason.SourceRuleMissing,
                "没有显式源码规则，动态结果只能保留为候选。",
                digests);
        }

        if (!sourceRule.Matched)
        {
            return Reject(
                ruleId,
                semanticId,
                RuntimeCandidateReason.SourceRuleRejected,
                "目标行为未满足源码规则的全部前置条件。",
                digests);
        }

        if (layout is null
            || !layout.Accepted
            || string.IsNullOrWhiteSpace(layout.ProfileHash))
        {
            return Reject(
                ruleId,
                semanticId,
                RuntimeCandidateReason.LayoutRejected,
                layout?.Note ?? "缺少目标布局验收。",
                digests);
        }

        if (digests.Any(item => !BehaviorDigestBuilder.Verify(item)))
        {
            return Reject(
                ruleId,
                semanticId,
                RuntimeCandidateReason.ConflictingContext,
                "摘要哈希校验失败，不能作为运行时事实。",
                digests);
        }

        var unsafeDigest = digests.FirstOrDefault(item => !item.IsPromotionEligible);
        if (unsafeDigest is not null)
        {
            var note = unsafeDigest.HitPltReturnStub
                ? "观测经过 PLT ret 桩，不得升格。"
                : unsafeDigest.UsedSyntheticZeroPage
                    ? "观测依赖零填未映射页，不得升格。"
                    : unsafeDigest.BudgetExceeded
                        ? "观测因安全预算截断，不得升格。"
                        : $"观测未正常返回：{unsafeDigest.StopReason}。";
            return Reject(
                ruleId,
                semanticId,
                RuntimeCandidateReason.UnsafeObservation,
                note,
                digests);
        }

        if (!HasExactlyRequiredCases(digests))
        {
            return Reject(
                ruleId,
                semanticId,
                RuntimeCandidateReason.MissingProbeCases,
                "必须各有一个 Z/L/B/H 探针且全部正常完成。",
                digests);
        }

        var first = digests[0];
        if (first.ImageHash == "none"
            || first.ProfileHash == "none"
            || digests.Any(item =>
                !string.Equals(item.ImageHash, first.ImageHash, StringComparison.Ordinal)
                || !string.Equals(item.ConfigHash, first.ConfigHash, StringComparison.Ordinal)
                || !string.Equals(item.ProfileHash, first.ProfileHash, StringComparison.Ordinal)
                || !string.Equals(item.EntryPoint, first.EntryPoint, StringComparison.Ordinal)
                || item.EntryAddress != first.EntryAddress))
        {
            return Reject(
                ruleId,
                semanticId,
                RuntimeCandidateReason.ConflictingContext,
                "探针使用的镜像、配置或 profile 不一致。",
                digests);
        }

        var acceptedProfile = NormalizeHash(layout.ProfileHash);
        if (!string.Equals(first.ProfileHash, acceptedProfile, StringComparison.Ordinal))
        {
            return Reject(
                ruleId,
                semanticId,
                RuntimeCandidateReason.ProfileMismatch,
                "摘要 profile 哈希与布局验收对象不一致。",
                digests);
        }

        if (digests.Any(item => !string.Equals(item.StabilityFingerprint, first.StabilityFingerprint, StringComparison.Ordinal)))
        {
            return Reject(
                ruleId,
                semanticId,
                RuntimeCandidateReason.UnstableAcrossProbes,
                "不同探针用例（Z/L/B/H）的行为稳定性指纹不一致，不得升格为运行时事实。",
                digests);
        }

        var corpusFingerprint = BehaviorDigestBuilder.Hash(string.Join(
            "\n",
            digests.Select(item => $"{item.Case}:{item.StabilityFingerprint}")));
        return new(
            new RuntimeFact(
                ruleId,
                semanticId,
                first.EntryPoint,
                first.EntryAddress,
                first.ImageHash,
                first.ProfileHash,
                first.ConfigHash,
                corpusFingerprint,
                digests),
            null);
    }

    private static bool HasExactlyRequiredCases(
        ImmutableArray<BehaviorDigest> digests) =>
        digests.Length == RequiredCases.Length
        && RequiredCases.All(required => digests.Count(item => item.Case == required) == 1);

    private static FactPromotionResult Reject(
        string ruleId,
        string semanticId,
        RuntimeCandidateReason reason,
        string note,
        ImmutableArray<BehaviorDigest> digests) =>
        new(null, new RuntimeCandidate(ruleId, semanticId, reason, note, digests));

    private static string NormalizeHash(string value) =>
        string.IsNullOrWhiteSpace(value) ? "none" : value.Trim().ToLowerInvariant();
}
