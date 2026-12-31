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

        var zDigest = digests.Single(item => item.Case == ProbeCase.Z);
        var lDigest = digests.Single(item => item.Case == ProbeCase.L);
        var bDigest = digests.Single(item => item.Case == ProbeCase.B);
        var hDigest = digests.Single(item => item.Case == ProbeCase.H);
        var expectedStructure = BehaviorDigestBuilder.ComputeStructuralFingerprint(lDigest);
        var lbhMatch = string.Equals(
                BehaviorDigestBuilder.ComputeStructuralFingerprint(bDigest),
                expectedStructure,
                StringComparison.Ordinal)
            && string.Equals(
                BehaviorDigestBuilder.ComputeStructuralFingerprint(hDigest),
                expectedStructure,
                StringComparison.Ordinal);
        var zMatches = lbhMatch
            && (string.Equals(
                    BehaviorDigestBuilder.ComputeStructuralFingerprint(zDigest),
                    expectedStructure,
                    StringComparison.Ordinal)
                || IsZeroNullPointerEquivalent(zDigest, lDigest, bDigest, hDigest));
        if (!zMatches)
        {
            return Reject(
                ruleId,
                semanticId,
                RuntimeCandidateReason.UnstableAcrossProbes,
                "不同探针用例（Z/L/B/H）的行为结构指纹不一致，不得升格为运行时事实。",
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

    private static bool IsZeroNullPointerEquivalent(
        BehaviorDigest zDigest,
        BehaviorDigest lDigest,
        BehaviorDigest bDigest,
        BehaviorDigest hDigest)
    {
        if (zDigest.InputRegisters.IsDefaultOrEmpty
            || lDigest.InputRegisters.IsDefaultOrEmpty
            || bDigest.InputRegisters.IsDefaultOrEmpty
            || hDigest.InputRegisters.IsDefaultOrEmpty)
        {
            return false;
        }

        if (!TryBuildInputMap(lDigest.InputRegisters, out var lInputs)
            || !TryBuildInputMap(bDigest.InputRegisters, out var bInputs)
            || !TryBuildInputMap(hDigest.InputRegisters, out var hInputs))
        {
            return false;
        }

        var zeroInputSlots = new HashSet<string>(StringComparer.Ordinal);
        foreach (var reg in zDigest.InputRegisters)
        {
            if (string.Equals(reg.ValueExpression, "const:0x0", StringComparison.Ordinal)
                && lInputs.TryGetValue(reg.Name, out var lVal)
                && bInputs.TryGetValue(reg.Name, out var bVal)
                && hInputs.TryGetValue(reg.Name, out var hVal)
                && IsRootSentinelSlot(lVal)
                && string.Equals(lVal, bVal, StringComparison.Ordinal)
                && string.Equals(lVal, hVal, StringComparison.Ordinal))
            {
                zeroInputSlots.Add(lVal);
            }
        }

        if (zeroInputSlots.Count == 0)
        {
            return false;
        }

        if (!string.Equals(zDigest.PathHash, lDigest.PathHash, StringComparison.Ordinal)
            || !string.Equals(zDigest.ConfigHash, lDigest.ConfigHash, StringComparison.Ordinal)
            || !string.Equals(
                BehaviorDigestBuilder.NormalizeHash(zDigest.ProfileHash),
                BehaviorDigestBuilder.NormalizeHash(lDigest.ProfileHash),
                StringComparison.Ordinal)
            || !string.Equals(
                BehaviorDigestBuilder.NormalizeHash(zDigest.ImageHash),
                BehaviorDigestBuilder.NormalizeHash(lDigest.ImageHash),
                StringComparison.Ordinal)
            || !string.Equals(zDigest.EntryPoint, lDigest.EntryPoint, StringComparison.Ordinal)
            || zDigest.EntryAddress != lDigest.EntryAddress
            || zDigest.StopReason != lDigest.StopReason
            || zDigest.UsedSyntheticZeroPage != lDigest.UsedSyntheticZeroPage
            || zDigest.HitPltReturnStub != lDigest.HitPltReturnStub
            || zDigest.BudgetExceeded != lDigest.BudgetExceeded)
        {
            return false;
        }

        return AccessesMatch(
                zDigest.Reads.IsDefault ? [] : zDigest.Reads,
                lDigest.Reads.IsDefault ? [] : lDigest.Reads,
                zeroInputSlots: null)
            && AccessesMatch(
                zDigest.Writes.IsDefault ? [] : zDigest.Writes,
                lDigest.Writes.IsDefault ? [] : lDigest.Writes,
                zeroInputSlots)
            && CallsMatch(
                zDigest.DirectCalls.IsDefault ? [] : zDigest.DirectCalls,
                lDigest.DirectCalls.IsDefault ? [] : lDigest.DirectCalls)
            && CallsMatch(
                zDigest.IndirectCalls.IsDefault ? [] : zDigest.IndirectCalls,
                lDigest.IndirectCalls.IsDefault ? [] : lDigest.IndirectCalls)
            && ExpressionsMatch(zDigest.ReturnExpression, lDigest.ReturnExpression, zeroInputSlots);
    }

    private static bool TryBuildInputMap(
        ImmutableArray<NormalizedRegisterInput> inputs,
        out Dictionary<string, string> map)
    {
        map = new Dictionary<string, string>(StringComparer.OrdinalIgnoreCase);
        foreach (var item in inputs)
        {
            if (!map.TryAdd(item.Name, item.ValueExpression))
            {
                return false;
            }
        }

        return true;
    }

    private static bool IsRootSentinelSlot(string? expression)
    {
        if (string.IsNullOrWhiteSpace(expression)
            || !expression.StartsWith("slot:", StringComparison.Ordinal))
        {
            return false;
        }

        var plusIndex = expression.LastIndexOf("+0x", StringComparison.Ordinal);
        return plusIndex > "slot:".Length
            && expression.AsSpan(plusIndex + 3) is "0";
    }

    private static bool AccessesMatch(
        ImmutableArray<NormalizedMemoryAccess> zAccesses,
        ImmutableArray<NormalizedMemoryAccess> lAccesses,
        HashSet<string>? zeroInputSlots)
    {
        if (zAccesses.Length != lAccesses.Length)
        {
            return false;
        }

        for (var i = 0; i < zAccesses.Length; i++)
        {
            var z = zAccesses[i];
            var l = lAccesses[i];
            if (!string.Equals(z.Instruction, l.Instruction, StringComparison.Ordinal)
                || !string.Equals(z.Location, l.Location, StringComparison.Ordinal)
                || z.Size != l.Size
                || z.Kind != l.Kind
                || !ExpressionsMatch(z.ValueExpression, l.ValueExpression, zeroInputSlots))
            {
                return false;
            }
        }

        return true;
    }

    private static bool CallsMatch(
        ImmutableArray<NormalizedCall> zCalls,
        ImmutableArray<NormalizedCall> lCalls)
    {
        if (zCalls.Length != lCalls.Length)
        {
            return false;
        }

        for (var i = 0; i < zCalls.Length; i++)
        {
            var z = zCalls[i];
            var l = lCalls[i];
            if (!string.Equals(z.Instruction, l.Instruction, StringComparison.Ordinal)
                || z.Kind != l.Kind
                || z.Depth != l.Depth
                || !string.Equals(
                    BehaviorDigestBuilder.NormalizeStructuralCallTarget(z.Target, z.Kind),
                    BehaviorDigestBuilder.NormalizeStructuralCallTarget(l.Target, l.Kind),
                    StringComparison.Ordinal))
            {
                return false;
            }
        }

        return true;
    }

    private static bool ExpressionsMatch(
        string? zExpr,
        string? lExpr,
        HashSet<string>? zeroInputSlots)
    {
        if (string.Equals(
                BehaviorDigestBuilder.NormalizeStructuralExpression(zExpr),
                BehaviorDigestBuilder.NormalizeStructuralExpression(lExpr),
                StringComparison.Ordinal))
        {
            return true;
        }

        return zeroInputSlots is not null
            && string.Equals(zExpr, "const:0x0", StringComparison.Ordinal)
            && lExpr is not null
            && zeroInputSlots.Contains(lExpr);
    }

    private static string NormalizeHash(string value) =>
        string.IsNullOrWhiteSpace(value) ? "none" : value.Trim().ToLowerInvariant();
}
