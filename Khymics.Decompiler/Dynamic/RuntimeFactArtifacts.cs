using System.Collections.Immutable;
using System.Text.Json;
using System.Text.Json.Serialization;

namespace Khymics.Decompiler.Dynamic;

/// <summary>
/// Auditable input to fact promotion. A serialized RuntimeFact is not accepted
/// directly because promotion must be replayed from its source/layout claims and
/// four content-sealed behavior digests.
/// </summary>
public sealed record RuntimeFactEvidence(
    SourceRuleMatch SourceRule,
    LayoutAcceptance Layout,
    ImmutableArray<BehaviorDigest> Digests);

public static class RuntimeFactArtifacts
{
    private static readonly JsonSerializerOptions JsonOptions = new()
    {
        PropertyNameCaseInsensitive = true,
        Converters = { new JsonStringEnumConverter() }
    };

    public static ImmutableArray<RuntimeFactEvidence> Read(string path)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(path);
        var evidence = JsonSerializer.Deserialize<RuntimeFactEvidence[]>(
            File.ReadAllText(path),
            JsonOptions) ?? throw new InvalidDataException("运行时事实证据文件为空。");
        if (evidence.Any(item =>
                item is null
                || item.SourceRule is null
                || item.Layout is null
                || item.Digests.IsDefault
                || string.IsNullOrWhiteSpace(item.SourceRule.RuleId)
                || string.IsNullOrWhiteSpace(item.SourceRule.SemanticId)
                || string.IsNullOrWhiteSpace(item.Layout.ProfileHash)))
        {
            throw new InvalidDataException("运行时事实证据缺少必需字段。");
        }

        return evidence.ToImmutableArray();
    }

    public static ImmutableArray<RuntimeFact> Promote(
        IEnumerable<RuntimeFactEvidence> evidence)
    {
        ArgumentNullException.ThrowIfNull(evidence);
        var promoter = new FactPromoter();
        var facts = ImmutableArray.CreateBuilder<RuntimeFact>();
        foreach (var item in evidence)
        {
            var result = promoter.Promote(
                item.SourceRule,
                item.Layout,
                item.Digests);
            if (result.Fact is not { } fact)
            {
                throw new InvalidDataException(
                    $"运行时规则 {item.SourceRule.RuleId} 未能升格："
                    + $"{result.Candidate?.Reason}: {result.Candidate?.Note}");
            }

            facts.Add(fact);
        }

        return facts
            .OrderBy(item => item.EntryAddress)
            .ThenBy(item => item.RuleId, StringComparer.Ordinal)
            .ToImmutableArray();
    }
}
