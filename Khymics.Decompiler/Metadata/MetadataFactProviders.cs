using Khymics.Decompiler.Evidence;

namespace Khymics.Decompiler.Metadata;

public static class MetadataFactProviders
{
    public static ProvenFact<string>? StringLiteral(
        GlobalMetadata metadata,
        uint index)
    {
        ArgumentNullException.ThrowIfNull(metadata);
        if (index > int.MaxValue
            || metadata.StringLiteralAt((int)index) is not { } literal)
        {
            return null;
        }

        var evidence = new EvidenceSet(
        [
            new EvidenceRef(
                EvidenceSourceKind.Metadata,
                EvidenceConfidence.Fact,
                "metadata.string-literal",
                $"stringLiteral[{index}] 通过表布局和 UTF-8 校验")
        ]);
        return new ProvenFact<string>(
            literal,
            EvidenceConfidence.Fact,
            evidence);
    }
}
