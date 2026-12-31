using Khymics.Decompiler.Evidence;

namespace Khymics.Decompiler.Metadata;

public sealed record MetadataTableLayout(
    int EntrySize,
    int NameIndexOffset,
    int? NamespaceIndexOffset,
    int? TokenOffset,
    int? TypeIndexOffset,
    int? MethodStartOffset,
    int? FieldStartOffset,
    EvidenceConfidence Confidence);

public sealed record MetadataCodecLayout(
    MetadataTableLayout Types,
    MetadataTableLayout Methods,
    MetadataTableLayout Fields);

public interface IMetadataCodec
{
    int Version { get; }

    MetadataCodecLayout Layout { get; }

    void PopulateFactDb(FactDb database);
}

public static class MetadataCodecFactory
{
    public static IMetadataCodec Create(GlobalMetadata metadata)
    {
        ArgumentNullException.ThrowIfNull(metadata);
        return new AdaptiveMetadataCodec(metadata);
    }
}
