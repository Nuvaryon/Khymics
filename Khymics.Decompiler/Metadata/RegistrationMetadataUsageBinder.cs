using System.Buffers.Binary;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Evidence;

namespace Khymics.Decompiler.Metadata;

public static class RegistrationMetadataUsageBinder
{
    private const int PairSize = sizeof(uint) * 2;

    public static int Bind(
        ElfImage image,
        GlobalMetadata metadata,
        ProvenFact<MetadataRegistration> registration,
        FactDb facts)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(metadata);
        ArgumentNullException.ThrowIfNull(registration);
        ArgumentNullException.ThrowIfNull(facts);
        var bound = 0;
        if (registration.Value.MetadataUsages is { Count: > 0 } usages
            && metadata.TryGetTable("metadataUsagePairs", out var pairs)
            && pairs is not null
            && pairs.Size > 0
            && pairs.Size % PairSize == 0)
        {
            var encoding = metadata.Version <= 24
                ? MetadataUsageEncoding.LegacyV24
                : metadata.Version >= 108
                    ? MetadataUsageEncoding.V108
                    : MetadataUsageEncoding.TopThreeBits;
            var count = pairs.Size / PairSize;
            for (var index = 0; index < count; index++)
            {
                var offset = checked(pairs.Offset + index * PairSize);
                var pair = metadata.Data.Span.Slice(offset, PairSize);
                var destination = BinaryPrimitives.ReadUInt32LittleEndian(pair);
                var encoded = BinaryPrimitives.ReadUInt32LittleEndian(
                    pair[sizeof(uint)..]);
                if ((ulong)destination >= usages.Count
                    || !encoding.TryDecode(
                        encoded,
                        out var usage))
                {
                    continue;
                }

                var entryAddress = checked(
                    usages.Address + (ulong)destination * (ulong)image.PointerSize);
                var slotAddress = image.ReadRelocatedPointer(entryAddress);
                if (slotAddress == 0
                    || !image.LoadSegments.Any(segment =>
                        segment.ContainsMemoryAddress(slotAddress)))
                {
                    continue;
                }

                var metadataStart = checked((ulong)offset);
                var evidence = registration.Evidence.Add(new EvidenceRef(
                    EvidenceSourceKind.Metadata,
                    EvidenceConfidence.Fact,
                    "metadata.usage-pair",
                    $"metadataUsagePairs[{index}] -> metadataUsages[{destination}]",
                    AddressStart: metadataStart,
                    AddressEnd: checked(metadataStart + PairSize)));
                if (facts.AddMetadataUsage(
                        slotAddress,
                        new ProvenFact<MetadataUsage>(
                            usage,
                            EvidenceConfidence.Fact,
                            evidence)))
                {
                    bound++;
                }
            }
        }

        // Unity 6000.6 (v108): alwaysInitMetadataUsages 指向一组在启动时由 MetadataCache::InitAlwaysInitMetadataUsages
        // 直接按 V108 编码解开的 Il2CppClass** 槽位（不经过 metadataUsagePairs）。
        if (metadata.Version >= 108
            && registration.Value.AlwaysInitMetadataUsages is { Count: > 0 } alwaysInit)
        {
            var limit = (int)Math.Min(alwaysInit.Count, 1_000_000UL);
            for (var index = 0; index < limit; index++)
            {
                var entryAddress = checked(alwaysInit.Address + (ulong)index * (ulong)image.PointerSize);
                ulong slotAddress;
                try
                {
                    slotAddress = image.ReadRelocatedPointer(entryAddress);
                }
                catch (InvalidDataException)
                {
                    continue;
                }

                if (slotAddress == 0
                    || !image.LoadSegments.Any(segment => segment.ContainsMemoryAddress(slotAddress))
                    || !image.TryReadUInt64(slotAddress, out var rawToken)
                    || rawToken == 0
                    || rawToken > uint.MaxValue
                    || !MetadataUsageEncoding.V108.TryDecode((uint)rawToken, out var usage))
                {
                    continue;
                }

                var evidence = registration.Evidence.Add(new EvidenceRef(
                    EvidenceSourceKind.Metadata,
                    EvidenceConfidence.Fact,
                    "metadata.always-init-usage",
                    $"alwaysInitMetadataUsages[{index}] -> 0x{slotAddress:X}",
                    AddressStart: entryAddress,
                    AddressEnd: checked(entryAddress + (ulong)image.PointerSize)));
                if (facts.AddMetadataUsage(
                        slotAddress,
                        new ProvenFact<MetadataUsage>(
                            usage,
                            EvidenceConfidence.Fact,
                            evidence)))
                {
                    bound++;
                }
            }
        }

        return bound;
    }

    public static int BindStringLiterals(
        ElfImage image,
        GlobalMetadata metadata,
        ProvenFact<MetadataRegistration> registration,
        FactDb facts,
        IEnumerable<(ulong Address, string Value)> scriptStrings)
    {
        ArgumentNullException.ThrowIfNull(scriptStrings);
        var records = scriptStrings.ToArray();
        if (registration.Value.MetadataUsages is not { Count: > 0 } usages
            || usages.Count != (ulong)records.Length
            || records.Length != metadata.StringLiteralCount
            || records.Select(item => item.Address).Distinct().Count() != records.Length)
        {
            return 0;
        }

        for (var index = 0; index < records.Length; index++)
        {
            if (!string.Equals(
                    records[index].Value,
                    metadata.StringLiteralAt(index),
                    StringComparison.Ordinal)
                || records[index].Address == 0
                || records[index].Address % (ulong)image.PointerSize != 0
                || !image.LoadSegments.Any(segment =>
                    segment.ContainsMemoryAddress(records[index].Address))
                || image.ReadRelocatedPointer(checked(
                    usages.Address + (ulong)index * (ulong)image.PointerSize))
                    != records[index].Address)
            {
                return 0;
            }
        }

        var literals = Enumerable.Range(0, records.Length)
            .Select(index => MetadataFactProviders.StringLiteral(
                metadata,
                checked((uint)index)))
            .ToArray();
        if (literals.Any(literal => literal is not { CanRewrite: true }))
        {
            return 0;
        }

        var corpusEvidence = registration.Evidence.Add(new EvidenceRef(
            EvidenceSourceKind.Derived,
            EvidenceConfidence.Fact,
            "registration.string-literal-parity",
            $"{records.Length} 项 metadataUsages、script 字符串与 metadata literal "
            + "按完整文件序逐项一致",
            AddressStart: usages.Address,
            AddressEnd: checked(
                usages.Address + (ulong)records.Length * (ulong)image.PointerSize)));
        var encoding = MetadataUsageEncoding.ForVersion(metadata.Version);
        var bound = 0;
        for (var index = 0; index < records.Length; index++)
        {
            var literal = literals[index]!;
            var encoded = encoding.Encode(MetadataUsageKind.String, checked((uint)index));
            if (facts.AddMetadataUsage(
                    records[index].Address,
                    new ProvenFact<MetadataUsage>(
                        new MetadataUsage(
                            MetadataUsageKind.String,
                            checked((uint)index),
                            encoded),
                        EvidenceConfidence.Fact,
                        corpusEvidence.Union(literal.Evidence))))
            {
                bound++;
            }
        }

        return bound;
    }
}
