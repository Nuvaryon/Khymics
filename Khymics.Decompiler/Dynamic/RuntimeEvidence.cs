using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Dynamic;

public static class RuntimeEvidence
{
    public static EvidenceSet ForFact(RuntimeFact fact)
    {
        ArgumentNullException.ThrowIfNull(fact);
        return new EvidenceSet(
        [
            new EvidenceRef(
                EvidenceSourceKind.Dynamic,
                EvidenceConfidence.Fact,
                fact.RuleId,
                $"四类受控探针通过；semantic={fact.SemanticId}; "
                + $"digest={fact.StabilityFingerprint}",
                AddressStart: fact.EntryAddress,
                AddressEnd: fact.EntryAddress,
                ImageHash: fact.ImageHash,
                UnityProfile: fact.ProfileHash)
        ]);
    }

    public static EvidenceSet ForCandidate(RuntimeCandidate candidate)
    {
        ArgumentNullException.ThrowIfNull(candidate);
        var first = candidate.Digests.FirstOrDefault();
        return new EvidenceSet(
        [
            new EvidenceRef(
                EvidenceSourceKind.Dynamic,
                EvidenceConfidence.Candidate,
                candidate.RuleId,
                $"{candidate.Reason}: {candidate.Note}",
                AddressStart: first?.EntryAddress,
                AddressEnd: first?.EntryAddress,
                ImageHash: first?.ImageHash,
                UnityProfile: first?.ProfileHash)
        ]);
    }

    public static bool TryCreateHelperBinding(
        RuntimeFact fact,
        HelperEffect effects,
        out HelperAddressBinding binding)
    {
        binding = default!;
        var name = fact.SemanticId.StartsWith("il2cpp.", StringComparison.Ordinal)
            ? fact.SemanticId
            : $"il2cpp.{fact.SemanticId}";
        if (!RuntimeOperationNames.TryParseIntrinsic(name, out var operation))
        {
            return false;
        }

        var evidence = ForFact(fact);
        binding = new HelperAddressBinding(
            fact.EntryAddress,
            new HelperIdentity(operation, fact.SemanticId, effects),
            EvidenceConfidence.Fact,
            evidence);
        return true;
    }
}
