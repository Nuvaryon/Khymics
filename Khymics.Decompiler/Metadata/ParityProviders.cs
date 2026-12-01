using Khymics.Decompiler.Evidence;

namespace Khymics.Decompiler.Metadata;

public enum ParitySourceKind
{
    ScriptJson,
    DumpCs,
    Il2CppHeader
}

public sealed record ParityFactBatch(
    ParitySourceKind Source,
    IReadOnlyList<ProvenFact<TypeDefinition>> Types,
    IReadOnlyList<ProvenFact<MethodDefinition>> Methods,
    IReadOnlyList<ProvenFact<FieldDefinition>> Fields);

public interface IParityFactProvider
{
    ParitySourceKind Kind { get; }

    ParityFactBatch Read();
}

public static class ParityFactImporter
{
    public static void Import(FactDb database, IParityFactProvider provider)
    {
        ArgumentNullException.ThrowIfNull(database);
        ArgumentNullException.ThrowIfNull(provider);
        var batch = provider.Read();
        foreach (var type in batch.Types)
        {
            database.AddTypeDefinition(ForceCandidate(type));
        }

        foreach (var method in batch.Methods)
        {
            database.AddMethodDefinition(ForceCandidate(method));
        }

        foreach (var field in batch.Fields)
        {
            database.AddFieldDefinition(ForceCandidate(field));
        }
    }

    private static ProvenFact<T> ForceCandidate<T>(ProvenFact<T> fact) =>
        fact.Confidence == EvidenceConfidence.Fact
            ? new ProvenFact<T>(
                fact.Value,
                EvidenceConfidence.Candidate,
                fact.Evidence)
            : fact;
}
