namespace Khymics.Decompiler.Verification;

public sealed record MethodVerificationMetrics(
    string Method,
    int DecodedInstructions,
    int AccountedInstructions,
    int OpaqueInstructions,
    int ControlFlowEdges,
    int UnknownIndirectEdges,
    int Diagnostics,
    bool HasSilentInstructionLoss,
    int CoveredControlFlowEdges = 0,
    bool HasSilentEdgeLoss = false);

public sealed record SourceRecallMetrics(
    string Game,
    int PairedMethods,
    int SourceCalls,
    int MissingCalls,
    double CallRecall,
    double StringRecall,
    IReadOnlyDictionary<string, int> ControlFlowGaps,
    int SourceStrings = 0,
    int MissingStrings = 0);

public sealed record CoverageMetrics(
    string Game,
    int FullyRecovered,
    int TotalMethods)
{
    public double Ratio => TotalMethods == 0 ? 0 : (double)FullyRecovered / TotalMethods;
}

public sealed record CutoverBaseline(
    IReadOnlyDictionary<string, CoverageMetrics> Coverage,
    IReadOnlyDictionary<string, SourceRecallMetrics> Recall,
    string CorpusFingerprint = "",
    IReadOnlyDictionary<string, string>? MethodIdentityFingerprints = null);

public sealed record CutoverDecision(
    bool Accepted,
    IReadOnlyList<string> Failures,
    IReadOnlyList<string> Improvements);

public sealed record SourceProfileAcceptanceMetrics(
    string Game,
    int CandidateProfiles,
    int AcceptedProfiles,
    int ExactSourceProfiles,
    int LayoutChecks,
    int PassedLayoutChecks,
    int MetadataVersion,
    string SelectedProfile,
    string EvidenceFingerprint = "",
    int EvidenceFacts = 0)
{
    public double AcceptanceRatio =>
        CandidateProfiles == 0 ? 0 : (double)AcceptedProfiles / CandidateProfiles;

    public double LayoutPassRatio =>
        LayoutChecks == 0 ? 0 : (double)PassedLayoutChecks / LayoutChecks;
}

public sealed record MetadataRecoveryMetrics(
    string Game,
    int TablesExpected,
    int TablesValidated,
    int TypeDefinitions,
    int MethodDefinitions,
    int FieldDefinitions,
    int RegistrationPointersChecked,
    int RegistrationPointersAccepted,
    int FactConflicts)
{
    public double TableValidationRatio =>
        TablesExpected == 0 ? 0 : (double)TablesValidated / TablesExpected;

    public double RegistrationAcceptanceRatio =>
        RegistrationPointersChecked == 0
            ? 0
            : (double)RegistrationPointersAccepted / RegistrationPointersChecked;
}

public sealed record ArmRecoveryMetrics(
    string Game,
    int Methods,
    int DecodedInstructions,
    int AccountedInstructions,
    int OpaqueInstructions,
    int ControlFlowEdges,
    int CoveredControlFlowEdges,
    int ConditionalBranches,
    int VerifiedBranchPolarities,
    int Calls,
    int ResolvedCallTargets)
{
    public double AccountingRatio =>
        DecodedInstructions == 0
            ? 0
            : (double)AccountedInstructions / DecodedInstructions;

    public double OpaqueRatio =>
        DecodedInstructions == 0 ? 0 : (double)OpaqueInstructions / DecodedInstructions;

    // 分母为 0 一律返回 0，与 OpaqueRatio / TypeRatio / HelperPrecision 一致。
    // 返回 1 会把"一条边都没测到"渲染成 100%，让报告看起来完美而实际是零样本；
    // 门禁另有独立的计数下限检查，所以这里只影响展示的诚实度。
    public double EdgeCoverageRatio =>
        ControlFlowEdges == 0
            ? 0
            : (double)CoveredControlFlowEdges / ControlFlowEdges;

    public double BranchPolarityRatio =>
        ConditionalBranches == 0
            ? 0
            : (double)VerifiedBranchPolarities / ConditionalBranches;

    public double CallTargetRatio =>
        Calls == 0 ? 0 : (double)ResolvedCallTargets / Calls;
}

public sealed record SemanticRecoveryMetrics(
    string Game,
    int FieldReferences,
    int ResolvedFields,
    int StringReferences,
    int ResolvedStrings,
    int TypedValues,
    int Values,
    int HelperPredictions,
    int VerifiedHelpers,
    int FalseHelperRecoveries,
    string RuntimeEvidenceFingerprint = "")
{
    public double FieldRecall =>
        FieldReferences == 0 ? 0 : (double)ResolvedFields / FieldReferences;

    public double StringRecall =>
        StringReferences == 0 ? 0 : (double)ResolvedStrings / StringReferences;

    public double TypeRatio => Values == 0 ? 0 : (double)TypedValues / Values;

    public double HelperPrecision =>
        HelperPredictions == 0
            ? 0
            : (double)(HelperPredictions - FalseHelperRecoveries) / HelperPredictions;
}

public sealed record EmissionQualityMetrics(
    string Game,
    int Methods,
    int SyntaxCleanMethods,
    int RoslynCleanMethods,
    int StructuredMethods,
    int GotoMethods,
    int DispatcherMethods,
    int DeterministicMethods)
{
    public double SyntaxCleanRatio =>
        Methods == 0 ? 0 : (double)SyntaxCleanMethods / Methods;

    public double RoslynCleanRatio =>
        Methods == 0 ? 0 : (double)RoslynCleanMethods / Methods;

    public double ExplicitFallbackRatio =>
        Methods == 0 ? 0 : (double)(GotoMethods + DispatcherMethods) / Methods;

    public double DeterminismRatio =>
        Methods == 0 ? 0 : (double)DeterministicMethods / Methods;
}

public sealed record BehavioralEquivalenceMetrics(
    int TotalCases,
    int PassedCases,
    int FailedCases,
    IReadOnlyList<string>? FailureDetails = null)
{
    public double PassRatio => TotalCases == 0 ? 0 : (double)PassedCases / TotalCases;
}

public sealed record LayeredBenchmarkResult(
    string Schema,
    IReadOnlyDictionary<string, CoverageMetrics> Coverage,
    IReadOnlyDictionary<string, SourceRecallMetrics> Recall,
    IReadOnlyDictionary<string, SourceProfileAcceptanceMetrics> Profiles,
    IReadOnlyDictionary<string, MetadataRecoveryMetrics> Metadata,
    IReadOnlyDictionary<string, ArmRecoveryMetrics> Arm,
    IReadOnlyDictionary<string, SemanticRecoveryMetrics> Semantics,
    IReadOnlyDictionary<string, EmissionQualityMetrics> Emission,
    IReadOnlyList<MethodVerificationMetrics> Methods,
    string CorpusFingerprint,
    string InputFingerprint,
    string OutputFingerprint,
    BehavioralEquivalenceMetrics? Equivalence = null)
{
    public const string CurrentSchema = "il2cpp-layered-benchmark/2";
}

public sealed record CutoverManifest(
    string Schema,
    string SelectedCore,
    bool Accepted,
    string BenchmarkInputFingerprint,
    string BenchmarkOutputFingerprint,
    IReadOnlyList<string> Failures,
    IReadOnlyList<string> Improvements)
{
    public const string CurrentSchema = "il2cpp-core-cutover/1";
}
