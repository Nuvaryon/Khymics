using System.Collections.Immutable;
using System.Security.Cryptography;
using System.Text.Json;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Dynamic;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Pipeline;
using Khymics.Decompiler.Profiles;
using Khymics.Decompiler.Semantics;
using Khymics.Decompiler.Structuring;
using Khymics.Decompiler.Verification;

namespace Khymics.Decompiler.Benchmarking;

public sealed record BenchmarkGameConfiguration(
    string Game,
    string ElfPath,
    string MetadataPath,
    string ScriptJsonPath,
    string ReferenceSourceRoot,
    string ImageName = "Assembly-CSharp.dll",
    int? MethodLimit = null,
    int MaximumMethodBytes = 64 * 1024,
    IReadOnlyList<string>? ProfileEvidencePaths = null,
    string? SourceProfilePath = null,
    ulong? CodeRegistrationAddress = null,
    ulong? MetadataRegistrationAddress = null,
    string? RuntimeFactEvidencePath = null,
    string? SourceProfileRoot = null,
    string? SourceProfileUnityVersion = null);

public sealed class LayeredBenchmarkRunner
{
    public LayeredBenchmarkResult Run(
        IEnumerable<BenchmarkGameConfiguration> configurations,
        CancellationToken cancellationToken = default)
    {
        ArgumentNullException.ThrowIfNull(configurations);
        var items = configurations.OrderBy(item => item.Game, StringComparer.Ordinal).ToArray();
        if (items.Length == 0)
        {
            throw new ArgumentException("至少需要一组基准配置。", nameof(configurations));
        }

        var coverage = new SortedDictionary<string, CoverageMetrics>(StringComparer.Ordinal);
        var recall = new SortedDictionary<string, SourceRecallMetrics>(StringComparer.Ordinal);
        var profiles = new SortedDictionary<string, SourceProfileAcceptanceMetrics>(
            StringComparer.Ordinal);
        var metadata = new SortedDictionary<string, MetadataRecoveryMetrics>(
            StringComparer.Ordinal);
        var arm = new SortedDictionary<string, ArmRecoveryMetrics>(StringComparer.Ordinal);
        var semantics = new SortedDictionary<string, SemanticRecoveryMetrics>(
            StringComparer.Ordinal);
        var emission = new SortedDictionary<string, EmissionQualityMetrics>(
            StringComparer.Ordinal);
        var methods = new List<MethodVerificationMetrics>();
        var inputPaths = new List<string>();
        var corpusPaths = new List<string>();
        var inputDescriptors = new List<string>();
        var corpusDescriptors = new List<string>();

        foreach (var configuration in items)
        {
            cancellationToken.ThrowIfCancellationRequested();
            var result = RunGame(configuration, cancellationToken);
            coverage.Add(configuration.Game, result.Coverage);
            recall.Add(configuration.Game, result.Recall);
            profiles.Add(configuration.Game, result.Profile);
            metadata.Add(configuration.Game, result.Metadata);
            arm.Add(configuration.Game, result.Arm);
            semantics.Add(configuration.Game, result.Semantics);
            emission.Add(configuration.Game, result.Emission);
            methods.AddRange(result.Methods.Select(metric => metric with
            {
                Method = $"{configuration.Game}:{metric.Method}"
            }));
            var fixedInputs = new[]
            {
                configuration.ElfPath,
                configuration.MetadataPath,
                configuration.ScriptJsonPath
            };
            inputPaths.AddRange(fixedInputs);
            corpusPaths.AddRange(fixedInputs);
            if (configuration.ProfileEvidencePaths is not null)
            {
                inputPaths.AddRange(configuration.ProfileEvidencePaths);
            }
            if (!string.IsNullOrWhiteSpace(configuration.SourceProfilePath))
            {
                inputPaths.Add(configuration.SourceProfilePath);
            }
            if (!string.IsNullOrWhiteSpace(configuration.RuntimeFactEvidencePath))
            {
                inputPaths.Add(configuration.RuntimeFactEvidencePath);
            }
            var corpusDescriptor = FormattableString.Invariant(
                $"{configuration.Game}|{configuration.ImageName}|{configuration.MethodLimit?.ToString() ?? "all"}|{configuration.MaximumMethodBytes}|0x{configuration.CodeRegistrationAddress.GetValueOrDefault():x}|0x{configuration.MetadataRegistrationAddress.GetValueOrDefault():x}");
            inputDescriptors.Add(corpusDescriptor);
            corpusDescriptors.Add(corpusDescriptor);
            inputDescriptors.Add(
                $"profile={result.Profile.SelectedProfile}|"
                + $"evidence={result.Profile.EvidenceFingerprint}");
            var referenceFiles = Directory.EnumerateFiles(
                configuration.ReferenceSourceRoot,
                "*.cs",
                SearchOption.AllDirectories).ToArray();
            inputPaths.AddRange(referenceFiles);
            corpusPaths.AddRange(referenceFiles);
        }

        return BenchmarkArtifacts.Seal(new LayeredBenchmarkResult(
            LayeredBenchmarkResult.CurrentSchema,
            coverage,
            recall,
            profiles,
            metadata,
            arm,
            semantics,
            emission,
            methods,
            BenchmarkArtifacts.ComputeInputFingerprint(corpusPaths, corpusDescriptors),
            BenchmarkArtifacts.ComputeInputFingerprint(inputPaths, inputDescriptors),
            string.Empty));
    }

    private static GameBenchmarkResult RunGame(
        BenchmarkGameConfiguration configuration,
        CancellationToken cancellationToken)
    {
        if (configuration.MaximumMethodBytes < 4)
        {
            throw new ArgumentOutOfRangeException(
                nameof(configuration),
                "MaximumMethodBytes 至少为 4。");
        }

        var image = BinaryImageLoader.Load(configuration.ElfPath);
        using var target = BinaryTargetFactory.Create(image);

        var globalMetadata = GlobalMetadata.Load(configuration.MetadataPath);
        var facts = new FactDb();
        var codec = MetadataCodecFactory.Create(globalMetadata);
        codec.PopulateFactDb(facts);
        var profileFacts = new FactDb();
        codec.PopulateFactDb(profileFacts);
        var scriptMethods = ScriptMethodCatalog.ReadInFileOrder(
            configuration.ScriptJsonPath);
        var scriptStrings = ScriptMethodCatalog.ReadStringsInFileOrder(
            configuration.ScriptJsonPath);
        var profileEvaluation = EvaluateProfile(
            configuration,
            image,
            globalMetadata,
            profileFacts,
            scriptMethods,
            scriptStrings,
            codec,
            target.AbiSpec);
        if (profileEvaluation.SourceProfile is not null)
        {
            facts = profileFacts;
        }
        if (target.Decoder is null)
        {
            throw new NotSupportedException(
                target.UnsupportedIsaReason ?? $"{configuration.Game} ({image.Format}/{image.Architecture}) 暂不支持原生反汇编。");
        }
        var helperBindings = LoadRuntimeHelperBindings(
            configuration,
            profileEvaluation.ExactSource
                ? profileEvaluation.SourceProfile
                : null,
            image);
        if (profileEvaluation.SourceProfile is not null)
        {
            helperBindings = MergeHelperBindings(
                helperBindings,
                HelperSymbolBinder.Bind(image, profileEvaluation.SourceProfile));
        }
        var catalog = scriptMethods
            .OrderBy(record => record.Address)
            .ThenBy(record => record.ImageName, StringComparer.Ordinal)
            .ThenBy(record => record.Name, StringComparer.Ordinal)
            .ThenBy(record => record.Token)
            .ToImmutableArray();
        var boundaries = ScriptMethodCatalog.BuildBoundaries(
            image,
            catalog,
            configuration.MaximumMethodBytes);
        var boundaryMap = new MethodBoundaryMap(boundaries);
        var boundaryByStart = boundaries.ToDictionary(
            boundary => boundary.StartAddress);
        // 不返回的 helper 会在机器 CFG 里留下假 fallthrough 边，制造出多余的函数出口，
        // 后支配关系随之失效；不喂这份事实，含隐式检查的方法一律结构化不了。
        var graphOptions = new ControlFlowGraphOptions
        {
            NoReturnTargets = NoReturnAnalysis.FromImage(
                image,
                target.Decoder,
                target.ExceptionRegionProvider,
                target.UnwindReader).Addresses
        };
        var selected = catalog
            .Where(record => record.Address != 0)
            .Where(record => string.Equals(
                record.ImageName,
                configuration.ImageName,
                StringComparison.Ordinal))
            .Where(record => boundaryByStart.ContainsKey(record.Address))
            .GroupBy(record => record.Address)
            .Select(group => group
                .OrderBy(record => record.Name, StringComparer.Ordinal)
                .ThenBy(record => record.Token)
                .First())
            .OrderBy(record => record.Address)
            .Take(configuration.MethodLimit ?? int.MaxValue)
            .ToArray();
        var knownCallTargets = catalog
            .Where(record => record.Address != 0)
            .Select(record => record.Address)
            .ToHashSet();
        knownCallTargets.UnionWith(helperBindings.Addresses);

        var runtimeLayout = Il2CppRuntimeLayout.FromProfile(
            profileEvaluation.SourceProfile,
            image.PointerSize,
            target.Abi);

        var adapters = new FactDbSemanticAdapters(
            facts,
            stringLiterals: index =>
                MetadataFactProviders.StringLiteral(globalMetadata, index),
            gotTargets: slot =>
                image.TryGetRelocationTarget(slot, out var targetAddr) ? targetAddr : null,
            runtimeLayout: runtimeLayout,
            abiDescriptor: TargetAbiDescriptor.For(target.Abi),
            abiClassifier: target.AbiClassifier,
            instructionDecoder: target.Decoder);
        var typeModel = new ScriptSignatureTypeModel(
            facts,
            adapters,
            scriptMethods,
            target.AbiSpec);
        var resolvers = adapters.ResolverSet with
        {
            Calls = new ScriptCallTargetResolver(
                scriptMethods,
                typeModel,
                new ElfPltMathCallResolver(
                    ElfPltSymbols.FromImage(image),
                    adapters,
                    LibmMathBindings.UnityMathfFrom(scriptMethods),
                    target.AbiSpec),
                ScriptBranchThunks.FromImage(image, scriptMethods),
                target.CreateMethodCloneRecognizer(
                    scriptMethods,
                    address => helperBindings.TryGetFact(address, out _, out _)),
                image: image,
                abiSpec: target.AbiSpec),
            Constants = target.ConstantMemoryReader
        };
        var pipeline = new DecompilerPipeline(
            new Arm64MachineAnalysisStage(target.Decoder),
            new DefaultSsaAnalysisStage(),
            new DefaultSemanticAnalysisStage(
                typeModel,
                resolvers,
                helperBindings),
            new DefaultStructuringStage(),
            new CSharpEmitter());
        var methodMetrics = new List<MethodVerificationMetrics>(selected.Length);
        var artifacts = new List<EmittedMethodArtifact>(selected.Length);
        var recallArtifacts = new List<EmittedMethodArtifact>(Math.Min(400, selected.Length));
        var recallAddresses = selected
            .Take(400)
            .Select(record => record.Address)
            .ToHashSet();
        var decoded = 0;
        var accounted = 0;
        var opaque = 0;
        var edges = 0;
        var coveredEdges = 0;
        var conditionalBranches = 0;
        var verifiedPolarities = 0;
        var calls = 0;
        var resolvedCalls = 0;
        var fieldReferences = 0;
        var resolvedFields = 0;
        var stringReferences = 0;
        var resolvedStrings = 0;
        var typedValues = 0;
        var values = 0;
        var helperPredictions = 0;
        var verifiedHelpers = 0;
        var syntaxClean = 0;
        var roslynClean = 0;
        var structured = 0;
        var gotos = 0;
        var dispatchers = 0;
        var deterministic = 0;
        var fullyRecovered = 0;

        foreach (var record in selected)
        {
            cancellationToken.ThrowIfCancellationRequested();
            try
            {
                var boundary = boundaryByStart[record.Address];
                var bytes = image.ReadBytes(
                    boundary.StartAddress,
                    checked((int)boundary.Size));
                var request = new MethodAnalysisRequest(
                    record.Method,
                    record.Address,
                    bytes,
                    target.Abi,
                    new Arm64AnalysisContext(
                        boundaryMap,
                        graphOptions,
                        address => image.TryReadUInt32(address, out var word) ? word : null));
                var analysis = pipeline.Analyze(request, cancellationToken);
                var measured = MethodVerifier.Verify(analysis.Unit.Machine!);
                var representedMachineEdges = CountRepresentedMachineEdges(
                    analysis.Unit.Machine!,
                    analysis.Unit.Semantic!);
                var completeEdges =
                    analysis.Unit.Structured?.EdgeCoverage?.IsComplete == true
                    && representedMachineEdges == measured.ControlFlowEdges;
                var metric = measured with
                {
                    CoveredControlFlowEdges = completeEdges
                        ? representedMachineEdges
                        : Math.Min(representedMachineEdges, measured.ControlFlowEdges),
                    HasSilentEdgeLoss = !completeEdges
                        && measured.ControlFlowEdges > 0
                };
                methodMetrics.Add(metric);
                decoded += metric.DecodedInstructions;
                accounted += metric.AccountedInstructions;
                opaque += metric.OpaqueInstructions;
                edges += metric.ControlFlowEdges;
                coveredEdges += completeEdges ? metric.ControlFlowEdges : 0;
                var branch = BranchMetrics(analysis.Unit.Machine!);
                conditionalBranches += branch.Total;
                verifiedPolarities += branch.Verified;
                var call = CallMetrics(
                    analysis.Unit.Machine!,
                    knownCallTargets,
                    image);
                calls += call.Total;
                resolvedCalls += call.Resolved;
                var semantic = SemanticMetrics(
                    analysis.Unit.Machine!,
                    analysis.Unit.Ssa!,
                    analysis.Unit.Semantic!,
                    adapters);
                fieldReferences += semantic.FieldReferences;
                resolvedFields += semantic.ResolvedFields;
                stringReferences += semantic.StringReferences;
                resolvedStrings += semantic.ResolvedStrings;
                typedValues += semantic.TypedValues;
                values += semantic.Values;
                helperPredictions += semantic.HelperPredictions;
                verifiedHelpers += semantic.VerifiedHelpers;

                var syntaxIsClean = CSharpSyntaxAudit
                    .Analyze(analysis.Emission.Source).Count == 0;
                var roslynIsClean = CSharpCompilationAudit.IsStructurallyClean(
                    analysis.Emission.Source,
                    analysis.Emission.IntrinsicSupport);
                syntaxClean += syntaxIsClean ? 1 : 0;
                roslynClean += roslynIsClean ? 1 : 0;
                switch (analysis.Unit.Structured!.Fallback)
                {
                    case StructuringFallback.Structured:
                        structured++;
                        break;
                    case StructuringFallback.Goto:
                    // 支配树结构化同属显式控制流回退：合流点仍是 goto。
                    case StructuringFallback.DominatorTree:
                        gotos++;
                        break;
                }

                var second = new CSharpEmitter().Emit(analysis.Unit.Structured);
                var isDeterministic = analysis.Emission == second;
                deterministic += isDeterministic ? 1 : 0;
                var hasErrors = analysis.Unit.Diagnostics.Items.Any(item =>
                    item.Severity == DiagnosticSeverity.Error);
                if (!metric.HasSilentInstructionLoss
                    && metric.OpaqueInstructions == 0
                    && metric.UnknownIndirectEdges == 0
                    && completeEdges
                    && syntaxIsClean
                    && roslynIsClean
                    && isDeterministic
                    && !hasErrors)
                {
                    fullyRecovered++;
                }

                var artifact = new EmittedMethodArtifact(
                    record.Method,
                    analysis.Emission.Source);
                artifacts.Add(artifact);
                if (recallAddresses.Contains(record.Address))
                {
                    recallArtifacts.Add(artifact);
                }
            }
            catch (Exception exception) when (exception is not OperationCanceledException)
            {
                methodMetrics.Add(new MethodVerificationMetrics(
                    $"{record.Method} [benchmark-error:{exception.GetType().Name}]",
                    1,
                    0,
                    1,
                    0,
                    0,
                    1,
                    HasSilentInstructionLoss: true,
                    CoveredControlFlowEdges: 0,
                    HasSilentEdgeLoss: true));
            }
        }

        var sourceRecall = SourceRecallOracle.Measure(
            configuration.Game,
            configuration.ReferenceSourceRoot,
            recallArtifacts);
        var profile = profileEvaluation.Profile
            ?? new SourceProfileAcceptanceMetrics(
                configuration.Game,
                0,
                0,
                0,
                0,
                0,
                globalMetadata.Version,
                string.Empty);

        var tablesValidated = CountValidatedTables(globalMetadata);
        var metadataMetrics = new MetadataRecoveryMetrics(
            configuration.Game,
            globalMetadata.Tables.Length,
            tablesValidated,
            facts.Types.Count,
            facts.Methods.Count,
            facts.Fields.Count,
            profileEvaluation.RegistrationChecked,
            profileEvaluation.RegistrationAccepted,
            facts.Conflicts.Count);
        return new GameBenchmarkResult(
            new CoverageMetrics(configuration.Game, fullyRecovered, selected.Length),
            sourceRecall,
            profile,
            metadataMetrics,
            new ArmRecoveryMetrics(
                configuration.Game,
                selected.Length,
                decoded,
                accounted,
                opaque,
                edges,
                coveredEdges,
                conditionalBranches,
                verifiedPolarities,
                calls,
                resolvedCalls),
            new SemanticRecoveryMetrics(
                configuration.Game,
                fieldReferences,
                resolvedFields,
                stringReferences,
                resolvedStrings,
                typedValues,
                values,
                helperPredictions,
                verifiedHelpers,
                FalseHelperRecoveries: Math.Max(
                    0,
                    helperPredictions - verifiedHelpers),
                RuntimeEvidenceFingerprint:
                    string.IsNullOrWhiteSpace(configuration.RuntimeFactEvidencePath)
                        ? string.Empty
                        : BenchmarkArtifacts.ComputeInputFingerprint(
                            [configuration.RuntimeFactEvidencePath])),
            new EmissionQualityMetrics(
                configuration.Game,
                artifacts.Count,
                syntaxClean,
                roslynClean,
                structured,
                gotos,
                dispatchers,
                deterministic),
            methodMetrics);
    }

    private static ProfileEvaluation EvaluateProfile(
        BenchmarkGameConfiguration configuration,
        IBinaryImage image,
        GlobalMetadata metadata,
        FactDb facts,
        IReadOnlyList<ScriptMethodRecord> scriptMethods,
        IReadOnlyList<ScriptStringRecord> scriptStrings,
        IMetadataCodec? codec = null,
        TargetAbiSpec? abiSpec = null)
    {
        var hasProfileFile = !string.IsNullOrWhiteSpace(
            configuration.SourceProfilePath);
        var hasProfileSource =
            !string.IsNullOrWhiteSpace(configuration.SourceProfileRoot)
            && !string.IsNullOrWhiteSpace(
                configuration.SourceProfileUnityVersion);
        if (!hasProfileFile && !hasProfileSource)
        {
            return new ProfileEvaluation(null, 0, 0, null, false);
        }

        var fingerprint = new string('0', 64);
        SourceProfileBundle profile;
        try
        {
            if (hasProfileFile)
            {
                var evidencePaths = new List<string>
                {
                    configuration.SourceProfilePath!
                };
                if (configuration.ProfileEvidencePaths is not null)
                {
                    evidencePaths.AddRange(configuration.ProfileEvidencePaths);
                }

                fingerprint = BenchmarkArtifacts.ComputeInputFingerprint(
                    evidencePaths);
                profile = SourceProfileJson.Deserialize<SourceProfileBundle>(
                    File.ReadAllText(configuration.SourceProfilePath!));
            }
            else
            {
                profile = new SourceProfileGenerator().Generate(
                    configuration.SourceProfileRoot!,
                    configuration.SourceProfileUnityVersion!);
                fingerprint = profile.ContentHash;
            }
        }
        catch (Exception exception) when (
            exception is IOException
                or JsonException
                or InvalidDataException
                or ArgumentException
                or KeyNotFoundException
                or InvalidOperationException)
        {
            return new ProfileEvaluation(
                RejectedProfile(configuration, metadata.Version, fingerprint),
                0,
                0,
                null,
                false);
        }

        var hashValid = string.Equals(
            SourceProfileJson.WithContentHash(profile).ContentHash,
            profile.ContentHash,
            StringComparison.OrdinalIgnoreCase);
        if (!hashValid
            || !string.Equals(
                profile.Schema,
                SourceProfileSchemas.Bundle,
                StringComparison.Ordinal))
        {
            return new ProfileEvaluation(
                RejectedProfile(
                    configuration,
                    metadata.Version,
                    fingerprint,
                    profile.UnityVersion),
                0,
                0,
                null,
                false);
        }
        var targetSpec = abiSpec ?? TargetAbiSpec.From(image.Format, image.Architecture, image.IsLittleEndian);
        var exactSource = profile.MetadataVersion == metadata.Version;
        profile = PortableRegistrationLayout.Attach(profile, targetSpec);

        try
        {
            var reader = new RegistrationReader(
                image,
                profile,
                exactSource
                    ? EvidenceConfidence.Fact
                    : EvidenceConfidence.Candidate,
                targetSpec.DataModel);
            ProvenFact<CodeRegistration> code;
            ProvenFact<MetadataRegistration> registration;
            if (configuration.CodeRegistrationAddress is { } codeAddress
                && configuration.MetadataRegistrationAddress is { } metadataAddress)
            {
                code = reader.ReadCodeRegistration(codeAddress);
                registration = reader.ReadMetadataRegistration(metadataAddress);
            }
            else if (configuration.CodeRegistrationAddress is null
                && configuration.MetadataRegistrationAddress is null)
            {
                var discovered = RegistrationDiscovery.Discover(
                    image,
                    profile,
                    facts.Types.Count,
                    exactSource
                        ? EvidenceConfidence.Fact
                        : EvidenceConfidence.Candidate);
                code = discovered.Code;
                registration = discovered.Metadata;
            }
            else
            {
                throw new InvalidDataException(
                    "CodeRegistration 与 MetadataRegistration 必须同时显式给出或同时自动发现。");
            }
            var checkedPointers = CountTables(code.Value, registration.Value);
            var valid = reader.ValidatePointerGraph(
                code.Value,
                registration.Value,
                out var failures);
            var validationFailures = failures.ToList();
            // 先验版本只决定怎么找到候选；能否当事实用由目标自身的不变量决定。
            var acceptance = TargetRegistrationAcceptance.Evaluate(
                metadata,
                code.Value,
                registration.Value,
                valid,
                facts.Types.Count,
                MetadataMemberReader.TryRead(metadata, out var members, out _)
                    && members is not null
                    ? members.Images.Length
                    : 0);
            var prior = $"{profile.UnityVersion}/md{profile.MetadataVersion}";
            code = TargetRegistrationAcceptance.Promote(code, acceptance, prior);
            registration = TargetRegistrationAcceptance.Promote(
                registration,
                acceptance,
                prior);
            if (valid)
            {
                facts.SetCodeRegistration(code);
                facts.SetMetadataRegistration(registration);
                var methodBindings = RegistrationMethodBinder.Bind(
                    image,
                    reader,
                    code,
                    facts,
                    scriptMethods);
                if (methodBindings.ModulesExactlyMatched <= 0
                    || methodBindings.MethodsBound <= 0
                    || !methodBindings.ContainsModule(configuration.ImageName))
                {
                    validationFailures.Add(
                        $"{configuration.ImageName} 的 CodeGenModule 与 script 方法全序"
                        + "未 100% 对齐；usage / 字段偏移仍按 registration 绑定。");
                }

                _ = RegistrationMethodBinder.BindFieldOffsets(
                    image,
                    registration,
                    facts);
                _ = RegistrationMethodBinder.BindTypeDefinitionSizes(
                    image,
                    registration,
                    facts);
                _ = RegistrationMetadataUsageBinder.Bind(
                    image,
                    metadata,
                    registration,
                    facts);
                _ = RegistrationMetadataUsageBinder.BindStringLiterals(
                    image,
                    metadata,
                    registration,
                    facts,
                    scriptStrings.Select(item => (item.Address, item.Value)));
                // v27 起 usage 槽不在 MetadataRegistration 里集中列出，只能从数据段的
                // 自校验 token 认出来；v39 上前两个 binder 都会零命中。
                _ = MetadataUsageSlotScanner.Bind(
                    image,
                    metadata,
                    registration,
                    facts,
                    codec,
                    MetadataUsageSlotScanner.ResolveFieldRefEntrySize(metadata));
                // GenericMethod 槽存的是 methodSpec 下标，TypeInfo/Type 槽存的是
                // Il2CppType 表下标；都要先解表才能落到名字。
                _ = MethodSpecBinder.Bind(image, registration, facts);
                _ = TypeModelBinder.Bind(image, registration, facts);
                _ = GenericInstBinder.Bind(image, registration, facts);
                _ = InstanceFieldLayoutBinder.Bind(
                    facts,
                    targetSpec);
                _ = RgctxBinder.Bind(image, facts, profile);
            }
            var acceptedPointers = valid ? checkedPointers : Math.Max(
                0,
                checkedPointers - validationFailures.Count);

            var evidenceFacts = code.Evidence.Items.Count(item =>
                    item.Confidence == EvidenceConfidence.Fact)
                + registration.Evidence.Items.Count(item =>
                    item.Confidence == EvidenceConfidence.Fact);
            var targetFingerprint = BenchmarkArtifacts.ComputeInputFingerprint(
                [],
                [
                    fingerprint,
                    $"code=0x{code.Value.Address:x}",
                    $"metadata=0x{registration.Value.Address:x}"
                ]);
            var checks = checkedPointers + 3;
            var passed = valid
                ? checks
                : Math.Max(0, checks - validationFailures.Count);
            return new ProfileEvaluation(
                new SourceProfileAcceptanceMetrics(
                    configuration.Game,
                    1,
                    valid ? 1 : 0,
                    exactSource ? 1 : 0,
                    checks,
                    passed,
                    metadata.Version,
                    valid ? $"{profile.UnityVersion}@{profile.ContentHash}" : string.Empty,
                    targetFingerprint,
                    evidenceFacts),
                checkedPointers,
                acceptedPointers,
                valid ? profile : null,
                valid && exactSource);
        }
        catch (Exception exception) when (
            exception is InvalidDataException
                or ArgumentException
                or OverflowException)
        {
            return new ProfileEvaluation(
                RejectedProfile(
                    configuration,
                    metadata.Version,
                    fingerprint,
                    profile.UnityVersion),
                0,
                0,
                null,
                false);
        }
    }

    private static SourceProfileAcceptanceMetrics RejectedProfile(
        BenchmarkGameConfiguration configuration,
        int metadataVersion,
        string fingerprint,
        string profile = "") =>
        new(
            configuration.Game,
            1,
            0,
            0,
            1,
            0,
            metadataVersion,
            profile,
            fingerprint,
            0);

    internal static HelperAddressBindingTable LoadRuntimeHelperBindings(
        BenchmarkGameConfiguration configuration,
        SourceProfileBundle? profile,
        IBinaryImage image)
    {
        if (string.IsNullOrWhiteSpace(configuration.RuntimeFactEvidencePath))
        {
            return new HelperAddressBindingTable();
        }

        if (profile is null)
        {
            throw new InvalidDataException(
                $"{configuration.Game} 提供了运行时事实，但 source-profile 未通过目标验收。");
        }

        var evidence = RuntimeFactArtifacts.Read(configuration.RuntimeFactEvidencePath);
        var imageHash = FileHash(configuration.ElfPath);
        var helpers = profile.Helper.Helpers
            .GroupBy(helper => helper.Name, StringComparer.Ordinal)
            .ToDictionary(
                group => group.Key,
                group => group.OrderBy(
                    helper => helper.Declaration,
                    StringComparer.Ordinal).ToArray(),
                StringComparer.Ordinal);
        foreach (var item in evidence)
        {
            if (!helpers.ContainsKey(item.SourceRule.RuleId))
            {
                throw new InvalidDataException(
                    $"运行时规则 {item.SourceRule.RuleId} 不在已接受 helper catalog 中。");
            }

            if (!string.Equals(
                    item.Layout.ProfileHash,
                    profile.ContentHash,
                    StringComparison.OrdinalIgnoreCase))
            {
                throw new InvalidDataException(
                    $"运行时规则 {item.SourceRule.RuleId} 的布局哈希不属于已接受 profile。");
            }
        }

        var bindings = new List<HelperAddressBinding>();
        foreach (var fact in RuntimeFactArtifacts.Promote(evidence))
        {
            var source = helpers[fact.RuleId];
            if (!string.Equals(
                    fact.ImageHash,
                    imageHash,
                    StringComparison.OrdinalIgnoreCase))
            {
                throw new InvalidDataException(
                    $"运行时事实 {fact.RuleId} 不属于当前 ELF。");
            }

            if (!IsSha256(fact.ConfigHash)
                || !IsSha256(fact.StabilityFingerprint)
                || !image.IsExecutableVirtualAddress(fact.EntryAddress))
            {
                throw new InvalidDataException(
                    $"运行时事实 {fact.RuleId} 的配置、摘要或入口地址无效。");
            }

            var allowedOperation = HelperOperationMap.FromName(source.First().Name);
            var semanticName = fact.SemanticId.StartsWith(
                "il2cpp.",
                StringComparison.Ordinal)
                    ? fact.SemanticId
                    : $"il2cpp.{fact.SemanticId}";
            if (allowedOperation is null
                || !RuntimeOperationNames.TryParseIntrinsic(
                    semanticName,
                    out var actualOperation)
                || actualOperation != allowedOperation)
            {
                throw new InvalidDataException(
                    $"运行时规则 {fact.RuleId} 的语义 {fact.SemanticId} "
                    + "未由 helper catalog 唯一授权。");
            }

            if (!RuntimeEvidence.TryCreateHelperBinding(
                    fact,
                    HelperEffects(source),
                    out var binding))
            {
                throw new InvalidDataException(
                    $"运行时事实 {fact.RuleId} 的语义名 {fact.SemanticId} 未受支持。");
            }

            bindings.Add(binding);
        }

        return new HelperAddressBindingTable(bindings);
    }

    private static HelperAddressBindingTable MergeHelperBindings(
        HelperAddressBindingTable left,
        HelperAddressBindingTable right)
    {
        var merged = new List<HelperAddressBinding>();
        foreach (var address in left.Addresses.Concat(right.Addresses).Distinct())
        {
            merged.AddRange(left.GetBindings(address));
            merged.AddRange(right.GetBindings(address));
        }

        return new HelperAddressBindingTable(merged);
    }

    private static bool IsSha256(string value) =>
        value.Length == 64 && value.All(Uri.IsHexDigit);

    private static string FileHash(string path)
    {
        using var stream = File.OpenRead(path);
        return Convert.ToHexStringLower(SHA256.HashData(stream));
    }

    private static HelperEffect HelperEffects(
        IEnumerable<CodegenHelperProfile> helpers)
    {
        var result = HelperEffect.None;
        var noReturn = false;
        foreach (var helper in helpers)
        {
            noReturn |= helper.IsNoReturn;
            foreach (var effect in helper.Effects)
            {
                result |= effect switch
                {
                    "allocate" => HelperEffect.Allocates | HelperEffect.WritesMemory,
                    "throw" => HelperEffect.MayThrow,
                    "write-barrier" => HelperEffect.WritesMemory,
                    "class-init" => HelperEffect.InitializesRuntime | HelperEffect.WritesMemory,
                    "invoke" => HelperEffect.DispatchesCall | HelperEffect.InvokesManagedCode,
                    "metadata" => HelperEffect.UsesMetadata | HelperEffect.ReadsMemory,
                    "memory-copy" => HelperEffect.ReadsMemory | HelperEffect.WritesMemory,
                    "type-check" => HelperEffect.ReadsMemory,
                    "no-return" => HelperEffect.NoReturn,
                    _ => HelperEffect.None
                };
            }
        }

        if (noReturn)
        {
            result |= HelperEffect.NoReturn;
        }

        return result;
    }

    private static int CountTables(
        CodeRegistration code,
        MetadataRegistration metadata) =>
        new RegistrationTable?[]
        {
            code.ReversePInvokeWrappers,
            code.GenericMethodPointers,
            code.InvokerPointers,
            code.CodeGenModules,
            metadata.GenericClasses,
            metadata.GenericInstantiations,
            metadata.GenericMethodTable,
            metadata.Types,
            metadata.MethodSpecs,
            metadata.FieldOffsets,
            metadata.TypeDefinitionSizes,
            metadata.MetadataUsages
        }.Count(table => table is not null);

    private static (int Total, int Verified) BranchMetrics(MachineMethod method)
    {
        var branches = method.Blocks.Values
            .SelectMany(block => block.Operations.Select(operation => (block, operation)))
            .Where(item => item.operation.Opcode == MachineOpcode.ConditionalBranch)
            .ToArray();
        var verified = branches.Count(item =>
        {
            if (!item.operation.Attributes.TryGetValue("mnemonic", out var mnemonic)
                || mnemonic is not ("cbz" or "cbnz" or "tbz" or "tbnz")
                    && !mnemonic.StartsWith("b.", StringComparison.Ordinal))
            {
                return false;
            }

            if (!item.operation.Attributes.TryGetValue("target", out var targetText)
                || !TryHex(targetText, out var expectedTrue))
            {
                return false;
            }

            var expectedFalse = checked(
                item.operation.Address + (ulong)item.operation.InstructionSize);
            var trueEdges = item.block.Successors
                .Where(edge => edge.Kind == ControlFlowEdgeKind.True)
                .ToArray();
            var falseEdges = item.block.Successors
                .Where(edge => edge.Kind == ControlFlowEdgeKind.False)
                .ToArray();
            return trueEdges.Length == 1
                && falseEdges.Length == 1
                && EdgeTargets(method, trueEdges[0], expectedTrue)
                && EdgeTargets(method, falseEdges[0], expectedFalse);
        });
        return (branches.Length, verified);
    }

    private static int CountRepresentedMachineEdges(
        MachineMethod machine,
        SemanticMethod semantic)
    {
        var graph = ControlFlowGraph.Build(semantic);
        var machineBlocks = machine.Blocks.Keys.Select(block => block.Id).ToHashSet();
        return machine.Blocks.Values
            .SelectMany(block => block.Successors)
            .Count(edge => IsRepresented(edge, graph, machineBlocks));
    }

    private static bool IsRepresented(
        ControlFlowEdge edge,
        ControlFlowGraph graph,
        IReadOnlySet<int> machineBlocks)
    {
        if (edge.Target is null)
        {
            return edge.Kind == ControlFlowEdgeKind.Indirect
                && graph.Nodes.TryGetValue(edge.Source.Id, out var source)
                && StructuredStatementFactory.Terminator(source.Block)
                    is SemanticStatement.IndirectBranch;
        }

        var expectedKind = edge.Kind switch
        {
            ControlFlowEdgeKind.True => StructuredEdgeKind.True,
            ControlFlowEdgeKind.False => StructuredEdgeKind.False,
            ControlFlowEdgeKind.FallThrough or ControlFlowEdgeKind.Direct =>
                StructuredEdgeKind.Direct,
            _ => (StructuredEdgeKind?)null
        };
        if (expectedKind is null
            || !graph.Nodes.TryGetValue(edge.Source.Id, out var sourceNode))
        {
            return false;
        }

        var candidates = sourceNode.Successors
            .Where(candidate => candidate.Kind == expectedKind)
            .Select(candidate => candidate.Target)
            .ToArray();
        foreach (var candidate in candidates)
        {
            var current = candidate;
            var visited = new HashSet<int>();
            while (visited.Add(current))
            {
                if (current == edge.Target.Value.Id)
                {
                    return true;
                }

                if (machineBlocks.Contains(current)
                    || !graph.Nodes.TryGetValue(current, out var synthetic))
                {
                    break;
                }

                var direct = synthetic.Successors
                    .Where(item => item.Kind == StructuredEdgeKind.Direct)
                    .Select(item => item.Target)
                    .ToArray();
                if (direct.Length != 1)
                {
                    break;
                }

                current = direct[0];
            }
        }

        return false;
    }

    private static bool EdgeTargets(
        MachineMethod method,
        ControlFlowEdge edge,
        ulong expected) =>
        edge.NativeTarget == expected
        || edge.Target is { } target
        && method.Blocks.TryGetValue(target, out var block)
        && block.StartAddress == expected;

    private static (int Total, int Resolved) CallMetrics(
        MachineMethod method,
        IReadOnlySet<ulong> knownTargets,
        IBinaryImage image)
    {
        _ = image;
        var calls = method.Blocks.Values
            .SelectMany(block => block.Operations)
            .Where(operation => operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall)
            .ToArray();
        // 只统计真实命中已知托管方法或运行时 helper 绑定的调用目标，
        // 禁止把“落在任意可执行段内”的未解析地址伪装成已解析调用。
        var resolved = calls.Count(operation =>
            operation.Attributes.TryGetValue("target", out var target)
            && TryHex(target, out var address)
            && knownTargets.Contains(address));
        return (calls.Length, resolved);
    }

    private static SemanticMetricValues SemanticMetrics(
        MachineMethod machine,
        SsaMethod ssa,
        SemanticMethod semantic,
        FactDbSemanticAdapters adapters)
    {
        var memoryFieldOperations = machine.Blocks.Values
            .SelectMany(block => block.Operations)
            .Where(operation =>
                (operation.Opcode is MachineOpcode.Load or MachineOpcode.Store)
                && operation.MemoryRegion == MemoryRegion.UnknownHeap
                && operation.Attributes.ContainsKey("displacement"))
            .ToArray();
        var expressions = semantic.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(Expressions)
            .ToArray();
        var resolvedFieldAddresses = expressions
            .OfType<SemanticExpression.Field>()
            .SelectMany(expression => InstructionAddresses(expression.Evidence))
            .ToHashSet();
        var resolvedFields = memoryFieldOperations.Count(operation =>
            InstructionAddresses(operation.Evidence).Any(resolvedFieldAddresses.Contains));
        var stringOperations = ssa.Blocks.Values
            .SelectMany(block => block.Operations)
            .Where(operation =>
                adapters.ResolveUsage(ssa, operation)?.Value.Kind
                    == Khymics.Decompiler.Semantics.MetadataUsageKind.StringLiteral)
            .ToArray();
        var resolvedStringAddresses = expressions
            .OfType<SemanticExpression.Constant>()
            .Where(expression => expression.Value is string)
            .SelectMany(expression => InstructionAddresses(expression.Evidence))
            .ToHashSet();
        var resolvedStrings = stringOperations.Count(operation =>
            InstructionAddresses(operation.Evidence).Any(resolvedStringAddresses.Contains));
        var helperExpressions = expressions.Where(expression =>
            expression is SemanticExpression.NewObject
                or SemanticExpression.NewArray
                or SemanticExpression.Call { Dispatch: CallDispatch.Recovered }
            || expression is SemanticExpression.RuntimeIntrinsic intrinsic
                && intrinsic.Name.StartsWith("il2cpp.", StringComparison.Ordinal))
            .ToArray();
        var verifiedHelpers = helperExpressions.Count(expression =>
            expression.Evidence.Items.Any(item =>
                item.SourceKind == EvidenceSourceKind.Dynamic
                && item.Confidence == EvidenceConfidence.Fact));
        return new SemanticMetricValues(
            memoryFieldOperations.Length,
            resolvedFields,
            stringOperations.Length,
            resolvedStrings,
            ssa.Values.Values.Count(value =>
                value.Type is not TypeConstraint.Unknown
                    and not TypeConstraint.Conflict),
            ssa.Values.Count,
            helperExpressions.Length,
            verifiedHelpers);
    }

    private static IEnumerable<ulong> InstructionAddresses(EvidenceSet evidence) =>
        evidence.Items
            .Where(item =>
                item.SourceKind == EvidenceSourceKind.Instruction
                && item.AddressStart.HasValue)
            .Select(item => item.AddressStart!.Value)
            .Distinct();

    private static IEnumerable<SemanticExpression> Expressions(
        SemanticStatement statement)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                return Descendants(assign.Target).Concat(Descendants(assign.Value));
            case SemanticStatement.Expression expression:
                return Descendants(expression.Value);
            case SemanticStatement.Return { Value: not null } returned:
                return Descendants(returned.Value);
            case SemanticStatement.Throw thrown:
                return Descendants(thrown.Value);
            case SemanticStatement.StoreIntrinsic store:
                return store.Arguments.SelectMany(Descendants);
            case SemanticStatement.ConditionalBranch branch:
                return Descendants(branch.Condition);
            case SemanticStatement.IndirectBranch branch:
                return Descendants(branch.Target);
            default:
                return [];
        }
    }

    private static IEnumerable<SemanticExpression> Descendants(
        SemanticExpression expression)
    {
        yield return expression;
        IEnumerable<SemanticExpression> children = expression switch
        {
            SemanticExpression.Binary binary => [binary.Left, binary.Right],
            SemanticExpression.Unary unary => [unary.Operand],
            SemanticExpression.Call call => call.Arguments
                .Concat(call.Receiver is null ? [] : [call.Receiver]),
            SemanticExpression.Field { Receiver: not null } field => [field.Receiver],
            SemanticExpression.ArrayElement element => element.Second is { } trailing ? [element.Array, element.Index, trailing] : [element.Array, element.Index],
            SemanticExpression.NewObject created => created.Arguments,
            SemanticExpression.NewArray array => array.Operands,
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Arguments,
            _ => []
        };
        foreach (var child in children)
        {
            foreach (var nested in Descendants(child))
            {
                yield return nested;
            }
        }
    }

    internal static int CountValidatedTables(GlobalMetadata metadata)
    {
        ArgumentNullException.ThrowIfNull(metadata);
        var dataLength = (long)metadata.Data.Length;
        var memberReaderOk = MetadataMemberReader.TryRead(metadata, out _, out _);
        var validated = 0;
        foreach (var table in metadata.Tables)
        {
            var inBounds = table.Offset >= 0
                && table.Size >= 0
                && (long)table.Offset + table.Size <= dataLength;
            if (!inBounds)
            {
                continue;
            }

            if (!table.ExtraFields.IsDefaultOrEmpty
                && (table.ExtraFields[0] < 0
                    || (table.Size == 0 && table.ExtraFields[0] != 0)
                    || table.ExtraFields[0] > table.Size))
            {
                continue;
            }

            if (!memberReaderOk
                && table.Name is "typeDefinitions" or "methods" or "fields" or "parameters" or "images" or "assemblies")
            {
                continue;
            }

            validated++;
        }

        return validated;
    }

    private static bool TryHex(string value, out ulong result)
    {
        var normalized = value.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            ? value[2..]
            : value;
        return ulong.TryParse(
            normalized,
            System.Globalization.NumberStyles.AllowHexSpecifier,
            System.Globalization.CultureInfo.InvariantCulture,
            out result);
    }

    private sealed record GameBenchmarkResult(
        CoverageMetrics Coverage,
        SourceRecallMetrics Recall,
        SourceProfileAcceptanceMetrics Profile,
        MetadataRecoveryMetrics Metadata,
        ArmRecoveryMetrics Arm,
        SemanticRecoveryMetrics Semantics,
        EmissionQualityMetrics Emission,
        IReadOnlyList<MethodVerificationMetrics> Methods);

    private sealed record SemanticMetricValues(
        int FieldReferences,
        int ResolvedFields,
        int StringReferences,
        int ResolvedStrings,
        int TypedValues,
        int Values,
        int HelperPredictions,
        int VerifiedHelpers);

    private sealed record ProfileEvaluation(
        SourceProfileAcceptanceMetrics? Profile,
        int RegistrationChecked,
        int RegistrationAccepted,
        SourceProfileBundle? SourceProfile,
        bool ExactSource);
}
