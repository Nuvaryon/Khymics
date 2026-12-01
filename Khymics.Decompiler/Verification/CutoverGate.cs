using System.Buffers.Binary;
using System.Security.Cryptography;
using System.Text;

namespace Khymics.Decompiler.Verification;

public static class CutoverGate
{
    public static CutoverDecision Evaluate(
        CutoverBaseline baseline,
        IReadOnlyDictionary<string, CoverageMetrics> currentCoverage,
        IReadOnlyDictionary<string, SourceRecallMetrics> currentRecall,
        IEnumerable<MethodVerificationMetrics> methodMetrics)
    {
        var failures = new List<string>();
        var improvements = new List<string>();

        foreach (var method in methodMetrics)
        {
            if (method.DecodedInstructions < 0
                || method.AccountedInstructions < 0
                || method.OpaqueInstructions < 0
                || method.OpaqueInstructions > method.AccountedInstructions
                || method.ControlFlowEdges < 0
                || method.CoveredControlFlowEdges < 0
                || method.CoveredControlFlowEdges > method.ControlFlowEdges
                || method.UnknownIndirectEdges < 0
                || method.Diagnostics < 0
                || method.HasSilentInstructionLoss
                    != (method.DecodedInstructions != method.AccountedInstructions)
                || method.HasSilentEdgeLoss
                    != (method.CoveredControlFlowEdges != method.ControlFlowEdges))
            {
                failures.Add($"{method.Method} 的逐方法计数或派生状态不自洽。");
            }

            if (method.HasSilentInstructionLoss)
            {
                failures.Add($"{method.Method} 存在静默指令丢失。");
            }

            if (method.HasSilentEdgeLoss)
            {
                failures.Add(
                    $"{method.Method} 存在静默 CFG 边丢失。");
            }
        }

        foreach (var (game, expected) in baseline.Coverage)
        {
            if (!currentCoverage.TryGetValue(game, out var actual))
            {
                failures.Add($"{game} 缺少覆盖率结果。");
                continue;
            }

            if (!string.Equals(actual.Game, game, StringComparison.Ordinal)
                || actual.TotalMethods < 0
                || actual.FullyRecovered < 0
                || actual.FullyRecovered > actual.TotalMethods)
            {
                failures.Add($"{game} 覆盖率原始计数不自洽。");
                continue;
            }

            if (actual.TotalMethods < expected.TotalMethods)
            {
                failures.Add(
                    $"{game} 覆盖率样本 {actual.TotalMethods} 少于冻结基线 {expected.TotalMethods}。");
            }

            if (actual.Ratio + 1e-9 < expected.Ratio)
            {
                failures.Add(
                    $"{game} 覆盖率 {actual.Ratio:P1} 低于基线 {expected.Ratio:P1}。");
            }
            else if (actual.Ratio > expected.Ratio)
            {
                improvements.Add(
                    $"{game} 覆盖率 {expected.Ratio:P1} → {actual.Ratio:P1}。");
            }
        }

        foreach (var (game, expected) in baseline.Recall)
        {
            if (!currentRecall.TryGetValue(game, out var actual))
            {
                failures.Add($"{game} 缺少源码骨架召回结果。");
                continue;
            }

            var expectedCallRecall = actual.SourceCalls == 0
                ? 0
                : 1 - (double)actual.MissingCalls / actual.SourceCalls;
            var expectedStringRecall = actual.SourceStrings == 0
                ? 0
                : 1 - (double)actual.MissingStrings / actual.SourceStrings;
            if (!string.Equals(actual.Game, game, StringComparison.Ordinal)
                || actual.PairedMethods < 0
                || actual.SourceCalls < 0
                || actual.MissingCalls < 0
                || actual.MissingCalls > actual.SourceCalls
                || !double.IsFinite(actual.CallRecall)
                || actual.CallRecall is < 0 or > 1
                || Math.Abs(actual.CallRecall - expectedCallRecall) > 1e-9
                || !double.IsFinite(actual.StringRecall)
                || actual.StringRecall is < 0 or > 1
                || actual.SourceStrings < 0
                || actual.MissingStrings < 0
                || actual.MissingStrings > actual.SourceStrings
                || actual.SourceStrings > 0
                    && Math.Abs(actual.StringRecall - expectedStringRecall) > 1e-9
                || actual.ControlFlowGaps is null
                || actual.ControlFlowGaps.Values.Any(value => value < 0))
            {
                failures.Add($"{game} 源码召回原始计数或派生比例不自洽。");
                continue;
            }

            if (actual.PairedMethods < expected.PairedMethods
                || actual.SourceCalls < expected.SourceCalls)
            {
                failures.Add(
                    $"{game} 源码配对样本不足（方法 {actual.PairedMethods}/{expected.PairedMethods}，"
                    + $"调用 {actual.SourceCalls}/{expected.SourceCalls}）。");
            }

            if (actual.CallRecall + 1e-9 < expected.CallRecall)
            {
                failures.Add(
                    $"{game} 调用召回 {actual.CallRecall:P1} 低于基线 {expected.CallRecall:P1}。");
            }
            else if (actual.CallRecall > expected.CallRecall)
            {
                improvements.Add(
                    $"{game} 调用召回 {expected.CallRecall:P1} → {actual.CallRecall:P1}。");
            }

            if (actual.StringRecall + 1e-9 < expected.StringRecall)
            {
                failures.Add(
                    $"{game} 字符串召回 {actual.StringRecall:P1} 低于基线 {expected.StringRecall:P1}。");
            }
            else if (actual.StringRecall > expected.StringRecall)
            {
                improvements.Add(
                    $"{game} 字符串召回 {expected.StringRecall:P1} → {actual.StringRecall:P1}。");
            }

            var expectedGap = expected.ControlFlowGaps.Values.Sum();
            var actualGap = actual.ControlFlowGaps.Values.Sum();
            if (actualGap > expectedGap)
            {
                failures.Add(
                    $"{game} 控制流缺口 {actualGap} 高于基线 {expectedGap}。");
            }
            else if (actualGap < expectedGap)
            {
                improvements.Add(
                    $"{game} 控制流缺口 {expectedGap} → {actualGap}。");
            }
        }

        if (improvements.Count == 0)
        {
            failures.Add("尚无可重复的覆盖率、调用召回或控制流净提升。");
        }

        return new CutoverDecision(failures.Count == 0, failures, improvements);
    }

    public static CutoverDecision EvaluateLayered(
        CutoverBaseline baseline,
        LayeredBenchmarkResult current)
    {
        ArgumentNullException.ThrowIfNull(baseline);
        ArgumentNullException.ThrowIfNull(current);
        var basic = Evaluate(
            baseline,
            current.Coverage,
            current.Recall,
            current.Methods);
        var failures = basic.Failures.ToList();
        var improvements = basic.Improvements.ToList();

        if (!string.Equals(
                current.Schema,
                LayeredBenchmarkResult.CurrentSchema,
                StringComparison.Ordinal))
        {
            failures.Add($"不支持的分层基准 schema：{current.Schema}。");
        }

        ValidateFingerprint(current.InputFingerprint, "输入", failures);
        ValidateFingerprint(current.OutputFingerprint, "输出", failures);
        ValidateFingerprint(current.CorpusFingerprint, "语料", failures);
        if (!string.Equals(
                current.CorpusFingerprint,
                baseline.CorpusFingerprint,
                StringComparison.OrdinalIgnoreCase))
        {
            failures.Add("固定 ELF、metadata、script、参考源码或基准配置的语料指纹已漂移。");
        }
        var expectedMethodCount = baseline.Coverage.Values.Sum(item => item.TotalMethods);
        if (current.Methods.Count != expectedMethodCount)
        {
            failures.Add(
                $"逐方法核验样本 {current.Methods.Count} 不等于冻结样本 {expectedMethodCount}。");
        }

        var duplicateMethods = current.Methods
            .GroupBy(item => item.Method, StringComparer.Ordinal)
            .Where(group => group.Count() != 1)
            .Select(group => group.Key)
            .Take(5)
            .ToArray();
        if (duplicateMethods.Length > 0)
        {
            failures.Add(
                $"逐方法核验包含重复身份：{string.Join(", ", duplicateMethods)}。");
        }

        foreach (var game in baseline.Coverage.Keys.Order(StringComparer.Ordinal))
        {
            var gameMethodCount = current.Methods.Count(method =>
                method.Method.StartsWith($"{game}:", StringComparison.Ordinal));
            if (gameMethodCount != baseline.Coverage[game].TotalMethods)
            {
                failures.Add(
                    $"{game} 逐方法身份数 {gameMethodCount} 不等于冻结样本 "
                    + $"{baseline.Coverage[game].TotalMethods}。");
            }

            var methodFingerprint = MethodIdentityFingerprint(
                current.Methods
                    .Where(method =>
                        method.Method.StartsWith($"{game}:", StringComparison.Ordinal))
                    .Select(method => method.Method));
            if (baseline.MethodIdentityFingerprints is null
                || !baseline.MethodIdentityFingerprints.TryGetValue(
                    game,
                    out var expectedMethodFingerprint)
                || !string.Equals(
                    methodFingerprint,
                    expectedMethodFingerprint,
                    StringComparison.OrdinalIgnoreCase))
            {
                failures.Add($"{game} 的固定方法身份集合已漂移。");
            }

            if (!current.Profiles.TryGetValue(game, out var profile))
            {
                failures.Add($"{game} 缺少 source-profile 验收指标。");
            }
            else
            {
                if (profile.CandidateProfiles < 0
                    || profile.AcceptedProfiles < 0
                    || profile.AcceptedProfiles > profile.CandidateProfiles
                    || profile.ExactSourceProfiles < 0
                    || profile.ExactSourceProfiles > profile.CandidateProfiles
                    || profile.LayoutChecks < 0
                    || profile.PassedLayoutChecks < 0
                    || profile.PassedLayoutChecks > profile.LayoutChecks
                    || profile.MetadataVersion <= 0
                    || !string.Equals(profile.Game, game, StringComparison.Ordinal))
                {
                    failures.Add($"{game} source-profile 原始计数不自洽。");
                }

                if (profile.CandidateProfiles <= 0
                    || profile.AcceptedProfiles != 1
                    || profile.ExactSourceProfiles != 1
                    || profile.LayoutChecks <= 0
                    || profile.PassedLayoutChecks != profile.LayoutChecks
                    || string.IsNullOrWhiteSpace(profile.SelectedProfile)
                    || profile.EvidenceFacts <= 0
                    || profile.EvidenceFingerprint.Length != 64
                    || profile.EvidenceFingerprint.Any(character =>
                        !Uri.IsHexDigit(character)))
                {
                    failures.Add($"{game} source-profile 未通过唯一且完整的布局验收。");
                }
            }

            if (!current.Metadata.TryGetValue(game, out var metadata))
            {
                failures.Add($"{game} 缺少 metadata/registration 指标。");
            }
            else
            {
                if (!string.Equals(metadata.Game, game, StringComparison.Ordinal)
                    || metadata.TablesExpected < 0
                    || metadata.TablesValidated < 0
                    || metadata.TablesValidated > metadata.TablesExpected
                    || metadata.TypeDefinitions < 0
                    || metadata.MethodDefinitions < 0
                    || metadata.FieldDefinitions < 0
                    || metadata.RegistrationPointersChecked < 0
                    || metadata.RegistrationPointersAccepted < 0
                    || metadata.RegistrationPointersAccepted
                        > metadata.RegistrationPointersChecked
                    || metadata.FactConflicts < 0)
                {
                    failures.Add($"{game} metadata/registration 原始计数不自洽。");
                }

                if (metadata.TablesExpected <= 0
                    || metadata.TablesValidated != metadata.TablesExpected
                    || metadata.TypeDefinitions <= 0
                    || metadata.MethodDefinitions <= 0
                    || metadata.FieldDefinitions <= 0)
                {
                    failures.Add($"{game} metadata 表或定义未完整验证。");
                }

                if (metadata.RegistrationPointersChecked < 8
                    || metadata.RegistrationPointersAccepted
                        != metadata.RegistrationPointersChecked)
                {
                    failures.Add($"{game} registration 指针图验收不完整。");
                }

                if (metadata.FactConflicts > 0)
                {
                    failures.Add($"{game} 仍有 {metadata.FactConflicts} 个事实冲突。");
                }
            }

            if (!current.Arm.TryGetValue(game, out var arm))
            {
                failures.Add($"{game} 缺少 ARM64/CFG 指标。");
            }
            else
            {
                if (!string.Equals(arm.Game, game, StringComparison.Ordinal)
                    || arm.Methods < 0
                    || arm.DecodedInstructions < 0
                    || arm.AccountedInstructions < 0
                    || arm.OpaqueInstructions < 0
                    || arm.OpaqueInstructions > arm.AccountedInstructions
                    || arm.ControlFlowEdges < 0
                    || arm.CoveredControlFlowEdges < 0
                    || arm.CoveredControlFlowEdges > arm.ControlFlowEdges
                    || arm.ConditionalBranches < 0
                    || arm.VerifiedBranchPolarities < 0
                    || arm.VerifiedBranchPolarities > arm.ConditionalBranches
                    || arm.Calls < 0
                    || arm.ResolvedCallTargets < 0
                    || arm.ResolvedCallTargets > arm.Calls)
                {
                    failures.Add($"{game} ARM64 原始计数不自洽。");
                }

                if (arm.Methods != baseline.Coverage[game].TotalMethods)
                {
                    failures.Add(
                        $"{game} ARM64 方法样本 {arm.Methods} 不等于冻结样本 "
                        + $"{baseline.Coverage[game].TotalMethods}。");
                }

                if (arm.DecodedInstructions < arm.Methods
                    || arm.AccountedInstructions != arm.DecodedInstructions)
                {
                    failures.Add(
                        $"{game} 指令记账不闭合（{arm.AccountedInstructions}/{arm.DecodedInstructions}）。");
                }

                if (arm.CoveredControlFlowEdges != arm.ControlFlowEdges)
                {
                    failures.Add(
                        $"{game} CFG 边覆盖不闭合（{arm.CoveredControlFlowEdges}/{arm.ControlFlowEdges}）。");
                }

                if (arm.VerifiedBranchPolarities != arm.ConditionalBranches)
                {
                    failures.Add(
                        $"{game} 分支极性验证不闭合（{arm.VerifiedBranchPolarities}/{arm.ConditionalBranches}）。");
                }

                if (arm.Calls <= 0 || arm.CallTargetRatio < 0.90)
                {
                    failures.Add(
                        $"{game} 调用目标解析率 {arm.CallTargetRatio:P1} 未达到 90.0%。");
                }
            }

            if (!current.Semantics.TryGetValue(game, out var semantics))
            {
                failures.Add($"{game} 缺少字段/字符串/类型/helper 指标。");
            }
            else
            {
                if (!string.Equals(semantics.Game, game, StringComparison.Ordinal)
                    || semantics.FieldReferences < 0
                    || semantics.ResolvedFields < 0
                    || semantics.ResolvedFields > semantics.FieldReferences
                    || semantics.StringReferences < 0
                    || semantics.ResolvedStrings < 0
                    || semantics.ResolvedStrings > semantics.StringReferences
                    || semantics.TypedValues < 0
                    || semantics.Values < 0
                    || semantics.TypedValues > semantics.Values
                    || semantics.HelperPredictions < 0
                    || semantics.VerifiedHelpers < 0
                    || semantics.VerifiedHelpers > semantics.HelperPredictions
                    || semantics.FalseHelperRecoveries < 0
                    || semantics.FalseHelperRecoveries > semantics.HelperPredictions)
                {
                    failures.Add($"{game} 语义恢复原始计数不自洽。");
                }

                if (semantics.VerifiedHelpers != semantics.HelperPredictions
                    || semantics.FalseHelperRecoveries != 0)
                {
                    failures.Add($"{game} helper 精确率没有得到全量正例/反例验证。");
                }
                if (semantics.HelperPredictions > 0)
                {
                    ValidateFingerprint(
                        semantics.RuntimeEvidenceFingerprint,
                        $"{game} 运行时证据",
                        failures);
                }

                if (semantics.FieldReferences <= 0 || semantics.FieldRecall < 0.80)
                {
                    failures.Add(
                        $"{game} 字段恢复率 {semantics.FieldRecall:P1} 未达到 80.0%。");
                }

                if (semantics.StringReferences <= 0 || semantics.StringRecall < 0.90)
                {
                    failures.Add(
                        $"{game} 字符串事实恢复率 {semantics.StringRecall:P1} 未达到 90.0%。");
                }

                if (semantics.Values <= 0 || semantics.TypeRatio < 0.80)
                {
                    failures.Add(
                        $"{game} 类型约束覆盖率 {semantics.TypeRatio:P1} 未达到 80.0%。");
                }
            }

            if (!current.Emission.TryGetValue(game, out var emission))
            {
                failures.Add($"{game} 缺少 C# 发射指标。");
            }
            else
            {
                if (!string.Equals(emission.Game, game, StringComparison.Ordinal)
                    || emission.Methods < 0
                    || emission.SyntaxCleanMethods < 0
                    || emission.SyntaxCleanMethods > emission.Methods
                    || emission.RoslynCleanMethods < 0
                    || emission.RoslynCleanMethods > emission.Methods
                    || emission.StructuredMethods < 0
                    || emission.StructuredMethods > emission.Methods
                    || emission.GotoMethods < 0
                    || emission.GotoMethods > emission.Methods
                    || emission.DispatcherMethods < 0
                    || emission.DispatcherMethods > emission.Methods
                    || emission.DeterministicMethods < 0
                    || emission.DeterministicMethods > emission.Methods)
                {
                    failures.Add($"{game} C# 发射原始计数不自洽。");
                }

                if (emission.Methods != baseline.Coverage[game].TotalMethods
                    || emission.SyntaxCleanMethods != emission.Methods)
                {
                    failures.Add($"{game} 不是全部方法都通过 Roslyn 语法检查。");
                }

                if (emission.RoslynCleanMethods != emission.Methods)
                {
                    failures.Add($"{game} 不是全部方法都通过 Roslyn 编译诊断。");
                }

                if (emission.DeterministicMethods != emission.Methods)
                {
                    failures.Add($"{game} 发射结果未达到逐方法确定性。");
                }
            }
        }

        if (current.Equivalence is { } equivalence)
        {
            if (equivalence.TotalCases < 0
                || equivalence.PassedCases < 0
                || equivalence.FailedCases < 0
                || equivalence.PassedCases + equivalence.FailedCases != equivalence.TotalCases)
            {
                failures.Add("运行期行为等价性验收原始计数不自洽。");
            }
            else if (equivalence.TotalCases == 0)
            {
                failures.Add("运行期行为等价性验收样本数为 0。");
            }
            else if (equivalence.FailedCases > 0)
            {
                var detail = equivalence.FailureDetails is { Count: > 0 } details
                    ? $"（{string.Join("; ", details.Take(5))}）"
                    : string.Empty;
                failures.Add(
                    $"运行期行为等价性验收失败 {equivalence.FailedCases}/{equivalence.TotalCases}{detail}。");
            }
            else
            {
                improvements.Add(
                    $"运行期行为等价性验收通过 {equivalence.PassedCases}/{equivalence.TotalCases}。");
            }
        }

        var sourceImprovement = baseline.Recall.Any(item =>
            current.Recall.TryGetValue(item.Key, out var actual)
            && (actual.CallRecall > item.Value.CallRecall
                || actual.ControlFlowGaps.Values.Sum()
                    < item.Value.ControlFlowGaps.Values.Sum()));
        if (!sourceImprovement)
        {
            failures.Add("复杂方法的调用或控制流召回没有可重复净提升。");
        }

        return new CutoverDecision(
            failures.Count == 0,
            failures.Distinct(StringComparer.Ordinal).ToArray(),
            improvements.Distinct(StringComparer.Ordinal).ToArray());
    }

    public static CutoverManifest CreateManifest(
        LayeredBenchmarkResult benchmark,
        CutoverDecision decision) =>
        new(
            CutoverManifest.CurrentSchema,
            decision.Accepted ? "csharp" : "python-oracle",
            decision.Accepted,
            benchmark.InputFingerprint,
            benchmark.OutputFingerprint,
            decision.Failures,
            decision.Improvements);

    private static void ValidateFingerprint(
        string fingerprint,
        string name,
        ICollection<string> failures)
    {
        if (fingerprint.Length != 64
            || fingerprint.Any(character => !Uri.IsHexDigit(character)))
        {
            failures.Add($"{name}指纹不是 64 位 SHA256。");
        }
    }

    private static string MethodIdentityFingerprint(IEnumerable<string> methods)
    {
        using var hash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        Span<byte> length = stackalloc byte[sizeof(int)];
        foreach (var method in methods.Order(StringComparer.Ordinal))
        {
            var bytes = Encoding.UTF8.GetBytes(method);
            BinaryPrimitives.WriteInt32LittleEndian(length, bytes.Length);
            hash.AppendData(length);
            hash.AppendData(bytes);
        }

        return Convert.ToHexStringLower(hash.GetHashAndReset());
    }

    public static CutoverBaseline FrozenBaseline() =>
        new(
            new Dictionary<string, CoverageMetrics>(StringComparer.Ordinal)
            {
                ["game_1"] = new("game_1", 1176, 3545),
                ["game_2"] = new("game_2", 906, 3200)
            },
            new Dictionary<string, SourceRecallMetrics>(StringComparer.Ordinal)
            {
                ["game_1"] = new(
                    "game_1",
                    188,
                    496,
                    210,
                    1 - 210.0 / 496,
                    0.92,
                    new Dictionary<string, int>
                    {
                        ["if"] = 7,
                        ["for"] = 18,
                        ["foreach"] = 11,
                        ["switch"] = 1,
                        ["return"] = 23
                    }),
                ["game_2"] = new(
                    "game_2",
                    264,
                    644,
                    234,
                    1 - 234.0 / 644,
                    0.93,
                    new Dictionary<string, int>
                    {
                        ["if"] = 27,
                        ["for"] = 50,
                        ["foreach"] = 8,
                        ["while"] = 3,
                        ["switch"] = 1,
                        ["return"] = 58
                    })
            },
            "9fdd5c43678f6ed322fd1a8688358e47e9ecfaffec571de4756680292066713c",
            // 身份串是 $"{game}:" + MethodKey.ToString()，而 MethodKey 以空 Assembly 的
            // TypeKey 开头，所以 game 之后恰好两个冒号。此前的冻结值多拼了一个冒号，
            // 门禁因而恒报「身份集合已漂移」；cohort（3545/3200）本身从未变过。
            new Dictionary<string, string>(StringComparer.Ordinal)
            {
                ["game_1"] =
                    "a5ea67a76b472808647ccc418d871a677d35df4d86edaf69b9956c27d4cc47fa",
                ["game_2"] =
                    "181c451784bc361ef5bb689dd1737dd2cca6b40b642dee55da24d701a090c3f2"
            });
}
