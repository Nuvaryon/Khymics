using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Metadata;

namespace Khymics.Decompiler.Profiles;

public sealed record TargetRegistrationInvariant(
    string Id,
    bool Passed,
    string Detail);

public sealed record TargetRegistrationAcceptanceResult(
    ImmutableArray<TargetRegistrationInvariant> Invariants)
{
    public static TargetRegistrationAcceptanceResult Empty { get; } = new([]);

    public int Checked => Invariants.Length;

    public int Passed => Invariants.Count(item => item.Passed);

    /// <summary>全部不变量成立才算目标侧验收通过；任何一条不成立都不得升格。</summary>
    public bool Accepted => Invariants.Length > 0 && Invariants.All(item => item.Passed);

    public ImmutableArray<string> Failures =>
        [.. Invariants.Where(item => !item.Passed).Select(item => item.Detail)];
}

/// <summary>
/// 判定 registration 是否被**目标自身**唯一确定。
///
/// 这与“source profile 是否精确匹配”是两件事：拿 2023.2 的布局当先验去读 v39 目标，
/// 先验只配 Candidate；但若读出来的结构同时满足下列全部不变量，那么这套地址与计数就是
/// 被目标钉死的，与先验来自哪个版本无关，可以据此升到 Fact。
///
/// 升格时必须**重写证据**：只保留目标侧不变量。若把先验那条 Candidate 证据一并 union
/// 进来，<see cref="EvidenceSet.Confidence"/> 取最小值后整条事实又会退回 Candidate——
/// 那等于承认结论依赖先验，而事实并非如此。
/// </summary>
public static class TargetRegistrationAcceptance
{
    public static TargetRegistrationAcceptanceResult Evaluate(
        GlobalMetadata metadata,
        CodeRegistration code,
        MetadataRegistration registration,
        bool pointerGraphValid,
        int typeDefinitionCount = 0,
        int imageCount = 0)
    {
        ArgumentNullException.ThrowIfNull(metadata);
        ArgumentNullException.ThrowIfNull(code);
        ArgumentNullException.ThrowIfNull(registration);

        var images = FirstPositive(TableCount(metadata, "images"), imageCount);
        var typeDefinitions = FirstPositive(
            TableCount(metadata, "typeDefinitions"),
            typeDefinitionCount);
        var invariants = ImmutableArray.CreateBuilder<TargetRegistrationInvariant>();
        invariants.Add(new TargetRegistrationInvariant(
            "pointer-graph",
            pointerGraphValid,
            "registration 指针图逐表落在已映射段内"));
        invariants.Add(ModulesMatchImages(code.CodeGenModules?.Count, images));
        invariants.Add(Match(
            "field-offsets-match-type-definitions",
            registration.FieldOffsets?.Count,
            typeDefinitions,
            "fieldOffsets 表长等于 typeDefinitions 数量"));
        invariants.Add(Match(
            "type-definition-sizes-match-type-definitions",
            registration.TypeDefinitionSizes?.Count,
            typeDefinitions,
            "typeDefinitionSizes 表长等于 typeDefinitions 数量"));
        invariants.Add(NonEmpty("types-present", registration.Types?.Count, "types"));
        var metaMethodSpecs = Math.Max(0, TableCount(metadata, "methodSpecs"))
            + Math.Max(0, TableCount(metadata, "methodSpecsOnGenericType"))
            + Math.Max(0, TableCount(metadata, "genericMethodSpecsOnType"));
        var methodSpecCount = registration.MethodSpecs?.Count
            ?? (metaMethodSpecs > 0 ? (ulong?)metaMethodSpecs : null);
        invariants.Add(NonEmpty(
            "method-specs-present",
            methodSpecCount,
            "methodSpecs"));
        return new TargetRegistrationAcceptanceResult(invariants.ToImmutable());
    }

    /// <summary>
    /// 通过验收就用纯目标侧证据重建事实；否则原样返回（先验痕迹与 Candidate 置信度保留）。
    /// </summary>
    public static ProvenFact<T> Promote<T>(
        ProvenFact<T> fact,
        TargetRegistrationAcceptanceResult acceptance,
        string priorDescription)
    {
        ArgumentNullException.ThrowIfNull(fact);
        ArgumentNullException.ThrowIfNull(acceptance);
        if (!acceptance.Accepted || fact.CanRewrite)
        {
            return fact;
        }

        var evidence = new EvidenceSet(
            acceptance.Invariants
                .Select(item => new EvidenceRef(
                    EvidenceSourceKind.Derived,
                    EvidenceConfidence.Fact,
                    $"registration.target-invariant.{item.Id}",
                    item.Detail))
                .Append(new EvidenceRef(
                    EvidenceSourceKind.Derived,
                    EvidenceConfidence.Fact,
                    "registration.target-invariant.unique",
                    $"{acceptance.Passed}/{acceptance.Checked} 条目标不变量全部成立，"
                    + $"registration 由目标唯一确定；先验（{priorDescription}）只用于定位候选")));
        return new ProvenFact<T>(fact.Value, EvidenceConfidence.Fact, evidence);
    }

    private static TargetRegistrationInvariant ModulesMatchImages(ulong? actual, int images)
    {
        if (images <= 0)
        {
            return new TargetRegistrationInvariant(
                "codegen-modules-present",
                actual is >= 5,
                $"CodeGenModule 表非空（两字段目录给不出 images 计数）：{actual?.ToString() ?? "缺失"}");
        }

        var passed = actual == (ulong)images || actual == (ulong)(images + 1);
        return new TargetRegistrationInvariant(
            "codegen-modules-match-images",
            passed,
            actual is null
                ? "CodeGenModule 数量等于 images 或 images+1（__Generated）：registration 缺少该表"
                : $"CodeGenModule 数量等于 images 或 images+1（__Generated）：{actual} vs {images}");
    }

    private static int FirstPositive(int left, int right) =>
        left > 0 ? left : right;

    private static TargetRegistrationInvariant Match(
        string id,
        ulong? actual,
        int expected,
        string description) =>
        new(
            id,
            expected > 0 && actual == (ulong)expected,
            actual is null
                ? $"{description}：registration 缺少该表"
                : $"{description}：{actual} vs {expected}");

    private static TargetRegistrationInvariant NonEmpty(
        string id,
        ulong? actual,
        string table) =>
        new(
            id,
            actual is > 0,
            $"{table} 表非空：{actual?.ToString() ?? "缺失"}");

    /// <summary>
    /// metadata 目录里的表元素个数。三字段目录（v39）直接给出计数，并用
    /// <c>size % count == 0</c> 复核它确实是定宽表的计数。
    /// </summary>
    private static int TableCount(GlobalMetadata metadata, string name)
    {
        if (!metadata.TryGetTable(name, out var table)
            || table is null
            || table.Size <= 0
            || table.ExtraFields.IsDefaultOrEmpty
            || table.ExtraFields[0] <= 0
            || table.Size % table.ExtraFields[0] != 0)
        {
            return 0;
        }

        return table.ExtraFields[0];
    }
}
