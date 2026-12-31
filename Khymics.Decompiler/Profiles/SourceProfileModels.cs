using System.Text.Json.Serialization;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Profiles;

public static class SourceProfileSchemas
{
    public const string Bundle = "il2cpp-source-profile/1";
    public const string Scan = "il2cpp-source-profile-scan/1";
    public const string ProbeCommand = "il2cpp-clang-probe-command/1";
}

public sealed record SourceProfileBundle(
    string Schema,
    string UnityVersion,
    int MetadataVersion,
    string SourceHash,
    LayoutProfile Layout,
    MetadataProfile Metadata,
    RegistrationProfile Registration,
    HelperProfile Helper,
    AdjacentChangeProfile Changes,
    string ContentHash)
{
    public Dictionary<string, ClangTypeLayout> CompiledLayouts { get; init; } =
        new(StringComparer.Ordinal);

    [JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)]
    public TargetDataModel? DataModel { get; init; }

    [JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)]
    public int? Int64AlignmentBytes { get; init; }

    [JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)]
    public int? DoubleAlignmentBytes { get; init; }
}

public sealed record LayoutProfile(
    List<string> HeaderPaths,
    List<CppStructProfile> Structs);

public sealed record MetadataProfile(
    string VersionSourcePath,
    string HeaderName,
    string HeaderPath,
    List<CppFieldProfile> HeaderFields,
    List<MetadataSectionProfile> Sections);

public sealed record MetadataSectionProfile(
    string Name,
    string OffsetField,
    string LengthField,
    string LengthKind);

public sealed record RegistrationProfile(
    List<string> HeaderPaths,
    List<CppStructProfile> Structs);

public sealed record HelperProfile(
    string CodegenEpoch,
    List<string> HeaderPaths,
    List<CodegenHelperProfile> Helpers,
    List<VmImplementationProfile> VmImplementations);

public sealed record CppStructProfile(
    string Name,
    string SourcePath,
    List<CppFieldProfile> Fields)
{
    /// <summary>C++ 单继承基类（如 <c>Il2CppArray : public Il2CppObject</c>），供布局器继承基类偏移与字段。</summary>
    [JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)]
    public string? BaseType { get; init; }
}

public sealed record CppFieldProfile(
    int Ordinal,
    string Name,
    string Type,
    string Declaration,
    string? ArrayExtent,
    int? BitWidth)
{
    /// <summary>
    /// 同一匿名 union 里的成员共用这一组号，可移植布局按重叠存储排。
    /// Clang 探针按名字逐个 <c>offsetof</c>，不依赖这个字段。
    /// </summary>
    [JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)]
    public int? UnionGroup { get; init; }

    /// <summary>
    /// 具名的匿名类型成员（<c>union { ... } data;</c>）。外层只看到一个字段，
    /// 大小按 union 取成员最大、按 struct 顺序累加。
    /// </summary>
    [JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)]
    public List<CppFieldProfile>? NestedFields { get; init; }
}

public sealed record CodegenHelperProfile(
    string Name,
    string Kind,
    string Declaration,
    string SourcePath,
    bool IsInline,
    bool IsNoReturn,
    bool HasBody,
    List<string> ImplementationPaths,
    List<string> Effects);

public sealed record VmImplementationProfile(
    string Name,
    string SourcePath,
    List<string> Effects);

public sealed record AdjacentChangeProfile(
    string? PreviousUnityVersion,
    string? NextUnityVersion,
    List<ProfileFeatureChange> Introduced,
    List<ProfileFeatureChange> Removed);

public sealed record ProfileFeatureChange(
    string Layer,
    string Feature,
    VersionRange Interval);

public sealed record VersionRange(
    string? AfterExclusive,
    string AtOrBefore);

public sealed record SourceProfileScanResult(
    string Schema,
    List<SourceProfileBundle> Profiles);
