using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Profiles;

public sealed record ProfileAcceptanceInput(
    string TargetUnityVersion,
    int TargetMetadataVersion,
    TargetAbi Abi,
    bool RegistrationPointerGraphValid,
    bool KnownTypeChainValid,
    IReadOnlyDictionary<string, ulong>? ObservedOffsets = null);

public sealed record ProfileAcceptanceCheck(
    string Id,
    bool Passed,
    bool RequiredForFact,
    string Message);

public sealed record ProfileAcceptanceResult(
    EvidenceConfidence Confidence,
    IReadOnlyList<ProfileAcceptanceCheck> Checks)
{
    public bool AcceptedAsFact => Confidence == EvidenceConfidence.Fact;
}

public static class ProfileAcceptance
{
    public static ProfileAcceptanceResult Evaluate(
        SourceProfileBundle profile,
        ProfileAcceptanceInput input)
    {
        ArgumentNullException.ThrowIfNull(profile);
        ArgumentNullException.ThrowIfNull(input);
        var checks = new List<ProfileAcceptanceCheck>();

        Add(
            "metadata-version",
            profile.MetadataVersion == input.TargetMetadataVersion,
            true,
            $"profile metadata {profile.MetadataVersion}，目标 {input.TargetMetadataVersion}");
        Add(
            "unity-version",
            string.Equals(
                profile.UnityVersion,
                input.TargetUnityVersion,
                StringComparison.Ordinal),
            true,
            $"profile Unity {profile.UnityVersion}，目标 {input.TargetUnityVersion}");
        Add(
            "registration-graph",
            input.RegistrationPointerGraphValid,
            true,
            "CodeRegistration/MetadataRegistration 计数与指针图");
        Add(
            "known-type-chain",
            input.KnownTypeChainValid,
            true,
            "已知类型、名称和方法表指针链");

        var effectiveProfile = profile;
        var targetSpec = input.Abi.ToSpec();
        if (!PortableRegistrationLayout.MatchesAbi(profile, targetSpec)
            && ((profile.Layout?.Structs.Count ?? 0) > 0 || (profile.Registration?.Structs.Count ?? 0) > 0))
        {
            effectiveProfile = PortableRegistrationLayout.Attach(profile, targetSpec);
        }

        ValidateObjectLayout(effectiveProfile, input.Abi, Add);
        ValidateObservedOffsets(effectiveProfile, input.ObservedOffsets, Add);

        var requiredFailed = checks.Any(check => check.RequiredForFact && !check.Passed);
        var confidence = requiredFailed
            ? EvidenceConfidence.Candidate
            : EvidenceConfidence.Fact;
        return new ProfileAcceptanceResult(confidence, checks);

        void Add(string id, bool passed, bool required, string message) =>
            checks.Add(new ProfileAcceptanceCheck(id, passed, required, message));
    }

    private static void ValidateObjectLayout(
        SourceProfileBundle profile,
        TargetAbi abi,
        Action<string, bool, bool, string> add)
    {
        if (CompiledLayoutLookup.Find(profile.CompiledLayouts, "Il2CppObject") is not { } layout)
        {
            add(
                "object-layout",
                false,
                true,
                "profile 尚未导入 Clang 实测 Il2CppObject 布局");
            return;
        }

        var expectedSize = checked((ulong)(abi.PointerSize * 2));
        var valid = layout.Size >= expectedSize
            && CompiledLayoutLookup.TryOffset(layout, "monitor", out var monitor)
            && monitor == checked((ulong)abi.PointerSize)
            && (CompiledLayoutLookup.TryOffset(layout, "klass", out var klass) && klass == 0
                || CompiledLayoutLookup.TryOffset(layout, "vtable", out var vtable)
                    && vtable == 0);
        add(
            "object-layout",
            valid,
            true,
            $"Il2CppObject size={layout.Size}，目标指针宽度={abi.PointerSize}");
    }

    private static void ValidateObservedOffsets(
        SourceProfileBundle profile,
        IReadOnlyDictionary<string, ulong>? observed,
        Action<string, bool, bool, string> add)
    {
        if (observed is null || observed.Count == 0)
        {
            add(
                "observed-offsets",
                false,
                true,
                "目标 binary 未提供布局偏移交叉验证");
            return;
        }

        foreach (var (key, expected) in observed.OrderBy(item => item.Key, StringComparer.Ordinal))
        {
            var separator = key.IndexOf('.');
            var valid = separator > 0
                && CompiledLayoutLookup.TryOffset(
                    CompiledLayoutLookup.Find(profile.CompiledLayouts, key[..separator]),
                    key[(separator + 1)..],
                    out var actual)
                && actual == expected;
            add(
                $"offset:{key}",
                valid,
                true,
                $"{key} 目标偏移 0x{expected:X}");
        }
    }
}
