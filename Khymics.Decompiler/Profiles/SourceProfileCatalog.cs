using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Profiles;

/// <summary>
/// 自动发现并按目标二进制不变量挑选最佳 Unity 2020–6000 源码画像（<c>*.profile.json</c>）：
/// 无需人工指定 profile 路径，按 metadata 版本精确度、类初始化偏移指纹（<see cref="ProfileFingerprint"/>）、
/// 与 <see cref="RegistrationDiscovery"/> + <see cref="TargetRegistrationAcceptance"/> 指针图验收自动闭环选出唯一吻合画像。
/// </summary>
public static class SourceProfileCatalog
{
    public sealed record Selection(
        SourceProfileBundle Profile,
        string Path,
        bool ExactMetadataVersion,
        bool Accepted,
        string Summary);

    /// <summary>
    /// 按优先级定位默认画像目录：
    /// <list type="number">
    /// <item>显式目录参数或环境变量 <c>IL2CPP_PROFILE_DIR</c>；</item>
    /// <item>可执行程序同级 <c>profiles/</c> 目录；</item>
    /// <item>从当前工作目录与程序目录向上遍历查找 <c>artifacts/profiles/</c>。</item>
    /// </list>
    /// </summary>
    public static string? FindDefaultProfileDirectory(string? explicitDirectory = null)
    {
        if (!string.IsNullOrWhiteSpace(explicitDirectory) && Directory.Exists(explicitDirectory))
        {
            return Path.GetFullPath(explicitDirectory);
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_PROFILE_DIR") is { Length: > 0 } envDir
            && Directory.Exists(envDir))
        {
            return Path.GetFullPath(envDir);
        }

        var besideBin = Path.Combine(AppContext.BaseDirectory, "profiles");
        if (HasProfiles(besideBin))
        {
            return Path.GetFullPath(besideBin);
        }

        foreach (var start in new[] { Environment.CurrentDirectory, AppContext.BaseDirectory })
        {
            if (string.IsNullOrWhiteSpace(start))
            {
                continue;
            }

            var current = new DirectoryInfo(Path.GetFullPath(start));
            for (var depth = 0; depth < 8 && current is not null; depth++, current = current.Parent)
            {
                var artifactsProfiles = Path.Combine(current.FullName, "artifacts", "profiles");
                if (HasProfiles(artifactsProfiles))
                {
                    return artifactsProfiles;
                }

                var directProfiles = Path.Combine(current.FullName, "profiles");
                if (HasProfiles(directProfiles))
                {
                    return directProfiles;
                }
            }
        }

        return null;
    }

    /// <summary>加载并校验目录内所有有效的 <c>*.profile.json</c>。</summary>
    public static IReadOnlyList<(SourceProfileBundle Profile, string Path)> LoadAll(string directory)
    {
        if (string.IsNullOrWhiteSpace(directory) || !Directory.Exists(directory))
        {
            return [];
        }

        var loaded = new List<(SourceProfileBundle Profile, string Path)>();
        foreach (var path in Directory.EnumerateFiles(directory, "*.profile.json", SearchOption.TopDirectoryOnly)
                     .Order(StringComparer.Ordinal))
        {
            try
            {
                var bundle = SourceProfileJson.Deserialize<SourceProfileBundle>(File.ReadAllText(path));
                if (!string.Equals(bundle.Schema, SourceProfileSchemas.Bundle, StringComparison.Ordinal)
                    || !string.Equals(
                        SourceProfileJson.WithContentHash(bundle).ContentHash,
                        bundle.ContentHash,
                        StringComparison.OrdinalIgnoreCase))
                {
                    continue;
                }

                loaded.Add((bundle, Path.GetFullPath(path)));
            }
            catch (Exception exception) when (exception is IOException or InvalidDataException or System.Text.Json.JsonException)
            {
                // 跳过损坏或非 bundle 文件。
            }
        }

        return loaded;
    }

    /// <summary>
    /// 在画像目录中为目标二进制 + <c>global-metadata.dat</c> 自动挑选并通过 registration 验收的最佳画像。
    /// </summary>
    public static Selection? SelectBest(
        IBinaryImage image,
        GlobalMetadata metadata,
        int typeCount,
        int imageCount,
        IEnumerable<ulong>? methodStarts = null,
        string? profileDirectory = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(metadata);

        var dir = FindDefaultProfileDirectory(profileDirectory);
        if (dir is null)
        {
            return null;
        }

        var candidates = LoadAll(dir);
        if (candidates.Count == 0)
        {
            return null;
        }

        var abiSpec = TargetAbiSpec.From(image.Format, image.Architecture, image.IsLittleEndian);
        long? observedCctor = null;
        long? observedIfaceCount = null;
        long? observedDepth = null;
        bool? observedRgctxUsesDataPointer = null;
        if (methodStarts is not null)
        {
            var starts = methodStarts.Where(addr => addr != 0).Distinct().Order().ToArray();
            if (starts.Length > 0)
            {
                observedCctor = ProfileFingerprint.ObservedClassInitOffset(image, starts);
                observedIfaceCount = ProfileFingerprint.ObservedInterfaceOffsetsCount(image, starts);
                observedDepth = ProfileFingerprint.ObservedTypeHierarchyDepth(image, starts);
            }
        }

        // 排序策略：
        // 1. metadata 版本精确匹配优先；
        // 2. 正式稳定版（f/p/三段版本）优先于 alpha/beta 预览版；
        // 3. 若已观察到 Il2CppClass 偏移指纹（cctor / interface_offsets_count / typeHierarchyDepth），全部吻合优先；
        // 4. 按 metadata 版本距离由近及远，平局时优先同一编辑器发布线上的最近补丁。
        var editorVersion = ProfileFingerprint.ObservedEditorVersion(image);
        var editorFamily = UnityVersionComparer.Family(editorVersion);
        var ranked = candidates
            .OrderByDescending(item => item.Profile.MetadataVersion == metadata.Version)
            .ThenByDescending(item => UnityVersionComparer.IsStableRelease(item.Profile.UnityVersion))
            .ThenByDescending(item => (observedCctor is not null || observedIfaceCount is not null || observedDepth is not null)
                && ProfileFingerprint.MatchesObservedLayout(
                    Il2CppRuntimeLayout.FromProfile(
                        PortableRegistrationLayout.Attach(item.Profile, abiSpec),
                        image.PointerSize,
                        abiSpec.Abi),
                    observedCctor,
                    observedIfaceCount,
                    observedDepth))
            .ThenBy(item => Math.Abs(item.Profile.MetadataVersion - metadata.Version))
            .ThenBy(item => editorFamily is not null && UnityVersionComparer.Family(item.Profile.UnityVersion) == editorFamily
                ? UnityVersionComparer.Distance(editorVersion, item.Profile.UnityVersion)
                : long.MaxValue)
            .ThenByDescending(item => item.Profile.UnityVersion, UnityVersionComparer.Instance)
            .ToList();

        Selection? acceptedLayoutMatch = null;
        Selection? acceptedMismatch = null;
        Selection? fallbackValid = null;
        var sampledModuleFallback = false;
        foreach (var (rawProfile, path) in ranked)
        {
            var attached = PortableRegistrationLayout.Attach(rawProfile, abiSpec);
            var exact = attached.MetadataVersion == metadata.Version;
            var confidence = exact ? EvidenceConfidence.Fact : EvidenceConfidence.Candidate;
            try
            {
                var reader = new RegistrationReader(image, attached, confidence, abiSpec.DataModel);
                var discovered = RegistrationDiscovery.Discover(image, attached, typeCount, confidence);
                if (!reader.ValidatePointerGraph(discovered.Code.Value, discovered.Metadata.Value, out _))
                {
                    continue;
                }

                // 无 script.json 时，首次通过指针图验证即可从 CodeGenModule 采样方法入口与 RGCTX 形态，
                // 立即量出目标真实的 Il2CppClass 偏移指纹（cctor / interface_offsets_count / typeHierarchyDepth）
                // 与 RGCTX 形态（2020.3 8B 内联 vs 2021.1+ 指针），避免错选同 metadata 版本的相邻大版本。
                if (discovered.Code.Value.CodeGenModules is { Count: > 0 } modules)
                {
                    if (!sampledModuleFallback
                        && (observedCctor is null || observedIfaceCount is null || observedDepth is null))
                    {
                        var sampled = SampleMethodPointers(image, reader, modules, 2000);
                        if (sampled.Count > 0)
                        {
                            sampledModuleFallback = true;
                            observedCctor ??= ProfileFingerprint.ObservedClassInitOffset(image, sampled);
                            observedIfaceCount ??= ProfileFingerprint.ObservedInterfaceOffsetsCount(image, sampled);
                            observedDepth ??= ProfileFingerprint.ObservedTypeHierarchyDepth(image, sampled);
                        }
                    }

                    observedRgctxUsesDataPointer ??= ProfileFingerprint.ObservedRgctxUsesDataPointer(image, reader, modules);
                }

                var acceptance = TargetRegistrationAcceptance.Evaluate(
                    metadata,
                    discovered.Code.Value,
                    discovered.Metadata.Value,
                    pointerGraphValid: true,
                    typeCount,
                    imageCount);
                var layoutMatches = ProfileFingerprint.MatchesObservedLayout(
                    Il2CppRuntimeLayout.FromProfile(attached, image.PointerSize, abiSpec.Abi),
                    observedCctor,
                    observedIfaceCount,
                    observedDepth,
                    ProfileFingerprint.ProfileRgctxUsesDataPointer(attached),
                    observedRgctxUsesDataPointer);
                var codeLayoutNativeMatch = discovered.Code.Value.GenericMethodPointers is { Count: > 0 }
                    && !discovered.Code.Evidence.Items.Any(item =>
                        item.RuleId is "registration.discovery.codegen-modules" or "registration.discovery.codegen-modules-recovered");
                var summary = $"自动选择画像 {attached.UnityVersion}（md{attached.MetadataVersion}，目标 md{metadata.Version}，"
                    + $"acceptance={(acceptance.Accepted ? $"pass({acceptance.Passed}/{acceptance.Checked})" : $"partial({acceptance.Passed}/{acceptance.Checked})")}"
                    + (editorVersion is not null ? $"，editor={editorVersion}" : string.Empty)
                    + (observedCctor is { } obs ? $"，cctor=0x{obs:X}" : string.Empty)
                    + (observedIfaceCount is { } obsIc ? $"，ifaceCnt={obsIc}" : string.Empty)
                    + (observedDepth is { } obsTd ? $"，depth={obsTd}" : string.Empty)
                    + (observedRgctxUsesDataPointer is { } obsRgctx ? $"，rgctxPtr={obsRgctx}" : string.Empty)
                    + "）";
                var selection = new Selection(rawProfile, path, exact, acceptance.Accepted, summary);
                if (acceptance.Accepted && layoutMatches && codeLayoutNativeMatch)
                {
                    return selection;
                }

                if (acceptance.Accepted && layoutMatches)
                {
                    acceptedLayoutMatch ??= selection;
                }
                else if (acceptance.Accepted)
                {
                    acceptedMismatch ??= selection;
                }
                else
                {
                    fallbackValid ??= selection;
                }
            }
            catch (Exception exception) when (exception is InvalidDataException or ArgumentException or IndexOutOfRangeException or OverflowException)
            {
                // 当前候选布局不匹配目标二进制，继续尝试下一候选。
            }
        }

        if (acceptedLayoutMatch is not null)
        {
            return acceptedLayoutMatch;
        }

        if (acceptedMismatch is not null)
        {
            return acceptedMismatch;
        }

        if (fallbackValid is not null)
        {
            return fallbackValid;
        }

        // 若目标缺乏可自动发现的 registration（例如极端裁剪样本），回退到 metadata 版本最接近的画像以便绑定 dynsym helper。
        var nearest = ranked[0];
        return new Selection(
            nearest.Profile,
            nearest.Path,
            nearest.Profile.MetadataVersion == metadata.Version,
            Accepted: false,
            $"按 metadata 版本回退选择画像 {nearest.Profile.UnityVersion}（md{nearest.Profile.MetadataVersion}，目标 md{metadata.Version}）");
    }

    private static List<ulong> SampleMethodPointers(
        IBinaryImage image,
        RegistrationReader reader,
        RegistrationTable modules,
        int limit)
    {
        var result = new List<ulong>(Math.Min(limit, 256));
        var seen = new HashSet<ulong>();
        var moduleCount = (int)Math.Min(modules.Count, 128UL);
        for (var m = 0; m < moduleCount && result.Count < limit; m++)
        {
            try
            {
                var modAddr = image.ReadRelocatedPointer(checked(modules.Address + (ulong)m * (ulong)image.PointerSize));
                if (modAddr == 0)
                {
                    continue;
                }

                var module = reader.ReadCodeGenModule(modAddr).Value;
                var ptrCount = (int)Math.Min(module.MethodPointers.Count, (ulong)(limit - result.Count));
                for (var i = 0; i < ptrCount && result.Count < limit; i++)
                {
                    var ptr = image.ReadRelocatedPointer(checked(module.MethodPointers.Address + (ulong)i * (ulong)image.PointerSize));
                    if (ptr != 0 && seen.Add(ptr))
                    {
                        result.Add(ptr);
                    }
                }
            }
            catch (Exception exception) when (exception is InvalidDataException or OverflowException or ArgumentOutOfRangeException)
            {
                // 跳过损坏或越界的模块槽。
            }
        }

        return result;
    }

    private static bool HasProfiles(string directory) =>
        Directory.Exists(directory)
        && Directory.EnumerateFiles(directory, "*.profile.json", SearchOption.TopDirectoryOnly).Any();
}
