using System.Text;
using System.Text.RegularExpressions;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Profiles;

public interface IArchitectureProfileObserver
{
    long? ObservedClassInitOffset(IBinaryImage image, IEnumerable<ulong> methodStarts);

    long? ObservedInterfaceOffsetsCount(IBinaryImage image, IEnumerable<ulong> methodStarts);

    long? ObservedTypeHierarchyDepth(IBinaryImage image, IEnumerable<ulong> methodStarts);
}

public sealed class UnsupportedArchitectureProfileObserver : IArchitectureProfileObserver
{
    public static UnsupportedArchitectureProfileObserver Instance { get; } = new();

    public long? ObservedClassInitOffset(IBinaryImage image, IEnumerable<ulong> methodStarts) => null;

    public long? ObservedInterfaceOffsetsCount(IBinaryImage image, IEnumerable<ulong> methodStarts) => null;

    public long? ObservedTypeHierarchyDepth(IBinaryImage image, IEnumerable<ulong> methodStarts) => null;
}

public sealed class AArch64ProfileObserver : IArchitectureProfileObserver
{
    private const int SampleMethods = 4000;
    private const int WordsPerMethod = 96;
    private const int MinimumVotes = 3;

    public static AArch64ProfileObserver Instance { get; } = new();

    public long? ObservedClassInitOffset(IBinaryImage image, IEnumerable<ulong> methodStarts)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(methodStarts);
        if (image.Architecture != BinaryArchitecture.AArch64)
        {
            return null;
        }

        if (!image.TryFindSymbol("il2cpp_runtime_class_init", out var api)
            || api is null
            || api.VirtualAddress == 0
            || !TryFollowUnconditionalBranch(image, api.VirtualAddress, out var implementation))
        {
            return null;
        }

        var classInit = new Dictionary<ulong, bool>();
        bool IsClassInit(ulong target)
        {
            if (!classInit.TryGetValue(target, out var known))
            {
                known = target == implementation
                    || TryFollowUnconditionalBranch(image, target, out var next) && next == implementation;
                classInit[target] = known;
            }

            return known;
        }

        var votes = new Dictionary<long, int>();
        foreach (var start in methodStarts.Take(SampleMethods))
        {
            var words = new uint[WordsPerMethod];
            var count = 0;
            for (; count < WordsPerMethod && image.TryReadUInt32(start + (ulong)count * 4, out var word); count++)
            {
                words[count] = word;
            }

            for (var index = 0; index + 2 < count; index++)
            {
                // 同时支持 LDR Wt, [Xn, #imm12*4]（v29+/Unity 2021.2+ uint32 及 2020.1–2021.1 cctor_finished@224 uint32）
                // 与 LDRB Wt, [Xn, #imm12]（排除 Unity 2020.1–2021.1 紧邻其前的 1 字节位域 has_cctor@303/307 抢走 cctor_finished 票数）。
                var load = words[index];
                long field;
                if ((load & 0xFFC00000u) == 0xB9400000u)
                {
                    field = (long)((load >> 10) & 0xFFFu) * 4;
                }
                else if ((load & 0xFFC00000u) == 0x39400000u)
                {
                    field = (long)((load >> 10) & 0xFFFu);
                    if (field >= 280)
                    {
                        continue;
                    }
                }
                else
                {
                    continue;
                }

                var register = load & 31u;
                var testIndex = -1;
                for (var probe = index + 1; probe < Math.Min(count, index + 4); probe++)
                {
                    var test = words[probe];
                    // cbz/cbnz wT (0x34/0x35) 或 tbz/tbnz wT/xT, #bit (0x36/0x37)
                    var isCbz = (test & 0x7F000000u) is (0x34000000u or 0x35000000u) && (test & 0x80000000u) == 0;
                    var isTbz = (test & 0x7F000000u) is (0x36000000u or 0x37000000u);
                    if ((isCbz || isTbz) && (test & 31u) == register)
                    {
                        testIndex = probe;
                        break;
                    }
                }

                if (testIndex < 0)
                {
                    continue;
                }

                for (var call = testIndex + 1; call < Math.Min(count, testIndex + 5); call++)
                {
                    var word = words[call];
                    if ((word & 0xFC000000u) != 0x94000000u)
                    {
                        continue;
                    }

                    var at = start + (ulong)call * 4;
                    var offset = (long)((ulong)(word & 0x3FFFFFFu) << 38) >> 36;
                    if (IsClassInit(unchecked(at + (ulong)offset)))
                    {
                        votes[field] = votes.GetValueOrDefault(field) + 1;
                    }

                    break;
                }
            }
        }

        return votes.Count > 0 && votes.MaxBy(pair => pair.Value) is { Value: >= MinimumVotes } best ? best.Key : null;
    }

    public long? ObservedInterfaceOffsetsCount(IBinaryImage image, IEnumerable<ulong> methodStarts)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(methodStarts);
        if (image.Architecture != BinaryArchitecture.AArch64)
        {
            return null;
        }

        var votes = new Dictionary<long, int>();
        foreach (var start in methodStarts.Take(SampleMethods))
        {
            var words = new uint[WordsPerMethod];
            var count = 0;
            for (; count < WordsPerMethod && image.TryReadUInt32(start + (ulong)count * 4, out var word); count++)
            {
                words[count] = word;
            }

            for (var index = 0; index < count; index++)
            {
                var load = words[index];
                // LDRH Wt, [Xn, #imm12*2]
                if ((load & 0xFFC00000u) != 0x79400000u)
                {
                    continue;
                }

                var field = (long)((load >> 10) & 0xFFFu) * 2;
                if (field is < 260 or > 340)
                {
                    continue;
                }

                var baseReg = (load >> 5) & 31u;
                if (baseReg == 31u)
                {
                    continue;
                }

                var lo = Math.Max(0, index - 4);
                var hi = Math.Min(count, index + 9);
                var paired = false;
                for (var probe = lo; probe < hi; probe++)
                {
                    if (probe == index)
                    {
                        continue;
                    }

                    var other = words[probe];
                    // LDR Xt, [Xn, #imm12*8] reading klass->interfaceOffsets (152..224) from the SAME base register xK
                    if ((other & 0xFFC00000u) == 0xF9400000u
                        && ((other >> 5) & 31u) == baseReg)
                    {
                        var ptrOff = (long)((other >> 10) & 0xFFFu) * 8;
                        if (ptrOff is >= 152 and <= 224)
                        {
                            paired = true;
                            break;
                        }
                    }
                }

                if (paired)
                {
                    votes[field] = votes.GetValueOrDefault(field) + 1;
                }
            }
        }

        return votes.Count > 0 && votes.MaxBy(pair => pair.Value) is { Value: >= MinimumVotes } best ? best.Key : null;
    }

    public long? ObservedTypeHierarchyDepth(IBinaryImage image, IEnumerable<ulong> methodStarts)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(methodStarts);
        if (image.Architecture != BinaryArchitecture.AArch64)
        {
            return null;
        }

        var votes = new Dictionary<long, int>();
        foreach (var start in methodStarts.Take(SampleMethods))
        {
            var words = new uint[WordsPerMethod];
            var count = 0;
            for (; count < WordsPerMethod && image.TryReadUInt32(start + (ulong)count * 4, out var word); count++)
            {
                words[count] = word;
            }

            for (var index = 0; index + 2 < count; index++)
            {
                var first = words[index];
                // LDRB Wt, [Xn, #imm12]
                if ((first & 0xFFC00000u) != 0x39400000u)
                {
                    continue;
                }

                var field = (long)((first >> 10) & 0xFFFu);
                if (field is < 260 or > 340)
                {
                    continue;
                }

                var rn1 = (first >> 5) & 31u;
                var rt1 = first & 31u;
                if (rn1 == 31u)
                {
                    continue;
                }

                var hi = Math.Min(count, index + 7);
                for (var probe = index + 1; probe < hi; probe++)
                {
                    var second = words[probe];
                    if ((second & 0xFFC00000u) != 0x39400000u)
                    {
                        continue;
                    }

                    var field2 = (long)((second >> 10) & 0xFFFu);
                    var rn2 = (second >> 5) & 31u;
                    var rt2 = second & 31u;
                    if (field2 != field || rn2 == 31u || rn2 == rn1 || rt2 == rt1)
                    {
                        continue;
                    }

                    // 紧跟 cmp wA, wB (subs wzr, wA, wB)
                    var cmpHi = Math.Min(count, probe + 5);
                    for (var c = probe + 1; c < cmpHi; c++)
                    {
                        var cmp = words[c];
                        if ((cmp & 0x7F20001Fu) == 0x6B00001Fu)
                        {
                            var crn = (cmp >> 5) & 31u;
                            var crm = (cmp >> 16) & 31u;
                            if ((crn == rt1 && crm == rt2) || (crn == rt2 && crm == rt1))
                            {
                                votes[field] = votes.GetValueOrDefault(field) + 1;
                                break;
                            }
                        }
                    }

                    break;
                }
            }
        }

        return votes.Count > 0 && votes.MaxBy(pair => pair.Value) is { Value: >= MinimumVotes } best ? best.Key : null;
    }

    internal static bool TryFollowUnconditionalBranch(
        IBinaryImage image,
        ulong address,
        out ulong target)
    {
        target = 0;
        if (image.Architecture != BinaryArchitecture.AArch64)
        {
            return false;
        }

        var cursor = address;
        uint instruction = 0;
        for (var skip = 0; skip < 3; skip++)
        {
            if (!image.TryReadUInt32(cursor, out instruction))
            {
                return false;
            }

            if (instruction == 0xD503201Fu                     // nop
                || (instruction & 0xFFFFFF3Fu) == 0xD503241Fu  // bti / bti c / bti j / bti jc
                || instruction == 0xD503233Fu                  // paciasp
                || instruction == 0xD503237Fu)                 // pacibsp
            {
                cursor = unchecked(cursor + 4);
                continue;
            }

            break;
        }

        if (instruction >> 26 != 0b000101)
        {
            return false;
        }

        var imm26 = (int)(instruction & 0x3FFFFFF);
        if ((imm26 & (1 << 25)) != 0)
        {
            imm26 |= unchecked((int)0xFC000000);
        }

        var destination = unchecked(cursor + (ulong)((long)imm26 * 4));
        if (!image.IsExecutableVirtualAddress(destination))
        {
            return false;
        }

        target = destination;
        return true;
    }
}

/// <summary>
/// 画像对不对，问目标自己。codegen 的类初始化守卫 <c>if (!klass-&gt;cctor_finished_or_no_cctor) il2cpp_codegen_runtime_class_init(klass)</c>
/// 编成 <c>ldr wT, [xK, #off]; cbz / cbnz wT; …; bl thunk</c>，thunk 是一条 <c>b Runtime::ClassInit</c>——与导出的
/// <c>il2cpp_runtime_class_init</c> 跳到同一个实现（2021–6000 都是这样）。目标里统计到的 off 就是这个字段的真实偏移。
///
/// 画像只能由使用者指定，又常按 metadata 版本去挑：Unity 6000.0 与 2022.3 都是 metadata v31，Il2CppClass 的这个字段却一个在 0xe4、
/// 一个在 0xe0（Il2CppDelegate、MulticastDelegate 的布局也不同），挑错了类初始化、委托调用的识别就整片失效。偏移对不上时，
/// 在画像同目录里找同一 metadata 版本、偏移吻合的那份改用，并记诊断；找不到就照原样用、只记诊断。
/// </summary>
public static partial class ProfileFingerprint
{
    [GeneratedRegex(@"(?:^|/)(?<version>[0-9]{4}\.[0-9]{1,3}\.[0-9]{1,3}[abfp][0-9]{1,3})(?:c[0-9]+)?/(?:Editor/Data|Unity\.app/Contents(?:/Resources/Scripting)?)/il2cpp/$",
        RegexOptions.CultureInvariant)]
    private static partial Regex EditorPath();

    // 只接受 IL2CPP 自身编译路径中的编辑器版本。路径缺失或多个版本相互矛盾时不参与排序。
    internal static string? ObservedEditorVersion(IBinaryImage image)
    {
        string? observed = null;
        foreach (var section in image.Sections)
        {
            if (section.Name is not (".rodata" or ".rdata" or "__cstring")
                || !section.IsReadable || section.IsNoBits || section.Size > int.MaxValue
                || !image.TryReadBytes(section.VirtualAddress, (int)section.Size, out var memory))
            {
                continue;
            }

            var bytes = memory.Span;
            ReadOnlySpan<byte> marker = "libil2cpp"u8;
            var cursor = 0;
            while (bytes[cursor..].IndexOf(marker) is var index and >= 0)
            {
                var start = cursor + index;
                cursor = start + marker.Length;
                if (cursor == bytes.Length || bytes[cursor] is not ((byte)'/' or (byte)'\\'))
                {
                    continue;
                }

                var prefix = bytes[Math.Max(0, start - 96)..start];
                var path = Encoding.ASCII.GetString(prefix[(prefix.LastIndexOf((byte)0) + 1)..]).Replace('\\', '/');
                var match = EditorPath().Match(path);
                if (!match.Success)
                {
                    continue;
                }

                var version = match.Groups["version"].Value;
                if (observed is not null && observed != version)
                {
                    return null;
                }

                observed = version;
            }
        }

        // 有些样本的 libil2cpp.so 被裁剪到不保留 IL2CPP 编译路径（2022.3.x 的香肠派对就是这样），
        // 自动画像会退化为只按 metadata 版本排序，选中同 md31 的 Unity 6000 画像。
        // 引擎版本在 libunity/globalgamemanagers 或外部版本提示里仍然可见，优先使用这些目标自身携带的证据。
        return observed ?? ObservedEditorVersionFromAssets(image.SourceName);
    }

    private static readonly Regex LooseVersionPattern = new(
        @"(?<![0-9])20[0-9]{2}\.[0-9]{1,3}\.[0-9]{1,3}(?:[abfp][0-9]{1,3})?(?![0-9])",
        RegexOptions.Compiled | RegexOptions.CultureInvariant);

    private static string? ObservedEditorVersionFromAssets(string? sourceName)
    {
        if (string.IsNullOrWhiteSpace(sourceName))
        {
            return null;
        }

        string? directory;
        try
        {
            directory = Path.GetDirectoryName(Path.GetFullPath(sourceName));
        }
        catch (Exception exception) when (
            exception is ArgumentException or NotSupportedException or PathTooLongException)
        {
            return null;
        }

        if (string.IsNullOrEmpty(directory) || !Directory.Exists(directory))
        {
            return null;
        }

        // 用户/工具可以放置一个最小的版本提示；对裁剪掉构建路径的 libil2cpp 尤其有用。
        foreach (var hintName in new[] { "unity-version.txt", "UnityVersion.txt", "unity_version.txt" })
        {
            var hintPath = Path.Combine(directory, hintName);
            if (!File.Exists(hintPath))
            {
                continue;
            }

            try
            {
                foreach (var line in File.ReadLines(hintPath))
                {
                    var candidate = line.Trim();
                    if (UnityVersionComparer.IsVersion(candidate))
                    {
                        return candidate;
                    }
                }
            }
            catch (IOException)
            {
                // 线索文件读取失败或不完整时继续使用其它目标侧证据。
            }
            catch (UnauthorizedAccessException)
            {
            }
        }

        // globalgamemanagers 顶部直接保存当前引擎的版本字符串，比 libunity 更干净（后者可能残留旧兼容版本）。
        var managers = Path.Combine(directory, "globalgamemanagers");
        if (File.Exists(managers))
        {
            if (ObservedVersionFromTextFile(managers, stableOnly: false) is { } fromManagers)
            {
                return fromManagers;
            }
        }

        var unity = Path.Combine(directory, "libunity.so");
        if (File.Exists(unity))
        {
            if (ObservedVersionFromTextFile(unity, stableOnly: true) is { } fromUnity)
            {
                return fromUnity;
            }
        }

        return null;
    }

    private static string? ObservedVersionFromTextFile(string path, bool stableOnly)
    {
        string text;
        try
        {
            // 这些线索都在文件前部；libil2cpp/libunity 可能很大，只读前 4 MiB 即可。
            using var stream = File.OpenRead(path);
            var length = (int)Math.Min(stream.Length, 4L * 1024 * 1024);
            var buffer = new byte[length];
            stream.ReadExactly(buffer);
            text = Encoding.ASCII.GetString(buffer);
        }
        catch (Exception exception) when (
            exception is IOException or UnauthorizedAccessException)
        {
            return null;
        }

        var versions = LooseVersionPattern.Matches(text)
            .Select(match => match.Value)
            .Where(version => UnityVersionComparer.IsVersion(version))
            .Where(version => !stableOnly || UnityVersionComparer.IsStableRelease(version))
            .GroupBy(version => version, StringComparer.Ordinal)
            .Select(group => (Version: group.Key, Count: group.Count()))
            .OrderByDescending(item => item.Count)
            .ToArray();
        if (versions.Length == 0)
        {
            return null;
        }

        if (versions.Length > 1 && versions[0].Count == versions[1].Count)
        {
            return null;
        }

        return versions[0].Version;
    }

    public static IArchitectureProfileObserver ObserverFor(BinaryArchitecture architecture) =>
        architecture == BinaryArchitecture.AArch64
            ? AArch64ProfileObserver.Instance
            : UnsupportedArchitectureProfileObserver.Instance;

    /// <summary>在这些方法入口里统计类初始化守卫读的偏移，取票数最多的；票太少或认不出 ClassInit 返回 null。</summary>
    public static long? ObservedClassInitOffset(IBinaryImage image, IEnumerable<ulong> methodStarts)
    {
        ArgumentNullException.ThrowIfNull(image);
        return ObserverFor(image.Architecture).ObservedClassInitOffset(image, methodStarts);
    }

    /// <summary>
    /// 从目标二进制的方法机器码里直接量出 <c>Il2CppClass.interface_offsets_count</c> 偏移（uint16_t，2020.1=294、2020.2–2022.1=298、2022.3–6000.4/6000.6=302、6000.5=310）：
    /// 内联接口派发恒以 <c>ldrh wN, [xK, #ifaceCnt]</c> 与同一基址的 <c>ldr xM, [xK, #interfaceOffsets]</c>（偏移 152..224）成对出现。
    /// 彻底区分同 metadata 版本且同 <c>cctor=0xE0</c> 的 Unity 2021.3/2022.1（ifaceCnt=298）与 2022.3（ifaceCnt=302）。
    /// </summary>
    public static long? ObservedInterfaceOffsetsCount(IBinaryImage image, IEnumerable<ulong> methodStarts)
    {
        ArgumentNullException.ThrowIfNull(image);
        return ObserverFor(image.Architecture).ObservedInterfaceOffsetsCount(image, methodStarts);
    }

    /// <summary>
    /// 从目标二进制的方法机器码里直接量出 <c>Il2CppClass.typeHierarchyDepth</c> 偏移（uint8_t，2020.1=296、2020.2–2022.1=300、2022.3–6000.4/6000.6=304、6000.5=312）：
    /// 内联 <c>IsInstClass</c> 恒以对两个不同 <c>Il2CppClass*</c> 在同一偏移处连读两次 <c>ldrb</c> 并紧接 <c>cmp</c> 出现。
    /// </summary>
    public static long? ObservedTypeHierarchyDepth(IBinaryImage image, IEnumerable<ulong> methodStarts)
    {
        ArgumentNullException.ThrowIfNull(image);
        return ObserverFor(image.Architecture).ObservedTypeHierarchyDepth(image, methodStarts);
    }

    /// <summary>
    /// 从画像的 <c>Il2CppRGCTXDefinition</c> 结构判断该 Unity 版本是否采用指针形态（2021.1–6000.5：<c>const void* data</c>），
    /// 还是内联形态（2020.1–2020.3：<c>Il2CppRGCTXDefinitionData data</c>）。
    /// v108 (6000.6+) RGCTX 迁入 metadata、无此结构时返回 null。
    /// </summary>
    public static bool? ProfileRgctxUsesDataPointer(SourceProfileBundle? profile)
    {
        if (profile is null || profile.MetadataVersion >= 108)
        {
            return null;
        }

        var rawStruct = profile.Registration.Structs
            .Concat(profile.Layout.Structs)
            .FirstOrDefault(item => string.Equals(item.Name, "Il2CppRGCTXDefinition", StringComparison.Ordinal));
        if (rawStruct?.Fields.FirstOrDefault(field => string.Equals(field.Name, "data", StringComparison.Ordinal))
                is { } rawDataField)
        {
            return rawDataField.Type.Contains('*', StringComparison.Ordinal);
        }

        if (CompiledLayoutLookup.Find(profile.CompiledLayouts, "Il2CppRGCTXDefinition") is { } compiled
            && compiled.Fields.TryGetValue("data", out var dataOffset))
        {
            if (compiled.Size >= 16 && dataOffset >= 8)
            {
                return true;
            }

            if (compiled.Size == 8 && dataOffset == 4)
            {
                return false;
            }
        }

        return null;
    }

    /// <summary>
    /// 直接从目标二进制的 <c>CodeGenModule.rgctxs</c> 表实测 <c>Il2CppRGCTXDefinition</c> 是指针形态（2021.1+）
    /// 还是内联形态（2020.1–2020.3），支持 64 位（16B vs 8B）与 32 位（8B 指针重定位/可读目标 vs 8B 整数下标）。
    /// </summary>
    public static bool? ObservedRgctxUsesDataPointer(
        IBinaryImage image,
        RegistrationReader reader,
        RegistrationTable codeGenModules)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(reader);

        var pointerVotes = 0;
        var inlineVotes = 0;
        var is32Bit = image.PointerSize == 4;
        var moduleCount = (int)Math.Min(codeGenModules.Count, 64UL);
        for (var m = 0; m < moduleCount && pointerVotes < 64 && inlineVotes < 64; m++)
        {
            CodeGenModule module;
            try
            {
                var modAddr = image.ReadRelocatedPointer(checked(codeGenModules.Address + (ulong)m * (ulong)image.PointerSize));
                if (modAddr == 0)
                {
                    continue;
                }

                module = reader.ReadCodeGenModule(modAddr).Value;
            }
            catch (Exception exception) when (exception is InvalidDataException or OverflowException or ArgumentOutOfRangeException)
            {
                continue;
            }

            if (module.RgctxDefinitions is not { Count: > 0 } defs)
            {
                continue;
            }

            var sample = (int)Math.Min(defs.Count, 16UL);
            for (var i = 0; i < sample; i++)
            {
                if (is32Bit)
                {
                    // 32 位下两种形态均为 8 字节 [type(4B, 1..5), data(4B)]：指针形态在 +4 存在重定位或指向可读类型/方法索引。
                    var entry32 = checked(defs.Address + (ulong)i * 8UL);
                    if (!image.TryReadUInt32(entry32, out var type32)
                        || type32 is < Il2CppRgctxDataType.Type or > Il2CppRgctxDataType.Constrained)
                    {
                        continue;
                    }

                    var dataSlot32 = checked(entry32 + 4);
                    if (image.TryGetRelocationTarget(dataSlot32, out var relTarget32)
                        && relTarget32 != 0
                        && image.TryReadUInt32(relTarget32, out var relIdx32)
                        && relIdx32 < 20_000_000u)
                    {
                        pointerVotes += 2;
                    }
                    else if (!image.TryGetRelocationTarget(dataSlot32, out _)
                             && image.TryReadUInt32(dataSlot32, out var rawVal32))
                    {
                        if (rawVal32 >= 0x1000u
                            && image.IsReadableVirtualAddress(rawVal32)
                            && image.TryReadUInt32(rawVal32, out var targetIdx32)
                            && targetIdx32 < 20_000_000u)
                        {
                            pointerVotes += 1;
                        }
                        else if (rawVal32 < 20_000_000u)
                        {
                            inlineVotes += 2;
                        }
                    }

                    continue;
                }

                // 64 位探测 16 字节指针形态：[type(4B, 1..5), pad(4B, == 0), const void* data(8B -> 可读内存)]
                var ptrEntry = checked(defs.Address + (ulong)i * 16UL);
                if (image.TryReadUInt32(ptrEntry, out var pType)
                    && pType is >= Il2CppRgctxDataType.Type and <= Il2CppRgctxDataType.Constrained
                    && image.TryReadUInt32(checked(ptrEntry + 4), out var pPad)
                    && pPad == 0)
                {
                    var dataSlot = checked(ptrEntry + 8);
                    if (image.TryGetRelocationTarget(dataSlot, out var relTarget)
                        && relTarget != 0
                        && image.TryReadUInt32(relTarget, out var relIdx)
                        && relIdx < 20_000_000u)
                    {
                        pointerVotes += 2;
                    }
                    else if (image.TryReadPointer(dataSlot, out var rawPtr)
                             && rawPtr >= 0x1000UL
                             && image.TryReadUInt32(rawPtr, out var rawIdx)
                             && rawIdx < 20_000_000u)
                    {
                        pointerVotes += 1;
                    }
                }

                // 64 位探测 8 字节内联形态：[type(4B, 1..5), dataIndex(4B)]，表内不应出现数据指针重定位。
                var inlineEntry = checked(defs.Address + (ulong)i * 8UL);
                if (!image.TryGetRelocationTarget(inlineEntry, out _)
                    && !image.TryGetRelocationTarget(checked(inlineEntry + 8), out _)
                    && image.TryReadUInt32(inlineEntry, out var iType)
                    && iType is >= Il2CppRgctxDataType.Type and <= Il2CppRgctxDataType.Constrained
                    && image.TryReadUInt32(checked(inlineEntry + 4), out var iData)
                    && iData < 20_000_000u)
                {
                    // 16B 指针形态下偶项 +4 是全 0 填充，奇项 +0 是指针而非 1..5 类型枚举；非零数据或奇数槽有效即可强确认。
                    if (iData > 0 || (i & 1) == 1)
                    {
                        inlineVotes += 2;
                    }
                }
            }
        }

        if (pointerVotes >= 2 && pointerVotes > inlineVotes * 2)
        {
            return true;
        }

        if (inlineVotes >= 2 && inlineVotes > pointerVotes * 2)
        {
            return false;
        }

        return null;
    }

    /// <summary>校验画像的 Il2CppClass 关键字段偏移与 RGCTX 形态是否全部吻合从二进制实测出的指纹。</summary>
    public static bool MatchesObservedLayout(
        Il2CppRuntimeLayout? layout,
        long? observedCctor,
        long? observedInterfaceOffsetsCount = null,
        long? observedTypeHierarchyDepth = null,
        bool? profileRgctxUsesDataPointer = null,
        bool? observedRgctxUsesDataPointer = null)
    {
        if (observedRgctxUsesDataPointer is not null
            && profileRgctxUsesDataPointer is not null
            && profileRgctxUsesDataPointer != observedRgctxUsesDataPointer)
        {
            return false;
        }

        if (layout is null)
        {
            return true;
        }

        if (observedCctor is not null && layout.ClassCctorFinished is { } expCctor && expCctor != observedCctor)
        {
            return false;
        }

        if (observedInterfaceOffsetsCount is not null
            && layout.InterfaceDispatch is { } iface
            && iface.InterfaceOffsetsCount != observedInterfaceOffsetsCount)
        {
            return false;
        }

        if (observedTypeHierarchyDepth is not null
            && layout.TypeHierarchyDepth is { } expDepth
            && expDepth != observedTypeHierarchyDepth)
        {
            return false;
        }

        return true;
    }

    /// <summary>
    /// 画像里的 cctor / Il2CppClass 偏移 / RGCTX 形态与目标观察到的不符时，在 <paramref name="profilePath"/> 所在目录里找全部吻合的最佳画像：
    /// 优先精确匹配目标 metadata 版本、正式稳定版（非 alpha/beta）、以及最新 Unity 版本。
    /// 返回应当用的画像与路径；没有更合适的就原样返回。
    /// </summary>
    public static (SourceProfileBundle Profile, string Path, string? Note) Reconcile(
        SourceProfileBundle profile,
        string profilePath,
        long? observed,
        int? targetMetadataVersion = null,
        long? observedInterfaceOffsetsCount = null,
        long? observedTypeHierarchyDepth = null,
        bool? observedRgctxUsesDataPointer = null,
        TargetAbi? targetAbi = null)
    {
        ArgumentNullException.ThrowIfNull(profile);
        ArgumentNullException.ThrowIfNull(profilePath);
        var spec = targetAbi?.ToSpec();
        var currentAttached = spec is not null
            ? PortableRegistrationLayout.Attach(profile, spec)
            : profile.CompiledLayouts is { Count: > 0 }
                ? profile
                : PortableRegistrationLayout.Attach(profile);
        var currentLayout = targetAbi is not null
            ? Il2CppRuntimeLayout.FromProfile(currentAttached, targetAbi.PointerSize, targetAbi)
            : Il2CppRuntimeLayout.FromProfile(currentAttached);
        var currentRgctxPointer = ProfileRgctxUsesDataPointer(currentAttached);
        var expected = currentLayout?.ClassCctorFinished;
        if (MatchesObservedLayout(
                currentLayout,
                observed,
                observedInterfaceOffsetsCount,
                observedTypeHierarchyDepth,
                currentRgctxPointer,
                observedRgctxUsesDataPointer))
        {
            return (profile, profilePath, null);
        }

        var note = $"画像 {profile.UnityVersion} 的运行时布局（cctor=0x{expected:X}, ifaceCnt={currentLayout?.InterfaceDispatch?.InterfaceOffsetsCount}, depth={currentLayout?.TypeHierarchyDepth}, rgctxPtr={currentRgctxPointer}）"
            + $"与目标实测（cctor={(observed is { } o ? $"0x{o:X}" : "-")}, ifaceCnt={observedInterfaceOffsetsCount}, depth={observedTypeHierarchyDepth}, rgctxPtr={observedRgctxUsesDataPointer}）不符：画像与目标的 Unity 版本不符。";
        var directory = Path.GetDirectoryName(Path.GetFullPath(profilePath));
        if (directory is null || !Directory.Exists(directory))
        {
            return (profile, profilePath, note);
        }

        var desiredMetadata = targetMetadataVersion ?? profile.MetadataVersion;
        var fullCurrent = Path.GetFullPath(profilePath);
        var matches = new List<(SourceProfileBundle Profile, string Path)>();
        foreach (var candidatePath in Directory.EnumerateFiles(directory, "*.profile.json"))
        {
            if (string.Equals(Path.GetFullPath(candidatePath), fullCurrent, StringComparison.Ordinal))
            {
                continue;
            }

            SourceProfileBundle candidate;
            try
            {
                candidate = SourceProfileJson.Deserialize<SourceProfileBundle>(File.ReadAllText(candidatePath));
            }
            catch (Exception exception) when (exception is IOException or InvalidDataException or System.Text.Json.JsonException)
            {
                continue;
            }

            if (!string.Equals(candidate.Schema, SourceProfileSchemas.Bundle, StringComparison.Ordinal)
                || !string.Equals(
                    SourceProfileJson.WithContentHash(candidate).ContentHash,
                    candidate.ContentHash,
                    StringComparison.OrdinalIgnoreCase))
            {
                continue;
            }

            var attachedCandidate = spec is not null
                ? PortableRegistrationLayout.Attach(candidate, spec)
                : PortableRegistrationLayout.Attach(candidate);
            var layout = targetAbi is not null
                ? Il2CppRuntimeLayout.FromProfile(attachedCandidate, targetAbi.PointerSize, targetAbi)
                : Il2CppRuntimeLayout.FromProfile(attachedCandidate);
            if (!MatchesObservedLayout(
                    layout,
                    observed,
                    observedInterfaceOffsetsCount,
                    observedTypeHierarchyDepth,
                    ProfileRgctxUsesDataPointer(attachedCandidate),
                    observedRgctxUsesDataPointer))
            {
                continue;
            }

            // 仅接受相同 metadata 版本或相邻兼容代际（例如 v29/v31 同属 2022.3 布局）的候选。
            if (candidate.MetadataVersion != desiredMetadata
                && candidate.MetadataVersion != profile.MetadataVersion
                && Math.Abs(candidate.MetadataVersion - desiredMetadata) > 2)
            {
                continue;
            }

            matches.Add((attachedCandidate, candidatePath));
        }

        if (matches.Count > 0)
        {
            var best = matches
                .OrderByDescending(item => item.Profile.MetadataVersion == desiredMetadata)
                .ThenByDescending(item => UnityVersionComparer.IsStableRelease(item.Profile.UnityVersion))
                .ThenBy(item => Math.Abs(item.Profile.MetadataVersion - desiredMetadata))
                .ThenByDescending(item => item.Profile.UnityVersion, UnityVersionComparer.Instance)
                .First();
            return (best.Profile, best.Path, note + $" 改用同目录里吻合的 {best.Profile.UnityVersion} 画像。");
        }

        return (profile, profilePath, note + " 同目录里没有吻合的画像，照原样用。");
    }
}
