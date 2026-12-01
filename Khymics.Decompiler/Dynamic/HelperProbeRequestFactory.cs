using System.Collections.Immutable;
using System.Text.RegularExpressions;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Profiles;

namespace Khymics.Decompiler.Dynamic;

public sealed record HelperProbeParameter(
    string Name,
    bool IsPointer,
    int PointerDepth,
    int ScalarWidth);

public sealed record HelperProbeTemplate(
    string HelperName,
    ImmutableArray<HelperProbeParameter> Parameters,
    int MinimalObjectSize = 64);

public static partial class HelperProbeTemplateFactory
{
    public static HelperProbeTemplate FromProfile(CodegenHelperProfile helper)
    {
        ArgumentNullException.ThrowIfNull(helper);
        var declaration = helper.Declaration;
        var open = declaration.IndexOf('(');
        var close = declaration.LastIndexOf(')');
        var parameters = ImmutableArray.CreateBuilder<HelperProbeParameter>();
        if (open >= 0 && close > open)
        {
            var items = SplitParameters(declaration[(open + 1)..close]);
            for (var index = 0; index < items.Count; index++)
            {
                var text = items[index].Trim();
                if (text.Length == 0 || text == "void" || text == "...")
                {
                    continue;
                }

                var pointerDepth = text.Count(character => character == '*');
                var name = ParameterName().Match(text) is { Success: true } match
                    ? match.Groups["name"].Value
                    : $"arg{index}";
                parameters.Add(new HelperProbeParameter(
                    name,
                    pointerDepth > 0,
                    pointerDepth,
                    ScalarWidth(text)));
            }
        }

        return new HelperProbeTemplate(helper.Name, parameters.ToImmutable());
    }

    private static List<string> SplitParameters(string text)
    {
        var result = new List<string>();
        var start = 0;
        var depth = 0;
        for (var index = 0; index < text.Length; index++)
        {
            depth += text[index] switch { '(' or '<' => 1, ')' or '>' => -1, _ => 0 };
            if (text[index] == ',' && depth == 0)
            {
                result.Add(text[start..index]);
                start = index + 1;
            }
        }

        result.Add(text[start..]);
        return result;
    }

    private static int ScalarWidth(string declaration) =>
        declaration.Contains("int8", StringComparison.OrdinalIgnoreCase)
        || declaration.Contains("char", StringComparison.OrdinalIgnoreCase)
            ? 8
            : declaration.Contains("int16", StringComparison.OrdinalIgnoreCase)
            || declaration.Contains("short", StringComparison.OrdinalIgnoreCase)
                ? 16
                : declaration.Contains("int64", StringComparison.OrdinalIgnoreCase)
                || declaration.Contains("long long", StringComparison.OrdinalIgnoreCase)
                    ? 64
                    : 32;

    [GeneratedRegex(@"(?<name>[A-Za-z_][A-Za-z0-9_]*)\s*(?:\[[^\]]*\])?\s*$")]
    private static partial Regex ParameterName();
}

public sealed class HelperProbeRequestFactory(ulong sentinelBase = 0x0000_0060_0000_0000)
{
    private readonly ulong _sentinelBase = sentinelBase;

    public ImmutableArray<ProbeRequest> Create(
        HelperProbeTemplate template,
        ulong entryAddress,
        TargetAbi abi,
        IEnumerable<ProbeSegment> segments,
        string imageHash,
        string profileHash)
    {
        ArgumentNullException.ThrowIfNull(template);
        var image = segments.ToImmutableArray();
        return Enum.GetValues<ProbeCase>()
            .Select(probeCase => CreateCase(
                template,
                entryAddress,
                abi,
                image,
                imageHash,
                profileHash,
                probeCase))
            .ToImmutableArray();
    }

    private ProbeRequest CreateCase(
        HelperProbeTemplate template,
        ulong entryAddress,
        TargetAbi abi,
        ImmutableArray<ProbeSegment> segments,
        string imageHash,
        string profileHash,
        ProbeCase probeCase)
    {
        var sentinels = ImmutableArray.CreateBuilder<SentinelSlot>();
        var registers = ImmutableArray.CreateBuilder<ProbeRegisterValue>();
        var stride = AlignUp((ulong)Math.Max(template.MinimalObjectSize, abi.PointerSize * 2));
        var requiredSize = checked(
            (ulong)Math.Max(template.Parameters.Length, 1) * stride * 8);
        var sentinelBase = FindFree(segments, requiredSize);
        var registerLimit = abi.Architecture == TargetArchitecture.Arm64 ? 8 : 4;
        for (var index = 0;
             index < template.Parameters.Length && index < registerLimit;
             index++)
        {
            var parameter = template.Parameters[index];
            var register = abi.Architecture == TargetArchitecture.Arm64
                ? $"x{index}"
                : $"r{index}";
            if (!parameter.IsPointer || probeCase == ProbeCase.Z)
            {
                registers.Add(new ProbeRegisterValue(
                    register,
                    ProbeCorpus.Scalar(probeCase, index, parameter.ScalarWidth)));
                continue;
            }

            var objectAddress = checked(sentinelBase + (ulong)index * stride * 4);
            var depth = Math.Max(1, parameter.PointerDepth);
            var current = objectAddress;
            for (var level = 0; level < depth; level++)
            {
                var data = ProbeCorpus.SentinelBytes(
                    probeCase,
                    template.MinimalObjectSize);
                if (probeCase == ProbeCase.B)
                {
                    data[Math.Min(level, data.Length - 1)] ^= 1;
                }

                if (level + 1 < depth)
                {
                    var next = checked(objectAddress + (ulong)(level + 1) * stride);
                    WritePointer(data, next, abi);
                }
                else if (probeCase == ProbeCase.H)
                {
                    WritePointer(data, objectAddress, abi);
                }

                sentinels.Add(new SentinelSlot(
                    $"{template.HelperName}.{parameter.Name}.p{level}",
                    current,
                    data.Length,
                    data));
                current = checked(objectAddress + (ulong)(level + 1) * stride);
            }

            registers.Add(new ProbeRegisterValue(register, objectAddress));
        }

        return ProbeRequest.Create(
            entryAddress,
            abi,
            probeCase,
            segments,
            sentinels,
            registers,
            imageHash,
            profileHash);
    }

    private static void WritePointer(byte[] destination, ulong value, TargetAbi abi)
    {
        var width = abi.PointerSize;
        for (var index = 0; index < width && index < destination.Length; index++)
        {
            var sourceIndex = abi.Endianness == TargetEndianness.Little
                ? index
                : width - index - 1;
            destination[index] = (byte)(value >> (sourceIndex * 8));
        }
    }

    private static ulong AlignUp(ulong value) =>
        checked((value + 0xFFF) & ~0xFFFUL);

    private ulong FindFree(ImmutableArray<ProbeSegment> segments, ulong size)
    {
        var candidate = AlignUp(_sentinelBase);
        for (var attempt = 0; attempt < 4096; attempt++)
        {
            var end = checked(candidate + size);
            if (segments.All(segment =>
                    end <= segment.Address
                    || candidate >= checked(segment.Address + segment.EffectiveSize)))
            {
                return candidate;
            }

            candidate = checked(candidate + size + 0x1000);
        }

        throw new ArgumentException("无法为 helper 探针分配 sentinel 地址空间。");
    }
}
