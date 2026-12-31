using System.Collections.Immutable;
using System.Text.RegularExpressions;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Profiles;

namespace Khymics.Decompiler.Dynamic;

public sealed record HelperProbeParameter(
    string Name,
    bool IsPointer,
    int PointerDepth,
    int ScalarWidth,
    string? TypeDeclaration = null);

public sealed record HelperProbeTemplate(
    string HelperName,
    ImmutableArray<HelperProbeParameter> Parameters,
    int MinimalObjectSize = 64,
    bool ExpectsReturnValue = true);

public static partial class HelperProbeTemplateFactory
{
    public static HelperProbeTemplate FromProfile(CodegenHelperProfile helper) =>
        FromProfile(helper, TargetAbi.Aapcs64);

    public static HelperProbeTemplate FromProfile(CodegenHelperProfile helper, TargetAbi abi)
    {
        ArgumentNullException.ThrowIfNull(helper);
        ArgumentNullException.ThrowIfNull(abi);
        var declaration = helper.Declaration ?? string.Empty;
        var open = declaration.IndexOf('(');
        var close = declaration.LastIndexOf(')');
        var expectsReturnValue = ResolveExpectsReturnValue(declaration, open);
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

                var pointerDepth = text.Count(character => character is '*' or '&');
                var name = ParameterName().Match(text) is { Success: true } match
                    && !IsCppTypeKeyword(match.Groups["name"].Value)
                    ? match.Groups["name"].Value
                    : $"arg{index}";
                parameters.Add(new HelperProbeParameter(
                    name,
                    pointerDepth > 0,
                    pointerDepth,
                    ResolveScalarWidth(text, abi),
                    text));
            }
        }

        return new HelperProbeTemplate(
            helper.Name,
            parameters.ToImmutable(),
            ExpectsReturnValue: expectsReturnValue);
    }

    internal static int ResolveScalarWidth(string declaration, TargetAbi abi)
    {
        var typePart = StripTrailingParameterName(declaration);
        if (Width64Regex().IsMatch(typePart) || LongLongRegex().IsMatch(typePart))
        {
            return 64;
        }

        if (PointerSizedTypeRegex().IsMatch(typePart))
        {
            return abi.PointerSize * 8;
        }

        if (Width16Regex().IsMatch(typePart))
        {
            return 16;
        }

        if (Width8Regex().IsMatch(typePart))
        {
            return 8;
        }

        if (Width32Regex().IsMatch(typePart))
        {
            return 32;
        }

        if (LongWordRegex().IsMatch(typePart))
        {
            return abi.LongSizeBytes * 8;
        }

        return 32;
    }

    private static bool ResolveExpectsReturnValue(string declaration, int openParenIndex)
    {
        if (openParenIndex <= 0)
        {
            return true;
        }

        var prefix = declaration[..openParenIndex].Trim();
        var nameMatch = ParameterName().Match(prefix);
        var returnType = nameMatch.Success ? prefix[..nameMatch.Index].Trim() : prefix;
        if (returnType.Length == 0)
        {
            return true;
        }

        return returnType.Contains('*')
            || returnType.Contains('&')
            || !VoidWordRegex().IsMatch(returnType);
    }

    private static string StripTrailingParameterName(string declaration)
    {
        var match = ParameterNameWithPrefix().Match(declaration);
        if (match.Success && !IsCppTypeKeyword(match.Groups["name"].Value))
        {
            return match.Groups["type"].Value;
        }

        return declaration;
    }

    private static bool IsCppTypeKeyword(string token) =>
        token is "void" or "bool" or "_Bool" or "char" or "short" or "int" or "long"
            or "signed" or "unsigned" or "float" or "double" or "const" or "volatile"
            or "struct" or "class" or "enum" or "typename"
            or "int8_t" or "uint8_t" or "int16_t" or "uint16_t"
            or "int32_t" or "uint32_t" or "int64_t" or "uint64_t"
            or "size_t" or "ssize_t" or "ptrdiff_t" or "intptr_t" or "uintptr_t"
            or "wchar_t" or "char16_t" or "char32_t" or "Il2CppChar" or "sbyte";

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

    [GeneratedRegex(@"(?<name>[A-Za-z_][A-Za-z0-9_]*)\s*(?:\[[^\]]*\])?\s*$")]
    private static partial Regex ParameterName();

    [GeneratedRegex(@"^\s*(?<type>.+?)\s+(?<name>[A-Za-z_][A-Za-z0-9_]*)\s*(?:\[[^\]]*\])?\s*$")]
    private static partial Regex ParameterNameWithPrefix();

    [GeneratedRegex(@"\b(?:int64_t|uint64_t|__int64|int64|uint64|double)\b")]
    private static partial Regex Width64Regex();

    [GeneratedRegex(@"\blong\s+long\b")]
    private static partial Regex LongLongRegex();

    [GeneratedRegex(@"\b(?:uintptr_t|intptr_t|size_t|ptrdiff_t|ssize_t)\b")]
    private static partial Regex PointerSizedTypeRegex();

    [GeneratedRegex(@"\b(?:Il2CppChar|wchar_t|char16_t|int16_t|uint16_t|__int16|int16|uint16|short)\b")]
    private static partial Regex Width16Regex();

    [GeneratedRegex(@"\b(?:int8_t|uint8_t|__int8|int8|uint8|sbyte|char|bool|_Bool)\b")]
    private static partial Regex Width8Regex();

    [GeneratedRegex(@"\b(?:char32_t|float|int32_t|uint32_t|__int32|int32|uint32)\b")]
    private static partial Regex Width32Regex();

    [GeneratedRegex(@"\blong\b")]
    private static partial Regex LongWordRegex();

    [GeneratedRegex(@"\bvoid\b")]
    private static partial Regex VoidWordRegex();
}

public sealed class HelperProbeRequestFactory
{
    public const ulong Default64BitSentinelBase = 0x0000_0060_0000_0000UL;
    public const ulong Default32BitSentinelBase = 0x6000_0000UL;
    private const ulong PageSize = 0x1000UL;
    private const ulong Min32BitBase = 0x0001_0000UL;

    private readonly ulong _sentinelBase;
    private readonly bool _explicitBase;

    public HelperProbeRequestFactory()
        : this(Default64BitSentinelBase, explicitBase: false)
    {
    }

    public HelperProbeRequestFactory(ulong sentinelBase)
        : this(sentinelBase, explicitBase: true)
    {
    }

    private HelperProbeRequestFactory(ulong sentinelBase, bool explicitBase)
    {
        _sentinelBase = sentinelBase;
        _explicitBase = explicitBase;
    }

    public ImmutableArray<ProbeRequest> Create(
        HelperProbeTemplate template,
        ulong entryAddress,
        TargetAbi abi,
        IEnumerable<ProbeSegment> segments,
        string imageHash,
        string profileHash) =>
        Create(
            template,
            entryAddress,
            abi,
            segments,
            imageHash,
            profileHash,
            arm32Thumb: false);

    public ImmutableArray<ProbeRequest> Create(
        HelperProbeTemplate template,
        ulong entryAddress,
        TargetAbi abi,
        IEnumerable<ProbeSegment> segments,
        string imageHash,
        string profileHash,
        bool arm32Thumb)
    {
        ArgumentNullException.ThrowIfNull(template);
        ArgumentNullException.ThrowIfNull(abi);
        var image = segments.ToImmutableArray();
        return Enum.GetValues<ProbeCase>()
            .Select(probeCase => CreateCase(
                template,
                entryAddress,
                abi,
                image,
                imageHash,
                profileHash,
                probeCase,
                arm32Thumb))
            .ToImmutableArray();
    }

    private ProbeRequest CreateCase(
        HelperProbeTemplate template,
        ulong entryAddress,
        TargetAbi abi,
        ImmutableArray<ProbeSegment> segments,
        string imageHash,
        string profileHash,
        ProbeCase probeCase,
        bool arm32Thumb)
    {
        var is32Bit = abi.PointerSize == 4;
        var addressLimit = is32Bit ? (1UL << 32) : ulong.MaxValue;
        if (is32Bit && _explicitBase && _sentinelBase >= addressLimit)
        {
            throw new ArgumentOutOfRangeException(
                paramName: null,
                $"32 位目标 ABI 的 sentinel 基址 0x{_sentinelBase:x} 超出 4GB 地址空间。");
        }

        var preferredBase = is32Bit && !_explicitBase
            ? Default32BitSentinelBase
            : _sentinelBase;

        var sentinels = ImmutableArray.CreateBuilder<SentinelSlot>();
        var registers = ImmutableArray.CreateBuilder<ProbeRegisterValue>();
        var stride = AlignUp((ulong)Math.Max(template.MinimalObjectSize, abi.PointerSize * 2));
        var argRegs = TargetAbiSpec.From(abi).IntArgumentRegisters;
        var paramCount = Math.Min(template.Parameters.Length, argRegs.Count);

        ulong totalSlots = 0;
        for (var index = 0; index < paramCount; index++)
        {
            var param = template.Parameters[index];
            if (param.IsPointer && probeCase != ProbeCase.Z)
            {
                totalSlots = checked(totalSlots + (ulong)Math.Max(1, param.PointerDepth));
            }
        }

        var requiredSize = checked(Math.Max(totalSlots, 1UL) * stride);
        var sentinelBase = FindFree(segments, requiredSize, preferredBase, addressLimit);
        var cursor = sentinelBase;

        for (var index = 0; index < paramCount; index++)
        {
            var parameter = template.Parameters[index];
            var register = argRegs[index];
            if (!parameter.IsPointer || probeCase == ProbeCase.Z)
            {
                var width = parameter.IsPointer
                    ? abi.PointerSize * 8
                    : parameter.TypeDeclaration is not null
                        ? HelperProbeTemplateFactory.ResolveScalarWidth(parameter.TypeDeclaration, abi)
                        : parameter.ScalarWidth;
                registers.Add(new ProbeRegisterValue(
                    register,
                    ProbeCorpus.Scalar(probeCase, index, width)));
                continue;
            }

            var objectAddress = cursor;
            var depth = Math.Max(1, parameter.PointerDepth);
            for (var level = 0; level < depth; level++)
            {
                var slotAddress = cursor;
                var data = ProbeCorpus.SentinelBytes(
                    probeCase,
                    template.MinimalObjectSize);
                if (probeCase == ProbeCase.B)
                {
                    data[Math.Min(level, data.Length - 1)] ^= 1;
                }

                if (level + 1 < depth)
                {
                    var next = checked(slotAddress + stride);
                    WritePointer(data, next, abi);
                }
                else if (probeCase == ProbeCase.H)
                {
                    WritePointer(data, objectAddress, abi);
                }

                sentinels.Add(new SentinelSlot(
                    $"{template.HelperName}.{parameter.Name}.p{level}",
                    slotAddress,
                    data.Length,
                    data));
                cursor = checked(slotAddress + stride);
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
            profileHash,
            arm32Thumb,
            template.ExpectsReturnValue);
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
        checked((value + (PageSize - 1)) & ~(PageSize - 1));

    private static ulong FindFree(
        ImmutableArray<ProbeSegment> segments,
        ulong size,
        ulong preferredBase,
        ulong addressLimit)
    {
        if (size == 0 || size > addressLimit - Min32BitBase)
        {
            throw new ArgumentException("无法为 helper 探针分配 sentinel 地址空间。");
        }

        var candidate = AlignUp(Math.Max(preferredBase, Min32BitBase));
        if (candidate > addressLimit - size)
        {
            candidate = Min32BitBase;
        }

        var wrapped = false;
        for (var attempt = 0; attempt < 4096; attempt++)
        {
            if (SafeNumerics.TryAddUInt64(candidate, size, out var end) && end <= addressLimit)
            {
                if (segments.All(segment =>
                        end <= segment.Address
                        || !SafeNumerics.TryAddUInt64(segment.Address, segment.EffectiveSize, out var segEnd)
                        || candidate >= segEnd))
                {
                    return candidate;
                }

                if (SafeNumerics.TryAddUInt64(end, PageSize, out var next) && next <= addressLimit - size)
                {
                    candidate = next;
                    continue;
                }
            }

            if (wrapped)
            {
                break;
            }

            wrapped = true;
            candidate = Min32BitBase;
        }

        throw new ArgumentException("无法为 helper 探针分配 sentinel 地址空间。");
    }
}
