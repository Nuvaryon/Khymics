using System.Collections.Immutable;
using System.Text;
using System.Text.Json;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Benchmarking;

public sealed record ScriptMethodRecord(
    ulong Address,
    string Name,
    string Signature,
    uint? Token,
    string ImageName,
    string TypeSignature = "")
{
    /// <summary>按 registration 合成的泛型实例（<see cref="GenericMethodPointerCatalog"/>）：方法定义的 metadata 下标。转储里来的记录是 null。</summary>
    public int? MethodDefinitionIndex { get; init; }

    /// <summary>合成的泛型实例的类实参（Il2CppType 下标），代换形参里的 VAR。</summary>
    public ImmutableArray<int> ClassArguments { get; init; } = [];

    /// <summary>合成的泛型实例的方法实参（Il2CppType 下标），代换形参里的 MVAR。</summary>
    public ImmutableArray<int> MethodArguments { get; init; } = [];

    /// <summary><see cref="Name"/> 中类型名与方法名分隔符 <c>$$</c> 的精确起始下标（消除 <c>$</c> 结尾类型或 <c>$</c> 开头方法的 <c>$$$</c> 歧义）。</summary>
    public int? SeparatorIndex { get; init; }

    public static bool TrySplitTypeAndMethod(
        string? fullName,
        out string typeName,
        out string methodName,
        int? separatorIndex = null,
        Func<string, bool>? typeExists = null)
    {
        if (string.IsNullOrEmpty(fullName))
        {
            typeName = string.Empty;
            methodName = string.Empty;
            return false;
        }

        if (separatorIndex is { } explicitIndex
            && explicitIndex >= 0
            && explicitIndex + 2 <= fullName.Length
            && fullName[explicitIndex] == '$'
            && fullName[explicitIndex + 1] == '$')
        {
            typeName = fullName[..explicitIndex];
            methodName = fullName[(explicitIndex + 2)..];
            return true;
        }

        var last = fullName.LastIndexOf("$$", StringComparison.Ordinal);
        if (last < 0)
        {
            typeName = string.Empty;
            methodName = fullName;
            return false;
        }

        var runStart = last;
        while (runStart > 0 && fullName[runStart - 1] == '$')
        {
            runStart--;
        }

        var chosen = last;
        if (last > runStart)
        {
            var minSplit = Math.Max(runStart, 1);
            if (minSplit <= last)
            {
                if (typeExists is not null)
                {
                    var matched = -1;
                    for (var pos = minSplit; pos <= last; pos++)
                    {
                        if (typeExists(fullName[..pos]))
                        {
                            matched = pos;
                            break;
                        }
                    }

                    chosen = matched >= 0 ? matched : minSplit;
                }
                else
                {
                    chosen = minSplit;
                }
            }
        }

        typeName = fullName[..chosen];
        methodName = fullName[(chosen + 2)..];
        return true;
    }

    public MethodKey Method
    {
        get
        {
            var hasSeparator = TrySplitTypeAndMethod(Name, out var rawOwner, out var method, SeparatorIndex);
            var owner = !hasSeparator || rawOwner.Length == 0 ? "<global>" : rawOwner;
            // 命名空间与类型名之间是尖括号外的最后一个点：`System.Collections.Generic.List<Outer.Inner>` 的实参里也有点。
            var namespaceSeparator = LastTopLevelDot(owner);
            var @namespace = namespaceSeparator < 0
                ? string.Empty
                : owner[..namespaceSeparator];
            var type = namespaceSeparator < 0
                ? owner
                : owner[(namespaceSeparator + 1)..];
            return new MethodKey(
                new TypeKey(ImageName, @namespace, type),
                method,
                Token);
        }
    }

    private static int LastTopLevelDot(string owner)
    {
        var depth = 0;
        for (var index = owner.Length - 1; index >= 0; index--)
        {
            switch (owner[index])
            {
                case '>':
                    depth++;
                    break;
                case '<':
                    depth--;
                    break;
                case '.' when depth == 0:
                    return index;
            }
        }

        return -1;
    }
}

public sealed record ScriptStringRecord(ulong Address, string Value);

public static class ScriptMethodCatalog
{
    public static ImmutableArray<ScriptMethodRecord> Read(string path)
        => ReadInFileOrder(path)
            .OrderBy(record => record.Address)
            .ThenBy(record => record.ImageName, StringComparer.Ordinal)
            .ThenBy(record => record.Name, StringComparer.Ordinal)
            .ThenBy(record => record.Token)
            .ToImmutableArray();

    public static ImmutableArray<ScriptMethodRecord> ReadInFileOrder(string path) =>
        ReadArray(path, "ScriptMethod", ParseRecord);

    public static ImmutableArray<ScriptStringRecord> ReadStrings(string path) =>
        ReadStringsInFileOrder(path)
            .OrderBy(record => record.Address)
            .ThenBy(record => record.Value, StringComparer.Ordinal)
            .ToImmutableArray();

    public static ImmutableArray<ScriptStringRecord> ReadStringsInFileOrder(
        string path) =>
        ReadArray(path, "ScriptString", ParseString);

    public static ImmutableArray<MethodBoundary> BuildBoundaries(
        IBinaryImage image,
        IEnumerable<ScriptMethodRecord> records,
        int maximumMethodBytes = 64 * 1024)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(records);
        if (maximumMethodBytes < 4)
        {
            throw new ArgumentOutOfRangeException(nameof(maximumMethodBytes));
        }

        var alignment = (ulong)TargetAbiSpec.InstructionAlignmentFor(image.Architecture);
        var executable = image.ExecutableMemoryRanges;
        var addresses = records
            .Select(record => record.Address)
            .Where(address => executable.Any(segment =>
                segment.ContainsFileAddress(address)))
            .Distinct()
            .Order()
            .ToArray();
        var result = ImmutableArray.CreateBuilder<MethodBoundary>(addresses.Length);
        for (var index = 0; index < addresses.Length; index++)
        {
            var start = addresses[index];
            var segment = executable.First(item => item.ContainsFileAddress(start));
            var segmentEnd = checked(segment.VirtualAddress + segment.FileSize);
            var next = index + 1 < addresses.Length
                && addresses[index + 1] <= segmentEnd
                    ? addresses[index + 1]
                    : segmentEnd;
            var capped = Math.Min(
                next,
                checked(start + (ulong)maximumMethodBytes));
            var rawSize = capped - start;
            var size = alignment <= 1 ? rawSize : (rawSize / alignment) * alignment;
            if (size >= alignment)
            {
                result.Add(new MethodBoundary(start, checked(start + size)));
            }
        }

        return result.ToImmutable();
    }

    private static ScriptMethodRecord ParseRecord(string json)
    {
        var normalized = json.Trim();
        if (normalized.EndsWith(",", StringComparison.Ordinal))
        {
            normalized = normalized[..^1];
        }

        using var document = JsonDocument.Parse(normalized);
        var root = document.RootElement;
        var address = ReadAddress(root.GetProperty("Address"));
        var name = root.GetProperty("Name").GetString() ?? "<unknown>";
        var signature = root.TryGetProperty("Signature", out var signatureValue)
            ? signatureValue.GetString() ?? string.Empty
            : string.Empty;
        var token = root.TryGetProperty("Token", out var tokenValue)
            ? ReadOptionalUInt32(tokenValue)
            : null;
        var image = root.TryGetProperty("ImageName", out var imageValue)
            ? imageValue.GetString() ?? string.Empty
            : string.Empty;
        var typeSignature = root.TryGetProperty("TypeSignature", out var typeValue)
            ? typeValue.GetString() ?? string.Empty
            : string.Empty;
        return new ScriptMethodRecord(
            address,
            name,
            signature,
            token,
            image,
            typeSignature);
    }

    private static ScriptStringRecord ParseString(string json)
    {
        using var document = JsonDocument.Parse(NormalizeObject(json));
        var root = document.RootElement;
        return new ScriptStringRecord(
            ReadAddress(root.GetProperty("Address")),
            root.GetProperty("Value").GetString() ?? string.Empty);
    }

    private static ImmutableArray<T> ReadArray<T>(
        string path,
        string property,
        Func<string, T> parse)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(path);
        ArgumentException.ThrowIfNullOrWhiteSpace(property);
        ArgumentNullException.ThrowIfNull(parse);
        using var stream = new StreamReader(
            Path.GetFullPath(path),
            Encoding.UTF8,
            detectEncodingFromByteOrderMarks: true,
            bufferSize: 128 * 1024);
        var records = ImmutableArray.CreateBuilder<T>();
        var objectText = new StringBuilder();
        var marker = $"\"{property}\"";
        var arrayFound = false;
        var closed = false;
        var depth = 0;
        var inString = false;
        var escaped = false;
        var rootDepth = 0;
        var rootInString = false;
        var rootEscaped = false;
        var awaitingColon = false;
        var awaitingBracket = false;
        string? line;
        while ((line = stream.ReadLine()) is not null)
        {
            var start = 0;
            if (!arrayFound)
            {
                // 逐字符追踪顶层 JSON 字符串/嵌套深度，避免字符串字面量里的 "\"ScriptMethod\"" 劫持解析。
                for (var i = 0; i < line.Length; i++)
                {
                    var ch = line[i];
                    if (rootInString)
                    {
                        if (rootEscaped)
                        {
                            rootEscaped = false;
                        }
                        else if (ch == '\\')
                        {
                            rootEscaped = true;
                        }
                        else if (ch == '"')
                        {
                            rootInString = false;
                        }

                        continue;
                    }

                    if (awaitingColon)
                    {
                        if (char.IsWhiteSpace(ch))
                        {
                            continue;
                        }

                        awaitingColon = false;
                        if (ch == ':')
                        {
                            awaitingBracket = true;
                            continue;
                        }
                    }

                    if (awaitingBracket)
                    {
                        if (char.IsWhiteSpace(ch))
                        {
                            continue;
                        }

                        awaitingBracket = false;
                        if (ch == '[')
                        {
                            arrayFound = true;
                            start = i + 1;
                            break;
                        }
                    }

                    if (ch == '"')
                    {
                        if (rootDepth == 1
                            && i + marker.Length <= line.Length
                            && line.AsSpan(i, marker.Length).SequenceEqual(marker.AsSpan()))
                        {
                            i += marker.Length - 1;
                            awaitingColon = true;
                            continue;
                        }

                        rootInString = true;
                    }
                    else if (ch is '{' or '[')
                    {
                        rootDepth++;
                    }
                    else if (ch is '}' or ']')
                    {
                        rootDepth = Math.Max(0, rootDepth - 1);
                    }
                }

                if (!arrayFound)
                {
                    continue;
                }
            }

            for (var index = start; index < line.Length; index++)
            {
                var character = line[index];
                if (depth == 0)
                {
                    if (character == ']')
                    {
                        closed = true;
                        break;
                    }

                    if (character != '{')
                    {
                        continue;
                    }

                    depth = 1;
                    inString = false;
                    escaped = false;
                    objectText.Append(character);
                    continue;
                }

                objectText.Append(character);
                if (inString)
                {
                    if (escaped)
                    {
                        escaped = false;
                    }
                    else if (character == '\\')
                    {
                        escaped = true;
                    }
                    else if (character == '"')
                    {
                        inString = false;
                    }

                    continue;
                }

                if (character == '"')
                {
                    inString = true;
                }
                else if (character == '{')
                {
                    depth++;
                }
                else if (character == '}')
                {
                    depth--;
                    if (depth == 0)
                    {
                        records.Add(parse(objectText.ToString()));
                        objectText.Clear();
                    }
                }
            }

            if (closed)
            {
                break;
            }

            if (depth > 0)
            {
                objectText.AppendLine();
            }
        }

        if (!arrayFound || !closed || depth != 0 || objectText.Length != 0)
        {
            throw new InvalidDataException(
                $"script.json 的 {property} 数组不完整。");
        }

        return records.ToImmutable();
    }

    private static string NormalizeObject(string json)
    {
        var normalized = json.Trim();
        return normalized.EndsWith(",", StringComparison.Ordinal)
            ? normalized[..^1]
            : normalized;
    }

    private static ulong ReadAddress(JsonElement value)
    {
        if (value.ValueKind == JsonValueKind.Number && value.TryGetUInt64(out var number))
        {
            return number;
        }

        var text = value.GetString()
            ?? throw new InvalidDataException("ScriptMethod.Address 不是数字。");
        var hexadecimal = text.StartsWith("0x", StringComparison.OrdinalIgnoreCase);
        var normalized = hexadecimal ? text[2..] : text;
        return ulong.TryParse(
            normalized,
            hexadecimal
                ? System.Globalization.NumberStyles.AllowHexSpecifier
                : System.Globalization.NumberStyles.None,
            System.Globalization.CultureInfo.InvariantCulture,
            out var address)
                ? address
                : throw new InvalidDataException($"ScriptMethod.Address 无效：{text}");
    }

    private static uint? ReadOptionalUInt32(JsonElement value)
    {
        if (value.ValueKind == JsonValueKind.Number
            && value.TryGetUInt32(out var number))
        {
            return number;
        }

        if (value.ValueKind != JsonValueKind.String)
        {
            return null;
        }

        var text = value.GetString();
        if (string.IsNullOrWhiteSpace(text))
        {
            return null;
        }

        var hexadecimal = text.StartsWith("0x", StringComparison.OrdinalIgnoreCase);
        var normalized = hexadecimal ? text[2..] : text;
        return uint.TryParse(
            normalized,
            hexadecimal
                ? System.Globalization.NumberStyles.AllowHexSpecifier
                : System.Globalization.NumberStyles.None,
            System.Globalization.CultureInfo.InvariantCulture,
            out var token)
                ? token
                : null;
    }

}
