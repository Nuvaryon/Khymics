using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Profiles;

public sealed record ClangTypeLayout(
    ulong Size,
    Dictionary<string, ulong> Fields);

public static class ClangProbeResultParser
{
    public static Dictionary<string, ClangTypeLayout> Parse(string output)
    {
        ArgumentNullException.ThrowIfNull(output);
        var sizes = new Dictionary<string, ulong>(StringComparer.Ordinal);
        var fields = new Dictionary<string, Dictionary<string, ulong>>(
            StringComparer.Ordinal);

        foreach (var raw in output.Split('\n'))
        {
            var line = raw.TrimEnd('\r');
            if (line.Length == 0)
            {
                continue;
            }

            var parts = line.Split('\t');
            if (parts.Length == 3 && parts[0] == "type")
            {
                var name = RequiredIdentifier(parts[1], line);
                var size = RequiredNumber(parts[2], line);
                if (!sizes.TryAdd(name, size))
                {
                    throw new InvalidDataException($"探针重复输出 type {name}。");
                }

                fields.TryAdd(name, new Dictionary<string, ulong>(StringComparer.Ordinal));
                continue;
            }

            if (parts.Length == 4 && parts[0] == "field")
            {
                var owner = RequiredIdentifier(parts[1], line);
                var name = RequiredIdentifier(parts[2], line);
                var offset = RequiredNumber(parts[3], line);
                if (!fields.TryGetValue(owner, out var ownerFields))
                {
                    ownerFields = new Dictionary<string, ulong>(StringComparer.Ordinal);
                    fields.Add(owner, ownerFields);
                }

                if (!ownerFields.TryAdd(name, offset))
                {
                    throw new InvalidDataException(
                        $"探针重复输出 field {owner}.{name}。");
                }

                continue;
            }

            throw new InvalidDataException($"无法解析 Clang 探针输出：{line}");
        }

        if (sizes.Count == 0)
        {
            throw new InvalidDataException("Clang 探针输出不含任何 type 行。");
        }

        foreach (var owner in fields.Keys)
        {
            if (!sizes.ContainsKey(owner))
            {
                throw new InvalidDataException(
                    $"Clang 探针输出了 {owner} 字段，但没有对应 sizeof。");
            }
        }

        return sizes.ToDictionary(
            item => item.Key,
            item => new ClangTypeLayout(item.Value, fields[item.Key]),
            StringComparer.Ordinal);
    }

    public static SourceProfileBundle Attach(
        SourceProfileBundle profile,
        string probeOutput) =>
        Attach(profile, probeOutput, abiSpec: null);

    public static SourceProfileBundle Attach(
        SourceProfileBundle profile,
        string probeOutput,
        TargetAbiSpec? abiSpec)
    {
        ArgumentNullException.ThrowIfNull(profile);
        var layouts = Parse(probeOutput);
        var updated = profile with
        {
            CompiledLayouts = layouts,
            DataModel = abiSpec?.DataModel ?? profile.DataModel,
            Int64AlignmentBytes = abiSpec is not null ? abiSpec.Int64AlignmentBytes : profile.Int64AlignmentBytes,
            DoubleAlignmentBytes = abiSpec is not null ? abiSpec.DoubleAlignmentBytes : profile.DoubleAlignmentBytes,
            ContentHash = string.Empty
        };
        return SourceProfileJson.WithContentHash(updated);
    }

    private static string RequiredIdentifier(string value, string line)
    {
        if (value.Length == 0
            || !char.IsAsciiLetter(value[0]) && value[0] != '_'
            || value.Any(character =>
                !char.IsAsciiLetterOrDigit(character) && character != '_'))
        {
            throw new InvalidDataException($"探针标识符非法：{line}");
        }

        return value;
    }

    private static ulong RequiredNumber(string value, string line) =>
        ulong.TryParse(value, out var parsed)
            ? parsed
            : throw new InvalidDataException($"探针数值非法：{line}");
}
