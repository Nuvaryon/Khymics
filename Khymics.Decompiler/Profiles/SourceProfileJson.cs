using System.Security.Cryptography;
using System.Text;
using System.Text.Encodings.Web;
using System.Text.Json;

namespace Khymics.Decompiler.Profiles;

public static class SourceProfileJson
{
    private static readonly JsonSerializerOptions CompactOptions = CreateOptions(false);
    private static readonly JsonSerializerOptions IndentedOptions = CreateOptions(true);

    public static string Serialize<T>(T value, bool indented = true) =>
        JsonSerializer.Serialize(value, indented ? IndentedOptions : CompactOptions);

    public static T Deserialize<T>(string json)
        where T : class =>
        JsonSerializer.Deserialize<T>(json, CompactOptions)
        ?? throw new InvalidDataException("画像 JSON 内容为空。");

    public static SourceProfileBundle WithContentHash(SourceProfileBundle bundle)
    {
        var unhashed = bundle with { ContentHash = string.Empty };
        var bytes = JsonSerializer.SerializeToUtf8Bytes(unhashed, CompactOptions);
        return bundle with { ContentHash = Hex(SHA256.HashData(bytes)) };
    }

    internal static string ComputeSourceHash(
        string sourceDirectory,
        IEnumerable<string> sourceFiles)
    {
        using var hash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        foreach (var file in sourceFiles
                     .Where(File.Exists)
                     .Select(Path.GetFullPath)
                     .Distinct(StringComparer.Ordinal)
                     .OrderBy(path => Relative(sourceDirectory, path), StringComparer.Ordinal))
        {
            var relative = Relative(sourceDirectory, file);
            Append(hash, relative);
            Append(hash, "\0");
            Append(hash, NormalizeNewlines(File.ReadAllText(file)));
            Append(hash, "\0");
        }

        return Hex(hash.GetHashAndReset());
    }

    internal static string Relative(string root, string path) =>
        Path.GetRelativePath(root, path).Replace('\\', '/');

    internal static string NormalizeSpace(string value) =>
        string.Join(" ", value.Split(
            (char[]?)null,
            StringSplitOptions.RemoveEmptyEntries));

    private static JsonSerializerOptions CreateOptions(bool indented) =>
        new()
        {
            PropertyNamingPolicy = JsonNamingPolicy.SnakeCaseLower,
            DictionaryKeyPolicy = JsonNamingPolicy.SnakeCaseLower,
            PropertyNameCaseInsensitive = true,
            WriteIndented = indented,
            Encoder = JavaScriptEncoder.UnsafeRelaxedJsonEscaping
        };

    private static void Append(IncrementalHash hash, string value) =>
        hash.AppendData(Encoding.UTF8.GetBytes(value));

    private static string NormalizeNewlines(string value) =>
        value.Replace("\r\n", "\n", StringComparison.Ordinal)
            .Replace('\r', '\n');

    private static string Hex(byte[] value) =>
        Convert.ToHexStringLower(value);
}
