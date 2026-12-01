using System.Security.Cryptography;
using System.Text;
using Khymics.Decompiler.Emit;

namespace Khymics.Decompiler.Pipeline;

public sealed record MethodCacheKey(
    string ImageHash,
    ulong Address,
    string ProfileHash,
    string IrSchema,
    string ConfigurationHash)
{
    public string Digest
    {
        get
        {
            var text =
                $"{ImageHash}\n{Address:X16}\n{ProfileHash}\n{IrSchema}\n{ConfigurationHash}";
            return Convert.ToHexString(
                SHA256.HashData(Encoding.UTF8.GetBytes(text))).ToLowerInvariant();
        }
    }
}

public sealed class MethodArtifactStore(string root)
{
    public bool TryRead(MethodCacheKey key, out CSharpEmission? emission)
    {
        var directory = DirectoryFor(key);
        var source = Path.Combine(directory, "method.cs");
        var support = Path.Combine(directory, "Il2CppIntrinsics.g.cs");
        var facts = Path.Combine(directory, "facts.json");
        var diagnostics = Path.Combine(directory, "diagnostics.json");
        if (!File.Exists(source)
            || !File.Exists(support)
            || !File.Exists(facts)
            || !File.Exists(diagnostics))
        {
            emission = null;
            return false;
        }

        emission = new CSharpEmission(
            File.ReadAllText(source),
            File.ReadAllText(support),
            File.ReadAllText(facts),
            File.ReadAllText(diagnostics));
        return true;
    }

    public void Write(MethodCacheKey key, CSharpEmission emission)
    {
        var directory = DirectoryFor(key);
        Directory.CreateDirectory(directory);
        WriteAtomic(Path.Combine(directory, "method.cs"), emission.Source);
        WriteAtomic(
            Path.Combine(directory, "Il2CppIntrinsics.g.cs"),
            emission.IntrinsicSupport);
        WriteAtomic(Path.Combine(directory, "facts.json"), emission.FactsJson);
        WriteAtomic(
            Path.Combine(directory, "diagnostics.json"),
            emission.DiagnosticsJson);
    }

    private string DirectoryFor(MethodCacheKey key) =>
        Path.Combine(root, key.Digest[..2], key.Digest);

    private static void WriteAtomic(string path, string contents)
    {
        var temporary = $"{path}.{Environment.ProcessId}.{Guid.NewGuid():N}.tmp";
        File.WriteAllText(temporary, contents);
        File.Move(temporary, path, true);
    }
}
