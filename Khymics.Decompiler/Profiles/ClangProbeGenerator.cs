using System.Text;
using System.Text.RegularExpressions;

namespace Khymics.Decompiler.Profiles;

public sealed record ClangProbeCommand(
    string Schema,
    string Compiler,
    string WorkingDirectory,
    string SourcePath,
    string OutputPath,
    List<string> Arguments);

public sealed record ClangProbeArtifact(
    string Source,
    ClangProbeCommand Command);

public sealed class ClangProbeGenerator
{
    private static readonly Regex Identifier = new(
        @"^[A-Za-z_]\w*$",
        RegexOptions.Compiled | RegexOptions.CultureInvariant);

    public ClangProbeArtifact Generate(
        SourceProfileBundle profile,
        string leafDirectory,
        string sourcePath,
        string outputPath,
        string compiler = "clang++")
    {
        var leaf = Path.GetFullPath(leafDirectory);
        var probeSource = Path.GetFullPath(sourcePath);
        var probeOutput = Path.GetFullPath(outputPath);
        var source = BuildSource(profile, leaf);
        var command = new ClangProbeCommand(
            SourceProfileSchemas.ProbeCommand,
            compiler,
            leaf,
            probeSource,
            probeOutput,
            [
                "-std=c++17",
                "-Wno-invalid-offsetof",
                "-I",
                leaf,
                probeSource,
                "-o",
                probeOutput
            ]);
        return new(source, command);
    }

    private static string BuildSource(
        SourceProfileBundle profile,
        string leafDirectory)
    {
        var builder = new StringBuilder();
        builder.AppendLine("#include <cstddef>");
        builder.AppendLine("#include <cstdio>");
        if (File.Exists(Path.Combine(leafDirectory, "il2cpp-config.h")))
        {
            builder.AppendLine("#include \"il2cpp-config.h\"");
        }

        var headers = profile.Layout.HeaderPaths
            .Concat(profile.Registration.HeaderPaths)
            .Append(profile.Metadata.HeaderPath)
            .Distinct(StringComparer.Ordinal)
            .OrderBy(path => path, StringComparer.Ordinal);
        foreach (var header in headers)
        {
            builder.Append("#include \"")
                .Append(header.Replace('\\', '/'))
                .AppendLine("\"");
        }

        builder.AppendLine();
        builder.AppendLine("int main()");
        builder.AppendLine("{");

        foreach (var item in ProbeStructs(profile))
        {
            builder.Append("    std::printf(\"type\\t")
                .Append(item.Name)
                .Append("\\t%zu\\n\", sizeof(")
                .Append(item.Name)
                .AppendLine("));");

            foreach (var field in item.Fields.Where(CanProbeField))
            {
                builder.Append("    std::printf(\"field\\t")
                    .Append(item.Name)
                    .Append("\\t")
                    .Append(field.Name)
                    .Append("\\t%zu\\n\", offsetof(")
                    .Append(item.Name)
                    .Append(", ")
                    .Append(field.Name)
                    .AppendLine("));");
            }
        }

        builder.AppendLine("    return 0;");
        builder.AppendLine("}");
        return builder.ToString();
    }

    private static IEnumerable<CppStructProfile> ProbeStructs(
        SourceProfileBundle profile)
    {
        var metadataHeader = new CppStructProfile(
            profile.Metadata.HeaderName,
            profile.Metadata.HeaderPath,
            profile.Metadata.HeaderFields);
        return profile.Layout.Structs
            .Concat(profile.Registration.Structs)
            .Append(metadataHeader)
            .Where(item => Identifier.IsMatch(item.Name))
            .GroupBy(item => item.Name, StringComparer.Ordinal)
            .Select(group => group
                .OrderByDescending(item => item.Fields.Count)
                .ThenBy(item => item.SourcePath, StringComparer.Ordinal)
                .First())
            .OrderBy(item => item.Name, StringComparer.Ordinal);
    }

    private static bool CanProbeField(CppFieldProfile field) =>
        field.BitWidth is null && Identifier.IsMatch(field.Name);
}
