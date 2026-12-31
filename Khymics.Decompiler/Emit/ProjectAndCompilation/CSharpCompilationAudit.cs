using System.Collections.Concurrent;
using System.Globalization;
using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Khymics.Decompiler.Emit;

public sealed record CSharpCompilationIssue(
    string Id,
    string Message,
    int Line,
    int Column,
    bool IsExternalDependency,
    string FilePath = "");

/// <summary>整程序集 Roslyn 实编门禁结果（不掩盖 CS0246 等任何缺失符号错误，并可选真正 Emit 出 PE 字节）。</summary>
public sealed record WholeAssemblyAuditResult(
    bool EmitSucceeded,
    IReadOnlyList<CSharpCompilationIssue> Errors,
    byte[]? EmittedAssemblyBytes);

public static class CSharpCompilationAudit
{
    private static readonly HashSet<string> ExternalDependencyDiagnostics =
        new(StringComparer.Ordinal)
        {
            "CS0012",
            "CS0234",
            "CS0246",
            "CS0400"
        };
    private static readonly ConcurrentDictionary<string, IReadOnlyList<MetadataReference>> ReferenceCache =
        new(StringComparer.OrdinalIgnoreCase);

    private static IReadOnlyList<MetadataReference> ResolveReferences(
        string? targetFramework,
        IReadOnlyList<MetadataReference>? additionalReferences = null)
    {
        var effectiveTfm = targetFramework;
        if (string.IsNullOrWhiteSpace(effectiveTfm) && additionalReferences is { Count: > 0 })
        {
            var (hasCoreLibRef, modernTfm) = InspectAdditionalReferences(additionalReferences);
            if (hasCoreLibRef)
            {
                return ReferenceCache.GetOrAdd("__platform__", static _ => ExportAccessWidening.PlatformReferences().ToArray());
            }

            effectiveTfm = modernTfm;
        }

        var key = string.IsNullOrWhiteSpace(effectiveTfm) ? string.Empty : effectiveTfm.Trim();
        return ReferenceCache.GetOrAdd(key, static k =>
            ExportStubReferences.GetTargetFrameworkReferences(out _, string.IsNullOrEmpty(k) ? null : k).ToArray());
    }

    private static (bool HasPrivateCoreLib, string? ModernTfm) InspectAdditionalReferences(
        IReadOnlyList<MetadataReference> additionalReferences)
    {
        var hasCoreLib = false;
        Version? highestModern = null;
        foreach (var reference in additionalReferences)
        {
            if (reference is CompilationReference compRef)
            {
                foreach (var asmName in compRef.Compilation.ReferencedAssemblyNames)
                {
                    if (asmName.Name == "System.Private.CoreLib")
                    {
                        hasCoreLib = true;
                    }

                    if (asmName.Name is "System.Runtime" or "System.Private.CoreLib" && asmName.Version.Major >= 5)
                    {
                        if (highestModern is null || asmName.Version > highestModern)
                        {
                            highestModern = asmName.Version;
                        }
                    }
                }
            }
            else if (reference is PortableExecutableReference peRef)
            {
                if (peRef.FilePath is { Length: > 0 } path && File.Exists(path))
                {
                    try
                    {
                        using var stream = File.OpenRead(path);
                        using var pe = new PEReader(stream);
                        if (pe.HasMetadata)
                        {
                            var reader = pe.GetMetadataReader();
                            var (core, ver) = ReadRuntimeRefs(reader);
                            hasCoreLib |= core;
                            if (ver is not null && (highestModern is null || ver > highestModern))
                            {
                                highestModern = ver;
                            }
                        }
                    }
                    catch (Exception ex) when (ex is IOException or UnauthorizedAccessException or BadImageFormatException)
                    {
                    }
                }
                else
                {
                    try
                    {
                        if (peRef.GetMetadata() is AssemblyMetadata asmMeta)
                        {
                            foreach (var mod in asmMeta.GetModules())
                            {
                                var (core, ver) = ReadRuntimeRefs(mod.GetMetadataReader());
                                hasCoreLib |= core;
                                if (ver is not null && (highestModern is null || ver > highestModern))
                                {
                                    highestModern = ver;
                                }
                            }
                        }
                    }
                    catch (Exception ex) when (ex is InvalidOperationException or BadImageFormatException)
                    {
                    }
                }
            }
        }

        return (hasCoreLib, highestModern is not null ? $"net{highestModern.Major}.0" : null);
    }

    private static (bool HasCoreLib, Version? HighestModern) ReadRuntimeRefs(MetadataReader reader)
    {
        var hasCoreLib = false;
        Version? highest = null;
        foreach (var handle in reader.AssemblyReferences)
        {
            var asmRef = reader.GetAssemblyReference(handle);
            var name = reader.GetString(asmRef.Name);
            if (name == "System.Private.CoreLib")
            {
                hasCoreLib = true;
            }

            if (name is "System.Runtime" or "System.Private.CoreLib" && asmRef.Version.Major >= 5)
            {
                if (highest is null || asmRef.Version > highest)
                {
                    highest = asmRef.Version;
                }
            }
        }

        return (hasCoreLib, highest);
    }

    /// <summary>
    /// 整程序集 Roslyn 实编审计：将全部源文件与引用合并为一个真实程序集并执行 <c>compilation.Emit</c>，
    /// 绝不将 <c>CS0246</c> 等缺失符号错误掩盖为“外部依赖”。
    /// </summary>
    public static WholeAssemblyAuditResult AuditAssembly(
        IReadOnlyDictionary<string, string> sources,
        IReadOnlyList<MetadataReference>? additionalReferences = null,
        bool allowUnsafe = true,
        bool emitPe = true,
        string assemblyName = "DecompiledAudit",
        string? targetFramework = null)
    {
        ArgumentNullException.ThrowIfNull(sources);
        var parse = new CSharpParseOptions(LanguageVersion.Latest);
        var trees = sources
            .OrderBy(pair => pair.Key, StringComparer.Ordinal)
            .Select(pair => CSharpSyntaxTree.ParseText(pair.Value, parse, path: pair.Key))
            .ToArray();
        var baseRefs = ResolveReferences(targetFramework, additionalReferences);
        var refs = additionalReferences is { Count: > 0 }
            ? baseRefs.Concat(additionalReferences).ToArray()
            : baseRefs;
        var compilation = CSharpCompilation.Create(
            assemblyName,
            trees,
            refs,
            new CSharpCompilationOptions(
                OutputKind.DynamicallyLinkedLibrary,
                optimizationLevel: OptimizationLevel.Release,
                deterministic: true,
                allowUnsafe: allowUnsafe));

        compilation = IntrinsicSupportSource.BindTarget(compilation);
        IEnumerable<Diagnostic> diagnostics;
        byte[]? peBytes = null;
        bool emitSucceeded;
        if (emitPe)
        {
            using var peStream = new MemoryStream();
            var emitResult = compilation.Emit(peStream);
            emitSucceeded = emitResult.Success;
            diagnostics = emitResult.Diagnostics;
            if (emitSucceeded)
            {
                peBytes = peStream.ToArray();
            }
        }
        else
        {
            diagnostics = compilation.GetDiagnostics();
            emitSucceeded = !diagnostics.Any(d => d.Severity == DiagnosticSeverity.Error);
        }

        var errors = diagnostics
            .Where(diagnostic => diagnostic.Severity == DiagnosticSeverity.Error)
            .Select(diagnostic =>
            {
                var lineSpan = diagnostic.Location == Location.None
                    ? default
                    : diagnostic.Location.GetLineSpan();
                return new CSharpCompilationIssue(
                    diagnostic.Id,
                    diagnostic.GetMessage(CultureInfo.InvariantCulture),
                    lineSpan.StartLinePosition.Line + 1,
                    lineSpan.StartLinePosition.Character + 1,
                    IsExternalDependency: false,
                    FilePath: lineSpan.Path ?? string.Empty);
            })
            .OrderBy(issue => issue.FilePath, StringComparer.Ordinal)
            .ThenBy(issue => issue.Line)
            .ThenBy(issue => issue.Column)
            .ThenBy(issue => issue.Id, StringComparer.Ordinal)
            .ToArray();

        return new WholeAssemblyAuditResult(emitSucceeded && errors.Length == 0, errors, peBytes);
    }

    public static IReadOnlyList<CSharpCompilationIssue> Analyze(
        string source,
        string intrinsicSupport,
        string? targetFramework = null)
    {
        var parse = new CSharpParseOptions(LanguageVersion.Latest);
        var trees = new[]
        {
            CSharpSyntaxTree.ParseText(source, parse, path: "method.cs"),
            CSharpSyntaxTree.ParseText(
                intrinsicSupport,
                parse,
                path: "Il2CppIntrinsics.g.cs")
        };
        var compilation = CSharpCompilation.Create(
            "Il2CppAudit",
            trees,
            ResolveReferences(targetFramework),
            new CSharpCompilationOptions(
                OutputKind.DynamicallyLinkedLibrary,
                optimizationLevel: OptimizationLevel.Release,
                deterministic: true,
                allowUnsafe: true,
                nullableContextOptions: NullableContextOptions.Disable));
        return IntrinsicSupportSource.BindTarget(compilation).GetDiagnostics()
            .Where(diagnostic => diagnostic.Severity == DiagnosticSeverity.Error)
            .Select(diagnostic =>
            {
                var lineSpan = diagnostic.Location == Location.None
                    ? default
                    : diagnostic.Location.GetLineSpan();
                var position = lineSpan.StartLinePosition;
                return new CSharpCompilationIssue(
                    diagnostic.Id,
                    diagnostic.GetMessage(CultureInfo.InvariantCulture),
                    position.Line + 1,
                    position.Character + 1,
                    ExternalDependencyDiagnostics.Contains(diagnostic.Id),
                    lineSpan.Path ?? string.Empty);
            })
            .OrderBy(issue => issue.Line)
            .ThenBy(issue => issue.Column)
            .ThenBy(issue => issue.Id, StringComparer.Ordinal)
            .ToArray();
    }

    public static bool IsStructurallyClean(
        string source,
        string intrinsicSupport,
        string? targetFramework = null) =>
        Analyze(source, intrinsicSupport, targetFramework).All(issue => issue.IsExternalDependency);
}
