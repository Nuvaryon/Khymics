using System.Globalization;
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
    private static readonly Lazy<IReadOnlyList<MetadataReference>> References =
        new(() => PlatformReferences().ToArray());

    /// <summary>
    /// 整程序集 Roslyn 实编审计：将全部源文件与引用合并为一个真实程序集并执行 <c>compilation.Emit</c>，
    /// 绝不将 <c>CS0246</c> 等缺失符号错误掩盖为“外部依赖”。
    /// </summary>
    public static WholeAssemblyAuditResult AuditAssembly(
        IReadOnlyDictionary<string, string> sources,
        IReadOnlyList<MetadataReference>? additionalReferences = null,
        bool allowUnsafe = true,
        bool emitPe = true,
        string assemblyName = "DecompiledAudit")
    {
        ArgumentNullException.ThrowIfNull(sources);
        var parse = new CSharpParseOptions(LanguageVersion.Latest);
        var trees = sources
            .OrderBy(pair => pair.Key, StringComparer.Ordinal)
            .Select(pair => CSharpSyntaxTree.ParseText(pair.Value, parse, path: pair.Key))
            .ToArray();
        var refs = additionalReferences is { Count: > 0 }
            ? References.Value.Concat(additionalReferences).ToArray()
            : References.Value;
        var compilation = CSharpCompilation.Create(
            assemblyName,
            trees,
            refs,
            new CSharpCompilationOptions(
                OutputKind.DynamicallyLinkedLibrary,
                optimizationLevel: OptimizationLevel.Release,
                deterministic: true,
                allowUnsafe: allowUnsafe));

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
        string intrinsicSupport)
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
            References.Value,
            new CSharpCompilationOptions(
                OutputKind.DynamicallyLinkedLibrary,
                optimizationLevel: OptimizationLevel.Release,
                deterministic: true,
                allowUnsafe: true,
                nullableContextOptions: NullableContextOptions.Disable));
        return compilation.GetDiagnostics()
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
        string intrinsicSupport) =>
        Analyze(source, intrinsicSupport).All(issue => issue.IsExternalDependency);

    private static IEnumerable<MetadataReference> PlatformReferences()
    {
        var trusted = AppContext.GetData("TRUSTED_PLATFORM_ASSEMBLIES") as string;
        if (string.IsNullOrWhiteSpace(trusted))
        {
            return [
                MetadataReference.CreateFromFile(typeof(object).Assembly.Location)
            ];
        }

        return trusted.Split(Path.PathSeparator)
            .Distinct(StringComparer.Ordinal)
            .Where(path =>
            {
                var name = Path.GetFileNameWithoutExtension(path);
                return name is "mscorlib" or "netstandard" or "System"
                    || name.StartsWith("System.", StringComparison.Ordinal);
            })
            .Order(StringComparer.Ordinal)
            .Select(path => MetadataReference.CreateFromFile(path));
    }
}
