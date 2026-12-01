using System.Globalization;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Khymics.Decompiler.Emit;

public sealed record CSharpSyntaxIssue(
    string Id,
    string Message,
    int Line,
    int Column);

public static class CSharpSyntaxAudit
{
    public static IReadOnlyList<CSharpSyntaxIssue> Analyze(string source)
    {
        var tree = CSharpSyntaxTree.ParseText(
            source,
            new CSharpParseOptions(LanguageVersion.Latest));
        return tree.GetDiagnostics()
            .Where(diagnostic => diagnostic.Severity == DiagnosticSeverity.Error)
            .Select(diagnostic =>
            {
                var position = diagnostic.Location.GetLineSpan().StartLinePosition;
                return new CSharpSyntaxIssue(
                    diagnostic.Id,
                    diagnostic.GetMessage(CultureInfo.InvariantCulture),
                    position.Line + 1,
                    position.Character + 1);
            })
            .OrderBy(issue => issue.Line)
            .ThenBy(issue => issue.Column)
            .ThenBy(issue => issue.Id, StringComparer.Ordinal)
            .ToArray();
    }
}
