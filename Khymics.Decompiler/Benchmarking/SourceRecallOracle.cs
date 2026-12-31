using Khymics.Decompiler.Model;
using Khymics.Decompiler.Verification;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Benchmarking;

public sealed record EmittedMethodArtifact(MethodKey Method, string Source);

/// <summary>单方法语义保真度比对报告（区分重载签名、控制流结构、调用集合与字面量集合）。</summary>
public sealed record SemanticFidelityReport(
    int MatchedParameterCount,
    double CallRecall,
    double StringRecall,
    IReadOnlyDictionary<string, int> ControlGaps,
    bool HasUnfoldedIntrinsics);

public static class SourceRecallOracle
{
    private static readonly string[] ControlNames =
        ["if", "for", "foreach", "while", "switch", "return", "throw", "try"];

    private static readonly string[] ExtendedControlNames =
        ["if", "for", "foreach", "while", "switch", "return", "throw", "try", "catch", "finally", "lock", "using", "await", "yield"];

    private static readonly HashSet<string> IgnoredCalls = new(StringComparer.Ordinal)
    {
        "Read",
        "Write",
        "Part",
        "WithPart",
        "AddressOf"
    };

    public static SourceRecallMetrics Measure(
        string game,
        string referenceRoot,
        IEnumerable<EmittedMethodArtifact> emitted)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(game);
        ArgumentException.ThrowIfNullOrWhiteSpace(referenceRoot);
        ArgumentNullException.ThrowIfNull(emitted);
        var reference = ReadReference(referenceRoot);
        var paired = 0;
        var sourceCalls = 0;
        var missingCalls = 0;
        var sourceStrings = 0;
        var missingStrings = 0;
        var controlGaps = ControlNames.ToDictionary(
            name => name,
            _ => 0,
            StringComparer.Ordinal);

        foreach (var artifact in emitted.OrderBy(
                     item => item.Method.ToString(),
                     StringComparer.Ordinal))
        {
            var key = (
                OwnerKey(artifact.Method.DeclaringType),
                artifact.Method.Name);
            if (!reference.TryGetValue(key, out var overloads) || overloads.Count == 0)
            {
                continue;
            }

            var actualRoot = ParseRoot(artifact.Source);
            var actual = Skeleton(actualRoot);
            var actualParams = ExtractEmittedParameterTypes(actualRoot);
            var expected = SelectOverload(overloads, actualParams);
            if (expected is null)
            {
                continue;
            }

            paired++;
            sourceCalls += expected.Calls.Count;
            missingCalls += expected.Calls.Count(call => !actual.Calls.Contains(call));
            sourceStrings += expected.Strings.Count;
            missingStrings += expected.Strings.Count(value => !actual.Strings.Contains(value));
            foreach (var control in ControlNames)
            {
                controlGaps[control] += Math.Max(
                    0,
                    expected.Control.GetValueOrDefault(control)
                    - actual.Control.GetValueOrDefault(control));
            }
        }

        return new SourceRecallMetrics(
            game,
            paired,
            sourceCalls,
            missingCalls,
            sourceCalls == 0 ? 0 : 1 - (double)missingCalls / sourceCalls,
            sourceStrings == 0 ? 0 : 1 - (double)missingStrings / sourceStrings,
            controlGaps,
            sourceStrings,
            missingStrings);
    }

    /// <summary>对单段参考源码与反编译源码做细粒度语义保真度对比。</summary>
    public static SemanticFidelityReport CompareSemanticFidelity(string referenceSource, string decompiledSource)
    {
        var refRoot = ParseRoot(referenceSource);
        var decRoot = ParseRoot(decompiledSource);
        var expected = Skeleton(refRoot);
        var actual = Skeleton(decRoot);
        var refParams = refRoot.DescendantNodes().OfType<BaseMethodDeclarationSyntax>().FirstOrDefault()?.ParameterList.Parameters.Count ?? 0;
        var decParams = decRoot.DescendantNodes().OfType<BaseMethodDeclarationSyntax>().FirstOrDefault()?.ParameterList.Parameters.Count ?? 0;
        var callRecall = expected.Calls.Count == 0
            ? 1.0
            : (double)expected.Calls.Count(c => actual.Calls.Contains(c)) / expected.Calls.Count;
        var stringRecall = expected.Strings.Count == 0
            ? 1.0
            : (double)expected.Strings.Count(s => actual.Strings.Contains(s)) / expected.Strings.Count;
        var gaps = ExtendedControlNames.ToDictionary(
            name => name,
            name => Math.Max(0, expected.Control.GetValueOrDefault(name) - actual.Control.GetValueOrDefault(name)),
            StringComparer.Ordinal);
        var hasIntrinsics = decompiledSource.Contains("Il2CppIntrinsics.", StringComparison.Ordinal);
        return new SemanticFidelityReport(
            refParams == decParams ? decParams : -1,
            callRecall,
            stringRecall,
            gaps,
            hasIntrinsics);
    }

    private static Dictionary<(string Owner, string Method), List<SourceSkeleton>> ReadReference(
        string root)
    {
        var result = new Dictionary<(string Owner, string Method), List<SourceSkeleton>>();
        foreach (var path in Directory
                     .EnumerateFiles(Path.GetFullPath(root), "*.cs", SearchOption.AllDirectories)
                     .Order(StringComparer.Ordinal))
        {
            var syntax = ParseRoot(File.ReadAllText(path));
            foreach (var method in syntax.DescendantNodes().OfType<BaseMethodDeclarationSyntax>())
            {
                var typeChain = method.Ancestors()
                    .OfType<TypeDeclarationSyntax>()
                    .Reverse()
                    .ToArray();
                if (typeChain.Length == 0)
                {
                    continue;
                }

                var innerType = typeChain[^1].Identifier.ValueText;
                var owner = BuildSyntaxOwnerKey(method, typeChain);
                var name = method switch
                {
                    MethodDeclarationSyntax declaration => declaration.Identifier.ValueText,
                    ConstructorDeclarationSyntax constructor =>
                        constructor.Modifiers.Any(token =>
                            token.IsKind(SyntaxKind.StaticKeyword))
                            ? ".cctor"
                            : constructor.Identifier.ValueText == innerType
                                ? ".ctor"
                            : constructor.Identifier.ValueText,
                    _ => null
                };
                if (string.IsNullOrEmpty(owner) || name is null)
                {
                    continue;
                }

                var key = (owner, name);
                if (!result.TryGetValue(key, out var list))
                {
                    list = [];
                    result[key] = list;
                }

                list.Add(Skeleton(method));
            }
        }

        return result;
    }

    private static SourceSkeleton? SelectOverload(
        List<SourceSkeleton> overloads,
        IReadOnlyList<string> actualParameterTypes)
    {
        if (overloads.Count == 1)
        {
            return overloads[0];
        }

        var arityMatches = overloads
            .Where(item => item.ParameterTypes.Count == actualParameterTypes.Count)
            .ToArray();
        if (arityMatches.Length == 1)
        {
            return arityMatches[0];
        }

        var pool = arityMatches.Length > 0 ? arityMatches : overloads.ToArray();
        return pool
            .OrderByDescending(candidate => ParameterTypeOverlap(candidate.ParameterTypes, actualParameterTypes))
            .FirstOrDefault();
    }

    private static int ParameterTypeOverlap(IReadOnlyList<string> expected, IReadOnlyList<string> actual)
    {
        var count = Math.Min(expected.Count, actual.Count);
        var score = 0;
        for (var i = 0; i < count; i++)
        {
            if (string.Equals(SimpleTypeToken(expected[i]), SimpleTypeToken(actual[i]), StringComparison.OrdinalIgnoreCase))
            {
                score++;
            }
        }

        return score;
    }

    private static string SimpleTypeToken(string text)
    {
        var trimmed = text.Trim();
        var dot = trimmed.LastIndexOf('.');
        return dot >= 0 ? trimmed[(dot + 1)..] : trimmed;
    }

    private static IReadOnlyList<string> ExtractEmittedParameterTypes(CompilationUnitSyntax root) =>
        root.DescendantNodes().OfType<BaseMethodDeclarationSyntax>().FirstOrDefault() is { } decl
            ? decl.ParameterList.Parameters.Select(p => p.Type?.ToString() ?? string.Empty).ToArray()
            : [];

    private static CompilationUnitSyntax ParseRoot(string source) =>
        CSharpSyntaxTree.ParseText(
                source,
                new CSharpParseOptions(LanguageVersion.Latest))
            .GetCompilationUnitRoot();

    private static SourceSkeleton Skeleton(SyntaxNode node)
    {
        var parameterTypes = node is BaseMethodDeclarationSyntax methodDecl
            ? methodDecl.ParameterList.Parameters.Select(p => p.Type?.ToString() ?? string.Empty).ToArray()
            : Array.Empty<string>();
        var calls = node.DescendantNodes()
            .OfType<InvocationExpressionSyntax>()
            .Select(CallName)
            .Where(name => name is not null && !IgnoredCalls.Contains(name))
            .Select(name => name!)
            .ToHashSet(StringComparer.Ordinal);
        var strings = node.DescendantTokens()
            .Where(token => token.IsKind(SyntaxKind.StringLiteralToken))
            .Select(token => token.ValueText)
            .Where(value => value.Length >= 2)
            .ToHashSet(StringComparer.Ordinal);
        var control = new Dictionary<string, int>(StringComparer.Ordinal)
        {
            ["if"] = node.DescendantNodes().OfType<IfStatementSyntax>().Count(),
            ["for"] = node.DescendantNodes().OfType<ForStatementSyntax>().Count(),
            ["foreach"] = node.DescendantNodes().OfType<ForEachStatementSyntax>().Count(),
            ["while"] = node.DescendantNodes().Count(item =>
                item is WhileStatementSyntax or DoStatementSyntax),
            ["switch"] = node.DescendantNodes().OfType<SwitchStatementSyntax>().Count(),
            ["return"] = node.DescendantNodes().OfType<ReturnStatementSyntax>().Count(),
            ["throw"] = node.DescendantNodes().OfType<ThrowStatementSyntax>().Count(),
            ["try"] = node.DescendantNodes().OfType<TryStatementSyntax>().Count(),
            ["catch"] = node.DescendantNodes().OfType<CatchClauseSyntax>().Count(),
            ["finally"] = node.DescendantNodes().OfType<FinallyClauseSyntax>().Count(),
            ["lock"] = node.DescendantNodes().OfType<LockStatementSyntax>().Count(),
            ["using"] = node.DescendantNodes().OfType<UsingStatementSyntax>().Count(),
            ["await"] = node.DescendantNodes().OfType<AwaitExpressionSyntax>().Count(),
            ["yield"] = node.DescendantNodes().OfType<YieldStatementSyntax>().Count()
        };
        return new SourceSkeleton(parameterTypes, calls, strings, control);
    }

    private static string? CallName(InvocationExpressionSyntax invocation) =>
        invocation.Expression switch
        {
            IdentifierNameSyntax identifier => identifier.Identifier.ValueText,
            GenericNameSyntax generic => generic.Identifier.ValueText,
            MemberAccessExpressionSyntax
            {
                Expression: IdentifierNameSyntax { Identifier.ValueText: "Il2CppIntrinsics" }
            } => null,
            MemberAccessExpressionSyntax
            {
                Name: SimpleNameSyntax name
            } => name.Identifier.ValueText,
            MemberBindingExpressionSyntax
            {
                Name: SimpleNameSyntax name
            } => name.Identifier.ValueText,
            _ => null
        };

    private static string BuildSyntaxOwnerKey(
        BaseMethodDeclarationSyntax method,
        TypeDeclarationSyntax[] typeChain)
    {
        var typeParts = typeChain.Select(type =>
        {
            var arity = type.TypeParameterList?.Parameters.Count ?? 0;
            return arity > 0 ? $"{type.Identifier.ValueText}`{arity}" : type.Identifier.ValueText;
        });
        var nsParts = method.Ancestors()
            .OfType<BaseNamespaceDeclarationSyntax>()
            .Reverse()
            .Select(ns => ns.Name.ToString())
            .Where(ns => !string.IsNullOrWhiteSpace(ns));
        var typePath = string.Join(".", typeParts);
        var nsPath = string.Join(".", nsParts);
        return string.IsNullOrEmpty(nsPath) ? typePath : $"{nsPath}.{typePath}";
    }

    private static string OwnerKey(TypeKey declaringType)
    {
        var name = (declaringType.Name ?? string.Empty).Replace('+', '.');
        return string.IsNullOrEmpty(declaringType.Namespace)
            ? name
            : $"{declaringType.Namespace}.{name}";
    }

    private sealed record SourceSkeleton(
        IReadOnlyList<string> ParameterTypes,
        IReadOnlySet<string> Calls,
        IReadOnlySet<string> Strings,
        IReadOnlyDictionary<string, int> Control);
}
