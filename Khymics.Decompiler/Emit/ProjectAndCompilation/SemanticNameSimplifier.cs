using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// Roslyn <see cref="SemanticModel"/> 驱动的语义等价名称简化器（Phase 4D）：
/// 对已发射的导出语法树进行单遍符号证明简化——仅在 <see cref="SemanticModel.GetSpeculativeSymbolInfo"/>
/// 证明简化后的节点精确绑定到同一 <see cref="ISymbol"/>（零遮挡、零歧义、零新增诊断）时才去掉冗余的
/// <c>global::</c> 与外层命名空间前缀；绝不触碰 <c>namespace</c> 声明头（根治 CS7000）。
/// </summary>
public static class SemanticNameSimplifier
{
    public static int Simplify(
        List<SyntaxTree> trees,
        IReadOnlyList<MetadataReference> references,
        Action<SyntaxTree> onModified,
        string assemblyName = "export_name_simplify")
    {
        ArgumentNullException.ThrowIfNull(trees);
        ArgumentNullException.ThrowIfNull(references);
        ArgumentNullException.ThrowIfNull(onModified);

        if (trees.Count == 0)
        {
            return 0;
        }

        var compilation = IntrinsicSupportSource.BindTarget(
            CSharpCompilation.Create(
                assemblyName,
                trees,
                references,
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true, concurrentBuild: true)),
            trees);

        var totalSimplified = 0;
        for (var i = 0; i < trees.Count; i++)
        {
            var tree = trees[i];
            if (ExportStubReferences.IsCompanion(tree)
                || string.Equals(Path.GetFileName(tree.FilePath), "Il2CppIntrinsics.g.cs", StringComparison.OrdinalIgnoreCase)
                || !compilation.ContainsSyntaxTree(tree))
            {
                continue;
            }

            var model = compilation.GetSemanticModel(tree);
            var root = tree.GetRoot();
            var rewriter = new VerifiedAliasSimplifier(model);
            var rewritten = rewriter.Visit(root);
            if (rewritten is not null && !ReferenceEquals(rewritten, root) && rewriter.SimplifiedCount > 0)
            {
                totalSimplified += rewriter.SimplifiedCount;
                var updated = tree.WithRootAndOptions(rewritten, tree.Options);
                trees[i] = updated;
                onModified(updated);
            }
        }

        return totalSimplified;
    }

    private sealed class VerifiedAliasSimplifier(SemanticModel model) : CSharpSyntaxRewriter
    {
        public int SimplifiedCount { get; private set; }

        public override SyntaxNode? VisitNamespaceDeclaration(NamespaceDeclarationSyntax node) =>
            // 绝不触碰 namespace 头（防 CS7000）
            node.WithMembers(VisitList(node.Members)).WithUsings(VisitList(node.Usings)).WithExterns(VisitList(node.Externs));

        public override SyntaxNode? VisitFileScopedNamespaceDeclaration(FileScopedNamespaceDeclarationSyntax node) =>
            // 绝不触碰 file-scoped namespace 头（防 CS7000）
            node.WithMembers(VisitList(node.Members)).WithUsings(VisitList(node.Usings)).WithExterns(VisitList(node.Externs));

        public override SyntaxNode? VisitUsingDirective(UsingDirectiveSyntax node) =>
            // 不触碰 using 指令
            node;

        public override SyntaxNode? VisitAliasQualifiedName(AliasQualifiedNameSyntax node)
        {
            if (node.Alias.Identifier.ValueText == "global"
                && node.Parent is not NamespaceDeclarationSyntax
                && node.Parent is not FileScopedNamespaceDeclarationSyntax
                && node.Parent is not UsingDirectiveSyntax)
            {
                // 找到包含它的最外层限定名（如 global::System.Collections.Generic.List<int>），按整段做语义等价证明。
                if (node.Parent is QualifiedNameSyntax or MemberAccessExpressionSyntax)
                {
                    return base.VisitAliasQualifiedName(node);
                }

                var originalSymbol = model.GetSymbolInfo(node).Symbol;
                if (originalSymbol is not null && originalSymbol.Kind != SymbolKind.ErrorType)
                {
                    var candidate = node.Name.WithTriviaFrom(node);
                    var speculative = model.GetSpeculativeSymbolInfo(
                        node.SpanStart,
                        candidate,
                        SpeculativeBindingOption.BindAsTypeOrNamespace);
                    if (SymbolEqualityComparer.Default.Equals(originalSymbol, speculative.Symbol))
                    {
                        SimplifiedCount++;
                        return candidate;
                    }
                }
            }

            return base.VisitAliasQualifiedName(node);
        }

        public override SyntaxNode? VisitQualifiedName(QualifiedNameSyntax node)
        {
            if (node.Parent is QualifiedNameSyntax or NamespaceDeclarationSyntax or FileScopedNamespaceDeclarationSyntax or UsingDirectiveSyntax)
            {
                return base.VisitQualifiedName(node);
            }

            if (ContainsGlobalAlias(node))
            {
                var originalSymbol = model.GetSymbolInfo(node).Symbol;
                if (originalSymbol is not null && originalSymbol.Kind != SymbolKind.ErrorType)
                {
                    var stripped = StripGlobalAlias(node).WithTriviaFrom(node);
                    var speculative = model.GetSpeculativeSymbolInfo(
                        node.SpanStart,
                        stripped,
                        SpeculativeBindingOption.BindAsTypeOrNamespace);
                    if (SymbolEqualityComparer.Default.Equals(originalSymbol, speculative.Symbol))
                    {
                        SimplifiedCount++;
                        return stripped;
                    }
                }
            }

            return base.VisitQualifiedName(node);
        }

        private static bool ContainsGlobalAlias(NameSyntax name) => name switch
        {
            AliasQualifiedNameSyntax alias => alias.Alias.Identifier.ValueText == "global",
            QualifiedNameSyntax q => ContainsGlobalAlias(q.Left),
            _ => false
        };

        private static NameSyntax StripGlobalAlias(NameSyntax name) => name switch
        {
            AliasQualifiedNameSyntax alias when alias.Alias.Identifier.ValueText == "global" => alias.Name,
            QualifiedNameSyntax q => q.WithLeft(StripGlobalAlias(q.Left)),
            _ => name
        };
    }
}
