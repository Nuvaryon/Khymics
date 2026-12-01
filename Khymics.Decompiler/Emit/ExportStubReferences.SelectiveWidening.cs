using System.Collections.Immutable;
using Khymics.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

public static partial class ExportStubReferences
{
    /// <summary>
    /// 目标 SDK 引用包（优先 netstandard2.1，与导出 .csproj / 磁盘 dotnet build 对齐）。
    /// </summary>
    internal static List<MetadataReference> GetTargetFrameworkReferences(out string targetFramework)
    {
        if (TryLoadSdkReferencePack(out targetFramework) is { Count: > 0 } sdkPack)
        {
            return new List<MetadataReference>(sdkPack);
        }

        return ExportAccessWidening.PlatformReferences();
    }

    /// <summary>
    /// 持有外部依赖存根编译上下文的会话对象，支持方案 A（全程序集引用集合驱动的精确存根可见性放宽）
    /// 与磁盘 <c>Refs/Il2CppStubs.dll</c> 同步重发射。
    /// </summary>
    public sealed class StubAssemblySession
    {
        private readonly List<MetadataReference> _targetFrameworkReferences;
        private readonly string? _stubDllOutputPath;
        private CSharpCompilation _stubsCompilation;
        private bool _emittedToDisk;
        private bool _includeStubReference;

        internal StubAssemblySession(
            List<MetadataReference> targetFrameworkReferences,
            CSharpCompilation stubsCompilation,
            string? stubDllOutputPath,
            bool emittedToDisk,
            bool includeStubReference)
        {
            _targetFrameworkReferences = targetFrameworkReferences;
            _stubsCompilation = stubsCompilation;
            _stubDllOutputPath = stubDllOutputPath;
            _emittedToDisk = emittedToDisk;
            _includeStubReference = includeStubReference;
        }

        public bool EmittedToDisk => _emittedToDisk;

        public CSharpCompilation StubsCompilation => _stubsCompilation;

        public List<MetadataReference> References
        {
            get
            {
                var list = new List<MetadataReference>(_targetFrameworkReferences.Count + 1);
                list.AddRange(_targetFrameworkReferences);
                if (_includeStubReference)
                {
                    list.Add(_stubsCompilation.ToMetadataReference());
                }

                return list;
            }
        }

        /// <summary>
        /// 方案 A 核心：扫描 <paramref name="exportedAndCompanionTrees"/> 编译诊断中实际引用到的、
        /// 位于 <c>Il2CppStubs</c> 内的不可访问/只读阻塞成员，仅对这些被引用成员（及其外层类型与覆写链/签名依赖类型）
        /// 精确放宽可见性，并同步重发射内存引用与磁盘 <c>Il2CppStubs.dll</c>。
        /// </summary>
        public int ApplySelectiveVisibilityWidening(
            IReadOnlyList<SyntaxTree> exportedAndCompanionTrees,
            IReadOnlyList<MetadataReference>? extraPeerReferences = null)
        {
            ArgumentNullException.ThrowIfNull(exportedAndCompanionTrees);
            if (!_includeStubReference || exportedAndCompanionTrees.Count == 0 || _stubsCompilation.SyntaxTrees.Length == 0)
            {
                return 0;
            }

            var totalWidened = 0;
            for (var round = 0; round < 3; round++)
            {
                var compileRefs = References;
                if (extraPeerReferences is { Count: > 0 })
                {
                    compileRefs.AddRange(extraPeerReferences);
                }

                var probeCompilation = CSharpCompilation.Create(
                    "export_stub_probe",
                    exportedAndCompanionTrees,
                    compileRefs,
                    new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true, concurrentBuild: true));

                var plan = TargetSymbolCatalog.CollectInaccessibleStubSymbols(probeCompilation, "Il2CppStubs");
                if (plan.IsEmpty)
                {
                    break;
                }

                var updated = RewriteStubsForPlan(_stubsCompilation, plan, out var modifiedCount);
                if (modifiedCount == 0)
                {
                    break;
                }

                totalWidened += modifiedCount;
                _stubsCompilation = SanitizeAndEmitStubAssembly(updated, _stubDllOutputPath, out var emitted);
                if (!string.IsNullOrWhiteSpace(_stubDllOutputPath))
                {
                    _emittedToDisk = emitted;
                }
            }

            return totalWidened;
        }
    }

    public static StubAssemblySession BuildStubSession(
        MetadataMemberModel model,
        CSharpTypeShellEmitter emitter,
        Func<MetadataTypeMembers, bool> exported,
        out List<SyntaxTree> companions,
        IReadOnlyDictionary<int, ImmutableHashSet<string>>? friendAssemblies,
        string targetAssemblyName,
        string? stubDllOutputPath,
        Func<MetadataTypeMembers, bool>? excludePeerExported = null)
    {
        HashSet<int>? friendImages = null;
        if (friendAssemblies is not null && !string.IsNullOrEmpty(targetAssemblyName))
        {
            friendImages = [];
            foreach (var (imageIndex, friends) in friendAssemblies)
            {
                if (FriendAssemblies.Grants(friends, targetAssemblyName))
                {
                    friendImages.Add(imageIndex);
                }
            }
        }

        return BuildSessionCore(model, emitter, exported, out companions, friendImages, stubDllOutputPath, excludePeerExported);
    }

    public static StubAssemblySession BuildSharedStubSession(
        MetadataMemberModel model,
        CSharpTypeShellEmitter emitter,
        IReadOnlyCollection<string> exportedImageNames,
        IReadOnlyDictionary<int, ImmutableHashSet<string>>? friendAssemblies,
        string? stubDllOutputPath)
    {
        ArgumentNullException.ThrowIfNull(exportedImageNames);
        var exportedSet = new HashSet<string>(exportedImageNames, StringComparer.OrdinalIgnoreCase);
        var exportedImageIndices = model.Images
            .Where(img => exportedSet.Contains(img.Name))
            .Select(img => img.Index)
            .ToHashSet();

        HashSet<int>? friendImages = null;
        if (friendAssemblies is not null && exportedImageNames.Count > 0)
        {
            friendImages = [];
            var stems = exportedImageNames.Select(Path.GetFileNameWithoutExtension).Where(s => !string.IsNullOrEmpty(s)).ToArray();
            foreach (var (imageIndex, friends) in friendAssemblies)
            {
                if (stems.Any(stem => FriendAssemblies.Grants(friends, stem!)))
                {
                    friendImages.Add(imageIndex);
                }
            }
        }

        var typeToImage = BuildTypeToImageMap(model);
        bool IsPeerExported(MetadataTypeMembers type) =>
            typeToImage.TryGetValue(type.Index, out var imgIdx) && exportedImageIndices.Contains(imgIdx);

        return BuildSessionCore(
            model,
            emitter,
            exported: _ => false,
            out _,
            friendImages,
            stubDllOutputPath,
            excludePeerExported: IsPeerExported);
    }

    private static CSharpCompilation RewriteStubsForPlan(
        CSharpCompilation stubsCompilation,
        StubVisibilityPlan plan,
        out int modifiedDeclarations)
    {
        modifiedDeclarations = 0;
        var relevantTypeKeys = new HashSet<string>(plan.TypesToPublic, StringComparer.Ordinal);
        foreach (var (t, _) in plan.MembersToPublic)
        {
            relevantTypeKeys.Add(t);
        }

        foreach (var (t, _, _, _) in plan.AccessorsToWiden)
        {
            relevantTypeKeys.Add(t);
        }

        foreach (var (t, _) in plan.FieldsToRemoveReadOnly)
        {
            relevantTypeKeys.Add(t);
        }

        foreach (var (t, _) in plan.PropertiesToAddSetter)
        {
            relevantTypeKeys.Add(t);
        }

        foreach (var t in plan.StructsToRemoveReadOnly)
        {
            relevantTypeKeys.Add(t);
        }

        // 快速筛选：仅解析文件名可能命中相关顶层类型名的树，避免遍历数千棵无关存根语法树。
        var relevantTopLevelNames = new HashSet<string>(StringComparer.Ordinal);
        foreach (var key in relevantTypeKeys)
        {
            var plus = key.IndexOf('+');
            relevantTopLevelNames.Add(plus >= 0 ? key[..plus] : key);
        }

        var current = stubsCompilation;
        foreach (var tree in stubsCompilation.SyntaxTrees)
        {
            if (!relevantTopLevelNames.Contains(tree.FilePath))
            {
                continue;
            }

            var model = stubsCompilation.GetSemanticModel(tree);
            var rewriter = new SelectiveStubVisibilityRewriter(model, plan);
            var root = tree.GetRoot();
            var rewritten = rewriter.Visit(root);
            if (rewritten is not null && !ReferenceEquals(rewritten, root) && rewriter.ModifiedCount > 0)
            {
                modifiedDeclarations += rewriter.ModifiedCount;
                current = current.ReplaceSyntaxTree(tree, tree.WithRootAndOptions(rewritten, tree.Options));
            }
        }

        return current;
    }

    private sealed class SelectiveStubVisibilityRewriter(SemanticModel model, StubVisibilityPlan plan) : CSharpSyntaxRewriter
    {
        public int ModifiedCount { get; private set; }

        public override SyntaxNode? VisitClassDeclaration(ClassDeclarationSyntax node) =>
            RewriteTypeDeclaration(node, (ClassDeclarationSyntax)base.VisitClassDeclaration(node)!);

        public override SyntaxNode? VisitStructDeclaration(StructDeclarationSyntax node)
        {
            var visited = (StructDeclarationSyntax)base.VisitStructDeclaration(node)!;
            var updated = (StructDeclarationSyntax)RewriteTypeDeclaration(node, visited);
            if (model.GetDeclaredSymbol(node) is INamedTypeSymbol sym
                && plan.StructsToRemoveReadOnly.Contains(TargetSymbolCatalog.MetadataKey(sym)))
            {
                var ro = updated.Modifiers.FirstOrDefault(m => m.IsKind(SyntaxKind.ReadOnlyKeyword));
                if (!ro.IsKind(SyntaxKind.None))
                {
                    ModifiedCount++;
                    updated = updated.WithModifiers(updated.Modifiers.Remove(ro));
                }
            }

            return updated;
        }

        public override SyntaxNode? VisitInterfaceDeclaration(InterfaceDeclarationSyntax node) =>
            RewriteTypeDeclaration(node, (InterfaceDeclarationSyntax)base.VisitInterfaceDeclaration(node)!);

        public override SyntaxNode? VisitEnumDeclaration(EnumDeclarationSyntax node)
        {
            var visited = (EnumDeclarationSyntax)base.VisitEnumDeclaration(node)!;
            if (model.GetDeclaredSymbol(node) is INamedTypeSymbol sym
                && sym.DeclaredAccessibility != Accessibility.Public
                && plan.TypesToPublic.Contains(TargetSymbolCatalog.MetadataKey(sym)))
            {
                ModifiedCount++;
                return MakePublic(visited);
            }

            return visited;
        }

        public override SyntaxNode? VisitDelegateDeclaration(DelegateDeclarationSyntax node)
        {
            var visited = (DelegateDeclarationSyntax)base.VisitDelegateDeclaration(node)!;
            if (model.GetDeclaredSymbol(node) is INamedTypeSymbol sym
                && sym.DeclaredAccessibility != Accessibility.Public
                && plan.TypesToPublic.Contains(TargetSymbolCatalog.MetadataKey(sym)))
            {
                ModifiedCount++;
                return MakePublic(visited);
            }

            return visited;
        }

        private TypeDeclarationSyntax RewriteTypeDeclaration(TypeDeclarationSyntax original, TypeDeclarationSyntax visited)
        {
            if (model.GetDeclaredSymbol(original) is INamedTypeSymbol sym
                && sym.DeclaredAccessibility != Accessibility.Public
                && plan.TypesToPublic.Contains(TargetSymbolCatalog.MetadataKey(sym)))
            {
                ModifiedCount++;
                return (TypeDeclarationSyntax)MakePublic(visited);
            }

            return visited;
        }

        public override SyntaxNode? VisitFieldDeclaration(FieldDeclarationSyntax node)
        {
            var visited = (FieldDeclarationSyntax)base.VisitFieldDeclaration(node)!;
            var shouldPublic = false;
            var shouldDropReadOnly = false;
            foreach (var variable in node.Declaration.Variables)
            {
                if (model.GetDeclaredSymbol(variable) is not IFieldSymbol field || field.ContainingType is null)
                {
                    continue;
                }

                var ownerKey = TargetSymbolCatalog.MetadataKey(field.ContainingType);
                if (field.DeclaredAccessibility != Accessibility.Public
                    && plan.MembersToPublic.Contains((ownerKey, field.Name)))
                {
                    shouldPublic = true;
                }

                if (field.IsReadOnly && plan.FieldsToRemoveReadOnly.Contains((ownerKey, field.Name)))
                {
                    shouldDropReadOnly = true;
                }
            }

            if (shouldPublic)
            {
                ModifiedCount++;
                visited = (FieldDeclarationSyntax)MakePublic(visited);
            }

            if (shouldDropReadOnly)
            {
                var ro = visited.Modifiers.FirstOrDefault(m => m.IsKind(SyntaxKind.ReadOnlyKeyword));
                if (!ro.IsKind(SyntaxKind.None))
                {
                    ModifiedCount++;
                    visited = visited.WithModifiers(visited.Modifiers.Remove(ro));
                }
            }

            return visited;
        }

        public override SyntaxNode? VisitMethodDeclaration(MethodDeclarationSyntax node)
        {
            var visited = (MethodDeclarationSyntax)base.VisitMethodDeclaration(node)!;
            if (node.ExplicitInterfaceSpecifier is not null)
            {
                return visited;
            }

            if (model.GetDeclaredSymbol(node) is IMethodSymbol method
                && method.ContainingType is not null
                && !method.IsOverride
                && method.DeclaredAccessibility != Accessibility.Public
                && plan.MembersToPublic.Contains((TargetSymbolCatalog.MetadataKey(method.ContainingType), method.Name)))
            {
                ModifiedCount++;
                return MakePublic(visited);
            }

            return visited;
        }

        public override SyntaxNode? VisitConstructorDeclaration(ConstructorDeclarationSyntax node)
        {
            var visited = (ConstructorDeclarationSyntax)base.VisitConstructorDeclaration(node)!;
            if (node.Modifiers.Any(SyntaxKind.StaticKeyword))
            {
                return visited;
            }

            if (model.GetDeclaredSymbol(node) is IMethodSymbol ctor
                && ctor.ContainingType is not null
                && ctor.DeclaredAccessibility != Accessibility.Public
                && plan.MembersToPublic.Contains((TargetSymbolCatalog.MetadataKey(ctor.ContainingType), ".ctor")))
            {
                ModifiedCount++;
                return MakePublic(visited);
            }

            return visited;
        }

        public override SyntaxNode? VisitPropertyDeclaration(PropertyDeclarationSyntax node)
        {
            var visited = (PropertyDeclarationSyntax)base.VisitPropertyDeclaration(node)!;
            if (node.ExplicitInterfaceSpecifier is not null)
            {
                return visited;
            }

            if (model.GetDeclaredSymbol(node) is not IPropertySymbol prop || prop.ContainingType is null)
            {
                return visited;
            }

            var ownerKey = TargetSymbolCatalog.MetadataKey(prop.ContainingType);
            if (!prop.IsOverride
                && prop.DeclaredAccessibility != Accessibility.Public
                && plan.MembersToPublic.Contains((ownerKey, prop.Name)))
            {
                ModifiedCount++;
                visited = (PropertyDeclarationSyntax)MakePublic(visited);
            }

            if (visited.AccessorList is { } list)
            {
                var widenGet = plan.AccessorsToWiden.Contains((ownerKey, prop.Name, true, false))
                    || plan.AccessorsToWiden.Contains((ownerKey, prop.Name, true, true));
                var widenSet = plan.AccessorsToWiden.Contains((ownerKey, prop.Name, false, true))
                    || plan.AccessorsToWiden.Contains((ownerKey, prop.Name, true, true));
                if (widenGet || widenSet)
                {
                    var accessors = new List<AccessorDeclarationSyntax>(list.Accessors.Count);
                    var anyChanged = false;
                    foreach (var acc in list.Accessors)
                    {
                        var match = (widenGet && acc.IsKind(SyntaxKind.GetAccessorDeclaration))
                            || (widenSet && acc.IsKind(SyntaxKind.SetAccessorDeclaration));
                        if (match && acc.Modifiers.Count > 0)
                        {
                            anyChanged = true;
                            ModifiedCount++;
                            accessors.Add(acc.WithModifiers(default));
                        }
                        else
                        {
                            accessors.Add(acc);
                        }
                    }

                    if (anyChanged)
                    {
                        visited = visited.WithAccessorList(list.WithAccessors(SyntaxFactory.List(accessors)));
                    }
                }

                if (plan.PropertiesToAddSetter.Contains((ownerKey, prop.Name))
                    && !visited.AccessorList!.Accessors.Any(a => a.IsKind(SyntaxKind.SetAccessorDeclaration)))
                {
                    ModifiedCount++;
                    var setter = SyntaxFactory.AccessorDeclaration(SyntaxKind.SetAccessorDeclaration)
                        .WithSemicolonToken(SyntaxFactory.Token(SyntaxKind.SemicolonToken))
                        .WithLeadingTrivia(SyntaxFactory.Space);
                    visited = visited.WithAccessorList(visited.AccessorList.AddAccessors(setter));
                }
            }

            return visited;
        }

        public override SyntaxNode? VisitEventFieldDeclaration(EventFieldDeclarationSyntax node)
        {
            var visited = (EventFieldDeclarationSyntax)base.VisitEventFieldDeclaration(node)!;
            foreach (var variable in node.Declaration.Variables)
            {
                if (model.GetDeclaredSymbol(variable) is IEventSymbol ev
                    && ev.ContainingType is not null
                    && !ev.IsOverride
                    && ev.DeclaredAccessibility != Accessibility.Public
                    && plan.MembersToPublic.Contains((TargetSymbolCatalog.MetadataKey(ev.ContainingType), ev.Name)))
                {
                    ModifiedCount++;
                    return MakePublic(visited);
                }
            }

            return visited;
        }

        private static MemberDeclarationSyntax MakePublic(MemberDeclarationSyntax member)
        {
            var first = member.GetFirstToken();
            var leading = first.LeadingTrivia;
            var cleared = member.ReplaceToken(first, first.WithLeadingTrivia());
            var kept = cleared.Modifiers.Where(token =>
                !token.IsKind(SyntaxKind.PrivateKeyword)
                && !token.IsKind(SyntaxKind.ProtectedKeyword)
                && !token.IsKind(SyntaxKind.InternalKeyword)
                && !token.IsKind(SyntaxKind.PublicKeyword)).ToArray();
            var modifiers = new List<SyntaxToken>(1 + kept.Length)
            {
                SyntaxFactory.Token(SyntaxKind.PublicKeyword).WithTrailingTrivia(SyntaxFactory.Space)
            };
            modifiers.AddRange(kept.Select(token => token.WithoutTrivia().WithTrailingTrivia(SyntaxFactory.Space)));
            var rewritten = cleared.WithModifiers(SyntaxFactory.TokenList(modifiers));
            var head = rewritten.GetFirstToken();
            return rewritten.ReplaceToken(head, head.WithLeadingTrivia(leading));
        }
    }
}
