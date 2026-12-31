using System.Collections.Immutable;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

public static partial class ExportStubReferences
{
    /// <summary>
    /// 目标 SDK 引用包（优先 netstandard2.1，与导出 .csproj / 磁盘 dotnet build 对齐）。
    /// </summary>
    internal static List<MetadataReference> GetTargetFrameworkReferences(
        out string targetFramework,
        string? requestedTargetFramework = null)
    {
        if (TryLoadSdkReferencePack(out targetFramework, requestedTargetFramework) is { Count: > 0 } sdkPack)
        {
            var references = new List<MetadataReference>(sdkPack);
            ExportUnsafeReference.AddToTarget(targetFramework, references);
            return references;
        }

        targetFramework = $"net{Environment.Version.Major}.0";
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
            bool includeStubReference,
            DiagnosticBag? diagnostics = null)
        {
            _targetFrameworkReferences = targetFrameworkReferences;
            _stubsCompilation = stubsCompilation;
            _stubDllOutputPath = stubDllOutputPath;
            _emittedToDisk = emittedToDisk;
            _includeStubReference = includeStubReference;
            Diagnostics = diagnostics ?? new DiagnosticBag();
        }

        public DiagnosticBag Diagnostics { get; }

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
            IReadOnlyList<MetadataReference>? extraPeerReferences = null,
            string assemblyName = "export_stub_probe")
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

                var probeCompilation = IntrinsicSupportSource.BindTarget(
                    CSharpCompilation.Create(
                        assemblyName,
                        exportedAndCompanionTrees,
                        compileRefs,
                        new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true, concurrentBuild: true)));

                var stubAssemblyName = _stubsCompilation.AssemblyName ?? "Il2CppStubs";
                var plan = TargetSymbolCatalog.CollectInaccessibleStubSymbols(probeCompilation, stubAssemblyName);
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
                _stubsCompilation = SanitizeAndEmitStubAssembly(updated, _stubDllOutputPath, out var emitted, Diagnostics);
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
        Func<MetadataTypeMembers, bool>? excludePeerExported = null,
        DiagnosticBag? diagnostics = null)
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

        var rootImages = model.Images.Where(image => string.Equals(image.Name, targetAssemblyName, StringComparison.OrdinalIgnoreCase)
                || string.Equals(Path.GetFileNameWithoutExtension(image.Name), targetAssemblyName, StringComparison.OrdinalIgnoreCase))
            .Select(image => image.Name).ToHashSet(StringComparer.OrdinalIgnoreCase);
        if (rootImages.Count == 1 && FindDependentAssemblies(model, rootImages) is { Count: > 0 } consumers)
        {
            var alreadyExcluded = excludePeerExported;
            var consumerTypes = model.Images.Where(image => consumers.Contains(image.AssemblyIndex))
                .SelectMany(image => Enumerable.Range(image.TypeStart, image.TypeCount)).ToHashSet();
            excludePeerExported = type => consumerTypes.Contains(type.Index) || alreadyExcluded?.Invoke(type) == true;
        }
        return BuildSessionCore(model, emitter, exported, out companions, friendImages, stubDllOutputPath, excludePeerExported, diagnostics);
    }

    public static StubAssemblySession BuildSharedStubSession(
        MetadataMemberModel model,
        CSharpTypeShellEmitter emitter,
        IReadOnlyCollection<string> exportedImageNames,
        IReadOnlyDictionary<int, ImmutableHashSet<string>>? friendAssemblies,
        string? stubDllOutputPath,
        DiagnosticBag? diagnostics = null)
    {
        ArgumentNullException.ThrowIfNull(exportedImageNames);
        var exportedSet = new HashSet<string>(exportedImageNames, StringComparer.OrdinalIgnoreCase);
        var consumers = FindDependentAssemblies(model, exportedSet);
        var excludedImageIndices = model.Images
            .Where(img => exportedSet.Contains(img.Name) || consumers.Contains(img.AssemblyIndex))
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
        bool ExcludedFromStubs(MetadataTypeMembers type) =>
            typeToImage.TryGetValue(type.Index, out var imgIdx) && excludedImageIndices.Contains(imgIdx);

        return BuildSessionCore(
            model,
            emitter,
            exported: _ => false,
            out _,
            friendImages,
            stubDllOutputPath,
            excludePeerExported: ExcludedFromStubs,
            diagnostics);
    }

    // 仅导出部分工程时，仍有其他工程继承本批导出的类型。它们不是依赖，
    // 若也放进先编译的外部桩库，就会反向引用尚未构建的导出工程。
    internal static HashSet<int> FindDependentAssemblies(MetadataMemberModel model, HashSet<string> exported)
    {
        var graph = model.AssemblyReferences;
        if (graph.IsEmpty)
        {
            return [];
        }

        var roots = model.Images.Where(i => exported.Contains(i.Name)).Select(i => i.AssemblyIndex).ToHashSet();
        var dependencies = new HashSet<int>(roots);
        var pending = new Queue<int>(roots);
        while (pending.TryDequeue(out var current))
        {
            if (graph.TryGetValue(current, out var targets))
            {
                foreach (var target in targets)
                {
                    if (dependencies.Add(target))
                    {
                        pending.Enqueue(target);
                    }
                }
            }
        }

        var consumers = new HashSet<int>(roots);
        while (true)
        {
            var before = consumers.Count;
            foreach (var (assembly, targets) in graph)
            {
                if (!dependencies.Contains(assembly) && targets.Any(consumers.Contains))
                {
                    consumers.Add(assembly);
                }
            }

            if (before == consumers.Count)
            {
                consumers.ExceptWith(roots);
                return consumers;
            }
        }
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
        var stubAssemblyName = stubsCompilation.AssemblyName ?? "Il2CppStubs";
        foreach (var tree in stubsCompilation.SyntaxTrees)
        {
            if (!relevantTopLevelNames.Contains(tree.FilePath))
            {
                continue;
            }

            var model = stubsCompilation.GetSemanticModel(tree);
            var rewriter = new SelectiveStubVisibilityRewriter(model, plan, stubAssemblyName);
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

    private sealed class SelectiveStubVisibilityRewriter(SemanticModel model, StubVisibilityPlan plan, string stubAssemblyName) : CSharpSyntaxRewriter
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
                && CanWidenStubMember(method, stubAssemblyName)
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
            var canWiden = CanWidenStubMember(prop, stubAssemblyName);
            if (canWiden
                && prop.DeclaredAccessibility != Accessibility.Public
                && plan.MembersToPublic.Contains((ownerKey, prop.Name)))
            {
                ModifiedCount++;
                visited = (PropertyDeclarationSyntax)MakePublic(visited);
            }

            if (canWiden && visited.AccessorList is { } list)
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

        public override SyntaxNode? VisitIndexerDeclaration(IndexerDeclarationSyntax node)
        {
            var visited = (IndexerDeclarationSyntax)base.VisitIndexerDeclaration(node)!;
            if (node.ExplicitInterfaceSpecifier is not null)
            {
                return visited;
            }

            if (model.GetDeclaredSymbol(node) is not IPropertySymbol prop || prop.ContainingType is null)
            {
                return visited;
            }

            var ownerKey = TargetSymbolCatalog.MetadataKey(prop.ContainingType);
            var canWiden = CanWidenStubMember(prop, stubAssemblyName);
            if (canWiden
                && prop.DeclaredAccessibility != Accessibility.Public
                && plan.MembersToPublic.Contains((ownerKey, prop.Name)))
            {
                ModifiedCount++;
                visited = (IndexerDeclarationSyntax)MakePublic(visited);
            }

            if (canWiden && visited.AccessorList is { } list)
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
            }

            return visited;
        }

        public override SyntaxNode? VisitEventDeclaration(EventDeclarationSyntax node)
        {
            var visited = (EventDeclarationSyntax)base.VisitEventDeclaration(node)!;
            if (node.ExplicitInterfaceSpecifier is not null)
            {
                return visited;
            }

            if (model.GetDeclaredSymbol(node) is IEventSymbol ev
                && ev.ContainingType is not null
                && CanWidenStubMember(ev, stubAssemblyName)
                && ev.DeclaredAccessibility != Accessibility.Public
                && plan.MembersToPublic.Contains((TargetSymbolCatalog.MetadataKey(ev.ContainingType), ev.Name)))
            {
                ModifiedCount++;
                return MakePublic(visited);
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
                    && CanWidenStubMember(ev, stubAssemblyName)
                    && ev.DeclaredAccessibility != Accessibility.Public
                    && plan.MembersToPublic.Contains((TargetSymbolCatalog.MetadataKey(ev.ContainingType), ev.Name)))
                {
                    ModifiedCount++;
                    return MakePublic(visited);
                }
            }

            return visited;
        }

        private static bool CanWidenStubMember(ISymbol symbol, string stubAssemblyName)
        {
            if (!symbol.IsOverride)
            {
                return true;
            }

            var current = symbol.OriginalDefinition;
            while (true)
            {
                ISymbol? next = current switch
                {
                    IMethodSymbol method => method.OverriddenMethod,
                    IPropertySymbol property => property.OverriddenProperty,
                    IEventSymbol @event => @event.OverriddenEvent,
                    _ => null
                };
                if (next is null)
                {
                    return !current.IsOverride
                        && string.Equals(current.ContainingAssembly?.Name, stubAssemblyName, StringComparison.Ordinal);
                }

                current = next.OriginalDefinition;
            }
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
