using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 导出的最后一步：让 C# 编译器自己指出导出代码里哪些成员的声明挡住了别处对它的访问，就地放宽声明。
///
/// 机器码里没有访问级别：LTO 把 <c>public bool IsErased =&gt; erased;</c>、<c>public void Init(…)</c> 内联之后，调用方直接读写私有字段、调受保护的方法。
/// 模板认得出的已经折回了公开成员；认不出的（方法体带别的调用、公开成员被裁掉）照机器码写成对私有成员的访问，语义是对的，只是编不过（CS0122 / CS1540 / CS0272）。
/// 这些成员的声明也在这次导出里，把它们放宽到 public 不改变任何运行行为，类型和成员的名字都还在。写只读字段（内联的构造函数）同理去掉 readonly（CS0191 / CS1648），
/// 写只有 get 的自动属性补上 set（CS0200）。
///
/// 判据只来自编译诊断和符号，不看名字：诊断点上绑到的符号在导出源码里有声明才动。
/// 虚方法整条覆写链一起放宽（CS0507）；链根在别的程序集里就不动。放宽之后签名里的类型比成员窄（CS0050 一族）时，那些类型也放宽，所以要多轮。
/// 导出代码引用的引擎和第三方类型这里没有引用，绑不上的地方本来就不会报访问错误，不影响判断。
/// </summary>
public static class ExportAccessWidening
{
    private const int MaxRounds = 6;

    private static readonly HashSet<string> MemberAccess = ["CS0122", "CS1540"];
    private static readonly HashSet<string> Accessor = ["CS0272", "CS0271"];
    private static readonly HashSet<string> ReadOnly = ["CS0191", "CS1648", "CS0192", "CS1649"];
    private static readonly HashSet<string> GetOnly = ["CS0200"];
    private static readonly HashSet<string> Inconsistent = ["CS0050", "CS0051", "CS0052", "CS0053", "CS0054", "CS0055", "CS0056", "CS0057", "CS0058", "CS0059", "CS0060", "CS0061", "CS0065", "CS0703"];

    public static int Apply(string directory, IReadOnlyList<MetadataReference>? references = null, IReadOnlyList<SyntaxTree>? companions = null)
    {
        ArgumentNullException.ThrowIfNull(directory);
        var options = new CSharpParseOptions(LanguageVersion.Latest);
        var trees = Directory.EnumerateFiles(directory, "*.cs", SearchOption.AllDirectories)
            .AsParallel()
            .Select(file => CSharpSyntaxTree.ParseText(File.ReadAllText(file), options, file))
            .ToList();
        if (trees.Count == 0)
        {
            return 0;
        }

        // 同程序集里没导出的类型（按类型过滤的导出）跟着一起编译，放宽也照样改它们的声明，只是不写回。
        trees.AddRange(companions ?? []);
        return Apply(trees, references ?? PlatformReferences(), tree =>
        {
            if (!ExportStubReferences.IsCompanion(tree))
            {
                File.WriteAllText(tree.FilePath, tree.GetRoot().ToFullString());
            }
        });
    }

    public static int Apply(List<SyntaxTree> trees, Action<SyntaxTree> write) => Apply(trees, PlatformReferences(), write);

    /// <summary>对一组语法树做放宽，改过的树交给 <paramref name="write"/>（调用方决定写到哪）。返回改动的声明数。</summary>
    public static int Apply(List<SyntaxTree> trees, IReadOnlyList<MetadataReference> references, Action<SyntaxTree> write)
    {
        ArgumentNullException.ThrowIfNull(trees);
        ArgumentNullException.ThrowIfNull(references);
        ArgumentNullException.ThrowIfNull(write);
        var total = 0;
        var touched = new HashSet<string>(StringComparer.Ordinal);
        var treeIndices = new Dictionary<SyntaxTree, int>(trees.Count);
        for (var i = 0; i < trees.Count; i++)
        {
            treeIndices[trees[i]] = i;
        }

        for (var round = 0; round < MaxRounds; round++)
        {
            var compilation = CSharpCompilation.Create(
                "export",
                trees,
                references,
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true, concurrentBuild: true));
            var plan = new Plan(compilation);
            foreach (var diagnostic in compilation.GetDiagnostics())
            {
                if (diagnostic.Severity == DiagnosticSeverity.Error && diagnostic.Location.SourceTree is { } tree)
                {
                    plan.Note(diagnostic, tree);
                }
            }

            // 引用的桩也是源码：声明在桩里的符号改不到，那是别的程序集。
            var edits = plan.Edits().Where(edit => compilation.ContainsSyntaxTree(edit.Key)).ToList();
            if (edits.Count == 0)
            {
                break;
            }

            total += edits.Sum(edit => edit.Value.Count);
            foreach (var (tree, nodes) in edits)
            {
                // 必须把 Roslyn 传回的 rewritten（已应用子孙节点替换）交给回调，不能传 original，
                // 否则同一轮里外层类型和内层成员同时放宽时，外层替换会把内层成员的放宽冲掉。
                var root = tree.GetRoot().ReplaceNodes(nodes.Keys, (original, rewritten) => nodes[original](rewritten));
                var rewrittenTree = tree.WithRootAndOptions(root, tree.Options);
                var index = treeIndices[tree];
                treeIndices.Remove(tree);
                trees[index] = rewrittenTree;
                treeIndices[rewrittenTree] = index;
                touched.Add(tree.FilePath);
            }
        }

        foreach (var tree in trees.Where(tree => touched.Contains(tree.FilePath)))
        {
            write(tree);
        }

        return total;
    }

    internal static List<MetadataReference> PlatformReferences()
    {
        var references = new List<MetadataReference>();
        if (AppContext.GetData("TRUSTED_PLATFORM_ASSEMBLIES") is string assemblies)
        {
            foreach (var path in assemblies.Split(Path.PathSeparator))
            {
                var name = Path.GetFileNameWithoutExtension(path);
                if (name is "mscorlib" or "netstandard" || name.StartsWith("System.", StringComparison.Ordinal))
                {
                    references.Add(MetadataReference.CreateFromFile(path));
                }
            }
        }

        return references;
    }

    private sealed class Plan(CSharpCompilation compilation)
    {
        private readonly HashSet<ISymbol> _members = new(SymbolEqualityComparer.Default);
        private readonly HashSet<IMethodSymbol> _accessors = new(SymbolEqualityComparer.Default);
        private readonly HashSet<IFieldSymbol> _readonlyFields = new(SymbolEqualityComparer.Default);
        private readonly HashSet<IPropertySymbol> _getOnly = new(SymbolEqualityComparer.Default);
        private readonly HashSet<INamedTypeSymbol> _readonlyStructs = new(SymbolEqualityComparer.Default);
        private readonly Dictionary<SyntaxTree, SemanticModel> _models = [];
        private Dictionary<ISymbol, List<ISymbol>>? _overrides;

        private SemanticModel Model(SyntaxTree tree) =>
            _models.TryGetValue(tree, out var model) ? model : _models[tree] = compilation.GetSemanticModel(tree);

        public void Note(Diagnostic diagnostic, SyntaxTree tree)
        {
            var id = diagnostic.Id;
            if (!MemberAccess.Contains(id) && !Accessor.Contains(id) && !ReadOnly.Contains(id) && !GetOnly.Contains(id) && !Inconsistent.Contains(id))
            {
                return;
            }

            var node = tree.GetRoot().FindNode(diagnostic.Location.SourceSpan, getInnermostNodeForTie: true);
            var model = Model(tree);
            if (Inconsistent.Contains(id))
            {
                NoteSignature(node, model);
                return;
            }

            foreach (var symbol in Bound(node, model))
            {
                if (MemberAccess.Contains(id))
                {
                    AddMember(symbol);
                }
                else if (Accessor.Contains(id) && symbol is IPropertySymbol property)
                {
                    // 这个诊断只说读或写够不着：哪个访问器没写 public 就放宽哪个，写的那个有 private 时读不必动。
                    if (id == "CS0272" && property.SetMethod is { } setter)
                    {
                        _accessors.Add(setter);
                    }
                    else if (id == "CS0271" && property.GetMethod is { } getter)
                    {
                        _accessors.Add(getter);
                    }
                }
                else if (ReadOnly.Contains(id) && symbol is IFieldSymbol { IsReadOnly: true } field)
                {
                    _readonlyFields.Add(field);
                }
                else if (GetOnly.Contains(id) && symbol is IPropertySymbol { SetMethod: null } readable)
                {
                    _getOnly.Add(readable);
                }
            }
        }

        private static IEnumerable<ISymbol> Bound(SyntaxNode node, SemanticModel model)
        {
            for (SyntaxNode? current = node; current is not null and not StatementSyntax and not MemberDeclarationSyntax; current = current.Parent)
            {
                var info = model.GetSymbolInfo(current);
                if (info.Symbol is { } symbol)
                {
                    return [symbol];
                }

                if (!info.CandidateSymbols.IsDefaultOrEmpty)
                {
                    return info.CandidateSymbols;
                }

                // 类型名上的访问错误：GetSymbolInfo 也给候选；别的节点继续往上找。
                if (current is NameSyntax && model.GetTypeInfo(current).Type is { TypeKind: not TypeKind.Error } type)
                {
                    return [type];
                }

                // 表达式里 `Outer.PrivateNested` 绑不出候选：按左边的类型和名字找成员。
                if (current is MemberAccessExpressionSyntax { Expression: var left, Name: var name }
                    && (model.GetSymbolInfo(left).Symbol as ITypeSymbol ?? model.GetTypeInfo(left).Type) is { TypeKind: not TypeKind.Error } owner
                    && MembersNamed(owner, name.Identifier.ValueText) is { Count: > 0 } members)
                {
                    return members;
                }
            }

            return [];
        }

        private static List<ISymbol> MembersNamed(ITypeSymbol owner, string name) =>
            TargetSymbolCatalog.MembersNamedIncludingConstraints(owner, name);

        private void AddMember(ISymbol symbol)
        {
            switch (symbol)
            {
                case IMethodSymbol { MethodKind: MethodKind.ExplicitInterfaceImplementation }:
                case IMethodSymbol { ExplicitInterfaceImplementations.IsDefaultOrEmpty: false }:
                case IPropertySymbol { ExplicitInterfaceImplementations.IsDefaultOrEmpty: false }:
                case IEventSymbol { ExplicitInterfaceImplementations.IsDefaultOrEmpty: false }:
                    // 显式接口实现不能加访问修饰符（CS0106）。
                    break;
                case IMethodSymbol { AssociatedSymbol: { } associated } accessor:
                    AddMember(associated);
                    _accessors.Add(accessor);
                    break;
                case IMethodSymbol { MethodKind: MethodKind.Constructor or MethodKind.Ordinary or MethodKind.Conversion or MethodKind.UserDefinedOperator } method:
                    AddHierarchy(method.OriginalDefinition);
                    break;
                case IPropertySymbol or IEventSymbol:
                    AddHierarchy(symbol.OriginalDefinition);
                    break;
                case IFieldSymbol field:
                    _members.Add(field.OriginalDefinition);
                    AddContaining(field.ContainingType);
                    break;
                case INamedTypeSymbol type:
                    AddType(type.OriginalDefinition);
                    break;
            }
        }

        private void AddType(INamedTypeSymbol type)
        {
            if (!type.DeclaringSyntaxReferences.IsDefaultOrEmpty && type.ContainingAssembly.Equals(compilation.Assembly, SymbolEqualityComparer.Default))
            {
                _members.Add(type);
                AddContaining(type.ContainingType);
            }
        }

        private void AddContaining(INamedTypeSymbol? type)
        {
            for (var current = type; current is not null; current = current.ContainingType)
            {
                if (!current.DeclaringSyntaxReferences.IsDefaultOrEmpty && current.DeclaredAccessibility != Accessibility.Public)
                {
                    _members.Add(current.OriginalDefinition);
                }
            }
        }

        /// <summary>虚成员连同整条覆写链：覆写不能改访问级别。链根不在这次导出里（覆写的是引擎 / 第三方的成员）就动不了。</summary>
        private void AddHierarchy(ISymbol member)
        {
            var root = Root(member);
            // 还是 override 却找不到被覆写的，或链根不在本程序集：访问级别不能动（CS0507）。
            if (root.DeclaringSyntaxReferences.IsDefaultOrEmpty
                || root.IsOverride
                || !root.ContainingAssembly.Equals(compilation.Assembly, SymbolEqualityComparer.Default))
            {
                return;
            }

            _members.Add(root);
            AddContaining(root.ContainingType);
            if (root.IsVirtual || root.IsAbstract || root.IsOverride)
            {
                _overrides ??= CollectOverrides();
                if (_overrides.TryGetValue(root, out var overriding))
                {
                    foreach (var item in overriding)
                    {
                        _members.Add(item);
                        AddContaining(item.ContainingType);
                    }
                }
            }
        }

        private static ISymbol Root(ISymbol member)
        {
            var current = member;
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
                    return current.OriginalDefinition;
                }

                current = next.OriginalDefinition;
            }
        }

        private Dictionary<ISymbol, List<ISymbol>> CollectOverrides()
        {
            var result = new Dictionary<ISymbol, List<ISymbol>>(SymbolEqualityComparer.Default);
            void Visit(INamespaceOrTypeSymbol container)
            {
                foreach (var member in container.GetMembers())
                {
                    switch (member)
                    {
                        case INamespaceOrTypeSymbol nested:
                            Visit(nested);
                            break;
                        case { IsOverride: true } overriding and (IMethodSymbol or IPropertySymbol or IEventSymbol) when !overriding.DeclaringSyntaxReferences.IsDefaultOrEmpty:
                            var root = Root(overriding);
                            if (!result.TryGetValue(root, out var list))
                            {
                                result[root] = list = [];
                            }

                            list.Add(overriding);
                            break;
                    }
                }
            }

            Visit(compilation.Assembly.GlobalNamespace);
            return result;
        }

        /// <summary>CS0050 一族：放宽之后成员比它签名里的类型公开。把签名里在导出源码里声明的类型一起放宽。</summary>
        private void NoteSignature(SyntaxNode node, SemanticModel model)
        {
            for (var current = node; current is not null; current = current.Parent)
            {
                if (current is not (MemberDeclarationSyntax or VariableDeclaratorSyntax or BaseListSyntax))
                {
                    continue;
                }

                if (current is BaseListSyntax { Parent: BaseTypeDeclarationSyntax owner })
                {
                    if (model.GetDeclaredSymbol(owner) is { } declared)
                    {
                        NoteTypes(declared.BaseType);
                        foreach (var item in declared.Interfaces)
                        {
                            NoteTypes(item);
                        }
                    }

                    return;
                }

                var symbol = model.GetDeclaredSymbol(current);
                switch (symbol)
                {
                    case IFieldSymbol field:
                        NoteTypes(field.Type);
                        return;
                    case IPropertySymbol property:
                        NoteTypes(property.Type);
                        foreach (var parameter in property.Parameters)
                        {
                            NoteTypes(parameter.Type);
                        }

                        return;
                    case IEventSymbol @event:
                        NoteTypes(@event.Type);
                        return;
                    case IMethodSymbol method:
                        NoteTypes(method.ReturnType);
                        foreach (var parameter in method.Parameters)
                        {
                            NoteTypes(parameter.Type);
                        }

                        NoteTypeParameters(method.TypeParameters);
                        return;
                    case INamedTypeSymbol { DelegateInvokeMethod: { } invoke } delegateType:
                        NoteTypes(invoke.ReturnType);
                        foreach (var parameter in invoke.Parameters)
                        {
                            NoteTypes(parameter.Type);
                        }

                        NoteTypeParameters(delegateType.TypeParameters);
                        return;
                    case INamedTypeSymbol named:
                        NoteTypes(named.BaseType);
                        foreach (var item in named.Interfaces)
                        {
                            NoteTypes(item);
                        }

                        NoteTypeParameters(named.TypeParameters);
                        return;
                }
            }
        }

        private void NoteTypeParameters(System.Collections.Immutable.ImmutableArray<ITypeParameterSymbol> typeParameters)
        {
            foreach (var tp in typeParameters)
            {
                foreach (var constraint in tp.ConstraintTypes)
                {
                    NoteTypes(constraint);
                }
            }
        }

        private void NoteTypes(ITypeSymbol? type)
        {
            switch (type)
            {
                case IArrayTypeSymbol array:
                    NoteTypes(array.ElementType);
                    break;
                case IPointerTypeSymbol pointer:
                    NoteTypes(pointer.PointedAtType);
                    break;
                case INamedTypeSymbol named:
                    foreach (var argument in named.TypeArguments)
                    {
                        NoteTypes(argument);
                    }

                    if (named.DeclaredAccessibility != Accessibility.Public || named.ContainingType is not null)
                    {
                        AddType(named.OriginalDefinition);
                    }

                    break;
            }
        }

        public Dictionary<SyntaxTree, Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>>> Edits()
        {
            var edits = new Dictionary<SyntaxTree, Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>>>();
            void Add(SyntaxNode node, Func<SyntaxNode, SyntaxNode> edit)
            {
                if (!edits.TryGetValue(node.SyntaxTree, out var nodes))
                {
                    edits[node.SyntaxTree] = nodes = [];
                }

                // 同一个声明上的几种改动叠起来（放宽 + 去 readonly）。
                nodes[node] = nodes.TryGetValue(node, out var earlier) ? changed => edit(earlier(changed)) : edit;
            }

            foreach (var symbol in _members)
            {
                if (symbol.DeclaredAccessibility == Accessibility.Public)
                {
                    continue;
                }

                // 跨程序集虚方法保护：非 sealed public 类型上的 protected virtual/abstract 放宽到 public 会破坏
                // 其它程序集里已有的 protected override（CS0507）；改为放宽到 protected internal，既满足同程序集调用又不破坏跨程序集覆写。
                var keepProtectedInternalVirtual = ShouldWidenVirtualToProtectedInternal(symbol);

                // Unity 序列化保护：MonoBehaviour / ScriptableObject / UnityEngine.Object / [Serializable] 上的非静态字段
                // （或带 [SerializeField] / [SerializeReference] 的字段）不能放宽为 public；
                // 原来是 protected / private protected 的必须升为 protected internal，绝不能把 protected 剥成纯 internal！
                var keepInternal = symbol is IFieldSymbol field && ShouldWidenToInternalOnly(field);
                if ((keepInternal || keepProtectedInternalVirtual)
                    && symbol.DeclaredAccessibility is Accessibility.Internal or Accessibility.ProtectedOrInternal)
                {
                    continue;
                }

                var preserveProtected = keepProtectedInternalVirtual
                    || (keepInternal && symbol.DeclaredAccessibility is Accessibility.Protected or Accessibility.ProtectedAndInternal);

                foreach (var reference in symbol.DeclaringSyntaxReferences)
                {
                    if (Declaration(reference.GetSyntax()) is { } declaration)
                    {
                        Add(declaration, preserveProtected
                            ? node => ProtectedInternal((MemberDeclarationSyntax)node)
                            : keepInternal
                                ? node => Internal((MemberDeclarationSyntax)node)
                                : node => Public((MemberDeclarationSyntax)node));
                    }
                }
            }

            foreach (var accessor in _accessors)
            {
                foreach (var reference in accessor.DeclaringSyntaxReferences)
                {
                    if (reference.GetSyntax() is AccessorDeclarationSyntax { Modifiers.Count: > 0 } declaration)
                    {
                        Add(declaration, node => WithoutAccess((AccessorDeclarationSyntax)node));
                    }
                }
            }

            foreach (var field in _readonlyFields)
            {
                // readonly struct 的字段不能单独剥掉 readonly（CS8340），维持只读声明不破坏不可变结构体契约。
                if (field.ContainingType is { IsValueType: true, IsReadOnly: true })
                {
                    continue;
                }

                foreach (var reference in field.DeclaringSyntaxReferences)
                {
                    if (Declaration(reference.GetSyntax()) is FieldDeclarationSyntax declaration)
                    {
                        Add(declaration, node => WithoutReadOnly((FieldDeclarationSyntax)node));
                    }
                }
            }

            foreach (var property in _getOnly)
            {
                // 若 readonly struct 上的自动属性确实被写并需补 set;，同步去掉 struct 的 readonly 修饰符（防 CS8341）。
                if (property.ContainingType is { IsValueType: true, IsReadOnly: true } roOwner)
                {
                    _readonlyStructs.Add(roOwner.OriginalDefinition);
                }

                foreach (var reference in property.DeclaringSyntaxReferences)
                {
                    if (reference.GetSyntax() is PropertyDeclarationSyntax { AccessorList: { } list } declaration
                        && list.Accessors.All(item => item.Body is null && item.ExpressionBody is null))
                    {
                        Add(declaration, node => WithSetter((PropertyDeclarationSyntax)node));
                    }
                }
            }

            foreach (var roStruct in _readonlyStructs)
            {
                foreach (var reference in roStruct.DeclaringSyntaxReferences)
                {
                    if (reference.GetSyntax() is StructDeclarationSyntax declaration)
                    {
                        Add(declaration, node => WithoutReadOnlyStruct((StructDeclarationSyntax)node));
                    }
                }
            }

            return edits;
        }

        private static bool ShouldWidenVirtualToProtectedInternal(ISymbol symbol)
        {
            if (symbol is not (IMethodSymbol or IPropertySymbol or IEventSymbol))
            {
                return false;
            }

            if (!(symbol.IsVirtual || symbol.IsAbstract || symbol.IsOverride))
            {
                return false;
            }

            var root = Root(symbol);
            return root.DeclaredAccessibility is Accessibility.Protected or Accessibility.ProtectedAndInternal
                && root.ContainingType is { DeclaredAccessibility: Accessibility.Public, IsSealed: false };
        }

        private static bool ShouldWidenToInternalOnly(IFieldSymbol field)
        {
            if (field.IsStatic || field.IsConst)
            {
                return false;
            }

            if (field.GetAttributes().Any(attr =>
                attr.AttributeClass?.Name is "SerializeField" or "SerializeFieldAttribute"
                    or "SerializeReference" or "SerializeReferenceAttribute"))
            {
                return true;
            }

            // [System.Serializable] 类型里的 private 字段在 Unity 中默认不序列化，但一旦被改成 public 就会开始被 Unity/JsonUtility 序列化，
            // 直接改变运行时序列化/Prefab 行为，因此最多放宽到 internal / protected internal。
            if (field.ContainingType?.GetAttributes().Any(attr =>
                attr.AttributeClass?.Name is "Serializable" or "SerializableAttribute") == true)
            {
                return true;
            }

            for (var current = field.ContainingType?.BaseType; current is not null; current = current.BaseType)
            {
                if (current.Name is "MonoBehaviour" or "ScriptableObject" or "Object"
                    && (current.ContainingNamespace?.ToDisplayString() is "UnityEngine" or "" or null))
                {
                    if (current.Name == "Object" && current.ContainingNamespace?.ToDisplayString() != "UnityEngine")
                    {
                        continue;
                    }

                    return true;
                }
            }

            // 若外部基类桩未解析（IErrorTypeSymbol），退回检查声明语法上的基类列表名，防止误将 UnityEngine.Object/MonoBehaviour/ScriptableObject 字段放宽为 public。
            if (field.ContainingType is { BaseType: IErrorTypeSymbol } owner)
            {
                foreach (var syntaxRef in owner.DeclaringSyntaxReferences)
                {
                    if (syntaxRef.GetSyntax() is TypeDeclarationSyntax { BaseList: { } baseList })
                    {
                        foreach (var baseType in baseList.Types)
                        {
                            var text = baseType.Type.ToString();
                            if (text is "MonoBehaviour" or "UnityEngine.MonoBehaviour" or "global::UnityEngine.MonoBehaviour"
                                or "ScriptableObject" or "UnityEngine.ScriptableObject" or "global::UnityEngine.ScriptableObject"
                                or "UnityEngine.Object" or "global::UnityEngine.Object")
                            {
                                return true;
                            }
                        }
                    }
                }
            }

            return false;
        }

        private static MemberDeclarationSyntax? Declaration(SyntaxNode node) =>
            node switch
            {
                VariableDeclaratorSyntax { Parent.Parent: MemberDeclarationSyntax owner } => owner,
                MemberDeclarationSyntax member => member,
                _ => null
            };
    }

    private static bool IsAccess(SyntaxToken token) =>
        token.IsKind(SyntaxKind.PrivateKeyword) || token.IsKind(SyntaxKind.ProtectedKeyword) || token.IsKind(SyntaxKind.InternalKeyword) || token.IsKind(SyntaxKind.PublicKeyword);

    private static MemberDeclarationSyntax Public(MemberDeclarationSyntax member) =>
        WithAccessTokens(member, SyntaxKind.PublicKeyword);

    private static MemberDeclarationSyntax Internal(MemberDeclarationSyntax member) =>
        WithAccessTokens(member, SyntaxKind.InternalKeyword);

    private static MemberDeclarationSyntax ProtectedInternal(MemberDeclarationSyntax member) =>
        WithAccessTokens(member, SyntaxKind.ProtectedKeyword, SyntaxKind.InternalKeyword);

    private static MemberDeclarationSyntax WithAccessTokens(MemberDeclarationSyntax member, params SyntaxKind[] accessKinds)
    {
        var first = member.GetFirstToken();
        var leading = first.LeadingTrivia;
        var cleared = member.ReplaceToken(first, first.WithLeadingTrivia());
        var kept = cleared.Modifiers.Where(token => !IsAccess(token)).ToArray();
        var modifiers = new List<SyntaxToken>(accessKinds.Length + kept.Length);
        foreach (var accessKind in accessKinds)
        {
            modifiers.Add(SyntaxFactory.Token(accessKind).WithTrailingTrivia(SyntaxFactory.Space));
        }

        modifiers.AddRange(kept.Select(token => token.WithoutTrivia().WithTrailingTrivia(SyntaxFactory.Space)));
        var rewritten = cleared.WithModifiers(SyntaxFactory.TokenList(modifiers));
        var head = rewritten.GetFirstToken();
        return rewritten.ReplaceToken(head, head.WithLeadingTrivia(leading));
    }

    private static AccessorDeclarationSyntax WithoutAccess(AccessorDeclarationSyntax accessor)
    {
        var first = accessor.GetFirstToken();
        var leading = first.LeadingTrivia;
        var cleared = accessor.WithModifiers(SyntaxFactory.TokenList(accessor.Modifiers.Where(token => !IsAccess(token))));
        var head = cleared.GetFirstToken();
        return cleared.ReplaceToken(head, head.WithLeadingTrivia(leading));
    }

    private static FieldDeclarationSyntax WithoutReadOnly(FieldDeclarationSyntax field)
    {
        var token = field.Modifiers.FirstOrDefault(item => item.IsKind(SyntaxKind.ReadOnlyKeyword));
        return token.IsKind(SyntaxKind.None) ? field : field.WithModifiers(field.Modifiers.Remove(token));
    }

    private static StructDeclarationSyntax WithoutReadOnlyStruct(StructDeclarationSyntax structDecl)
    {
        var token = structDecl.Modifiers.FirstOrDefault(item => item.IsKind(SyntaxKind.ReadOnlyKeyword));
        if (token.IsKind(SyntaxKind.None))
        {
            return structDecl;
        }

        var leading = token == structDecl.GetFirstToken() ? token.LeadingTrivia : default;
        var updated = structDecl.WithModifiers(structDecl.Modifiers.Remove(token));
        if (leading.Count > 0)
        {
            var head = updated.GetFirstToken();
            updated = updated.ReplaceToken(head, head.WithLeadingTrivia(leading));
        }

        return updated;
    }

    private static PropertyDeclarationSyntax WithSetter(PropertyDeclarationSyntax property)
    {
        var list = property.AccessorList!;
        var setter = SyntaxFactory.AccessorDeclaration(SyntaxKind.SetAccessorDeclaration)
            .WithSemicolonToken(SyntaxFactory.Token(SyntaxKind.SemicolonToken))
            .WithLeadingTrivia(SyntaxFactory.Space);
        var updated = property.WithAccessorList(list.AddAccessors(setter));
        var readOnlyToken = updated.Modifiers.FirstOrDefault(item => item.IsKind(SyntaxKind.ReadOnlyKeyword));
        if (!readOnlyToken.IsKind(SyntaxKind.None))
        {
            var leading = readOnlyToken == updated.GetFirstToken() ? readOnlyToken.LeadingTrivia : default;
            updated = updated.WithModifiers(updated.Modifiers.Remove(readOnlyToken));
            if (leading.Count > 0)
            {
                var head = updated.GetFirstToken();
                updated = updated.ReplaceToken(head, head.WithLeadingTrivia(leading));
            }
        }

        return updated;
    }
}
