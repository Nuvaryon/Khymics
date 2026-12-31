using System.Collections.Immutable;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 方案 A 的全程序集存根可见性放宽计划：仅记录导出源码实际引用并因访问性/只读性阻塞编译的
/// <c>Il2CppStubs</c> 成员元数据身份（程序集内全限定类型名与成员名），绝不对未引用成员做全量放宽。
/// </summary>
public sealed class StubVisibilityPlan
{
    public HashSet<string> TypesToPublic { get; } = new(StringComparer.Ordinal);
    public HashSet<(string TypeFullName, string MemberName)> MembersToPublic { get; } = new();
    public HashSet<(string TypeFullName, string PropertyName, bool Getter, bool Setter)> AccessorsToWiden { get; } = new();
    public HashSet<(string TypeFullName, string FieldName)> FieldsToRemoveReadOnly { get; } = new();
    public HashSet<(string TypeFullName, string PropertyName)> PropertiesToAddSetter { get; } = new();
    public HashSet<string> StructsToRemoveReadOnly { get; } = new(StringComparer.Ordinal);

    public bool IsEmpty =>
        TypesToPublic.Count == 0
        && MembersToPublic.Count == 0
        && AccessorsToWiden.Count == 0
        && FieldsToRemoveReadOnly.Count == 0
        && PropertiesToAddSetter.Count == 0
        && StructsToRemoveReadOnly.Count == 0;

    public int TotalItems =>
        TypesToPublic.Count
        + MembersToPublic.Count
        + AccessorsToWiden.Count
        + FieldsToRemoveReadOnly.Count
        + PropertiesToAddSetter.Count
        + StructsToRemoveReadOnly.Count;
}

/// <summary>
/// 唯一编译面真相源：基于实际目标 TFM SDK 引用包（优先 netstandard2.1，与磁盘 <c>dotnet build</c> 对齐）、
/// 全导出程序集与 <c>Il2CppStubs</c> 提供统一的类型解析、可访问性、泛型约束、转换合法性与跨程序集引用规划查询。
/// </summary>
public sealed class TargetSymbolCatalog
{
    private static readonly Lazy<IReadOnlyDictionary<string, string[]>> s_targetLibraryTypes =
        new(BuildTargetLibraryTypesIndex);

    private static readonly HashSet<string> MemberAccessIds = ["CS0122", "CS1540"];
    private static readonly HashSet<string> AccessorIds = ["CS0271", "CS0272"];
    private static readonly HashSet<string> ReadOnlyIds = ["CS0191", "CS0192", "CS1648", "CS1649"];
    private static readonly HashSet<string> GetOnlyIds = ["CS0200"];

    private readonly CSharpCompilation _compilation;
    private readonly IGenericConstraintLookup? _genericConstraints;

    public TargetSymbolCatalog(
        CSharpCompilation compilation,
        IGenericConstraintLookup? genericConstraints = null)
    {
        ArgumentNullException.ThrowIfNull(compilation);
        _compilation = compilation;
        _genericConstraints = genericConstraints;
    }

    public CSharpCompilation Compilation => _compilation;

    public IGenericConstraintLookup? GenericConstraints => _genericConstraints;

    /// <summary>
    /// 目标 SDK 引用包（例如 netstandard2.1）的公共顶层类型索引（短名 → 所在命名空间集合）。
    /// 替代过去从 .NET 10 宿主运行目录扫描 TPA 的做法，保证 using/别名冲突判断与最终磁盘编译完全一致。
    /// </summary>
    public static IReadOnlyDictionary<string, string[]> TargetLibraryTypesBySimpleName => s_targetLibraryTypes.Value;

    public static TargetSymbolCatalog ForTargetFramework(
        IEnumerable<MetadataReference>? extraReferences = null,
        IGenericConstraintLookup? genericConstraints = null)
    {
        var refs = ExportStubReferences.GetTargetFrameworkReferences(out _);
        if (extraReferences is not null)
        {
            refs.AddRange(extraReferences);
        }

        var compilation = CSharpCompilation.Create(
            "TargetSymbolCatalog",
            syntaxTrees: null,
            references: refs,
            options: new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        return new TargetSymbolCatalog(compilation, genericConstraints);
    }

    public INamedTypeSymbol? ResolveType(string metadataName)
    {
        if (string.IsNullOrWhiteSpace(metadataName))
        {
            return null;
        }

        return _compilation.GetTypeByMetadataName(metadataName);
    }

    public INamedTypeSymbol? ResolveType(TypeKey key)
    {
        if (string.IsNullOrEmpty(key.Name))
        {
            return null;
        }

        var full = key.FullName;
        return _compilation.GetTypeByMetadataName(full);
    }

    public Conversion ClassifyConversion(ITypeSymbol source, ITypeSymbol target) =>
        _compilation.ClassifyConversion(source, target);

    public bool CanImplicitlyConvert(ITypeSymbol source, ITypeSymbol target)
    {
        var conv = _compilation.ClassifyConversion(source, target);
        return conv.Exists && (conv.IsIdentity || conv.IsImplicit);
    }

    public bool CanExplicitlyConvert(ITypeSymbol source, ITypeSymbol target)
    {
        var conv = _compilation.ClassifyConversion(source, target);
        return conv.Exists;
    }

    public static bool IsReadOnlyStruct(ITypeSymbol? type) =>
        type is { IsValueType: true, IsReadOnly: true };

    public static bool IsTaskLikeReturnType(ITypeSymbol? type)
    {
        if (type is null)
        {
            return false;
        }

        if (type.SpecialType == SpecialType.System_Void)
        {
            return true;
        }

        var name = type.OriginalDefinition.ToDisplayString();
        if (name is "System.Threading.Tasks.Task" or "System.Threading.Tasks.Task<TResult>"
            or "System.Threading.Tasks.ValueTask" or "System.Threading.Tasks.ValueTask<TResult>"
            or "Cysharp.Threading.Tasks.UniTask" or "Cysharp.Threading.Tasks.UniTask<T>"
            or "Cysharp.Threading.Tasks.UniTaskVoid"
            or "UnityEngine.Awaitable" or "UnityEngine.Awaitable<T>")
        {
            return true;
        }

        return type.GetAttributes().Any(a =>
            a.AttributeClass?.Name is "AsyncMethodBuilderAttribute" or "AsyncMethodBuilder");
    }

    /// <summary>
    /// 校验一组实参是否满足目标泛型形参的全部 ECMA-335 / C# 约束（含 struct 拒绝 Nullable、class、new() 拒绝抽象/接口、static class 禁止作类型实参、基类与接口赋值兼容性）。
    /// </summary>
    public bool ValidateTypeArguments(
        ImmutableArray<ITypeParameterSymbol> parameters,
        ImmutableArray<ITypeSymbol> arguments)
    {
        if (parameters.Length != arguments.Length)
        {
            return false;
        }

        for (var i = 0; i < parameters.Length; i++)
        {
            var param = parameters[i];
            var arg = arguments[i];
            if (arg is INamedTypeSymbol { IsStatic: true })
            {
                return false;
            }

            if (arg.TypeKind == TypeKind.Pointer || arg.TypeKind == TypeKind.FunctionPointer)
            {
                return false;
            }

            if (param.HasValueTypeConstraint)
            {
                if (!arg.IsValueType || arg.OriginalDefinition.SpecialType == SpecialType.System_Nullable_T)
                {
                    return false;
                }
            }

            if (param.HasReferenceTypeConstraint && !arg.IsReferenceType)
            {
                return false;
            }

            if (param.HasConstructorConstraint && !arg.IsValueType)
            {
                if (arg is not INamedTypeSymbol named
                    || named.IsAbstract
                    || named.TypeKind == TypeKind.Interface
                    || !named.InstanceConstructors.Any(ctor =>
                        ctor.Parameters.Length == 0 && ctor.DeclaredAccessibility == Accessibility.Public))
                {
                    return false;
                }
            }

            foreach (var constraint in param.ConstraintTypes)
            {
                if (constraint.TypeKind == TypeKind.TypeParameter)
                {
                    continue;
                }

                var conv = _compilation.ClassifyConversion(arg, constraint);
                if (!conv.Exists || (!conv.IsIdentity && !conv.IsImplicit))
                {
                    return false;
                }
            }
        }

        return true;
    }

    /// <summary>
    /// 方案 A 核心：基于当前导出编译的诊断，精确收集被导出代码实际引用、且定义在 <paramref name="stubAssemblyName"/> 里的
    /// 不可访问/只读阻塞成员，供 <see cref="ExportStubReferences"/> 在合成存根程序集中做最小化按需可见性放宽。
    /// </summary>
    public static StubVisibilityPlan CollectInaccessibleStubSymbols(
        CSharpCompilation compilation,
        string stubAssemblyName = "Il2CppStubs")
    {
        ArgumentNullException.ThrowIfNull(compilation);
        var plan = new StubVisibilityPlan();
        var models = new Dictionary<SyntaxTree, SemanticModel>();
        Dictionary<ISymbol, List<ISymbol>>? stubOverrides = null;
        var stubAssembly = compilation.SourceModule.ReferencedAssemblySymbols
            .FirstOrDefault(a => string.Equals(a.Name, stubAssemblyName, StringComparison.Ordinal));

        Dictionary<ISymbol, List<ISymbol>> GetStubOverrides() =>
            stubOverrides ??= BuildAssemblyOverrideIndex(stubAssembly);

        SemanticModel ModelFor(SyntaxTree tree) =>
            models.TryGetValue(tree, out var existing) ? existing : models[tree] = compilation.GetSemanticModel(tree);

        foreach (var diagnostic in compilation.GetDiagnostics())
        {
            if (diagnostic.Severity != Microsoft.CodeAnalysis.DiagnosticSeverity.Error
                || diagnostic.Location.SourceTree is not { } tree
                || ExportStubReferences.IsCompanion(tree))
            {
                continue;
            }

            var id = diagnostic.Id;
            if (!MemberAccessIds.Contains(id)
                && !AccessorIds.Contains(id)
                && !ReadOnlyIds.Contains(id)
                && !GetOnlyIds.Contains(id))
            {
                continue;
            }

            var node = tree.GetRoot().FindNode(diagnostic.Location.SourceSpan, getInnermostNodeForTie: true);
            var model = ModelFor(tree);
            foreach (var symbol in ResolveDiagnosticSymbols(node, model))
            {
                if (!IsInAssembly(symbol, stubAssemblyName))
                {
                    continue;
                }

                RecordStubSymbol(plan, id, symbol, stubAssemblyName, GetStubOverrides);
            }
        }

        return plan;
    }

    private static void RecordStubSymbol(
        StubVisibilityPlan plan,
        string diagnosticId,
        ISymbol symbol,
        string stubAssemblyName,
        Func<Dictionary<ISymbol, List<ISymbol>>> getStubOverrides)
    {
        var original = symbol.OriginalDefinition;
        if (MemberAccessIds.Contains(diagnosticId))
        {
            switch (original)
            {
                case INamedTypeSymbol type:
                    RecordTypeAndContainers(plan, type, stubAssemblyName);
                    break;
                case IMethodSymbol { MethodKind: MethodKind.ExplicitInterfaceImplementation }:
                case IMethodSymbol { ExplicitInterfaceImplementations.IsDefaultOrEmpty: false }:
                case IPropertySymbol { ExplicitInterfaceImplementations.IsDefaultOrEmpty: false }:
                case IEventSymbol { ExplicitInterfaceImplementations.IsDefaultOrEmpty: false }:
                    break;
                case IMethodSymbol { AssociatedSymbol: { } associated } accessor:
                    if (!CanWidenHierarchy(associated, stubAssemblyName))
                    {
                        break;
                    }

                    RecordStubSymbol(plan, diagnosticId, associated, stubAssemblyName, getStubOverrides);
                    if (associated is IPropertySymbol prop)
                    {
                        var isGetter = SymbolEqualityComparer.Default.Equals(accessor, prop.GetMethod?.OriginalDefinition);
                        var isSetter = SymbolEqualityComparer.Default.Equals(accessor, prop.SetMethod?.OriginalDefinition);
                        foreach (var hierarchyProp in CollectHierarchyMembers(prop, stubAssemblyName, getStubOverrides()).OfType<IPropertySymbol>())
                        {
                            if (hierarchyProp.ContainingType is { } pOwner && IsInAssembly(pOwner, stubAssemblyName))
                            {
                                RecordTypeAndContainers(plan, pOwner, stubAssemblyName);
                                plan.AccessorsToWiden.Add((
                                    MetadataKey(pOwner),
                                    hierarchyProp.Name,
                                    Getter: isGetter,
                                    Setter: isSetter));
                            }
                        }
                    }

                    break;
                case IMethodSymbol or IPropertySymbol or IEventSymbol:
                    if (!CanWidenHierarchy(original, stubAssemblyName))
                    {
                        break;
                    }

                    foreach (var hierarchyMember in CollectHierarchyMembers(original, stubAssemblyName, getStubOverrides()))
                    {
                        if (hierarchyMember.ContainingType is { } owner && IsInAssembly(owner, stubAssemblyName))
                        {
                            RecordTypeAndContainers(plan, owner, stubAssemblyName);
                            plan.MembersToPublic.Add((MetadataKey(owner), hierarchyMember.Name));
                            RecordSignatureTypes(plan, hierarchyMember, stubAssemblyName);
                        }
                    }

                    break;
                case IFieldSymbol:
                    if (original.ContainingType is { } fieldOwner)
                    {
                        RecordTypeAndContainers(plan, fieldOwner, stubAssemblyName);
                        plan.MembersToPublic.Add((MetadataKey(fieldOwner), original.Name));
                        RecordSignatureTypes(plan, original, stubAssemblyName);
                    }

                    break;
            }
        }
        else if (AccessorIds.Contains(diagnosticId) && original is IPropertySymbol prop)
        {
            if (prop.ExplicitInterfaceImplementations.IsDefaultOrEmpty && CanWidenHierarchy(prop, stubAssemblyName))
            {
                foreach (var hierarchyProp in CollectHierarchyMembers(prop, stubAssemblyName, getStubOverrides()).OfType<IPropertySymbol>())
                {
                    if (hierarchyProp.ContainingType is { } owner && IsInAssembly(owner, stubAssemblyName))
                    {
                        RecordTypeAndContainers(plan, owner, stubAssemblyName);
                        plan.AccessorsToWiden.Add((
                            MetadataKey(owner),
                            hierarchyProp.Name,
                            Getter: diagnosticId == "CS0271",
                            Setter: diagnosticId == "CS0272"));
                    }
                }
            }
        }
        else if (ReadOnlyIds.Contains(diagnosticId) && original is IFieldSymbol { IsReadOnly: true } field)
        {
            if (field.ContainingType is { } owner)
            {
                RecordTypeAndContainers(plan, owner, stubAssemblyName);
                plan.FieldsToRemoveReadOnly.Add((MetadataKey(owner), field.Name));
                if (owner is { IsValueType: true, IsReadOnly: true })
                {
                    plan.StructsToRemoveReadOnly.Add(MetadataKey(owner));
                }
            }
        }
        else if (GetOnlyIds.Contains(diagnosticId) && original is IPropertySymbol { SetMethod: null } getOnly)
        {
            if (getOnly.ContainingType is { } owner)
            {
                RecordTypeAndContainers(plan, owner, stubAssemblyName);
                plan.PropertiesToAddSetter.Add((MetadataKey(owner), getOnly.Name));
                if (owner is { IsValueType: true, IsReadOnly: true })
                {
                    plan.StructsToRemoveReadOnly.Add(MetadataKey(owner));
                }
            }
        }
    }

    private static ISymbol OverrideRoot(ISymbol member)
    {
        var current = member.OriginalDefinition;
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
                return current;
            }

            current = next.OriginalDefinition;
        }
    }

    private static bool CanWidenHierarchy(ISymbol member, string stubAssemblyName)
    {
        if (!(member.IsVirtual || member.IsAbstract || member.IsOverride))
        {
            return IsInAssembly(member, stubAssemblyName);
        }

        var root = OverrideRoot(member);
        return !root.IsOverride && IsInAssembly(root, stubAssemblyName);
    }

    private static IEnumerable<ISymbol> CollectHierarchyMembers(
        ISymbol member,
        string stubAssemblyName,
        Dictionary<ISymbol, List<ISymbol>> stubOverrides)
    {
        var seen = new HashSet<ISymbol>(SymbolEqualityComparer.Default);
        var root = OverrideRoot(member);
        if (IsInAssembly(root, stubAssemblyName) && seen.Add(root))
        {
            yield return root;
        }

        for (var cur = member.OriginalDefinition; cur is not null;)
        {
            if (IsInAssembly(cur, stubAssemblyName) && seen.Add(cur))
            {
                yield return cur;
            }

            cur = cur switch
            {
                IMethodSymbol method => method.OverriddenMethod?.OriginalDefinition,
                IPropertySymbol property => property.OverriddenProperty?.OriginalDefinition,
                IEventSymbol @event => @event.OverriddenEvent?.OriginalDefinition,
                _ => null
            };
        }

        if ((root.IsVirtual || root.IsAbstract || root.IsOverride)
            && stubOverrides.TryGetValue(root, out var overriding))
        {
            foreach (var item in overriding)
            {
                if (IsInAssembly(item, stubAssemblyName) && seen.Add(item))
                {
                    yield return item;
                }
            }
        }
    }

    private static Dictionary<ISymbol, List<ISymbol>> BuildAssemblyOverrideIndex(IAssemblySymbol? stubAssembly)
    {
        var result = new Dictionary<ISymbol, List<ISymbol>>(SymbolEqualityComparer.Default);
        if (stubAssembly is null)
        {
            return result;
        }

        void Visit(INamespaceOrTypeSymbol container)
        {
            foreach (var member in container.GetMembers())
            {
                switch (member)
                {
                    case INamespaceOrTypeSymbol nested:
                        Visit(nested);
                        break;
                    case { IsOverride: true } overriding and (IMethodSymbol or IPropertySymbol or IEventSymbol):
                        var root = OverrideRoot(overriding);
                        if (!result.TryGetValue(root, out var list))
                        {
                            result[root] = list = [];
                        }

                        list.Add(overriding.OriginalDefinition);
                        break;
                }
            }
        }

        Visit(stubAssembly.GlobalNamespace);
        return result;
    }

    private static void RecordTypeAndContainers(
        StubVisibilityPlan plan,
        INamedTypeSymbol type,
        string stubAssemblyName)
    {
        for (var current = type.OriginalDefinition; current is not null; current = current.ContainingType?.OriginalDefinition)
        {
            if (!IsInAssembly(current, stubAssemblyName))
            {
                break;
            }

            if (current.DeclaredAccessibility != Accessibility.Public)
            {
                plan.TypesToPublic.Add(MetadataKey(current));
            }
        }
    }

    private static void RecordSignatureTypes(
        StubVisibilityPlan plan,
        ISymbol member,
        string stubAssemblyName)
    {
        void VisitType(ITypeSymbol? type)
        {
            switch (type)
            {
                case IArrayTypeSymbol arr:
                    VisitType(arr.ElementType);
                    break;
                case IPointerTypeSymbol ptr:
                    VisitType(ptr.PointedAtType);
                    break;
                case INamedTypeSymbol named:
                    foreach (var arg in named.TypeArguments)
                    {
                        VisitType(arg);
                    }

                    RecordTypeAndContainers(plan, named, stubAssemblyName);
                    break;
            }
        }

        switch (member)
        {
            case IFieldSymbol f:
                VisitType(f.Type);
                break;
            case IPropertySymbol p:
                VisitType(p.Type);
                foreach (var param in p.Parameters)
                {
                    VisitType(param.Type);
                }

                break;
            case IEventSymbol e:
                VisitType(e.Type);
                break;
            case IMethodSymbol m:
                VisitType(m.ReturnType);
                foreach (var param in m.Parameters)
                {
                    VisitType(param.Type);
                }

                foreach (var tp in m.TypeParameters)
                {
                    foreach (var ct in tp.ConstraintTypes)
                    {
                        VisitType(ct);
                    }
                }

                break;
        }
    }

    private static IEnumerable<ISymbol> ResolveDiagnosticSymbols(SyntaxNode node, SemanticModel model)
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

            if (current is NameSyntax && model.GetTypeInfo(current).Type is { TypeKind: not TypeKind.Error } type)
            {
                return [type];
            }

            if (current is MemberAccessExpressionSyntax { Expression: var left, Name: var name }
                && (model.GetSymbolInfo(left).Symbol as ITypeSymbol ?? model.GetTypeInfo(left).Type) is { TypeKind: not TypeKind.Error } owner)
            {
                var found = MembersNamedIncludingConstraints(owner, name.Identifier.ValueText);
                if (found.Count > 0)
                {
                    return found;
                }
            }

            if (current is ElementAccessExpressionSyntax { Expression: var indexed }
                && (model.GetSymbolInfo(indexed).Symbol as ITypeSymbol ?? model.GetTypeInfo(indexed).Type) is { TypeKind: not TypeKind.Error } indexedOwner)
            {
                var found = IndexersIncludingConstraints(indexedOwner);
                if (found.Count > 0)
                {
                    return found;
                }
            }
        }

        return [];
    }

    internal static List<ISymbol> IndexersIncludingConstraints(ITypeSymbol owner)
    {
        var visited = new HashSet<ITypeSymbol>(SymbolEqualityComparer.Default);
        var queue = new Queue<ITypeSymbol>();
        queue.Enqueue(owner);
        while (queue.Count > 0)
        {
            var current = queue.Dequeue();
            if (!visited.Add(current))
            {
                continue;
            }

            var indexers = current.GetMembers()
                .OfType<IPropertySymbol>()
                .Where(p => p.IsIndexer)
                .Cast<ISymbol>()
                .ToList();
            if (indexers.Count > 0)
            {
                return indexers;
            }

            if (current.BaseType is { } baseType)
            {
                queue.Enqueue(baseType);
            }

            if (current is ITypeParameterSymbol tp)
            {
                foreach (var constraint in tp.ConstraintTypes)
                {
                    queue.Enqueue(constraint);
                }
            }

            foreach (var iface in current.Interfaces)
            {
                queue.Enqueue(iface);
            }
        }

        return [];
    }

    internal static List<ISymbol> MembersNamedIncludingConstraints(ITypeSymbol owner, string name)
    {
        var visited = new HashSet<ITypeSymbol>(SymbolEqualityComparer.Default);
        var queue = new Queue<ITypeSymbol>();
        queue.Enqueue(owner);
        while (queue.Count > 0)
        {
            var current = queue.Dequeue();
            if (!visited.Add(current))
            {
                continue;
            }

            if (current.GetMembers(name) is { IsDefaultOrEmpty: false } found)
            {
                return [.. found];
            }

            if (current.BaseType is { } baseType)
            {
                queue.Enqueue(baseType);
            }

            if (current is ITypeParameterSymbol tp)
            {
                foreach (var constraint in tp.ConstraintTypes)
                {
                    queue.Enqueue(constraint);
                }
            }

            foreach (var iface in current.Interfaces)
            {
                queue.Enqueue(iface);
            }
        }

        return [];
    }

    internal static string MetadataKey(INamedTypeSymbol type)
    {
        var original = type.OriginalDefinition;
        var stack = new Stack<string>();
        for (var current = original; current is not null; current = current.ContainingType?.OriginalDefinition)
        {
            stack.Push(current.MetadataName);
        }

        var nested = string.Join("+", stack);
        var ns = original.ContainingNamespace;
        return ns is null || ns.IsGlobalNamespace
            ? nested
            : $"{ns.ToDisplayString()}.{nested}";
    }

    private static bool IsInAssembly(ISymbol symbol, string assemblyName) =>
        string.Equals(symbol.ContainingAssembly?.Name, assemblyName, StringComparison.Ordinal);

    private static IReadOnlyDictionary<string, string[]> BuildTargetLibraryTypesIndex()
    {
        var byName = new Dictionary<string, HashSet<string>>(StringComparer.Ordinal);
        var refs = ExportStubReferences.GetTargetFrameworkReferences(out _);
        foreach (var reference in refs)
        {
            if (reference is not PortableExecutableReference { FilePath: { Length: > 0 } filePath }
                || !File.Exists(filePath))
            {
                continue;
            }

            try
            {
                using var stream = File.OpenRead(filePath);
                using var pe = new PEReader(stream);
                if (!pe.HasMetadata)
                {
                    continue;
                }

                var reader = pe.GetMetadataReader();
                foreach (var handle in reader.TypeDefinitions)
                {
                    var definition = reader.GetTypeDefinition(handle);
                    if ((definition.Attributes & TypeAttributes.VisibilityMask) != TypeAttributes.Public)
                    {
                        continue;
                    }

                    var ns = reader.GetString(definition.Namespace);
                    if (ns.Length == 0)
                    {
                        continue;
                    }

                    var rawName = reader.GetString(definition.Name);
                    var tick = rawName.IndexOf('`');
                    var simple = tick >= 0 ? rawName[..tick] : rawName;
                    if (!byName.TryGetValue(simple, out var set))
                    {
                        set = new HashSet<string>(StringComparer.Ordinal);
                        byName[simple] = set;
                    }

                    set.Add(ns);
                }
            }
            catch (Exception ex) when (ex is IOException or UnauthorizedAccessException or BadImageFormatException)
            {
                // 跳过原生或非托管元数据文件
            }
        }

        return byName.ToDictionary(pair => pair.Key, pair => pair.Value.ToArray(), StringComparer.Ordinal);
    }
}
