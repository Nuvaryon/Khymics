using System.Collections.Immutable;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;
using Khymics.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 把 <c>UnityEngine.Transform</c> 这样的全名收成 <c>Transform</c>，并在文件头补上对应的
/// <c>using</c>。源码里没人写全名，全名一多，一行代码要横着读半天。
///
/// 能收的前提是收完之后还指向同一个类型。判据来自 metadata 本身：所有程序集的类型定义都在同一
/// 份 <c>global-metadata.dat</c> 里，所以"哪些命名空间下有哪个短名"是可以查全的。短名在待引入的
/// 命名空间里只出现一次才收——<c>UnityEngine.Random</c> 与 <c>System.Random</c> 同时在场时，收成
/// <c>Random</c> 就成了另一个类型（CS0104）。只引用了其中一个时用 using 别名指定它，两个都引用了才留全名。
/// <para>
/// 「哪些命名空间下有这个短名」要按重新编译时看得见的类型算，不能只按 metadata：il2cpp 剥掉了游戏没用到的 BCL 类型，
/// 只用了 <c>BigInteger</c> 的游戏 metadata 里没有 <c>System.Numerics.Vector3</c>，可重编译时 BCL 是全的，
/// <c>using System.Numerics; using UnityEngine;</c> 下的 <c>Vector3</c> 照样有歧义。所以再并上宿主运行时
/// BCL 的公开类型（它是 Unity 用的 netstandard 2.1 的超集，多出的新类型至多让个别名字多一个别名）。
/// C# 查名先找本文件命名空间链与全局命名空间的成员，再看编译单元的 using：这些地方的同名类型也算在场。
/// </para>
/// </summary>
public sealed class CSharpShellUsings
{
    private static readonly Lazy<IReadOnlyDictionary<string, string[]>> s_hostLibraryTypes = new(ReadHostLibraryTypes);

    private readonly HashSet<string> _namespaces;
    private readonly Dictionary<string, HashSet<string>> _byName;

    /// <summary>静态类里 <c>GetAwaiter(x)</c> 所在的命名空间及其扩展目标类型索引：await 靠 using 才找得到这些扩展方法（UniTask 的 UnityAsyncExtensions）。</summary>
    private readonly Dictionary<string, HashSet<int>> _awaitExtensions;

    /// <summary>全局命名空间里的（非嵌套）类型短名：查名时排在编译单元的 using 与别名之前。</summary>
    private readonly HashSet<string> _globalTypes;

    private readonly MetadataMemberModel _model;
    private readonly MetadataTypeNaming? _naming;
    private readonly Dictionary<string, int> _typeIndexByFullName;
    private readonly Dictionary<int, int> _typeImageIndex;

    public CSharpShellUsings(MetadataMemberModel model, MetadataTypeNaming? naming = null)
        : this(model, TargetSymbolCatalog.TargetLibraryTypesBySimpleName.Count > 0
            ? TargetSymbolCatalog.TargetLibraryTypesBySimpleName
            : s_hostLibraryTypes.Value, naming)
    {
    }

    /// <param name="library">重编译时还看得见、metadata 里可能被剥掉的库类型：短名 → 所在命名空间。</param>
    internal CSharpShellUsings(
        MetadataMemberModel model,
        IReadOnlyDictionary<string, string[]> library,
        MetadataTypeNaming? naming = null)
    {
        ArgumentNullException.ThrowIfNull(model);
        ArgumentNullException.ThrowIfNull(library);
        _model = model;
        _naming = naming;
        _typeIndexByFullName = new Dictionary<string, int>(StringComparer.Ordinal);
        _typeImageIndex = new Dictionary<int, int>();
        foreach (var image in model.Images)
        {
            for (var i = 0; i < image.TypeCount; i++)
            {
                _typeImageIndex[image.TypeStart + i] = image.Index;
            }
        }

        _namespaces = new HashSet<string>(StringComparer.Ordinal);
        _byName = new Dictionary<string, HashSet<string>>(StringComparer.Ordinal);
        _globalTypes = new HashSet<string>(StringComparer.Ordinal);
        _awaitExtensions = new Dictionary<string, HashSet<int>>(StringComparer.Ordinal);
        foreach (var method in model.Methods)
        {
            if (method.Name != "GetAwaiter"
                || method.ParameterCount != 1
                || (method.Flags & 0x10) == 0
                || model.TypeAt(method.DeclaringTypeIndex)?.Namespace is not { Length: > 0 } ns)
            {
                continue;
            }

            if (!_awaitExtensions.TryGetValue(ns, out var targets))
            {
                targets = [];
                _awaitExtensions[ns] = targets;
            }

            var paramTypeIndex = method.ParameterStart >= 0 && method.ParameterStart < model.Parameters.Length
                ? model.Parameters[method.ParameterStart].TypeIndex
                : -1;
            targets.Add(paramTypeIndex);
        }
        foreach (var type in model.Types)
        {
            if (FullTypeName(model, type) is { } full)
            {
                _typeIndexByFullName.TryAdd(full, type.Index);
            }

            // 嵌套类型是按 `外层.内层` 引用的，不参与顶层 using 解析。
            if (model.DeclaringTypes.ContainsKey(type.Index))
            {
                continue;
            }

            var simple = MetadataTypeNaming.Simple(type.Name);
            if (string.IsNullOrEmpty(type.Namespace))
            {
                _globalTypes.Add(simple);
                continue;
            }

            _namespaces.Add(type.Namespace);
            Owners(simple).Add(type.Namespace);
        }

        foreach (var (simple, namespaces) in library)
        {
            Owners(simple).UnionWith(namespaces);
        }
    }

    private static string? FullTypeName(MetadataMemberModel model, MetadataTypeMembers type)
    {
        var parts = new List<string> { MetadataTypeNaming.Simple(type.Name) };
        var cursor = type.Index;
        var root = type;
        for (var depth = 0; depth < 16 && model.DeclaringTypes.TryGetValue(cursor, out var outerIdx); depth++)
        {
            if (outerIdx == cursor || model.TypeAt(outerIdx) is not { } outer)
            {
                return null;
            }

            parts.Add(MetadataTypeNaming.Simple(outer.Name));
            root = outer;
            cursor = outerIdx;
        }

        parts.Reverse();
        var nested = string.Join('.', parts);
        return string.IsNullOrEmpty(root.Namespace) ? nested : $"{root.Namespace}.{nested}";
    }

    private HashSet<string> Owners(string simple)
    {
        if (!_byName.TryGetValue(simple, out var owners))
        {
            owners = new HashSet<string>(StringComparer.Ordinal);
            _byName[simple] = owners;
        }

        return owners;
    }

    /// <summary>
    /// 宿主运行时目录里各程序集的公开顶层类型（内部类型用户代码看不见，不算）：短名 → 命名空间。读不到（单文件发布）就是空表。
    /// </summary>
    private static IReadOnlyDictionary<string, string[]> ReadHostLibraryTypes()
    {
        var byName = new Dictionary<string, HashSet<string>>(StringComparer.Ordinal);
        var directory = Path.GetDirectoryName(typeof(object).Assembly.Location);
        if (string.IsNullOrEmpty(directory) || !Directory.Exists(directory))
        {
            return new Dictionary<string, string[]>(StringComparer.Ordinal);
        }

        foreach (var path in Directory.EnumerateFiles(directory, "*.dll"))
        {
            try
            {
                using var stream = File.OpenRead(path);
                using var reader = new PEReader(stream);
                if (!reader.HasMetadata)
                {
                    continue;
                }

                var metadata = reader.GetMetadataReader();
                foreach (var handle in metadata.TypeDefinitions)
                {
                    var definition = metadata.GetTypeDefinition(handle);
                    if ((definition.Attributes & TypeAttributes.VisibilityMask) != TypeAttributes.Public)
                    {
                        continue;
                    }

                    var @namespace = metadata.GetString(definition.Namespace);

                    var simple = MetadataTypeNaming.Simple(metadata.GetString(definition.Name));
                    if (!byName.TryGetValue(simple, out var owners))
                    {
                        owners = new HashSet<string>(StringComparer.Ordinal);
                        byName[simple] = owners;
                    }

                    owners.Add(@namespace);
                }
            }
            catch (BadImageFormatException)
            {
                // 运行时目录里的原生库。
            }
        }

        return byName.ToDictionary(pair => pair.Key, pair => pair.Value.ToArray(), StringComparer.Ordinal);
    }

    /// <summary>
    /// 给整棵语法树补 <c>using</c> 并收全名。<paramref name="ownNamespace"/> 是文件自己的命名
    /// 空间（本命名空间不必 using）。
    /// </summary>
    public CompilationUnitSyntax Apply(CompilationUnitSyntax unit, string ownNamespace)
    {
        ArgumentNullException.ThrowIfNull(unit);
        var used = new HashSet<string>(StringComparer.Ordinal);
        foreach (var name in unit.DescendantNodes().OfType<QualifiedNameSyntax>())
        {
            var leftText = name.Left.ToString();
            if (_namespaces.Contains(leftText))
            {
                used.Add(leftText);
            }
        }

        // 表达式位置的静态类型访问（如 `UnityEngine.Mathf.Abs(x)`）在 Roslyn 中是 MemberAccessExpressionSyntax 而非 QualifiedNameSyntax：
        // 同步纳入 using 收集，使文件顶部补齐命名空间并让 Shortener 收短表达式中的静态类型限定前缀。
        foreach (var access in unit.DescendantNodes().OfType<MemberAccessExpressionSyntax>())
        {
            if (access.IsKind(SyntaxKind.SimpleMemberAccessExpression))
            {
                var leftText = access.Expression.ToString();
                if (_namespaces.Contains(leftText))
                {
                    used.Add(leftText);
                }
            }
        }

        if (_awaitExtensions.Count > 0 && unit.DescendantNodes().OfType<AwaitExpressionSyntax>().Any())
        {
            // 文件已引用的命名空间里若已有针对同一目标类型的 GetAwaiter(x) 扩展（如已用 Cysharp.Threading.Tasks），
            // 不再把其它无关命名空间（如 TTSDK.ExtensionMethods）并入 using，避免对同一 awaitable 产生 CS0121 二义性。
            var coveredTargets = new HashSet<int>();
            foreach (var existingNs in used)
            {
                if (_awaitExtensions.TryGetValue(existingNs, out var targets))
                {
                    coveredTargets.UnionWith(targets);
                }
            }

            foreach (var (ns, targets) in _awaitExtensions
                         .OrderByDescending(pair => pair.Value.Count)
                         .ThenBy(pair => pair.Key, StringComparer.Ordinal))
            {
                if (used.Contains(ns) || targets.Overlaps(coveredTargets))
                {
                    continue;
                }

                used.Add(ns);
                coveredTargets.UnionWith(targets);
            }
        }

        if (used.Count == 0)
        {
            return unit;
        }

        // 本命名空间（连同外层命名空间）里的类型不写前缀本来就找得到，但它参与遮挡判断：同名时不能收。
        var visible = new HashSet<string>(used, StringComparer.Ordinal);
        var enclosing = Enclosing(ownNamespace);
        visible.UnionWith(enclosing);
        var namespaced = NamespaceMembers(enclosing);
        var shadowedRoots = ShadowedGlobalRoots(enclosing);
        var aliases = Aliases(unit, visible, enclosing, namespaced);
        var shortened = (CompilationUnitSyntax)new Shortener(this, visible, aliases, namespaced, shadowedRoots, enclosing, ownNamespace ?? string.Empty).Visit(unit)!;
        var directives = used
            .OrderBy(name => name.StartsWith("System", StringComparison.Ordinal) ? 0 : 1)
            .ThenBy(name => name, StringComparer.Ordinal)
            .Select(name => SyntaxFactory.UsingDirective(SyntaxFactory.ParseName(name)))
            .Concat(aliases
                .OrderBy(pair => pair.Key, StringComparer.Ordinal)
                .Select(pair => SyntaxFactory.UsingDirective(
                    SyntaxFactory.NameEquals(pair.Key),
                    SyntaxFactory.ParseName(pair.Value + "." + pair.Key))));
        return shortened.WithUsings(SyntaxFactory.List(directives));
    }

    /// <summary>
    /// 从文件所在处逐层往外（含全局）看得见的子命名空间短名。查简单名时外层命名空间的成员排在编译单元的 using / 别名之前：
    /// sanandreas <c>namespace SanAndreasUnity.Stats</c> 里的 <c>Stats</c> 先找到 <c>SanAndreasUnity</c> 下的命名空间 <c>Stats</c>，
    /// <c>SanAndreasUnity.Utilities.Stats.GetStatsContext</c> 收成 <c>Stats.GetStatsContext</c> 就成了命名空间里找类型（CS0234）。
    /// 这些名字不收短、也不加别名。
    /// </summary>
    private HashSet<string> NamespaceMembers(HashSet<string> enclosing)
    {
        var members = new HashSet<string>(StringComparer.Ordinal);
        foreach (var name in _namespaces)
        {
            for (var value = name; value.Length > 0;)
            {
                var dot = value.LastIndexOf('.');
                var parent = dot < 0 ? string.Empty : value[..dot];
                if (parent.Length == 0 || enclosing.Contains(parent))
                {
                    members.Add(value[(dot + 1)..]);
                }

                value = parent;
            }
        }

        return members;
    }

    /// <summary>文件的命名空间与它的各层外层（不含全局）。</summary>
    private static HashSet<string> Enclosing(string ownNamespace)
    {
        var chain = new HashSet<string>(StringComparer.Ordinal);
        for (var value = ownNamespace ?? string.Empty; value.Length > 0;)
        {
            chain.Add(value);
            var dot = value.LastIndexOf('.');
            value = dot < 0 ? string.Empty : value[..dot];
        }

        return chain;
    }

    /// <summary>
    /// 收不短的短名（可见处不止一个同名类型）里，本文件只引用了其中一个命名空间的那个、又不是泛型（别名不能带类型参数）的，
    /// 用 <c>using 短名 = 命名空间.短名;</c> 指定：编译单元的别名排在 using 进来的命名空间之前。
    /// 本文件命名空间链与全局命名空间的同名类型排在别名之前，有就不收。
    /// </summary>
    private Dictionary<string, string> Aliases(CompilationUnitSyntax unit, HashSet<string> visible, HashSet<string> enclosing, HashSet<string> namespaced)
    {
        var referenced = new Dictionary<string, HashSet<string>>(StringComparer.Ordinal);
        var generic = new HashSet<string>(StringComparer.Ordinal);
        void RecordReference(string prefix, SimpleNameSyntax right)
        {
            if (!_namespaces.Contains(prefix))
            {
                return;
            }

            var simple = right.Identifier.ValueText;
            if (IsUnique(prefix, simple, visible)
                || !_byName.TryGetValue(simple, out var owners)
                || !owners.Contains(prefix))
            {
                return;
            }

            if (right is GenericNameSyntax)
            {
                generic.Add(simple);
            }

            if (!referenced.TryGetValue(simple, out var prefixes))
            {
                prefixes = new HashSet<string>(StringComparer.Ordinal);
                referenced[simple] = prefixes;
            }

            prefixes.Add(prefix);
        }

        foreach (var name in unit.DescendantNodes().OfType<QualifiedNameSyntax>())
        {
            if (name.Right is SimpleNameSyntax right)
            {
                RecordReference(name.Left.ToString(), right);
            }
        }

        foreach (var access in unit.DescendantNodes().OfType<MemberAccessExpressionSyntax>())
        {
            if (access.IsKind(SyntaxKind.SimpleMemberAccessExpression)
                && access.Name is SimpleNameSyntax right)
            {
                RecordReference(access.Expression.ToString(), right);
            }
        }

        var aliases = new Dictionary<string, string>(StringComparer.Ordinal);
        foreach (var (simple, prefixes) in referenced)
        {
            if (prefixes.Count == 1
                && !generic.Contains(simple)
                && !namespaced.Contains(simple)
                && !_globalTypes.Contains(simple)
                && !_byName[simple].Overlaps(enclosing))
            {
                aliases[simple] = prefixes.Single();
            }
        }

        return aliases;
    }

    /// <summary>
    /// 这个短名在当前可见的命名空间里是不是只对应 <paramref name="prefix"/> 里的那一个类型
    /// （全局命名空间的同名类型排在 using 之前，在场就不算）。
    /// </summary>
    private bool IsUnique(string prefix, string simple, HashSet<string> visible)
    {
        if (_globalTypes.Contains(simple)
            || !_byName.TryGetValue(simple, out var owners)
            || !owners.Contains(prefix))
        {
            return false;
        }

        var matches = 0;
        foreach (var owner in owners)
        {
            if (visible.Contains(owner) && ++matches > 1)
            {
                return false;
            }
        }

        return matches == 1;
    }

    /// <summary>
    /// 收短的前提还有一条：外层类型（逐层）没有同名成员。表达式里的简单名先找外层类型的成员，Ped 自己有 <c>static int LayerMask</c> 时
    /// 体里的 <c>LayerMask.NameToLayer("Player")</c> 绑到那个 int 上（CS1061）——源码写的是 <c>UnityEngine.LayerMask</c>，留全名。
    /// 类型位置（字段类型、转换、typeof、类型实参）上查的只是类型：只有同名的嵌套类型、外层类型自己的名字挡得住。
    /// 指的就是外层类型本身（Ped 里的 <c>SanAndreasUnity.Behaviours.Ped.PedBoneLayerName</c>）时收短了还是它，照收。
    /// 字段 / 属性的类型就是这个同名类型（<c>Camera Camera</c>）也照收：C# 的「Color Color」规则（ECMA-334 §12.8.7.2）让
    /// <c>Camera.main</c> 仍绑到类型。
    /// </summary>
    /// <summary>
    /// 在本文件外层命名空间链内被同名的子命名空间或类型遮挡的顶层全局根名（例如在 <c>namespace Game.System</c> 里，
    /// <c>System.IDisposable</c> 会先绑到子命名空间 <c>Game.System</c>，必须写成 <c>global::System.IDisposable</c>）。
    /// </summary>
    private HashSet<string> ShadowedGlobalRoots(HashSet<string> enclosing)
    {
        var shadowed = new HashSet<string>(StringComparer.Ordinal);
        if (enclosing.Count == 0)
        {
            return shadowed;
        }

        // 外层命名空间下的子命名空间短名（排除顶层全局名本身）
        foreach (var name in _namespaces)
        {
            for (var value = name; value.Length > 0;)
            {
                var dot = value.LastIndexOf('.');
                if (dot > 0)
                {
                    var parent = value[..dot];
                    if (enclosing.Contains(parent))
                    {
                        shadowed.Add(value[(dot + 1)..]);
                    }
                }

                value = dot < 0 ? string.Empty : value[..dot];
            }
        }

        // 外层命名空间链里声明的同名类型（例如 namespace Game { class System {} } 会遮挡全局 System.*）
        foreach (var (simple, owners) in _byName)
        {
            if (owners.Overlaps(enclosing))
            {
                shadowed.Add(simple);
            }
        }

        return shadowed;
    }

    /// <summary>
    /// 将基类链上所有派生类可见的继承成员（属性 / 方法 / 事件）并入遮挡表：
    /// 例如 <c>BotSpawner : Fusion.NetworkBehaviour</c> 从基类继承了实例属性 <c>public NetworkObject Object { get; }</c>，
    /// 表达式里的简单名 <c>Object</c> 会先绑到该实例属性而非 <c>using Object = UnityEngine.Object;</c>（CS0176）。
    /// 对属性同时记录其声明类型的规范全名，保留 C# "Color Color" 规则（属性类型就是该同名类型时照旧收短）。
    /// </summary>
    private void AddInheritedMembers(
        string selfFullName,
        Dictionary<string, string> types,
        Dictionary<string, string?> members)
    {
        if (_naming is null
            || string.IsNullOrEmpty(selfFullName)
            || !_typeIndexByFullName.TryGetValue(selfFullName, out var derivedIndex))
        {
            return;
        }

        var derivedImage = _typeImageIndex.GetValueOrDefault(derivedIndex, -1);
        var visited = new HashSet<int> { derivedIndex };
        var current = _model.TypeAt(derivedIndex);
        ImmutableArray<Il2CppTypeNode> currentTypeArgs = default;
        for (var depth = 0; depth < 16 && current is not null && current.ParentTypeIndex >= 0; depth++)
        {
            var rawParentNode = _naming.Node(current.ParentTypeIndex);
            var unwrappedParent = UnwrapTypeNode(rawParentNode);
            if (unwrappedParent?.TypeDefinitionIndex is not { } parentIndex
                || !visited.Add(parentIndex)
                || _model.TypeAt(parentIndex) is not { } parent)
            {
                break;
            }

            var nextTypeArgs = unwrappedParent.Kind == Il2CppTypeGraph.GenericInstance && !unwrappedParent.Arguments.IsDefaultOrEmpty
                ? [.. unwrappedParent.Arguments.Select(arg => SubstituteVar(arg, currentTypeArgs))]
                : ImmutableArray<Il2CppTypeNode>.Empty;

            MetadataMethodMember? Accessor(MetadataTypeMembers owner, int relative) =>
                relative >= 0 && relative < owner.Methods.Count && owner.Methods.Start + relative < _model.Methods.Length
                    ? _model.Methods[owner.Methods.Start + relative]
                    : null;

            var sameAssembly = derivedImage >= 0 && _typeImageIndex.GetValueOrDefault(parentIndex, -2) == derivedImage;

            // 继承的可见字段（含字段类型，以保留 C# Color Color 规则）。
            for (var f = parent.Fields.Start; f < parent.Fields.End && f < _model.Fields.Length; f++)
            {
                var field = _model.Fields[f];
                var fieldNode = _naming.Node(field.TypeIndex);
                if (fieldNode is not null && !IsInheritedFieldVisible(fieldNode.Attributes, sameAssembly))
                {
                    continue;
                }

                members.TryAdd(field.Name, RenderMemberType(field.TypeIndex, nextTypeArgs));
            }

            // 继承的可见嵌套类型：同时遮挡类型位和表达式位上的同名简单名。
            for (var n = parent.NestedTypes.Start; n < parent.NestedTypes.End && n < _model.NestedTypeIndices.Length; n++)
            {
                var nestedIndex = _model.NestedTypeIndices[n];
                if (_model.TypeAt(nestedIndex) is not { } nested)
                {
                    continue;
                }

                if (!IsInheritedNestedTypeVisible(nested.Flags, sameAssembly))
                {
                    continue;
                }

                types.TryAdd(MetadataTypeNaming.Simple(nested.Name), string.Empty);
            }

            for (var p = Math.Max(0, parent.Properties.Start); p < parent.Properties.End && p < _model.Properties.Length; p++)
            {
                var prop = _model.Properties[p];
                // Il2CppPropertyDefinition.get / set 是相对于宿主类型 methodStart 的偏移下标，而非全表绝对下标。
                var getter = Accessor(parent, prop.Get);
                var setter = Accessor(parent, prop.Set);
                if (!IsInheritedMethodVisible(getter, sameAssembly) && !IsInheritedMethodVisible(setter, sameAssembly))
                {
                    continue;
                }

                string? propType = null;
                if (getter is not null)
                {
                    propType = RenderMemberType(getter.ReturnTypeIndex, nextTypeArgs);
                }
                else if (setter is not null
                    && setter.ParameterStart >= 0
                    && setter.ParameterCount > 0
                    && setter.ParameterStart + setter.ParameterCount - 1 < _model.Parameters.Length)
                {
                    propType = RenderMemberType(_model.Parameters[setter.ParameterStart + setter.ParameterCount - 1].TypeIndex, nextTypeArgs);
                }

                members.TryAdd(prop.Name, propType);
            }

            for (var e = Math.Max(0, parent.Events.Start); e < parent.Events.End && e < _model.Events.Length; e++)
            {
                var evt = _model.Events[e];
                var add = Accessor(parent, evt.Add);
                if (IsInheritedMethodVisible(add, sameAssembly))
                {
                    members.TryAdd(evt.Name, null);
                }
            }

            for (var m = Math.Max(0, parent.Methods.Start); m < parent.Methods.End && m < _model.Methods.Length; m++)
            {
                var method = _model.Methods[m];
                if ((method.Flags & 0x0800) != 0 || !IsInheritedMethodVisible(method, sameAssembly))
                {
                    continue;
                }

                members.TryAdd(MetadataTypeNaming.Simple(method.Name), null);
            }

            currentTypeArgs = nextTypeArgs;
            current = parent;
        }
    }

    private static Il2CppTypeNode? UnwrapTypeNode(Il2CppTypeNode? node)
    {
        for (var depth = 0; depth < 8 && node is not null; depth++)
        {
            if (node.TypeDefinitionIndex is not null || node.Element is null)
            {
                return node;
            }

            node = node.Element;
        }

        return node;
    }

    private string? RenderMemberType(int typeIndex, ImmutableArray<Il2CppTypeNode> classTypeArgs)
    {
        if (_naming is null)
        {
            return null;
        }

        if (classTypeArgs.IsDefaultOrEmpty || _naming.Node(typeIndex) is not { } node)
        {
            return _naming.Render(typeIndex);
        }

        var substituted = SubstituteVar(node, classTypeArgs);
        return ReferenceEquals(substituted, node) ? _naming.Render(typeIndex) : _naming.Render(substituted);
    }

    private Il2CppTypeNode SubstituteVar(Il2CppTypeNode node, ImmutableArray<Il2CppTypeNode> classTypeArgs, int depth = 0)
    {
        if (depth > 8 || classTypeArgs.IsDefaultOrEmpty)
        {
            return node;
        }

        if (node.Kind == Il2CppTypeGraph.Var
            && node.GenericParameterIndex is { } gpIndex
            && gpIndex >= 0
            && gpIndex < _model.GenericParameters.Length)
        {
            var number = _model.GenericParameters[gpIndex].Number;
            if (number >= 0 && number < classTypeArgs.Length)
            {
                return classTypeArgs[number];
            }
        }

        var element = node.Element is not null ? SubstituteVar(node.Element, classTypeArgs, depth + 1) : null;
        var argsChanged = false;
        ImmutableArray<Il2CppTypeNode> newArgs = node.GenericArguments;
        if (!node.Arguments.IsDefaultOrEmpty)
        {
            var builder = ImmutableArray.CreateBuilder<Il2CppTypeNode>(node.Arguments.Length);
            foreach (var arg in node.Arguments)
            {
                var subArg = SubstituteVar(arg, classTypeArgs, depth + 1);
                if (!ReferenceEquals(subArg, arg))
                {
                    argsChanged = true;
                }

                builder.Add(subArg);
            }

            if (argsChanged)
            {
                newArgs = builder.MoveToImmutable();
            }
        }

        return !ReferenceEquals(element, node.Element) || argsChanged
            ? node with { Element = element, GenericArguments = newArgs }
            : node;
    }

    private static bool IsInheritedMethodVisible(MetadataMethodMember? method, bool sameAssembly)
    {
        if (method is null)
        {
            return false;
        }

        // ECMA-335 MethodAttributes.MemberAccessMask: 1=Private, 2=FamANDAssem, 3=Assem, 4=Family, 5=FamORAssem, 6=Public
        return (method.Flags & 0x07) switch
        {
            0x04 or 0x05 or 0x06 => true,
            0x02 or 0x03 => sameAssembly,
            _ => false
        };
    }

    private static bool IsInheritedFieldVisible(int fieldAttrs, bool sameAssembly) =>
        (fieldAttrs & 0x07) switch
        {
            0x04 or 0x05 or 0x06 => true,
            0x02 or 0x03 => sameAssembly,
            _ => false
        };

    private static bool IsInheritedNestedTypeVisible(uint typeFlags, bool sameAssembly) =>
        (typeFlags & 0x07) switch
        {
            0x02 or 0x04 or 0x07 => true, // NestedPublic, NestedFamily, NestedFamORAssem
            0x05 or 0x06 => sameAssembly, // NestedAssembly, NestedFamANDAssem
            _ => false
        };

    private sealed class Shortener(
        CSharpShellUsings owner,
        HashSet<string> visible,
        Dictionary<string, string> aliases,
        HashSet<string> namespaced,
        HashSet<string> shadowedRoots,
        HashSet<string> enclosing,
        string ownNamespace)
        : CSharpSyntaxRewriter
    {
        /// <summary>
        /// 逐层外层类型：在场的类型短名 → 全名（嵌套类型的全名不会是「命名空间.短名」，记空）；其余成员名 → 字段 / 属性的类型原文
        /// （别的成员记空）。类型短名先查，同名成员表里不必再记。
        /// </summary>
        private readonly Stack<(Dictionary<string, string> Types, Dictionary<string, string?> Members)> _members = new();

        /// <summary>当前成员/局部函数/lambda 作用域内的局部、形参名（遮挡表达式里的简单名，如 `int Time` 遮挡 `UnityEngine.Time`）。</summary>
        private readonly Stack<HashSet<string>> _locals = new();

        /// <summary>当前类型/方法/局部函数作用域内的泛型类型参数名（同时遮挡类型位和表达式位上的简单名）。</summary>
        private readonly Stack<HashSet<string>> _typeParameters = new();

        public override SyntaxNode? VisitClassDeclaration(ClassDeclarationSyntax node) => Within(node, () => base.VisitClassDeclaration(node));

        // 命名空间声明头部的名称（`namespace A.B.C;` / `namespace A.B.C { ... }`）在 C# 中绝不允许使用 `global::` 别名限定（CS7000），也不应被收短。
        public override SyntaxNode? VisitNamespaceDeclaration(NamespaceDeclarationSyntax node) =>
            node.WithExterns(VisitList(node.Externs))
                .WithUsings(VisitList(node.Usings))
                .WithMembers(VisitList(node.Members));

        public override SyntaxNode? VisitFileScopedNamespaceDeclaration(FileScopedNamespaceDeclarationSyntax node) =>
            node.WithExterns(VisitList(node.Externs))
                .WithUsings(VisitList(node.Usings))
                .WithMembers(VisitList(node.Members));

        public override SyntaxNode? VisitInitializerExpression(InitializerExpressionSyntax node) =>
            node.IsKind(SyntaxKind.ArrayInitializerExpression)
            && node.Expressions.Count > 64
            && node.Expressions[0] is LiteralExpressionSyntax
                ? node
                : base.VisitInitializerExpression(node);

        public override SyntaxNode? VisitStructDeclaration(StructDeclarationSyntax node) => Within(node, () => base.VisitStructDeclaration(node));

        public override SyntaxNode? VisitInterfaceDeclaration(InterfaceDeclarationSyntax node) => Within(node, () => base.VisitInterfaceDeclaration(node));

        public override SyntaxNode? VisitMethodDeclaration(MethodDeclarationSyntax node) =>
            WithinCallable(node, node.ParameterList, node.TypeParameterList, () => base.VisitMethodDeclaration(node));

        public override SyntaxNode? VisitConstructorDeclaration(ConstructorDeclarationSyntax node) =>
            WithinCallable(node, node.ParameterList, null, () => base.VisitConstructorDeclaration(node));

        public override SyntaxNode? VisitOperatorDeclaration(OperatorDeclarationSyntax node) =>
            WithinCallable(node, node.ParameterList, null, () => base.VisitOperatorDeclaration(node));

        public override SyntaxNode? VisitConversionOperatorDeclaration(ConversionOperatorDeclarationSyntax node) =>
            WithinCallable(node, node.ParameterList, null, () => base.VisitConversionOperatorDeclaration(node));

        public override SyntaxNode? VisitAccessorDeclaration(AccessorDeclarationSyntax node) =>
            WithinCallable(node, null, null, () => base.VisitAccessorDeclaration(node));

        public override SyntaxNode? VisitIndexerDeclaration(IndexerDeclarationSyntax node) =>
            WithinCallable(node, null, null, () => base.VisitIndexerDeclaration(node), node.ParameterList.Parameters);

        public override SyntaxNode? VisitLocalFunctionStatement(LocalFunctionStatementSyntax node) =>
            WithinCallable(node, node.ParameterList, node.TypeParameterList, () => base.VisitLocalFunctionStatement(node));

        public override SyntaxNode? VisitSimpleLambdaExpression(SimpleLambdaExpressionSyntax node) =>
            WithinCallable(node, null, null, () => base.VisitSimpleLambdaExpression(node), [node.Parameter]);

        public override SyntaxNode? VisitParenthesizedLambdaExpression(ParenthesizedLambdaExpressionSyntax node) =>
            WithinCallable(node, node.ParameterList, null, () => base.VisitParenthesizedLambdaExpression(node));

        public override SyntaxNode? VisitAnonymousMethodExpression(AnonymousMethodExpressionSyntax node) =>
            WithinCallable(node, node.ParameterList, null, () => base.VisitAnonymousMethodExpression(node));

        private SyntaxNode? WithinCallable(
            SyntaxNode scopeNode,
            ParameterListSyntax? parameterList,
            TypeParameterListSyntax? typeParameterList,
            Func<SyntaxNode?> visit,
            IEnumerable<ParameterSyntax>? extraParameters = null)
        {
            var localNames = new HashSet<string>(StringComparer.Ordinal);
            if (parameterList is not null)
            {
                foreach (var p in parameterList.Parameters)
                {
                    localNames.Add(p.Identifier.ValueText);
                }
            }

            if (extraParameters is not null)
            {
                foreach (var p in extraParameters)
                {
                    localNames.Add(p.Identifier.ValueText);
                }
            }

            foreach (var node in scopeNode.DescendantNodes(n =>
                         n == scopeNode
                         || n is not (BaseTypeDeclarationSyntax or LocalFunctionStatementSyntax or AnonymousFunctionExpressionSyntax)))
            {
                switch (node)
                {
                    case VariableDeclaratorSyntax v:
                        localNames.Add(v.Identifier.ValueText);
                        break;
                    case SingleVariableDesignationSyntax d:
                        localNames.Add(d.Identifier.ValueText);
                        break;
                    case ForEachStatementSyntax f:
                        localNames.Add(f.Identifier.ValueText);
                        break;
                    case CatchDeclarationSyntax c when !string.IsNullOrEmpty(c.Identifier.ValueText):
                        localNames.Add(c.Identifier.ValueText);
                        break;
                    case LocalFunctionStatementSyntax lf when lf != scopeNode:
                        localNames.Add(lf.Identifier.ValueText);
                        break;
                }
            }

            HashSet<string>? typeParams = null;
            if (typeParameterList is { Parameters.Count: > 0 })
            {
                typeParams = new HashSet<string>(
                    typeParameterList.Parameters.Select(p => p.Identifier.ValueText),
                    StringComparer.Ordinal);
                _typeParameters.Push(typeParams);
            }

            _locals.Push(localNames);
            try
            {
                return visit();
            }
            finally
            {
                _locals.Pop();
                if (typeParams is not null)
                {
                    _typeParameters.Pop();
                }
            }
        }

        private bool IsLocalShadowed(string name) =>
            _locals.Any(scope => scope.Contains(name));

        private bool IsTypeParameterShadowed(string name) =>
            _typeParameters.Any(scope => scope.Contains(name));

        private SyntaxNode? Within(TypeDeclarationSyntax type, Func<SyntaxNode?> visit)
        {
            var typeChain = string.Join('.', type.AncestorsAndSelf().OfType<BaseTypeDeclarationSyntax>().Reverse().Select(item => item.Identifier.ValueText));
            var nsNode = type.Ancestors().OfType<BaseNamespaceDeclarationSyntax>().FirstOrDefault();
            var nsPrefix = nsNode is not null
                ? string.Join('.', nsNode.AncestorsAndSelf().OfType<BaseNamespaceDeclarationSyntax>().Reverse().Select(item => item.Name.ToString()))
                : string.Empty;
            var self = string.IsNullOrEmpty(nsPrefix) ? typeChain : $"{nsPrefix}.{typeChain}";
            var types = new Dictionary<string, string>(StringComparer.Ordinal) { [type.Identifier.ValueText] = self };
            foreach (var nested in type.Members)
            {
                var nestedType = nested switch
                {
                    BaseTypeDeclarationSyntax declared => declared.Identifier.ValueText,
                    DelegateDeclarationSyntax @delegate => @delegate.Identifier.ValueText,
                    _ => null
                };
                if (nestedType is not null)
                {
                    types[nestedType] = string.Empty;
                }
            }

            var members = new Dictionary<string, string?>(StringComparer.Ordinal);
            owner.AddInheritedMembers(self, types, members);
            foreach (var (name, declared) in type.Members.SelectMany(MemberNames))
            {
                members[name] = declared;
            }

            HashSet<string>? typeParams = null;
            if (type.TypeParameterList is { Parameters.Count: > 0 })
            {
                typeParams = new HashSet<string>(
                    type.TypeParameterList.Parameters.Select(p => p.Identifier.ValueText),
                    StringComparer.Ordinal);
                _typeParameters.Push(typeParams);
            }

            _members.Push((types, members));
            try
            {
                return visit();
            }
            finally
            {
                _members.Pop();
                if (typeParams is not null)
                {
                    _typeParameters.Pop();
                }
            }
        }

        private static IEnumerable<(string Name, string? Type)> MemberNames(MemberDeclarationSyntax member) =>
            member switch
            {
                BaseFieldDeclarationSyntax field => field.Declaration.Variables.Select(variable => (variable.Identifier.ValueText, (string?)field.Declaration.Type.ToString())),
                PropertyDeclarationSyntax property => [(property.Identifier.ValueText, property.Type.ToString())],
                MethodDeclarationSyntax method => [(method.Identifier.ValueText, null)],
                EventDeclarationSyntax @event => [(@event.Identifier.ValueText, null)],
                _ => []
            };

        public override SyntaxNode? VisitQualifiedName(QualifiedNameSyntax node)
        {
            // 先收里层：`A.B.List<C.D.Thing>` 的类型实参也要一起收。
            var visited = (QualifiedNameSyntax)base.VisitQualifiedName(node)!;
            var prefix = node.Left.ToString();
            var simple = visited.Right switch
            {
                GenericNameSyntax generic => generic.Identifier.ValueText,
                SimpleNameSyntax name => name.Identifier.ValueText,
                _ => null
            };
            var isAttributeName = node.Parent is AttributeSyntax;
            var lookupName = simple is not null
                && isAttributeName
                && (!owner._byName.TryGetValue(simple, out var directOwners) || !directOwners.Contains(prefix))
                && owner._byName.TryGetValue(simple + "Attribute", out var attrOwners)
                && attrOwners.Contains(prefix)
                    ? simple + "Attribute"
                    : simple;
            if (simple is not null
                && lookupName is not null
                && owner._namespaces.Contains(prefix)
                && !namespaced.Contains(simple)
                && !namespaced.Contains(lookupName)
                && !IsTypeParameterShadowed(simple)
                && (SyntaxFacts.IsInNamespaceOrTypeContext(node) || !IsLocalShadowed(simple))
                && !_members.Any(scope => scope.Types.TryGetValue(simple, out var declared)
                    ? declared != prefix + "." + simple
                    : !SyntaxFacts.IsInNamespaceOrTypeContext(node)
                        && scope.Members.TryGetValue(simple, out var memberType)
                        && memberType != prefix + "." + simple)
                && (owner.IsUnique(prefix, lookupName, visible)
                    || visited.Right is not GenericNameSyntax
                        && aliases.TryGetValue(simple, out var aliased)
                        && string.Equals(aliased, prefix, StringComparison.Ordinal)))
            {
                return visited.Right.WithTriviaFrom(visited);
            }

            // 未收短的限定名：若其最左侧顶层根段是命名空间且被外层命名空间或外层类型的成员/类型名遮挡
            // （含 `namespace A; class A` 下的 `A.Other` 与嵌套类型 `A.A.Nested`），补 global:: 防 CS0234/CS0426。
            // 注意检查原始节点 `node.Parent`（重写后的 `visited` 是游离节点，Parent 恒为 null），并排除命名空间声明头（CS7000）。
            if (node.Parent is not QualifiedNameSyntax
                && node.Parent is not BaseNamespaceDeclarationSyntax
                && HasNamespacePrefix(visited, out var namespacePrefix))
            {
                var root = LeftmostIdentifier(visited);
                if (root is not null && IsGlobalRootShadowed(root.Identifier.ValueText, namespacePrefix))
                {
                    var globalQualified = SyntaxFactory.AliasQualifiedName(
                        SyntaxFactory.IdentifierName(SyntaxFactory.Token(SyntaxKind.GlobalKeyword)),
                        root.WithoutLeadingTrivia()).WithLeadingTrivia(root.GetLeadingTrivia());
                    return visited.ReplaceNode(root, globalQualified);
                }
            }

            return visited;
        }

        public override SyntaxNode? VisitMemberAccessExpression(MemberAccessExpressionSyntax node)
        {
            var visited = (MemberAccessExpressionSyntax)base.VisitMemberAccessExpression(node)!;
            if (!visited.IsKind(SyntaxKind.SimpleMemberAccessExpression))
            {
                return visited;
            }

            var prefix = node.Expression.ToString();
            var simple = visited.Name switch
            {
                GenericNameSyntax generic => generic.Identifier.ValueText,
                SimpleNameSyntax name => name.Identifier.ValueText,
                _ => null
            };
            if (simple is not null
                && owner._namespaces.Contains(prefix)
                && !namespaced.Contains(simple)
                && !IsTypeParameterShadowed(simple)
                && !IsLocalShadowed(simple)
                && !_members.Any(scope => scope.Types.TryGetValue(simple, out var declared)
                    ? declared != prefix + "." + simple
                    : scope.Members.ContainsKey(simple))
                && (owner.IsUnique(prefix, simple, visible)
                    || visited.Name is not GenericNameSyntax
                        && aliases.TryGetValue(simple, out var aliased)
                        && string.Equals(aliased, prefix, StringComparison.Ordinal)))
            {
                return visited.Name.WithTriviaFrom(visited);
            }

            if (node.Parent is not MemberAccessExpressionSyntax
                && HasNamespacePrefix(visited, out var accessNsPrefix))
            {
                var root = LeftmostExpressionIdentifier(visited);
                if (root is not null && IsGlobalRootShadowed(root.Identifier.ValueText, accessNsPrefix))
                {
                    var globalQualified = SyntaxFactory.AliasQualifiedName(
                        SyntaxFactory.IdentifierName(SyntaxFactory.Token(SyntaxKind.GlobalKeyword)),
                        root.WithoutLeadingTrivia()).WithLeadingTrivia(root.GetLeadingTrivia());
                    return visited.ReplaceNode(root, globalQualified);
                }
            }

            return visited;
        }

        private bool IsKnownMemberOfNamespace(string ns, SimpleNameSyntax nextSegment)
        {
            var simple = nextSegment.Identifier.ValueText;
            if (string.IsNullOrEmpty(simple))
            {
                return false;
            }

            if (owner._namespaces.Contains(ns + "." + simple))
            {
                return true;
            }

            if (owner._byName.TryGetValue(simple, out var typeNamespaces) && typeNamespaces.Contains(ns))
            {
                return true;
            }

            if (nextSegment is not GenericNameSyntax
                && owner._byName.TryGetValue(simple + "Attribute", out var attrNamespaces)
                && attrNamespaces.Contains(ns))
            {
                return true;
            }

            return false;
        }

        private bool HasNamespacePrefix(QualifiedNameSyntax name, out string namespacePrefix)
        {
            var parent = name;
            var current = name.Left;
            while (true)
            {
                var text = current.ToString();
                if (owner._namespaces.Contains(text) && IsKnownMemberOfNamespace(text, parent.Right))
                {
                    namespacePrefix = text;
                    return true;
                }

                if (current is QualifiedNameSyntax qualified)
                {
                    parent = qualified;
                    current = qualified.Left;
                    continue;
                }

                namespacePrefix = string.Empty;
                return false;
            }
        }

        private bool HasNamespacePrefix(MemberAccessExpressionSyntax access, out string namespacePrefix)
        {
            var parent = access;
            var current = access.Expression;
            while (true)
            {
                var text = current.ToString();
                if (owner._namespaces.Contains(text) && IsKnownMemberOfNamespace(text, parent.Name))
                {
                    namespacePrefix = text;
                    return true;
                }

                if (current is MemberAccessExpressionSyntax inner && inner.IsKind(SyntaxKind.SimpleMemberAccessExpression))
                {
                    parent = inner;
                    current = inner.Expression;
                    continue;
                }

                namespacePrefix = string.Empty;
                return false;
            }
        }

        private static IdentifierNameSyntax? LeftmostIdentifier(NameSyntax name) =>
            name switch
            {
                QualifiedNameSyntax qualified => LeftmostIdentifier(qualified.Left),
                IdentifierNameSyntax identifier => identifier,
                _ => null
            };

        private static IdentifierNameSyntax? LeftmostExpressionIdentifier(ExpressionSyntax expression) =>
            expression switch
            {
                MemberAccessExpressionSyntax access when access.IsKind(SyntaxKind.SimpleMemberAccessExpression) =>
                    LeftmostExpressionIdentifier(access.Expression),
                QualifiedNameSyntax qualified => LeftmostIdentifier(qualified.Left),
                IdentifierNameSyntax identifier => identifier,
                _ => null
            };

        private bool IsGlobalRootShadowed(string rootName, string fullPrefix)
        {
            // 类/结构体作用域在命名空间作用域之内：即便处于 `namespace A` 中，只要外层类型自身或成员/嵌套类型叫 `A`
            // （如 `namespace AnimationInstancing; public class AnimationInstancing`），裸写 `A.B` 会绑到类 `A` 而非命名空间 `A`（CS0426）。
            if (_members.Any(scope =>
                scope.Types.TryGetValue(rootName, out var declared) && declared != fullPrefix
                || scope.Members.ContainsKey(rootName)))
            {
                return true;
            }

            if (IsLocalShadowed(rootName) || IsTypeParameterShadowed(rootName))
            {
                return true;
            }

            // 同理，若当前命名空间或其任意外层命名空间里声明了与命名空间根同名的顶层类型或子命名空间
            // （如 `namespace A { class A {} } namespace A.B { class C { A.Other x; } }`），
            // 裸写 `A` 同样先绑到类型 `A.A` 而非命名空间 `A`。
            if (ownNamespace == rootName
                || ownNamespace.StartsWith(rootName + ".", StringComparison.Ordinal))
            {
                if (owner._byName.TryGetValue(rootName, out var owners) && owners.Overlaps(enclosing))
                {
                    return true;
                }
            }

            return shadowedRoots.Contains(rootName);
        }
    }
}
