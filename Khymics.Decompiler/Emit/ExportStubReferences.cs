using System.Collections.Immutable;
using Khymics.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using System.Globalization;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 编译导出代码用的引用：基础类库用运行时自带的（元数据里的 mscorlib 被裁得只剩用到的成员，连 <c>float.PositiveInfinity</c> 都没有），
/// 其余程序集（引擎、第三方）按 global-metadata 的成员表发射成只有声明的源码，编成一个引用。
/// 这个游戏实际编译时看到的引擎和插件 API 就在元数据里（版本对得上、私有成员也还是私有），不依赖本机装了哪个 Unity。
/// 方法体不发，引用只提供符号，桩自己的编译错误不影响绑定。
/// </summary>
public static partial class ExportStubReferences
{
    private static readonly CSharpParseOptions Options = new(LanguageVersion.Latest);

    private static readonly HashSet<string> CompilerEmbeddedAttributeFullNames = new(StringComparer.Ordinal)
    {
        "System.Runtime.CompilerServices.NullableAttribute",
        "System.Runtime.CompilerServices.NullableContextAttribute",
        "System.Runtime.CompilerServices.IsReadOnlyAttribute",
        "System.Runtime.CompilerServices.IsUnmanagedAttribute",
        "System.Runtime.CompilerServices.IsByRefLikeAttribute",
        "System.Runtime.CompilerServices.RefSafetyRulesAttribute",
        "System.Runtime.CompilerServices.NativeIntegerAttribute",
        "System.Runtime.CompilerServices.ScopedRefAttribute",
        "System.Runtime.CompilerServices.CompilerFeatureRequiredAttribute",
        "System.Runtime.CompilerServices.RequiredMemberAttribute",
        "Microsoft.CodeAnalysis.EmbeddedAttribute",
        "System.Diagnostics.CodeAnalysis.EmbeddedAttribute"
    };

    /// <summary>基础类库的程序集：类型按运行时自带的算。运行时里没有的（Mono 独有、已移除的 API）仍发桩。</summary>
    private static bool IsFramework(string image) =>
        image.Equals("mscorlib.dll", StringComparison.OrdinalIgnoreCase)
        || image.Equals("netstandard.dll", StringComparison.OrdinalIgnoreCase)
        || image.StartsWith("System", StringComparison.OrdinalIgnoreCase)
        || image.StartsWith("Mono.", StringComparison.OrdinalIgnoreCase);

    /// <summary>
    /// 元数据里没有、但编译时存在的东西补上：C# 常量在调用方编译时就内联了，裁剪把字段删了（<c>Mathf.PI</c>）；
    /// 任务类型的 <c>[AsyncMethodBuilder]</c> 是特性，成员表里没有，少了它 <c>async UniTask</c> 编不过，方法的定值分析也不跑。
    /// 若外壳已经发过 <c>[AsyncMethodBuilder]</c>，绝不重复追加，避免 CS0579 破坏磁盘桩程序集发射。
    /// </summary>
    private static SyntaxTree Completed(SyntaxTree tree, MetadataTypeMembers type, IReadOnlyDictionary<int, MetadataTypeMembers> builders)
    {
        var root = tree.GetRoot();
        var rewritten = root;
        if (builders.TryGetValue(type.Index, out var builder)
            && root.DescendantNodes().OfType<TypeDeclarationSyntax>().FirstOrDefault() is { } taskLike
            && !HasAsyncMethodBuilderAttribute(taskLike))
        {
            var tick = builder.Name.IndexOf('`', StringComparison.Ordinal);
            var arity = tick >= 0 && int.TryParse(builder.Name[(tick + 1)..], NumberStyles.Integer, CultureInfo.InvariantCulture, out var parsedArity) && parsedArity > 0
                ? parsedArity
                : 0;
            var plain = tick < 0 ? builder.Name : builder.Name[..tick];
            var qualified = string.IsNullOrEmpty(builder.Namespace) ? plain : builder.Namespace + "." + plain;
            var open = arity == 0 ? qualified : qualified + "<" + new string(',', arity - 1) + ">";
            rewritten = root.ReplaceNode(taskLike, taskLike.AddAttributeLists(SyntaxFactory.AttributeList(SyntaxFactory.SingletonSeparatedList(
                SyntaxFactory.Attribute(
                    SyntaxFactory.ParseName("System.Runtime.CompilerServices.AsyncMethodBuilder"),
                    SyntaxFactory.ParseAttributeArgumentList($"(typeof({open}))"))))));
        }

        if (type.FullName == "UnityEngine.Mathf")
        {
            rewritten = rewritten.ReplaceNodes(
                rewritten.DescendantNodes().OfType<TypeDeclarationSyntax>().Take(1),
                (_, declaration) => declaration.AddMembers(
                [
                    .. new[] { "PI = 3.14159274f", "Infinity = float.PositiveInfinity", "NegativeInfinity = float.NegativeInfinity", "Deg2Rad = 0.0174532924f", "Rad2Deg = 57.29578f" }
                        .Where(item => !declaration.Members.OfType<FieldDeclarationSyntax>().Any(field => field.Declaration.Variables.Any(variable => item.StartsWith(variable.Identifier.ValueText + " ", StringComparison.Ordinal))))
                        .Select(item => SyntaxFactory.ParseMemberDeclaration($"public const float {item};")!)
                ]));
        }

        return ReferenceEquals(rewritten, root) ? tree : tree.WithRootAndOptions(rewritten, tree.Options);
    }

    private static bool HasAsyncMethodBuilderAttribute(TypeDeclarationSyntax declaration) =>
        declaration.AttributeLists
            .SelectMany(list => list.Attributes)
            .Any(attr =>
            {
                var name = attr.Name.ToString();
                return name.EndsWith("AsyncMethodBuilder", StringComparison.Ordinal)
                    || name.EndsWith("AsyncMethodBuilderAttribute", StringComparison.Ordinal);
            });

    /// <summary>
    /// 任务类型 → 它的 async 方法构建器，按 C# 对构建器的约定认（语言规范 task-type builder）：构建器有静态的 <c>Create()</c> 返回它自己，
    /// 它的 <c>Task</c> 属性的类型就是它构建的任务类型。<c>[AsyncMethodBuilder]</c> 是特性、成员表里没有，这层关系却在成员表里：
    /// 不看名字，也不看任务类型自己有没有 <c>GetAwaiter</c>（<c>UniTaskVoid</c> 没有，它照样是 async 方法的返回类型）。
    /// </summary>
    private static Dictionary<int, MetadataTypeMembers> TaskBuilders(MetadataMemberModel model, CSharpTypeShellEmitter emitter)
    {
        const int Static = 0x0010;
        var builders = new Dictionary<int, MetadataTypeMembers>();
        foreach (var image in model.Images)
        {
            for (var index = image.TypeStart; index < image.TypeStart + image.TypeCount; index++)
            {
                if (model.TypeAt(index) is not { } candidate || model.DeclaringTypes.ContainsKey(candidate.Index))
                {
                    continue;
                }

                int? built = null;
                var creates = false;
                for (var method = Math.Max(candidate.Methods.Start, 0); method < candidate.Methods.End && method < model.Methods.Length; method++)
                {
                    var member = model.Methods[method];
                    if (member.ParameterCount != 0)
                    {
                        continue;
                    }

                    if (member.Name == "get_Task")
                    {
                        built = emitter.DefinitionOf(member.ReturnTypeIndex);
                    }
                    else if (member.Name == "Create" && (member.Flags & Static) != 0)
                    {
                        creates |= emitter.DefinitionOf(member.ReturnTypeIndex) == candidate.Index;
                    }
                }

                if (creates && built is { } task && task != candidate.Index)
                {
                    builders.TryAdd(task, candidate);
                }
            }
        }

        return builders;
    }

    /// <summary>桩的文件路径前缀：和导出的源码一起编译、但不写回磁盘的那几棵树（见 <see cref="Build(MetadataMemberModel, CSharpTypeShellEmitter, Func{MetadataTypeMembers, bool}, out List{SyntaxTree})"/>）。</summary>
    public const string CompanionPrefix = "<companion>/";

    public static bool IsCompanion(SyntaxTree tree) => tree.FilePath.StartsWith(CompanionPrefix, StringComparison.Ordinal);

    public static List<MetadataReference> Build(MetadataMemberModel model, CSharpTypeShellEmitter emitter, Func<MetadataTypeMembers, bool> exported) =>
        Build(model, emitter, exported, out _);

    /// <summary>
    /// 授权给导出程序集的镜像（<c>[assembly: InternalsVisibleTo("Assembly-CSharp")]</c>，见 <see cref="FriendAssemblies"/>）：导出的代码看得见它的 internal，
    /// 桩里把 internal 写成 public（桩合在一个程序集里，没法按镜像各给一个友元声明）。别的镜像照旧。
    /// </summary>
    public static List<MetadataReference> Build(
        MetadataMemberModel model,
        CSharpTypeShellEmitter emitter,
        Func<MetadataTypeMembers, bool> exported,
        out List<SyntaxTree> companions,
        IReadOnlyDictionary<int, System.Collections.Immutable.ImmutableHashSet<string>>? friends,
        string? exportedAssembly)
    {
        var friendImages = friends is null || exportedAssembly is null
            ? null
            : friends.Where(entry => FriendAssemblies.Grants(entry.Value, exportedAssembly)).Select(entry => entry.Key).ToHashSet();
        return BuildCore(model, emitter, exported, out companions, friendImages);
    }

    /// <summary>
    /// 把友元程序集的 internal 声明（类型、成员、访问器）放宽为 public：
    /// 1) 绝不在 public 属性/索引器/事件上发射 <c>public set;</c>（避免 CS0273），而是直接剥除访问器上更窄的 internal 修饰符使其继承父成员的 public；
    /// 2) 绝不把非 public 父成员上的访问器放宽为比父成员更宽；
    /// 3) 对 <c>protected internal override</c> 保持原可见性（避免基类在非友元程序集时触发 CS0507）。
    /// </summary>
    private sealed class Befriended : CSharpSyntaxRewriter
    {
        public override SyntaxNode? Visit(SyntaxNode? node) =>
            base.Visit(node) switch
            {
                MemberDeclarationSyntax member when OpenedMember(member.Modifiers) is { } modifiers => member.WithModifiers(modifiers),
                AccessorDeclarationSyntax accessor when OpenedAccessor(accessor) is { } modifiers => accessor.WithModifiers(modifiers),
                var other => other
            };

        private static SyntaxTokenList? OpenedMember(SyntaxTokenList modifiers)
        {
            if (!modifiers.Any(SyntaxKind.InternalKeyword) || modifiers.Any(SyntaxKind.PrivateKeyword))
            {
                return null;
            }

            // protected internal override 若基类在非友元程序集（如 UnityEngine.CoreModule），擅自改成 public 会引发 CS0507；
            // 保留原可见性，若基类同在友元程序集且已公开，则由下游 CS0507 对齐器自动与基类对齐。
            if (modifiers.Any(SyntaxKind.OverrideKeyword) && modifiers.Any(SyntaxKind.ProtectedKeyword))
            {
                return null;
            }

            return SyntaxFactory.TokenList(
                modifiers
                    .Where(token => !token.IsKind(SyntaxKind.ProtectedKeyword))
                    .Select(token => token.IsKind(SyntaxKind.InternalKeyword)
                        ? SyntaxFactory.Token(token.LeadingTrivia, SyntaxKind.PublicKeyword, token.TrailingTrivia)
                        : token));
        }

        private static SyntaxTokenList? OpenedAccessor(AccessorDeclarationSyntax accessor)
        {
            var modifiers = accessor.Modifiers;
            if (!modifiers.Any(SyntaxKind.InternalKeyword) || modifiers.Any(SyntaxKind.PrivateKeyword))
            {
                return null;
            }

            var parentMods = accessor.Parent?.Parent switch
            {
                BasePropertyDeclarationSyntax prop => prop.Modifiers,
                _ => default
            };
            var parentWillBePublic = parentMods.Any(SyntaxKind.PublicKeyword)
                || (parentMods.Any(SyntaxKind.InternalKeyword) && !parentMods.Any(SyntaxKind.PrivateKeyword));
            if (!parentWillBePublic)
            {
                return null;
            }

            // 父成员已公开（或将被本改写器公开）：移除访问器上的 internal / protected 限制即可合法继承 public，绝不写出 public set;（CS0273）。
            return SyntaxFactory.TokenList(
                modifiers.Where(token => token.Kind() is not (SyntaxKind.InternalKeyword or SyntaxKind.ProtectedKeyword or SyntaxKind.PublicKeyword)));
        }
    }

    /// <summary>
    /// 只导出了一个程序集的一部分类型时（按类型过滤的导出），同一个程序集里没导出的类型不能编进单独的桩引用：
    /// 它们和导出的类型本来在同一个程序集里（<c>internal</c> 互相看得见），还会反过来引用导出的类型（桩里的字段类型），
    /// 编成另一个程序集就成了一堆假的 CS0122 / CS0246 / CS0534。这些类型的桩放进 <paramref name="companions"/>，
    /// 和导出的源码一起编译、不写回磁盘、它们自己的诊断不算。
    /// </summary>
    public static List<MetadataReference> Build(MetadataMemberModel model, CSharpTypeShellEmitter emitter, Func<MetadataTypeMembers, bool> exported, out List<SyntaxTree> companions) =>
        BuildCore(model, emitter, exported, out companions, friendImages: null, stubDllOutputPath: null);

    /// <summary>
    /// 构造内存编译引用的同时，将外部依赖类型的桩编译为磁盘元数据引用程序集（<c>Refs/Il2CppStubs.dll</c>），
    /// 使导出的 <c>.csproj</c> 开箱即可直接 <c>dotnet build</c>。
    /// </summary>
    public static List<MetadataReference> BuildAndEmitStubAssembly(
        MetadataMemberModel model,
        CSharpTypeShellEmitter emitter,
        Func<MetadataTypeMembers, bool> exported,
        out List<SyntaxTree> companions,
        IReadOnlyDictionary<int, ImmutableHashSet<string>>? friendAssemblies,
        string targetAssemblyName,
        string stubDllOutputPath,
        out bool emittedToDisk,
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

        var refs = BuildCore(model, emitter, exported, out companions, friendImages, stubDllOutputPath, excludePeerExported);
        emittedToDisk = File.Exists(stubDllOutputPath);
        return refs;
    }

    /// <summary>
    /// 多程序集导出专用：一次构建全解决方案共享的外部依赖桩引用（排除全部将通过 <c>&lt;ProjectReference&gt;</c>
    /// 导出的用户程序集类型，根治跨工程 CS0433 重名冲突，同时消除 N 倍重复桩编译开销）。
    /// </summary>
    public static List<MetadataReference> BuildSharedStubAssembly(
        MetadataMemberModel model,
        CSharpTypeShellEmitter emitter,
        IReadOnlyCollection<string> exportedImageNames,
        IReadOnlyDictionary<int, ImmutableHashSet<string>>? friendAssemblies,
        string? stubDllOutputPath,
        out bool emittedToDisk)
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

        var refs = BuildCore(
            model,
            emitter,
            exported: _ => false,
            out _,
            friendImages,
            stubDllOutputPath,
            excludePeerExported: IsPeerExported);
        emittedToDisk = !string.IsNullOrWhiteSpace(stubDllOutputPath) && File.Exists(stubDllOutputPath);
        return refs;
    }

    /// <summary>
    /// 为按类型过滤导出的单个程序集生成同程序集未导出类型的 companion 语法树（不写回磁盘，与源码同编译）。
    /// </summary>
    public static List<SyntaxTree> BuildCompanionsForImage(
        MetadataMemberModel model,
        CSharpTypeShellEmitter emitter,
        string imageName,
        Func<MetadataTypeMembers, bool> exported)
    {
        ArgumentNullException.ThrowIfNull(model);
        ArgumentNullException.ThrowIfNull(emitter);
        ArgumentNullException.ThrowIfNull(exported);
        var companions = new List<SyntaxTree>();
        var image = model.Images.FirstOrDefault(i => string.Equals(i.Name, imageName, StringComparison.OrdinalIgnoreCase));
        if (image is null)
        {
            return companions;
        }

        var builders = TaskBuilders(model, emitter);
        for (var index = image.TypeStart; index < image.TypeStart + image.TypeCount; index++)
        {
            if (model.TypeAt(index) is not { } type
                || model.DeclaringTypes.ContainsKey(type.Index)
                || exported(type)
                || type.Name.StartsWith('<'))
            {
                continue;
            }

            try
            {
                var source = emitter.Emit(type.Index, CSharpTypeShellEmitter.Bodies.Empty);
                companions.Add(Completed(CSharpSyntaxTree.ParseText(source, Options, CompanionPrefix + type.FullName), type, builders));
            }
            catch (Exception exception) when (exception is InvalidOperationException or KeyNotFoundException or ArgumentException or NullReferenceException)
            {
            }
        }

        return companions;
    }

    private static Dictionary<int, int> BuildTypeToImageMap(MetadataMemberModel model)
    {
        var map = new Dictionary<int, int>(model.Types.Length);
        foreach (var image in model.Images)
        {
            for (var i = image.TypeStart; i < image.TypeStart + image.TypeCount; i++)
            {
                map[i] = image.Index;
            }
        }

        return map;
    }

    private static List<MetadataReference> BuildCore(
        MetadataMemberModel model,
        CSharpTypeShellEmitter emitter,
        Func<MetadataTypeMembers, bool> exported,
        out List<SyntaxTree> companions,
        HashSet<int>? friendImages,
        string? stubDllOutputPath = null,
        Func<MetadataTypeMembers, bool>? excludePeerExported = null)
    {
        var session = BuildSessionCore(model, emitter, exported, out companions, friendImages, stubDllOutputPath, excludePeerExported);
        return session.References;
    }

    private static StubAssemblySession BuildSessionCore(
        MetadataMemberModel model,
        CSharpTypeShellEmitter emitter,
        Func<MetadataTypeMembers, bool> exported,
        out List<SyntaxTree> companions,
        HashSet<int>? friendImages,
        string? stubDllOutputPath = null,
        Func<MetadataTypeMembers, bool>? excludePeerExported = null)
    {
        ArgumentNullException.ThrowIfNull(model);
        ArgumentNullException.ThrowIfNull(emitter);
        ArgumentNullException.ThrowIfNull(exported);
        // 统一使用目标 SDK 引用包（优先 netstandard2.1，与磁盘 dotnet build 一致），避免 .NET 10 TPA 与 netstandard2.1 差异导致
        // 内存 selfaudit/export 通过而磁盘 dotnet build 报 CS0246/CS0234。
        var targetRefs = GetTargetFrameworkReferences(out _);
        var platform = CSharpCompilation.Create("platform", null, targetRefs);
        var trees = new List<SyntaxTree>();
        var emittedStubFullNames = new HashSet<string>(StringComparer.Ordinal);
        companions = [];
        var builders = TaskBuilders(model, emitter);
        foreach (var image in model.Images)
        {
            var framework = IsFramework(image.Name);
            var shared = false;
            for (var index = image.TypeStart; index < image.TypeStart + image.TypeCount && !shared; index++)
            {
                shared = model.TypeAt(index) is { } member && !model.DeclaringTypes.ContainsKey(member.Index) && exported(member);
            }

            var isFriendImage = friendImages?.Contains(image.Index) == true;
            // 非友元的基础类库程序集（mscorlib / System.* / Mono.*）里的非 public 内部类型（如 Mono.SystemCertificateProvider、
            // System.MonoType、System.TypeSpec）在用户代码里绝无可能被直接引用，且会因内部依赖类型（SafePasswordHandle/RuntimeType）引发 CS0122 阻断桩程序集发射。
            const uint TypeVisibilityMask = 0x07u;
            const uint TypePublic = 0x01u;
            for (var index = image.TypeStart; index < image.TypeStart + image.TypeCount; index++)
            {
                if (model.TypeAt(index) is not { } type
                    || model.DeclaringTypes.ContainsKey(type.Index)
                    || exported(type)
                    || (excludePeerExported is not null && excludePeerExported(type))
                    || type.Name.StartsWith('<')
                    || CompilerEmbeddedAttributeFullNames.Contains(type.FullName)
                    || (framework && !isFriendImage && (type.Flags & TypeVisibilityMask) != TypePublic)
                    || ((framework || IsSystemPolyfillName(type.FullName)) && platform.GetTypeByMetadataName(type.FullName) is not null))
                {
                    continue;
                }

                if (!shared && !emittedStubFullNames.Add(type.FullName))
                {
                    continue;
                }

                string source;
                try
                {
                    source = emitter.Emit(type.Index, CSharpTypeShellEmitter.Bodies.Empty);
                }
                catch (Exception exception) when (exception is InvalidOperationException or KeyNotFoundException or ArgumentException or NullReferenceException)
                {
                    continue;
                }

                if (shared)
                {
                    companions.Add(Completed(CSharpSyntaxTree.ParseText(source, Options, CompanionPrefix + type.FullName), type, builders));
                    continue;
                }

                var tree = Completed(CSharpSyntaxTree.ParseText(source, Options, type.FullName), type, builders);
                if (isFriendImage)
                {
                    tree = tree.WithRootAndOptions(new Befriended().Visit(tree.GetRoot())!, tree.Options);
                }

                tree = SanitizeStubTree(tree);
                trees.Add(tree);
            }
        }

        var stubsCompilation = CSharpCompilation.Create(
            "Il2CppStubs",
            trees,
            targetRefs,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true, concurrentBuild: true));
        var emitted = false;
        if (trees.Count > 0)
        {
            stubsCompilation = SanitizeAndEmitStubAssembly(stubsCompilation, stubDllOutputPath, out emitted);
            if (!string.IsNullOrWhiteSpace(stubDllOutputPath) && !emitted)
            {
                // 磁盘桩发射失败时绝不用未清洗的损坏内存编译冒充成功，防止出现「内存 0 错 / dotnet build 上千错」假绿。
                return new StubAssemblySession(targetRefs, stubsCompilation, stubDllOutputPath, emittedToDisk: false, includeStubReference: false);
            }
        }

        return new StubAssemblySession(targetRefs, stubsCompilation, stubDllOutputPath, emittedToDisk: emitted, includeStubReference: true);
    }

    /// <summary>
    /// 磁盘桩程序集（<c>Refs/Il2CppStubs.dll</c>）对应的目标框架名（如 <c>net10.0</c> / <c>netstandard2.1</c>）；
    /// 供导出 <c>.csproj</c> 对齐 <c>&lt;TargetFramework&gt;</c> 以支持开箱 <c>dotnet build</c>。
    /// </summary>
    public static string DiskStubTargetFramework
    {
        get
        {
            TryLoadSdkReferencePack(out var tfm);
            return tfm;
        }
    }

    private static readonly object s_sdkLock = new();
    private static List<MetadataReference>? s_cachedSdkRefs;
    private static string? s_cachedSdkTfm;
    private static volatile bool s_sdkRefsResolved;

    private static List<MetadataReference>? TryLoadSdkReferencePack(out string targetFramework)
    {
        if (s_sdkRefsResolved)
        {
            targetFramework = s_cachedSdkTfm ?? "netstandard2.1";
            return s_cachedSdkRefs;
        }

        lock (s_sdkLock)
        {
            if (s_sdkRefsResolved)
            {
                targetFramework = s_cachedSdkTfm ?? "netstandard2.1";
                return s_cachedSdkRefs;
            }

            List<MetadataReference>? resolvedRefs = null;
            var resolvedTfm = "netstandard2.1";
            try
            {
                var candidateRoots = new List<string>();
                var coreLibPath = typeof(object).Assembly.Location;
                if (!string.IsNullOrEmpty(coreLibPath))
                {
                    // <dotnetRoot>/shared/Microsoft.NETCore.App/<ver>/System.Private.CoreLib.dll -> <dotnetRoot>
                    var runtimeDir = Path.GetDirectoryName(coreLibPath);
                    var appDir = runtimeDir is null ? null : Path.GetDirectoryName(runtimeDir);
                    var sharedDir = appDir is null ? null : Path.GetDirectoryName(appDir);
                    var hostRoot = sharedDir is null ? null : Path.GetDirectoryName(sharedDir);
                    if (!string.IsNullOrEmpty(hostRoot))
                    {
                        candidateRoots.Add(hostRoot);
                    }
                }

                if (Environment.GetEnvironmentVariable("DOTNET_ROOT") is { Length: > 0 } envRoot)
                {
                    candidateRoots.Add(envRoot);
                }

                if (Environment.GetFolderPath(Environment.SpecialFolder.ProgramFiles) is { Length: > 0 } programFiles)
                {
                    candidateRoots.Add(Path.Combine(programFiles, "dotnet"));
                }

                candidateRoots.Add("/opt/homebrew/opt/dotnet/libexec");
                candidateRoots.Add("/usr/local/share/dotnet");
                candidateRoots.Add("/usr/share/dotnet");
                if (Environment.GetFolderPath(Environment.SpecialFolder.UserProfile) is { Length: > 0 } home)
                {
                    candidateRoots.Add(Path.Combine(home, ".dotnet"));
                }

                var expectedTfm = $"net{Environment.Version.Major}.0";
                foreach (var dotnetRoot in candidateRoots.Distinct(StringComparer.OrdinalIgnoreCase))
                {
                    var packsRoot = Path.Combine(dotnetRoot, "packs");
                    if (!Directory.Exists(packsRoot))
                    {
                        continue;
                    }

                    // 优先匹配 netstandard2.1 引用包（与 Unity 工程完全一致），按语义版本号降序而非字典序排序。
                    var netstandardPack = Path.Combine(packsRoot, "NETStandard.Library.Ref");
                    if (Directory.Exists(netstandardPack))
                    {
                        var refDir = Directory.EnumerateDirectories(netstandardPack)
                            .OrderByDescending(ParsePackVersion)
                            .ThenByDescending(d => d, StringComparer.OrdinalIgnoreCase)
                            .Select(d => Path.Combine(d, "ref", "netstandard2.1"))
                            .FirstOrDefault(Directory.Exists);
                        if (refDir is not null)
                        {
                            var dlls = Directory.GetFiles(refDir, "*.dll");
                            if (dlls.Length > 0)
                            {
                                resolvedRefs = [.. dlls.Select(path => (MetadataReference)MetadataReference.CreateFromFile(path))];
                                resolvedTfm = "netstandard2.1";
                                break;
                            }
                        }
                    }

                    var netCoreRefPack = Path.Combine(packsRoot, "Microsoft.NETCore.App.Ref");
                    if (Directory.Exists(netCoreRefPack))
                    {
                        var refDir = Directory.EnumerateDirectories(netCoreRefPack)
                            .OrderByDescending(ParsePackVersion)
                            .ThenByDescending(d => d, StringComparer.OrdinalIgnoreCase)
                            .Select(d => Path.Combine(d, "ref", expectedTfm))
                            .FirstOrDefault(Directory.Exists);
                        if (refDir is not null)
                        {
                            var dlls = Directory.GetFiles(refDir, "*.dll");
                            if (dlls.Length > 0)
                            {
                                resolvedRefs = [.. dlls.Select(path => (MetadataReference)MetadataReference.CreateFromFile(path))];
                                resolvedTfm = expectedTfm;
                                break;
                            }
                        }
                    }
                }
            }
            catch
            {
                // 回退到平台实现引用
            }

            s_cachedSdkRefs = resolvedRefs;
            s_cachedSdkTfm = resolvedTfm;
            s_sdkRefsResolved = true;
            targetFramework = resolvedTfm;
            return resolvedRefs;
        }
    }

    private static Version ParsePackVersion(string directoryPath)
    {
        var name = Path.GetFileName(directoryPath);
        if (string.IsNullOrEmpty(name))
        {
            return new Version(0, 0);
        }

        var dash = name.IndexOf('-');
        var core = dash >= 0 ? name[..dash] : name;
        return Version.TryParse(core, out var version) ? version : new Version(0, 0);
    }

    private static SyntaxTree SanitizeStubTree(SyntaxTree tree)
    {
        var root = tree.GetRoot();
        var rewritten = new StubDeclarationSanitizer().Visit(root);
        return rewritten is null || ReferenceEquals(rewritten, root)
            ? tree
            : tree.WithRootAndOptions(rewritten, tree.Options);
    }

    /// <summary>
    /// 清洗桩类型声明中因 IL2CPP 裁剪或伪特性缺失造成的纯声明期编译阻塞：
    /// 1) 显式布局结构体（<c>[StructLayout(LayoutKind.Explicit)]</c>）在缺少 <c>[FieldOffset]</c> 时去掉显式布局特性（消 CS0625）；
    /// 2) 成对运算符（<c>==/!=</c>、<c>&lt;/&gt;</c>、<c>&lt;=/&gt;=</c>、<c>true/false</c>）被裁剪掉一半时补齐配对签名（消 CS0216）。
    /// 仅作用于外部依赖桩（<c>Il2CppStubs</c>），绝不改写导出的用户源码。
    /// </summary>
    private sealed class StubDeclarationSanitizer : CSharpSyntaxRewriter
    {
        public override SyntaxNode? VisitAttribute(AttributeSyntax node)
        {
            var visited = (AttributeSyntax)base.VisitAttribute(node)!;
            var name = visited.Name.ToString();
            if ((name.EndsWith("Obsolete", StringComparison.Ordinal)
                    || name.EndsWith("ObsoleteAttribute", StringComparison.Ordinal))
                && visited.ArgumentList is { Arguments.Count: >= 2 } argList
                && argList.Arguments[1].Expression.IsKind(SyntaxKind.TrueLiteralExpression))
            {
                // 外部依赖桩上的 [Obsolete(..., true)]（例如 UnityEngine.UI.EventTrigger.delegates 或 Unity 6000 内部类型）
                // 在原始已编译 IL 中允许被调用；在桩元数据中降级为仅告警（去掉 error: true），避免阻塞导出工程编译（CS0619）。
                return visited.WithArgumentList(
                    SyntaxFactory.AttributeArgumentList(
                        SyntaxFactory.SingletonSeparatedList(argList.Arguments[0])));
            }

            return visited;
        }

        public override SyntaxNode? VisitStructDeclaration(StructDeclarationSyntax node) =>
            SanitizeType((StructDeclarationSyntax)base.VisitStructDeclaration(node)!);

        public override SyntaxNode? VisitClassDeclaration(ClassDeclarationSyntax node) =>
            SanitizeType((ClassDeclarationSyntax)base.VisitClassDeclaration(node)!);

        private static T SanitizeType<T>(T declaration) where T : TypeDeclarationSyntax
        {
            var current = declaration;
            var hasExplicitLayout = current.AttributeLists
                .SelectMany(list => list.Attributes)
                .Any(IsExplicitStructLayoutAttribute);
            if (hasExplicitLayout)
            {
                var hasMissingFieldOffset = current.Members
                    .OfType<FieldDeclarationSyntax>()
                    .Any(field => !field.Modifiers.Any(SyntaxKind.StaticKeyword)
                        && !field.Modifiers.Any(SyntaxKind.ConstKeyword)
                        && !field.AttributeLists.SelectMany(list => list.Attributes).Any(IsFieldOffsetAttribute));
                if (hasMissingFieldOffset)
                {
                    var cleanedLists = new List<AttributeListSyntax>();
                    foreach (var list in current.AttributeLists)
                    {
                        var remaining = list.Attributes.Where(attr => !IsExplicitStructLayoutAttribute(attr)).ToList();
                        if (remaining.Count > 0)
                        {
                            cleanedLists.Add(list.WithAttributes(SyntaxFactory.SeparatedList(remaining)));
                        }
                    }

                    current = (T)current.WithAttributeLists(SyntaxFactory.List(cleanedLists));
                }
            }

            var operators = current.Members.OfType<OperatorDeclarationSyntax>().ToList();
            if (operators.Count > 0)
            {
                var existing = new HashSet<string>(StringComparer.Ordinal);
                foreach (var op in operators)
                {
                    existing.Add(OperatorKey(op.OperatorToken.Kind(), op.ParameterList));
                }

                var additions = new List<MemberDeclarationSyntax>();
                foreach (var op in operators)
                {
                    if (PairedOperatorKind(op.OperatorToken.Kind()) is not { } mateKind)
                    {
                        continue;
                    }

                    var mateKey = OperatorKey(mateKind, op.ParameterList);
                    if (!existing.Add(mateKey))
                    {
                        continue;
                    }

                    var mate = op.WithOperatorToken(SyntaxFactory.Token(mateKind));
                    additions.Add(mate);
                }

                if (additions.Count > 0)
                {
                    current = (T)current.AddMembers([.. additions]);
                }
            }

            return current;
        }

        private static bool IsExplicitStructLayoutAttribute(AttributeSyntax attribute)
        {
            var name = attribute.Name.ToString();
            if (!name.EndsWith("StructLayout", StringComparison.Ordinal)
                && !name.EndsWith("StructLayoutAttribute", StringComparison.Ordinal))
            {
                return false;
            }

            return attribute.ArgumentList?.Arguments.Any(arg =>
                arg.ToString().Contains("Explicit", StringComparison.Ordinal)) == true;
        }

        private static bool IsFieldOffsetAttribute(AttributeSyntax attribute)
        {
            var name = attribute.Name.ToString();
            return name.EndsWith("FieldOffset", StringComparison.Ordinal)
                || name.EndsWith("FieldOffsetAttribute", StringComparison.Ordinal);
        }

        private static SyntaxKind? PairedOperatorKind(SyntaxKind kind) => kind switch
        {
            SyntaxKind.EqualsEqualsToken => SyntaxKind.ExclamationEqualsToken,
            SyntaxKind.ExclamationEqualsToken => SyntaxKind.EqualsEqualsToken,
            SyntaxKind.LessThanToken => SyntaxKind.GreaterThanToken,
            SyntaxKind.GreaterThanToken => SyntaxKind.LessThanToken,
            SyntaxKind.LessThanEqualsToken => SyntaxKind.GreaterThanEqualsToken,
            SyntaxKind.GreaterThanEqualsToken => SyntaxKind.LessThanEqualsToken,
            SyntaxKind.TrueKeyword => SyntaxKind.FalseKeyword,
            SyntaxKind.FalseKeyword => SyntaxKind.TrueKeyword,
            _ => null
        };

        private static string OperatorKey(SyntaxKind kind, ParameterListSyntax parameters) =>
            $"{kind}({string.Join(",", parameters.Parameters.Select(p => p.Type?.ToString().Trim() ?? ""))})";
    }

    private static bool IsSystemPolyfillName(string fullName) =>
        fullName.StartsWith("System.", StringComparison.Ordinal)
        || fullName.StartsWith("Microsoft.CodeAnalysis.", StringComparison.Ordinal);

    private static CSharpCompilation SanitizeAndEmitStubAssembly(
        CSharpCompilation initialCompilation,
        string? stubDllOutputPath,
        out bool emittedToDisk)
    {
        emittedToDisk = false;
        var writeToDisk = !string.IsNullOrWhiteSpace(stubDllOutputPath);
        try
        {
            if (writeToDisk)
            {
                var dir = Path.GetDirectoryName(stubDllOutputPath);
                if (!string.IsNullOrEmpty(dir))
                {
                    Directory.CreateDirectory(dir);
                }
            }

            var current = initialCompilation;
            Microsoft.CodeAnalysis.Emit.EmitResult emitResult = null!;
            var synthesizedInterfaces = new HashSet<string>(StringComparer.Ordinal);
            var synthesizedAbstracts = new HashSet<string>(StringComparer.Ordinal);
            var emitOptions = new Microsoft.CodeAnalysis.Emit.EmitOptions(metadataOnly: true, tolerateErrors: true);
            for (var attempt = 0; attempt < 24; attempt++)
            {
                if (writeToDisk)
                {
                    using var peStream = File.Create(stubDllOutputPath!);
                    emitResult = current.Emit(peStream, options: emitOptions);
                }
                else
                {
                    using var memStream = new MemoryStream();
                    emitResult = current.Emit(memStream, options: emitOptions);
                }

                if (emitResult.Success)
                {
                    emittedToDisk = writeToDisk;
                    return current;
                }

                var errors = emitResult.Diagnostics.Where(d => d.Severity == DiagnosticSeverity.Error).ToList();
                var toDrop = new HashSet<SyntaxTree>();
                var toReplace = new Dictionary<SyntaxTree, SyntaxTree>();
                foreach (var group in errors.Where(e => e.Location.SourceTree is not null).GroupBy(e => e.Location.SourceTree!))
                {
                    var tree = group.Key;
                    var root = tree.GetRoot();
                    var semanticModel = current.GetSemanticModel(tree);
                    var treeModified = false;
                    var dropTree = false;
                    var replacements = new Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>>();
                    var handledInterfaceTypes = new HashSet<TypeDeclarationSyntax>();
                    var handledAbstractTypes = new HashSet<ClassDeclarationSyntax>();

                    foreach (var error in group)
                    {
                        // CS0534：IL2CPP 裁剪掉抽象成员覆写（如 UnityLogWriter 缺少 TextWriter.Encoding）→
                        // 优先合成缺失的 override 桩成员（保留该具体桩类可被用户代码 new 的能力，绝不轻易标 abstract 造成 CS0144）；
                        // 仅当合成后二次仍失败时，才退回标记 abstract。
                        if (error.Id == "CS0534")
                        {
                            var token = root.FindToken(error.Location.SourceSpan.Start);
                            if (token.Parent?.AncestorsAndSelf().OfType<ClassDeclarationSyntax>().FirstOrDefault() is { } cls
                                && handledAbstractTypes.Add(cls)
                                && !replacements.ContainsKey(cls)
                                && !cls.Modifiers.Any(SyntaxKind.AbstractKeyword)
                                && !cls.Modifiers.Any(SyntaxKind.StaticKeyword))
                            {
                                if (semanticModel.GetDeclaredSymbol(cls) is INamedTypeSymbol clsSym)
                                {
                                    var absKey = $"{tree.FilePath}:{clsSym.ToDisplayString(StubTypeFormat)}";
                                    if (synthesizedAbstracts.Add(absKey))
                                    {
                                        var missingOverrides = SynthesizeMissingAbstractMembers(clsSym);
                                        if (missingOverrides.Count > 0)
                                        {
                                            replacements[cls] = node => ((ClassDeclarationSyntax)node).AddMembers([.. missingOverrides]);
                                            treeModified = true;
                                            continue;
                                        }
                                    }
                                }

                                replacements[cls] = node =>
                                {
                                    var c = (ClassDeclarationSyntax)node;
                                    var mods = SyntaxFactory.TokenList(c.Modifiers.Where(m => !m.IsKind(SyntaxKind.SealedKeyword))
                                        .Append(SyntaxFactory.Token(SyntaxKind.AbstractKeyword)));
                                    return c.WithModifiers(mods);
                                };
                                treeModified = true;
                                continue;
                            }
                        }

                        // CS0273：属性/索引器/事件访问器的可访问性修饰符非法（如 public set; 或比属性更宽）→ 剥除访问器修饰符。
                        if (error.Id == "CS0273")
                        {
                            var accessor = root.FindNode(error.Location.SourceSpan, getInnermostNodeForTie: true)
                                .FirstAncestorOrSelf<AccessorDeclarationSyntax>();
                            if (accessor is not null
                                && accessor.Modifiers.Count > 0
                                && !replacements.Keys.Any(k => k.Span.IntersectsWith(accessor.Span)))
                            {
                                replacements[accessor] = node => ((AccessorDeclarationSyntax)node).WithModifiers(default);
                                treeModified = true;
                                continue;
                            }
                        }

                        // CS0535 / CS0738：IL2CPP 裁剪掉接口实现成员 → 优先合成显式接口实现，二次失败再移除未实现接口。
                        if (error.Id is "CS0535" or "CS0738")
                        {
                            var token = root.FindToken(error.Location.SourceSpan.Start);
                            if (token.Parent?.AncestorsAndSelf().OfType<TypeDeclarationSyntax>().FirstOrDefault() is { } typeDecl
                                && typeDecl is ClassDeclarationSyntax or StructDeclarationSyntax
                                && handledInterfaceTypes.Add(typeDecl)
                                && !replacements.ContainsKey(typeDecl)
                                && semanticModel.GetDeclaredSymbol(typeDecl) is INamedTypeSymbol typeSymbol)
                            {
                                var key = $"{tree.FilePath}:{typeSymbol.ToDisplayString(StubTypeFormat)}";
                                if (synthesizedInterfaces.Add(key))
                                {
                                    var missingMembers = SynthesizeMissingInterfaceMembers(typeSymbol);
                                    if (missingMembers.Count > 0)
                                    {
                                        replacements[typeDecl] = node => ((TypeDeclarationSyntax)node).AddMembers([.. missingMembers]);
                                        treeModified = true;
                                        continue;
                                    }
                                }

                                var unimplementedInterfaces = FindUnimplementedInterfaces(typeSymbol);
                                if (unimplementedInterfaces.Count > 0 && typeDecl.BaseList is { Types.Count: > 0 } baseList)
                                {
                                    var kept = new List<BaseTypeSyntax>();
                                    foreach (var bt in baseList.Types)
                                    {
                                        var btSym = semanticModel.GetTypeInfo(bt.Type).Type as INamedTypeSymbol;
                                        if (btSym is not null
                                            && btSym.TypeKind == TypeKind.Interface
                                            && unimplementedInterfaces.Any(u => SymbolEqualityComparer.Default.Equals(u, btSym)
                                                || btSym.AllInterfaces.Any(bi => SymbolEqualityComparer.Default.Equals(bi, u))))
                                        {
                                            continue;
                                        }

                                        kept.Add(bt);
                                    }

                                    if (kept.Count < baseList.Types.Count)
                                    {
                                        replacements[typeDecl] = node =>
                                        {
                                            var td = (TypeDeclarationSyntax)node;
                                            return kept.Count == 0
                                                ? td.WithBaseList(null)
                                                : td.WithBaseList(SyntaxFactory.BaseList(SyntaxFactory.SeparatedList(kept)));
                                        };
                                        treeModified = true;
                                        continue;
                                    }
                                }
                            }
                        }

                        // CS0540：移除未实现接口后残留的显式接口实现成员（如 JObject.IBindingList.*）→ 删除该显式接口成员。
                        if (error.Id == "CS0540")
                        {
                            var member = root.FindNode(error.Location.SourceSpan, getInnermostNodeForTie: true)
                                .FirstAncestorOrSelf<MemberDeclarationSyntax>(m => m is not TypeDeclarationSyntax);
                            if (member is not null
                                && !replacements.Keys.Any(k => k.Span.IntersectsWith(member.Span)))
                            {
                                replacements[member] = _ => null!;
                                treeModified = true;
                                continue;
                            }
                        }

                        // CS0115 / CS0506：基类成员不可见或非虚导致 override 失败 → 优先剥去 override（保留成员签名供用户调用）。
                        if (error.Id is "CS0115" or "CS0506")
                        {
                            var member = root.FindNode(error.Location.SourceSpan, getInnermostNodeForTie: true)
                                .FirstAncestorOrSelf<MemberDeclarationSyntax>(m => m is not TypeDeclarationSyntax);
                            if (member is not null
                                && member.Modifiers.Any(SyntaxKind.OverrideKeyword)
                                && !replacements.Keys.Any(k => k.Span.IntersectsWith(member.Span)))
                            {
                                replacements[member] = node =>
                                {
                                    var decl = (MemberDeclarationSyntax)node;
                                    return decl.WithModifiers(SyntaxFactory.TokenList(
                                        decl.Modifiers.Where(m => m.Kind() is not (SyntaxKind.OverrideKeyword or SyntaxKind.SealedKeyword))));
                                };
                                treeModified = true;
                                continue;
                            }
                        }

                        // CS0507：桩类重写基类成员时访问修饰符不匹配 → 对齐基类成员的访问修饰符（或无基类可见成员时剥去 override）。
                        if (error.Id == "CS0507")
                        {
                            var member = root.FindNode(error.Location.SourceSpan, getInnermostNodeForTie: true)
                                .FirstAncestorOrSelf<MemberDeclarationSyntax>(m => m is MethodDeclarationSyntax or PropertyDeclarationSyntax or IndexerDeclarationSyntax or EventDeclarationSyntax or EventFieldDeclarationSyntax);
                            if (member is not null
                                && !replacements.Keys.Any(k => k.Span.IntersectsWith(member.Span)))
                            {
                                var memberSym = semanticModel.GetDeclaredSymbol(member);
                                Accessibility? targetAccess = memberSym switch
                                {
                                    IMethodSymbol ms => ms.OverriddenMethod?.DeclaredAccessibility,
                                    IPropertySymbol ps => ps.OverriddenProperty?.DeclaredAccessibility,
                                    IEventSymbol es => es.OverriddenEvent?.DeclaredAccessibility,
                                    _ => null
                                };
                                if (targetAccess is null && memberSym?.ContainingType?.BaseType is { } baseType)
                                {
                                    for (var bt = baseType; bt is not null && targetAccess is null; bt = bt.BaseType)
                                    {
                                        foreach (var candidate in bt.GetMembers(memberSym.Name))
                                        {
                                            if (candidate.Kind == memberSym.Kind && (candidate.IsVirtual || candidate.IsAbstract || candidate.IsOverride))
                                            {
                                                targetAccess = candidate.DeclaredAccessibility;
                                                break;
                                            }
                                        }
                                    }
                                }

                                replacements[member] = node =>
                                {
                                    var decl = (MemberDeclarationSyntax)node;
                                    var nonAccess = decl.Modifiers.Where(m => m.Kind() is not (SyntaxKind.PublicKeyword or SyntaxKind.PrivateKeyword or SyntaxKind.ProtectedKeyword or SyntaxKind.InternalKeyword)).ToList();
                                    var newMods = new List<SyntaxToken>();
                                    switch (targetAccess)
                                    {
                                        case Accessibility.Public:
                                            newMods.Add(SyntaxFactory.Token(SyntaxKind.PublicKeyword));
                                            break;
                                        case Accessibility.ProtectedAndInternal:
                                            newMods.Add(SyntaxFactory.Token(SyntaxKind.PrivateKeyword));
                                            newMods.Add(SyntaxFactory.Token(SyntaxKind.ProtectedKeyword));
                                            break;
                                        case Accessibility.ProtectedOrInternal:
                                            newMods.Add(SyntaxFactory.Token(SyntaxKind.ProtectedKeyword));
                                            newMods.Add(SyntaxFactory.Token(SyntaxKind.InternalKeyword));
                                            break;
                                        case Accessibility.Protected:
                                            newMods.Add(SyntaxFactory.Token(SyntaxKind.ProtectedKeyword));
                                            break;
                                        case Accessibility.Internal:
                                            newMods.Add(SyntaxFactory.Token(SyntaxKind.InternalKeyword));
                                            break;
                                        default:
                                            return decl.WithModifiers(SyntaxFactory.TokenList(decl.Modifiers.Where(m => !m.IsKind(SyntaxKind.OverrideKeyword))));
                                    }

                                    newMods.AddRange(nonAccess);
                                    return decl.WithModifiers(SyntaxFactory.TokenList(newMods));
                                };
                                treeModified = true;
                                continue;
                            }
                        }

                        // CS0579：桩类型上重复特性 → 删除重复特性节点。
                        if (error.Id == "CS0579")
                        {
                            if (root.FindNode(error.Location.SourceSpan, getInnermostNodeForTie: true)
                                    .FirstAncestorOrSelf<AttributeSyntax>() is { Parent: AttributeListSyntax attrList } dupAttr
                                && !replacements.ContainsKey(attrList))
                            {
                                if (attrList.Attributes.Count == 1)
                                {
                                    replacements[attrList] = _ => null!;
                                }
                                else
                                {
                                    replacements[attrList] = node =>
                                    {
                                        var list = (AttributeListSyntax)node;
                                        var idx = attrList.Attributes.IndexOf(dupAttr);
                                        return idx >= 0 && idx < list.Attributes.Count
                                            ? list.WithAttributes(list.Attributes.RemoveAt(idx))
                                            : list;
                                    };
                                }

                                treeModified = true;
                                continue;
                            }
                        }

                        // 非 public 内部桩类型或旧版 Mono/Framework 遗留系统类型上的残余错误：直接剔除该失败树。
                        var topDecl = root.DescendantNodes().OfType<BaseTypeDeclarationSyntax>().FirstOrDefault();
                        var isLegacyFrameworkStub = tree.FilePath.StartsWith("System.", StringComparison.Ordinal)
                            || tree.FilePath.StartsWith("Mono.", StringComparison.Ordinal)
                            || tree.FilePath.StartsWith("Microsoft.Win32.", StringComparison.Ordinal);
                        if (isLegacyFrameworkStub || (topDecl is not null && !topDecl.Modifiers.Any(SyntaxKind.PublicKeyword)))
                        {
                            dropTree = true;
                            continue;
                        }

                        // 公开桩类型上的单个坏成员：只移除该坏成员，保留整个公开类型。
                        var badMember = root.FindNode(error.Location.SourceSpan, getInnermostNodeForTie: true)
                            .FirstAncestorOrSelf<MemberDeclarationSyntax>(m => m is not TypeDeclarationSyntax);
                        if (badMember is not null
                            && !replacements.Keys.Any(k => k.Span.IntersectsWith(badMember.Span)))
                        {
                            replacements[badMember] = _ => null!;
                            treeModified = true;
                            continue;
                        }

                        // 若错误位于类型头（坏基类/坏泛型约束）且多轮仍未收敛：先剥离出错约束/基类，最后才丢弃单个损坏树，绝不拖垮整个 Il2CppStubs.dll。
                        var badConstraint = root.FindNode(error.Location.SourceSpan, getInnermostNodeForTie: true)
                            .FirstAncestorOrSelf<TypeParameterConstraintClauseSyntax>();
                        if (badConstraint is not null
                            && !replacements.Keys.Any(k => k.Span.IntersectsWith(badConstraint.Span)))
                        {
                            replacements[badConstraint] = _ => null!;
                            treeModified = true;
                            continue;
                        }

                        if (attempt >= 8)
                        {
                            dropTree = true;
                        }
                    }

                    if (dropTree)
                    {
                        toDrop.Add(tree);
                    }
                    else if (treeModified && replacements.Count > 0)
                    {
                        var updated = root.ReplaceNodes(replacements.Keys, (orig, curr) => replacements[orig](curr));
                        toReplace[tree] = tree.WithRootAndOptions(updated, tree.Options);
                    }
                }

                if (toDrop.Count == 0 && toReplace.Count == 0)
                {
                    break;
                }

                var next = current;
                foreach (var (oldTree, newTree) in toReplace)
                {
                    if (!toDrop.Contains(oldTree))
                    {
                        next = next.ReplaceSyntaxTree(oldTree, newTree);
                    }
                }

                if (toDrop.Count > 0)
                {
                    next = next.RemoveSyntaxTrees(toDrop);
                }

                current = next;
            }

            if (!emitResult.Success)
            {
                var remainingErrors = emitResult.Diagnostics.Where(d => d.Severity == DiagnosticSeverity.Error).ToList();
                Console.Error.WriteLine($"[stubs] 警告：桩程序集 {(writeToDisk ? Path.GetFileName(stubDllOutputPath) : "Il2CppStubs")} 发射失败（剩余 {remainingErrors.Count} 个错误）：");
                foreach (var diag in remainingErrors.Take(10))
                {
                    Console.Error.WriteLine($"[stubs]   {diag}");
                }

                if (writeToDisk && File.Exists(stubDllOutputPath))
                {
                    File.Delete(stubDllOutputPath);
                }
            }

            return current;
        }
        catch
        {
            if (writeToDisk && File.Exists(stubDllOutputPath))
            {
                try { File.Delete(stubDllOutputPath); } catch { }
            }

            return initialCompilation;
        }
    }

    private static readonly SymbolDisplayFormat StubTypeFormat = new(
        globalNamespaceStyle: SymbolDisplayGlobalNamespaceStyle.Included,
        typeQualificationStyle: SymbolDisplayTypeQualificationStyle.NameAndContainingTypesAndNamespaces,
        genericsOptions: SymbolDisplayGenericsOptions.IncludeTypeParameters,
        miscellaneousOptions: SymbolDisplayMiscellaneousOptions.UseSpecialTypes | SymbolDisplayMiscellaneousOptions.EscapeKeywordIdentifiers);

    private static List<MemberDeclarationSyntax> SynthesizeMissingAbstractMembers(INamedTypeSymbol typeSymbol)
    {
        var members = new List<MemberDeclarationSyntax>();
        var overridden = new HashSet<ISymbol>(SymbolEqualityComparer.Default);
        for (var cur = typeSymbol; cur is not null; cur = cur.BaseType)
        {
            foreach (var m in cur.GetMembers())
            {
                if (m is IMethodSymbol { IsOverride: true, OverriddenMethod: { } om })
                {
                    for (var o = om; o is not null; o = o.OverriddenMethod)
                    {
                        overridden.Add(o);
                    }
                }
                else if (m is IPropertySymbol { IsOverride: true, OverriddenProperty: { } op })
                {
                    for (var o = op; o is not null; o = o.OverriddenProperty)
                    {
                        overridden.Add(o);
                    }
                }
                else if (m is IEventSymbol { IsOverride: true, OverriddenEvent: { } oe })
                {
                    for (var o = oe; o is not null; o = o.OverriddenEvent)
                    {
                        overridden.Add(o);
                    }
                }
            }
        }

        var emitted = new HashSet<string>(StringComparer.Ordinal);
        for (var bt = typeSymbol.BaseType; bt is not null; bt = bt.BaseType)
        {
            foreach (var member in bt.GetMembers())
            {
                if (!member.IsAbstract || member.IsStatic || overridden.Contains(member))
                {
                    continue;
                }

                var access = FormatAccessibility(member.DeclaredAccessibility);
                if (access is null)
                {
                    continue;
                }

                string? declText = member switch
                {
                    IMethodSymbol { MethodKind: MethodKind.Ordinary } method => FormatOverrideMethod(access, method),
                    IPropertySymbol prop => FormatOverrideProperty(access, prop),
                    IEventSymbol ev => $"{access} override event {ev.Type.ToDisplayString(StubTypeFormat)} {EscapeIdent(ev.Name)} {{ add {{ }} remove {{ }} }}",
                    _ => null
                };

                if (declText is null || !emitted.Add(declText))
                {
                    continue;
                }

                if (SyntaxFactory.ParseMemberDeclaration(declText) is { } parsed && !parsed.ContainsDiagnostics)
                {
                    members.Add(parsed);
                }
            }
        }

        return members;
    }

    private static string? FormatAccessibility(Accessibility accessibility) => accessibility switch
    {
        Accessibility.Public => "public",
        Accessibility.Protected => "protected",
        Accessibility.Internal => "internal",
        Accessibility.ProtectedOrInternal => "protected internal",
        Accessibility.ProtectedAndInternal => "private protected",
        _ => null
    };

    private static string FormatOverrideMethod(string access, IMethodSymbol method)
    {
        var refPrefix = method.RefKind switch
        {
            RefKind.Ref => "ref ",
            RefKind.RefReadOnly => "ref readonly ",
            _ => ""
        };
        var retText = method.ReturnsVoid ? "void" : refPrefix + method.ReturnType.ToDisplayString(StubTypeFormat);
        var typeParams = method.TypeParameters.Length > 0
            ? "<" + string.Join(", ", method.TypeParameters.Select(tp => EscapeIdent(tp.Name))) + ">"
            : "";
        var parms = string.Join(", ", method.Parameters.Select(FormatStubParameter));
        var constraints = FormatOverrideConstraints(method.TypeParameters);
        var body = method.ReturnsByRef || method.ReturnsByRefReadonly ? "{ throw null; }" : "=> throw null;";
        return $"{access} override {retText} {EscapeIdent(method.Name)}{typeParams}({parms}){constraints} {body}";
    }

    private static string FormatOverrideProperty(string access, IPropertySymbol prop)
    {
        var refPrefix = prop.RefKind switch
        {
            RefKind.Ref => "ref ",
            RefKind.RefReadOnly => "ref readonly ",
            _ => ""
        };
        var typeText = refPrefix + prop.Type.ToDisplayString(StubTypeFormat);
        var accessors = new List<string>();
        if (prop.GetMethod is not null)
        {
            accessors.Add(prop.ReturnsByRef || prop.ReturnsByRefReadonly ? "get { throw null; }" : "get => throw null;");
        }

        if (prop.SetMethod is not null)
        {
            accessors.Add(prop.SetMethod.IsInitOnly ? "init { }" : "set { }");
        }

        var accessorBody = "{ " + string.Join(" ", accessors) + " }";
        if (prop.IsIndexer)
        {
            var parms = string.Join(", ", prop.Parameters.Select(FormatStubParameter));
            return $"{access} override {typeText} this[{parms}] {accessorBody}";
        }

        return $"{access} override {typeText} {EscapeIdent(prop.Name)} {accessorBody}";
    }

    private static string FormatOverrideConstraints(ImmutableArray<ITypeParameterSymbol> typeParameters)
    {
        if (typeParameters.IsDefaultOrEmpty)
        {
            return "";
        }

        var clauses = new List<string>();
        foreach (var tp in typeParameters)
        {
            if (tp.HasValueTypeConstraint)
            {
                clauses.Add($" where {EscapeIdent(tp.Name)} : struct");
            }
            else if (tp.HasReferenceTypeConstraint)
            {
                clauses.Add($" where {EscapeIdent(tp.Name)} : class");
            }
        }

        return string.Concat(clauses);
    }

    private static List<INamedTypeSymbol> FindUnimplementedInterfaces(INamedTypeSymbol typeSymbol)
    {
        var result = new List<INamedTypeSymbol>();
        foreach (var iface in typeSymbol.AllInterfaces)
        {
            if (iface.GetMembers().Any(m => IsRequiredInterfaceMember(m) && typeSymbol.FindImplementationForInterfaceMember(m) is null))
            {
                result.Add(iface);
            }
        }

        return result;
    }

    private static bool IsRequiredInterfaceMember(ISymbol member) =>
        !member.IsImplicitlyDeclared
        && member switch
        {
            IMethodSymbol m => m.IsAbstract && m.MethodKind is MethodKind.Ordinary or MethodKind.UserDefinedOperator or MethodKind.Conversion,
            IPropertySymbol p => p.IsAbstract,
            IEventSymbol e => e.IsAbstract,
            _ => false
        };

    private static List<MemberDeclarationSyntax> SynthesizeMissingInterfaceMembers(INamedTypeSymbol typeSymbol)
    {
        var members = new List<MemberDeclarationSyntax>();
        var emitted = new HashSet<string>(StringComparer.Ordinal);
        foreach (var iface in typeSymbol.AllInterfaces)
        {
            if (iface.TypeKind != TypeKind.Interface)
            {
                continue;
            }

            var ifaceText = iface.ToDisplayString(StubTypeFormat);
            foreach (var member in iface.GetMembers())
            {
                if (!IsRequiredInterfaceMember(member) || typeSymbol.FindImplementationForInterfaceMember(member) is not null)
                {
                    continue;
                }

                string? declText = member switch
                {
                    IMethodSymbol method => FormatExplicitInterfaceMethod(ifaceText, method),
                    IPropertySymbol prop => FormatExplicitInterfaceProperty(ifaceText, prop),
                    IEventSymbol ev => $"{(ev.IsStatic ? "static " : "")}event {ev.Type.ToDisplayString(StubTypeFormat)} {ifaceText}.{EscapeIdent(ev.Name)} {{ add {{ }} remove {{ }} }}",
                    _ => null
                };

                if (declText is null || !emitted.Add(declText))
                {
                    continue;
                }

                if (SyntaxFactory.ParseMemberDeclaration(declText) is { } parsed && !parsed.ContainsDiagnostics)
                {
                    members.Add(parsed);
                }
            }
        }

        return members;
    }

    private static string? FormatExplicitInterfaceMethod(string ifaceText, IMethodSymbol method)
    {
        var staticPrefix = method.IsStatic ? "static " : "";
        var parms = string.Join(", ", method.Parameters.Select(FormatStubParameter));
        var body = method.ReturnsByRef || method.ReturnsByRefReadonly ? "{ throw null; }" : "=> throw null;";

        if (method.MethodKind == MethodKind.Conversion)
        {
            var kind = method.Name == "op_Implicit" ? "implicit" : "explicit";
            var checkedWord = method.Name == "op_CheckedExplicit" ? "checked " : "";
            return $"{staticPrefix}{kind} operator {ifaceText}.{checkedWord}{method.ReturnType.ToDisplayString(StubTypeFormat)}({parms}) {body}";
        }

        if (method.MethodKind == MethodKind.UserDefinedOperator)
        {
            var opToken = OperatorSymbolForName(method.Name);
            if (opToken is null)
            {
                return null;
            }

            var retOp = method.ReturnType.ToDisplayString(StubTypeFormat);
            return $"{staticPrefix}{retOp} operator {ifaceText}.{opToken}({parms}) {body}";
        }

        var refPrefix = method.RefKind switch
        {
            RefKind.Ref => "ref ",
            RefKind.RefReadOnly => "ref readonly ",
            _ => ""
        };
        var retText = method.ReturnsVoid ? "void" : refPrefix + method.ReturnType.ToDisplayString(StubTypeFormat);
        var typeParams = method.TypeParameters.Length > 0
            ? "<" + string.Join(", ", method.TypeParameters.Select(tp => EscapeIdent(tp.Name))) + ">"
            : "";
        var constraints = FormatOverrideConstraints(method.TypeParameters);
        return $"{staticPrefix}{retText} {ifaceText}.{EscapeIdent(method.Name)}{typeParams}({parms}){constraints} {body}";
    }

    private static string? OperatorSymbolForName(string metadataName) => metadataName switch
    {
        "op_Addition" => "+",
        "op_CheckedAddition" => "checked +",
        "op_Subtraction" => "-",
        "op_CheckedSubtraction" => "checked -",
        "op_Multiply" => "*",
        "op_CheckedMultiply" => "checked *",
        "op_Division" => "/",
        "op_CheckedDivision" => "checked /",
        "op_Modulus" => "%",
        "op_UnaryNegation" => "-",
        "op_CheckedUnaryNegation" => "checked -",
        "op_UnaryPlus" => "+",
        "op_Increment" => "++",
        "op_CheckedIncrement" => "checked ++",
        "op_Decrement" => "--",
        "op_CheckedDecrement" => "checked --",
        "op_LogicalNot" => "!",
        "op_OnesComplement" => "~",
        "op_BitwiseAnd" => "&",
        "op_BitwiseOr" => "|",
        "op_ExclusiveOr" => "^",
        "op_LeftShift" => "<<",
        "op_RightShift" => ">>",
        "op_UnsignedRightShift" => ">>>",
        "op_Equality" => "==",
        "op_Inequality" => "!=",
        "op_LessThan" => "<",
        "op_GreaterThan" => ">",
        "op_LessThanOrEqual" => "<=",
        "op_GreaterThanOrEqual" => ">=",
        "op_True" => "true",
        "op_False" => "false",
        _ => null
    };

    private static string FormatExplicitInterfaceProperty(string ifaceText, IPropertySymbol prop)
    {
        var staticPrefix = prop.IsStatic ? "static " : "";
        var refPrefix = prop.RefKind switch
        {
            RefKind.Ref => "ref ",
            RefKind.RefReadOnly => "ref readonly ",
            _ => ""
        };
        var typeText = refPrefix + prop.Type.ToDisplayString(StubTypeFormat);
        var accessors = new List<string>();
        if (prop.GetMethod is not null)
        {
            accessors.Add(prop.ReturnsByRef || prop.ReturnsByRefReadonly ? "get { throw null; }" : "get => throw null;");
        }

        if (prop.SetMethod is not null)
        {
            accessors.Add(prop.SetMethod.IsInitOnly ? "init { }" : "set { }");
        }

        var accessorBody = "{ " + string.Join(" ", accessors) + " }";
        if (prop.IsIndexer)
        {
            var parms = string.Join(", ", prop.Parameters.Select(FormatStubParameter));
            return $"{staticPrefix}{typeText} {ifaceText}.this[{parms}] {accessorBody}";
        }

        return $"{staticPrefix}{typeText} {ifaceText}.{EscapeIdent(prop.Name)} {accessorBody}";
    }

    private static string FormatStubParameter(IParameterSymbol parameter)
    {
        var prefix = parameter.RefKind switch
        {
            RefKind.Ref => "ref ",
            RefKind.Out => "out ",
            RefKind.In => "in ",
            RefKind.RefReadOnlyParameter => "ref readonly ",
            _ => parameter.IsParams ? "params " : ""
        };
        return $"{prefix}{parameter.Type.ToDisplayString(StubTypeFormat)} {EscapeIdent(parameter.Name)}";
    }

    private static string EscapeIdent(string name) =>
        SyntaxFacts.GetKeywordKind(name) != SyntaxKind.None ? "@" + name : name;
}
