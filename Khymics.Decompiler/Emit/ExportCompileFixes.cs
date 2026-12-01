using System.Globalization;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 导出的收尾：让 C# 编译器指出机器码里没有、源码里必须写出来的那些东西，就地补上。
/// <list type="bullet">
/// <item>显式转换：机器码里整数和枚举、字符、窄整数是同一个寄存器，引用的向下转型 IL2CPP 按实际类型直接用（CS0266 / CS0029 / CS1503，编译器确认存在显式转换才写）。</item>
/// <item>定值分析：寄存器没有“未赋值”。没有初值的局部补 <c>= default</c>（CS0165），out 形参在入口清零（CS0177），走不到 return 的路径补 <c>throw</c>（CS0161）。这些诊断要方法绑定没错才会出，所以多轮。</item>
/// <item>语句形状：纯读当语句（CS0201）写成 <c>_ = x;</c>；走不到的重复 case 标签删掉（CS8120 / CS0152）。</item>
/// </list>
/// 判据只来自编译诊断和符号，不看名字。改动只增加写法上要求的东西，不改变算了什么
/// （访问不到的成员换成哪个公开成员要看被调方的体，这里看不到，不换）。
/// 编译器说转换不存在（CS0030 一族）多半是读错了类型，不在这里掩盖。
/// </summary>
/// <summary>导出收尾修复模式：<see cref="SafeOnly"/> 只做严格保语义的语法补全；<see cref="AllowLossy"/> 额外启用启发式兜底。</summary>
public enum ExportCompileFixMode
{
    SafeOnly = 0,
    AllowLossy = 1
}

public static class ExportCompileFixes
{
    private const int MaxRounds = 5;

    /// <summary>每补一处打一行（<c>[compile-fix] 代号 文件:行 诊断</c>）：这一层补了些什么、各有多少，按它查上游该修的地方。</summary>
    private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_COMPILEFIX") == "1";

    private static readonly SymbolDisplayFormat TypeFormat = SymbolDisplayFormat.MinimallyQualifiedFormat
        .WithMiscellaneousOptions(SymbolDisplayFormat.MinimallyQualifiedFormat.MiscellaneousOptions | SymbolDisplayMiscellaneousOptions.UseSpecialTypes);

    public static int Apply(
        string directory,
        IReadOnlyList<MetadataReference> references,
        IReadOnlyList<SyntaxTree>? companions = null,
        ExportCompileFixMode mode = ExportCompileFixMode.SafeOnly)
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

        // 同程序集里没导出的类型的桩（见 ExportStubReferences）一起编译；它们自己的错不补、也不写回。
        trees.AddRange(companions ?? []);
        return Apply(trees, references, tree =>
        {
            if (!ExportStubReferences.IsCompanion(tree))
            {
                File.WriteAllText(tree.FilePath, tree.GetRoot().ToFullString());
            }
        }, mode);
    }

    /// <summary>导出目录按给定引用编译的全部错误：<c>代号\t相对路径:行\t消息</c>。</summary>
    public static List<string> Errors(string directory, IReadOnlyList<MetadataReference> references, IReadOnlyList<SyntaxTree>? companions = null)
    {
        ArgumentNullException.ThrowIfNull(directory);
        var options = new CSharpParseOptions(LanguageVersion.Latest);
        var trees = Directory.EnumerateFiles(directory, "*.cs", SearchOption.AllDirectories)
            .AsParallel()
            .Select(file => CSharpSyntaxTree.ParseText(File.ReadAllText(file), options, file))
            .ToList();
        return Errors(trees, directory, references, companions);
    }

    /// <summary>对已解析好的语法树列表执行错误审计，避免同一导出流水线重复读盘解析。</summary>
    public static List<string> Errors(
        IReadOnlyList<SyntaxTree> trees,
        string baseDirectory,
        IReadOnlyList<MetadataReference> references,
        IReadOnlyList<SyntaxTree>? companions = null)
    {
        ArgumentNullException.ThrowIfNull(trees);
        ArgumentNullException.ThrowIfNull(baseDirectory);
        ArgumentNullException.ThrowIfNull(references);
        var allTrees = companions is { Count: > 0 } ? trees.Concat(companions) : trees;
        return CSharpCompilation.Create(
                "export",
                allTrees,
                references,
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true, concurrentBuild: true))
            .GetDiagnostics()
            .Where(item => item.Severity == DiagnosticSeverity.Error && !(item.Location.SourceTree is { } source && ExportStubReferences.IsCompanion(source)))
            .Select(item =>
            {
                var span = item.Location.GetLineSpan();
                var relative = span.Path is { Length: > 0 } path ? Path.GetRelativePath(baseDirectory, path) : "?";
                return $"{item.Id}\t{relative}:{span.StartLinePosition.Line + 1}\t{item.GetMessage(CultureInfo.InvariantCulture)}";
            })
            .ToList();
    }

    /// <summary>改过的树交给 <paramref name="write"/>。返回补上的处数。</summary>
    public static int Apply(
        List<SyntaxTree> trees,
        IReadOnlyList<MetadataReference> references,
        Action<SyntaxTree> write,
        ExportCompileFixMode mode = ExportCompileFixMode.SafeOnly)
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
            var edits = new Dictionary<SyntaxTree, Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>>>();
            foreach (var group in compilation.GetDiagnostics()
                .Where(item => item.Severity == DiagnosticSeverity.Error && item.Location.SourceTree is { } source && !ExportStubReferences.IsCompanion(source))
                .GroupBy(item => item.Location.SourceTree!))
            {
                var model = compilation.GetSemanticModel(group.Key);
                var root = group.Key.GetRoot();
                var nodes = new Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>>();
                var prependedOutParams = new HashSet<(BlockSyntax Block, string Name)>();
                var appendedThrowBlocks = new HashSet<BlockSyntax>();
                foreach (var diagnostic in group)
                {
                    var before = nodes.Count;
                    Note(diagnostic, root, model, compilation, nodes, mode, prependedOutParams, appendedThrowBlocks);
                    if (s_trace && nodes.Count > before)
                    {
                        var line = diagnostic.Location.GetLineSpan();
                        Console.Error.WriteLine(
                            $"[compile-fix] {diagnostic.Id}\t{Path.GetFileName(line.Path)}:{line.StartLinePosition.Line + 1}\t{diagnostic.GetMessage(CultureInfo.InvariantCulture)}");
                    }
                }

                if (nodes.Count > 0)
                {
                    edits[group.Key] = nodes;
                }
            }

            if (edits.Count == 0)
            {
                break;
            }

            total += edits.Sum(edit => edit.Value.Count);
            foreach (var (tree, nodes) in edits)
            {
                var root = tree.GetRoot().ReplaceNodes(nodes.Keys, (original, rewritten) => nodes[original](rewritten));
                var updated = tree.WithRootAndOptions(root, tree.Options);
                var index = treeIndices[tree];
                treeIndices.Remove(tree);
                trees[index] = updated;
                treeIndices[updated] = index;
                touched.Add(tree.FilePath);
            }
        }

        foreach (var tree in trees.Where(tree => touched.Contains(tree.FilePath)))
        {
            write(tree);
        }

        return total;
    }

    private static void Note(
        Diagnostic diagnostic,
        SyntaxNode root,
        SemanticModel model,
        CSharpCompilation compilation,
        Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes,
        ExportCompileFixMode mode,
        HashSet<(BlockSyntax Block, string Name)> prependedOutParams,
        HashSet<BlockSyntax> appendedThrowBlocks)
    {
        var allowLossy = mode == ExportCompileFixMode.AllowLossy;
        var node = root.FindNode(diagnostic.Location.SourceSpan, getInnermostNodeForTie: true);
        switch (diagnostic.Id)
        {
            case "CS0266" or "CS0029" or "CS0031":
                if (node is ExpressionSyntax value && !nodes.ContainsKey(value))
                {
                    var info = model.GetTypeInfo(value);
                    Cast(value, info.Type, info.ConvertedType, model, compilation, nodes, allowLossy);
                }

                break;
            case "CS0221":
                // 常量溢出目标类型（如 `(uint)-1`、`unchecked` 缺失）：补上 `unchecked(...)`。
                if (node.FirstAncestorOrSelf<CastExpressionSyntax>() is { } overflowCast
                    && !nodes.ContainsKey(overflowCast))
                {
                    nodes[overflowCast] = rewritten =>
                        SyntaxFactory.CheckedExpression(SyntaxKind.UncheckedExpression, ((ExpressionSyntax)rewritten).WithoutTrivia()).WithTriviaFrom(rewritten);
                }

                break;
            case "CS1503":
                if (node is ExpressionSyntax argument
                    && node.Parent is ArgumentSyntax { Parent: BaseArgumentListSyntax list } passed
                    && !nodes.ContainsKey(argument)
                    && ParameterType(diagnostic, list, passed, model) is { } declared)
                {
                    if (passed.RefKindKeyword.IsKind(SyntaxKind.OutKeyword)
                        || passed.RefKindKeyword.IsKind(SyntaxKind.RefKeyword))
                    {
                        Retype(argument, declared, model, compilation, nodes, allowLossy);
                    }
                    else
                    {
                        Cast(argument, model.GetTypeInfo(argument).Type, declared, model, compilation, nodes, allowLossy);
                    }
                }

                break;
            case "CS0165":
                if (model.GetSymbolInfo(node).Symbol is ILocalSymbol local
                    && local.DeclaringSyntaxReferences is [var reference]
                    && reference.GetSyntax() is VariableDeclaratorSyntax { Initializer: null, Parent: VariableDeclarationSyntax { Parent: LocalDeclarationStatementSyntax } } declarator
                    && !nodes.ContainsKey(declarator))
                {
                    nodes[declarator] = rewritten => ((VariableDeclaratorSyntax)rewritten).WithInitializer(
                        SyntaxFactory.EqualsValueClause(SyntaxFactory.LiteralExpression(SyntaxKind.DefaultLiteralExpression)));
                }

                break;
            case "CS0177":
                if (Quoted(diagnostic, 0) is { } name && Body(node) is { } outBody)
                {
                    var escaped = CSharpNames.Identifier(name, "param");
                    if (prependedOutParams.Add((outBody, escaped)) && !StartsWithDefaultAssignment(outBody, escaped))
                    {
                        Prepend(outBody, SyntaxFactory.ParseStatement($"{escaped} = default;"), nodes);
                    }
                }

                break;
            case "CS0161":
                if (Body(node) is { } falling && appendedThrowBlocks.Add(falling))
                {
                    Append(falling, SyntaxFactory.ParseStatement("throw null;"), nodes);
                }

                break;
            case "CS0214":
                // 用到了指针类型的表达式（读 `void*` 字段、交给收指针的方法）却不在不安全上下文里：给所在的成员加 unsafe。
                // 若所在成员是 async 方法（不能在签名加 unsafe，CS4004），改为给当前不含 await 的语句套 unsafe { ... }。
                if (node.FirstAncestorOrSelf<MemberDeclarationSyntax>(member => member is BaseMethodDeclarationSyntax or BasePropertyDeclarationSyntax or BaseFieldDeclarationSyntax) is { } unsafeMember)
                {
                    if (!nodes.ContainsKey(unsafeMember)
                        && !ReferenceEquals(CSharpUnsafeContexts.MarkMember(unsafeMember), unsafeMember))
                    {
                        nodes[unsafeMember] = rewritten => CSharpUnsafeContexts.MarkMember(rewritten);
                    }
                    else if (unsafeMember is BaseMethodDeclarationSyntax { Modifiers: var mods }
                        && mods.Any(SyntaxKind.AsyncKeyword)
                        && node.FirstAncestorOrSelf<StatementSyntax>(s => s is not BlockSyntax && s.Parent is BlockSyntax) is { } unsafeStmt
                        && !nodes.ContainsKey(unsafeStmt)
                        && !CSharpUnsafeContexts.ContainsAwait(unsafeStmt))
                    {
                        nodes[unsafeStmt] = rewritten => CSharpUnsafeContexts.WrapStatementUnsafe((StatementSyntax)rewritten);
                    }
                }

                break;
            case "CS0201":
                // 如果作用域内已有名为 `_` 的局部/形参/字段/属性，写成 `_ = expr;` 会静默覆盖 `_` 或报 CS0029，不可改写。
                if (node.FirstAncestorOrSelf<ExpressionStatementSyntax>() is { } discarded
                    && !nodes.ContainsKey(discarded)
                    && !model.LookupSymbols(discarded.SpanStart, name: "_").Any(s => s is ILocalSymbol or IParameterSymbol or IFieldSymbol or IPropertySymbol))
                {
                    nodes[discarded] = rewritten => ((ExpressionStatementSyntax)rewritten).WithExpression(
                        SyntaxFactory.AssignmentExpression(
                            SyntaxKind.SimpleAssignmentExpression,
                            SyntaxFactory.IdentifierName("_").WithTrailingTrivia(SyntaxFactory.Space),
                            SyntaxFactory.Token(SyntaxKind.EqualsToken).WithTrailingTrivia(SyntaxFactory.Space),
                            ((ExpressionStatementSyntax)rewritten).Expression.WithoutLeadingTrivia()));
                }

                break;
            case "CS0117" or "CS0122":
                // Unity 内部欧拉角 API（Quaternion.Internal_FromEulerRad(rad)）为私有/裁剪成员，
                // 若因弧度变量跨语句复用（如同时传给 material.SetFloat("_Angle", angle)）未能提前消去 Deg2Rad，
                // 直接等价改写为公开 API Quaternion.Euler(... * Mathf.Rad2Deg)，语义 100% 一致且可编译。
                if (TryRewriteQuaternionFromEulerRad(node, model, nodes))
                {
                    break;
                }

                break;
            case "CS0103":
                // 显式接口实现只能经接口调（`void IAdapter.Dismiss()` / `void IAdapter.Run<T>()`，机器码是直接调用）。
                if (node.FirstAncestorOrSelf<SimpleNameSyntax>() is { Parent: InvocationExpressionSyntax invocation } called
                    && !nodes.ContainsKey(called)
                    && model.GetEnclosingSymbol(called.SpanStart)?.ContainingType is { } enclosing
                    && ExplicitInterface(
                        enclosing,
                        called.Identifier.ValueText,
                        isInvocation: true,
                        argCount: invocation.ArgumentList.Arguments.Count,
                        typeArgCount: called is GenericNameSyntax g1 ? g1.TypeArgumentList.Arguments.Count : 0) is { } match
                    && CanSafelyCastThroughInterface(enclosing, match.Member, allowLossy))
                {
                    nodes[called] = rewritten => ThroughInterface(SyntaxFactory.ThisExpression(), match.Interface, (SimpleNameSyntax)rewritten, model, called.SpanStart);
                }

                break;
            case "CS1061":
                if (node.FirstAncestorOrSelf<MemberAccessExpressionSyntax>() is { } member
                    && !nodes.ContainsKey(member)
                    && model.GetTypeInfo(member.Expression).Type is { } held)
                {
                    var isCall = member.Parent is InvocationExpressionSyntax;
                    var callArgs = member.Parent is InvocationExpressionSyntax inv ? inv.ArgumentList.Arguments.Count : 0;
                    var typeArgs = member.Name is GenericNameSyntax g2 ? g2.TypeArgumentList.Arguments.Count : 0;
                    if (ExplicitInterface(held, member.Name.Identifier.ValueText, isCall, callArgs, typeArgs) is { } through
                        && CanSafelyCastThroughInterface(held, through.Member, allowLossy))
                    {
                        nodes[member] = rewritten => ThroughInterface(((MemberAccessExpressionSyntax)rewritten).Expression, through.Interface, ((MemberAccessExpressionSyntax)rewritten).Name, model, member.SpanStart);
                    }
                    else if (allowLossy
                        && member.Parent is InvocationExpressionSyntax { ArgumentList.Arguments.Count: var given }
                        && HolderOf(held, member.Name.Identifier.ValueText, given, model, member.SpanStart) is { } carrier)
                    {
                        // 被调方法不读 this：LTO 去掉了读接收者的那句，x0 留着别的值（`scr.fading.LivingCor(scr, s)` 成了 `scr.LivingCor(scr, s)`）。有这个方法的类型只有一个成员对得上时，就是它。
                        nodes[member] = rewritten =>
                        {
                            var current = (MemberAccessExpressionSyntax)rewritten;
                            return current.WithExpression(SyntaxFactory.MemberAccessExpression(SyntaxKind.SimpleMemberAccessExpression, Receiver(current.Expression), SyntaxFactory.IdentifierName(carrier.Name)));
                        };
                    }
                }

                break;
            case "CS7036":
                // LTO 把永远是同一个常量的形参传播进了被调方：调用点不再传（`SetupMainCluster()`）。缺的都写默认值（仅在 AllowLossy 下启用）。
                if (allowLossy
                    && node.FirstAncestorOrSelf<InvocationExpressionSyntax>() is { } shortCall
                    && !nodes.ContainsKey(shortCall)
                    && model.GetSymbolInfo(shortCall).CandidateSymbols.OfType<IMethodSymbol>().FirstOrDefault(method => method.Parameters.Length > shortCall.ArgumentList.Arguments.Count) is { } wanted)
                {
                    var missing = wanted.Parameters.Length - shortCall.ArgumentList.Arguments.Count;
                    nodes[shortCall] = rewritten =>
                    {
                        var call = (InvocationExpressionSyntax)rewritten;
                        return call.WithArgumentList(call.ArgumentList.AddArguments(
                            [.. Enumerable.Range(0, missing).Select(_ => SyntaxFactory.Argument(SyntaxFactory.LiteralExpression(SyntaxKind.DefaultLiteralExpression)))]));
                    };
                }

                goto case "CS1729";
            case "CS1729":
                // 直接基类的构造函数被内联，调用的是更上一层的（`: base(UnitType.Bullet)`）。隐式的 base() 走的就是那条链（仅在 AllowLossy 下丢弃实参）。
                if (allowLossy
                    && node.FirstAncestorOrSelf<ConstructorInitializerSyntax>() is { RawKind: (int)SyntaxKind.BaseConstructorInitializer, Parent: ConstructorDeclarationSyntax constructor }
                    && !nodes.ContainsKey(constructor)
                    && model.GetDeclaredSymbol(constructor)?.ContainingType.BaseType is { } baseType
                    && baseType.InstanceConstructors.Any(item => item.Parameters.Length == 0 && item.DeclaredAccessibility != Accessibility.Private))
                {
                    nodes[constructor] = rewritten => ((ConstructorDeclarationSyntax)rewritten).WithInitializer(null);
                }

                break;
            case "CS0507":
                // 注入工具（Mirror 的 weaver）生成的覆写是 public，基类的虚方法是 protected：IL 许可，C# 要求一致。基类在别的程序集，放宽不了，覆写随基类。
                // 跨程序集覆写 protected internal 且无 InternalsVisibleTo 时，C# 要求写作 protected（而非 protected internal）。
                if (node.FirstAncestorOrSelf<MemberDeclarationSyntax>() is { } overriding
                    && !nodes.ContainsKey(overriding)
                    && Overridden(model.GetDeclaredSymbol(overriding)) is { } overridden)
                {
                    var targetAccess = overridden.DeclaredAccessibility;
                    if (targetAccess == Accessibility.ProtectedOrInternal
                        && !SymbolEqualityComparer.Default.Equals(overridden.ContainingAssembly, compilation.Assembly)
                        && !overridden.ContainingAssembly.GivesAccessTo(compilation.Assembly))
                    {
                        targetAccess = Accessibility.Protected;
                    }

                    nodes[overriding] = rewritten => WithAccess((MemberDeclarationSyntax)rewritten, targetAccess);
                }

                break;
            case "CS4032" or "CS4033" or "CS4034" or "CS4035":
                // 状态机折回来的方法/局部函数/lambda/匿名方法声明上少了 async：必须给最内层直接包围 await 的函数加 async，不能误加到外层方法上；
                // 且在含 partial 的声明上 async 必须位于 partial 之前（防 CS0267）。
                if (FindInnermostAsyncOwner(node) is { } asyncOwner && !nodes.ContainsKey(asyncOwner))
                {
                    nodes[asyncOwner] = AddAsyncModifier;
                }

                break;
            case "CS0023":
                // `!s`：结构体放在标量的位置上是它偏移 0 处的成员（仅 AllowLossy 启用启发式猜字段）。
                if (allowLossy
                    && node is PrefixUnaryExpressionSyntax { Operand: var tested } prefix
                    && !nodes.ContainsKey(prefix)
                    && model.GetTypeInfo(tested).Type is { IsValueType: true, TypeKind: TypeKind.Struct } holder
                    && FirstMember(holder, compilation.GetSpecialType(SpecialType.System_Boolean), compilation, model, tested.SpanStart) is { } flag)
                {
                    nodes[prefix] = rewritten =>
                    {
                        var current = (PrefixUnaryExpressionSyntax)rewritten;
                        return current.WithOperand(SyntaxFactory.MemberAccessExpression(SyntaxKind.SimpleMemberAccessExpression, Receiver(current.Operand), SyntaxFactory.IdentifierName(flag.Name)));
                    };
                }

                break;
            case "CS0030" when allowLossy
                && node is CastExpressionSyntax { Type: var scalar, Expression: var packed } first
                && !nodes.ContainsKey(first)
                && model.GetTypeInfo(packed).Type is { IsValueType: true, TypeKind: TypeKind.Struct } structure
                && model.GetTypeInfo(scalar).Type is { } scalarType
                && scalarType.SpecialType is SpecialType.System_Single or SpecialType.System_Double or SpecialType.System_Int32 or SpecialType.System_UInt32 or SpecialType.System_Int16 or SpecialType.System_UInt16 or SpecialType.System_Byte or SpecialType.System_SByte or SpecialType.System_Boolean
                && structure.GetMembers().OfType<IFieldSymbol>().FirstOrDefault(field => !field.IsStatic) is { } leading
                && model.IsAccessible(packed.SpanStart, leading)
                && compilation.ClassifyConversion(leading.Type, scalarType).Exists:
                // `(float)item`：`scvtf s0, w8` 读的是结构体开头那一格（仅 AllowLossy 启用）。
                nodes[first] = rewritten =>
                {
                    var current = (CastExpressionSyntax)rewritten;
                    return current.WithExpression(SyntaxFactory.MemberAccessExpression(SyntaxKind.SimpleMemberAccessExpression, Receiver(current.Expression), SyntaxFactory.IdentifierName(leading.Name)));
                };
                break;
            case "CS0030":
                // bool 与整数之间 C# 没有转换：cset 出来的 0 / 1 当数用写 `(T)(b ? 1 : 0)`，整数当真值用写 `i != 0`
                // （DOTween Sequence 的 `(int)(num != 0 ^ s.isBackwards)`、`(bool)((isPlaying ? 1 : 0) & …)`，Clipper 的 `(int)(isHole ^ reverse) == …`）。
                if (node is CastExpressionSyntax { Type: var truthTo, Expression: var truthFrom } truthCast
                    && !nodes.ContainsKey(truthCast)
                    && model.GetTypeInfo(truthFrom).Type is { } truthSource
                    && model.GetTypeInfo(truthTo).Type is { } truthTarget
                    && (truthSource.SpecialType == SpecialType.System_Boolean && IsIntegral(truthTarget.SpecialType)
                        || IsIntegral(truthSource.SpecialType) && truthTarget.SpecialType == SpecialType.System_Boolean))
                {
                    var toBoolean = truthTarget.SpecialType == SpecialType.System_Boolean;
                    nodes[truthCast] = rewritten =>
                    {
                        var cast = (CastExpressionSyntax)rewritten;
                        var operand = cast.Expression.WithoutTrivia() is ParenthesizedExpressionSyntax or IdentifierNameSyntax or MemberAccessExpressionSyntax or InvocationExpressionSyntax or LiteralExpressionSyntax
                            ? cast.Expression.WithoutTrivia()
                            : SyntaxFactory.ParenthesizedExpression(cast.Expression.WithoutTrivia());
                        return toBoolean
                            ? SyntaxFactory.ParenthesizedExpression(SyntaxFactory.BinaryExpression(
                                SyntaxKind.NotEqualsExpression,
                                operand,
                                SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(0)))).WithTriviaFrom(cast)
                            : cast.WithExpression(SyntaxFactory.ParenthesizedExpression(SyntaxFactory.ConditionalExpression(
                                operand,
                                SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(1)),
                                SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(0)))));
                    };
                    break;
                }

                // 引用之间编译器认定不相干：SafeOnly 仅允许至少一侧含开放类型形参（共享泛型擦除，如 object[] -> T[]）；
                // 两个具体不相关类之间的 (Z)(object)a 必然在运行时抛 InvalidCastException，仅 AllowLossy 才允许。
                if (node is CastExpressionSyntax { Type: var castTo, Expression: var castFrom } impossible
                    && !nodes.ContainsKey(impossible)
                    && model.GetTypeInfo(castFrom).Type is { IsReferenceType: true } impossibleFrom
                    && model.GetTypeInfo(castTo).Type is { IsReferenceType: true } impossibleTo
                    && CanCastThroughObject(impossibleFrom, impossibleTo, allowLossy))
                {
                    nodes[impossible] = rewritten =>
                    {
                        var cast = (CastExpressionSyntax)rewritten;
                        return cast.WithExpression(SyntaxFactory.CastExpression(
                            SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword)),
                            Receiver(cast.Expression)));
                    };
                }

                break;
            case "CS0019":
                Operands(node, model, compilation, nodes, allowLossy);
                break;
            case "CS0121" when allowLossy:
                Ambiguous(node, root, model, compilation, nodes);
                break;
            case "CS9342" when allowLossy:
                DisambiguateBidirectionalOperator(node, model, compilation, nodes);
                break;
            case "CS0149":
                // 跳转表选方法再调（`(i switch { 0 => A, 1 => B })(x)`）：方法组没有自然类型，写成 switch 语句。
                if (node.FirstAncestorOrSelf<ExpressionStatementSyntax>() is { Expression: InvocationExpressionSyntax { Expression: ParenthesizedExpressionSyntax { Expression: SwitchExpressionSyntax } } } chosen && !nodes.ContainsKey(chosen))
                {
                    nodes[chosen] = rewritten => SelectedCall((ExpressionStatementSyntax)rewritten);
                }

                break;
            // 访问不到的私有成员（内联进来的取值器 / 设值器 / 公开包装）不在这里按名字换成「同名」的属性或方法：名字不是证据。
            // 换不换由结构化那一层拿被调方自己的体去比（StructuredInlinedValueMethodPass：体就是一句 return this.f / this.f = value / return 触发方法(形参…) 才换）；
            // 比不上的原样留着，编译错误就指在那里。以前这里的两条（`_x` / `m_X` → 同名属性、`Internal_X` → `X`）会把那一层拒掉的又换回去——
            // `DateTimeOffset._dateTime` 写成 `.DateTime`（那是算上时差的 ClockDateTime），编得过，值是错的。
            // 同理不认「只有一个私有字段的值类型，读那个字段就是整颗值」「`new S { f = v }` 就是 `(S)v`」：字节是对得上，
            // 可写出来靠的是用户定义的转换，它的体这里看不到（`implicit operator int(S s) => 0` 换过去就成了 0）。
            case "CS0571":
                // 显式调了属性/索引器/事件访问器（get_X / set_X / get_Item / set_Item / [IndexerName] 如 get_Chars / add_E / remove_E）。
                if (node.FirstAncestorOrSelf<InvocationExpressionSyntax>() is { } accessor
                    && !nodes.ContainsKey(accessor))
                {
                    var isIndexer = IsIndexerAccessor(accessor, model);
                    if (CanRewriteAccessorCall(accessor, isIndexer))
                    {
                        nodes[accessor] = rewritten => RewriteAccessorCall((InvocationExpressionSyntax)rewritten, isIndexer);
                    }
                }

                break;
            case "CS1612":
                ThroughCopy(node, model, nodes, allowLossy);
                break;
            case "CS0311":
                // 共享泛型代码里调别的泛型方法，类型实参只在运行时的 RGCTX 里，猜出来的不满足约束（仅 AllowLossy 启用）。
                if (allowLossy
                    && node.DescendantNodesAndSelf().OfType<GenericNameSyntax>().FirstOrDefault() is { TypeArgumentList.Arguments.Count: 1 } generic
                    && !nodes.ContainsKey(generic)
                    && model.GetEnclosingSymbol(generic.SpanStart) is IMethodSymbol { TypeParameters: [var own] })
                {
                    nodes[generic] = rewritten => ((GenericNameSyntax)rewritten).WithTypeArgumentList(
                        SyntaxFactory.TypeArgumentList(SyntaxFactory.SingletonSeparatedList<TypeSyntax>(SyntaxFactory.IdentifierName(own.Name))));
                }

                break;
            case "CS0233" or "CS0208":
                // sizeof 写不了没有约束成 unmanaged 的类型形参或含托管字段的类型：
                // 仅当目标编译引用里确实存在 System.Runtime.CompilerServices.Unsafe 时才改写成 Unsafe.SizeOf<T>()，
                // 避免在纯 netstandard2.1 工程里制造必然失败的 CS0234。
                if (node.FirstAncestorOrSelf<SizeOfExpressionSyntax>() is { Type: var measured } size
                    && !nodes.ContainsKey(size)
                    && compilation.GetTypeByMetadataName("System.Runtime.CompilerServices.Unsafe") is not null)
                {
                    nodes[size] = rewritten => SyntaxFactory.ParseExpression($"System.Runtime.CompilerServices.Unsafe.SizeOf<{measured}>()").WithTriviaFrom(rewritten);
                }

                break;
            case "CS8120" or "CS0152":
                if (node.FirstAncestorOrSelf<SwitchLabelSyntax>() is { Parent: SwitchSectionSyntax { Labels.Count: > 1 } dupSection } label
                    && !nodes.ContainsKey(dupSection))
                {
                    var labelIndex = dupSection.Labels.IndexOf(label);
                    var duplicateInSameSection = labelIndex > 0
                        && dupSection.Labels.Take(labelIndex).Any(prev => prev.IsEquivalentTo(label));
                    if (duplicateInSameSection || allowLossy)
                    {
                        nodes[dupSection] = rewritten =>
                        {
                            var section = (SwitchSectionSyntax)rewritten;
                            var index = dupSection.Labels.IndexOf(label);
                            return section.WithLabels(section.Labels.RemoveAt(index));
                        };
                    }
                }

                break;
        }
    }

    /// <summary>
    /// 运算符两边的类型对不上：<c>a ?? b</c> 两边是兄弟类（寄存器不分类型）按共同基类比；枚举和整数比按整数比；两个不相干的引用比指针。
    /// </summary>
    private static void Operands(SyntaxNode node, SemanticModel model, CSharpCompilation compilation, Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes, bool allowLossy)
    {
        if (node is not BinaryExpressionSyntax binary || nodes.ContainsKey(binary))
        {
            return;
        }

        var left = model.GetTypeInfo(binary.Left).Type;
        var right = model.GetTypeInfo(binary.Right).Type;
        if (left is null or IErrorTypeSymbol || right is null or IErrorTypeSymbol)
        {
            return;
        }

        var objectType = SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword));
        switch (binary.Kind())
        {
            case SyntaxKind.CoalesceExpression when left.IsReferenceType && right.IsReferenceType:
            {
                var common = CommonBase(left, right, compilation);
                var type = common is null ? objectType : SyntaxFactory.ParseTypeName(common.ToMinimalDisplayString(model, binary.SpanStart, TypeFormat));
                nodes[binary] = rewritten =>
                {
                    var current = (BinaryExpressionSyntax)rewritten;
                    return current.WithLeft(SyntaxFactory.CastExpression(type, Receiver(current.Left)));
                };
                break;
            }

            case SyntaxKind.EqualsExpression or SyntaxKind.NotEqualsExpression when left.TypeKind == TypeKind.Enum && IsInteger(right) || right.TypeKind == TypeKind.Enum && IsInteger(left):
            {
                var enumOnLeft = left.TypeKind == TypeKind.Enum;
                var number = SyntaxFactory.ParseTypeName((enumOnLeft ? right : left).ToMinimalDisplayString(model, binary.SpanStart, TypeFormat));
                nodes[binary] = rewritten =>
                {
                    var current = (BinaryExpressionSyntax)rewritten;
                    return enumOnLeft
                        ? current.WithLeft(SyntaxFactory.CastExpression(number, Receiver(current.Left)))
                        : current.WithRight(SyntaxFactory.CastExpression(number, Receiver(current.Right)));
                };
                break;
            }

            // `(object)a == (object)b` 会绕过用户定义的 op_Equality（UnityEngine.Object 销毁判空、string 值相等、Type/Delegate/自定义运算符）：
            // 仅在 AllowLossy 模式下且双方均非 UnityEngine.Object 且无自定义 == / != 运算符时才允许退化为引用相等。
            case SyntaxKind.EqualsExpression or SyntaxKind.NotEqualsExpression
                when allowLossy
                    && left.IsReferenceType
                    && right.IsReferenceType
                    && !IsUnityEngineObject(left)
                    && !IsUnityEngineObject(right)
                    && !HasCustomEquality(left)
                    && !HasCustomEquality(right):
                nodes[binary] = rewritten =>
                {
                    var current = (BinaryExpressionSyntax)rewritten;
                    return current
                        .WithLeft(SyntaxFactory.CastExpression(objectType, Receiver(current.Left)))
                        .WithRight(SyntaxFactory.CastExpression(objectType, Receiver(current.Right)));
                };
                break;
        }
    }

    private static bool HasCustomEquality(ITypeSymbol type)
    {
        if (type.SpecialType is SpecialType.System_String or SpecialType.System_Delegate or SpecialType.System_MulticastDelegate)
        {
            return true;
        }

        for (var current = type; current is not null; current = current.BaseType)
        {
            if (current.Name is "Type" or "Delegate" or "MulticastDelegate"
                && current.ContainingNamespace?.ToDisplayString() == "System")
            {
                return true;
            }

            if (current.GetMembers("op_Equality").OfType<IMethodSymbol>().Any(m => m.MethodKind == MethodKind.UserDefinedOperator)
                || current.GetMembers("op_Inequality").OfType<IMethodSymbol>().Any(m => m.MethodKind == MethodKind.UserDefinedOperator))
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsUnityEngineObject(ITypeSymbol type)
    {
        for (var current = type; current is not null; current = current.BaseType)
        {
            if (current.Name == "Object" && current.ContainingNamespace?.ToDisplayString() == "UnityEngine")
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsInteger(ITypeSymbol type) =>
        type.SpecialType is SpecialType.System_Int32 or SpecialType.System_UInt32 or SpecialType.System_Int64 or SpecialType.System_UInt64
            or SpecialType.System_Int16 or SpecialType.System_UInt16 or SpecialType.System_Byte or SpecialType.System_SByte;

    private static ITypeSymbol? CommonBase(ITypeSymbol left, ITypeSymbol right, CSharpCompilation compilation)
    {
        for (var current = left; current is not null; current = current.BaseType)
        {
            if (compilation.ClassifyConversion(right, current).IsImplicit)
            {
                return current;
            }
        }

        return null;
    }

    /// <summary>
    /// 重载决议两可（<c>Math.Min(23, hours)</c>：常量能进 byte，hours 是 byte，int 版第一个实参更好；或 <c>await</c> 扩展 <c>GetAwaiter</c> 在两个 using 命名空间间二义）：
    /// 机器码调的是定下来的一个，写清实参类型或去掉未被引用的冲突 using。
    /// </summary>
    private static void Ambiguous(SyntaxNode node, SyntaxNode root, SemanticModel model, CSharpCompilation compilation, Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes)
    {
        // await expr 的 GetAwaiter 扩展方法在两个 using 命名空间之间冲突（CS0121）：
        // 若某个冲突候选的命名空间在当前编译单元里没有任何类型被直接引用，安全删掉该冗余 using 指令。
        if (node.FirstAncestorOrSelf<AwaitExpressionSyntax>() is { } awaited
            && root is CompilationUnitSyntax unit)
        {
            var awaitCandidates = model.GetAwaitExpressionInfo(awaited).GetAwaiterMethod is null
                ? ExtractCandidateNamespaces(diagnosticNamespacesFromTree: unit, awaited, model)
                : [];
            if (awaitCandidates.Count > 1)
            {
                var usedNamespaces = CollectReferencedNamespaces(unit, model);
                var redundant = unit.Usings
                    .Where(u => u.Alias is null && u.Name is not null && awaitCandidates.Contains(u.Name.ToString()) && !usedNamespaces.Contains(u.Name.ToString()))
                    .ToList();
                if (redundant.Count > 0 && redundant.Count < awaitCandidates.Count)
                {
                    foreach (var directive in redundant)
                    {
                        if (!nodes.ContainsKey(directive))
                        {
                            nodes[directive] = _ => null!;
                        }
                    }

                    return;
                }
            }
        }

        if (node.FirstAncestorOrSelf<BaseObjectCreationExpressionSyntax>() is { ArgumentList: { } creationArguments } creation)
        {
            // 两个构造都吃 null：实参类型写在机器码里看不出来，取第一个候选，写清类型让它绑得上。
            if (model.GetSymbolInfo(creation).CandidateSymbols.OfType<IMethodSymbol>().FirstOrDefault(method => method.Parameters.Length == creationArguments.Arguments.Count) is { } constructor)
            {
                for (var index = 0; index < creationArguments.Arguments.Count; index++)
                {
                    var value = creationArguments.Arguments[index].Expression;
                    if (value is LiteralExpressionSyntax { RawKind: (int)SyntaxKind.NullLiteralExpression } && !nodes.ContainsKey(value))
                    {
                        var parameter = SyntaxFactory.ParseTypeName(constructor.Parameters[index].Type.ToMinimalDisplayString(model, value.SpanStart, TypeFormat));
                        nodes[value] = rewritten => rewritten is ExpressionSyntax expression ? SyntaxFactory.CastExpression(parameter, expression.WithoutTrivia()).WithTriviaFrom(expression) : rewritten;
                    }
                }
            }

            return;
        }

        if (node.FirstAncestorOrSelf<InvocationExpressionSyntax>() is not { } call
            || model.GetSymbolInfo(call).CandidateSymbols is not { Length: > 1 } candidates)
        {
            return;
        }

        var arguments = call.ArgumentList.Arguments;
        var chosen = candidates.OfType<IMethodSymbol>()
            .Where(method => method.Parameters.Length == arguments.Count)
            .OrderByDescending(method => method.Parameters.Sum(parameter => parameter.Type.SpecialType switch
            {
                SpecialType.System_Decimal => 9,
                SpecialType.System_Double => 8,
                SpecialType.System_Single => 7,
                SpecialType.System_Int64 or SpecialType.System_UInt64 => 6,
                SpecialType.System_Int32 or SpecialType.System_UInt32 => 5,
                _ => 0
            }))
            .FirstOrDefault();
        if (chosen is null)
        {
            return;
        }

        for (var index = 0; index < arguments.Count; index++)
        {
            var value = arguments[index].Expression;
            if (model.GetTypeInfo(value).Type is { } held
                && !SymbolEqualityComparer.Default.Equals(held, chosen.Parameters[index].Type)
                && !nodes.ContainsKey(value))
            {
                Cast(value, held, chosen.Parameters[index].Type, model, compilation, nodes, allowLossy: false);
            }
        }
    }

    private static HashSet<string> ExtractCandidateNamespaces(
        CompilationUnitSyntax diagnosticNamespacesFromTree,
        AwaitExpressionSyntax awaited,
        SemanticModel model)
    {
        var result = new HashSet<string>(StringComparer.Ordinal);
        if (model.GetTypeInfo(awaited.Expression).Type is not { } awaitableType)
        {
            return result;
        }

        foreach (var directive in diagnosticNamespacesFromTree.Usings)
        {
            if (directive.Alias is not null || directive.Name is null)
            {
                continue;
            }

            if (model.GetSymbolInfo(directive.Name).Symbol is not INamespaceSymbol ns)
            {
                continue;
            }

            foreach (var type in ns.GetTypeMembers())
            {
                if (!type.IsStatic)
                {
                    continue;
                }

                foreach (var method in type.GetMembers("GetAwaiter").OfType<IMethodSymbol>())
                {
                    if (method.IsExtensionMethod
                        && method.Parameters.Length == 1
                        && model.Compilation.ClassifyConversion(awaitableType, method.Parameters[0].Type).IsImplicit)
                    {
                        result.Add(directive.Name.ToString());
                    }
                }
            }
        }

        return result;
    }

    private static HashSet<string> CollectReferencedNamespaces(CompilationUnitSyntax unit, SemanticModel model)
    {
        var referenced = new HashSet<string>(StringComparer.Ordinal);
        foreach (var identifier in unit.DescendantNodes().OfType<SimpleNameSyntax>())
        {
            if (identifier.Ancestors().OfType<UsingDirectiveSyntax>().Any())
            {
                continue;
            }

            var symbol = model.GetSymbolInfo(identifier).Symbol;
            var ns = symbol switch
            {
                INamedTypeSymbol t => t.ContainingNamespace,
                IMethodSymbol m => m.ContainingNamespace,
                IPropertySymbol p => p.ContainingNamespace,
                IFieldSymbol f => f.ContainingNamespace,
                _ => null
            };
            if (ns is { IsGlobalNamespace: false })
            {
                referenced.Add(ns.ToDisplayString());
            }
        }

        return referenced;
    }

    /// <summary>
    /// 双向隐式转换类型间的运算符二义性（CS9342，如 <c>Vector2 - Vector3</c>）：
    /// 根据表达式的目标类型（或外层赋值/返回/算术容器的类型）给另一侧补最小显式转换，严格保语义。
    /// </summary>
    private static void DisambiguateBidirectionalOperator(
        SyntaxNode node,
        SemanticModel model,
        CSharpCompilation compilation,
        Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes)
    {
        if (node.FirstAncestorOrSelf<BinaryExpressionSyntax>() is not { } binary)
        {
            return;
        }

        var leftType = model.GetTypeInfo(binary.Left).Type;
        var rightType = model.GetTypeInfo(binary.Right).Type;
        if (leftType is null or IErrorTypeSymbol
            || rightType is null or IErrorTypeSymbol
            || SymbolEqualityComparer.Default.Equals(leftType, rightType))
        {
            return;
        }

        var leftToRight = compilation.ClassifyConversion(leftType, rightType).IsImplicit;
        var rightToLeft = compilation.ClassifyConversion(rightType, leftType).IsImplicit;
        if (!leftToRight || !rightToLeft)
        {
            return;
        }

        // 优先取上层期望的目标类型（赋值目标、返回类型、形参类型），否则按操作数两侧类型取左操作数类型。
        var preferred = ExpectedResultType(binary, model, leftType, rightType) ?? leftType;
        var targetIsLeft = SymbolEqualityComparer.Default.Equals(preferred, leftType);
        var operand = targetIsLeft ? binary.Right : binary.Left;
        var targetType = targetIsLeft ? leftType : rightType;
        if (nodes.ContainsKey(operand))
        {
            return;
        }

        var typeSyntax = SyntaxFactory.ParseTypeName(targetType.ToMinimalDisplayString(model, operand.SpanStart, TypeFormat));
        nodes[operand] = rewritten => rewritten is ExpressionSyntax expr
            ? SyntaxFactory.CastExpression(typeSyntax, Receiver(expr)).WithTriviaFrom(expr)
            : rewritten;
    }

    private static ITypeSymbol? ExpectedResultType(
        BinaryExpressionSyntax binary,
        SemanticModel model,
        ITypeSymbol leftType,
        ITypeSymbol rightType)
    {
        SyntaxNode current = binary;
        while (current.Parent is ParenthesizedExpressionSyntax
               or BinaryExpressionSyntax { RawKind: (int)SyntaxKind.MultiplyExpression or (int)SyntaxKind.DivideExpression })
        {
            current = current.Parent;
        }

        ITypeSymbol? candidate = current.Parent switch
        {
            AssignmentExpressionSyntax assignment when assignment.Right == current => model.GetTypeInfo(assignment.Left).Type,
            EqualsValueClauseSyntax { Parent: VariableDeclaratorSyntax { Parent: VariableDeclarationSyntax decl } } => model.GetTypeInfo(decl.Type).Type,
            ReturnStatementSyntax => (model.GetEnclosingSymbol(binary.SpanStart) as IMethodSymbol)?.ReturnType,
            _ => model.GetTypeInfo(binary).ConvertedType
        };

        if (candidate is null)
        {
            return null;
        }

        if (SymbolEqualityComparer.Default.Equals(candidate, leftType))
        {
            return leftType;
        }

        if (SymbolEqualityComparer.Default.Equals(candidate, rightType))
        {
            return rightType;
        }

        return null;
    }

    /// <summary>
    /// 改属性 / 方法返回的值类型的字段（CS1612）：机器码是就地写的，这里写成读出副本、改、写回。没有 setter 时只改副本（内联的 getter 返回的是字段本身的情形写不出来）。
    /// </summary>
    private static void ThroughCopy(SyntaxNode node, SemanticModel model, Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes, bool allowLossy)
    {
        if (node.FirstAncestorOrSelf<ExpressionStatementSyntax>() is not { Expression: AssignmentExpressionSyntax { Left: MemberAccessExpressionSyntax { Expression: var holder }, Right: var rhs } } statement
            || nodes.ContainsKey(statement)
            || node is not ExpressionSyntax
            || !holder.Span.Contains(node.Span)
            || model.GetTypeInfo(holder).Type is not { } type)
        {
            return;
        }

        var writable = model.GetSymbolInfo(holder).Symbol is IPropertySymbol { SetMethod: not null };
        // SafeOnly 模式下绝不静默丢弃对只读返回值的写操作，绝不把带副作用/属性 getter 的接收者重复求值两次，
        // 也绝不在右侧含可能修改同结构体其它字段的副作用调用时用旧副本覆盖写回。
        if (!allowLossy && (!writable || !IsSafeDuplicableHolder(holder, model) || MayHaveSideEffects(rhs)))
        {
            return;
        }

        var copyName = AllocateFreshCopyName(statement, model);
        var typeName = SyntaxFactory.ParseTypeName(type.ToMinimalDisplayString(model, holder.SpanStart, TypeFormat));
        nodes[statement] = rewritten =>
        {
            if (rewritten is not ExpressionStatementSyntax
                {
                    Expression: AssignmentExpressionSyntax
                    {
                        Left: MemberAccessExpressionSyntax access
                    } assignment
                } current)
            {
                return rewritten;
            }

            var copy = SyntaxFactory.IdentifierName(copyName);
            var declare = SyntaxFactory.LocalDeclarationStatement(SyntaxFactory.VariableDeclaration(typeName, SyntaxFactory.SingletonSeparatedList(
                SyntaxFactory.VariableDeclarator(copyName).WithInitializer(SyntaxFactory.EqualsValueClause(access.Expression)))));
            var change = current.WithExpression(assignment.WithLeft(access.WithExpression(copy))).WithoutTrivia();
            StatementSyntax[] statements = writable
                ? [declare, change, SyntaxFactory.ExpressionStatement(SyntaxFactory.AssignmentExpression(SyntaxKind.SimpleAssignmentExpression, access.Expression, copy))]
                : [declare, change];
            return SyntaxFactory.Block(statements).NormalizeWhitespace().WithTriviaFrom(current);
        };
    }

    private static bool MayHaveSideEffects(ExpressionSyntax expr) =>
        expr.DescendantNodesAndSelf().Any(n => n is InvocationExpressionSyntax
            or ObjectCreationExpressionSyntax
            or ImplicitObjectCreationExpressionSyntax
            or AssignmentExpressionSyntax
            or AwaitExpressionSyntax
            or PrefixUnaryExpressionSyntax { RawKind: (int)SyntaxKind.PreIncrementExpression or (int)SyntaxKind.PreDecrementExpression }
            or PostfixUnaryExpressionSyntax { RawKind: (int)SyntaxKind.PostIncrementExpression or (int)SyntaxKind.PostDecrementExpression });

    private static string AllocateFreshCopyName(StatementSyntax statement, SemanticModel model)
    {
        var used = new HashSet<string>(StringComparer.Ordinal);
        foreach (var sym in model.LookupSymbols(statement.SpanStart))
        {
            used.Add(sym.Name);
        }

        if (Body(statement) is { } enclosingBody)
        {
            foreach (var n in enclosingBody.DescendantNodes())
            {
                switch (n)
                {
                    case VariableDeclaratorSyntax v:
                        used.Add(v.Identifier.ValueText);
                        break;
                    case SingleVariableDesignationSyntax d:
                        used.Add(d.Identifier.ValueText);
                        break;
                    case ForEachStatementSyntax fe:
                        used.Add(fe.Identifier.ValueText);
                        break;
                    case CatchDeclarationSyntax c when c.Identifier.ValueText is { Length: > 0 } cname:
                        used.Add(cname);
                        break;
                    case ParameterSyntax p:
                        used.Add(p.Identifier.ValueText);
                        break;
                    case LocalFunctionStatementSyntax lf:
                        used.Add(lf.Identifier.ValueText);
                        break;
                }
            }
        }

        if (!used.Contains("copy"))
        {
            return "copy";
        }

        for (var i = 1; ; i++)
        {
            var candidate = $"copy{i}";
            if (!used.Contains(candidate))
            {
                return candidate;
            }
        }
    }

    private static bool IsSafeDuplicableHolder(ExpressionSyntax holder, SemanticModel model)
    {
        // 只要求值链上只有局部/形参/this/字段访问（不含属性 getter、调用、索引器、副作用自增）才允许在读+写回中求值两次。
        if (holder is MemberAccessExpressionSyntax propAccess)
        {
            return IsSimpleSideEffectFreeChain(propAccess.Expression, model);
        }

        return holder is IdentifierNameSyntax && model.GetSymbolInfo(holder).Symbol is IPropertySymbol;
    }

    private static bool IsSimpleSideEffectFreeChain(ExpressionSyntax expr, SemanticModel model) =>
        expr switch
        {
            ThisExpressionSyntax or BaseExpressionSyntax => true,
            IdentifierNameSyntax => model.GetSymbolInfo(expr).Symbol is ILocalSymbol or IParameterSymbol or IFieldSymbol or ITypeSymbol or INamespaceSymbol,
            ParenthesizedExpressionSyntax paren => IsSimpleSideEffectFreeChain(paren.Expression, model),
            MemberAccessExpressionSyntax member =>
                model.GetSymbolInfo(member).Symbol is IFieldSymbol or ITypeSymbol or INamespaceSymbol
                && IsSimpleSideEffectFreeChain(member.Expression, model),
            _ => false
        };

    /// <summary>
    /// out 实参的局部定成了别的类型（帧上这一格后面按转换之后的类型读：<c>out Vector2 p; t.localPosition = p;</c>）：被调方写的是形参的类型，局部就是这个类型，后面的读由隐式转换接上。
    /// </summary>
    private static void Retype(
        ExpressionSyntax argument,
        ITypeSymbol declared,
        SemanticModel model,
        CSharpCompilation compilation,
        Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes,
        bool allowLossy)
    {
        var type = SyntaxFactory.ParseTypeName(declared.ToMinimalDisplayString(model, argument.SpanStart, TypeFormat));
        if (argument is DeclarationExpressionSyntax inline)
        {
            if (allowLossy || LocalUsesCompatible(inline.Designation, declared, model, compilation, excludeNode: argument))
            {
                nodes[inline] = rewritten => ((DeclarationExpressionSyntax)rewritten).WithType(type.WithTriviaFrom(inline.Type));
            }
        }
        else if (model.GetSymbolInfo(argument).Symbol is ILocalSymbol { DeclaringSyntaxReferences: [var reference] } local
            && reference.GetSyntax() is VariableDeclaratorSyntax { Parent: VariableDeclarationSyntax { Variables.Count: 1 } declaration }
            && !nodes.ContainsKey(declaration)
            && (allowLossy || LocalUsesCompatible(local, declared, model, compilation, excludeNode: argument)))
        {
            nodes[declaration] = rewritten => ((VariableDeclarationSyntax)rewritten).WithType(type.WithTriviaFrom(declaration.Type));
        }
    }

    private static bool LocalUsesCompatible(
        SyntaxNode designation,
        ITypeSymbol newType,
        SemanticModel model,
        CSharpCompilation compilation,
        SyntaxNode excludeNode) =>
        model.GetDeclaredSymbol(designation) is ILocalSymbol local
        && LocalUsesCompatible(local, newType, model, compilation, excludeNode);

    private static bool LocalUsesCompatible(
        ILocalSymbol local,
        ITypeSymbol newType,
        SemanticModel model,
        CSharpCompilation compilation,
        SyntaxNode excludeNode)
    {
        if (local.DeclaringSyntaxReferences is not [var declRef])
        {
            return false;
        }

        var declSyntax = declRef.GetSyntax();
        var scope = Body(declSyntax);
        if (scope is null)
        {
            return true;
        }

        foreach (var id in scope.DescendantNodes().OfType<IdentifierNameSyntax>())
        {
            if (id.Identifier.ValueText != local.Name
                || excludeNode.Span.Contains(id.Span)
                || declSyntax.Span.Contains(id.Span)
                || !SymbolEqualityComparer.Default.Equals(model.GetSymbolInfo(id).Symbol, local))
            {
                continue;
            }

            // 若局部在下游还作为被赋值目标（重新赋值），必须保证原赋值右侧仍能隐式转成新类型。
            if (id.Parent is AssignmentExpressionSyntax assign && assign.Left == id)
            {
                var rhsType = model.GetTypeInfo(assign.Right).Type;
                if (rhsType is not null && !compilation.ClassifyConversion(rhsType, newType).IsImplicit)
                {
                    return false;
                }

                continue;
            }

            // 下游读取点期望的目标类型必须能隐式接收新类型（避免悄悄改变重载或制造新的 CS0266/CS1503）。
            // 即使 expected == local.Type（例如 object -> Derived），若该实参位于重载方法/构造器调用点，改写局部类型也可能悄悄切换选中的重载！
            if (id.Parent is ArgumentSyntax { Parent: BaseArgumentListSyntax { Parent: { } callSite } }
                && !SymbolEqualityComparer.Default.Equals(newType, local.Type)
                && model.GetSymbolInfo(callSite).Symbol is IMethodSymbol calledMethod
                && calledMethod.ContainingType is { } ownerType)
            {
                var arity = calledMethod.Parameters.Length;
                var overloads = ownerType.GetMembers(calledMethod.Name)
                    .OfType<IMethodSymbol>()
                    .Count(candidate => candidate.Parameters.Length == arity);
                if (overloads > 1)
                {
                    return false;
                }
            }

            var info = model.GetTypeInfo(id);
            if (info.ConvertedType is { TypeKind: not TypeKind.Error } expected
                && !SymbolEqualityComparer.Default.Equals(expected, local.Type)
                && !compilation.ClassifyConversion(newType, expected).IsImplicit)
            {
                return false;
            }
        }

        return true;
    }

    /// <summary><c>(i switch { 0 =&gt; A, _ =&gt; B })(x);</c> 写成 <c>switch (i) { case 0: A(x); break; … }</c>。</summary>
    private static StatementSyntax SelectedCall(ExpressionStatementSyntax statement)
    {
        if (statement.Expression is not InvocationExpressionSyntax
            {
                Expression: ParenthesizedExpressionSyntax
                {
                    Expression: SwitchExpressionSyntax selection
                }
            } call)
        {
            return statement;
        }

        var sections = selection.Arms.Select(arm =>
        {
            SwitchLabelSyntax label = arm.Pattern is ConstantPatternSyntax constant
                ? SyntaxFactory.CaseSwitchLabel(constant.Expression)
                : SyntaxFactory.DefaultSwitchLabel();
            return SyntaxFactory.SwitchSection(
                SyntaxFactory.SingletonList(label),
                SyntaxFactory.List<StatementSyntax>(
                [
                    SyntaxFactory.ExpressionStatement(call.WithExpression(arm.Expression.WithoutTrivia())),
                    SyntaxFactory.BreakStatement()
                ]));
        });
        return SyntaxFactory.SwitchStatement(selection.GoverningExpression.WithoutTrivia(), SyntaxFactory.List(sections)).NormalizeWhitespace().WithTriviaFrom(statement);
    }

    private static ISymbol? Overridden(ISymbol? symbol) =>
        symbol switch
        {
            IMethodSymbol method => method.OverriddenMethod,
            IPropertySymbol property => property.OverriddenProperty,
            IEventSymbol @event => @event.OverriddenEvent,
            _ => null
        };

    private static MemberDeclarationSyntax WithAccess(MemberDeclarationSyntax member, Accessibility accessibility)
    {
        var kept = member.Modifiers.Where(modifier => !modifier.IsKind(SyntaxKind.PublicKeyword) && !modifier.IsKind(SyntaxKind.ProtectedKeyword) && !modifier.IsKind(SyntaxKind.InternalKeyword) && !modifier.IsKind(SyntaxKind.PrivateKeyword));
        SyntaxKind[] access = accessibility switch
        {
            Accessibility.Public => [SyntaxKind.PublicKeyword],
            Accessibility.Internal => [SyntaxKind.InternalKeyword],
            Accessibility.ProtectedOrInternal => [SyntaxKind.ProtectedKeyword, SyntaxKind.InternalKeyword],
            Accessibility.ProtectedAndInternal => [SyntaxKind.PrivateKeyword, SyntaxKind.ProtectedKeyword],
            _ => [SyntaxKind.ProtectedKeyword]
        };
        var leading = member.GetLeadingTrivia();
        var modifiers = SyntaxFactory.TokenList(access.Select(kind => SyntaxFactory.Token(kind).WithTrailingTrivia(SyntaxFactory.Space)).Concat(kept));
        return member.WithoutLeadingTrivia().WithModifiers(modifiers).WithLeadingTrivia(leading);
    }

    /// <summary>类型上唯一一个成员（字段或属性），它的类型有名字和实参个数都对得上的方法。</summary>
    private static ISymbol? HolderOf(ITypeSymbol type, string method, int arguments, SemanticModel model, int position)
    {
        var holders = new List<ISymbol>();
        for (var current = type; current is not null; current = current.BaseType)
        {
            foreach (var member in current.GetMembers())
            {
                var memberType = member switch
                {
                    IFieldSymbol { IsStatic: false } field => field.Type,
                    IPropertySymbol { IsStatic: false, IsIndexer: false } property => property.Type,
                    _ => null
                };
                if (memberType is INamedTypeSymbol
                    && model.IsAccessible(position, member)
                    && memberType.GetMembers(method).OfType<IMethodSymbol>().Any(candidate => !candidate.IsStatic && candidate.Parameters.Length == arguments))
                {
                    holders.Add(member);
                }
            }
        }

        return holders.Count == 1 ? holders[0] : null;
    }

    /// <summary>类型（及其基类）上按成员类别、形参个数和泛型元数唯一匹配的显式接口实现及其所属接口。</summary>
    private static (INamedTypeSymbol Interface, ISymbol Member)? ExplicitInterface(
        ITypeSymbol type,
        string name,
        bool isInvocation,
        int argCount,
        int typeArgCount)
    {
        var matches = new List<(INamedTypeSymbol Interface, ISymbol Member, bool ExactArity)>();
        var seenInterfaces = new HashSet<INamedTypeSymbol>(SymbolEqualityComparer.Default);
        for (var current = type; current is not null; current = current.BaseType)
        {
            foreach (var member in current.GetMembers())
            {
                var implemented = member switch
                {
                    IMethodSymbol method => method.ExplicitInterfaceImplementations.Cast<ISymbol>(),
                    IPropertySymbol property => property.ExplicitInterfaceImplementations.Cast<ISymbol>(),
                    IEventSymbol @event => @event.ExplicitInterfaceImplementations.Cast<ISymbol>(),
                    _ => []
                };
                foreach (var item in implemented)
                {
                    if (item.Name != name || item.ContainingType is not { } declaring)
                    {
                        continue;
                    }

                    if (isInvocation)
                    {
                        if (item is not IMethodSymbol method
                            || method.TypeParameters.Length != typeArgCount)
                        {
                            continue;
                        }

                        var requiredParams = method.Parameters.Count(p => !p.HasExplicitDefaultValue && !p.IsParams);
                        var hasParams = method.Parameters.Length > 0 && method.Parameters[^1].IsParams;
                        if (argCount < requiredParams || (!hasParams && argCount > method.Parameters.Length))
                        {
                            continue;
                        }

                        if (seenInterfaces.Add(declaring))
                        {
                            matches.Add((declaring, member, method.Parameters.Length == argCount));
                        }
                    }
                    else if (item is IPropertySymbol or IEventSymbol)
                    {
                        if (seenInterfaces.Add(declaring))
                        {
                            matches.Add((declaring, member, true));
                        }
                    }
                }
            }
        }

        if (matches.Count == 1)
        {
            return (matches[0].Interface, matches[0].Member);
        }

        var exact = matches.Where(m => m.ExactArity).ToList();
        return exact.Count == 1 ? (exact[0].Interface, exact[0].Member) : null;
    }

    /// <summary>
    /// 对非 readonly 结构体强转成接口 `((IFoo)s).M()` 会装箱并静默丢弃对结构体的修改，SafeOnly 模式必须拒绝
    /// （除非被调成员本身标记为 readonly 方法，不会修改 this）。
    /// </summary>
    private static bool CanSafelyCastThroughInterface(ITypeSymbol targetType, ISymbol member, bool allowLossy)
    {
        if (allowLossy || !targetType.IsValueType || targetType.IsReadOnly)
        {
            return true;
        }

        return member is IMethodSymbol { IsReadOnly: true };
    }

    private static bool CanCastThroughObject(ITypeSymbol from, ITypeSymbol to, bool allowLossy) =>
        allowLossy || MentionsTypeParameter(from) || MentionsTypeParameter(to);

    private static bool StartsWithDefaultAssignment(BlockSyntax block, string escapedName) =>
        block.Statements.FirstOrDefault() is ExpressionStatementSyntax
        {
            Expression: AssignmentExpressionSyntax
            {
                RawKind: (int)SyntaxKind.SimpleAssignmentExpression,
                Left: IdentifierNameSyntax id,
                Right: LiteralExpressionSyntax { RawKind: (int)SyntaxKind.DefaultLiteralExpression }
            }
        } && id.Identifier.ValueText == escapedName.TrimStart('@');

    private static SyntaxNode? FindInnermostAsyncOwner(SyntaxNode node)
    {
        foreach (var ancestor in node.Ancestors())
        {
            switch (ancestor)
            {
                case AnonymousFunctionExpressionSyntax:
                case LocalFunctionStatementSyntax:
                case MethodDeclarationSyntax:
                    return ancestor;
            }
        }

        return null;
    }

    private static SyntaxNode AddAsyncModifier(SyntaxNode rewritten)
    {
        var asyncToken = SyntaxFactory.Token(SyntaxKind.AsyncKeyword).WithTrailingTrivia(SyntaxFactory.Space);
        static SyntaxTokenList InsertBeforePartial(SyntaxTokenList modifiers, SyntaxToken token)
        {
            if (modifiers.Any(SyntaxKind.AsyncKeyword))
            {
                return modifiers;
            }

            var partialIndex = modifiers.IndexOf(SyntaxKind.PartialKeyword);
            return partialIndex >= 0 ? modifiers.Insert(partialIndex, token) : modifiers.Add(token);
        }

        return rewritten switch
        {
            MethodDeclarationSyntax method => method.WithModifiers(InsertBeforePartial(method.Modifiers, asyncToken)),
            LocalFunctionStatementSyntax local => local.WithModifiers(InsertBeforePartial(local.Modifiers, asyncToken)),
            SimpleLambdaExpressionSyntax simple => simple.AsyncKeyword.IsKind(SyntaxKind.AsyncKeyword)
                ? simple
                : simple.WithAsyncKeyword(asyncToken),
            ParenthesizedLambdaExpressionSyntax paren => paren.AsyncKeyword.IsKind(SyntaxKind.AsyncKeyword)
                ? paren
                : paren.WithAsyncKeyword(asyncToken),
            AnonymousMethodExpressionSyntax anon => anon.AsyncKeyword.IsKind(SyntaxKind.AsyncKeyword)
                ? anon
                : anon.WithAsyncKeyword(asyncToken),
            _ => rewritten
        };
    }

    private static bool IsIndexerAccessor(InvocationExpressionSyntax call, SemanticModel model)
    {
        var symbolInfo = model.GetSymbolInfo(call);
        var method = symbolInfo.Symbol as IMethodSymbol
            ?? symbolInfo.CandidateSymbols.OfType<IMethodSymbol>().FirstOrDefault();
        return method?.AssociatedSymbol is IPropertySymbol { IsIndexer: true };
    }

    private static bool CanRewriteAccessorCall(InvocationExpressionSyntax call, bool isIndexer = false)
    {
        var name = call.Expression switch
        {
            MemberAccessExpressionSyntax { Name: IdentifierNameSyntax id } => id.Identifier.ValueText,
            IdentifierNameSyntax id => id.Identifier.ValueText,
            _ => null
        };
        if (string.IsNullOrEmpty(name))
        {
            return false;
        }

        var argc = call.ArgumentList.Arguments.Count;
        if (name == "get_Item" || (isIndexer && name.StartsWith("get_", StringComparison.Ordinal)))
        {
            return argc >= 1;
        }

        if (name == "set_Item" || (isIndexer && name.StartsWith("set_", StringComparison.Ordinal)))
        {
            return argc >= 2;
        }

        if (name.StartsWith("get_", StringComparison.Ordinal) && name.Length > 4)
        {
            return argc == 0;
        }

        if (name.StartsWith("set_", StringComparison.Ordinal) && name.Length > 4)
        {
            return argc == 1;
        }

        if (name.StartsWith("add_", StringComparison.Ordinal) && name.Length > 4)
        {
            return argc == 1;
        }

        if (name.StartsWith("remove_", StringComparison.Ordinal) && name.Length > 7)
        {
            return argc == 1;
        }

        return false;
    }

    private static SyntaxNode RewriteAccessorCall(InvocationExpressionSyntax call, bool isIndexer = false)
    {
        ExpressionSyntax? receiver;
        string name;
        switch (call.Expression)
        {
            case MemberAccessExpressionSyntax { Expression: var expr, Name: IdentifierNameSyntax id }:
                receiver = expr;
                name = id.Identifier.ValueText;
                break;
            case IdentifierNameSyntax id:
                receiver = null;
                name = id.Identifier.ValueText;
                break;
            default:
                return call;
        }

        var args = call.ArgumentList.Arguments;
        if ((name == "get_Item" || (isIndexer && name.StartsWith("get_", StringComparison.Ordinal))) && args.Count >= 1)
        {
            var target = receiver ?? SyntaxFactory.ThisExpression();
            return SyntaxFactory.ElementAccessExpression(
                target.WithoutTrivia(),
                SyntaxFactory.BracketedArgumentList(args)).WithTriviaFrom(call);
        }

        if ((name == "set_Item" || (isIndexer && name.StartsWith("set_", StringComparison.Ordinal))) && args.Count >= 2)
        {
            var target = receiver ?? SyntaxFactory.ThisExpression();
            var indexArgs = SyntaxFactory.SeparatedList(args.Take(args.Count - 1));
            var rhs = args[^1].Expression.WithoutTrivia();
            return SyntaxFactory.AssignmentExpression(
                SyntaxKind.SimpleAssignmentExpression,
                SyntaxFactory.ElementAccessExpression(target.WithoutTrivia(), SyntaxFactory.BracketedArgumentList(indexArgs)),
                rhs).WithTriviaFrom(call);
        }

        if (name.StartsWith("get_", StringComparison.Ordinal) && args.Count == 0)
        {
            var prop = SyntaxFactory.IdentifierName(CSharpNames.Identifier(name[4..], "Property"));
            return (receiver is not null
                ? (ExpressionSyntax)SyntaxFactory.MemberAccessExpression(SyntaxKind.SimpleMemberAccessExpression, receiver.WithoutTrivia(), prop)
                : prop).WithTriviaFrom(call);
        }

        if (name.StartsWith("set_", StringComparison.Ordinal) && args.Count == 1)
        {
            var prop = SyntaxFactory.IdentifierName(CSharpNames.Identifier(name[4..], "Property"));
            ExpressionSyntax lhs = receiver is not null
                ? SyntaxFactory.MemberAccessExpression(SyntaxKind.SimpleMemberAccessExpression, receiver.WithoutTrivia(), prop)
                : prop;
            return SyntaxFactory.AssignmentExpression(
                SyntaxKind.SimpleAssignmentExpression,
                lhs,
                args[0].Expression.WithoutTrivia()).WithTriviaFrom(call);
        }

        if ((name.StartsWith("add_", StringComparison.Ordinal) || name.StartsWith("remove_", StringComparison.Ordinal)) && args.Count == 1)
        {
            var isAdd = name.StartsWith("add_", StringComparison.Ordinal);
            var evName = CSharpNames.Identifier(isAdd ? name[4..] : name[7..], "Event");
            var ev = SyntaxFactory.IdentifierName(evName);
            ExpressionSyntax lhs = receiver is not null
                ? SyntaxFactory.MemberAccessExpression(SyntaxKind.SimpleMemberAccessExpression, receiver.WithoutTrivia(), ev)
                : ev;
            return SyntaxFactory.AssignmentExpression(
                isAdd ? SyntaxKind.AddAssignmentExpression : SyntaxKind.SubtractAssignmentExpression,
                lhs,
                args[0].Expression.WithoutTrivia()).WithTriviaFrom(call);
        }

        return call;
    }

    private static MemberAccessExpressionSyntax ThroughInterface(ExpressionSyntax receiver, INamedTypeSymbol declaring, SimpleNameSyntax name, SemanticModel model, int position) =>
        SyntaxFactory.MemberAccessExpression(
            SyntaxKind.SimpleMemberAccessExpression,
            SyntaxFactory.ParenthesizedExpression(
                SyntaxFactory.CastExpression(
                    SyntaxFactory.ParseTypeName(declaring.ToMinimalDisplayString(model, position, TypeFormat)),
                    receiver.WithoutTrivia() is var plain && plain is IdentifierNameSyntax or ThisExpressionSyntax or MemberAccessExpressionSyntax or InvocationExpressionSyntax or ElementAccessExpressionSyntax or ParenthesizedExpressionSyntax
                        ? plain
                        : SyntaxFactory.ParenthesizedExpression(plain))),
            name.WithoutTrivia()).WithTriviaFrom(name);

    /// <summary>写一次显式转换：编译器确认转换存在，且不是用户定义的（用户定义的转换会算东西，机器码里要有调用）。</summary>
    private static void Cast(
        ExpressionSyntax value,
        ITypeSymbol? from,
        ITypeSymbol? to,
        SemanticModel model,
        CSharpCompilation compilation,
        Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes,
        bool allowLossy)
    {
        if (from is null or IErrorTypeSymbol
            || to is null or IErrorTypeSymbol
            || SymbolEqualityComparer.Default.Equals(from, to))
        {
            return;
        }

        if (from is INamedTypeSymbol { IsGenericType: true } made
            && to is INamedTypeSymbol { IsGenericType: true } declared
            && SymbolEqualityComparer.Default.Equals(made.OriginalDefinition, declared.OriginalDefinition))
        {
            // 同一个泛型定义的另一个实例：SafeOnly 仅在任一侧含开放类型形参（泛型共享擦除）时重命名构造；
            // 具体实例间替换（如 new List<int>() -> new List<string>()）仅 AllowLossy 启用。
            if (value is ObjectCreationExpressionSyntax
                && (allowLossy || MentionsTypeParameter(made) || MentionsTypeParameter(declared)))
            {
                var closed = SyntaxFactory.ParseTypeName(declared.ToMinimalDisplayString(model, value.SpanStart, TypeFormat));
                nodes[value] = rewritten => rewritten is ObjectCreationExpressionSyntax creation ? creation.WithType(closed.WithTriviaFrom(creation.Type)) : rewritten;
                return;
            }

            // 局部按共享实例定的类型（`List<T> l = ToList(ranges)`），初值说得出它实际是哪个实例；
            // SafeOnly 要求原声明含开放类型形参且下游无不兼容使用，防止破坏后续语句或改变重载。
            if (value.Parent is EqualsValueClauseSyntax { Parent: VariableDeclaratorSyntax { Parent: VariableDeclarationSyntax { Variables.Count: 1 } declaration } declarator }
                && !nodes.ContainsKey(declaration)
                && (allowLossy
                    || (MentionsTypeParameter(declared)
                        && model.GetDeclaredSymbol(declarator) is ILocalSymbol localSym
                        && LocalUsesCompatible(localSym, made, model, compilation, excludeNode: declarator))))
            {
                var actual = SyntaxFactory.ParseTypeName(made.ToMinimalDisplayString(model, value.SpanStart, TypeFormat));
                nodes[declaration] = rewritten => ((VariableDeclarationSyntax)rewritten).WithType(actual.WithTriviaFrom(declaration.Type));
                return;
            }
        }

        var conversion = compilation.ClassifyConversion(from, to);
        // 局部按共享代码里没代换的类型形参定了型（`T[] a = list.ToArray()`，list 是 List<Action<T>>）：初值说的才是它。
        if (!conversion.Exists
            && MentionsTypeParameter(to)
            && !MentionsTypeParameterOnly(from)
            && value.Parent is EqualsValueClauseSyntax { Parent: VariableDeclaratorSyntax { Parent: VariableDeclarationSyntax { Variables.Count: 1 } openDeclaration } openDeclarator }
            && !nodes.ContainsKey(openDeclaration)
            && (allowLossy
                || (model.GetDeclaredSymbol(openDeclarator) is ILocalSymbol openLocal
                    && LocalUsesCompatible(openLocal, from, model, compilation, excludeNode: openDeclarator))))
        {
            var actual = SyntaxFactory.ParseTypeName(from.ToMinimalDisplayString(model, value.SpanStart, TypeFormat));
            nodes[openDeclaration] = rewritten => ((VariableDeclarationSyntax)rewritten).WithType(actual.WithTriviaFrom(openDeclaration.Type));
            return;
        }

        if (!conversion.Exists
            && from.IsReferenceType
            && to.IsReferenceType
            && CanCastThroughObject(from, to, allowLossy))
        {
            // 引用之间写不出直接转换（`object[]` 到 `T[]`）：运行时对象可能就是该类型，经 object 转；具体不相关类仅 AllowLossy。
            var through = SyntaxFactory.ParseTypeName(to.ToMinimalDisplayString(model, value.SpanStart, TypeFormat));
            nodes[value] = rewritten => rewritten is ExpressionSyntax expression
                ? SyntaxFactory.CastExpression(through, SyntaxFactory.CastExpression(SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword)), Receiver(expression))).WithTriviaFrom(expression)
                : rewritten;
            return;
        }

        // 写进去的是布尔 / 枚举，值类型有从 int 来的用户定义隐式转换（会执行任意用户代码，仅 AllowLossy 启用）。
        if (allowLossy
            && !conversion.Exists
            && compilation.GetSpecialType(SpecialType.System_Int32) is var integer
            && compilation.ClassifyConversion(integer, to) is { IsImplicit: true, IsUserDefined: true })
        {
            if (from.SpecialType == SpecialType.System_Boolean)
            {
                nodes[value] = rewritten => rewritten is ExpressionSyntax expression
                    ? SyntaxFactory.ParenthesizedExpression(SyntaxFactory.ConditionalExpression(
                        Receiver(expression),
                        SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(1)),
                        SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(0)))).WithTriviaFrom(expression)
                    : rewritten;
                return;
            }

            if (from.TypeKind == TypeKind.Enum)
            {
                nodes[value] = rewritten => rewritten is ExpressionSyntax expression
                    ? SyntaxFactory.CastExpression(SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.IntKeyword)), Receiver(expression)).WithTriviaFrom(expression)
                    : rewritten;
                return;
            }
        }

        if (!conversion.Exists || conversion.IsUserDefined)
        {
            // 结构体放在标量的位置上：寄存器里是它偏移 0 处的成员（仅 AllowLossy 启用启发式猜字段）。
            if (allowLossy
                && from is { IsValueType: true, TypeKind: TypeKind.Struct }
                && FirstMember(from, to, compilation, model, value.SpanStart) is { } member)
            {
                nodes[value] = rewritten => rewritten is ExpressionSyntax expression
                    ? SyntaxFactory.MemberAccessExpression(SyntaxKind.SimpleMemberAccessExpression, Receiver(expression), SyntaxFactory.IdentifierName(member.Name)).WithTriviaFrom(expression)
                    : rewritten;
            }

            return;
        }

        // SafeOnly 拦截会悄悄改变语义或运行期抛异常的显式强转：
        // 1) 浮点到整数的截断强转（float/double/decimal -> int/long 等，机器码里必然有显式 fcvtzs，裸浮点落在整型位说明上游定型错）；
        // 2) 互不继承的两个具体接口之间的跨接口强转（IFoo -> IBar，编译期 Exists=true 但运行期可能抛 InvalidCastException）。
        if (!allowLossy)
        {
            if (conversion.IsExplicit && conversion.IsNumeric
                && from.SpecialType is SpecialType.System_Single or SpecialType.System_Double or SpecialType.System_Decimal
                && to.SpecialType is not (SpecialType.System_Single or SpecialType.System_Double or SpecialType.System_Decimal))
            {
                return;
            }

            if (conversion.IsExplicit && conversion.IsReference
                && from.TypeKind == TypeKind.Interface
                && to.TypeKind == TypeKind.Interface
                && !from.AllInterfaces.Contains(to, SymbolEqualityComparer.Default)
                && !to.AllInterfaces.Contains(from, SymbolEqualityComparer.Default))
            {
                return;
            }
        }

        var type = SyntaxFactory.ParseTypeName(to.ToMinimalDisplayString(model, value.SpanStart, TypeFormat));
        nodes[value] = rewritten => rewritten is ExpressionSyntax expression ? Written(expression, to, type) : rewritten;
    }

    private static bool MentionsTypeParameter(ITypeSymbol type) =>
        type switch
        {
            ITypeParameterSymbol => true,
            IArrayTypeSymbol array => MentionsTypeParameter(array.ElementType),
            INamedTypeSymbol named => named.TypeArguments.Any(MentionsTypeParameter),
            _ => false
        };

    /// <summary>本身就是一个类型形参（或它的数组）：那不比声明更具体。</summary>
    private static bool MentionsTypeParameterOnly(ITypeSymbol type) =>
        type is ITypeParameterSymbol || type is IArrayTypeSymbol { ElementType: ITypeParameterSymbol };

    /// <summary>值类型第一个实例字段，能隐式转成 <paramref name="to"/>、从这里访问得到。</summary>
    private static IFieldSymbol? FirstMember(ITypeSymbol from, ITypeSymbol to, CSharpCompilation compilation, SemanticModel model, int position) =>
        from.GetMembers().OfType<IFieldSymbol>().FirstOrDefault(field => !field.IsStatic) is { } first
        && compilation.ClassifyConversion(first.Type, to).IsImplicit
        && model.IsAccessible(position, first)
            ? first
            : null;

    private static bool IsIntegral(SpecialType type) =>
        type is SpecialType.System_SByte or SpecialType.System_Byte or SpecialType.System_Int16 or SpecialType.System_UInt16
            or SpecialType.System_Int32 or SpecialType.System_UInt32 or SpecialType.System_Int64 or SpecialType.System_UInt64;

    private static ExpressionSyntax Receiver(ExpressionSyntax expression) =>
        expression is IdentifierNameSyntax or MemberAccessExpressionSyntax or InvocationExpressionSyntax or ElementAccessExpressionSyntax or ParenthesizedExpressionSyntax or ThisExpressionSyntax
            ? expression.WithoutTrivia()
            : SyntaxFactory.ParenthesizedExpression(expression.WithoutTrivia());

    private static ExpressionSyntax Written(ExpressionSyntax expression, ITypeSymbol to, TypeSyntax type)
    {
        // 字符上下文里的整数常量写成字符（`string.Join(44, …)`、`case 104:`）。
        if (to.SpecialType == SpecialType.System_Char
            && expression is LiteralExpressionSyntax { RawKind: (int)SyntaxKind.NumericLiteralExpression, Token.Value: int code }
            && code is >= 0x20 and < 0x7F)
        {
            return SyntaxFactory.LiteralExpression(SyntaxKind.CharacterLiteralExpression, SyntaxFactory.Literal((char)code));
        }

        var operand = expression is IdentifierNameSyntax or LiteralExpressionSyntax or MemberAccessExpressionSyntax or InvocationExpressionSyntax
            or ElementAccessExpressionSyntax or ParenthesizedExpressionSyntax or ThisExpressionSyntax or BaseExpressionSyntax or ObjectCreationExpressionSyntax
            or DefaultExpressionSyntax or TypeOfExpressionSyntax
            ? expression.WithoutTrivia()
            : SyntaxFactory.ParenthesizedExpression(expression.WithoutTrivia());
        ExpressionSyntax cast = SyntaxFactory.CastExpression(type, operand);
        // 常量溢出目标整数范围时（如 `(uint)-1`、`(byte)256`）必须包 `unchecked(...)`，否则编译报 CS0221。
        if (ConstantOverflowsTarget(expression, to))
        {
            cast = SyntaxFactory.CheckedExpression(SyntaxKind.UncheckedExpression, cast);
        }

        return cast.WithTriviaFrom(expression);
    }

    private static bool ConstantOverflowsTarget(ExpressionSyntax expression, ITypeSymbol to)
    {
        var targetType = to.TypeKind == TypeKind.Enum && to is INamedTypeSymbol { EnumUnderlyingType: { } underlying }
            ? underlying.SpecialType
            : to.SpecialType;
        if (!IsIntegral(targetType) && targetType != SpecialType.System_Char)
        {
            return false;
        }

        if (!TryEvaluateIntegralConstant(expression, out var signed, out var unsigned, out var isUnsigned))
        {
            return false;
        }

        return targetType switch
        {
            SpecialType.System_SByte => isUnsigned ? unsigned > (ulong)sbyte.MaxValue : signed is < sbyte.MinValue or > sbyte.MaxValue,
            SpecialType.System_Byte => isUnsigned ? unsigned > byte.MaxValue : signed is < byte.MinValue or > byte.MaxValue,
            SpecialType.System_Int16 => isUnsigned ? unsigned > (ulong)short.MaxValue : signed is < short.MinValue or > short.MaxValue,
            SpecialType.System_UInt16 => isUnsigned ? unsigned > ushort.MaxValue : signed is < ushort.MinValue or > ushort.MaxValue,
            SpecialType.System_Char => isUnsigned ? unsigned > char.MaxValue : signed is < char.MinValue or > char.MaxValue,
            SpecialType.System_Int32 => isUnsigned ? unsigned > int.MaxValue : signed is < int.MinValue or > int.MaxValue,
            SpecialType.System_UInt32 => isUnsigned ? unsigned > uint.MaxValue : signed is < 0 or > uint.MaxValue,
            SpecialType.System_Int64 => isUnsigned && unsigned > long.MaxValue,
            SpecialType.System_UInt64 => !isUnsigned && signed < 0,
            _ => false
        };
    }

    private static bool TryEvaluateIntegralConstant(ExpressionSyntax expr, out long signed, out ulong unsigned, out bool isUnsigned)
    {
        signed = 0;
        unsigned = 0;
        isUnsigned = false;
        while (expr is ParenthesizedExpressionSyntax paren)
        {
            expr = paren.Expression;
        }

        switch (expr)
        {
            case LiteralExpressionSyntax { RawKind: (int)SyntaxKind.NumericLiteralExpression, Token.Value: { } val }:
                switch (val)
                {
                    case sbyte v: signed = v; return true;
                    case byte v: signed = v; return true;
                    case short v: signed = v; return true;
                    case ushort v: signed = v; return true;
                    case int v: signed = v; return true;
                    case uint v: unsigned = v; isUnsigned = true; return true;
                    case long v: signed = v; return true;
                    case ulong v: unsigned = v; isUnsigned = true; return true;
                    default: return false;
                }

            case PrefixUnaryExpressionSyntax { RawKind: (int)SyntaxKind.UnaryMinusExpression, Operand: var inner }:
                if (TryEvaluateIntegralConstant(inner, out var s, out var u, out var isu))
                {
                    if (!isu)
                    {
                        signed = unchecked(-s);
                        return true;
                    }

                    if (u <= (ulong)long.MaxValue + 1UL)
                    {
                        signed = unchecked(-(long)u);
                        return true;
                    }
                }

                return false;

            case PrefixUnaryExpressionSyntax { RawKind: (int)SyntaxKind.BitwiseNotExpression, Operand: var inner }:
                if (TryEvaluateIntegralConstant(inner, out var ns, out var nu, out var nisu))
                {
                    if (nisu)
                    {
                        unsigned = ~nu;
                        isUnsigned = true;
                        return true;
                    }

                    signed = ~ns;
                    return true;
                }

                return false;

            default:
                return false;
        }
    }

    /// <summary>诊断说的那个实参要转成的形参类型：候选方法里第 n 个形参的显示名和诊断文本对得上的那个。</summary>
    private static ITypeSymbol? ParameterType(Diagnostic diagnostic, BaseArgumentListSyntax list, ArgumentSyntax argument, SemanticModel model)
    {
        if (Quoted(diagnostic, 1) is not { } wanted || list.Parent is null)
        {
            return null;
        }

        var position = list.Arguments.IndexOf(argument);
        var info = model.GetSymbolInfo(list.Parent);
        var candidates = info.Symbol is { } single ? [single] : info.CandidateSymbols;
        foreach (var candidate in candidates)
        {
            var parameters = candidate switch
            {
                IMethodSymbol method => method.Parameters,
                IPropertySymbol property => property.Parameters,
                _ => default
            };
            if (!parameters.IsDefault && position < parameters.Length && Display(parameters[position].Type, wanted))
            {
                return parameters[position].Type;
            }
        }

        return null;
    }

    private static bool Display(ITypeSymbol type, string quoted)
    {
        var wanted = quoted;
        if (wanted.StartsWith("ref readonly ", StringComparison.Ordinal))
        {
            wanted = wanted[13..];
        }
        else if (wanted.StartsWith("out ", StringComparison.Ordinal) || wanted.StartsWith("ref ", StringComparison.Ordinal))
        {
            wanted = wanted[4..];
        }
        else if (wanted.StartsWith("in ", StringComparison.Ordinal))
        {
            wanted = wanted[3..];
        }

        return type.ToDisplayString() == wanted
            || type.ToDisplayString(SymbolDisplayFormat.CSharpErrorMessageFormat) == wanted
            || type.ToDisplayString(SymbolDisplayFormat.MinimallyQualifiedFormat) == wanted;
    }

    /// <summary>诊断文本里第 n 个单引号里的东西。</summary>
    private static string? Quoted(Diagnostic diagnostic, int index)
    {
        var message = diagnostic.GetMessage(CultureInfo.InvariantCulture);
        var at = 0;
        for (var seen = 0; ; seen++)
        {
            var start = message.IndexOf('\'', at);
            var end = start < 0 ? -1 : message.IndexOf('\'', start + 1);
            if (end < 0)
            {
                return null;
            }

            if (seen == index)
            {
                return message[(start + 1)..end];
            }

            at = end + 1;
        }
    }

    /// <summary>诊断点所在的方法体：普通方法、属性访问器、局部函数、带块的 lambda。</summary>
    private static BlockSyntax? Body(SyntaxNode node) =>
        node.AncestorsAndSelf().Select(item => item switch
        {
            BaseMethodDeclarationSyntax method => method.Body,
            AccessorDeclarationSyntax accessor => accessor.Body,
            LocalFunctionStatementSyntax function => function.Body,
            AnonymousFunctionExpressionSyntax lambda => lambda.Block,
            _ => null
        }).FirstOrDefault(body => body is not null);

    private static void Prepend(BlockSyntax block, StatementSyntax statement, Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes)
    {
        var earlier = nodes.GetValueOrDefault(block);
        nodes[block] = rewritten =>
        {
            var current = (BlockSyntax)(earlier?.Invoke(rewritten) ?? rewritten);
            return current.WithStatements(current.Statements.Insert(0, statement.WithTriviaFrom(current.Statements.FirstOrDefault() ?? statement)));
        };
    }

    private static void Append(BlockSyntax block, StatementSyntax statement, Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes)
    {
        var earlier = nodes.GetValueOrDefault(block);
        nodes[block] = rewritten =>
        {
            var current = (BlockSyntax)(earlier?.Invoke(rewritten) ?? rewritten);
            return current.WithStatements(current.Statements.Add(statement.WithTriviaFrom(current.Statements.LastOrDefault() ?? statement)));
        };
    }

    private static bool TryRewriteQuaternionFromEulerRad(
        SyntaxNode node,
        SemanticModel model,
        Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes)
    {
        if (node.FirstAncestorOrSelf<InvocationExpressionSyntax>() is not
            {
                Expression: MemberAccessExpressionSyntax
                {
                    Name.Identifier.ValueText: "Internal_FromEulerRad",
                    Expression: var receiver
                },
                ArgumentList.Arguments: [var singleArg]
            } invocation
            || nodes.ContainsKey(invocation))
        {
            return false;
        }

        var receiverType = model.GetTypeInfo(receiver).Type ?? model.GetSymbolInfo(receiver).Symbol as ITypeSymbol;
        if (receiverType is not INamedTypeSymbol
            {
                Name: "Quaternion",
                ContainingNamespace.Name: "UnityEngine"
            } quatType)
        {
            return false;
        }

        var hasEuler3 = quatType.GetMembers("Euler").OfType<IMethodSymbol>()
            .Any(m => m.IsStatic && m.DeclaredAccessibility == Accessibility.Public && m.Parameters.Length == 3);
        var hasEuler1 = quatType.GetMembers("Euler").OfType<IMethodSymbol>()
            .Any(m => m.IsStatic && m.DeclaredAccessibility == Accessibility.Public && m.Parameters.Length == 1);
        if (!hasEuler3 && !hasEuler1)
        {
            return false;
        }

        const string rad2DegExpr = "global::UnityEngine.Mathf.Rad2Deg";
        static string ScaleDeg(ExpressionSyntax expr, string rad2Deg)
        {
            var text = expr.WithoutTrivia().ToFullString().Trim();
            if (text is "0" or "0f" or "0F" or "0.0f" or "0.0F" or "-0f" or "-0.0f")
            {
                return "0f";
            }

            return expr is IdentifierNameSyntax or MemberAccessExpressionSyntax or ParenthesizedExpressionSyntax
                ? $"{text} * {rad2Deg}"
                : $"({text}) * {rad2Deg}";
        }

        var quatText = receiver.WithoutTrivia().ToFullString().Trim();
        string replacement;
        if (hasEuler3
            && singleArg.Expression is ObjectCreationExpressionSyntax
            {
                Initializer: null,
                ArgumentList.Arguments: [var ax, var ay, var az]
            } vecCtor
            && model.GetTypeInfo(vecCtor).Type is { Name: "Vector3", ContainingNamespace.Name: "UnityEngine" })
        {
            replacement = $"{quatText}.Euler({ScaleDeg(ax.Expression, rad2DegExpr)}, {ScaleDeg(ay.Expression, rad2DegExpr)}, {ScaleDeg(az.Expression, rad2DegExpr)})";
        }
        else if (hasEuler1)
        {
            var argText = singleArg.Expression.WithoutTrivia().ToFullString().Trim();
            replacement = $"{quatText}.Euler(({argText}) * {rad2DegExpr})";
        }
        else
        {
            return false;
        }

        var parsed = SyntaxFactory.ParseExpression(replacement);
        nodes[invocation] = rewritten => parsed.WithTriviaFrom(rewritten);
        return true;
    }
}
