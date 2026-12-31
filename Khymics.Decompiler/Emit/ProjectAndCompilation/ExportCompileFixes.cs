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
        ExportCompileFixMode mode = ExportCompileFixMode.SafeOnly,
        string assemblyName = "export")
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
        }, mode, assemblyName);
    }

    /// <summary>导出目录按给定引用编译的全部错误：<c>代号\t相对路径:行\t消息</c>。</summary>
    public static List<string> Errors(string directory, IReadOnlyList<MetadataReference> references, IReadOnlyList<SyntaxTree>? companions = null, string assemblyName = "export")
    {
        ArgumentNullException.ThrowIfNull(directory);
        var options = new CSharpParseOptions(LanguageVersion.Latest);
        var trees = Directory.EnumerateFiles(directory, "*.cs", SearchOption.AllDirectories)
            .AsParallel()
            .Select(file => CSharpSyntaxTree.ParseText(File.ReadAllText(file), options, file))
            .ToList();
        return Errors(trees, directory, references, companions, assemblyName);
    }

    /// <summary>对已解析好的语法树列表执行错误审计，避免同一导出流水线重复读盘解析。</summary>
    public static List<string> Errors(
        IReadOnlyList<SyntaxTree> trees,
        string baseDirectory,
        IReadOnlyList<MetadataReference> references,
        IReadOnlyList<SyntaxTree>? companions = null,
        string assemblyName = "export")
    {
        ArgumentNullException.ThrowIfNull(trees);
        ArgumentNullException.ThrowIfNull(baseDirectory);
        ArgumentNullException.ThrowIfNull(references);
        var allTrees = companions is { Count: > 0 } ? trees.Concat(companions) : trees;
        var compilation = CSharpCompilation.Create(
                assemblyName,
                allTrees,
                references,
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true, concurrentBuild: true));
        return IntrinsicSupportSource.BindTarget(compilation).GetDiagnostics()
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
        ExportCompileFixMode mode = ExportCompileFixMode.SafeOnly,
        string assemblyName = "export")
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
                assemblyName,
                trees,
                references,
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true, concurrentBuild: true));
            compilation = IntrinsicSupportSource.BindTarget(compilation, trees);
            treeIndices.Clear();
            for (var i = 0; i < trees.Count; i++)
            {
                treeIndices[trees[i]] = i;
            }
            var edits = new Dictionary<SyntaxTree, Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>>>();
            var catalog = new Lazy<TypeCatalog>(() => TypeCatalog.Build(compilation));
            foreach (var group in compilation.GetDiagnostics()
                .Where(item => item.Severity == DiagnosticSeverity.Error && item.Location.SourceTree is { } source && !ExportStubReferences.IsCompanion(source))
                .GroupBy(item => item.Location.SourceTree!))
            {
                var model = compilation.GetSemanticModel(group.Key);
                var root = group.Key.GetRoot();
                var nodes = new Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>>();
                var blockEdits = new Dictionary<SyntaxNode, ContainerEditPlan>();
                var prependedOutParams = new HashSet<(BlockSyntax Block, string Name)>();
                var appendedThrowBlocks = new HashSet<BlockSyntax>();
                var reservedCopyNames = new Dictionary<SyntaxNode, HashSet<string>>();
                foreach (var diagnostic in group)
                {
                    var before = nodes.Count + blockEdits.Count;
                    Note(diagnostic, root, model, compilation, catalog, nodes, blockEdits, mode, prependedOutParams, appendedThrowBlocks, reservedCopyNames);
                    if (s_trace && (nodes.Count + blockEdits.Count) > before)
                    {
                        var line = diagnostic.Location.GetLineSpan();
                        Console.Error.WriteLine(
                            $"[compile-fix] {diagnostic.Id}\t{Path.GetFileName(line.Path)}:{line.StartLinePosition.Line + 1}\t{diagnostic.GetMessage(CultureInfo.InvariantCulture)}");
                    }
                }

                foreach (var (container, plan) in blockEdits)
                {
                    if (!nodes.ContainsKey(container))
                    {
                        nodes[container] = rewritten => plan.Apply(rewritten);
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
        Lazy<TypeCatalog> catalog,
        Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes,
        Dictionary<SyntaxNode, ContainerEditPlan> blockEdits,
        ExportCompileFixMode mode,
        HashSet<(BlockSyntax Block, string Name)> prependedOutParams,
        HashSet<BlockSyntax> appendedThrowBlocks,
        Dictionary<SyntaxNode, HashSet<string>> reservedCopyNames)
    {
        var allowLossy = mode == ExportCompileFixMode.AllowLossy;
        var node = root.FindNode(diagnostic.Location.SourceSpan, getInnermostNodeForTie: true);
        switch (diagnostic.Id)
        {
            case "CS0266" or "CS0029" or "CS0031":
                if (ResolveConversionTarget(node, model) is { } value && !nodes.ContainsKey(value))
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
            case "CS1503" or "CS1615":
                if (ResolveArgumentForCs1503(node) is { Expression: var argument, Parent: BaseArgumentListSyntax list } passed
                    && !nodes.ContainsKey(passed)
                    && !nodes.ContainsKey(argument))
                {
                    if (model.GetTypeInfo(argument).Type is IPointerTypeSymbol
                        && list.Parent is InvocationExpressionSyntax call
                        && FixIntrinsicPointerArgument(call, passed, model, nodes))
                    {
                        break;
                    }

                    var declared = ParameterType(diagnostic, list, passed, model);
                    if (declared is null && diagnostic.Id == "CS1615" && passed.RefKindKeyword.IsKind(SyntaxKind.InKeyword))
                    {
                        // 当同时存在按值重载与 `in` 重载时，Roslyn 对实参类型不匹配的 `Callee(in x)` 可能报告 CS1615：
                        // 优先查找同签名候选里的 `in` 形参以保留 `in` 重载；若根本没有 `in` 重载，直接去掉 `in` 关键词。
                        declared = FindInOverloadParameterType(list, passed, model);
                        if (declared is null)
                        {
                            nodes[passed] = rewritten => ((ArgumentSyntax)rewritten).WithRefKindKeyword(default);
                            break;
                        }
                    }

                    if (declared is null)
                    {
                        break;
                    }

                    if (passed.RefKindKeyword.IsKind(SyntaxKind.OutKeyword)
                        || passed.RefKindKeyword.IsKind(SyntaxKind.RefKeyword))
                    {
                        Retype(argument, declared, model, compilation, nodes, blockEdits, allowLossy);
                    }
                    else if (passed.RefKindKeyword.IsKind(SyntaxKind.InKeyword))
                    {
                        if (Retype(argument, declared, model, compilation, nodes, blockEdits, allowLossy))
                        {
                            break;
                        }

                        var fromType = model.GetTypeInfo(argument).Type;
                        if (SymbolEqualityComparer.Default.Equals(fromType, declared))
                        {
                            nodes[passed] = rewritten => ((ArgumentSyntax)rewritten).WithRefKindKeyword(default);
                            break;
                        }

                        if (TryBuildCastExpression(argument, fromType, declared, model, compilation, allowLossy, out var castedExpr))
                        {
                            var competingByValue = HasCompetingByValueOverload(list, passed, declared, model);
                            if (competingByValue
                                && TryGetHoistSite(passed, out var enclosingContainer, out var enclosingStmt))
                            {
                                var scopeKey = (SyntaxNode?)Body(enclosingStmt) ?? enclosingContainer;
                                if (!reservedCopyNames.TryGetValue(scopeKey, out var reserved))
                                {
                                    reservedCopyNames[scopeKey] = reserved = new HashSet<string>(StringComparer.Ordinal);
                                }

                                var tempName = AllocateFreshCopyName(enclosingStmt, model, "inArg", reserved);
                                var declaredTypeSyntax = SyntaxFactory.ParseTypeName(declared.ToMinimalDisplayString(model, argument.SpanStart, TypeFormat));
                                var tempDecl = SyntaxFactory.LocalDeclarationStatement(
                                    SyntaxFactory.VariableDeclaration(declaredTypeSyntax)
                                        .WithVariables(SyntaxFactory.SingletonSeparatedList(
                                            SyntaxFactory.VariableDeclarator(tempName)
                                                .WithInitializer(SyntaxFactory.EqualsValueClause(castedExpr.WithoutTrivia())))))
                                    .NormalizeWhitespace();
                                GetPlan(blockEdits, enclosingContainer).InsertBefore(enclosingContainer, enclosingStmt, tempDecl);
                                nodes[argument] = rewritten => SyntaxFactory.IdentifierName(tempName).WithTriviaFrom(rewritten);
                            }
                            else
                            {
                                // C# 7.2+ 允许按值实参直接传给 `in` 形参（无竞争按值重载或非安全提升点时去掉 `in` 并做转换，绝不写出 `in (T)x` 触发 CS1510）。
                                nodes[passed] = rewritten =>
                                {
                                    var arg = (ArgumentSyntax)rewritten;
                                    var updatedExpr = TryBuildCastExpression(arg.Expression, fromType, declared, model, compilation, allowLossy, out var c)
                                        ? c.WithTriviaFrom(arg.Expression)
                                        : arg.Expression;
                                    return arg.WithRefKindKeyword(default).WithExpression(updatedExpr);
                                };
                            }
                        }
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
                        GetPlan(blockEdits, outBody).Prepend(SyntaxFactory.ParseStatement($"{escaped} = default;"));
                    }
                }

                break;
            case "CS0161":
                if (Body(node) is { } falling && appendedThrowBlocks.Add(falling))
                {
                    GetPlan(blockEdits, falling).Append(SyntaxFactory.ParseStatement("throw null;"));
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
            case "CS0117":
                if (node.FirstAncestorOrSelf<MemberAccessExpressionSyntax>() is { } missingMember
                    && !nodes.ContainsKey(missingMember))
                {
                    if (TryUnshadowWithGlobal(missingMember, model, compilation, nodes))
                    {
                        break;
                    }

                    if (model.GetTypeInfo(missingMember.Expression).Type is { } held117)
                    {
                        var isCall = missingMember.Parent is InvocationExpressionSyntax;
                        var callArgs = missingMember.Parent is InvocationExpressionSyntax inv ? inv.ArgumentList.Arguments.Count : 0;
                        var typeArgs = missingMember.Name is GenericNameSyntax g ? g.TypeArgumentList.Arguments.Count : 0;
                        if (ExplicitInterface(held117, missingMember.Name.Identifier.ValueText, isCall, callArgs, typeArgs) is { } through117
                            && CanSafelyCastThroughInterface(held117, through117.Member, allowLossy))
                        {
                            nodes[missingMember] = rewritten => ThroughInterface(((MemberAccessExpressionSyntax)rewritten).Expression, through117.Interface, ((MemberAccessExpressionSyntax)rewritten).Name, model, missingMember.SpanStart);
                        }
                        else if (allowLossy
                            && missingMember.Parent is InvocationExpressionSyntax { ArgumentList.Arguments.Count: var given }
                            && HolderOf(held117, missingMember.Name.Identifier.ValueText, given, model, missingMember.SpanStart) is { } carrier)
                        {
                            nodes[missingMember] = rewritten =>
                            {
                                var current = (MemberAccessExpressionSyntax)rewritten;
                                return current.WithExpression(SyntaxFactory.MemberAccessExpression(SyntaxKind.SimpleMemberAccessExpression, Receiver(current.Expression), SyntaxFactory.IdentifierName(carrier.Name)));
                            };
                        }
                    }
                }

                break;
            case "CS0122":
                // 访问性放宽属于 ExportAccessWidening；此处仅在符号确实通过可访问接口实现暴露时转发到接口调用，绝不越界改写访问修饰符。
                if (node.FirstAncestorOrSelf<MemberAccessExpressionSyntax>() is { } hiddenMember
                    && !nodes.ContainsKey(hiddenMember)
                    && (model.GetTypeInfo(hiddenMember.Expression).Type ?? model.GetSymbolInfo(hiddenMember.Expression).Symbol as ITypeSymbol) is { } held122)
                {
                    var isCall = hiddenMember.Parent is InvocationExpressionSyntax;
                    var callArgs = hiddenMember.Parent is InvocationExpressionSyntax inv ? inv.ArgumentList.Arguments.Count : 0;
                    var typeArgs = hiddenMember.Name is GenericNameSyntax g ? g.TypeArgumentList.Arguments.Count : 0;
                    if (AccessibleInterfaceForInaccessibleMember(held122, hiddenMember.Name.Identifier.ValueText, isCall, callArgs, typeArgs, model, hiddenMember.SpanStart) is { } ifaceMatch
                        && CanSafelyCastThroughInterface(held122, ifaceMatch.Member, allowLossy))
                    {
                        nodes[hiddenMember] = rewritten => ThroughInterface(((MemberAccessExpressionSyntax)rewritten).Expression, ifaceMatch.Interface, ((MemberAccessExpressionSyntax)rewritten).Name, model, hiddenMember.SpanStart);
                    }
                }
                else if (node.FirstAncestorOrSelf<SimpleNameSyntax>() is { Parent: InvocationExpressionSyntax selfInv } hiddenSelf
                    && !nodes.ContainsKey(hiddenSelf)
                    && model.GetEnclosingSymbol(hiddenSelf.SpanStart)?.ContainingType is { } selfType
                    && AccessibleInterfaceForInaccessibleMember(
                        selfType,
                        hiddenSelf.Identifier.ValueText,
                        isInvocation: true,
                        selfInv.ArgumentList.Arguments.Count,
                        hiddenSelf is GenericNameSyntax gSelf ? gSelf.TypeArgumentList.Arguments.Count : 0,
                        model,
                        hiddenSelf.SpanStart) is { } selfIface
                    && CanSafelyCastThroughInterface(selfType, selfIface.Member, allowLossy))
                {
                    nodes[hiddenSelf] = rewritten => ThroughInterface(SyntaxFactory.ThisExpression(), selfIface.Interface, (SimpleNameSyntax)rewritten, model, hiddenSelf.SpanStart);
                }

                break;
            case "CS0723":
                HandleStaticTypeVariable(node, model, compilation, nodes, blockEdits, allowLossy);
                break;
            case "CS0716":
                HandleStaticTypeCast(node, model, compilation, nodes, allowLossy);
                break;
            case "CS0721":
                HandleStaticTypeParameter(node, model, compilation, nodes, allowLossy);
                break;
            case "CS0234":
                TryUnshadowWithGlobal(node, model, compilation, nodes);
                break;
            case "CS0246":
                if (!TryUnshadowWithGlobal(node, model, compilation, nodes))
                {
                    TryQualifyUniqueAccessibleType(node, model, catalog.Value, nodes);
                }

                break;
            case "CS0305" or "CS0308":
                HandleGenericArityDiagnostic(diagnostic.Id, node, model, compilation, catalog.Value, nodes, allowLossy);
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
            case "CS0037" or "CS0403":
                if (node.FirstAncestorOrSelf<CastExpressionSyntax>() is { Expression.RawKind: (int)SyntaxKind.NullLiteralExpression } zeroCast
                    && model.GetTypeInfo(zeroCast.Type).Type is ITypeParameterSymbol
                    && !nodes.ContainsKey(zeroCast))
                {
                    nodes[zeroCast] = rewritten => SyntaxFactory.DefaultExpression(((CastExpressionSyntax)rewritten).Type)
                        .WithTriviaFrom(rewritten);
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
            case "CS0030" when node is CastExpressionSyntax { Parent: ParenthesizedExpressionSyntax { Parent: MemberAccessExpressionSyntax
                { Name.Identifier.ValueText: "FixedElementField" } firstRead } } packedCast
                && !nodes.ContainsKey(firstRead)
                && model.GetTypeInfo(packedCast.Type).Type is INamedTypeSymbol { TypeKind: TypeKind.Struct } targetBuffer
                && targetBuffer.Name.EndsWith("e__FixedBuffer", StringComparison.Ordinal)
                && targetBuffer.GetMembers("FixedElementField").OfType<IFieldSymbol>().SingleOrDefault() is { IsStatic: false } firstElement
                && SymbolEqualityComparer.Default.Equals(firstElement.Type, model.GetTypeInfo(packedCast.Expression).Type)
                && !compilation.ClassifyConversion(firstElement.Type, targetBuffer).Exists:
                nodes[firstRead] = rewritten => SyntaxFactory.ParenthesizedExpression(
                    ((CastExpressionSyntax)((ParenthesizedExpressionSyntax)((MemberAccessExpressionSyntax)rewritten).Expression).Expression).Expression.WithoutTrivia())
                    .WithTriviaFrom(rewritten);
                break;
            case "CS0030" when node is CastExpressionSyntax { Parent: ParenthesizedExpressionSyntax { Parent: ElementAccessExpressionSyntax access } } arrayCast
                && ReferenceEquals(access.Expression, arrayCast.Parent)
                && access.ArgumentList.Arguments.Count == 1 && !nodes.ContainsKey(arrayCast)
                && model.GetTypeInfo(arrayCast.Type).Type is IArrayTypeSymbol { Rank: 1 } arrayType
                && model.GetTypeInfo(arrayCast.Expression).Type is INamedTypeSymbol { TypeKind: TypeKind.Struct } buffer
                && buffer.Name.EndsWith("e__FixedBuffer", StringComparison.Ordinal)
                && buffer.GetMembers().OfType<IPropertySymbol>().Any(property => property is
                    { IsIndexer: true, GetMethod: not null, SetMethod: not null, Parameters: [{ Type.SpecialType: SpecialType.System_Int32 }] }
                    && model.IsAccessible(arrayCast.SpanStart, property)
                    && SymbolEqualityComparer.Default.Equals(property.Type, arrayType.ElementType)):
                nodes[arrayCast] = rewritten => ((CastExpressionSyntax)rewritten).Expression.WithTriviaFrom(rewritten);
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
                if (node is CastExpressionSyntax { Parent: BinaryExpressionSyntax pointerComparison } pointerCast
                    && pointerComparison.Kind() is SyntaxKind.EqualsExpression or SyntaxKind.NotEqualsExpression
                    && model.GetTypeInfo(pointerCast.Expression).Type is IPointerTypeSymbol
                    && model.GetTypeInfo(pointerCast.Type).Type?.SpecialType == SpecialType.System_Object
                    && (pointerComparison.Left == pointerCast ? pointerComparison.Right : pointerComparison.Left) is CastExpressionSyntax boxedZero
                    && model.GetTypeInfo(boxedZero.Type).Type?.SpecialType == SpecialType.System_Object
                    && model.GetConstantValue(boxedZero.Expression) is { HasValue: true, Value: 0 or 0L or 0U or 0UL })
                {
                    nodes[pointerCast] = rewritten => Receiver(((CastExpressionSyntax)rewritten).Expression).WithTriviaFrom(rewritten);
                    nodes[boxedZero] = rewritten => SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression).WithTriviaFrom(rewritten);
                    break;
                }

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
            case "CS0034" when node is BinaryExpressionSyntax mixed:
                FixMixed64BitArithmetic(mixed, model, nodes);
                break;
            case "CS0216" when node.FirstAncestorOrSelf<OperatorDeclarationSyntax>() is { } op:
                CompleteFieldEquality(op, model, nodes);
                break;
            case "CS0121":
                if (!FixIntegerMinMax(node, model, compilation, nodes) && allowLossy)
                {
                    Ambiguous(node, root, model, compilation, nodes);
                }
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
                    && (node.DescendantNodesAndSelf().OfType<GenericNameSyntax>().FirstOrDefault()
                        ?? node.FirstAncestorOrSelf<GenericNameSyntax>()) is { TypeArgumentList.Arguments.Count: 1 } generic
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

    private static bool FixIntegerMinMax(SyntaxNode node, SemanticModel model,
        CSharpCompilation compilation, Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes)
    {
        if (node.FirstAncestorOrSelf<InvocationExpressionSyntax>() is not { ArgumentList.Arguments: [var x, var y] } call
            || model.GetSymbolInfo(call).CandidateSymbols is not { Length: > 1 } candidates
            || model.GetTypeInfo(call).ConvertedType is not { } destination
            || !IsInteger(destination)
            || compilation.GetTypeByMetadataName("System.Math") is not { } math
            || math.DeclaringSyntaxReferences.Length != 0
            || candidates.OfType<IMethodSymbol>().Count(method =>
                method.Name is "Min" or "Max" && SymbolEqualityComparer.Default.Equals(method.ContainingType, math)
                && method.Parameters.Length == 2 && method.Parameters.All(p => SymbolEqualityComparer.Default.Equals(p.Type, destination))
                && SymbolEqualityComparer.Default.Equals(method.ReturnType, destination)) != 1)
        {
            return false;
        }

        // 两个整数都能无损传入目标宽度，且其中一个本来就是该宽度。只给另一个常量标出类型。
        var literal = SymbolEqualityComparer.Default.Equals(model.GetTypeInfo(x.Expression).Type, destination) ? y.Expression
            : SymbolEqualityComparer.Default.Equals(model.GetTypeInfo(y.Expression).Type, destination) ? x.Expression : null;
        if (literal is null || model.GetTypeInfo(literal).Type is not { } source || !IsInteger(source)
            || !model.GetConstantValue(literal).HasValue || !model.ClassifyConversion(literal, destination).IsImplicit)
        {
            return false;
        }

        var type = SyntaxFactory.ParseTypeName(destination.ToMinimalDisplayString(model, literal.SpanStart, TypeFormat));
        nodes[literal] = rewritten => SyntaxFactory.CastExpression(type, Receiver((ExpressionSyntax)rewritten)).WithTriviaFrom(rewritten);
        return true;
    }

    private static void CompleteFieldEquality(OperatorDeclarationSyntax op, SemanticModel model,
        Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes)
    {
        if (op.Parent is not StructDeclarationSyntax owner
            || op.ParameterList.Parameters is not [var first, var second]
            || op.Body?.Statements is not [ReturnStatementSyntax { Expression: BinaryExpressionSyntax
                { Left: MemberAccessExpressionSyntax a, Right: MemberAccessExpressionSyntax b } comparison }]
            || comparison.Kind() is not (SyntaxKind.EqualsExpression or SyntaxKind.NotEqualsExpression)
            || comparison.OperatorToken.Kind() != op.OperatorToken.Kind()
            || model.GetSymbolInfo(a).Symbol is not IFieldSymbol { IsStatic: false } field
            || !IsInteger(field.Type)
            || !SymbolEqualityComparer.Default.Equals(field, model.GetSymbolInfo(b).Symbol)
            || !SymbolEqualityComparer.Default.Equals(model.GetSymbolInfo(a.Expression).Symbol, model.GetDeclaredSymbol(first))
            || !SymbolEqualityComparer.Default.Equals(model.GetSymbolInfo(b.Expression).Symbol, model.GetDeclaredSymbol(second))
            || nodes.ContainsKey(owner))
        {
            return;
        }

        // IL2CPP 可以裁掉未使用的配对运算符。仅对直接的内建整数字段比较补上其逻辑反面。
        var equal = comparison.IsKind(SyntaxKind.EqualsExpression);
        var token = SyntaxFactory.Token(equal ? SyntaxKind.ExclamationEqualsToken : SyntaxKind.EqualsEqualsToken);
        var opposite = SyntaxFactory.BinaryExpression(equal ? SyntaxKind.NotEqualsExpression : SyntaxKind.EqualsExpression, a, b);
        var partner = SyntaxFactory.OperatorDeclaration(op.ReturnType, token)
            .WithModifiers(op.Modifiers).WithParameterList(op.ParameterList)
            .WithExpressionBody(SyntaxFactory.ArrowExpressionClause(opposite))
            .WithSemicolonToken(SyntaxFactory.Token(SyntaxKind.SemicolonToken))
            .WithoutTrivia().NormalizeWhitespace()
            .WithLeadingTrivia(SyntaxFactory.Whitespace("    ")).WithTrailingTrivia(SyntaxFactory.ElasticCarriageReturnLineFeed);
        nodes[owner] = rewritten => ((StructDeclarationSyntax)rewritten).AddMembers(partner);
    }

    private static bool FixIntrinsicPointerArgument(InvocationExpressionSyntax call, ArgumentSyntax argument,
        SemanticModel model, Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes)
    {
        if (call.Expression is not MemberAccessExpressionSyntax member
            || model.GetSymbolInfo(member.Expression).Symbol is not INamedTypeSymbol { Name: "Il2CppIntrinsics" } type
            || !type.DeclaringSyntaxReferences.Any(declaration =>
                Path.GetFileName(declaration.SyntaxTree.FilePath) == "Il2CppIntrinsics.g.cs"))
        {
            return false;
        }

        // 原生指针已是地址，无法装箱成 object。只在确认为生成的支持类时按原生宽度传入。
        var native = SyntaxFactory.IdentifierName("nint");
        if (member.Name.Identifier.ValueText == "ToPointer" && call.ArgumentList.Arguments.Count == 1)
        {
            nodes[call] = rewritten => SyntaxFactory.CastExpression(native,
                Receiver(((InvocationExpressionSyntax)rewritten).ArgumentList.Arguments[0].Expression)).WithTriviaFrom(rewritten);
            return true;
        }

        if (member.Name.Identifier.ValueText is "Invoke" or "InvokeVoid" or "Binary" or "Unary" or "CallUnknown"
            && call.ArgumentList.Arguments.IndexOf(argument) > 0)
        {
            nodes[argument.Expression] = rewritten =>
                SyntaxFactory.CastExpression(native, Receiver((ExpressionSyntax)rewritten)).WithTriviaFrom(rewritten);
            return true;
        }

        return false;
    }

    private static void FixMixed64BitArithmetic(BinaryExpressionSyntax expression,
        SemanticModel model, Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes)
    {
        // 加减乘与位运算在 unchecked 下只取低 64 位。除法、右移、大小比较则依赖符号，不能按此规则处理。
        static bool SameBits(BinaryExpressionSyntax binary) => binary.Kind() is
            SyntaxKind.AddExpression or SyntaxKind.SubtractExpression or SyntaxKind.MultiplyExpression
            or SyntaxKind.BitwiseAndExpression or SyntaxKind.BitwiseOrExpression or SyntaxKind.ExclusiveOrExpression;

        if (!SameBits(expression)
            || model.Compilation.Options.CheckOverflow
            || expression.Ancestors().Any(node => node.IsKind(SyntaxKind.CheckedExpression) || node.IsKind(SyntaxKind.CheckedStatement))
            || (model.GetTypeInfo(expression.Left).Type?.SpecialType, model.GetTypeInfo(expression.Right).Type?.SpecialType)
                is not ((SpecialType.System_Int64, SpecialType.System_UInt64) or (SpecialType.System_UInt64, SpecialType.System_Int64)))
        {
            return;
        }

        SyntaxNode current = expression;
        while (current.Parent is ParenthesizedExpressionSyntax or BinaryExpressionSyntax)
        {
            if (current.Parent is BinaryExpressionSyntax parent
                && (!SameBits(parent)
                    || model.GetTypeInfo(parent.Left == current ? parent.Right : parent.Left).Type?.SpecialType
                        is not (SpecialType.System_Int64 or SpecialType.System_Int32 or SpecialType.System_UInt32)))
            {
                return;
            }

            current = current.Parent;
        }

        if (current.Parent is not CastExpressionSyntax cast
            || model.GetTypeInfo(cast.Type).Type?.SpecialType is not (SpecialType.System_Int64 or SpecialType.System_UInt64))
        {
            return;
        }

        var unsigned = model.GetTypeInfo(expression.Left).Type?.SpecialType == SpecialType.System_UInt64
            ? expression.Left : expression.Right;
        nodes[unsigned] = rewritten => SyntaxFactory.CastExpression(
            SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.LongKeyword)),
            Receiver((ExpressionSyntax)rewritten)).WithTriviaFrom(rewritten);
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

    private static string AllocateFreshCopyName(
        SyntaxNode contextNode,
        SemanticModel model,
        string baseName = "copy",
        HashSet<string>? reservedNames = null)
    {
        var used = new HashSet<string>(StringComparer.Ordinal);
        if (reservedNames is not null)
        {
            foreach (var r in reservedNames)
            {
                used.Add(r);
            }
        }

        foreach (var sym in model.LookupSymbols(contextNode.SpanStart))
        {
            used.Add(sym.Name);
        }

        if (Body(contextNode) is { } enclosingBody)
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

        if (!used.Contains(baseName))
        {
            reservedNames?.Add(baseName);
            return baseName;
        }

        for (var i = 1; ; i++)
        {
            var candidate = $"{baseName}{i}";
            if (!used.Contains(candidate))
            {
                reservedNames?.Add(candidate);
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
    /// out / ref / in 实参的局部或私有字段改写为被调方声明的类型：支持内联声明、单声明局部、同块多声明局部拆分以及可安全改写的私有字段。
    /// </summary>
    private static bool Retype(
        ExpressionSyntax argument,
        ITypeSymbol declared,
        SemanticModel model,
        CSharpCompilation compilation,
        Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes,
        Dictionary<SyntaxNode, ContainerEditPlan> blockEdits,
        bool allowLossy)
    {
        if (declared is IErrorTypeSymbol
            || declared.SpecialType == SpecialType.System_Void
            || declared.IsStatic
            || declared.TypeKind == TypeKind.Error)
        {
            return false;
        }

        var type = SyntaxFactory.ParseTypeName(declared.ToMinimalDisplayString(model, argument.SpanStart, TypeFormat));
        if (argument is DeclarationExpressionSyntax inline)
        {
            if (!nodes.ContainsKey(inline)
                && (allowLossy || LocalUsesCompatible(inline.Designation, declared, model, compilation, excludeNode: argument)))
            {
                nodes[inline] = rewritten => ((DeclarationExpressionSyntax)rewritten).WithType(type.WithTriviaFrom(inline.Type));
                return true;
            }

            return false;
        }

        var symbol = model.GetSymbolInfo(argument).Symbol;
        if (symbol is ILocalSymbol { DeclaringSyntaxReferences: [var reference] } local
            && reference.GetSyntax() is VariableDeclaratorSyntax { Parent: VariableDeclarationSyntax declaration } declarator)
        {
            if (declarator.Initializer is { Value: var initExpr }
                && !allowLossy
                && !IsInitializerCompatible(initExpr, declared, model, compilation))
            {
                return false;
            }

            if (!allowLossy && !LocalUsesCompatible(local, declared, model, compilation, excludeNode: argument))
            {
                return false;
            }

            if (declaration.Variables.Count == 1)
            {
                if (!nodes.ContainsKey(declaration))
                {
                    nodes[declaration] = rewritten => ((VariableDeclarationSyntax)rewritten).WithType(type.WithTriviaFrom(declaration.Type));
                    return true;
                }

                return false;
            }

            if (declaration.Parent is LocalDeclarationStatementSyntax { Parent: BlockSyntax or SwitchSectionSyntax } localStmt
                && localStmt.Parent is { } container)
            {
                GetPlan(blockEdits, container).SplitVariable(container, localStmt, declarator.Identifier.ValueText, type);
                return true;
            }

            return false;
        }

        if (symbol is IFieldSymbol { DeclaringSyntaxReferences: [var fieldRef] } field
            && !field.IsConst
            && !field.IsReadOnly
            && fieldRef.GetSyntax() is VariableDeclaratorSyntax { Parent: VariableDeclarationSyntax fieldDecl } fieldDeclarator
            && (allowLossy
                || (field.DeclaredAccessibility == Accessibility.Private
                    && !HasLayoutOrSerializeAttribute(field)
                    && FieldUsesCompatible(field, declared, model, compilation, excludeNode: argument))))
        {
            if (fieldDeclarator.Initializer is { Value: var fieldInit }
                && !allowLossy
                && !IsInitializerCompatible(fieldInit, declared, model, compilation))
            {
                return false;
            }

            if (fieldDecl.Variables.Count == 1)
            {
                if (!nodes.ContainsKey(fieldDecl))
                {
                    nodes[fieldDecl] = rewritten => ((VariableDeclarationSyntax)rewritten).WithType(type.WithTriviaFrom(fieldDecl.Type));
                    return true;
                }

                return false;
            }

            if (fieldDecl.Parent is FieldDeclarationSyntax { Parent: TypeDeclarationSyntax ownerType } fieldStmt)
            {
                GetPlan(blockEdits, ownerType).SplitMemberField(ownerType, fieldStmt, fieldDeclarator.Identifier.ValueText, type);
                return true;
            }
        }

        return false;
    }

    private static bool IsInitializerCompatible(
        ExpressionSyntax initExpr,
        ITypeSymbol targetType,
        SemanticModel model,
        CSharpCompilation compilation)
    {
        var initType = UnwrappedStaticCastType(initExpr, model);
        if (initType is null or IErrorTypeSymbol)
        {
            return model.ClassifyConversion(initExpr, targetType).IsImplicit;
        }

        if (initType.SpecialType == SpecialType.System_Void || initType.IsStatic)
        {
            return false;
        }

        return compilation.ClassifyConversion(initType, targetType).IsImplicit;
    }

    private static bool HasLayoutOrSerializeAttribute(IFieldSymbol field)
    {
        foreach (var attr in field.GetAttributes())
        {
            var name = attr.AttributeClass?.Name;
            if (name is "FieldOffset" or "FieldOffsetAttribute"
                or "SerializeField" or "SerializeFieldAttribute"
                or "SerializeReference" or "SerializeReferenceAttribute")
            {
                return true;
            }
        }

        return field.ContainingType is { } owner
            && (owner.IsSerializable
                || owner.GetAttributes().Any(a => a.AttributeClass?.Name is "Serializable" or "SerializableAttribute" or "StructLayout" or "StructLayoutAttribute"));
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

        return SymbolUsesCompatibleInRoots([scope], local, local.Type, newType, model, compilation, excludeNode, declSyntax);
    }

    private static bool FieldUsesCompatible(
        IFieldSymbol field,
        ITypeSymbol newType,
        SemanticModel model,
        CSharpCompilation compilation,
        SyntaxNode excludeNode)
    {
        if (field.DeclaringSyntaxReferences is not [var declRef])
        {
            return false;
        }

        var declSyntax = declRef.GetSyntax();
        var roots = new List<SyntaxNode>();
        foreach (var tree in compilation.SyntaxTrees)
        {
            if (ExportStubReferences.IsCompanion(tree))
            {
                continue;
            }

            roots.Add(tree.GetRoot());
        }

        return SymbolUsesCompatibleInRoots(roots, field, field.Type, newType, model, compilation, excludeNode, declSyntax);
    }

    private static bool SymbolUsesCompatibleInRoots(
        IEnumerable<SyntaxNode> roots,
        ISymbol targetSymbol,
        ITypeSymbol currentType,
        ITypeSymbol newType,
        SemanticModel originModel,
        CSharpCompilation compilation,
        SyntaxNode excludeNode,
        SyntaxNode declSyntax)
    {
        var models = new Dictionary<SyntaxTree, SemanticModel>
        {
            [originModel.SyntaxTree] = originModel
        };

        SemanticModel ModelFor(SyntaxTree tree) =>
            models.TryGetValue(tree, out var existing) ? existing : models[tree] = compilation.GetSemanticModel(tree);

        foreach (var root in roots)
        {
            var treeModel = ModelFor(root.SyntaxTree);
            var sameTree = ReferenceEquals(root.SyntaxTree, excludeNode.SyntaxTree);
            foreach (var id in root.DescendantNodes().OfType<IdentifierNameSyntax>())
            {
                if (id.Identifier.ValueText != targetSymbol.Name
                    || (sameTree && (excludeNode.Span.Contains(id.Span) || declSyntax.Span.Contains(id.Span))))
                {
                    continue;
                }

                // 忽略 `x.Member` 中的右侧 `Member` 或类型限定名，只检查实际引用目标符号的标识符。
                if (id.Parent is MemberAccessExpressionSyntax parentMa && ReferenceEquals(parentMa.Name, id))
                {
                    continue;
                }

                if (!SymbolEqualityComparer.Default.Equals(treeModel.GetSymbolInfo(id).Symbol, targetSymbol))
                {
                    continue;
                }

                if (!SingleUseCompatible(id, currentType, newType, treeModel, compilation))
                {
                    return false;
                }
            }
        }

        return true;
    }

    private static bool SingleUseCompatible(
        IdentifierNameSyntax id,
        ITypeSymbol currentType,
        ITypeSymbol newType,
        SemanticModel model,
        CSharpCompilation compilation)
    {
        SyntaxNode expr = id;
        while (expr.Parent is MemberAccessExpressionSyntax ma && ReferenceEquals(ma.Name, expr))
        {
            expr = ma;
        }

        if (expr.Parent is AssignmentExpressionSyntax assign && assign.Left == expr)
        {
            var rhsType = UnwrappedStaticCastType(assign.Right, model);
            return rhsType is null or IErrorTypeSymbol
                || compilation.ClassifyConversion(rhsType, newType).IsImplicit;
        }

        if (expr.Parent is MemberAccessExpressionSyntax access && access.Expression == expr)
        {
            if (access.Parent is InvocationExpressionSyntax inv)
            {
                var argCount = inv.ArgumentList.Arguments.Count;
                var typeArgCount = access.Name is GenericNameSyntax g ? g.TypeArgumentList.Arguments.Count : 0;
                if (HasAccessibleMethod(newType, access.Name.Identifier.ValueText, argCount, typeArgCount, model, access.SpanStart))
                {
                    return true;
                }
            }
            else if (HasAccessibleNonMethodMember(newType, access.Name.Identifier.ValueText, model, access.SpanStart))
            {
                return true;
            }

            return !currentType.IsStatic && compilation.ClassifyConversion(newType, currentType).IsImplicit;
        }

        if (expr.Parent is ArgumentSyntax { Parent: BaseArgumentListSyntax argList } arg)
        {
            return ArgumentUseCompatible(arg, argList, currentType, newType, model, compilation);
        }

        if (expr.Parent is BinaryExpressionSyntax bin && (bin.Left == expr || bin.Right == expr))
        {
            var otherExpr = bin.Left == expr ? bin.Right : bin.Left;
            var otherType = model.GetTypeInfo(otherExpr).Type;
            if (otherType is not null and not IErrorTypeSymbol)
            {
                var resultType = bin.Kind() switch
                {
                    SyntaxKind.EqualsExpression or SyntaxKind.NotEqualsExpression
                        or SyntaxKind.LessThanExpression or SyntaxKind.LessThanOrEqualExpression
                        or SyntaxKind.GreaterThanExpression or SyntaxKind.GreaterThanOrEqualExpression
                        => compilation.GetSpecialType(SpecialType.System_Boolean),
                    _ when IsIntegral(newType.SpecialType) && IsIntegral(otherType.SpecialType)
                        => WiderNumeric(newType, otherType, compilation),
                    _ => null
                };
                if (resultType is not null)
                {
                    var binInfo = model.GetTypeInfo(bin);
                    return binInfo.ConvertedType is not { TypeKind: not TypeKind.Error, IsStatic: false } binExpected
                        || compilation.ClassifyConversion(resultType, binExpected).IsImplicit;
                }
            }
        }

        var info = model.GetTypeInfo(expr);
        if (info.ConvertedType is { TypeKind: not TypeKind.Error, IsStatic: false } expected
            && !compilation.ClassifyConversion(newType, expected).IsImplicit)
        {
            return false;
        }

        return true;
    }

    private static ITypeSymbol WiderNumeric(ITypeSymbol a, ITypeSymbol b, CSharpCompilation compilation)
    {
        if (a.SpecialType == SpecialType.System_Double || b.SpecialType == SpecialType.System_Double)
        {
            return compilation.GetSpecialType(SpecialType.System_Double);
        }

        if (a.SpecialType == SpecialType.System_Single || b.SpecialType == SpecialType.System_Single)
        {
            return compilation.GetSpecialType(SpecialType.System_Single);
        }

        if (a.SpecialType == SpecialType.System_UInt64 || b.SpecialType == SpecialType.System_UInt64)
        {
            return compilation.GetSpecialType(SpecialType.System_UInt64);
        }

        if (a.SpecialType == SpecialType.System_Int64 || b.SpecialType == SpecialType.System_Int64)
        {
            return compilation.GetSpecialType(SpecialType.System_Int64);
        }

        if (a.SpecialType == SpecialType.System_UInt32 || b.SpecialType == SpecialType.System_UInt32)
        {
            return compilation.GetSpecialType(SpecialType.System_UInt32);
        }

        return compilation.GetSpecialType(SpecialType.System_Int32);
    }

    private static bool ArgumentUseCompatible(
        ArgumentSyntax arg,
        BaseArgumentListSyntax argList,
        ITypeSymbol currentType,
        ITypeSymbol newType,
        SemanticModel model,
        CSharpCompilation compilation)
    {
        var callSite = argList.Parent;
        if (callSite is null)
        {
            return true;
        }

        var symbolInfo = model.GetSymbolInfo(callSite);
        var called = symbolInfo.Symbol;
        if (called is null)
        {
            // 若原符号是 static 类型导致未绑定，检查是否有可接收 newType 的候选方法/索引器。
            if (currentType.IsStatic && !symbolInfo.CandidateSymbols.IsDefaultOrEmpty)
            {
                var pos = argList.Arguments.IndexOf(arg);
                foreach (var candidate in symbolInfo.CandidateSymbols)
                {
                    if (TryResolveParameterForArgument(candidate, arg, pos, argList.Arguments.Count, out var p)
                        && (arg.RefKindKeyword.IsKind(SyntaxKind.None)
                            ? compilation.ClassifyConversion(newType, p.Type).IsImplicit
                            : SymbolEqualityComparer.Default.Equals(newType, p.Type)))
                    {
                        return true;
                    }
                }

                return false;
            }

            return !currentType.IsStatic;
        }

        var argIndex = argList.Arguments.IndexOf(arg);
        if (!TryResolveParameterForArgument(called, arg, argIndex, argList.Arguments.Count, out var chosenParam))
        {
            return false;
        }

        // ref / out / in 形参必须与新类型严格一致（不变量）。
        if (!arg.RefKindKeyword.IsKind(SyntaxKind.None))
        {
            return SymbolEqualityComparer.Default.Equals(newType, chosenParam.Type);
        }

        if (!compilation.ClassifyConversion(newType, chosenParam.Type).IsImplicit)
        {
            return false;
        }

        if (SymbolEqualityComparer.Default.Equals(newType, currentType))
        {
            return true;
        }

        // 遍历全部可访问候选方法/构造器/索引器/扩展方法，确认切换局部类型后不会静默改选重载或造成二义性。
        var candidates = CollectAccessibleCallCandidates(callSite, called, argList, model);
        foreach (var candidate in candidates)
        {
            if (SymbolEqualityComparer.Default.Equals(candidate, called))
            {
                continue;
            }

            if (!TryResolveParameterForArgument(candidate, arg, argIndex, argList.Arguments.Count, out var otherParam))
            {
                continue;
            }

            if (candidate is IMethodSymbol { IsGenericMethod: true } gm && gm.TypeParameters.Any(tp => !IsExplicitTypeArgProvided(callSite, gm)))
            {
                return false;
            }

            if (!otherParam.Type.Equals(chosenParam.Type, SymbolEqualityComparer.Default)
                && compilation.ClassifyConversion(newType, otherParam.Type).IsImplicit
                && !IsStrictlyBetterConversionTarget(newType, chosenParam.Type, otherParam.Type, compilation))
            {
                return false;
            }
        }

        return true;
    }

    private static bool IsExplicitTypeArgProvided(SyntaxNode callSite, IMethodSymbol method) =>
        callSite is InvocationExpressionSyntax inv
        && (inv.Expression is GenericNameSyntax
            || inv.Expression is MemberAccessExpressionSyntax { Name: GenericNameSyntax })
        && method.TypeArguments.Length > 0;

    private static bool IsStrictlyBetterConversionTarget(
        ITypeSymbol source,
        ITypeSymbol preferred,
        ITypeSymbol competing,
        CSharpCompilation compilation)
    {
        var prefExact = SymbolEqualityComparer.Default.Equals(source, preferred);
        var compExact = SymbolEqualityComparer.Default.Equals(source, competing);
        if (prefExact != compExact)
        {
            return prefExact;
        }

        var prefToComp = compilation.ClassifyConversion(preferred, competing).IsImplicit;
        var compToPref = compilation.ClassifyConversion(competing, preferred).IsImplicit;
        return prefToComp && !compToPref;
    }

    private static List<ISymbol> CollectAccessibleCallCandidates(
        SyntaxNode callSite,
        ISymbol called,
        BaseArgumentListSyntax argList,
        SemanticModel model)
    {
        var candidates = new List<ISymbol>();
        var seen = new HashSet<ISymbol>(SymbolEqualityComparer.Default);
        void AddCandidate(ISymbol s)
        {
            if (model.IsAccessible(callSite.SpanStart, s) && seen.Add(s))
            {
                candidates.Add(s);
            }
        }

        if (called is IPropertySymbol { IsIndexer: true } prop)
        {
            for (var cur = prop.ContainingType; cur is not null; cur = cur.BaseType)
            {
                foreach (var p in cur.GetMembers().OfType<IPropertySymbol>().Where(p => p.IsIndexer))
                {
                    AddCandidate(p);
                }
            }

            return candidates;
        }

        if (called is not IMethodSymbol method)
        {
            return candidates;
        }

        if (method.MethodKind == MethodKind.Constructor)
        {
            foreach (var ctor in method.ContainingType.InstanceConstructors)
            {
                AddCandidate(ctor);
            }

            return candidates;
        }

        var isStaticAccess = method.IsStatic && !method.IsExtensionMethod;
        if (callSite is InvocationExpressionSyntax { Expression: MemberAccessExpressionSyntax ma })
        {
            var recvType = model.GetTypeInfo(ma.Expression).Type ?? model.GetSymbolInfo(ma.Expression).Symbol as ITypeSymbol;
            if (recvType is not null)
            {
                for (var cur = recvType; cur is not null; cur = cur.BaseType)
                {
                    foreach (var m in cur.GetMembers(method.Name).OfType<IMethodSymbol>())
                    {
                        if (m.IsStatic == isStaticAccess)
                        {
                            AddCandidate(m);
                        }
                    }
                }
            }

            if (!isStaticAccess)
            {
                foreach (var ext in model.LookupSymbols(callSite.SpanStart, name: method.Name).OfType<IMethodSymbol>())
                {
                    if (ext.IsExtensionMethod)
                    {
                        AddCandidate(ext);
                    }
                }
            }
        }
        else
        {
            for (var cur = method.ContainingType; cur is not null; cur = cur.BaseType)
            {
                foreach (var m in cur.GetMembers(method.Name).OfType<IMethodSymbol>())
                {
                    AddCandidate(m);
                }
            }

            foreach (var sym in model.LookupSymbols(callSite.SpanStart, name: method.Name).OfType<IMethodSymbol>())
            {
                AddCandidate(sym);
            }
        }

        return candidates;
    }

    private static bool TryResolveParameterForArgument(
        ISymbol candidate,
        ArgumentSyntax arg,
        int argIndex,
        int totalArgs,
        out IParameterSymbol parameter)
    {
        var parameters = candidate switch
        {
            IMethodSymbol m => m.Parameters,
            IPropertySymbol p => p.Parameters,
            _ => default
        };
        if (parameters.IsDefault)
        {
            parameter = null!;
            return false;
        }

        var required = parameters.Count(p => !p.HasExplicitDefaultValue && !p.IsParams);
        var hasParams = parameters.Length > 0 && parameters[^1].IsParams;
        if (totalArgs < required || (!hasParams && totalArgs > parameters.Length))
        {
            parameter = null!;
            return false;
        }

        if (arg.NameColon is { Name.Identifier.ValueText: var argName })
        {
            var named = parameters.FirstOrDefault(p => p.Name == argName);
            if (named is not null)
            {
                parameter = named;
                return true;
            }

            parameter = null!;
            return false;
        }

        if (argIndex >= 0 && argIndex < parameters.Length)
        {
            parameter = parameters[argIndex];
            return true;
        }

        if (hasParams && argIndex >= parameters.Length - 1)
        {
            parameter = parameters[^1];
            return true;
        }

        parameter = null!;
        return false;
    }

    private static bool HasAccessibleMethod(
        ITypeSymbol type,
        string name,
        int argCount,
        int typeArgCount,
        SemanticModel model,
        int position)
    {
        for (var cur = type; cur is not null; cur = cur.BaseType)
        {
            foreach (var m in cur.GetMembers(name).OfType<IMethodSymbol>())
            {
                if (!model.IsAccessible(position, m) || m.TypeParameters.Length != typeArgCount)
                {
                    continue;
                }

                var req = m.Parameters.Count(p => !p.HasExplicitDefaultValue && !p.IsParams);
                var hasParams = m.Parameters.Length > 0 && m.Parameters[^1].IsParams;
                if (argCount >= req && (hasParams || argCount <= m.Parameters.Length))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool HasAccessibleNonMethodMember(ITypeSymbol type, string name, SemanticModel model, int position)
    {
        for (var cur = type; cur is not null; cur = cur.BaseType)
        {
            foreach (var m in cur.GetMembers(name))
            {
                if (m is IFieldSymbol or IPropertySymbol or IEventSymbol && model.IsAccessible(position, m))
                {
                    return true;
                }
            }
        }

        return false;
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

    /// <summary>写一次显式转换：编译器确认转换存在（含用户定义的显式运算符）或布尔/整型/枚举安全转换。</summary>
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

        if (TryBuildCastExpression(value, from, to, model, compilation, allowLossy, out _))
        {
            nodes[value] = rewritten => rewritten is ExpressionSyntax expression
                && TryBuildCastExpression(expression, from, to, model, compilation, allowLossy, out var built)
                    ? built.WithTriviaFrom(expression)
                    : rewritten;
        }
    }

    private static bool TryBuildCastExpression(
        ExpressionSyntax value,
        ITypeSymbol? from,
        ITypeSymbol? to,
        SemanticModel model,
        CSharpCompilation compilation,
        bool allowLossy,
        out ExpressionSyntax replacement)
    {
        replacement = null!;
        if (from is null or IErrorTypeSymbol
            || to is null or IErrorTypeSymbol
            || to.IsStatic
            || SymbolEqualityComparer.Default.Equals(from, to))
        {
            return false;
        }

        var conversion = compilation.ClassifyConversion(from, to);

        // bool <-> 整数 / 枚举（SafeOnly 与 AllowLossy 均支持）
        if (!conversion.Exists)
        {
            if (from.SpecialType == SpecialType.System_Boolean && IsIntegralOrEnum(to))
            {
                var targetType = SyntaxFactory.ParseTypeName(to.ToMinimalDisplayString(model, value.SpanStart, TypeFormat));
                replacement = SyntaxFactory.CastExpression(
                    targetType,
                    SyntaxFactory.ParenthesizedExpression(SyntaxFactory.ConditionalExpression(
                        Receiver(value),
                        SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(1)),
                        SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(0)))));
                return true;
            }

            if (to.SpecialType == SpecialType.System_Boolean && IsIntegralOrEnum(from))
            {
                replacement = SyntaxFactory.ParenthesizedExpression(SyntaxFactory.BinaryExpression(
                    SyntaxKind.NotEqualsExpression,
                    Receiver(value),
                    SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(0))));
                return true;
            }
        }

        if (!conversion.Exists
            && from.IsReferenceType
            && to.IsReferenceType
            && CanCastThroughObject(from, to, allowLossy))
        {
            // 引用之间写不出直接转换（`object[]` 到 `T[]`）：运行时对象可能就是该类型，经 object 转；具体不相关类仅 AllowLossy。
            var through = SyntaxFactory.ParseTypeName(to.ToMinimalDisplayString(model, value.SpanStart, TypeFormat));
            replacement = SyntaxFactory.CastExpression(
                through,
                SyntaxFactory.CastExpression(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword)),
                    Receiver(value)));
            return true;
        }

        // 写进去的是布尔 / 枚举，值类型有从 int 来的用户定义隐式转换（会执行任意用户代码，仅 AllowLossy 启用）。
        if (allowLossy
            && !conversion.Exists
            && compilation.GetSpecialType(SpecialType.System_Int32) is var integer
            && compilation.ClassifyConversion(integer, to) is { IsImplicit: true, IsUserDefined: true })
        {
            if (from.SpecialType == SpecialType.System_Boolean)
            {
                replacement = SyntaxFactory.ParenthesizedExpression(SyntaxFactory.ConditionalExpression(
                    Receiver(value),
                    SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(1)),
                    SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(0))));
                return true;
            }

            if (from.TypeKind == TypeKind.Enum)
            {
                replacement = SyntaxFactory.CastExpression(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.IntKeyword)),
                    Receiver(value));
                return true;
            }
        }

        // 编译器明确存在用户定义的显式转换（CS0266："An explicit conversion exists"）：SafeOnly 也允许写出 `(To)expr`。
        if (conversion.Exists && conversion.IsUserDefined)
        {
            if (!conversion.IsExplicit && !allowLossy)
            {
                return false;
            }

            var userTarget = SyntaxFactory.ParseTypeName(to.ToMinimalDisplayString(model, value.SpanStart, TypeFormat));
            replacement = Written(value, to, userTarget);
            return true;
        }

        if (!conversion.Exists)
        {
            // 结构体放在标量的位置上：寄存器里是它偏移 0 处的成员（仅 AllowLossy 启用启发式猜字段）。
            if (allowLossy
                && from is { IsValueType: true, TypeKind: TypeKind.Struct }
                && FirstMember(from, to, compilation, model, value.SpanStart) is { } member)
            {
                replacement = SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    Receiver(value),
                    SyntaxFactory.IdentifierName(member.Name));
                return true;
            }

            if (allowLossy
                && compilation.GetTypeByMetadataName("Il2CppIntrinsics") is not null
                && !from.IsRefLikeType
                && from is not IPointerTypeSymbol)
            {
                var pos = value.SyntaxTree == model.SyntaxTree ? value.SpanStart : 0;
                var coerceTarget = SyntaxFactory.ParseTypeName(to.ToMinimalDisplayString(model, pos, TypeFormat));
                replacement = SyntaxFactory.InvocationExpression(
                    SyntaxFactory.MemberAccessExpression(
                        SyntaxKind.SimpleMemberAccessExpression,
                        SyntaxFactory.IdentifierName("Il2CppIntrinsics"),
                        SyntaxFactory.GenericName(SyntaxFactory.Identifier("Invoke"))
                            .WithTypeArgumentList(SyntaxFactory.TypeArgumentList(SyntaxFactory.SingletonSeparatedList(coerceTarget)))),
                    SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList<ArgumentSyntax>(
                        [
                            SyntaxFactory.Argument(SyntaxFactory.LiteralExpression(SyntaxKind.StringLiteralExpression, SyntaxFactory.Literal("coerce"))),
                            SyntaxFactory.Argument(value.WithoutTrivia())
                        ])));
                return true;
            }

            return false;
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
                return false;
            }

            if (conversion.IsExplicit && conversion.IsReference
                && from.TypeKind == TypeKind.Interface
                && to.TypeKind == TypeKind.Interface
                && !from.AllInterfaces.Contains(to, SymbolEqualityComparer.Default)
                && !to.AllInterfaces.Contains(from, SymbolEqualityComparer.Default))
            {
                return false;
            }
        }

        var type = SyntaxFactory.ParseTypeName(to.ToMinimalDisplayString(model, value.SpanStart, TypeFormat));
        replacement = Written(value, to, type);
        return true;
    }

    private static bool IsIntegralOrEnum(ITypeSymbol type) =>
        type.TypeKind == TypeKind.Enum || IsIntegral(type.SpecialType);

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

    private static ITypeSymbol? FindInOverloadParameterType(BaseArgumentListSyntax list, ArgumentSyntax argument, SemanticModel model)
    {
        if (list.Parent is null)
        {
            return null;
        }

        var position = list.Arguments.IndexOf(argument);
        var info = model.GetSymbolInfo(list.Parent);
        var candidates = info.Symbol is { } single ? [single] : info.CandidateSymbols;
        ITypeSymbol? found = null;
        foreach (var candidate in candidates)
        {
            if (TryResolveParameterForArgument(candidate, argument, position, list.Arguments.Count, out var param)
                && param.RefKind == RefKind.In)
            {
                if (found is null)
                {
                    found = param.Type;
                }
                else if (!SymbolEqualityComparer.Default.Equals(found, param.Type))
                {
                    return null;
                }
            }
        }

        return found;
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
            if (TryResolveParameterForArgument(candidate, argument, position, list.Arguments.Count, out var param)
                && Display(param.Type, wanted))
            {
                return param.Type;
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

    private static ContainerEditPlan GetPlan(Dictionary<SyntaxNode, ContainerEditPlan> plans, SyntaxNode container)
    {
        if (!plans.TryGetValue(container, out var plan))
        {
            plans[container] = plan = new ContainerEditPlan(container);
        }

        return plan;
    }

    private sealed class ContainerEditPlan(SyntaxNode originalContainer)
    {
        private readonly List<StatementSyntax> _prepends = [];
        private readonly List<StatementSyntax> _appends = [];
        private readonly Dictionary<int, List<StatementSyntax>> _insertionsBefore = [];
        private readonly List<(int Index, string VarName, TypeSyntax NewType)> _varSplits = [];
        private readonly List<(int Index, string VarName, TypeSyntax NewType)> _fieldSplits = [];

        public void Prepend(StatementSyntax statement) => _prepends.Add(statement);

        public void Append(StatementSyntax statement) => _appends.Add(statement);

        public void InsertBefore(SyntaxNode container, StatementSyntax target, StatementSyntax statement)
        {
            var statements = container switch
            {
                BlockSyntax b => b.Statements,
                SwitchSectionSyntax s => s.Statements,
                _ => default
            };
            var idx = statements.IndexOf(target);
            if (idx >= 0)
            {
                if (!_insertionsBefore.TryGetValue(idx, out var list))
                {
                    _insertionsBefore[idx] = list = [];
                }

                list.Add(statement);
            }
        }

        public void SplitVariable(SyntaxNode container, LocalDeclarationStatementSyntax target, string varName, TypeSyntax newType)
        {
            var statements = container switch
            {
                BlockSyntax b => b.Statements,
                SwitchSectionSyntax s => s.Statements,
                _ => default
            };
            var idx = statements.IndexOf(target);
            if (idx >= 0)
            {
                _varSplits.Add((idx, varName, newType));
            }
        }

        public void SplitMemberField(TypeDeclarationSyntax ownerType, FieldDeclarationSyntax target, string varName, TypeSyntax newType)
        {
            var idx = ownerType.Members.IndexOf(target);
            if (idx >= 0)
            {
                _fieldSplits.Add((idx, varName, newType));
            }
        }

        public SyntaxNode Apply(SyntaxNode rewritten)
        {
            if (rewritten is BlockSyntax block && originalContainer is BlockSyntax origBlock)
            {
                var buckets = BuildStatementBuckets(block.Statements, origBlock.Statements.Count);
                return block.WithStatements(SyntaxFactory.List(buckets));
            }

            if (rewritten is SwitchSectionSyntax section && originalContainer is SwitchSectionSyntax origSection)
            {
                var buckets = BuildStatementBuckets(section.Statements, origSection.Statements.Count);
                return section.WithStatements(SyntaxFactory.List(buckets));
            }

            if (rewritten is TypeDeclarationSyntax typeDecl && originalContainer is TypeDeclarationSyntax origType)
            {
                var buckets = new List<MemberDeclarationSyntax>[origType.Members.Count];
                for (var i = 0; i < origType.Members.Count; i++)
                {
                    buckets[i] = [typeDecl.Members[i]];
                }

                if (_fieldSplits.Count > 0)
                {
                    var fieldSplitsByIdx = new Dictionary<int, Dictionary<string, TypeSyntax>>();
                    foreach (var (idx, varName, newType) in _fieldSplits)
                    {
                        if (!fieldSplitsByIdx.TryGetValue(idx, out var map))
                        {
                            fieldSplitsByIdx[idx] = map = new Dictionary<string, TypeSyntax>(StringComparer.Ordinal);
                        }

                        map.TryAdd(varName, newType);
                    }

                    foreach (var (idx, splitMap) in fieldSplitsByIdx)
                    {
                        if (buckets[idx] is not [FieldDeclarationSyntax fieldDecl])
                        {
                            continue;
                        }

                        var newMembers = new List<MemberDeclarationSyntax>(fieldDecl.Declaration.Variables.Count);
                        var keptRun = new List<VariableDeclaratorSyntax>();
                        void FlushKeptField()
                        {
                            if (keptRun.Count == 0)
                            {
                                return;
                            }

                            newMembers.Add(fieldDecl.WithDeclaration(
                                fieldDecl.Declaration.WithVariables(SyntaxFactory.SeparatedList(keptRun))));
                            keptRun.Clear();
                        }

                        foreach (var v in fieldDecl.Declaration.Variables)
                        {
                            if (splitMap.TryGetValue(v.Identifier.ValueText, out var newType))
                            {
                                FlushKeptField();
                                newMembers.Add(fieldDecl.WithDeclaration(
                                    SyntaxFactory.VariableDeclaration(newType.WithTriviaFrom(fieldDecl.Declaration.Type))
                                        .WithVariables(SyntaxFactory.SingletonSeparatedList(v))));
                            }
                            else
                            {
                                keptRun.Add(v);
                            }
                        }

                        FlushKeptField();
                        if (newMembers.Count > 0)
                        {
                            buckets[idx] = newMembers;
                        }
                    }
                }

                return typeDecl.WithMembers(SyntaxFactory.List(buckets.SelectMany(b => b)));
            }

            return rewritten;
        }

        private List<StatementSyntax> BuildStatementBuckets(SyntaxList<StatementSyntax> rewrittenStatements, int originalCount)
        {
            var buckets = new List<StatementSyntax>[originalCount];
            for (var i = 0; i < originalCount; i++)
            {
                buckets[i] = [rewrittenStatements[i]];
            }

            if (_varSplits.Count > 0)
            {
                var varSplitsByIdx = new Dictionary<int, Dictionary<string, TypeSyntax>>();
                foreach (var (idx, varName, newType) in _varSplits)
                {
                    if (!varSplitsByIdx.TryGetValue(idx, out var map))
                    {
                        varSplitsByIdx[idx] = map = new Dictionary<string, TypeSyntax>(StringComparer.Ordinal);
                    }

                    map.TryAdd(varName, newType);
                }

                foreach (var (idx, splitMap) in varSplitsByIdx)
                {
                    if (buckets[idx] is not [LocalDeclarationStatementSyntax localDecl])
                    {
                        continue;
                    }

                    var newStatements = new List<StatementSyntax>(localDecl.Declaration.Variables.Count);
                    var keptRun = new List<VariableDeclaratorSyntax>();
                    void FlushKeptLocal()
                    {
                        if (keptRun.Count == 0)
                        {
                            return;
                        }

                        newStatements.Add(localDecl.WithDeclaration(
                            localDecl.Declaration.WithVariables(SyntaxFactory.SeparatedList(keptRun))));
                        keptRun.Clear();
                    }

                    foreach (var v in localDecl.Declaration.Variables)
                    {
                        if (splitMap.TryGetValue(v.Identifier.ValueText, out var newType))
                        {
                            FlushKeptLocal();
                            newStatements.Add(SyntaxFactory.LocalDeclarationStatement(
                                    SyntaxFactory.VariableDeclaration(newType.WithTriviaFrom(localDecl.Declaration.Type))
                                        .WithVariables(SyntaxFactory.SingletonSeparatedList(v)))
                                .WithModifiers(localDecl.Modifiers)
                                .WithTriviaFrom(localDecl));
                        }
                        else
                        {
                            keptRun.Add(v);
                        }
                    }

                    FlushKeptLocal();
                    if (newStatements.Count > 0)
                    {
                        buckets[idx] = newStatements;
                    }
                }
            }

            var result = new List<StatementSyntax>(_prepends.Count + originalCount + _appends.Count);
            foreach (var p in _prepends)
            {
                result.Add(p.WithTriviaFrom(rewrittenStatements.FirstOrDefault() ?? p));
            }

            for (var i = 0; i < originalCount; i++)
            {
                if (_insertionsBefore.TryGetValue(i, out var beforeList))
                {
                    foreach (var ins in beforeList)
                    {
                        result.Add(ins.WithTriviaFrom(rewrittenStatements[i]));
                    }
                }

                result.AddRange(buckets[i]);
            }

            foreach (var a in _appends)
            {
                result.Add(a.WithTriviaFrom(rewrittenStatements.LastOrDefault() ?? a));
            }

            return result;
        }
    }

    private sealed class TypeCatalog
    {
        private readonly Dictionary<(string Name, int Arity), List<INamedTypeSymbol>> _byNameArity = new();
        private readonly Dictionary<string, List<INamedTypeSymbol>> _byName = new(StringComparer.Ordinal);

        public static TypeCatalog Build(CSharpCompilation compilation)
        {
            var catalog = new TypeCatalog();
            var visited = new HashSet<INamedTypeSymbol>(SymbolEqualityComparer.Default);
            void VisitNamespace(INamespaceSymbol ns)
            {
                foreach (var type in ns.GetTypeMembers())
                {
                    VisitType(type);
                }

                foreach (var childNs in ns.GetNamespaceMembers())
                {
                    VisitNamespace(childNs);
                }
            }

            void VisitType(INamedTypeSymbol type)
            {
                if (!visited.Add(type) || type.IsImplicitlyDeclared || type.TypeKind == TypeKind.Error || type.Name.StartsWith('<'))
                {
                    return;
                }

                if (compilation.IsSymbolAccessibleWithin(type, compilation.Assembly))
                {
                    var key = (type.Name, type.Arity);
                    if (!catalog._byNameArity.TryGetValue(key, out var list))
                    {
                        catalog._byNameArity[key] = list = [];
                    }

                    list.Add(type);

                    if (!catalog._byName.TryGetValue(type.Name, out var byNameList))
                    {
                        catalog._byName[type.Name] = byNameList = [];
                    }

                    byNameList.Add(type);
                }

                foreach (var nested in type.GetTypeMembers())
                {
                    VisitType(nested);
                }
            }

            VisitNamespace(compilation.GlobalNamespace);
            return catalog;
        }

        public IReadOnlyList<INamedTypeSymbol> FindByNameArity(string name, int arity) =>
            _byNameArity.TryGetValue((name, arity), out var list) ? list : [];

        public IReadOnlyList<INamedTypeSymbol> FindByName(string name) =>
            _byName.TryGetValue(name, out var list) ? list : [];
    }

    private static ExpressionSyntax? ResolveConversionTarget(SyntaxNode node, SemanticModel model)
    {
        if (node is ArgumentSyntax arg)
        {
            node = arg.Expression;
        }

        while (node is IdentifierNameSyntax id && id.Parent is MemberAccessExpressionSyntax ma && ReferenceEquals(ma.Name, id))
        {
            node = ma;
        }

        if (node is not ExpressionSyntax expr || IsInNonValueTypeContext(expr))
        {
            return null;
        }

        var info = model.GetTypeInfo(expr);
        if (info.ConvertedType is null or IErrorTypeSymbol)
        {
            if (expr.Parent is MemberAccessExpressionSyntax parentMa && ReferenceEquals(parentMa.Name, expr))
            {
                expr = parentMa;
            }
            else if (expr.Parent is ArgumentSyntax parentArg)
            {
                expr = parentArg.Expression;
            }
        }

        return IsInNonValueTypeContext(expr) ? null : expr;
    }

    private static bool IsInNonValueTypeContext(SyntaxNode node)
    {
        for (var cur = node; cur is not null; cur = cur.Parent)
        {
            switch (cur.Parent)
            {
                case VariableDeclarationSyntax v when ReferenceEquals(v.Type, cur):
                case ParameterSyntax p when ReferenceEquals(p.Type, cur):
                case MethodDeclarationSyntax m when ReferenceEquals(m.ReturnType, cur):
                case PropertyDeclarationSyntax prop when ReferenceEquals(prop.Type, cur):
                case IndexerDeclarationSyntax idx when ReferenceEquals(idx.Type, cur):
                case FieldDeclarationSyntax:
                case CastExpressionSyntax cast when ReferenceEquals(cast.Type, cur):
                case ObjectCreationExpressionSyntax obj when ReferenceEquals(obj.Type, cur):
                case DeclarationExpressionSyntax de when ReferenceEquals(de.Type, cur):
                case DeclarationPatternSyntax dp when ReferenceEquals(dp.Type, cur):
                case TypeArgumentListSyntax:
                case SimpleBaseTypeSyntax:
                case TypeConstraintSyntax:
                case AttributeSyntax:
                case UsingDirectiveSyntax:
                case NamespaceDeclarationSyntax:
                case FileScopedNamespaceDeclarationSyntax:
                    return true;
                case QualifiedNameSyntax:
                    continue;
                default:
                    return false;
            }
        }

        return false;
    }

    private static ArgumentSyntax? ResolveArgumentForCs1503(SyntaxNode node)
    {
        if (node is ArgumentSyntax direct)
        {
            return direct;
        }

        if (node.Parent is ArgumentSyntax parentArg)
        {
            return parentArg;
        }

        if (node is SimpleNameSyntax name
            && name.Parent is MemberAccessExpressionSyntax ma
            && ReferenceEquals(ma.Name, name)
            && ma.Parent is ArgumentSyntax outerArg)
        {
            return outerArg;
        }

        return null;
    }

    private static bool HasCompetingByValueOverload(
        BaseArgumentListSyntax list,
        ArgumentSyntax passed,
        ITypeSymbol declared,
        SemanticModel model)
    {
        if (list.Parent is null)
        {
            return false;
        }

        var argIndex = list.Arguments.IndexOf(passed);
        var info = model.GetSymbolInfo(list.Parent);
        var candidates = info.Symbol is { } single ? [single] : info.CandidateSymbols;
        foreach (var candidate in candidates)
        {
            if (TryResolveParameterForArgument(candidate, passed, argIndex, list.Arguments.Count, out var param)
                && param.RefKind == RefKind.None
                && model.Compilation.ClassifyConversion(declared, param.Type).IsImplicit)
            {
                return true;
            }
        }

        return false;
    }

    private static bool TryGetHoistSite(ArgumentSyntax passed, out SyntaxNode container, out StatementSyntax statement)
    {
        container = null!;
        statement = null!;
        for (SyntaxNode? cur = passed.Parent; cur is not null; cur = cur.Parent)
        {
            switch (cur)
            {
                case AnonymousFunctionExpressionSyntax:
                case LocalFunctionStatementSyntax:
                case ConditionalExpressionSyntax:
                case SwitchExpressionSyntax:
                case SwitchExpressionArmSyntax:
                case WhileStatementSyntax:
                case DoStatementSyntax:
                case ForStatementSyntax:
                case ForEachStatementSyntax:
                case ForEachVariableStatementSyntax:
                case IfStatementSyntax:
                case ElseClauseSyntax:
                case SwitchStatementSyntax:
                case SwitchSectionSyntax:
                case UsingStatementSyntax:
                case LockStatementSyntax:
                case CatchClauseSyntax:
                case FixedStatementSyntax:
                case LabeledStatementSyntax:
                    return false;
                case BinaryExpressionSyntax bin when bin.Kind() is SyntaxKind.LogicalAndExpression or SyntaxKind.LogicalOrExpression or SyntaxKind.CoalesceExpression:
                    return false;
                case StatementSyntax stmt when stmt.Parent is BlockSyntax enclosing:
                    container = enclosing;
                    statement = stmt;
                    return true;
                case StatementSyntax stmt when stmt.Parent is SwitchSectionSyntax section:
                    container = section;
                    statement = stmt;
                    return true;
            }
        }

        return false;
    }

    private static (INamedTypeSymbol Interface, ISymbol Member)? AccessibleInterfaceForInaccessibleMember(
        ITypeSymbol type,
        string name,
        bool isInvocation,
        int argCount,
        int typeArgCount,
        SemanticModel model,
        int position)
    {
        var matches = new List<(INamedTypeSymbol Interface, ISymbol Member, bool ExactArity)>();
        foreach (var iface in type.AllInterfaces)
        {
            if (!model.IsAccessible(position, iface))
            {
                continue;
            }

            foreach (var member in iface.GetMembers(name))
            {
                if (isInvocation)
                {
                    if (member is not IMethodSymbol method || method.TypeParameters.Length != typeArgCount)
                    {
                        continue;
                    }

                    var requiredParams = method.Parameters.Count(p => !p.HasExplicitDefaultValue && !p.IsParams);
                    var hasParams = method.Parameters.Length > 0 && method.Parameters[^1].IsParams;
                    if (argCount < requiredParams || (!hasParams && argCount > method.Parameters.Length))
                    {
                        continue;
                    }

                    if (type.FindImplementationForInterfaceMember(method) is not null)
                    {
                        matches.Add((iface, member, method.Parameters.Length == argCount));
                    }
                }
                else if (member is IPropertySymbol or IEventSymbol
                    && type.FindImplementationForInterfaceMember(member) is not null)
                {
                    matches.Add((iface, member, true));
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

    private static bool TryUnshadowWithGlobal(
        SyntaxNode node,
        SemanticModel model,
        CSharpCompilation compilation,
        Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes)
    {
        // 寻找最外层连续 QualifiedNameSyntax 或类型/命名空间上下文的 MemberAccessExpressionSyntax
        SyntaxNode current = node;
        while (current.Parent is QualifiedNameSyntax)
        {
            current = current.Parent;
        }

        if (current == node)
        {
            while (current.Parent is MemberAccessExpressionSyntax ma && (ReferenceEquals(ma.Name, current) || ReferenceEquals(ma.Expression, current)))
            {
                current = ma;
            }
        }

        if (current is not (QualifiedNameSyntax or MemberAccessExpressionSyntax))
        {
            return false;
        }

        var segments = new List<SimpleNameSyntax>();
        var hasAlias = false;
        void Flatten(SyntaxNode n)
        {
            switch (n)
            {
                case QualifiedNameSyntax q:
                    Flatten(q.Left);
                    segments.Add(q.Right);
                    break;
                case MemberAccessExpressionSyntax m:
                    Flatten(m.Expression);
                    segments.Add(m.Name);
                    break;
                case AliasQualifiedNameSyntax:
                    hasAlias = true;
                    break;
                case SimpleNameSyntax s:
                    segments.Add(s);
                    break;
            }
        }

        Flatten(current);
        if (hasAlias || segments.Count < 2)
        {
            return false;
        }

        // 若最左段在全局命名空间可解析为命名空间或类型，且当前作用域绑定到了非全局同名符号（或未解析）：改写成 global::<left>
        var left = segments[0];
        if (nodes.ContainsKey(left))
        {
            return false;
        }

        var fullDotted = string.Join(".", segments.Select(s => s is GenericNameSyntax g ? $"{g.Identifier.ValueText}`{g.TypeArgumentList.Arguments.Count}" : s.Identifier.ValueText));
        if (!GlobalChainExists(compilation.GlobalNamespace, segments, out _))
        {
            // 若尾段是静态成员访问（如 System.String.Empty），检查前缀 [0..^1] 是否在全局存在
            if (segments.Count < 3 || !GlobalChainExists(compilation.GlobalNamespace, segments.Take(segments.Count - 1).ToList(), out _))
            {
                return false;
            }
        }

        var currentSym = model.GetSymbolInfo(left).Symbol;
        if (currentSym is INamespaceSymbol ns && ns.ContainingNamespace?.IsGlobalNamespace == true)
        {
            // 当前左段已经绑定到根全局命名空间（非遮蔽），不需要加 global::
            return false;
        }

        _ = fullDotted;
        nodes[left] = rewritten =>
        {
            var simple = (SimpleNameSyntax)rewritten;
            return SyntaxFactory.AliasQualifiedName(
                    SyntaxFactory.IdentifierName(SyntaxFactory.Token(SyntaxKind.GlobalKeyword)),
                    simple.WithoutTrivia())
                .WithTriviaFrom(simple);
        };
        return true;
    }

    private static bool GlobalChainExists(
        INamespaceSymbol root,
        IReadOnlyList<SimpleNameSyntax> segments,
        out ISymbol? resolved)
    {
        resolved = null;
        INamespaceOrTypeSymbol current = root;
        for (var i = 0; i < segments.Count; i++)
        {
            var seg = segments[i];
            var name = seg.Identifier.ValueText;
            var arity = seg is GenericNameSyntax g ? g.TypeArgumentList.Arguments.Count : 0;

            if (current is INamespaceSymbol ns)
            {
                if (arity == 0)
                {
                    var childNs = ns.GetNamespaceMembers().FirstOrDefault(n => n.Name == name);
                    if (childNs is not null && i < segments.Count - 1)
                    {
                        current = childNs;
                        continue;
                    }

                    if (childNs is not null && i == segments.Count - 1)
                    {
                        resolved = childNs;
                        return true;
                    }
                }

                var childType = ns.GetTypeMembers(name, arity).FirstOrDefault();
                if (childType is null)
                {
                    return false;
                }

                current = childType;
            }
            else if (current is INamedTypeSymbol nt)
            {
                var nested = nt.GetTypeMembers(name, arity).FirstOrDefault();
                if (nested is null)
                {
                    return false;
                }

                current = nested;
            }
        }

        resolved = current;
        return true;
    }

    private static void TryQualifyUniqueAccessibleType(
        SyntaxNode node,
        SemanticModel model,
        TypeCatalog catalog,
        Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes)
    {
        if (node is not SimpleNameSyntax simple
            || nodes.ContainsKey(simple)
            || simple.Parent is QualifiedNameSyntax qn && ReferenceEquals(qn.Right, simple)
            || simple.Parent is AliasQualifiedNameSyntax
            || simple.Parent is MemberAccessExpressionSyntax ma && ReferenceEquals(ma.Name, simple))
        {
            return;
        }

        var name = simple.Identifier.ValueText;
        var arity = simple is GenericNameSyntax gen ? gen.TypeArgumentList.Arguments.Count : 0;
        var isAttribute = simple.Parent is AttributeSyntax attr && ReferenceEquals(attr.Name, simple);
        var enclosingType = model.GetEnclosingSymbol(simple.SpanStart)?.ContainingType;

        bool IsVisibleMatch(INamedTypeSymbol candidate)
        {
            if (!model.IsAccessible(simple.SpanStart, candidate))
            {
                return false;
            }

            if (candidate.ContainingType is not null && !IsInsideOrDerivedFrom(enclosingType, candidate.ContainingType))
            {
                return false;
            }

            return true;
        }

        var matches = catalog.FindByNameArity(name, arity).Where(IsVisibleMatch).ToList();
        if (matches.Count == 0 && isAttribute && arity == 0 && !name.EndsWith("Attribute", StringComparison.Ordinal))
        {
            matches = catalog.FindByNameArity(name + "Attribute", 0).Where(IsVisibleMatch).ToList();
        }

        if (matches.Count != 1)
        {
            return;
        }

        var match = matches[0];
        // 若编译单元存在未解析的命名空间 using（例如单文件导出缺少外部 Unity 引用程序集时的 `using UnityEngine;`），
        // 绝不能把 `Vector2` / `Color` 等裸类型名盲目篡改到宿主 BCL 的无关命名空间（如 System.Numerics / System.Drawing）。
        if (match.ContainingType is null
            && simple.SyntaxTree.GetRoot() is CompilationUnitSyntax unit
            && unit.Usings.Any(u => u.Alias is null
                && u.StaticKeyword == default
                && model.GetSymbolInfo(u.Name).Symbol is not INamespaceSymbol))
        {
            return;
        }

        nodes[simple] = rewritten =>
        {
            var cur = (SimpleNameSyntax)rewritten;
            if (cur is GenericNameSyntax curGen)
            {
                var qualPrefix = FormatTypeWithoutTrailingArgs(match, includeAttributeSuffix: true);
                var parsed = SyntaxFactory.ParseName(qualPrefix);
                if (parsed is QualifiedNameSyntax q && q.Right is IdentifierNameSyntax rightId)
                {
                    return q.WithRight(SyntaxFactory.GenericName(rightId.Identifier, curGen.TypeArgumentList)).WithTriviaFrom(cur);
                }

                if (parsed is AliasQualifiedNameSyntax aq && aq.Name is IdentifierNameSyntax aliasId)
                {
                    return aq.WithName(SyntaxFactory.GenericName(aliasId.Identifier, curGen.TypeArgumentList)).WithTriviaFrom(cur);
                }

                return SyntaxFactory.GenericName(SyntaxFactory.Identifier(qualPrefix), curGen.TypeArgumentList).WithTriviaFrom(cur);
            }

            var display = FormatTypeWithoutTrailingArgs(match, includeAttributeSuffix: !isAttribute);
            return SyntaxFactory.ParseTypeName(display).WithTriviaFrom(cur);
        };
    }

    private static bool IsInsideOrDerivedFrom(INamedTypeSymbol? enclosing, INamedTypeSymbol targetContainer)
    {
        for (var outer = enclosing; outer is not null; outer = outer.ContainingType)
        {
            for (var cur = outer; cur is not null; cur = cur.BaseType)
            {
                if (SymbolEqualityComparer.Default.Equals(cur.OriginalDefinition, targetContainer.OriginalDefinition))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static string FormatTypeWithoutTrailingArgs(INamedTypeSymbol type, bool includeAttributeSuffix)
    {
        var stack = new Stack<string>();
        for (var cur = type.OriginalDefinition; cur is not null; cur = cur.ContainingType?.OriginalDefinition)
        {
            var segName = cur.Name;
            if (!includeAttributeSuffix && ReferenceEquals(cur, type.OriginalDefinition) && segName.EndsWith("Attribute", StringComparison.Ordinal))
            {
                segName = segName[..^"Attribute".Length];
            }

            stack.Push(CSharpNames.Identifier(segName, "T"));
        }

        var ns = type.ContainingNamespace;
        var prefix = ns is null || ns.IsGlobalNamespace
            ? "global::"
            : $"global::{ns.ToDisplayString()}.";
        return prefix + string.Join(".", stack);
    }

    private static void HandleGenericArityDiagnostic(
        string diagnosticId,
        SyntaxNode node,
        SemanticModel model,
        CSharpCompilation compilation,
        TypeCatalog catalog,
        Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes,
        bool allowLossy)
    {
        // 1) 嵌套泛型链参数错配（例如 Outer.Inner<T1, T2> -> Outer<T1>.Inner<T2> 或 Dictionary.Enumerator<K, V> -> Dictionary<K, V>.Enumerator）
        if (TryRedistributeNestedGenericArguments(node, model, compilation, catalog, nodes))
        {
            return;
        }

        // 2) CS0308：非泛型方法或类型误附了类型实参（obj.NonGeneric<int>(x)）
        if (diagnosticId == "CS0308"
            && node.FirstAncestorOrSelf<GenericNameSyntax>() is { } gen
            && !nodes.ContainsKey(gen)
            && ShouldStripSpuriousTypeArguments(gen, model, catalog))
        {
            nodes[gen] = rewritten =>
            {
                var g = (GenericNameSyntax)rewritten;
                return SyntaxFactory.IdentifierName(g.Identifier.WithoutTrivia()).WithTriviaFrom(g);
            };
            return;
        }

        // 3) CS0305：局部声明写成开放泛型名（List x = S();），由兼容初值回填封闭类型
        if (diagnosticId == "CS0305"
            && node.FirstAncestorOrSelf<VariableDeclarationSyntax>() is { Variables: [var declarator], Parent: LocalDeclarationStatementSyntax } varDecl
            && !nodes.ContainsKey(varDecl)
            && declarator.Initializer is { Value: var initExpr }
            && model.GetTypeInfo(initExpr).Type is INamedTypeSymbol { IsGenericType: true } initNamed
            && initNamed.TypeArguments.Length > 0)
        {
            var declaredName = varDecl.Type switch
            {
                SimpleNameSyntax s => s.Identifier.ValueText,
                QualifiedNameSyntax q => q.Right.Identifier.ValueText,
                AliasQualifiedNameSyntax a => a.Name.Identifier.ValueText,
                _ => null
            };
            if (declaredName == initNamed.Name
                && (allowLossy
                    || (model.GetDeclaredSymbol(declarator) is ILocalSymbol localSym
                        && LocalUsesCompatible(localSym, initNamed, model, compilation, excludeNode: declarator))))
            {
                var closed = SyntaxFactory.ParseTypeName(initNamed.ToMinimalDisplayString(model, varDecl.SpanStart, TypeFormat));
                nodes[varDecl] = rewritten =>
                {
                    var vd = (VariableDeclarationSyntax)rewritten;
                    return vd.WithType(closed.WithTriviaFrom(vd.Type));
                };
            }
        }
    }

    private static bool TryRedistributeNestedGenericArguments(
        SyntaxNode node,
        SemanticModel model,
        CSharpCompilation compilation,
        TypeCatalog catalog,
        Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes)
    {
        // 找到包含 node 的最外层 QualifiedNameSyntax 或 MemberAccessExpressionSyntax 链
        SyntaxNode chain = node.FirstAncestorOrSelf<SimpleNameSyntax>() ?? node;
        while (chain.Parent is QualifiedNameSyntax || (chain.Parent is MemberAccessExpressionSyntax ma && (ReferenceEquals(ma.Name, chain) || ReferenceEquals(ma.Expression, chain))))
        {
            chain = chain.Parent;
        }

        if (chain is not (QualifiedNameSyntax or MemberAccessExpressionSyntax) || nodes.ContainsKey(chain))
        {
            return false;
        }

        var segments = new List<SimpleNameSyntax>();
        var isMemberAccess = chain is MemberAccessExpressionSyntax;
        var hasGlobalAlias = false;
        void Flatten(SyntaxNode n)
        {
            switch (n)
            {
                case QualifiedNameSyntax q:
                    Flatten(q.Left);
                    segments.Add(q.Right);
                    break;
                case MemberAccessExpressionSyntax m:
                    Flatten(m.Expression);
                    segments.Add(m.Name);
                    break;
                case AliasQualifiedNameSyntax a:
                    hasGlobalAlias = true;
                    segments.Add(a.Name);
                    break;
                case SimpleNameSyntax s:
                    segments.Add(s);
                    break;
            }
        }

        Flatten(chain);
        if (segments.Count < 2)
        {
            return false;
        }

        var allArgs = new List<TypeSyntax>();
        foreach (var s in segments)
        {
            if (s is GenericNameSyntax g)
            {
                allArgs.AddRange(g.TypeArgumentList.Arguments);
            }
        }

        if (allArgs.Count == 0)
        {
            return false;
        }

        var enclosingType = model.GetEnclosingSymbol(chain.SpanStart)?.ContainingType;
        var matchedChains = new List<(int NsPrefixCount, int[] Arities)>();

        // 尝试切分命名空间前缀 [0..nsCount-1] 与嵌套类型链 [nsCount..segments.Count-1]
        for (var nsCount = 0; nsCount < segments.Count; nsCount++)
        {
            var nsValid = true;
            INamespaceSymbol? currentNs = nsCount == 0 ? null : compilation.GlobalNamespace;
            if (nsCount > 0)
            {
                for (var i = 0; i < nsCount; i++)
                {
                    if (segments[i] is GenericNameSyntax)
                    {
                        nsValid = false;
                        break;
                    }

                    currentNs = currentNs!.GetNamespaceMembers().FirstOrDefault(n => n.Name == segments[i].Identifier.ValueText);
                    if (currentNs is null)
                    {
                        nsValid = false;
                        break;
                    }
                }
            }

            if (!nsValid)
            {
                continue;
            }

            var typeRoots = nsCount == 0
                ? catalog.FindByName(segments[0].Identifier.ValueText)
                    .Where(t => !hasGlobalAlias || t.ContainingNamespace?.IsGlobalNamespace == true)
                    .Where(t => t.ContainingType is null || IsInsideOrDerivedFrom(enclosingType, t.ContainingType))
                    .Where(t => model.IsAccessible(chain.SpanStart, t))
                    .ToList()
                : currentNs!.GetTypeMembers(segments[nsCount].Identifier.ValueText)
                    .Where(t => model.IsAccessible(chain.SpanStart, t))
                    .ToList();

            foreach (var rootType in typeRoots)
            {
                var cur = rootType;
                var arities = new int[segments.Count];
                arities[nsCount] = cur.Arity;
                var totalArity = cur.Arity;
                var ok = true;
                for (var i = nsCount + 1; i < segments.Count; i++)
                {
                    var nestedCandidates = cur.GetTypeMembers(segments[i].Identifier.ValueText)
                        .Where(n => model.IsAccessible(chain.SpanStart, n))
                        .ToList();
                    if (nestedCandidates.Count != 1)
                    {
                        ok = false;
                        break;
                    }

                    cur = nestedCandidates[0];
                    arities[i] = cur.Arity;
                    totalArity += cur.Arity;
                }

                if (ok && totalArity == allArgs.Count)
                {
                    var differs = false;
                    for (var i = 0; i < segments.Count; i++)
                    {
                        var existing = segments[i] is GenericNameSyntax g ? g.TypeArgumentList.Arguments.Count : 0;
                        if (existing != arities[i])
                        {
                            differs = true;
                            break;
                        }
                    }

                    if (differs)
                    {
                        matchedChains.Add((nsCount, arities));
                    }
                }
            }
        }

        if (matchedChains.Count != 1)
        {
            return false;
        }

        var targetArities = matchedChains[0].Arities;
        nodes[chain] = rewritten =>
        {
            var rewrittenSegs = new List<SimpleNameSyntax>();
            var rewrittenArgs = new List<TypeSyntax>();
            var hadAlias = false;
            void CollectRewritten(SyntaxNode n)
            {
                switch (n)
                {
                    case QualifiedNameSyntax q:
                        CollectRewritten(q.Left);
                        rewrittenSegs.Add(q.Right);
                        if (q.Right is GenericNameSyntax gr)
                        {
                            rewrittenArgs.AddRange(gr.TypeArgumentList.Arguments);
                        }

                        break;
                    case MemberAccessExpressionSyntax m:
                        CollectRewritten(m.Expression);
                        rewrittenSegs.Add(m.Name);
                        if (m.Name is GenericNameSyntax gm)
                        {
                            rewrittenArgs.AddRange(gm.TypeArgumentList.Arguments);
                        }

                        break;
                    case AliasQualifiedNameSyntax a:
                        hadAlias = true;
                        rewrittenSegs.Add(a.Name);
                        if (a.Name is GenericNameSyntax ga)
                        {
                            rewrittenArgs.AddRange(ga.TypeArgumentList.Arguments);
                        }

                        break;
                    case SimpleNameSyntax s:
                        rewrittenSegs.Add(s);
                        if (s is GenericNameSyntax gs)
                        {
                            rewrittenArgs.AddRange(gs.TypeArgumentList.Arguments);
                        }

                        break;
                }
            }

            CollectRewritten(rewritten);
            var argOffset = 0;
            SimpleNameSyntax MakeSeg(int i)
            {
                var orig = rewrittenSegs[i];
                var arity = targetArities[i];
                if (arity == 0)
                {
                    return SyntaxFactory.IdentifierName(orig.Identifier.WithoutTrivia());
                }

                var slice = rewrittenArgs.Skip(argOffset).Take(arity).Select(a => a.WithoutTrivia());
                argOffset += arity;
                return SyntaxFactory.GenericName(
                    orig.Identifier.WithoutTrivia(),
                    SyntaxFactory.TypeArgumentList(SyntaxFactory.SeparatedList(slice)));
            }

            if (isMemberAccess)
            {
                ExpressionSyntax exprAcc = hadAlias
                    ? SyntaxFactory.AliasQualifiedName(
                        SyntaxFactory.IdentifierName(SyntaxFactory.Token(SyntaxKind.GlobalKeyword)),
                        MakeSeg(0))
                    : MakeSeg(0);
                for (var i = 1; i < rewrittenSegs.Count; i++)
                {
                    exprAcc = SyntaxFactory.MemberAccessExpression(SyntaxKind.SimpleMemberAccessExpression, exprAcc, MakeSeg(i));
                }

                return exprAcc.WithTriviaFrom(rewritten);
            }
            else
            {
                NameSyntax nameAcc = hadAlias
                    ? SyntaxFactory.AliasQualifiedName(
                        SyntaxFactory.IdentifierName(SyntaxFactory.Token(SyntaxKind.GlobalKeyword)),
                        MakeSeg(0))
                    : MakeSeg(0);
                for (var i = 1; i < rewrittenSegs.Count; i++)
                {
                    nameAcc = SyntaxFactory.QualifiedName(nameAcc, MakeSeg(i));
                }

                return nameAcc.WithTriviaFrom(rewritten);
            }
        };
        return true;
    }

    private static bool ShouldStripSpuriousTypeArguments(
        GenericNameSyntax gen,
        SemanticModel model,
        TypeCatalog catalog)
    {
        var methodName = gen.Identifier.ValueText;
        if (gen.Parent is MemberAccessExpressionSyntax { Expression: var receiver } ma && ReferenceEquals(ma.Name, gen))
        {
            if (ma.Parent is InvocationExpressionSyntax inv)
            {
                var recvType = model.GetTypeInfo(receiver).Type ?? model.GetSymbolInfo(receiver).Symbol as ITypeSymbol;
                if (recvType is null)
                {
                    return false;
                }

                var argc = inv.ArgumentList.Arguments.Count;
                var hasNonGeneric = false;
                var hasGeneric = false;
                for (var cur = recvType; cur is not null; cur = cur.BaseType)
                {
                    foreach (var m in cur.GetMembers(methodName).OfType<IMethodSymbol>())
                    {
                        if (!model.IsAccessible(gen.SpanStart, m))
                        {
                            continue;
                        }

                        var req = m.Parameters.Count(p => !p.HasExplicitDefaultValue && !p.IsParams);
                        var hasParams = m.Parameters.Length > 0 && m.Parameters[^1].IsParams;
                        if (argc >= req && (hasParams || argc <= m.Parameters.Length))
                        {
                            if (m.TypeParameters.Length == 0)
                            {
                                hasNonGeneric = true;
                            }
                            else
                            {
                                hasGeneric = true;
                            }
                        }
                    }
                }

                foreach (var ext in model.LookupSymbols(gen.SpanStart, name: methodName).OfType<IMethodSymbol>().Where(m => m.IsExtensionMethod))
                {
                    var req = ext.Parameters.Count(p => !p.HasExplicitDefaultValue && !p.IsParams);
                    var hasParams = ext.Parameters.Length > 0 && ext.Parameters[^1].IsParams;
                    if (argc >= req && (hasParams || argc <= ext.Parameters.Length))
                    {
                        if (ext.TypeParameters.Length == 0)
                        {
                            hasNonGeneric = true;
                        }
                        else
                        {
                            hasGeneric = true;
                        }
                    }
                }

                return hasNonGeneric && !hasGeneric;
            }
        }
        else if (gen.Parent is InvocationExpressionSyntax inv)
        {
            var argc = inv.ArgumentList.Arguments.Count;
            var hasNonGeneric = false;
            var hasGeneric = false;
            foreach (var m in model.LookupSymbols(gen.SpanStart, name: methodName).OfType<IMethodSymbol>())
            {
                var req = m.Parameters.Count(p => !p.HasExplicitDefaultValue && !p.IsParams);
                var hasParams = m.Parameters.Length > 0 && m.Parameters[^1].IsParams;
                if (argc >= req && (hasParams || argc <= m.Parameters.Length))
                {
                    if (m.TypeParameters.Length == 0)
                    {
                        hasNonGeneric = true;
                    }
                    else
                    {
                        hasGeneric = true;
                    }
                }
            }

            return hasNonGeneric && !hasGeneric;
        }
        else
        {
            var types = catalog.FindByName(methodName).Where(t => model.IsAccessible(gen.SpanStart, t)).ToList();
            if (types.Count > 0 && types.All(t => t.Arity == 0))
            {
                return true;
            }
        }

        return false;
    }

    private static ITypeSymbol? UnwrappedStaticCastType(ExpressionSyntax expr, SemanticModel model)
    {
        while (true)
        {
            if (expr is ParenthesizedExpressionSyntax paren)
            {
                expr = paren.Expression;
                continue;
            }

            if (expr is CastExpressionSyntax cast && model.GetTypeInfo(cast.Type).Type is { IsStatic: true })
            {
                expr = cast.Expression;
                continue;
            }

            return model.GetTypeInfo(expr).Type;
        }
    }

    private static void HandleStaticTypeVariable(
        SyntaxNode node,
        SemanticModel model,
        CSharpCompilation compilation,
        Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes,
        Dictionary<SyntaxNode, ContainerEditPlan> blockEdits,
        bool allowLossy)
    {
        var objType = compilation.GetSpecialType(SpecialType.System_Object);
        var objSyntax = SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword));

        if (node.FirstAncestorOrSelf<DeclarationExpressionSyntax>() is { Type: var declExprType, Designation: SingleVariableDesignationSyntax desig } declExpr
            && !nodes.ContainsKey(declExpr)
            && model.GetTypeInfo(declExprType).Type is { IsStatic: true }
            && (allowLossy || LocalUsesCompatible(desig, objType, model, compilation, excludeNode: declExpr)))
        {
            nodes[declExpr] = rewritten => ((DeclarationExpressionSyntax)rewritten).WithType(objSyntax.WithTriviaFrom(declExpr.Type));
            return;
        }

        if (node.FirstAncestorOrSelf<VariableDeclarationSyntax>() is not { } declaration
            || model.GetTypeInfo(declaration.Type).Type is not { IsStatic: true })
        {
            return;
        }

        if (declaration.Parent is LocalDeclarationStatementSyntax localStmt)
        {
            ITypeSymbol? ChooseLocalTarget(VariableDeclaratorSyntax v, ILocalSymbol local)
            {
                if (v.Initializer is { Value: var initExpr })
                {
                    var initType = UnwrappedStaticCastType(initExpr, model);
                    if (initType is not null and not IErrorTypeSymbol
                        && initType.SpecialType != SpecialType.System_Void
                        && !initType.IsStatic
                        && (allowLossy || LocalUsesCompatible(local, initType, model, compilation, excludeNode: v)))
                    {
                        return initType;
                    }
                }

                return allowLossy || LocalUsesCompatible(local, objType, model, compilation, excludeNode: v)
                    ? objType
                    : null;
            }

            if (declaration.Variables is [var singleVar]
                && !nodes.ContainsKey(declaration)
                && model.GetDeclaredSymbol(singleVar) is ILocalSymbol singleLocal
                && ChooseLocalTarget(singleVar, singleLocal) is { } chosen)
            {
                var chosenSyntax = SyntaxFactory.ParseTypeName(chosen.ToMinimalDisplayString(model, declaration.SpanStart, TypeFormat));
                nodes[declaration] = rewritten => ((VariableDeclarationSyntax)rewritten).WithType(chosenSyntax.WithTriviaFrom(declaration.Type));
                return;
            }

            if (declaration.Variables.Count > 1 && localStmt.Parent is BlockSyntax or SwitchSectionSyntax)
            {
                var container = localStmt.Parent;
                var targets = new List<(VariableDeclaratorSyntax Var, ITypeSymbol Type)>();
                foreach (var v in declaration.Variables)
                {
                    if (model.GetDeclaredSymbol(v) is ILocalSymbol l && ChooseLocalTarget(v, l) is { } t)
                    {
                        targets.Add((v, t));
                    }
                }

                if (targets.Count == declaration.Variables.Count
                    && targets.Select(x => x.Type).Distinct(SymbolEqualityComparer.Default).Count() == 1
                    && !nodes.ContainsKey(declaration))
                {
                    var uniformSyntax = SyntaxFactory.ParseTypeName(targets[0].Type.ToMinimalDisplayString(model, declaration.SpanStart, TypeFormat));
                    nodes[declaration] = rewritten => ((VariableDeclarationSyntax)rewritten).WithType(uniformSyntax.WithTriviaFrom(declaration.Type));
                    return;
                }

                foreach (var (v, t) in targets)
                {
                    var splitSyntax = SyntaxFactory.ParseTypeName(t.ToMinimalDisplayString(model, declaration.SpanStart, TypeFormat));
                    GetPlan(blockEdits, container).SplitVariable(container, localStmt, v.Identifier.ValueText, splitSyntax);
                }
            }
        }
        else if (declaration.Parent is FieldDeclarationSyntax fieldStmt)
        {
            ITypeSymbol? ChooseFieldTarget(VariableDeclaratorSyntax v, IFieldSymbol field)
            {
                if (field.IsConst || field.IsReadOnly)
                {
                    return null;
                }

                if (!allowLossy && (field.DeclaredAccessibility != Accessibility.Private || HasLayoutOrSerializeAttribute(field)))
                {
                    return null;
                }

                if (v.Initializer is { Value: var initExpr })
                {
                    var initType = UnwrappedStaticCastType(initExpr, model);
                    if (initType is not null and not IErrorTypeSymbol
                        && initType.SpecialType != SpecialType.System_Void
                        && !initType.IsStatic
                        && (allowLossy || FieldUsesCompatible(field, initType, model, compilation, excludeNode: v)))
                    {
                        return initType;
                    }
                }

                return allowLossy || FieldUsesCompatible(field, objType, model, compilation, excludeNode: v)
                    ? objType
                    : null;
            }

            if (declaration.Variables is [var singleFieldVar]
                && !nodes.ContainsKey(declaration)
                && model.GetDeclaredSymbol(singleFieldVar) is IFieldSymbol singleField
                && ChooseFieldTarget(singleFieldVar, singleField) is { } chosenFieldType)
            {
                var chosenSyntax = SyntaxFactory.ParseTypeName(chosenFieldType.ToMinimalDisplayString(model, declaration.SpanStart, TypeFormat));
                nodes[declaration] = rewritten => ((VariableDeclarationSyntax)rewritten).WithType(chosenSyntax.WithTriviaFrom(declaration.Type));
            }
            else if (declaration.Variables.Count > 1 && fieldStmt.Parent is TypeDeclarationSyntax ownerType)
            {
                foreach (var v in declaration.Variables)
                {
                    if (model.GetDeclaredSymbol(v) is IFieldSymbol f && ChooseFieldTarget(v, f) is { } ft)
                    {
                        var splitSyntax = SyntaxFactory.ParseTypeName(ft.ToMinimalDisplayString(model, declaration.SpanStart, TypeFormat));
                        GetPlan(blockEdits, ownerType).SplitMemberField(ownerType, fieldStmt, v.Identifier.ValueText, splitSyntax);
                    }
                }
            }
        }
    }

    private static void HandleStaticTypeCast(
        SyntaxNode node,
        SemanticModel model,
        CSharpCompilation compilation,
        Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes,
        bool allowLossy)
    {
        if (node.FirstAncestorOrSelf<CastExpressionSyntax>() is not { Type: var targetType, Expression: var inner } cast
            || nodes.ContainsKey(cast)
            || model.GetTypeInfo(targetType).Type is not { IsStatic: true })
        {
            return;
        }

        var innerType = model.GetTypeInfo(inner).Type;
        var inStaticVarInit = cast.Parent is EqualsValueClauseSyntax { Parent: VariableDeclaratorSyntax { Parent: VariableDeclarationSyntax vdecl } }
            && model.GetTypeInfo(vdecl.Type).Type is { IsStatic: true };
        if (allowLossy || cast.Parent is ExpressionStatementSyntax || inStaticVarInit)
        {
            nodes[cast] = rewritten => Receiver(((CastExpressionSyntax)rewritten).Expression).WithTriviaFrom(rewritten);
            return;
        }

        var expected = model.GetTypeInfo(cast).ConvertedType;
        if (expected is { TypeKind: not TypeKind.Error, IsStatic: false })
        {
            if (innerType is not null && compilation.ClassifyConversion(innerType, expected).IsImplicit)
            {
                nodes[cast] = rewritten => Receiver(((CastExpressionSyntax)rewritten).Expression).WithTriviaFrom(rewritten);
            }
            else if (innerType is not null && TryBuildCastExpression(inner, innerType, expected, model, compilation, allowLossy, out _))
            {
                nodes[cast] = rewritten =>
                {
                    var c = (CastExpressionSyntax)rewritten;
                    return TryBuildCastExpression(c.Expression, innerType, expected, model, compilation, allowLossy, out var built)
                        ? built.WithTriviaFrom(c)
                        : c;
                };
            }
        }
    }

    private static void HandleStaticTypeParameter(
        SyntaxNode node,
        SemanticModel model,
        CSharpCompilation compilation,
        Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>> nodes,
        bool allowLossy)
    {
        if (node.FirstAncestorOrSelf<ParameterSyntax>() is not { Type: { } paramType } param
            || nodes.ContainsKey(param)
            || model.GetTypeInfo(paramType).Type is not { IsStatic: true }
            || model.GetDeclaredSymbol(param) is not IParameterSymbol paramSym)
        {
            return;
        }

        if (!allowLossy)
        {
            if (paramSym.ContainingSymbol is not IMethodSymbol method
                || method.DeclaredAccessibility != Accessibility.Private
                || method.IsOverride
                || !method.ExplicitInterfaceImplementations.IsDefaultOrEmpty
                || IsInterfaceImplementation(method))
            {
                return;
            }

            var objType = compilation.GetSpecialType(SpecialType.System_Object);
            if (Body(param) is { } body
                && !SymbolUsesCompatibleInRoots([body], paramSym, paramSym.Type, objType, model, compilation, excludeNode: param, declSyntax: param))
            {
                return;
            }
        }

        var objSyntax = SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword));
        nodes[param] = rewritten => ((ParameterSyntax)rewritten).WithType(objSyntax.WithTriviaFrom(paramType));
    }

    private static bool IsInterfaceImplementation(IMethodSymbol method)
    {
        if (method.ContainingType is null)
        {
            return false;
        }

        foreach (var iface in method.ContainingType.AllInterfaces)
        {
            foreach (var ifaceMember in iface.GetMembers())
            {
                if (SymbolEqualityComparer.Default.Equals(method.ContainingType.FindImplementationForInterfaceMember(ifaceMember), method))
                {
                    return true;
                }
            }
        }

        return false;
    }
}
