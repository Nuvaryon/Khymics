using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 不安全上下文。指针类型、取地址、经指针访问、<c>fixed</c>、非基元的 <c>sizeof</c> 只能写在不安全上下文里（ECMA-334 §23.2；CS0214）：
/// 成员的声明或体里出现这些写法时，给这个成员加 <c>unsafe</c>——metadata 里没有这个修饰符（它不进 IL），只能从用到的类型认回来。
/// AndroidJNI 的 <c>NewObjectA(nint clazz, nint methodID, jvalue* args)</c>、CoreModule 里收 <c>void*</c> 的那一片 extern 方法以前都少这个词。
/// <para>
/// 按成员标，不整类标：不安全上下文里不许 <c>await</c>（CS4004），标到类上会把同一个类里的 async 方法弄坏。
/// </para>
/// </summary>
internal static class CSharpUnsafeContexts
{
    public static TNode Mark<TNode>(TNode root)
        where TNode : SyntaxNode
    {
        ArgumentNullException.ThrowIfNull(root);
        return (TNode)new Rewriter().Visit(root);
    }

    /// <summary>
    /// 给成员加 <c>unsafe</c>（按编译器 CS0214 指出的位置补：用到了指针类型的表达式——读指针类型的字段、把它交给收 <c>void*</c> 的方法——
    /// 语法上看不出来）。async 成员不加（不安全上下文里不许 await，CS4004）；不是能带修饰符的成员时原样返回。
    /// </summary>
    internal static SyntaxNode MarkMember(SyntaxNode member) =>
        member switch
        {
            BaseMethodDeclarationSyntax method when !method.Modifiers.Any(SyntaxKind.AsyncKeyword) => method.WithModifiers(WithUnsafe(method.Modifiers)),
            BasePropertyDeclarationSyntax property => property.WithModifiers(WithUnsafe(property.Modifiers)),
            BaseFieldDeclarationSyntax field => field.WithModifiers(WithUnsafe(field.Modifiers)),
            _ => member
        };

    /// <summary>这个成员（声明连同体）里有没有只能在不安全上下文里写的语法。嵌套类型是另外的成员，不往里看。</summary>
    internal static bool RequiresUnsafe(SyntaxNode member) =>
        member.DescendantNodes(node => node == member || node is not BaseTypeDeclarationSyntax and not DelegateDeclarationSyntax)
            .Any(node => node switch
            {
                PointerTypeSyntax or FunctionPointerTypeSyntax or FixedStatementSyntax => true,
                PrefixUnaryExpressionSyntax unary => unary.IsKind(SyntaxKind.AddressOfExpression) || unary.IsKind(SyntaxKind.PointerIndirectionExpression),
                MemberAccessExpressionSyntax access => access.IsKind(SyntaxKind.PointerMemberAccessExpression),
                // 基元类型的 sizeof 是常量，安全上下文里也能写；其余类型的要不安全上下文（§23.6.9）。
                SizeOfExpressionSyntax size => size.Type is not PredefinedTypeSyntax,
                // 定长缓冲区字段（`fixed byte data[16]`）。
                VariableDeclaratorSyntax { ArgumentList: not null } => true,
                // 非 Span/ReadOnlySpan 目标上的 stackalloc 产出 T*，必须处于 unsafe 上下文。
                StackAllocArrayCreationExpressionSyntax stackAlloc => !IsSafeSpanStackAlloc(stackAlloc),
                ImplicitStackAllocArrayCreationExpressionSyntax implicitStackAlloc => !IsSafeSpanStackAlloc(implicitStackAlloc),
                _ => false
            });

    private static bool IsSafeSpanStackAlloc(ExpressionSyntax stackAlloc)
    {
        var current = stackAlloc.Parent;
        while (current is ParenthesizedExpressionSyntax)
        {
            current = current.Parent;
        }

        if (current is EqualsValueClauseSyntax { Parent: VariableDeclaratorSyntax { Parent: VariableDeclarationSyntax decl } })
        {
            return IsSpanType(decl.Type);
        }

        if (current is CastExpressionSyntax cast)
        {
            return IsSpanType(cast.Type);
        }

        return false;
    }

    private static bool IsSpanType(TypeSyntax type)
    {
        var name = type switch
        {
            GenericNameSyntax generic => generic.Identifier.ValueText,
            QualifiedNameSyntax { Right: GenericNameSyntax generic } => generic.Identifier.ValueText,
            AliasQualifiedNameSyntax { Name: GenericNameSyntax generic } => generic.Identifier.ValueText,
            _ => null
        };
        return name is "Span" or "ReadOnlySpan";
    }

    /// <summary>
    /// 给 <c>async</c> 方法体内不含 <c>await</c> 的不安全语句段套上 <c>unsafe { ... }</c> 块，
    /// 避免在 <c>async</c> 方法签名上标 <c>unsafe</c> 触发 CS4004。
    /// </summary>
    internal static BlockSyntax WrapAsyncUnsafeBlocks(BlockSyntax body) =>
        WrapBlock(body);

    /// <summary>把指定语句包成 <c>unsafe { ... }</c>（已在 <c>unsafe</c> 块内或含 <c>await</c> 则不包）。</summary>
    internal static StatementSyntax WrapStatementUnsafe(StatementSyntax statement) =>
        statement is UnsafeStatementSyntax || ContainsAwait(statement)
            ? statement
            : SyntaxFactory.UnsafeStatement(
                SyntaxFactory.Block(statement.WithoutTrivia())).WithTriviaFrom(statement);

    internal static bool ContainsAwait(SyntaxNode node) =>
        node.DescendantNodesAndSelf(n =>
                n == node
                || n is not LambdaExpressionSyntax
                    and not AnonymousMethodExpressionSyntax
                    and not LocalFunctionStatementSyntax)
            .OfType<AwaitExpressionSyntax>()
            .Any();

    private static BlockSyntax WrapBlock(BlockSyntax block)
    {
        var statements = block.Statements;
        var result = new List<StatementSyntax>(statements.Count);
        var unsafeRun = new List<StatementSyntax>();
        var changed = false;

        var declaredInRun = new HashSet<string>(StringComparer.Ordinal);
        void FlushRun(int nextIndex)
        {
            if (unsafeRun.Count == 0)
            {
                return;
            }

            // 若当前 unsafeRun 内部声明了非指针显式类型局部（如 `int len = *(int*)p;`），
            // 且后续跨过 await 的语句仍在使用它，直接关闭 unsafe { ... } 会触发 CS0103：
            // 将该局部的声明提升到 unsafe 块之前（`int len = default;`），块内改为赋值（`len = *(int*)p;`）。
            if (declaredInRun.Count > 0 && nextIndex < statements.Count)
            {
                var usedLater = ReferencedNamesFrom(statements, nextIndex, declaredInRun);
                if (usedLater.Count > 0)
                {
                    var hoistedDecls = new List<StatementSyntax>();
                    var rewrittenRun = new List<StatementSyntax>(unsafeRun.Count);
                    foreach (var runStmt in unsafeRun)
                    {
                        if (runStmt is LocalDeclarationStatementSyntax localDecl
                            && !localDecl.IsConst
                            && !localDecl.Declaration.Type.IsVar
                            && !RequiresUnsafe(localDecl.Declaration.Type)
                            && localDecl.Declaration.Variables.Any(v => usedLater.Contains(v.Identifier.ValueText)))
                        {
                            var keptInBlock = new List<VariableDeclaratorSyntax>();
                            foreach (var variable in localDecl.Declaration.Variables)
                            {
                                if (usedLater.Contains(variable.Identifier.ValueText))
                                {
                                    hoistedDecls.Add(SyntaxFactory.LocalDeclarationStatement(
                                        SyntaxFactory.VariableDeclaration(localDecl.Declaration.Type)
                                            .WithVariables(SyntaxFactory.SingletonSeparatedList(
                                                SyntaxFactory.VariableDeclarator(variable.Identifier)
                                                    .WithInitializer(SyntaxFactory.EqualsValueClause(
                                                        SyntaxFactory.LiteralExpression(SyntaxKind.DefaultLiteralExpression)))))));
                                    if (variable.Initializer is { Value: var initValue })
                                    {
                                        rewrittenRun.Add(SyntaxFactory.ExpressionStatement(
                                            SyntaxFactory.AssignmentExpression(
                                                SyntaxKind.SimpleAssignmentExpression,
                                                SyntaxFactory.IdentifierName(variable.Identifier),
                                                initValue)));
                                    }
                                }
                                else
                                {
                                    keptInBlock.Add(variable);
                                }
                            }

                            if (keptInBlock.Count > 0)
                            {
                                rewrittenRun.Add(localDecl.WithDeclaration(
                                    localDecl.Declaration.WithVariables(SyntaxFactory.SeparatedList(keptInBlock))));
                            }
                        }
                        else
                        {
                            rewrittenRun.Add(runStmt);
                        }
                    }

                    result.AddRange(hoistedDecls);
                    if (rewrittenRun.Count > 0)
                    {
                        result.Add(SyntaxFactory.UnsafeStatement(SyntaxFactory.Block(rewrittenRun)));
                    }

                    unsafeRun.Clear();
                    declaredInRun.Clear();
                    changed = true;
                    return;
                }
            }

            result.Add(SyntaxFactory.UnsafeStatement(SyntaxFactory.Block(unsafeRun)));
            unsafeRun.Clear();
            declaredInRun.Clear();
            changed = true;
        }

        for (var i = 0; i < statements.Count; i++)
        {
            var stmt = statements[i];
            if (stmt is UnsafeStatementSyntax)
            {
                FlushRun(i);
                result.Add(stmt);
                continue;
            }

            if (!RequiresUnsafe(stmt))
            {
                // 若当前 unsafeRun 声明了局部（如 `byte* p = ...;`），后续不含 await 的语句仍在读取它，
                // 必须留在同一个 unsafe 块内，否则提前关闭 unsafe { ... } 会导致后续出现 CS0103！
                if (unsafeRun.Count > 0
                    && declaredInRun.Count > 0
                    && !ContainsAwait(stmt)
                    && StatementsReferenceAny(statements, i, declaredInRun))
                {
                    unsafeRun.Add(stmt);
                    CollectDeclaredVariables(stmt, declaredInRun);
                    continue;
                }

                FlushRun(i);
                result.Add(stmt);
                continue;
            }

            if (!ContainsAwait(stmt))
            {
                unsafeRun.Add(stmt);
                CollectDeclaredVariables(stmt, declaredInRun);
                continue;
            }

            FlushRun(i);
            var rewritten = WrapMixedStatement(stmt);
            changed |= !ReferenceEquals(rewritten, stmt);
            result.Add(rewritten);
        }

        FlushRun(statements.Count);
        return changed ? block.WithStatements(SyntaxFactory.List(result)) : block;
    }

    private static HashSet<string> ReferencedNamesFrom(
        SyntaxList<StatementSyntax> statements,
        int startIndex,
        HashSet<string> candidates)
    {
        var found = new HashSet<string>(StringComparer.Ordinal);
        for (var j = startIndex; j < statements.Count; j++)
        {
            foreach (var id in statements[j].DescendantNodesAndSelf().OfType<IdentifierNameSyntax>())
            {
                if (candidates.Contains(id.Identifier.ValueText)
                    && !(id.Parent is MemberAccessExpressionSyntax access && ReferenceEquals(access.Name, id)))
                {
                    found.Add(id.Identifier.ValueText);
                }
            }
        }

        return found;
    }

    private static void CollectDeclaredVariables(StatementSyntax statement, HashSet<string> declared)
    {
        if (statement is LocalDeclarationStatementSyntax localDecl)
        {
            foreach (var variable in localDecl.Declaration.Variables)
            {
                declared.Add(variable.Identifier.ValueText);
            }
        }

        // `out var x`、`out T x`、`is T x`、解构模式变量同样在同块后续语句可见。
        foreach (var designation in statement.DescendantNodes(n =>
                     n is not BlockSyntax
                         and not AnonymousFunctionExpressionSyntax
                         and not LocalFunctionStatementSyntax)
                 .OfType<SingleVariableDesignationSyntax>())
        {
            declared.Add(designation.Identifier.ValueText);
        }
    }

    private static bool StatementsReferenceAny(
        SyntaxList<StatementSyntax> statements,
        int startIndex,
        HashSet<string> names)
    {
        for (var j = startIndex; j < statements.Count; j++)
        {
            if (ContainsAwait(statements[j]))
            {
                return false;
            }

            foreach (var id in statements[j].DescendantNodesAndSelf().OfType<IdentifierNameSyntax>())
            {
                if (names.Contains(id.Identifier.ValueText)
                    && !(id.Parent is MemberAccessExpressionSyntax access && ReferenceEquals(access.Name, id)))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static StatementSyntax WrapMixedStatement(StatementSyntax statement) =>
        statement switch
        {
            BlockSyntax block => WrapBlock(block),
            IfStatementSyntax ifStmt => ifStmt
                .WithStatement(WrapChildStatement(ifStmt.Statement))
                .WithElse(ifStmt.Else is { } elseClause ? elseClause.WithStatement(WrapChildStatement(elseClause.Statement)) : null),
            WhileStatementSyntax whileStmt => whileStmt.WithStatement(WrapChildStatement(whileStmt.Statement)),
            DoStatementSyntax doStmt => doStmt.WithStatement(WrapChildStatement(doStmt.Statement)),
            ForStatementSyntax forStmt => forStmt.WithStatement(WrapChildStatement(forStmt.Statement)),
            ForEachStatementSyntax foreachStmt => foreachStmt.WithStatement(WrapChildStatement(foreachStmt.Statement)),
            ForEachVariableStatementSyntax foreachVarStmt => foreachVarStmt.WithStatement(WrapChildStatement(foreachVarStmt.Statement)),
            SwitchStatementSyntax switchStmt => switchStmt.WithSections(SyntaxFactory.List(
                switchStmt.Sections.Select(section =>
                    section.WithStatements(WrapBlock(SyntaxFactory.Block(section.Statements)).Statements)))),
            CheckedStatementSyntax checkedStmt => checkedStmt.WithBlock(WrapBlock(checkedStmt.Block)),
            LabeledStatementSyntax labeledStmt => labeledStmt.WithStatement(WrapChildStatement(labeledStmt.Statement)),
            LockStatementSyntax lockStmt => lockStmt.WithStatement(WrapChildStatement(lockStmt.Statement)),
            UsingStatementSyntax usingStmt => usingStmt.WithStatement(WrapChildStatement(usingStmt.Statement)),
            TryStatementSyntax tryStmt => tryStmt
                .WithBlock(WrapBlock(tryStmt.Block))
                .WithCatches(SyntaxFactory.List(tryStmt.Catches.Select(c => c.WithBlock(WrapBlock(c.Block)))))
                .WithFinally(tryStmt.Finally is { } fin ? fin.WithBlock(WrapBlock(fin.Block)) : null),
            _ => statement
        };

    private static StatementSyntax WrapChildStatement(StatementSyntax child)
    {
        if (child is BlockSyntax block)
        {
            return WrapBlock(block);
        }

        if (RequiresUnsafe(child) && !ContainsAwait(child))
        {
            return WrapStatementUnsafe(child);
        }

        return WrapMixedStatement(child);
    }

    private sealed class Rewriter : CSharpSyntaxRewriter
    {
        public override SyntaxNode? VisitMethodDeclaration(MethodDeclarationSyntax node)
        {
            if (!RequiresUnsafe(node))
            {
                return node;
            }

            // C# 严禁在 async 方法声明上加 unsafe（CS4004）；改为将方法体内不含 await 的不安全语句套在 unsafe { ... } 块内。
            if (node.Modifiers.Any(SyntaxKind.AsyncKeyword))
            {
                return node.Body is { } body ? node.WithBody(WrapAsyncUnsafeBlocks(body)) : node;
            }

            return node.WithModifiers(WithUnsafe(node.Modifiers));
        }

        public override SyntaxNode? VisitConstructorDeclaration(ConstructorDeclarationSyntax node) =>
            RequiresUnsafe(node) ? node.WithModifiers(WithUnsafe(node.Modifiers)) : node;

        public override SyntaxNode? VisitDestructorDeclaration(DestructorDeclarationSyntax node) =>
            RequiresUnsafe(node) ? node.WithModifiers(WithUnsafe(node.Modifiers)) : node;

        public override SyntaxNode? VisitOperatorDeclaration(OperatorDeclarationSyntax node) =>
            RequiresUnsafe(node) ? node.WithModifiers(WithUnsafe(node.Modifiers)) : node;

        public override SyntaxNode? VisitConversionOperatorDeclaration(ConversionOperatorDeclarationSyntax node) =>
            RequiresUnsafe(node) ? node.WithModifiers(WithUnsafe(node.Modifiers)) : node;

        public override SyntaxNode? VisitPropertyDeclaration(PropertyDeclarationSyntax node) =>
            RequiresUnsafe(node) ? node.WithModifiers(WithUnsafe(node.Modifiers)) : node;

        public override SyntaxNode? VisitIndexerDeclaration(IndexerDeclarationSyntax node) =>
            RequiresUnsafe(node) ? node.WithModifiers(WithUnsafe(node.Modifiers)) : node;

        public override SyntaxNode? VisitEventDeclaration(EventDeclarationSyntax node) =>
            RequiresUnsafe(node) ? node.WithModifiers(WithUnsafe(node.Modifiers)) : node;

        public override SyntaxNode? VisitEventFieldDeclaration(EventFieldDeclarationSyntax node) =>
            RequiresUnsafe(node) ? node.WithModifiers(WithUnsafe(node.Modifiers)) : node;

        public override SyntaxNode? VisitFieldDeclaration(FieldDeclarationSyntax node) =>
            RequiresUnsafe(node) ? node.WithModifiers(WithUnsafe(node.Modifiers)) : node;

        public override SyntaxNode? VisitDelegateDeclaration(DelegateDeclarationSyntax node) =>
            RequiresUnsafe(node) ? node.WithModifiers(WithUnsafe(node.Modifiers)) : node;
    }

    /// <summary>
    /// 加上 <c>unsafe</c>（已经有就不动）。放在 <c>partial</c> / <c>async</c> / <c>fixed</c> 之前——它们得紧挨着类型——其余情况放在最后。
    /// </summary>
    private static SyntaxTokenList WithUnsafe(SyntaxTokenList modifiers)
    {
        if (modifiers.Any(SyntaxKind.UnsafeKeyword))
        {
            return modifiers;
        }

        var at = modifiers.Count;
        for (var index = 0; index < modifiers.Count; index++)
        {
            if (modifiers[index].IsKind(SyntaxKind.PartialKeyword) || modifiers[index].IsKind(SyntaxKind.AsyncKeyword) || modifiers[index].IsKind(SyntaxKind.FixedKeyword))
            {
                at = index;
                break;
            }
        }

        return modifiers.Insert(at, SyntaxFactory.Token(SyntaxKind.UnsafeKeyword).WithTrailingTrivia(SyntaxFactory.Space));
    }
}
