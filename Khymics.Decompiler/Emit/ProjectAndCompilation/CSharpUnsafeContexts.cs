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
            BaseMethodDeclarationSyntax method
                when !method.Modifiers.Any(SyntaxKind.AsyncKeyword) && !ContainsYield(method) => method.WithModifiers(WithUnsafe(method.Modifiers)),
            MethodDeclarationSyntax iteratorMethod
                when ContainsYield(iteratorMethod) && iteratorMethod.Body is { } iterBody => iteratorMethod.WithBody(WrapAsyncUnsafeBlocks(iterBody)),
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

    /// <summary>把指定语句包成 <c>unsafe { ... }</c>（已在 <c>unsafe</c> 块内或含 <c>await</c>/<c>yield</c> 则不包）。</summary>
    internal static StatementSyntax WrapStatementUnsafe(StatementSyntax statement) =>
        statement is UnsafeStatementSyntax || ContainsAwait(statement)
            ? statement
            : SyntaxFactory.UnsafeStatement(
                SyntaxFactory.Block(statement.WithoutTrivia())).WithTriviaFrom(statement);

    /// <summary>节点内是否直接包含 <c>await</c> 或 <c>yield</c>（两者在 C# 中均严禁置于 <c>unsafe</c> 上下文内：CS4004 / CS1629）。</summary>
    internal static bool ContainsAwait(SyntaxNode node) =>
        node.DescendantNodesAndSelf(n =>
                n == node
                || n is not LambdaExpressionSyntax
                    and not AnonymousMethodExpressionSyntax
                    and not LocalFunctionStatementSyntax)
            .Any(n => n is AwaitExpressionSyntax or YieldStatementSyntax);

    internal static bool ContainsYield(SyntaxNode node) =>
        node.DescendantNodesAndSelf(n =>
                n == node
                || n is not LambdaExpressionSyntax
                    and not AnonymousMethodExpressionSyntax
                    and not LocalFunctionStatementSyntax)
            .OfType<YieldStatementSyntax>()
            .Any();

    private static BlockSyntax WrapBlock(BlockSyntax block)
    {
        var statements = block.Statements;
        var result = new List<StatementSyntax>(statements.Count);
        var unsafeRun = new List<StatementSyntax>();
        var changed = false;

        var usedIdentifiers = CollectAllIdentifiers(block);
        var declaredInRun = new HashSet<string>(StringComparer.Ordinal);
        void FlushRun(int nextIndex)
        {
            if (unsafeRun.Count == 0)
            {
                return;
            }

            // 若当前 unsafeRun 内部声明了非指针显式类型局部（含 `int len = ...;`、`out T x`、`is T y`、解构声明），
            // 且后续跨过 await 的语句仍在使用它，直接关闭 unsafe { ... } 会触发 CS0103：
            // 将该局部的声明提升到 unsafe 块之前（`T x = default;`），块内改为赋值或使用已提升变量。
            if (declaredInRun.Count > 0 && nextIndex < statements.Count)
            {
                var usedLater = ReferencedNamesFrom(statements, nextIndex, declaredInRun);
                if (usedLater.Count > 0)
                {
                    var count = unsafeRun.Count;
                    var stmtHoistables = new HashSet<string>[count];
                    var stmtNestedDecls = new HashSet<string>[count];
                    var stmtTopLevelDecls = new HashSet<string>[count];
                    var plannedHoisted = new HashSet<string>(StringComparer.Ordinal);

                    for (var r = 0; r < count; r++)
                    {
                        stmtHoistables[r] = CollectHoistableNamesInStatement(unsafeRun[r], usedLater);
                        stmtNestedDecls[r] = [];
                        CollectNestedBlockDeclaredVariables(unsafeRun[r], stmtNestedDecls[r]);
                        stmtTopLevelDecls[r] = [];
                        CollectDeclaredVariables(unsafeRun[r], stmtTopLevelDecls[r]);
                        foreach (var h in stmtHoistables[r])
                        {
                            plannedHoisted.Add(h);
                        }
                    }

                    bool IsValidSplit(int splitIdx)
                    {
                        var unhoistedBefore = new HashSet<string>(StringComparer.Ordinal);
                        for (var k = 0; k < splitIdx; k++)
                        {
                            foreach (var d in stmtTopLevelDecls[k])
                            {
                                if (!plannedHoisted.Contains(d))
                                {
                                    unhoistedBefore.Add(d);
                                }
                            }
                        }

                        return unhoistedBefore.Count == 0
                            || !StatementListReferencesAny(unsafeRun, splitIdx, unhoistedBefore);
                    }

                    var splitStarts = new SortedSet<int> { 0 };
                    for (var r = 0; r < count; r++)
                    {
                        if (stmtHoistables[r].Count == 0)
                        {
                            continue;
                        }

                        var toSkip = new List<string>();
                        foreach (var name in stmtHoistables[r])
                        {
                            var lastCollision = -1;
                            for (var c = r - 1; c >= 0; c--)
                            {
                                if (stmtNestedDecls[c].Contains(name))
                                {
                                    lastCollision = c;
                                    break;
                                }
                            }

                            if (lastCollision < 0)
                            {
                                continue;
                            }

                            // 已有更晚的分割点在 (lastCollision, r] 内即可；否则寻找一个不切断未提升顶层局部的分割点。
                            if (splitStarts.Any(s => s > lastCollision && s <= r))
                            {
                                continue;
                            }

                            var chosenSplit = -1;
                            for (var s = lastCollision + 1; s <= r; s++)
                            {
                                if (IsValidSplit(s))
                                {
                                    chosenSplit = s;
                                    break;
                                }
                            }

                            if (chosenSplit > 0)
                            {
                                splitStarts.Add(chosenSplit);
                            }
                            else
                            {
                                toSkip.Add(name);
                            }
                        }

                        foreach (var skip in toSkip)
                        {
                            stmtHoistables[r].Remove(skip);
                        }
                    }

                    var boundaries = splitStarts.ToList();
                    boundaries.Add(count);
                    var alreadyHoisted = new HashSet<string>(StringComparer.Ordinal);

                    for (var b = 0; b + 1 < boundaries.Count; b++)
                    {
                        var segStart = boundaries[b];
                        var segEnd = boundaries[b + 1];
                        var segHoisted = new List<StatementSyntax>();
                        var segBody = new List<StatementSyntax>(segEnd - segStart);

                        for (var r = segStart; r < segEnd; r++)
                        {
                            var runStmt = unsafeRun[r];
                            var candidatesForStmt = stmtHoistables[r];
                            var rewrittenStmt = RewriteHoistablePatternsAndOutDecls(
                                runStmt,
                                candidatesForStmt,
                                alreadyHoisted,
                                usedIdentifiers,
                                segHoisted);

                            if (rewrittenStmt is LocalDeclarationStatementSyntax localDecl
                                && !localDecl.IsConst
                                && IsHoistableType(localDecl.Declaration.Type)
                                && localDecl.Declaration.Variables.Any(v => candidatesForStmt.Contains(v.Identifier.ValueText)))
                            {
                                var keptInBlock = new List<VariableDeclaratorSyntax>();
                                foreach (var variable in localDecl.Declaration.Variables)
                                {
                                    var name = variable.Identifier.ValueText;
                                    if (candidatesForStmt.Contains(name))
                                    {
                                        if (keptInBlock.Count > 0)
                                        {
                                            segBody.Add(localDecl.WithDeclaration(
                                                localDecl.Declaration.WithVariables(SyntaxFactory.SeparatedList(keptInBlock))));
                                            keptInBlock.Clear();
                                        }

                                        if (alreadyHoisted.Add(name))
                                        {
                                            segHoisted.Add(CreateDefaultDeclaration(localDecl.Declaration.Type, variable.Identifier));
                                        }

                                        if (variable.Initializer is { Value: var initValue })
                                        {
                                            segBody.Add(SyntaxFactory.ExpressionStatement(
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
                                    segBody.Add(localDecl.WithDeclaration(
                                        localDecl.Declaration.WithVariables(SyntaxFactory.SeparatedList(keptInBlock))));
                                }
                            }
                            else
                            {
                                segBody.Add(rewrittenStmt);
                            }
                        }

                        result.AddRange(segHoisted);
                        if (segBody.Count > 0)
                        {
                            result.Add(SyntaxFactory.UnsafeStatement(SyntaxFactory.Block(segBody)));
                        }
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

        // `out T x`、`is T x`、解构模式变量在同块后续语句可见；
        // switch 分支、switch 表达式臂、foreach 变量、not 模式及内嵌块/局部函数/lambda 内的变量不外溢到当前块作用域。
        foreach (var root in TopLevelDeclarationSearchRoots(statement))
        {
            foreach (var designation in root.DescendantNodesAndSelf(CanDescendForBlockScopedDeclarations)
                     .OfType<SingleVariableDesignationSyntax>())
            {
                declared.Add(designation.Identifier.ValueText);
            }
        }
    }

    private static IEnumerable<SyntaxNode> TopLevelDeclarationSearchRoots(StatementSyntax statement)
    {
        switch (statement)
        {
            case IfStatementSyntax ifStmt:
                yield return ifStmt.Condition;
                yield break;
            case WhileStatementSyntax whileStmt:
                yield return whileStmt.Condition;
                yield break;
            case DoStatementSyntax doStmt:
                yield return doStmt.Condition;
                yield break;
            case ForStatementSyntax:
            case ForEachStatementSyntax:
            case ForEachVariableStatementSyntax:
            case FixedStatementSyntax:
            case UsingStatementSyntax:
            case LockStatementSyntax:
            case TryStatementSyntax:
            case SwitchStatementSyntax:
            case BlockSyntax:
            case LocalFunctionStatementSyntax:
                yield break;
            default:
                yield return statement;
                yield break;
        }
    }

    private static bool CanDescendForBlockScopedDeclarations(SyntaxNode node) =>
        node is not BlockSyntax
            and not AnonymousFunctionExpressionSyntax
            and not LocalFunctionStatementSyntax
            and not SwitchSectionSyntax
            and not SwitchExpressionArmSyntax
            and not ForEachVariableStatementSyntax
            and not ForEachStatementSyntax
            and not ForStatementSyntax
            and not FixedStatementSyntax
            and not UsingStatementSyntax
            and not CatchClauseSyntax
            && !(node is UnaryPatternSyntax unary && unary.OperatorToken.IsKind(SyntaxKind.NotKeyword));

    private static bool IsHoistableType(TypeSyntax type) =>
        !type.IsVar
        && type is not RefTypeSyntax
        && type is not ScopedTypeSyntax
        && !RequiresUnsafe(type);

    private static LocalDeclarationStatementSyntax CreateDefaultDeclaration(TypeSyntax type, SyntaxToken identifier) =>
        SyntaxFactory.LocalDeclarationStatement(
            SyntaxFactory.VariableDeclaration(type.WithoutTrivia())
                .WithVariables(SyntaxFactory.SingletonSeparatedList(
                    SyntaxFactory.VariableDeclarator(identifier.WithoutTrivia())
                        .WithInitializer(SyntaxFactory.EqualsValueClause(
                            SyntaxFactory.LiteralExpression(SyntaxKind.DefaultLiteralExpression))))));

    private static HashSet<string> CollectHoistableNamesInStatement(StatementSyntax statement, HashSet<string> usedLater)
    {
        var result = new HashSet<string>(StringComparer.Ordinal);
        if (statement is LocalDeclarationStatementSyntax localDecl
            && !localDecl.IsConst
            && IsHoistableType(localDecl.Declaration.Type))
        {
            foreach (var v in localDecl.Declaration.Variables)
            {
                if (usedLater.Contains(v.Identifier.ValueText))
                {
                    result.Add(v.Identifier.ValueText);
                }
            }
        }

        foreach (var root in TopLevelDeclarationSearchRoots(statement))
        {
            foreach (var node in root.DescendantNodesAndSelf(CanDescendForBlockScopedDeclarations))
            {
                if (node is DeclarationExpressionSyntax { Type: var exprType, Designation: SingleVariableDesignationSyntax exprDesig }
                    && IsHoistableType(exprType)
                    && usedLater.Contains(exprDesig.Identifier.ValueText))
                {
                    result.Add(exprDesig.Identifier.ValueText);
                }
                else if (node is DeclarationPatternSyntax { Type: var patType, Designation: SingleVariableDesignationSyntax patDesig }
                    && IsHoistableType(patType)
                    && usedLater.Contains(patDesig.Identifier.ValueText)
                    && patDesig.FirstAncestorOrSelf<IsPatternExpressionSyntax>() is { } isPat
                    && root.Span.Contains(isPat.Span))
                {
                    result.Add(patDesig.Identifier.ValueText);
                }
            }
        }

        return result;
    }

    private static StatementSyntax RewriteHoistablePatternsAndOutDecls(
        StatementSyntax statement,
        HashSet<string> candidates,
        HashSet<string> alreadyHoisted,
        HashSet<string> usedIdentifiers,
        List<StatementSyntax> hoistedDecls)
    {
        if (candidates.Count == 0)
        {
            return statement;
        }

        var replacements = new Dictionary<SyntaxNode, Func<SyntaxNode, SyntaxNode>>();
        foreach (var root in TopLevelDeclarationSearchRoots(statement))
        {
            foreach (var node in root.DescendantNodesAndSelf(n =>
                         CanDescendForBlockScopedDeclarations(n)
                         && n is not PatternSyntax))
            {
                if (node is IsPatternExpressionSyntax isPat)
                {
                    var hoistedInPat = CollectHoistablePatternBindings(isPat, candidates);
                    if (hoistedInPat.Count > 0)
                    {
                        var tempBindings = new List<(string VarName, string TempName, DeclarationPatternSyntax Target)>(hoistedInPat.Count);
                        foreach (var binding in hoistedInPat)
                        {
                            var varName = binding.Desig.Identifier.ValueText;
                            if (alreadyHoisted.Add(varName))
                            {
                                hoistedDecls.Add(CreateDefaultDeclaration(binding.Pattern.Type, binding.Desig.Identifier));
                            }

                            var tempName = AllocateHoistedTemp(varName, usedIdentifiers);
                            tempBindings.Add((varName, tempName, binding.Pattern));
                        }

                        replacements[isPat] = rewritten =>
                        {
                            var current = (IsPatternExpressionSyntax)rewritten;
                            var desigReplacements = new Dictionary<SyntaxNode, SyntaxNode>();
                            var assignments = new List<(string VarName, string TempName)>(tempBindings.Count);
                            foreach (var (varName, tempName, origPattern) in tempBindings)
                            {
                                var matchingPat = current.Pattern.DescendantNodesAndSelf()
                                    .OfType<DeclarationPatternSyntax>()
                                    .FirstOrDefault(p => p.Designation is SingleVariableDesignationSyntax d
                                        && d.Identifier.ValueText == varName
                                        && p.Type.IsEquivalentTo(origPattern.Type));
                                if (matchingPat?.Designation is SingleVariableDesignationSyntax d)
                                {
                                    desigReplacements[d] = SyntaxFactory.SingleVariableDesignation(SyntaxFactory.Identifier(tempName))
                                        .WithTriviaFrom(d);
                                    assignments.Add((varName, tempName));
                                }
                            }

                            if (assignments.Count == 0)
                            {
                                return current;
                            }

                            var rewrittenPat = current.ReplaceNodes(desigReplacements.Keys, (o, _) => desigReplacements[o]);
                            ExpressionSyntax combined = SyntaxFactory.ParenthesizedExpression(rewrittenPat.WithoutTrivia());
                            foreach (var (varName, tempName) in assignments)
                            {
                                var assignExpr = SyntaxFactory.ParenthesizedExpression(
                                    SyntaxFactory.AssignmentExpression(
                                        SyntaxKind.SimpleAssignmentExpression,
                                        SyntaxFactory.IdentifierName(varName),
                                        SyntaxFactory.IdentifierName(tempName)));
                                var isVarDiscard = SyntaxFactory.IsPatternExpression(
                                    assignExpr,
                                    SyntaxFactory.VarPattern(SyntaxFactory.DiscardDesignation()));
                                combined = SyntaxFactory.BinaryExpression(
                                    SyntaxKind.LogicalAndExpression,
                                    combined,
                                    isVarDiscard);
                            }

                            return SyntaxFactory.ParenthesizedExpression(combined).WithTriviaFrom(current);
                        };
                    }
                }
            }

            // DeclarationExpressionSyntax（包括在 LocalDeclarationStatementSyntax 初始化器或表达式内）
            foreach (var declExpr in root.DescendantNodesAndSelf(CanDescendForBlockScopedDeclarations)
                     .OfType<DeclarationExpressionSyntax>())
            {
                if (declExpr.Designation is SingleVariableDesignationSyntax desig
                    && IsHoistableType(declExpr.Type)
                    && candidates.Contains(desig.Identifier.ValueText))
                {
                    var varName = desig.Identifier.ValueText;
                    if (alreadyHoisted.Add(varName))
                    {
                        hoistedDecls.Add(CreateDefaultDeclaration(declExpr.Type, desig.Identifier));
                    }

                    replacements[declExpr] = rewritten =>
                    {
                        var current = (DeclarationExpressionSyntax)rewritten;
                        var idToken = ((SingleVariableDesignationSyntax)current.Designation).Identifier.WithoutTrivia();
                        return SyntaxFactory.IdentifierName(idToken).WithTriviaFrom(current);
                    };
                }
            }
        }

        return replacements.Count == 0
            ? statement
            : statement.ReplaceNodes(replacements.Keys, (orig, curr) => replacements[orig](curr));
    }

    private static List<(DeclarationPatternSyntax Pattern, SingleVariableDesignationSyntax Desig)> CollectHoistablePatternBindings(
        IsPatternExpressionSyntax isPat,
        HashSet<string> candidates)
    {
        var bindings = new List<(DeclarationPatternSyntax, SingleVariableDesignationSyntax)>();
        foreach (var node in isPat.Pattern.DescendantNodesAndSelf(CanDescendForBlockScopedDeclarations))
        {
            if (node is DeclarationPatternSyntax { Type: var patType, Designation: SingleVariableDesignationSyntax desig } pat
                && IsHoistableType(patType)
                && candidates.Contains(desig.Identifier.ValueText))
            {
                bindings.Add((pat, desig));
            }
        }

        return bindings;
    }

    private static HashSet<string> CollectAllIdentifiers(BlockSyntax block)
    {
        var used = new HashSet<string>(StringComparer.Ordinal);
        for (SyntaxNode? cur = block; cur is not null; cur = cur.Parent)
        {
            if (cur is BaseMethodDeclarationSyntax method)
            {
                foreach (var p in method.ParameterList.Parameters)
                {
                    used.Add(p.Identifier.ValueText);
                }

                break;
            }

            if (cur is LocalFunctionStatementSyntax localFunc)
            {
                foreach (var p in localFunc.ParameterList.Parameters)
                {
                    used.Add(p.Identifier.ValueText);
                }
            }
            else if (cur is ParenthesizedLambdaExpressionSyntax parenLambda)
            {
                foreach (var p in parenLambda.ParameterList.Parameters)
                {
                    used.Add(p.Identifier.ValueText);
                }
            }
            else if (cur is SimpleLambdaExpressionSyntax simpleLambda)
            {
                used.Add(simpleLambda.Parameter.Identifier.ValueText);
            }
        }

        foreach (var node in block.DescendantNodes())
        {
            switch (node)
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
                case IdentifierNameSyntax id:
                    used.Add(id.Identifier.ValueText);
                    break;
            }
        }

        return used;
    }

    private static string AllocateHoistedTemp(string baseName, HashSet<string> usedIdentifiers)
    {
        var sanitized = baseName.TrimStart('@');
        var candidate = $"__hoisted_{sanitized}";
        if (usedIdentifiers.Add(candidate))
        {
            return candidate;
        }

        for (var i = 1; ; i++)
        {
            var next = $"__hoisted_{sanitized}_{i}";
            if (usedIdentifiers.Add(next))
            {
                return next;
            }
        }
    }

    private static void CollectNestedBlockDeclaredVariables(StatementSyntax statement, HashSet<string> nested)
    {
        foreach (var node in statement.DescendantNodes())
        {
            if (node is BlockSyntax or SwitchSectionSyntax or AnonymousFunctionExpressionSyntax or LocalFunctionStatementSyntax
                or ForStatementSyntax or ForEachStatementSyntax or ForEachVariableStatementSyntax or UsingStatementSyntax or CatchClauseSyntax)
            {
                foreach (var inner in node.DescendantNodes())
                {
                    switch (inner)
                    {
                        case VariableDeclaratorSyntax v:
                            nested.Add(v.Identifier.ValueText);
                            break;
                        case SingleVariableDesignationSyntax d:
                            nested.Add(d.Identifier.ValueText);
                            break;
                        case ForEachStatementSyntax fe:
                            nested.Add(fe.Identifier.ValueText);
                            break;
                    }
                }
            }
        }
    }

    private static bool StatementListReferencesAny(
        List<StatementSyntax> statements,
        int startIndex,
        HashSet<string> names)
    {
        for (var i = startIndex; i < statements.Count; i++)
        {
            foreach (var id in statements[i].DescendantNodesAndSelf().OfType<IdentifierNameSyntax>())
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

            // C# 严禁在 async 方法（CS4004）与迭代器方法（含 yield return/break，CS1629）声明上加 unsafe；
            // 统一改为将方法体内不含 await/yield 的不安全语句段套在 `unsafe { ... }` 块内。
            if (node.Modifiers.Any(SyntaxKind.AsyncKeyword) || ContainsYield(node))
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
