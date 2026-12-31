using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 去掉多余的 <c>this.</c>。表达式发射对实例成员一律写 <c>this.x</c>，源码里没被遮挡时写的是裸名字。
///
/// C# 的简单名查找先找局部（含形参、lambda 形参、局部函数、模式/out 变量、foreach/catch 变量），
/// 再找方法与类型的泛型形参，然后才是本类型（含继承）的成员。所以 <c>this.x</c> 收成 <c>x</c>
/// 只在这些更内层的东西里没有同名者时才不改绑定。局部的作用域按"至少覆盖 C# 真实作用域"的
/// 那一层算（块、switch 块、lambda、for/foreach/using/catch 自身），宁宽勿窄：宽了只是多留一个
/// <c>this.</c>，窄了会静悄悄把字段换成局部。
///
/// 另外几类一律保留：上下文关键字（<c>value</c> 在 set 访问器里是隐式形参、<c>await</c>/<c>nameof</c>/
/// <c>field</c>/<c>_</c> 都可能另有含义）、与方法体里出现的类型名同名者、后备字段名（类型外壳之后
/// 还会把它改名成属性名，改名后的名字没经过这里的检查）。<c>this</c> 作为值使用（实参、比较、
/// 转换）不是成员访问，不碰。
/// </summary>
internal static class CSharpThisQualifier
{
    /// <summary>
    /// <paramref name="outerNames"/> 是树里看不到、但在方法体内可见的名字：按类型导出时方法体
    /// 单独成块，形参与泛型形参的声明在外壳里。
    /// <paramref name="keepThisForInvocation"/>：返回 true 时表示该名称对当前宿主不是实例成员（例如扩展方法），
    /// 作为 <c>this.M(...)</c> 调用时绝不可省略 <c>this.</c>。
    /// </summary>
    public static TNode OmitRedundant<TNode>(
        TNode root,
        IEnumerable<string>? outerNames = null,
        Func<string, bool>? keepThisForInvocation = null)
        where TNode : SyntaxNode
    {
        ArgumentNullException.ThrowIfNull(root);
        var targets = root.DescendantNodes()
            .OfType<MemberAccessExpressionSyntax>()
            .Where(access => access.IsKind(SyntaxKind.SimpleMemberAccessExpression)
                && access.Expression is ThisExpressionSyntax)
            .ToList();
        if (targets.Count == 0)
        {
            return root;
        }

        var scopes = new Dictionary<string, HashSet<SyntaxNode>>(StringComparer.Ordinal);
        foreach (var (name, scope) in Declarations(root))
        {
            if (!scopes.TryGetValue(name, out var set))
            {
                set = [];
                scopes.Add(name, set);
            }

            set.Add(scope);
        }

        var blocked = new HashSet<string>(outerNames ?? [], StringComparer.Ordinal);
        blocked.UnionWith(TypeNames(root, scopes.Keys.ToHashSet(StringComparer.Ordinal)));
        var declaredExtensions = DeclaredExtensionMethods(root);

        var omitted = targets
            .Where(access => CanOmit(access, blocked, scopes, declaredExtensions, keepThisForInvocation))
            .ToList();
        return omitted.Count == 0
            ? root
            : root.ReplaceNodes(
                omitted,
                (original, _) => original.Name.WithTriviaFrom(original));
    }

    /// <summary>树里声明的全部局部类名字（不含字段），不分作用域。</summary>
    public static IEnumerable<string> DeclaredNames(SyntaxNode root) =>
        Declarations(root).Select(item => item.Name);

    private static bool CanOmit(
        MemberAccessExpressionSyntax access,
        HashSet<string> blocked,
        Dictionary<string, HashSet<SyntaxNode>> scopes,
        HashSet<string> declaredExtensions,
        Func<string, bool>? keepThisForInvocation)
    {
        var name = access.Name.Identifier.ValueText;
        if (name.Length == 0
            || IsContextual(name)
            || name.EndsWith("k__BackingField", StringComparison.Ordinal)
            || BackingFieldAccess.Field(access.Name) is { } backing
                && Shadowed(CSharpNames.Identifier(backing, "field")))
        {
            return false;
        }

        // 扩展方法调用在 C# 中必须显式写出 `this.` 接收者（去掉会 CS0103 或误绑同名静态/基类方法）。
        if (access.Parent is InvocationExpressionSyntax invocation && ReferenceEquals(invocation.Expression, access))
        {
            if (keepThisForInvocation?.Invoke(name) == true)
            {
                return false;
            }

            var enclosingType = access.Ancestors().OfType<TypeDeclarationSyntax>().FirstOrDefault();
            var isDeclaredOnEnclosing = enclosingType is not null && TypeDeclaresMember(enclosingType, name);
            if (!isDeclaredOnEnclosing)
            {
                if (declaredExtensions.Contains(name))
                {
                    return false;
                }

                if (enclosingType is { BaseList: null }
                    && !enclosingType.Modifiers.Any(SyntaxKind.PartialKeyword)
                    && !IsSystemObjectMethod(name))
                {
                    return false;
                }
            }
        }

        return !Shadowed(name);

        bool Shadowed(string candidate) => blocked.Contains(candidate)
            || scopes.TryGetValue(candidate, out var declared) && access.Ancestors().Any(declared.Contains);
    }

    private static HashSet<string> DeclaredExtensionMethods(SyntaxNode root)
    {
        var set = new HashSet<string>(StringComparer.Ordinal);
        foreach (var method in root.DescendantNodesAndSelf().OfType<MethodDeclarationSyntax>())
        {
            if (method.ParameterList.Parameters.Count > 0
                && method.ParameterList.Parameters[0].Modifiers.Any(SyntaxKind.ThisKeyword))
            {
                set.Add(method.Identifier.ValueText);
            }
        }

        return set;
    }

    private static bool TypeDeclaresMember(TypeDeclarationSyntax type, string name)
    {
        foreach (var member in type.Members)
        {
            switch (member)
            {
                case MethodDeclarationSyntax method when method.Identifier.ValueText == name:
                case PropertyDeclarationSyntax prop when prop.Identifier.ValueText == name:
                case EventDeclarationSyntax ev when ev.Identifier.ValueText == name:
                    return true;
                case BaseFieldDeclarationSyntax field
                    when field.Declaration.Variables.Any(v => v.Identifier.ValueText == name):
                    return true;
            }
        }

        return false;
    }

    private static bool IsSystemObjectMethod(string name) =>
        name is "ToString" or "Equals" or "GetHashCode" or "GetType" or "MemberwiseClone";

    /// <summary>
    /// 上下文关键字收成裸名字后可能换了含义：<c>value</c>（set/add/remove 的隐式形参）、
    /// <c>await</c>、<c>nameof</c>、<c>field</c>（C# 14 访问器里的后备字段）、<c>var</c>、
    /// <c>from</c>（查询表达式开头）……一律保留 <c>this.</c>。<c>_</c> 可能是弃元。
    /// </summary>
    private static bool IsContextual(string name) =>
        name is "_" or "value" or "field"
        || SyntaxFacts.GetContextualKeywordKind(name) != SyntaxKind.None;

    /// <summary>
    /// 方法体里写在类型位上的名字，以及点连名字最左边那一段里不是局部的（类型或命名空间）。
    /// 成员查找本来就先于外层类型，这里多挡一层：同名时保留 <c>this.</c>，读起来也不含糊。
    /// 局部按作用域另算，不在这里整方法挡掉。
    /// </summary>
    private static IEnumerable<string> TypeNames(SyntaxNode root, HashSet<string> locals)
    {
        foreach (var node in root.DescendantNodes())
        {
            switch (node)
            {
                case SimpleNameSyntax simple when SyntaxFacts.IsInTypeOnlyContext(simple):
                    yield return simple.Identifier.ValueText;
                    break;
                case IdentifierNameSyntax identifier
                    when identifier.Parent is MemberAccessExpressionSyntax access
                        && access.Expression == identifier
                        && !locals.Contains(identifier.Identifier.ValueText):
                    yield return identifier.Identifier.ValueText;
                    break;
                case IdentifierNameSyntax identifier
                    when identifier.Parent is QualifiedNameSyntax qualified
                        && qualified.Left == identifier:
                    yield return identifier.Identifier.ValueText;
                    break;
            }
        }
    }

    /// <summary>
    /// 每个局部类声明的名字与它的作用域节点。作用域取"不窄于 C# 真实作用域"的那一层。
    /// </summary>
    private static IEnumerable<(string Name, SyntaxNode Scope)> Declarations(SyntaxNode root)
    {
        foreach (var node in root.DescendantNodesAndSelf())
        {
            switch (node)
            {
                case VariableDeclaratorSyntax variable:
                    // 字段与事件字段也是 VariableDeclarator，但它们正是要访问的成员，不是遮挡。
                    if (variable.Parent?.Parent is FieldDeclarationSyntax or EventFieldDeclarationSyntax)
                    {
                        break;
                    }

                    yield return (variable.Identifier.ValueText, variable.Parent?.Parent switch
                    {
                        LocalDeclarationStatementSyntax statement => LocalScope(statement, root),
                        ForStatementSyntax or UsingStatementSyntax or FixedStatementSyntax =>
                            variable.Parent.Parent,
                        _ => root
                    });
                    break;
                case SingleVariableDesignationSyntax designation:
                    yield return (designation.Identifier.ValueText, LocalScope(designation, root));
                    break;
                case ForEachStatementSyntax loop:
                    yield return (loop.Identifier.ValueText, loop);
                    break;
                case CatchDeclarationSyntax { Identifier.ValueText.Length: > 0 } caught:
                    yield return (caught.Identifier.ValueText, caught.Parent ?? root);
                    break;
                case ParameterSyntax parameter:
                    yield return (parameter.Identifier.ValueText, ParameterOwner(parameter, root));
                    break;
                case TypeParameterSyntax typeParameter:
                    yield return (typeParameter.Identifier.ValueText, TypeParameterOwner(typeParameter, root));
                    break;
                case LocalFunctionStatementSyntax function:
                    yield return (function.Identifier.ValueText, LocalScope(function, root));
                    break;
                case FromClauseSyntax from:
                    yield return (from.Identifier.ValueText, root);
                    break;
                case LetClauseSyntax let:
                    yield return (let.Identifier.ValueText, root);
                    break;
                case JoinClauseSyntax join:
                    yield return (join.Identifier.ValueText, root);
                    break;
                case JoinIntoClauseSyntax into:
                    yield return (into.Identifier.ValueText, root);
                    break;
                case QueryContinuationSyntax continuation:
                    yield return (continuation.Identifier.ValueText, root);
                    break;
            }
        }
    }

    /// <summary>
    /// 局部声明语句、局部函数、模式/out 变量的作用域：最近的块；在 switch 段里则是整个 switch 块
    /// （C# 规定 switch 段里声明的局部在所有段里都可见）。表达式体 lambda、switch 表达式分支、
    /// catch 子句、成员声明本身也各自成一层。
    /// </summary>
    private static SyntaxNode LocalScope(SyntaxNode node, SyntaxNode root)
    {
        foreach (var ancestor in node.Ancestors())
        {
            switch (ancestor)
            {
                case BlockSyntax:
                case AnonymousFunctionExpressionSyntax:
                case ArrowExpressionClauseSyntax:
                case SwitchExpressionArmSyntax:
                case CatchClauseSyntax:
                case MemberDeclarationSyntax:
                    return ancestor;
                case SwitchSectionSyntax section:
                    return section.Parent ?? root;
            }

            if (ancestor == root)
            {
                return root;
            }
        }

        return root;
    }

    private static SyntaxNode ParameterOwner(ParameterSyntax parameter, SyntaxNode root)
    {
        foreach (var ancestor in parameter.Ancestors())
        {
            if (ancestor is AnonymousFunctionExpressionSyntax
                or LocalFunctionStatementSyntax
                or MemberDeclarationSyntax)
            {
                return ancestor;
            }

            if (ancestor == root)
            {
                return root;
            }
        }

        return root;
    }

    private static SyntaxNode TypeParameterOwner(TypeParameterSyntax parameter, SyntaxNode root)
    {
        foreach (var ancestor in parameter.Ancestors())
        {
            if (ancestor is LocalFunctionStatementSyntax or MemberDeclarationSyntax)
            {
                return ancestor;
            }

            if (ancestor == root)
            {
                return root;
            }
        }

        return root;
    }
}
