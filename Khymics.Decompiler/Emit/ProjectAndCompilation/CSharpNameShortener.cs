using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 把类型、静态成员和实例成员的写法收回到源码的样子。
///
/// 定型信息里只有全名，所以发射端一律写全名，于是每一行都是
/// <c>GameAnalyticsSDK.Events.GA_SpecialEvents._pauseDurationCrit = 0f;</c>——源码里这句是
/// <c>_pauseDurationCrit = 0f;</c>。实例成员同样：表达式发射一律带 <c>this.</c>，源码里
/// 没遮挡时写的是裸名字。C# 的名字查找本来就从当前命名空间往外找，所以凡是被
/// 当前命名空间（或它的任一外层）覆盖的前缀都能省掉，不用加 using，也不改变解析结果。
///
/// 判断"能省"的前提是这个文件自洽：导出的单方法文件里，除了宿主类型就只有桩，谁都能数得清。
/// 所以省之前先按文件里真实存在的命名空间与类型检查一遍会不会被更内层的同名东西截走。
/// 实例成员的 <c>this.</c> 交给 <see cref="CSharpThisQualifier"/>：同名局部 / 形参 / out 变量在作用域内就不能省。
/// </summary>
internal sealed class CSharpNameShortener : CSharpSyntaxRewriter
{
    private readonly string[] _enclosing;
    private readonly HashSet<string> _types;
    private readonly HashSet<string> _namespaces;
    private readonly HashSet<string> _shadowing;
    private readonly string? _selfType;
    private readonly string[] _selfParameters;
    private readonly HashSet<string> _ownMembers;
    private readonly HashSet<string> _ownNestedTypes;
    private readonly Func<string, bool>? _isInheritedMember;

    private CSharpNameShortener(
        string currentNamespace,
        IEnumerable<string> types,
        IEnumerable<string> namespaces,
        IEnumerable<string> shadowing,
        string? selfType,
        IEnumerable<string> selfParameters,
        IEnumerable<string> ownMembers,
        IEnumerable<string> ownNestedTypes,
        Func<string, bool>? isInheritedMember)
    {
        _enclosing = [.. Chain(currentNamespace)];
        _types = [.. types];
        _namespaces = [.. namespaces];
        _shadowing = [.. shadowing];
        _selfType = selfType;
        _selfParameters = [.. selfParameters];
        _ownMembers = [.. ownMembers];
        _ownNestedTypes = [.. ownNestedTypes];
        _isInheritedMember = isInheritedMember;
    }

    /// <summary>
    /// <paramref name="types"/> 与 <paramref name="namespaces"/> 是这个文件里真实声明过的
    /// 类型全名与命名空间，<paramref name="selfType"/> 是宿主类型的短名（它的静态成员可以
    /// 连类型名一起省掉）。
    ///
    /// 只有声明在本文件里的类型才省前缀。别的名字（引用不到的外部类型）省掉之后未必还指向
    /// 同一个东西——<c>UnityEngine.Object</c> 省成 <c>Object</c>，在 <c>using System;</c> 之下
    /// 就变成了 <c>System.Object</c>。
    /// </summary>
    public static TNode Shorten<TNode>(
        TNode node,
        string currentNamespace,
        IEnumerable<string> types,
        IEnumerable<string> namespaces,
        string? selfType,
        Func<string, bool>? isInheritedMember = null)
        where TNode : SyntaxNode
    {
        ArgumentNullException.ThrowIfNull(node);
        var selfDeclaration = node.DescendantNodesAndSelf()
            .OfType<TypeDeclarationSyntax>()
            .FirstOrDefault(declaration => declaration.Identifier.ValueText == selfType);
        var (ownMembers, ownNestedTypes) = CollectOwnMembers(selfDeclaration);
        var shortener = new CSharpNameShortener(
            currentNamespace,
            types,
            namespaces,
            LocalNames(node),
            selfType,
            selfDeclaration?.TypeParameterList?.Parameters.Select(parameter => parameter.Identifier.ValueText) ?? [],
            ownMembers,
            ownNestedTypes,
            isInheritedMember);
        return CSharpThisQualifier.OmitRedundant((TNode)shortener.Visit(node)!);
    }

    private static (HashSet<string> Members, HashSet<string> NestedTypes) CollectOwnMembers(TypeDeclarationSyntax? selfDeclaration)
    {
        var members = new HashSet<string>(StringComparer.Ordinal);
        var nested = new HashSet<string>(StringComparer.Ordinal);
        if (selfDeclaration is null)
        {
            return (members, nested);
        }

        foreach (var member in selfDeclaration.Members)
        {
            switch (member)
            {
                case BaseFieldDeclarationSyntax field:
                    foreach (var variable in field.Declaration.Variables)
                    {
                        members.Add(variable.Identifier.ValueText);
                    }

                    break;
                case PropertyDeclarationSyntax property:
                    members.Add(property.Identifier.ValueText);
                    break;
                case MethodDeclarationSyntax method:
                    members.Add(method.Identifier.ValueText);
                    break;
                case EventDeclarationSyntax @event:
                    members.Add(@event.Identifier.ValueText);
                    break;
                case BaseTypeDeclarationSyntax nestedType:
                    members.Add(nestedType.Identifier.ValueText);
                    nested.Add(nestedType.Identifier.ValueText);
                    break;
                case DelegateDeclarationSyntax nestedDelegate:
                    members.Add(nestedDelegate.Identifier.ValueText);
                    nested.Add(nestedDelegate.Identifier.ValueText);
                    break;
            }
        }

        return (members, nested);
    }

    /// <summary>
    /// 方法里声明的局部、形参与 out 变量名。宿主类型的静态成员省掉类型名、实例成员省掉
    /// <c>this.</c> 之后都要和它们抢同一个标识符，撞上就不能省——那会静悄悄地指到另一个东西上。
    /// </summary>
    /// <remarks>
    /// 字段声明用的也是 VariableDeclarator，但字段正是要省掉类型名去访问的那个东西，
    /// 把它当遮挡就一处都省不掉了，所以只认局部类声明（含 for/using 变量、catch 变量、
    /// 局部函数、<c>out Vector3 transform</c> / <c>is Foo x</c>）。
    /// </remarks>
    private static IEnumerable<string> LocalNames(SyntaxNode node) =>
        CSharpThisQualifier.DeclaredNames(node);

    /// <summary>当前命名空间及其各级外层，由内到外；最后一项是全局命名空间。</summary>
    private static IEnumerable<string> Chain(string current)
    {
        var value = current ?? string.Empty;
        while (value.Length > 0)
        {
            yield return value;
            var dot = value.LastIndexOf('.');
            value = dot < 0 ? string.Empty : value[..dot];
        }

        yield return string.Empty;
    }

    /// <summary>
    /// 类型位上的限定名。整段一起看：<c>A.B.C</c> 里能省的是最长的那个外层前缀，
    /// 自底向上逐段省会先把 <c>A.B</c> 省成 <c>B</c>，反而离源码更远。
    /// </summary>
    public override SyntaxNode? VisitQualifiedName(QualifiedNameSyntax node)
    {
        if (Dotted(node) is not { } text)
        {
            return base.VisitQualifiedName(node);
        }

        return Shortened(text, SyntaxFacts.IsInNamespaceOrTypeContext(node)) is { } shorter
            && SyntaxFactory.ParseTypeName(shorter) is NameSyntax parsedName
                ? parsedName.WithTriviaFrom(node)
                : node;
    }

    public override SyntaxNode? VisitMemberAccessExpression(MemberAccessExpressionSyntax node)
    {
        if (Dotted(node) is not { } text)
        {
            return base.VisitMemberAccessExpression(node);
        }

        // 局部和类型同名时（`T other = value as T` 常被命名成 T），
        // `other.field` 的语法和 `T.staticField` 一样。左边是局部就不能按类型前缀省，
        // 否则两次字段比较会收成 Equals(field, field)。
        if (IsShadowedReceiver(text))
        {
            return base.VisitMemberAccessExpression(node);
        }

        // 静态成员访问链在语法上与限定名同形，能省的前缀也是同一个。
        var shorter = Shortened(text, isTypeContext: false) ?? text;

        // 宿主类型自己的静态成员：源码里写的就是裸名字。命名空间前缀省掉之后剩下
        // <c>宿主类型.成员</c>，再省一步就到源码的写法；有同名局部时不能省。
        // 后面还接着成员访问（<c>宿主类型.queue.Clear</c>）也一样：简单名查找只决定第一段绑到谁，
        // 第一段没被局部遮挡，省掉类型名之后仍是宿主类型的那个成员。
        var bare = false;
        if (_selfType is { } self && shorter.StartsWith(self + ".", StringComparison.Ordinal))
        {
            var member = shorter[(self.Length + 1)..];
            var dot = member.IndexOf('.', StringComparison.Ordinal);
            if (!_shadowing.Contains(dot < 0 ? member : member[..dot]))
            {
                shorter = member;
                bare = true;
            }
        }

        // 若未剥到宿主成员本身（bare == false），且缩短后首段撞上宿主自身/继承成员（含 _selfType 同名成员），则不可缩短。
        if (!bare && shorter != text)
        {
            var dot = shorter.IndexOf('.', StringComparison.Ordinal);
            var head = dot < 0 ? shorter : shorter[..dot];
            if (_ownMembers.Contains(head) || _isInheritedMember?.Invoke(head) == true)
            {
                shorter = text;
            }
        }

        // 点连名字是按宿主的泛型实例拼的（实参表没进名字）：只有省到裸成员才成立。省不到（同名局部遮挡）时照原样留着，
        // 重新解析这串名字会把实参表丢掉（`MonoSingleton._instance`，CS0305）。
        if (!bare && node.Expression.DescendantNodesAndSelf().OfType<GenericNameSyntax>().Any())
        {
            return node;
        }

        return shorter == text
            ? node
            : SyntaxFactory.ParseExpression(shorter).WithTriviaFrom(node);
    }

    /// <summary>
    /// 省掉最长的可省前缀后的写法；没有可省的返回 null。
    ///
    /// 先切出这串点连名字里的类型部分（必须是本文件声明过的类型，否则不动），再省掉它的命名
    /// 空间前缀：前缀得正是当前命名空间或它的某个外层，而且从当前命名空间往外找剩下的第一段
    /// 时不会先撞上同名的东西。剩下的成员访问原样接回去。
    /// </summary>
    private string? Shortened(string text, bool isTypeContext)
    {
        if (DeclaredTypePrefix(text) is not { } type)
        {
            return null;
        }

        var members = text[type.Length..];
        foreach (var (prefix, index) in _enclosing.Select((value, index) => (value, index)))
        {
            if (prefix.Length == 0
                || !type.StartsWith(prefix + ".", StringComparison.Ordinal))
            {
                continue;
            }

            var rest = type[(prefix.Length + 1)..];
            var dot = rest.IndexOf('.', StringComparison.Ordinal);
            var head = dot < 0 ? rest : rest[..dot];
            return Resolvable(head, index, isTypeContext) ? rest + members : null;
        }

        return null;
    }

    /// <summary>
    /// 这串点连名字里最长的、本文件声明过的类型全名前缀；没有就是 null。<c>A.B.C.field</c>
    /// 里类型是 <c>A.B.C</c>，<c>field</c> 是成员；<c>A.B.Outer.Inner</c> 里嵌套类型整段都是类型。
    /// </summary>
    private string? DeclaredTypePrefix(string text)
    {
        var candidate = text;
        while (true)
        {
            if (_types.Contains(candidate))
            {
                return candidate;
            }

            var dot = candidate.LastIndexOf('.');
            if (dot < 0)
            {
                return null;
            }

            candidate = candidate[..dot];
        }
    }

    /// <summary>
    /// 从当前命名空间往外找 <paramref name="head"/>，会不会在到达第 <paramref name="level"/> 级
    /// 之前先撞上同名的东西。撞上就说明这个前缀省不掉——省了会静悄悄指向别处。
    /// </summary>
    private bool Resolvable(string head, int level, bool isTypeContext)
    {
        for (var inner = 0; inner < level; inner++)
        {
            var scope = _enclosing[inner];
            var candidate = scope.Length == 0 ? head : $"{scope}.{head}";
            if (_types.Contains(candidate) || _namespaces.Contains(candidate))
            {
                return false;
            }
        }

        if (_shadowing.Contains(head) || _selfParameters.Contains(head))
        {
            return false;
        }

        if (isTypeContext)
        {
            return !_ownNestedTypes.Contains(head);
        }

        return head == _selfType
            || (!_ownMembers.Contains(head) && _isInheritedMember?.Invoke(head) != true);
    }

    /// <summary>
    /// 点连名字的第一段是局部、形参或 out 变量。那是实例接收者，不是类型名。
    /// </summary>
    private bool IsShadowedReceiver(string dotted)
    {
        var dot = dotted.IndexOf('.');
        var head = dot < 0 ? dotted : dotted[..dot];
        return _shadowing.Contains(head);
    }

    private string? Dotted(SyntaxNode node) => Dotted(node, _selfType, _selfParameters);

    /// <summary>纯由标识符点连起来的名字；含调用、下标、泛型等就不是，返回 null。</summary>
    private static string? Dotted(SyntaxNode node, string? self, string[] selfParameters) => node switch
    {
        IdentifierNameSyntax identifier => identifier.Identifier.ValueText,
        // 右边是泛型名（`KNC.EventCenterMgr.Registerations<T>` 或 `Ns.MyBox<object>`）时只拼标识符会把实参表丢掉：
        // 在类型位置（`VisitQualifiedName`）绝不剥离 `<object>`（防 CS0305）；静态成员访问的 `<T>` 仅由下方 `OwnInstance` 处理。
        QualifiedNameSyntax { Right: IdentifierNameSyntax right } qualified => Dotted(qualified.Left, self, selfParameters) is { } left
            ? $"{left}.{right.Identifier.ValueText}"
            : null,
        MemberAccessExpressionSyntax
        {
            RawKind: (int)SyntaxKind.SimpleMemberAccessExpression,
            Name: IdentifierNameSyntax member
        } access => (Dotted(access.Expression, self, selfParameters) ?? OwnInstance(access.Expression, self, selfParameters)) is { } target
            ? $"{target}.{member.Identifier.ValueText}"
            : null,
        _ => null
    };

    /// <summary>
    /// 成员访问的接收者是宿主类型按自己的类型形参写出来的实例（泛型类 <c>MonoSingleton&lt;T&gt;</c> 里的 <c>MonoSingleton&lt;T&gt;._instance</c>）：
    /// 类体里裸名字 <c>_instance</c> 指的就是它，按宿主名点连。实参不是自己那几个形参的（<c>MonoSingleton&lt;int&gt;._instance</c>）是另一个实例，不动。
    /// 只用在接收者上：类型位上的 <c>MonoSingleton&lt;T&gt;</c> 省不得实参表。
    /// </summary>
    private static string? OwnInstance(SyntaxNode receiver, string? self, string[] selfParameters)
    {
        var (prefix, generic) = receiver switch
        {
            QualifiedNameSyntax { Right: GenericNameSyntax named } qualified => (Dotted(qualified.Left, self, selfParameters), named),
            // 表达式位上解析出来的同一串名字是成员访问（重新解析过的语句）。
            MemberAccessExpressionSyntax { RawKind: (int)SyntaxKind.SimpleMemberAccessExpression, Name: GenericNameSyntax named } access =>
                (Dotted(access.Expression, self, selfParameters), named),
            GenericNameSyntax named => (string.Empty, named),
            _ => (null, null)
        };
        if (prefix is null
            || generic is null
            || selfParameters.Length == 0
            || generic.Identifier.ValueText != self
            || generic.TypeArgumentList.Arguments.Count != selfParameters.Length
            || !generic.TypeArgumentList.Arguments
                .Select((argument, index) => argument is IdentifierNameSyntax name && name.Identifier.ValueText == selfParameters[index])
                .All(same => same))
        {
            return null;
        }

        return prefix.Length == 0 ? generic.Identifier.ValueText : $"{prefix}.{generic.Identifier.ValueText}";
    }

    private static bool IsObject(TypeSyntax argument) =>
        argument is PredefinedTypeSyntax { Keyword.RawKind: (int)SyntaxKind.ObjectKeyword };
}
