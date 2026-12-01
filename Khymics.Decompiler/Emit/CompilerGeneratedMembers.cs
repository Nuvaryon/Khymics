using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 编译器生成成员（显示类、状态机、<c>&lt;&gt;c</c>、b__ / g__ 方法）的「按引用保留」。
///
/// 是否输出不由名字谓词决定，而由折叠之后产出的代码决定：外壳先把它们全部发出并标记，
/// 整棵类型发射完后，只保留被未标记代码（或已保留的标记成员）引用到的那些，到不动点。
/// 折叠成功的闭包不再有引用，随之消失；折叠失败而代码还在引用的，类型与方法照实声明，
/// 至少让输出可以编译（CS0426 / CS0117 一族）。
/// </summary>
internal static class CompilerGeneratedMembers
{
    private static readonly SyntaxAnnotation Generated = new("il2cpp.compilerGenerated");

    public static TNode Mark<TNode>(TNode node)
        where TNode : SyntaxNode =>
        node.WithAdditionalAnnotations(Generated);

    public static TDeclaration Prune<TDeclaration>(
        TDeclaration root,
        IReadOnlySet<string>? externallyReferenced = null)
        where TDeclaration : MemberDeclarationSyntax
    {
        var marked = root.GetAnnotatedNodes(Generated)
            .OfType<MemberDeclarationSyntax>()
            .ToList();
        if (marked.Count == 0)
        {
            return root;
        }

        var markedSet = new HashSet<SyntaxNode>(marked);
        var kept = new HashSet<SyntaxNode>();
        // 被引用的标识符：未标记代码里出现的、其它兄弟/派生类型外部引用的，加上已保留标记成员里出现的（不含其内部尚未保留的标记成员）。
        var referenced = externallyReferenced is null
            ? new HashSet<string>(StringComparer.Ordinal)
            : new HashSet<string>(externallyReferenced, StringComparer.Ordinal);
        Collect(root, markedSet, referenced);
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var member in marked)
            {
                if (kept.Contains(member) || !IsReachable(member, markedSet, kept))
                {
                    continue;
                }

                if (DeclaredNames(member).Any(referenced.Contains))
                {
                    kept.Add(member);
                    Collect(member, markedSet, referenced);
                    changed = true;
                }
            }
        }

        var doomed = marked
            .Where(member => !kept.Contains(member) && IsReachable(member, markedSet, kept))
            .ToList();
        return doomed.Count == 0
            ? root
            : root.RemoveNodes(doomed, SyntaxRemoveOptions.KeepNoTrivia)!;
    }

    /// <summary>祖先里的标记成员都已保留（没有祖先标记成员时当然可达）。</summary>
    private static bool IsReachable(SyntaxNode member, HashSet<SyntaxNode> marked, HashSet<SyntaxNode> kept)
    {
        for (var ancestor = member.Parent; ancestor is not null; ancestor = ancestor.Parent)
        {
            if (marked.Contains(ancestor) && !kept.Contains(ancestor))
            {
                return false;
            }
        }

        return true;
    }

    private static IEnumerable<string> DeclaredNames(SyntaxNode member) =>
        member switch
        {
            BaseTypeDeclarationSyntax type => [type.Identifier.ValueText],
            DelegateDeclarationSyntax @delegate => [@delegate.Identifier.ValueText],
            MethodDeclarationSyntax method => [method.Identifier.ValueText],
            BaseFieldDeclarationSyntax field => field.Declaration.Variables.Select(v => v.Identifier.ValueText),
            PropertyDeclarationSyntax property => [property.Identifier.ValueText],
            EventDeclarationSyntax @event => [@event.Identifier.ValueText],
            _ => []
        };

    /// <summary>收集 <paramref name="node"/> 子树里的标识符，不进入标记成员（它们保留时再各自收集）。</summary>
    private static void Collect(SyntaxNode node, HashSet<SyntaxNode> marked, HashSet<string> identifiers)
    {
        foreach (var child in node.ChildNodesAndTokens())
        {
            if (child.IsToken)
            {
                if (child.AsToken().IsKind(SyntaxKind.IdentifierToken))
                {
                    identifiers.Add(child.AsToken().ValueText);
                }

                continue;
            }

            var childNode = child.AsNode()!;
            if (marked.Contains(childNode))
            {
                continue;
            }

            Collect(childNode, marked, identifiers);
        }
    }
}
