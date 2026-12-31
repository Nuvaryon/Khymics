using Khymics.Decompiler.Model;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 字段投影成属性后仍保留存储身份。类型外壳取得全部成员和访问器体后才能决定是否合并。
/// 只标记当前声明类型的字段，每层类型分别绑定，避免改写同名参数、局部、真实属性调用或其他类型的字段。
/// </summary>
internal static class BackingFieldAccess
{
    private const string Kind = "il2cpp.backing-field";

    public static IdentifierNameSyntax Reference(TypeKey? owner, FieldKey field, string name)
    {
        var id = SyntaxFactory.IdentifierName(name);
        if (field.Name is not ['<', ..] || owner is not { } current
            || CSharpNames.BackingProperty(field.Name) is null
            || !TypeKey.SameDefinition(current, field.DeclaringType)
            || !string.IsNullOrEmpty(current.Assembly) && !string.IsNullOrEmpty(field.DeclaringType.Assembly)
                && !TypeKey.SameAssemblyOrCoreLib(current.Assembly, field.DeclaringType.Assembly))
        {
            return id;
        }

        return id.WithAdditionalAnnotations(new SyntaxAnnotation(Kind, field.Name));
    }

    public static string? Field(SimpleNameSyntax name) =>
        name.HasAnnotations(Kind) ? name.GetAnnotations(Kind).First().Data : null;

    public static IEnumerable<IdentifierNameSyntax> References(SyntaxNode node) =>
        node.GetAnnotatedNodes(Kind).OfType<IdentifierNameSyntax>();

    public static bool NeedsStorage(IdentifierNameSyntax id, bool hasSetter, bool isStatic, string method)
    {
        ExpressionSyntax use = id.Parent is MemberAccessExpressionSyntax member && member.Name == id ? member : id;
        var self = isStatic || use is IdentifierNameSyntax or MemberAccessExpressionSyntax { Expression: ThisExpressionSyntax };
        while (use.Parent is ParenthesizedExpressionSyntax parentheses)
        {
            use = parentheses;
        }

        return use.Parent switch
        {
            ArgumentSyntax arg when !arg.RefKindKeyword.IsKind(SyntaxKind.None) => true,
            RefExpressionSyntax or PrefixUnaryExpressionSyntax { RawKind: (int)SyntaxKind.AddressOfExpression } => true,
            AssignmentExpressionSyntax assign when assign.Left == use => !hasSetter
                && !(self && method == (isStatic ? ".cctor" : ".ctor")
                    && assign.IsKind(SyntaxKind.SimpleAssignmentExpression)
                    && assign.Parent is not InitializerExpressionSyntax
                    && !assign.Ancestors().Any(node => node is AnonymousFunctionExpressionSyntax or LocalFunctionStatementSyntax)),
            PrefixUnaryExpressionSyntax prefix => !hasSetter
                && (prefix.IsKind(SyntaxKind.PreIncrementExpression) || prefix.IsKind(SyntaxKind.PreDecrementExpression)),
            PostfixUnaryExpressionSyntax postfix => !hasSetter
                && (postfix.IsKind(SyntaxKind.PostIncrementExpression) || postfix.IsKind(SyntaxKind.PostDecrementExpression)),
            _ => false
        };
    }

    public static TypeDeclarationSyntax Bind(TypeDeclarationSyntax type, IReadOnlyDictionary<string, string> properties)
    {
        var references = References(type);
        return type.ReplaceNodes(references, (id, _) =>
        {
            var field = Field(id)!;
            var bound = properties.TryGetValue(field, out var property)
                ? CSharpNames.Identifier(property, "Property")
                : CSharpNames.Identifier(field, "field");
            // 绑定之后移除身份注解，外层类型不再处理嵌套类型已绑定的成员。
            return id.Identifier.Text == bound
                ? id.WithoutAnnotations(Kind)
                : SyntaxFactory.IdentifierName(bound).WithTriviaFrom(id);
        });
    }
}
