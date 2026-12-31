using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>每个残留语法节点计一次。嵌套调用分别计数，字符串与注释不参与匹配。</summary>
public static class ExportResiduals
{
    public static void Count(SyntaxNode root, IDictionary<string, int> counts)
    {
        foreach (var node in root.DescendantNodesAndSelf())
        {
            var category = node switch
            {
                InvocationExpressionSyntax { Expression: MemberAccessExpressionSyntax access } call
                    when IsIntrinsic(access.Expression) => Classify(access.Name.Identifier.ValueText, call),
                GotoStatementSyntax { Expression: IdentifierNameSyntax target }
                    when target.Identifier.ValueText is ['B', >= '0' and <= '9', ..] => "goto B",
                VariableDeclaratorSyntax variable when variable.Identifier.ValueText == "__block" => "int __block",
                ThrowStatementSyntax { Expression: ObjectCreationExpressionSyntax creation }
                    when creation.Type.ToString() is "System.NotImplementedException" or "NotImplementedException"
                    && creation.ArgumentList?.Arguments.FirstOrDefault()?.Expression is LiteralExpressionSyntax literal
                    => MissingBody(literal.Token.ValueText),
                _ => null
            };
            if (category is not null)
            {
                counts[category] = counts.TryGetValue(category, out var previous) ? previous + 1 : 1;
            }
        }
    }

    private static bool IsIntrinsic(ExpressionSyntax receiver) => receiver switch
    {
        SimpleNameSyntax id => id.Identifier.ValueText == "Il2CppIntrinsics",
        AliasQualifiedNameSyntax alias => alias.Name.Identifier.ValueText == "Il2CppIntrinsics",
        MemberAccessExpressionSyntax member => member.Name.Identifier.ValueText == "Il2CppIntrinsics",
        _ => false
    };

    private static string Classify(string member, InvocationExpressionSyntax call)
    {
        if (call.ArgumentList.Arguments.FirstOrDefault()?.Expression is LiteralExpressionSyntax literal
            && literal.Token.ValueText is "call.unknown" or "call.indirect" or "load.unknown" or "store.unknown")
        {
            return literal.Token.ValueText;
        }

        return "Il2CppIntrinsics." + member;
    }

    private static string? MissingBody(string detail) =>
        detail.EndsWith(" 未反编译", StringComparison.Ordinal) ? "body.missing"
        : detail.EndsWith(" 未折回宿主方法", StringComparison.Ordinal) ? "stateMachine.unfolded"
        : null;
}
