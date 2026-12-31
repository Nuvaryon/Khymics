using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 方法体的末尾按 C# 规则够不够得到。机器码里每条走到末尾的路都有 <c>ret</c>，反编译出来却够得到末尾，只能是那条路停在一个不返回的调用上
/// （<c>ExceptionDispatchInfo.Capture(e).Throw();</c>，C# 不知道它不返回，CS0161）。末尾补一句 <c>throw null;</c> 表明到不了，运行时也确实到不了。
/// </summary>
internal static class CSharpReachability
{
    /// <summary>方法体（自己，不算 lambda）里有带值的 return（或签名已知返回非 void 且含 throw 路径），末尾却够得到：补一句 throw。</summary>
    public static BlockSyntax Terminated(BlockSyntax body, bool returnsNonVoid = false)
    {
        var returnsValue = OwnStatements(body).Any(statement => statement is ReturnStatementSyntax { Expression: not null });
        var hasThrowOnlyNonVoid = returnsNonVoid
            && OwnStatements(body).Any(statement => statement is ThrowStatementSyntax);
        if ((!returnsValue && !hasThrowOnlyNonVoid)
            || OwnStatements(body).Any(statement => statement is YieldStatementSyntax)
            || !EndReachable(body))
        {
            return body;
        }

        return body.AddStatements(SyntaxFactory.ThrowStatement(SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression)));
    }

    private static IEnumerable<SyntaxNode> OwnStatements(SyntaxNode node) =>
        node.DescendantNodes(child => child is not (AnonymousFunctionExpressionSyntax or LocalFunctionStatementSyntax));

    private static bool EndReachable(StatementSyntax statement) =>
        statement switch
        {
            BlockSyntax block => BlockEnd(block),
            ReturnStatementSyntax or ThrowStatementSyntax or GotoStatementSyntax or BreakStatementSyntax or ContinueStatementSyntax => false,
            YieldStatementSyntax yield => yield.IsKind(SyntaxKind.YieldReturnStatement),
            IfStatementSyntax conditional => conditional.Else is null || EndReachable(conditional.Statement) || EndReachable(conditional.Else.Statement),
            WhileStatementSyntax loop => !IsTrue(loop.Condition) || HasBreak(loop.Statement),
            DoStatementSyntax loop => !IsTrue(loop.Condition) || HasBreak(loop.Statement),
            ForStatementSyntax loop => loop.Condition is not null && !IsTrue(loop.Condition) || HasBreak(loop.Statement),
            SwitchStatementSyntax selection => SwitchEnd(selection),
            TryStatementSyntax guarded => TryEnd(guarded),
            UsingStatementSyntax scope => EndReachable(scope.Statement),
            LockStatementSyntax scope => EndReachable(scope.Statement),
            FixedStatementSyntax scope => EndReachable(scope.Statement),
            CheckedStatementSyntax scope => EndReachable(scope.Block),
            UnsafeStatementSyntax scope => EndReachable(scope.Block),
            LabeledStatementSyntax labeled => EndReachable(labeled.Statement),
            _ => true
        };

    private static bool BlockEnd(BlockSyntax block)
    {
        var reachable = true;
        foreach (var statement in block.Statements)
        {
            // goto 到得了标号。
            reachable = (reachable || statement is LabeledStatementSyntax) && EndReachable(statement);
        }

        return reachable;
    }

    private static bool SwitchEnd(SwitchStatementSyntax selection)
    {
        var hasDefault = selection.Sections.SelectMany(section => section.Labels).Any(label => label is DefaultSwitchLabelSyntax);
        return !hasDefault
            || selection.Sections.Any(section =>
                section.Statements.Any(HasBreakOrSelf)
                || BlockEnd(SyntaxFactory.Block(section.Statements)));

        static bool HasBreakOrSelf(StatementSyntax statement) => statement is BreakStatementSyntax || HasBreak(statement);
    }

    private static bool TryEnd(TryStatementSyntax guarded)
    {
        if (guarded.Finally is { } last && !EndReachable(last.Block))
        {
            return false;
        }

        return EndReachable(guarded.Block) || guarded.Catches.Any(handler => EndReachable(handler.Block));
    }

    private static bool IsTrue(ExpressionSyntax condition) => condition.IsKind(SyntaxKind.TrueLiteralExpression);

    /// <summary>这条语句里有跳出它外面那层循环 / switch 的 break：里面又套的循环、switch 自己接住的不算。</summary>
    private static bool HasBreak(StatementSyntax statement) =>
        statement.DescendantNodesAndSelf(child => child == statement
                || child is not (WhileStatementSyntax or DoStatementSyntax or ForStatementSyntax or CommonForEachStatementSyntax or SwitchStatementSyntax or AnonymousFunctionExpressionSyntax or LocalFunctionStatementSyntax))
            .Any(node => node is BreakStatementSyntax);
}
