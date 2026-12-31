using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 结构化树里每个语义表达式的先序迭代遍历（零递归、零嵌套 LINQ Concat，消除超深 if-else 链上的 O(D^2) 迭代器退化与栈溢出）：
/// 覆盖语句、条件、选择子、for 的初值 / 步进、foreach / using / catch 声明的局部。
/// </summary>
public static class StructuredExpressionWalk
{
    private readonly record struct WalkItem(StructuredStatement? Statement, SemanticExpression? Expression, SemanticStatement? SemanticStmt);

    public static IEnumerable<SemanticExpression> All(StructuredStatement statement)
    {
        ArgumentNullException.ThrowIfNull(statement);
        var stack = new Stack<WalkItem>();
        stack.Push(new WalkItem(statement, null, null));
        while (stack.TryPop(out var item))
        {
            if (item.Expression is { } expr)
            {
                foreach (var node in SemanticExpressionWalk.All(expr))
                {
                    yield return node;
                }

                continue;
            }

            if (item.SemanticStmt is { } semStmt)
            {
                foreach (var node in SemanticExpressionWalk.All(semStmt))
                {
                    yield return node;
                }

                continue;
            }

            PushChildrenForExpressions(stack, item.Statement!);
        }
    }

    /// <summary>
    /// 结构化树直接持有的语义表达式根（不展开每个根的子表达式）：供 <see cref="SemanticExpressionWalk.Children"/> 在
    /// <see cref="SemanticExpression.Lambda.StructuredBody"/> 已存在时使用。
    /// </summary>
    public static IEnumerable<SemanticExpression> DirectRoots(StructuredStatement statement)
    {
        ArgumentNullException.ThrowIfNull(statement);
        var stack = new Stack<WalkItem>();
        stack.Push(new WalkItem(statement, null, null));
        while (stack.TryPop(out var item))
        {
            if (item.Expression is { } expr)
            {
                yield return expr;
                continue;
            }

            if (item.SemanticStmt is { } semStmt)
            {
                foreach (var root in SemanticExpressionWalk.Roots(semStmt))
                {
                    yield return root;
                }

                continue;
            }

            PushChildrenForExpressions(stack, item.Statement!);
        }
    }

    /// <summary>
    /// 和 <see cref="All"/> 一样，只是不进 lambda 的体（<see cref="SemanticExpressionWalk.Evaluated(SemanticExpression?)"/>）。
    /// </summary>
    public static IEnumerable<SemanticExpression> Evaluated(StructuredStatement statement)
    {
        ArgumentNullException.ThrowIfNull(statement);
        var stack = new Stack<WalkItem>();
        stack.Push(new WalkItem(statement, null, null));
        while (stack.TryPop(out var item))
        {
            if (item.Expression is { } expr)
            {
                foreach (var node in SemanticExpressionWalk.Evaluated(expr))
                {
                    yield return node;
                }

                continue;
            }

            if (item.SemanticStmt is { } semStmt)
            {
                foreach (var node in SemanticExpressionWalk.Evaluated(semStmt))
                {
                    yield return node;
                }

                continue;
            }

            PushChildrenForExpressions(stack, item.Statement!);
        }
    }

    /// <summary>结构化树里的每一句语义语句（含 for 的初值和步进），先序迭代返回。</summary>
    public static IEnumerable<SemanticStatement> Semantics(StructuredStatement statement)
    {
        ArgumentNullException.ThrowIfNull(statement);
        var stack = new Stack<(StructuredStatement? Stmt, SemanticStatement? Sem)>();
        stack.Push((statement, null));
        while (stack.TryPop(out var item))
        {
            if (item.Sem is { } sem)
            {
                yield return sem;
                continue;
            }

            switch (item.Stmt)
            {
                case StructuredStatement.Semantic semantic:
                    yield return semantic.Statement;
                    break;
                case StructuredStatement.Block block:
                    for (var i = block.Statements.Length - 1; i >= 0; i--)
                    {
                        stack.Push((block.Statements[i], null));
                    }

                    break;
                case StructuredStatement.If branch:
                    if (branch.Else is { } otherwise)
                    {
                        stack.Push((otherwise, null));
                    }

                    stack.Push((branch.Then, null));
                    break;
                case StructuredStatement.While loop:
                    stack.Push((loop.Body, null));
                    break;
                case StructuredStatement.DoWhile loop:
                    stack.Push((loop.Body, null));
                    break;
                case StructuredStatement.For loop:
                    stack.Push((loop.Body, null));
                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        for (var i = loop.ExtraIterators.Length - 1; i >= 0; i--)
                        {
                            stack.Push((null, loop.ExtraIterators[i]));
                        }
                    }

                    stack.Push((null, loop.Iterator));
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        for (var i = loop.ExtraInitializers.Length - 1; i >= 0; i--)
                        {
                            stack.Push((null, loop.ExtraInitializers[i]));
                        }
                    }

                    stack.Push((null, loop.Initializer));
                    break;
                case StructuredStatement.ForEach loop:
                    stack.Push((loop.Body, null));
                    break;
                case StructuredStatement.Using scope:
                    stack.Push((scope.Body, null));
                    break;
                case StructuredStatement.Switch selection:
                    stack.Push((selection.Default, null));
                    for (var i = selection.Cases.Length - 1; i >= 0; i--)
                    {
                        stack.Push((selection.Cases[i].Body, null));
                    }

                    break;
                case StructuredStatement.Try guarded:
                    if (guarded.EffectiveFinally is { } fin)
                    {
                        stack.Push((fin, null));
                    }

                    var catches = guarded.AllCatches();
                    if (catches is IReadOnlyList<StructuredStatement.CatchClause> catchList)
                    {
                        for (var i = catchList.Count - 1; i >= 0; i--)
                        {
                            stack.Push((catchList[i].Body, null));
                        }
                    }
                    else
                    {
                        var materialized = catches.ToArray();
                        for (var i = materialized.Length - 1; i >= 0; i--)
                        {
                            stack.Push((materialized[i].Body, null));
                        }
                    }

                    stack.Push((guarded.Body, null));
                    break;
            }
        }
    }

    /// <summary>每个局部编号在 <paramref name="statement"/> 里出现的次数（读写都算）。</summary>
    public static Dictionary<int, int> CountLocals(StructuredStatement statement)
    {
        var counts = new Dictionary<int, int>();
        foreach (var expression in All(statement))
        {
            if (expression is SemanticExpression.Local local)
            {
                counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
            }
        }

        return counts;
    }

    private static void PushChildrenForExpressions(Stack<WalkItem> stack, StructuredStatement statement)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                stack.Push(new WalkItem(null, null, semantic.Statement));
                break;
            case StructuredStatement.Block block:
                for (var i = block.Statements.Length - 1; i >= 0; i--)
                {
                    stack.Push(new WalkItem(block.Statements[i], null, null));
                }

                break;
            case StructuredStatement.If branch:
                if (branch.Else is { } otherwise)
                {
                    stack.Push(new WalkItem(otherwise, null, null));
                }

                stack.Push(new WalkItem(branch.Then, null, null));
                stack.Push(new WalkItem(null, branch.Condition, null));
                break;
            case StructuredStatement.While loop:
                stack.Push(new WalkItem(loop.Body, null, null));
                stack.Push(new WalkItem(null, loop.Condition, null));
                break;
            case StructuredStatement.DoWhile loop:
                stack.Push(new WalkItem(null, loop.Condition, null));
                stack.Push(new WalkItem(loop.Body, null, null));
                break;
            case StructuredStatement.For loop:
                stack.Push(new WalkItem(loop.Body, null, null));
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    for (var i = loop.ExtraIterators.Length - 1; i >= 0; i--)
                    {
                        stack.Push(new WalkItem(null, null, loop.ExtraIterators[i]));
                    }
                }

                stack.Push(new WalkItem(null, null, loop.Iterator));
                stack.Push(new WalkItem(null, loop.Condition, null));
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    for (var i = loop.ExtraInitializers.Length - 1; i >= 0; i--)
                    {
                        stack.Push(new WalkItem(null, null, loop.ExtraInitializers[i]));
                    }
                }

                stack.Push(new WalkItem(null, null, loop.Initializer));
                break;
            case StructuredStatement.ForEach loop:
                stack.Push(new WalkItem(loop.Body, null, null));
                stack.Push(new WalkItem(null, loop.Collection, null));
                if (loop.Item is { } item)
                {
                    stack.Push(new WalkItem(null, item, null));
                }

                break;
            case StructuredStatement.Using scope:
                stack.Push(new WalkItem(scope.Body, null, null));
                stack.Push(new WalkItem(null, scope.Initializer, null));
                stack.Push(new WalkItem(null, scope.Resource, null));
                break;
            case StructuredStatement.GotoCase { CaseValue: { } label }:
                stack.Push(new WalkItem(null, label, null));
                break;
            case StructuredStatement.Switch selection:
                stack.Push(new WalkItem(selection.Default, null, null));
                for (var i = selection.Cases.Length - 1; i >= 0; i--)
                {
                    var switchCase = selection.Cases[i];
                    stack.Push(new WalkItem(switchCase.Body, null, null));
                    for (var m = switchCase.Matches.Length - 1; m >= 0; m--)
                    {
                        stack.Push(new WalkItem(null, switchCase.Matches[m], null));
                    }
                }

                stack.Push(new WalkItem(null, selection.Selector, null));
                break;
            case StructuredStatement.Try guarded:
                if (guarded.EffectiveFinally is { } fin)
                {
                    stack.Push(new WalkItem(fin, null, null));
                }

                var catches = guarded.AllCatches().ToArray();
                for (var i = catches.Length - 1; i >= 0; i--)
                {
                    var clause = catches[i];
                    stack.Push(new WalkItem(clause.Body, null, null));
                    if (clause.Filter is { } f)
                    {
                        stack.Push(new WalkItem(null, f, null));
                    }

                    if (clause.Exception is { } ex)
                    {
                        stack.Push(new WalkItem(null, ex, null));
                    }
                }

                stack.Push(new WalkItem(guarded.Body, null, null));
                break;
        }
    }
}
