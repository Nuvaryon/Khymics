using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 结构化树里每个语义表达式的先序遍历（语句、条件、选择子、for 的初值 / 步进、foreach / using / catch 声明的局部）。
/// 「这个局部在整个体里出现几次」这类问题各写一份容易漏掉某种语句。
/// </summary>
public static class StructuredExpressionWalk
{
    public static IEnumerable<SemanticExpression> All(StructuredStatement statement)
    {
        ArgumentNullException.ThrowIfNull(statement);
        return statement switch
        {
            StructuredStatement.Semantic semantic => SemanticExpressionWalk.All(semantic.Statement),
            StructuredStatement.Block block => block.Statements.SelectMany(All),
            StructuredStatement.If branch =>
                SemanticExpressionWalk.All(branch.Condition)
                    .Concat(All(branch.Then))
                    .Concat(branch.Else is { } otherwise ? All(otherwise) : []),
            StructuredStatement.While loop =>
                SemanticExpressionWalk.All(loop.Condition).Concat(All(loop.Body)),
            StructuredStatement.DoWhile loop =>
                All(loop.Body).Concat(SemanticExpressionWalk.All(loop.Condition)),
            StructuredStatement.For loop =>
                SemanticExpressionWalk.All(loop.Initializer)
                    .Concat(loop.ExtraInitializers.IsDefaultOrEmpty ? [] : loop.ExtraInitializers.SelectMany(SemanticExpressionWalk.All))
                    .Concat(SemanticExpressionWalk.All(loop.Condition))
                    .Concat(SemanticExpressionWalk.All(loop.Iterator))
                    .Concat(loop.ExtraIterators.IsDefaultOrEmpty ? [] : loop.ExtraIterators.SelectMany(SemanticExpressionWalk.All))
                    .Concat(All(loop.Body)),
            StructuredStatement.ForEach loop =>
                SemanticExpressionWalk.All(loop.Item)
                    .Concat(SemanticExpressionWalk.All(loop.Collection))
                    .Concat(All(loop.Body)),
            StructuredStatement.Using scope =>
                SemanticExpressionWalk.All(scope.Resource)
                    .Concat(SemanticExpressionWalk.All(scope.Initializer))
                    .Concat(All(scope.Body)),
            StructuredStatement.GotoCase gotoCase =>
                gotoCase.CaseValue is { } label ? SemanticExpressionWalk.All(label) : [],
            StructuredStatement.Switch selection =>
                SemanticExpressionWalk.All(selection.Selector)
                    .Concat(selection.Cases.SelectMany(item =>
                        item.Matches.SelectMany(SemanticExpressionWalk.All).Concat(All(item.Body))))
                    .Concat(All(selection.Default)),
            StructuredStatement.Try guarded =>
                All(guarded.Body)
                    .Concat(guarded.AllCatches().SelectMany(c =>
                        SemanticExpressionWalk.All(c.Exception)
                            .Concat(c.Filter is { } f ? SemanticExpressionWalk.All(f) : [])
                            .Concat(All(c.Body))))
                    .Concat(guarded.EffectiveFinally is { } fin ? All(fin) : []),
            _ => []
        };
    }

    /// <summary>
    /// 结构化树直接持有的语义表达式根（不展开每个根的子表达式）：供 <see cref="SemanticExpressionWalk.Children"/> 在
    /// <see cref="SemanticExpression.Lambda.StructuredBody"/> 已存在时使用，既覆盖条件/集合/catch 过滤器等控制流头表达式，
    /// 又避免与外层递归重复遍历子表达式。
    /// </summary>
    public static IEnumerable<SemanticExpression> DirectRoots(StructuredStatement statement)
    {
        ArgumentNullException.ThrowIfNull(statement);
        return statement switch
        {
            StructuredStatement.Semantic semantic => SemanticExpressionWalk.Roots(semantic.Statement),
            StructuredStatement.Block block => block.Statements.SelectMany(DirectRoots),
            StructuredStatement.If branch =>
                new[] { branch.Condition }
                    .Concat(DirectRoots(branch.Then))
                    .Concat(branch.Else is { } otherwise ? DirectRoots(otherwise) : []),
            StructuredStatement.While loop =>
                new[] { loop.Condition }.Concat(DirectRoots(loop.Body)),
            StructuredStatement.DoWhile loop =>
                DirectRoots(loop.Body).Concat([loop.Condition]),
            StructuredStatement.For loop =>
                SemanticExpressionWalk.Roots(loop.Initializer)
                    .Concat(loop.ExtraInitializers.IsDefaultOrEmpty ? [] : loop.ExtraInitializers.SelectMany(SemanticExpressionWalk.Roots))
                    .Concat([loop.Condition])
                    .Concat(SemanticExpressionWalk.Roots(loop.Iterator))
                    .Concat(loop.ExtraIterators.IsDefaultOrEmpty ? [] : loop.ExtraIterators.SelectMany(SemanticExpressionWalk.Roots))
                    .Concat(DirectRoots(loop.Body)),
            StructuredStatement.ForEach loop =>
                (loop.Item is { } item ? new SemanticExpression[] { item, loop.Collection } : [loop.Collection])
                    .Concat(DirectRoots(loop.Body)),
            StructuredStatement.Using scope =>
                new SemanticExpression[] { scope.Resource, scope.Initializer }
                    .Concat(DirectRoots(scope.Body)),
            StructuredStatement.GotoCase { CaseValue: { } label } => [label],
            StructuredStatement.Switch selection =>
                new[] { selection.Selector }
                    .Concat(selection.Cases.SelectMany(item => item.Matches.Concat(DirectRoots(item.Body))))
                    .Concat(DirectRoots(selection.Default)),
            StructuredStatement.Try guarded =>
                DirectRoots(guarded.Body)
                    .Concat(guarded.AllCatches().SelectMany(c =>
                        (c.Exception is { } ex ? new SemanticExpression[] { ex } : [])
                            .Concat(c.Filter is { } f ? [f] : [])
                            .Concat(DirectRoots(c.Body))))
                    .Concat(guarded.EffectiveFinally is { } fin ? DirectRoots(fin) : []),
            _ => []
        };
    }

    /// <summary>
    /// 和 <see cref="All"/> 一样，只是不进 lambda 的体（<see cref="SemanticExpressionWalk.Evaluated(SemanticExpression?)"/>）：
    /// 问「这段代码自己执行到什么」（它的异常落地点读没读异常对象、有没有收尾调用）用这个。lambda 的块图另行结构化，体里的脚手架归它自己。
    /// </summary>
    public static IEnumerable<SemanticExpression> Evaluated(StructuredStatement statement)
    {
        ArgumentNullException.ThrowIfNull(statement);
        return statement switch
        {
            StructuredStatement.Semantic semantic => SemanticExpressionWalk.Evaluated(semantic.Statement),
            StructuredStatement.Block block => block.Statements.SelectMany(Evaluated),
            StructuredStatement.If branch =>
                SemanticExpressionWalk.Evaluated(branch.Condition)
                    .Concat(Evaluated(branch.Then))
                    .Concat(branch.Else is { } otherwise ? Evaluated(otherwise) : []),
            StructuredStatement.While loop =>
                SemanticExpressionWalk.Evaluated(loop.Condition).Concat(Evaluated(loop.Body)),
            StructuredStatement.DoWhile loop =>
                Evaluated(loop.Body).Concat(SemanticExpressionWalk.Evaluated(loop.Condition)),
            StructuredStatement.For loop =>
                SemanticExpressionWalk.Evaluated(loop.Initializer)
                    .Concat(loop.ExtraInitializers.IsDefaultOrEmpty ? [] : loop.ExtraInitializers.SelectMany(SemanticExpressionWalk.Evaluated))
                    .Concat(SemanticExpressionWalk.Evaluated(loop.Condition))
                    .Concat(SemanticExpressionWalk.Evaluated(loop.Iterator))
                    .Concat(loop.ExtraIterators.IsDefaultOrEmpty ? [] : loop.ExtraIterators.SelectMany(SemanticExpressionWalk.Evaluated))
                    .Concat(Evaluated(loop.Body)),
            StructuredStatement.ForEach loop =>
                SemanticExpressionWalk.Evaluated(loop.Item)
                    .Concat(SemanticExpressionWalk.Evaluated(loop.Collection))
                    .Concat(Evaluated(loop.Body)),
            StructuredStatement.Using scope =>
                SemanticExpressionWalk.Evaluated(scope.Resource)
                    .Concat(SemanticExpressionWalk.Evaluated(scope.Initializer))
                    .Concat(Evaluated(scope.Body)),
            StructuredStatement.GotoCase gotoCase =>
                gotoCase.CaseValue is { } label ? SemanticExpressionWalk.Evaluated(label) : [],
            StructuredStatement.Switch selection =>
                SemanticExpressionWalk.Evaluated(selection.Selector)
                    .Concat(selection.Cases.SelectMany(item =>
                        item.Matches.SelectMany(SemanticExpressionWalk.Evaluated).Concat(Evaluated(item.Body))))
                    .Concat(Evaluated(selection.Default)),
            StructuredStatement.Try guarded =>
                Evaluated(guarded.Body)
                    .Concat(guarded.AllCatches().SelectMany(c =>
                        SemanticExpressionWalk.Evaluated(c.Exception)
                            .Concat(c.Filter is { } f ? SemanticExpressionWalk.Evaluated(f) : [])
                            .Concat(Evaluated(c.Body))))
                    .Concat(guarded.EffectiveFinally is { } fin ? Evaluated(fin) : []),
            _ => []
        };
    }

    /// <summary>结构化树里的每一句语义语句（含 for 的初值和步进）。</summary>
    public static IEnumerable<SemanticStatement> Semantics(StructuredStatement statement)
    {
        ArgumentNullException.ThrowIfNull(statement);
        return statement switch
        {
            StructuredStatement.Semantic semantic => [semantic.Statement],
            StructuredStatement.Block block => block.Statements.SelectMany(Semantics),
            StructuredStatement.If branch => Semantics(branch.Then).Concat(branch.Else is { } otherwise ? Semantics(otherwise) : []),
            StructuredStatement.While loop => Semantics(loop.Body),
            StructuredStatement.DoWhile loop => Semantics(loop.Body),
            StructuredStatement.For loop =>
                new SemanticStatement[] { loop.Initializer }
                    .Concat(loop.ExtraInitializers.IsDefaultOrEmpty ? [] : loop.ExtraInitializers)
                    .Concat([loop.Iterator])
                    .Concat(loop.ExtraIterators.IsDefaultOrEmpty ? [] : loop.ExtraIterators)
                    .Concat(Semantics(loop.Body)),
            StructuredStatement.ForEach loop => Semantics(loop.Body),
            StructuredStatement.Using scope => Semantics(scope.Body),
            StructuredStatement.Switch selection => selection.Cases.SelectMany(item => Semantics(item.Body)).Concat(Semantics(selection.Default)),
            StructuredStatement.Try guarded =>
                Semantics(guarded.Body)
                    .Concat(guarded.AllCatches().SelectMany(c => Semantics(c.Body)))
                    .Concat(guarded.EffectiveFinally is { } fin ? Semantics(fin) : []),
            _ => []
        };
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
}
