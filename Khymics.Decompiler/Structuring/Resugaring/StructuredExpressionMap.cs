using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 对结构化树里出现的每个语义表达式做一次自底向上改写（经由 <see cref="SemanticExpressionMap"/>），
/// 树的形状不变。用于结构化收尾时给嵌套 lambda 的块图补上结构化体。
/// </summary>
public static class StructuredExpressionMap
{
    /// <param name="semantic">语句级的改写；为空时照 <see cref="SemanticExpressionMap"/> 改写全部表达式（<see cref="SemanticExpressionMap.MapReads"/> 不碰赋值目标本身）。</param>
    public static StructuredStatement.Block Map(
        StructuredStatement.Block block,
        Func<SemanticExpression, SemanticExpression> map,
        Func<SemanticStatement, SemanticStatement>? semantic = null)
    {
        ArgumentNullException.ThrowIfNull(block);
        ArgumentNullException.ThrowIfNull(map);
        return block with { Statements = [.. block.Statements.Select(statement => Map(statement, map, semantic))] };
    }

    /// <summary>
    /// 只改写结构化树中被「读取」的表达式位置（赋值目标本身及值类型接收者存储链不动）。
    /// </summary>
    public static StructuredStatement.Block MapReads(
        StructuredStatement.Block block,
        Func<SemanticExpression, SemanticExpression> map)
    {
        ArgumentNullException.ThrowIfNull(block);
        ArgumentNullException.ThrowIfNull(map);
        return Map(block, map, statement => SemanticExpressionMap.MapReads(statement, map));
    }

    public static StructuredStatement Map(
        StructuredStatement statement,
        Func<SemanticExpression, SemanticExpression> map,
        Func<SemanticStatement, SemanticStatement>? semantic = null)
    {
        ArgumentNullException.ThrowIfNull(statement);
        ArgumentNullException.ThrowIfNull(map);
        System.Runtime.CompilerServices.RuntimeHelpers.EnsureSufficientExecutionStack();
        return statement switch
        {
            StructuredStatement.Semantic plain =>
                plain with { Statement = semantic is null ? SemanticExpressionMap.Map(plain.Statement, map) : semantic(plain.Statement) },
            StructuredStatement.Block block => Map(block, map, semantic),
            StructuredStatement.If branch => branch with
            {
                Condition = SemanticExpressionMap.Map(branch.Condition, map),
                Then = Map(branch.Then, map, semantic),
                Else = branch.Else is { } otherwise ? Map(otherwise, map, semantic) : null
            },
            StructuredStatement.While loop => loop with
            {
                Condition = SemanticExpressionMap.Map(loop.Condition, map),
                Body = Map(loop.Body, map, semantic)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Body = Map(loop.Body, map, semantic),
                Condition = SemanticExpressionMap.Map(loop.Condition, map)
            },
            StructuredStatement.For loop => loop with
            {
                Initializer = MapAssign(loop.Initializer, map, semantic),
                ExtraInitializers = loop.ExtraInitializers.IsDefaultOrEmpty
                    ? loop.ExtraInitializers
                    : [.. loop.ExtraInitializers.Select(extra => MapAssign(extra, map, semantic))],
                Condition = SemanticExpressionMap.Map(loop.Condition, map),
                Iterator = MapAssign(loop.Iterator, map, semantic),
                ExtraIterators = loop.ExtraIterators.IsDefaultOrEmpty
                    ? loop.ExtraIterators
                    : [.. loop.ExtraIterators.Select(extra => MapAssign(extra, map, semantic))],
                Body = Map(loop.Body, map, semantic)
            },
            StructuredStatement.ForEach loop => loop with
            {
                Item = semantic is null && loop.Item is { } item && map(item) is SemanticExpression.Local mappedItem
                    ? mappedItem
                    : loop.Item,
                Collection = SemanticExpressionMap.Map(loop.Collection, map),
                Body = Map(loop.Body, map, semantic)
            },
            StructuredStatement.Using scope => scope with
            {
                Resource = semantic is null && map(scope.Resource) is SemanticExpression.Local mappedResource
                    ? mappedResource
                    : scope.Resource,
                Initializer = SemanticExpressionMap.Map(scope.Initializer, map),
                Body = Map(scope.Body, map, semantic)
            },
            StructuredStatement.GotoCase { CaseValue: { } caseValue } gotoCase => gotoCase with
            {
                CaseValue = SemanticExpressionMap.Map(caseValue, map)
            },
            StructuredStatement.Switch selection => selection with
            {
                Selector = SemanticExpressionMap.Map(selection.Selector, map),
                Cases =
                [
                    .. selection.Cases.Select(arm => arm with
                    {
                        Matches = [.. arm.Matches.Select(match => SemanticExpressionMap.Map(match, map))],
                        Body = Map(arm.Body, map, semantic)
                    })
                ],
                Default = Map(selection.Default, map, semantic)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = Map(guarded.Body, map, semantic),
                Exception = semantic is null && guarded.Exception is { } exception && map(exception) is SemanticExpression.Local mappedException
                    ? mappedException
                    : guarded.Exception,
                Handler = Map(guarded.Handler, map, semantic),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with
                    {
                        Exception = semantic is null && clause.Exception is { } catchEx && map(catchEx) is SemanticExpression.Local mappedCatchEx
                            ? mappedCatchEx
                            : clause.Exception,
                        Filter = clause.Filter is { } filter ? SemanticExpressionMap.Map(filter, map) : null,
                        Body = Map(clause.Body, map, semantic)
                    })],
                Finally = guarded.Finally is { } finallyBlock ? Map(finallyBlock, map, semantic) : null
            },
            _ => statement
        };
    }

    /// <summary>
    /// 和 <see cref="Map(StructuredStatement.Block, Func{SemanticExpression, SemanticExpression}, Func{SemanticStatement, SemanticStatement}?)"/> 一样，
    /// 只是不进 lambda 的体（<see cref="SemanticExpressionMap.MapEvaluated(SemanticExpression, Func{SemanticExpression, SemanticExpression})"/>）。
    /// </summary>
    public static StructuredStatement.Block MapEvaluated(
        StructuredStatement.Block block,
        Func<SemanticExpression, SemanticExpression> map)
    {
        ArgumentNullException.ThrowIfNull(block);
        ArgumentNullException.ThrowIfNull(map);
        return (StructuredStatement.Block)MapEvaluated((StructuredStatement)block, map);
    }

    private static StructuredStatement MapEvaluated(
        StructuredStatement statement,
        Func<SemanticExpression, SemanticExpression> map)
    {
        SemanticExpression Each(SemanticExpression expression) => SemanticExpressionMap.MapEvaluated(expression, map);
        StructuredStatement.Block Nested(StructuredStatement.Block block) =>
            block with { Statements = [.. block.Statements.Select(item => MapEvaluated(item, map))] };
        SemanticStatement.Assign Header(SemanticStatement.Assign assign) =>
            SemanticExpressionMap.MapEvaluated(assign, map) is SemanticStatement.Assign mapped ? mapped : assign;

        return statement switch
        {
            StructuredStatement.Semantic plain => plain with { Statement = SemanticExpressionMap.MapEvaluated(plain.Statement, map) },
            StructuredStatement.Block block => Nested(block),
            StructuredStatement.If branch => branch with
            {
                Condition = Each(branch.Condition),
                Then = Nested(branch.Then),
                Else = branch.Else is { } otherwise ? Nested(otherwise) : null
            },
            StructuredStatement.While loop => loop with { Condition = Each(loop.Condition), Body = Nested(loop.Body) },
            StructuredStatement.DoWhile loop => loop with { Body = Nested(loop.Body), Condition = Each(loop.Condition) },
            StructuredStatement.For loop => loop with
            {
                Initializer = Header(loop.Initializer),
                ExtraInitializers = loop.ExtraInitializers.IsDefaultOrEmpty
                    ? loop.ExtraInitializers
                    : [.. loop.ExtraInitializers.Select(Header)],
                Condition = Each(loop.Condition),
                Iterator = Header(loop.Iterator),
                ExtraIterators = loop.ExtraIterators.IsDefaultOrEmpty
                    ? loop.ExtraIterators
                    : [.. loop.ExtraIterators.Select(Header)],
                Body = Nested(loop.Body)
            },
            StructuredStatement.ForEach loop => loop with
            {
                Item = loop.Item is { } item && Each(item) is SemanticExpression.Local mappedItem ? mappedItem : loop.Item,
                Collection = Each(loop.Collection),
                Body = Nested(loop.Body)
            },
            StructuredStatement.Using scope => scope with
            {
                Resource = Each(scope.Resource) is SemanticExpression.Local mappedResource ? mappedResource : scope.Resource,
                Initializer = Each(scope.Initializer),
                Body = Nested(scope.Body)
            },
            StructuredStatement.GotoCase { CaseValue: { } caseValue } gotoCase => gotoCase with { CaseValue = Each(caseValue) },
            StructuredStatement.Switch selection => selection with
            {
                Selector = Each(selection.Selector),
                Cases = [.. selection.Cases.Select(arm => arm with { Matches = [.. arm.Matches.Select(Each)], Body = Nested(arm.Body) })],
                Default = Nested(selection.Default)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = Nested(guarded.Body),
                Exception = guarded.Exception is { } exception && Each(exception) is SemanticExpression.Local mappedException ? mappedException : guarded.Exception,
                Handler = Nested(guarded.Handler),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with
                    {
                        Exception = clause.Exception is { } catchEx && Each(catchEx) is SemanticExpression.Local mappedCatchEx ? mappedCatchEx : clause.Exception,
                        Filter = clause.Filter is { } filter ? Each(filter) : null,
                        Body = Nested(clause.Body)
                    })],
                Finally = guarded.Finally is { } finallyBlock ? Nested(finallyBlock) : null
            },
            _ => statement
        };
    }

    private static SemanticStatement.Assign MapAssign(
        SemanticStatement.Assign assign,
        Func<SemanticExpression, SemanticExpression> map,
        Func<SemanticStatement, SemanticStatement>? semantic) =>
        (semantic is null ? SemanticExpressionMap.Map(assign, map) : semantic(assign)) is SemanticStatement.Assign mapped
            ? mapped
            : assign;
}
