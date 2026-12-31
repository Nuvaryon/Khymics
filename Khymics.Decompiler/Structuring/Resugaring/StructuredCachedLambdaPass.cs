using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// C# 编译器把不捕获循环变量的 lambda 缓存在显示类的 <c>&lt;&gt;9__N</c> 字段里：<c>if (dc.&lt;&gt;9__3 == null) dc.&lt;&gt;9__3 = new D(dc.&lt;b__3&gt;); use(dc.&lt;&gt;9__3)</c>。
/// 显示类拆成局部之后剩下 <c>if (cb == null) { cb = () =&gt; …; } use(cb)</c>，读写常在内层 lambda 里，外层没有它的声明（CS0103），源码写的是 <c>use(() =&gt; …)</c>。
/// 这个字段源码里碰不到，除了缓存那一句只有显示类构造时的清零：整个方法（连同各层 lambda 的体）里对它的写只有这两种时，读换成那个 lambda，判空的那句和清零都去掉。
/// </summary>
public sealed class StructuredCachedLambdaPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return Fold(body);
    }

    public static StructuredStatement.Block Fold(StructuredStatement.Block body)
    {
        if (!StructuredExpressionWalk.All(body).Any(node => node is SemanticExpression.Lambda))
        {
            return body;
        }

        var cached = new Dictionary<int, SemanticExpression>();
        var rejected = new HashSet<int>();
        var aliasedParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(body, AliasPinOptions.ForStructuringAliasPinning, rejected, aliasedParams, excludeLambdaOwnParams: false);
        CollectBoundRejects(body, rejected);
        Scan(body, cached, rejected, new HashSet<int>(), new HashSet<int>(), new HashSet<int>(), inLoop: false);
        foreach (var (id, lambda) in cached)
        {
            if (SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>().Any(local => local.Id == id))
            {
                rejected.Add(id);
            }
        }

        foreach (var id in rejected)
        {
            cached.Remove(id);
        }

        return cached.Count == 0 ? body : Apply(body, cached);
    }

    /// <summary>按控制流顺序找出缓存判空语句，同时校验写（只允许 init 前清零）与读（只允许 init 后读取）。</summary>
    private static void Scan(
        StructuredStatement statement,
        Dictionary<int, SemanticExpression> cached,
        HashSet<int> rejected,
        HashSet<int> anyInit,
        HashSet<int> anyRead,
        HashSet<int> initialized,
        bool inLoop)
    {
        if (Cache(statement) is var (id, lambda))
        {
            if (cached.TryGetValue(id, out var existing))
            {
                if (!StructuralEquality.Equal(existing, lambda))
                {
                    rejected.Add(id);
                }
            }
            else
            {
                cached[id] = lambda;
            }

            anyInit.Add(id);
            initialized.Add(id);
            ScanLambdaBodies(lambda, cached, rejected, anyInit, anyRead, initialized);
            return;
        }

        switch (statement)
        {
            case StructuredStatement.Block block:
                foreach (var item in block.Statements)
                {
                    Scan(item, cached, rejected, anyInit, anyRead, initialized, inLoop);
                }

                break;
            case StructuredStatement.Semantic semantic:
                ScanSemantic(semantic.Statement, cached, rejected, anyInit, anyRead, initialized, inLoop);
                break;
            case StructuredStatement.If conditional:
            {
                ScanExpression(conditional.Condition, cached, rejected, anyInit, anyRead, initialized);
                var thenInit = new HashSet<int>(initialized);
                Scan(conditional.Then, cached, rejected, anyInit, anyRead, thenInit, inLoop);
                if (conditional.Else is { } otherwise)
                {
                    var elseInit = new HashSet<int>(initialized);
                    Scan(otherwise, cached, rejected, anyInit, anyRead, elseInit, inLoop);
                    var thenCompletes = StructuredContinuation.CanCompleteNormally(conditional.Then);
                    var elseCompletes = StructuredContinuation.CanCompleteNormally(otherwise);
                    if (thenCompletes && elseCompletes)
                    {
                        initialized.UnionWith(thenInit.Intersect(elseInit));
                    }
                    else if (thenCompletes)
                    {
                        initialized.UnionWith(thenInit);
                    }
                    else if (elseCompletes)
                    {
                        initialized.UnionWith(elseInit);
                    }
                }

                break;
            }
            case StructuredStatement.While loop:
                ScanExpression(loop.Condition, cached, rejected, anyInit, anyRead, initialized);
                Scan(loop.Body, cached, rejected, anyInit, anyRead, new HashSet<int>(initialized), inLoop: true);
                break;
            case StructuredStatement.DoWhile loop:
            {
                var bodyInit = new HashSet<int>(initialized);
                Scan(loop.Body, cached, rejected, anyInit, anyRead, bodyInit, inLoop: true);
                ScanExpression(loop.Condition, cached, rejected, anyInit, anyRead, bodyInit);
                break;
            }
            case StructuredStatement.For loop:
                ScanSemantic(loop.Initializer, cached, rejected, anyInit, anyRead, initialized, inLoop);
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraInitializers)
                    {
                        ScanSemantic(extra, cached, rejected, anyInit, anyRead, initialized, inLoop);
                    }
                }

                ScanExpression(loop.Condition, cached, rejected, anyInit, anyRead, initialized);
                var forInit = new HashSet<int>(initialized);
                Scan(loop.Body, cached, rejected, anyInit, anyRead, forInit, inLoop: true);
                ScanSemantic(loop.Iterator, cached, rejected, anyInit, anyRead, forInit, inLoop: true);
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraIterators)
                    {
                        ScanSemantic(extra, cached, rejected, anyInit, anyRead, forInit, inLoop: true);
                    }
                }

                break;
            case StructuredStatement.ForEach loop:
                ScanExpression(loop.Collection, cached, rejected, anyInit, anyRead, initialized);
                Scan(loop.Body, cached, rejected, anyInit, anyRead, new HashSet<int>(initialized), inLoop: true);
                break;
            case StructuredStatement.Using scope:
                ScanExpression(scope.Initializer, cached, rejected, anyInit, anyRead, initialized);
                Scan(scope.Body, cached, rejected, anyInit, anyRead, new HashSet<int>(initialized), inLoop);
                break;
            case StructuredStatement.Switch selection:
                ScanExpression(selection.Selector, cached, rejected, anyInit, anyRead, initialized);
                foreach (var item in selection.Cases)
                {
                    foreach (var match in item.Matches)
                    {
                        ScanExpression(match, cached, rejected, anyInit, anyRead, initialized);
                    }

                    Scan(item.Body, cached, rejected, anyInit, anyRead, new HashSet<int>(initialized), inLoop);
                }

                Scan(selection.Default, cached, rejected, anyInit, anyRead, new HashSet<int>(initialized), inLoop);
                break;
            case StructuredStatement.Try guarded:
                Scan(guarded.Body, cached, rejected, anyInit, anyRead, new HashSet<int>(initialized), inLoop);
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        if (clause.Filter is { } filter)
                        {
                            ScanExpression(filter, cached, rejected, anyInit, anyRead, initialized);
                        }

                        Scan(clause.Body, cached, rejected, anyInit, anyRead, new HashSet<int>(initialized), inLoop);
                    }
                }
                else if (!guarded.Handler.Statements.IsDefaultOrEmpty)
                {
                    Scan(guarded.Handler, cached, rejected, anyInit, anyRead, new HashSet<int>(initialized), inLoop);
                }

                if (guarded.EffectiveFinally is { } @finally)
                {
                    Scan(@finally, cached, rejected, anyInit, anyRead, new HashSet<int>(initialized), inLoop);
                }

                break;
            case StructuredStatement.GotoCase gotoCase when gotoCase.CaseValue is not null:
                ScanExpression(gotoCase.CaseValue, cached, rejected, anyInit, anyRead, initialized);
                break;
        }
    }

    private static void ScanSemantic(
        SemanticStatement statement,
        Dictionary<int, SemanticExpression> cached,
        HashSet<int> rejected,
        HashSet<int> anyInit,
        HashSet<int> anyRead,
        HashSet<int> initialized,
        bool inLoop)
    {
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id }, Value: var value })
        {
            ScanExpression(value, cached, rejected, anyInit, anyRead, initialized);
            if (IsCleared(value))
            {
                if (inLoop || anyInit.Contains(id) || anyRead.Contains(id) || initialized.Contains(id))
                {
                    rejected.Add(id);
                }
            }
            else
            {
                rejected.Add(id);
            }

            return;
        }

        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            ScanExpression(root, cached, rejected, anyInit, anyRead, initialized);
        }
    }

    private static void ScanExpression(
        SemanticExpression expression,
        Dictionary<int, SemanticExpression> cached,
        HashSet<int> rejected,
        HashSet<int> anyInit,
        HashSet<int> anyRead,
        HashSet<int> initialized)
    {
        switch (expression)
        {
            case SemanticExpression.Local { Id: var id }:
                anyRead.Add(id);
                if (!initialized.Contains(id))
                {
                    rejected.Add(id);
                }

                return;
            case SemanticExpression.Lambda lambda:
                if (lambda.StructuredBody is { } inner)
                {
                    Scan(inner, cached, rejected, anyInit, anyRead, new HashSet<int>(initialized), inLoop: false);
                }

                return;
            default:
                foreach (var child in SemanticExpressionWalk.Children(expression))
                {
                    ScanExpression(child, cached, rejected, anyInit, anyRead, initialized);
                }

                return;
        }
    }

    private static void ScanLambdaBodies(
        SemanticExpression expression,
        Dictionary<int, SemanticExpression> cached,
        HashSet<int> rejected,
        HashSet<int> anyInit,
        HashSet<int> anyRead,
        HashSet<int> initialized)
    {
        switch (expression)
        {
            case SemanticExpression.Lambda { StructuredBody: { } inner }:
                Scan(inner, cached, rejected, anyInit, anyRead, new HashSet<int>(initialized), inLoop: false);
                return;
            default:
                foreach (var child in SemanticExpressionWalk.Children(expression))
                {
                    ScanLambdaBodies(child, cached, rejected, anyInit, anyRead, initialized);
                }

                return;
        }
    }

    private static void CollectBoundRejects(StructuredStatement statement, HashSet<int> rejected)
    {
        switch (statement)
        {
            case StructuredStatement.Block block:
                foreach (var item in block.Statements)
                {
                    CollectBoundRejects(item, rejected);
                }

                return;
            case StructuredStatement.ForEach loop when loop.Item is not null:
                rejected.Add(loop.Item.Id);
                break;
            case StructuredStatement.Using scope:
                rejected.Add(scope.Resource.Id);
                break;
            case StructuredStatement.Try guarded:
                if (guarded.Exception is not null)
                {
                    rejected.Add(guarded.Exception.Id);
                }

                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        if (clause.Exception is not null)
                        {
                            rejected.Add(clause.Exception.Id);
                        }
                    }
                }

                break;
        }

        foreach (var child in StructuredBlocks.Children(statement))
        {
            CollectBoundRejects(child, rejected);
        }
    }

    /// <summary>先在各层体里去掉判空和清零，再把读换成 lambda（先换的话判空那句就认不出来了）。</summary>
    private static StructuredStatement.Block Apply(StructuredStatement.Block body, Dictionary<int, SemanticExpression> cached) =>
        Replace(StripAll(body, cached), cached);

    private static StructuredStatement.Block StripAll(StructuredStatement.Block body, Dictionary<int, SemanticExpression> cached) =>
        StructuredExpressionMap.Map(
            (StructuredStatement.Block)Strip(body, cached),
            node => node is SemanticExpression.Lambda { StructuredBody: { } inner } nested ? nested with { StructuredBody = StripAll(inner, cached) } : node);

    private static StructuredStatement.Block Replace(StructuredStatement.Block body, Dictionary<int, SemanticExpression> cached) =>
        StructuredExpressionMap.Map(body, node => node switch
        {
            SemanticExpression.Local { Id: var id } when cached.TryGetValue(id, out var lambda) => lambda,
            SemanticExpression.Lambda { StructuredBody: { } inner } nested => nested with { StructuredBody = Replace(inner, cached) },
            _ => node
        });

    private static (int Id, SemanticExpression Lambda)? Cache(StructuredStatement statement)
    {
        if (statement is not StructuredStatement.If
            {
                Else: null,
                Condition: SemanticExpression.Binary { Operator: "==", Left: var left, Right: var right },
                Then.Statements: [StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned }, Value: var made } }]
            })
        {
            return null;
        }

        int id;
        if (left is SemanticExpression.Local leftLocal && IsCleared(right))
        {
            id = leftLocal.Id;
        }
        else if (right is SemanticExpression.Local rightLocal && IsCleared(left))
        {
            id = rightLocal.Id;
        }
        else
        {
            return null;
        }

        return assigned == id && Lambda(made) is not null ? (id, made) : null;
    }

    /// <summary>赋的值是 lambda，或包着 lambda 的委托构造。</summary>
    private static SemanticExpression? Lambda(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.Lambda => value,
            SemanticExpression.NewObject { Arguments: [SemanticExpression.Lambda] } => value,
            _ => null
        };

    private static bool IsCleared(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true }
        || value is SemanticExpression.Constant constant && (constant.Value is null || SemanticConstants.TryInt64(constant, out var bits) && bits == 0);

    private static StructuredStatement Strip(StructuredStatement statement, Dictionary<int, SemanticExpression> cached)
    {
        if (statement is StructuredStatement.Block block)
        {
            return block with
            {
                Statements = [.. block.Statements
                    .Where(item => !(Cache(item) is var (id, _) && cached.ContainsKey(id))
                        && !(item is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var cleared }, Value: var value } } && cached.ContainsKey(cleared) && IsCleared(value)))
                    .Select(item => Strip(item, cached))]
            };
        }

        return StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => (StructuredStatement.Block)Strip(child, cached));
    }
}
