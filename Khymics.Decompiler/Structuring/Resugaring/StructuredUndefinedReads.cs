using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 结构化体里「读的时候沿哪条路走到这里都还没有写过」的局部读，按局部计数。
///
/// 沿执行次序带着「可能已经写过」的局部集合走（may 分析，汇合处取并）：if 的两臂各走各的再并起来；循环体里写过的在循环里任何一处都算可能写过
/// （上一圈）；处理器从 try 体里任何一处都可能进来，try 体里写过的都算；switch 后面的分支算上前面分支写过的（保守地当作能落下去）。
/// 体里有 goto 时次序说不准，只认整个体里一处都没写过的局部。lambda 体以后才跑：它读的局部只要整个体里写过就算有定义。
/// 写的口径同 <see cref="LocalScopeNormalizer.WrittenLocals"/>，读的口径同 <see cref="SemanticDefUse.Effect(SemanticStatement)"/>。
///
/// 只多不少地当作「写过」，所以数出来的每一处都是真的读不到定义；反过来不保证数全。给结构化的数据流闸门比改写前后用：
/// 一颗局部改写之后一处写都没有了，要看它还剩下的读是不是改写之前就读不到定义（另一臂上的读、落地点里的异常对象）——
/// 那是前面的事，改写只是把有定义的那一段拆了出去 / 改了名；改写之前读得到、之后读不到的才是这一趟弄丢的。
/// </summary>
internal static class StructuredUndefinedReads
{
    public static Dictionary<int, int> Count(StructuredStatement.Block body)
    {
        ArgumentNullException.ThrowIfNull(body);
        var counts = new Dictionary<int, int>();
        var everywhere = LocalScopeNormalizer.WrittenLocals(body);
        var written = HasGoto(body) ? new HashSet<int>(everywhere) : [];
        Walk(body, written, everywhere, counts);
        return counts;
    }

    private static bool HasGoto(StructuredStatement statement) =>
        statement is StructuredStatement.Goto or StructuredStatement.GotoCase
        || (statement is StructuredStatement.Block block
            ? block.Statements.Any(HasGoto)
            : StructuredBlocks.Children(statement).Any(HasGoto));

    private static HashSet<int> Writes(StructuredStatement statement) =>
        LocalScopeNormalizer.WrittenLocals(statement as StructuredStatement.Block ?? new StructuredStatement.Block([statement], statement.Evidence));

    private static void Note(IEnumerable<int> reads, HashSet<int> written, Dictionary<int, int> counts)
    {
        foreach (var id in reads)
        {
            if (!written.Contains(id))
            {
                counts[id] = counts.GetValueOrDefault(id) + 1;
            }
        }
    }

    /// <summary>lambda 体里出现的局部：体以后才跑，按整个体里有没有写过算。</summary>
    private static IEnumerable<int> Deferred(IEnumerable<SemanticExpression> evaluated) =>
        evaluated
            .OfType<SemanticExpression.Lambda>()
            .SelectMany(lambda => lambda.StructuredBody is { } structured
                ? StructuredExpressionWalk.All(structured)
                : lambda.BodyStatements.SelectMany(SemanticExpressionWalk.All))
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .Distinct();

    private static void Header(SemanticExpression expression, HashSet<int> written, HashSet<int> everywhere, Dictionary<int, int> counts)
    {
        var (reads, defined) = SemanticDefUse.Effect(expression);
        StructuredDefiniteAssignment.RefineReads(reads, defined, written, expression: expression);
        Note(reads, written, counts);
        Note(Deferred(SemanticExpressionWalk.Evaluated(expression)), everywhere, counts);
        written.UnionWith(defined);
    }

    private static void Leaf(SemanticStatement statement, HashSet<int> written, HashSet<int> everywhere, Dictionary<int, int> counts)
    {
        var (reads, defined) = SemanticDefUse.Effect(statement);
        StructuredDefiniteAssignment.RefineReads(reads, defined, written, statement: statement);
        Note(reads, written, counts);
        Note(Deferred(SemanticExpressionWalk.Evaluated(statement)), everywhere, counts);
        written.UnionWith(Writes(new StructuredStatement.Semantic(statement, statement.Evidence)));
    }

    private static void Walk(StructuredStatement statement, HashSet<int> written, HashSet<int> everywhere, Dictionary<int, int> counts)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                Leaf(semantic.Statement, written, everywhere, counts);
                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    Walk(child, written, everywhere, counts);
                }

                break;
            case StructuredStatement.If branch:
            {
                Header(branch.Condition, written, everywhere, counts);
                var then = new HashSet<int>(written);
                Walk(branch.Then, then, everywhere, counts);
                if (branch.Else is { } otherwise)
                {
                    Walk(otherwise, written, everywhere, counts);
                }

                written.UnionWith(then);
                break;
            }

            case StructuredStatement.While loop:
                written.UnionWith(Writes(loop));
                Header(loop.Condition, written, everywhere, counts);
                Walk(loop.Body, written, everywhere, counts);
                break;
            case StructuredStatement.DoWhile loop:
                written.UnionWith(Writes(loop));
                Walk(loop.Body, written, everywhere, counts);
                Header(loop.Condition, written, everywhere, counts);
                break;
            case StructuredStatement.For loop:
                Leaf(loop.Initializer, written, everywhere, counts);
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extraInit in loop.ExtraInitializers)
                    {
                        Leaf(extraInit, written, everywhere, counts);
                    }
                }

                written.UnionWith(Writes(loop));
                Header(loop.Condition, written, everywhere, counts);
                Walk(loop.Body, written, everywhere, counts);
                Leaf(loop.Iterator, written, everywhere, counts);
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extraIter in loop.ExtraIterators)
                    {
                        Leaf(extraIter, written, everywhere, counts);
                    }
                }

                break;
            case StructuredStatement.ForEach loop:
                Header(loop.Collection, written, everywhere, counts);
                written.UnionWith(Writes(loop));
                Walk(loop.Body, written, everywhere, counts);
                break;
            case StructuredStatement.Using scope:
                Header(scope.Initializer, written, everywhere, counts);
                written.Add(scope.Resource.Id);
                Walk(scope.Body, written, everywhere, counts);
                break;
            case StructuredStatement.Switch selection:
            {
                Header(selection.Selector, written, everywhere, counts);
                var reached = new HashSet<int>(written);
                foreach (var item in selection.Cases)
                {
                    foreach (var match in item.Matches)
                    {
                        Header(match, reached, everywhere, counts);
                    }

                    Walk(item.Body, reached, everywhere, counts);
                }

                Walk(selection.Default, reached, everywhere, counts);
                written.UnionWith(reached);
                break;
            }

            case StructuredStatement.Try guarded:
            {
                var bodyWrites = Writes(guarded.Body);
                var afterBody = new HashSet<int>(written);
                Walk(guarded.Body, afterBody, everywhere, counts);

                var merged = new HashSet<int>(afterBody);
                foreach (var clause in guarded.AllCatches())
                {
                    var handler = new HashSet<int>(written);
                    handler.UnionWith(bodyWrites);
                    if (clause.Exception is { } caught)
                    {
                        handler.Add(caught.Id);
                    }

                    if (clause.Filter is { } filter)
                    {
                        Header(filter, handler, everywhere, counts);
                    }

                    Walk(clause.Body, handler, everywhere, counts);
                    merged.UnionWith(handler);
                }

                if (guarded.EffectiveFinally is { } finallyBlock)
                {
                    var fin = new HashSet<int>(merged);
                    fin.UnionWith(bodyWrites);
                    Walk(finallyBlock, fin, everywhere, counts);
                    merged.UnionWith(fin);
                }

                written.UnionWith(merged);
                break;
            }
        }
    }
}
