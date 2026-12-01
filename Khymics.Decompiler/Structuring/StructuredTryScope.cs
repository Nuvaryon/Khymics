using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把标签体抄 / 搬到 goto 处的那些整理趟共用的一条语义约束：goto 若在某个 try 体里、标签不在，
/// 抄过去的代码就进了 try。里面有会抛的东西时，它抛出的异常原来不归那个 catch 管，抄进去就会被接住——行为变了
/// （Newtonsoft PopulateList 循环之后的 `OnDeserialized(…); return list;` 曾被抄进 try 里 `tokenType == EndArray` 那一臂）。
/// catch 体、finally 体里抛出照常往外传，不算。
/// </summary>
internal static class StructuredTryScope
{
    /// <summary>
    /// 某处 <c>goto label</c> 比标签多套着 try/catch、try/finally、using 或 foreach 体：
    /// - 若多套着 finally/using/foreach 清理边界：绝不可把任何语句（哪怕不抛异常的 <c>return this.field;</c> 或赋值）搬进去，
    ///   否则会在 <c>finally</c>/<c>Dispose</c> 执行之前就提前求值或写入；
    /// - 若仅多套着 try/catch 边界：抄过去的代码可能抛异常时同样不可搬入。
    /// </summary>
    public static bool CopyEntersTry(StructuredStatement body, string label, IEnumerable<StructuredStatement> copied)
    {
        var labelDepth = Depths(body, statement => statement is StructuredStatement.Label { Name: var name } && name == label).FirstOrDefault();
        if (labelDepth is not { } targetDepth)
        {
            return false;
        }

        var entersCleanup = false;
        var entersCatch = false;
        foreach (var gotoDepth in Depths(body, statement => statement is StructuredStatement.Goto { TargetLabel: var target } && target == label))
        {
            if (gotoDepth is not { } sourceDepth)
            {
                continue;
            }

            if (sourceDepth.Cleanup > targetDepth.Cleanup)
            {
                entersCleanup = true;
            }

            if (sourceDepth.Catch > targetDepth.Catch)
            {
                entersCatch = true;
            }
        }

        if (entersCleanup)
        {
            // 若搬进 finally/using/foreach 清理区的片段含任何抛出、堆读写、调用、return、或写到任意清理块读写的局部，
            // 绝不可提前搬到清理动作之前执行；仅纯无副作用的局部赋值 + continue/break（不碰清理区局部）才等价。
            var copiedList = copied as IReadOnlyList<StructuredStatement> ?? copied.ToList();
            if (copiedList.Any(item => MayThrow(item) || HasCleanupOrderingHazard(item)))
            {
                return true;
            }

            var cleanupLocals = CollectCleanupLocals(body);
            if (copiedList.Any(item => TouchesAnyLocal(item, cleanupLocals)))
            {
                return true;
            }

            return false;
        }

        return entersCatch && copied.Any(MayThrow);
    }

    private static bool HasCleanupOrderingHazard(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw or SemanticStatement.StoreIntrinsic } => true,
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } =>
                assign.Target is not SemanticExpression.Local
                || HasHeapOrCallEffect(assign.Value),
            StructuredStatement.Semantic { Statement: SemanticStatement.Expression expr } =>
                HasHeapOrCallEffect(expr.Value),
            StructuredStatement.Break or StructuredStatement.Continue or StructuredStatement.Goto or StructuredStatement.GotoCase or StructuredStatement.Label => false,
            StructuredStatement.Block block => block.Statements.Any(HasCleanupOrderingHazard),
            StructuredStatement.If conditional =>
                HasHeapOrCallEffect(conditional.Condition)
                || HasCleanupOrderingHazard(conditional.Then)
                || (conditional.Else is { } otherwise && HasCleanupOrderingHazard(otherwise)),
            _ => true
        };

    private static bool HasHeapOrCallEffect(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(node => node
            is SemanticExpression.Call
            or SemanticExpression.NewObject
            or SemanticExpression.NewArray
            or SemanticExpression.Field
            or SemanticExpression.ArrayElement
            or SemanticExpression.Dereference
            or SemanticExpression.AddressOf
            or SemanticExpression.StackAlloc
            or SemanticExpression.Await
            or SemanticExpression.Lambda
            or SemanticExpression.Unary { Operator: "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec" }
            || node is SemanticExpression.RuntimeIntrinsic intrinsic
                && intrinsic.Name != "Default"
                && !Semantics.SemanticSubstitution.IsSelect(intrinsic.Name));

    private static HashSet<int> CollectCleanupLocals(StructuredStatement root)
    {
        var locals = new HashSet<int>();
        void Visit(StructuredStatement stmt)
        {
            if (stmt is StructuredStatement.Block block)
            {
                foreach (var inner in block.Statements)
                {
                    Visit(inner);
                }

                return;
            }

            switch (stmt)
            {
                case StructuredStatement.Using resource:
                    locals.Add(resource.Resource.Id);
                    break;
                case StructuredStatement.ForEach loop:
                    if (loop.Item is { } item)
                    {
                        locals.Add(item.Id);
                    }

                    foreach (var l in SemanticExpressionWalk.All(loop.Collection).OfType<SemanticExpression.Local>())
                    {
                        locals.Add(l.Id);
                    }

                    break;
                case StructuredStatement.Try guarded when guarded.EffectiveFinally is { } fin:
                    foreach (var expr in StructuredExpressionWalk.All(fin))
                    {
                        if (expr is SemanticExpression.Local loc)
                        {
                            locals.Add(loc.Id);
                        }
                    }

                    break;
            }

            foreach (var child in StructuredBlocks.Children(stmt))
            {
                Visit(child);
            }
        }

        Visit(root);
        return locals;
    }

    private static bool TouchesAnyLocal(StructuredStatement statement, HashSet<int> locals) =>
        locals.Count > 0
        && StructuredExpressionWalk.All(statement)
            .OfType<SemanticExpression.Local>()
            .Any(local => locals.Contains(local.Id));

    private readonly record struct ScopeDepth(int Catch, int Cleanup);

    /// <summary>满足条件的每个语句外面套着几层 try/catch 与 try/finally/using/foreach 清理边界。</summary>
    private static IEnumerable<ScopeDepth?> Depths(StructuredStatement statement, Func<StructuredStatement, bool> match, ScopeDepth depth = default)
    {
        if (match(statement))
        {
            yield return depth;
        }

        foreach (var (child, inner) in Children(statement, depth))
        {
            foreach (var found in Depths(child, match, inner))
            {
                yield return found;
            }
        }
    }

    private static IEnumerable<(StructuredStatement Child, ScopeDepth Depth)> Children(StructuredStatement statement, ScopeDepth depth)
    {
        switch (statement)
        {
            case StructuredStatement.Block block:
                foreach (var item in block.Statements)
                {
                    yield return (item, depth);
                }

                yield break;
            case StructuredStatement.Try guarded:
                var hasFinally = guarded.IsFinally || guarded.Finally is not null;
                var hasCatch = !guarded.IsFinally || !guarded.Catches.IsDefaultOrEmpty;
                var bodyDepth = new ScopeDepth(
                    depth.Catch + (hasCatch ? 1 : 0),
                    depth.Cleanup + (hasFinally ? 1 : 0));
                yield return (guarded.Body, bodyDepth);
                // 组合 try-catch-finally 中，catch 体同样受外层 finally 保护（离开 catch 前必执行 finally）。
                var catchDepth = new ScopeDepth(depth.Catch, depth.Cleanup + (guarded.Finally is not null ? 1 : 0));
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var catchClause in guarded.Catches)
                    {
                        yield return (catchClause.Body, catchDepth);
                    }

                    if (guarded.EffectiveFinally is { } multiFinally)
                    {
                        yield return (multiFinally, depth);
                    }
                }
                else
                {
                    yield return (guarded.Handler, guarded.IsFinally ? depth : catchDepth);
                    if (guarded.Finally is { } finallyBlock && !ReferenceEquals(finallyBlock, guarded.Handler))
                    {
                        yield return (finallyBlock, depth);
                    }
                }

                yield break;
            case StructuredStatement.Using resource:
                yield return (resource.Body, depth with { Cleanup = depth.Cleanup + 1 });
                yield break;
            case StructuredStatement.ForEach loop:
                yield return (loop.Body, depth with { Cleanup = depth.Cleanup + 1 });
                yield break;
            default:
                foreach (var nested in StructuredBlocks.Children(statement))
                {
                    yield return (nested, depth);
                }

                yield break;
        }
    }

    /// <summary>调用、new、throw、解引用、stackalloc、除模、强转/拆箱/装箱/自增、await、数组访问、读写非 this 成员或触发 .cctor 的静态字段都可能抛。</summary>
    public static bool MayThrow(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Throw } => true,
            StructuredStatement.Semantic semantic => MayThrow(semantic.Statement),
            StructuredStatement.Break or StructuredStatement.Continue or StructuredStatement.Goto or StructuredStatement.GotoCase or StructuredStatement.Label => false,
            StructuredStatement.Block block => block.Statements.Any(MayThrow),
            StructuredStatement.If conditional => MayThrow(conditional.Condition) || MayThrow(conditional.Then) || (conditional.Else is { } otherwise && MayThrow(otherwise)),
            StructuredStatement.While loop => MayThrow(loop.Condition) || MayThrow(loop.Body),
            StructuredStatement.DoWhile loop => MayThrow(loop.Body) || MayThrow(loop.Condition),
            StructuredStatement.For loop =>
                MayThrow(loop.Initializer)
                || (!loop.ExtraInitializers.IsDefaultOrEmpty && loop.ExtraInitializers.Any(MayThrow))
                || MayThrow(loop.Condition)
                || MayThrow(loop.Iterator)
                || (!loop.ExtraIterators.IsDefaultOrEmpty && loop.ExtraIterators.Any(MayThrow))
                || MayThrow(loop.Body),
            StructuredStatement.ForEach loop => MayThrow(loop.Collection) || MayThrow(loop.Body),
            StructuredStatement.Using resource => MayThrow(resource.Initializer) || MayThrow(resource.Body),
            StructuredStatement.Switch selection => MayThrow(selection.Selector) || StructuredBlocks.Children(selection).Any(MayThrow),
            StructuredStatement.Try guarded =>
                (!guarded.Catches.IsDefaultOrEmpty && guarded.Catches.Any(c => c.Filter is { } f && MayThrow(f)))
                || StructuredBlocks.Children(guarded).Any(MayThrow),
            _ => StructuredBlocks.Children(statement).Any(MayThrow)
        };

    private static bool MayThrow(SemanticStatement statement) =>
        statement is SemanticStatement.Throw or SemanticStatement.StoreIntrinsic
        || SemanticExpressionWalk.Roots(statement).Any(MayThrow);

    private static bool MayThrow(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(node => node
            is SemanticExpression.Call
            or SemanticExpression.NewObject
            or SemanticExpression.NewArray
            or SemanticExpression.ArrayElement
            or SemanticExpression.Dereference
            or SemanticExpression.StackAlloc
            or SemanticExpression.Await
            or SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" }
            or SemanticExpression.Unary { Operator: "cast" or "unbox" or "box" or "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec" }
            || node is SemanticExpression.Field { IsStatic: true }
            || node is SemanticExpression.Field { IsStatic: false, Receiver: not SemanticExpression.Parameter { Index: -1 } }
            || node is SemanticExpression.RuntimeIntrinsic intrinsic
                && intrinsic.Name != "Default"
                && !Semantics.SemanticSubstitution.IsSelect(intrinsic.Name)
                && !intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal)
                && !intrinsic.Name.StartsWith("typeof:", StringComparison.Ordinal));
}
