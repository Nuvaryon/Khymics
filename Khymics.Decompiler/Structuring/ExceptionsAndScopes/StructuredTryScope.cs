using System.Collections.Immutable;
using System.Runtime.CompilerServices;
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
        var labelChain = Chains(body, statement => statement is StructuredStatement.Label { Name: var name } && name == label).FirstOrDefault();
        if (labelChain.IsDefault)
        {
            return false;
        }

        var targetSet = new HashSet<ScopeFrame>(labelChain, ScopeFrameComparer.Instance);
        var entersCleanup = false;
        var entersCatch = false;
        var enteredCleanupOwners = new HashSet<StructuredStatement>(ReferenceEqualityComparer.Instance);
        foreach (var gotoChain in Chains(body, statement => statement is StructuredStatement.Goto { TargetLabel: var target } && target == label))
        {
            foreach (var frame in gotoChain)
            {
                if (targetSet.Contains(frame))
                {
                    continue;
                }

                if (frame.Kind == ScopeKind.Cleanup)
                {
                    entersCleanup = true;
                    enteredCleanupOwners.Add(frame.Owner);
                }
                else
                {
                    entersCatch = true;
                }
            }
        }

        if (entersCleanup)
        {
            // 若搬进 finally/using/foreach 清理区的片段含任何抛出、堆读写、调用、return、或写到任意进入的清理块读写的局部，
            // 绝不可提前搬到清理动作之前执行；仅纯无副作用的局部赋值 + continue/break（不碰进入的清理区局部）才等价。
            var copiedList = copied as IReadOnlyList<StructuredStatement> ?? copied.ToList();
            if (copiedList.Any(item => MayThrow(item) || HasCleanupOrderingHazard(item)))
            {
                return true;
            }

            var cleanupLocals = CollectCleanupLocals(enteredCleanupOwners);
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
            StructuredStatement.Semantic { Statement: SemanticStatement.MemoryFence } => false,
            StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw or SemanticStatement.StoreIntrinsic } => true,
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } =>
                assign.Target is not SemanticExpression.Local
                || IsIndirectByRefStore(assign)
                || ReadsByRefValue(assign)
                || HasHeapOrCallEffect(assign.Value),
            StructuredStatement.Semantic { Statement: SemanticStatement.Expression expr } =>
                ReadsByRefValue(expr) || HasHeapOrCallEffect(expr.Value),
            StructuredStatement.Break or StructuredStatement.Continue or StructuredStatement.Goto or StructuredStatement.GotoCase or StructuredStatement.Label => false,
            StructuredStatement.Block block => block.Statements.Any(HasCleanupOrderingHazard),
            StructuredStatement.If conditional =>
                ContainsEvaluatedByRefRead(conditional.Condition, isAssignTarget: false)
                || HasHeapOrCallEffect(conditional.Condition)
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
            or SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
            or SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef }
            || node is SemanticExpression.Unknown unknown && !SemanticAbi.IsPlaceholder(unknown)
            || node is SemanticExpression.Unary unary
                && (unary.Operator is "*" or "deref" or "box" or "unbox" or "unbox_any" or "checked_cast"
                    || SemanticAliasing.IsMutatingUnary(unary))
            || node is SemanticExpression.RuntimeIntrinsic intrinsic
                && intrinsic.Name is not ("Default" or "Uninitialized")
                && !Semantics.SemanticSubstitution.IsSelect(intrinsic.Name));

    private static HashSet<int> CollectCleanupLocals(IEnumerable<StructuredStatement> cleanupOwners)
    {
        var locals = new HashSet<int>();
        foreach (var owner in cleanupOwners)
        {
            switch (owner)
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
        }

        return locals;
    }

    private static bool TouchesAnyLocal(StructuredStatement statement, HashSet<int> locals) =>
        locals.Count > 0
        && StructuredExpressionWalk.All(statement)
            .OfType<SemanticExpression.Local>()
            .Any(local => locals.Contains(local.Id));

    private enum ScopeKind
    {
        Catch,
        Cleanup
    }

    private readonly record struct ScopeFrame(StructuredStatement Owner, ScopeKind Kind);

    private sealed class ScopeFrameComparer : IEqualityComparer<ScopeFrame>
    {
        public static readonly ScopeFrameComparer Instance = new();

        public bool Equals(ScopeFrame x, ScopeFrame y) =>
            ReferenceEquals(x.Owner, y.Owner) && x.Kind == y.Kind;

        public int GetHashCode(ScopeFrame obj) =>
            HashCode.Combine(RuntimeHelpers.GetHashCode(obj.Owner), obj.Kind);
    }

    /// <summary>满足条件的每个语句外面按引用身份依次套着的 try/catch 与 try/finally/using/foreach 作用域链。</summary>
    private static IEnumerable<ImmutableArray<ScopeFrame>> Chains(
        StructuredStatement statement,
        Func<StructuredStatement, bool> match,
        ImmutableArray<ScopeFrame> chain = default)
    {
        if (chain.IsDefault)
        {
            chain = [];
        }

        if (match(statement))
        {
            yield return chain;
        }

        foreach (var (child, inner) in Children(statement, chain))
        {
            foreach (var found in Chains(child, match, inner))
            {
                yield return found;
            }
        }
    }

    private static IEnumerable<(StructuredStatement Child, ImmutableArray<ScopeFrame> Chain)> Children(
        StructuredStatement statement,
        ImmutableArray<ScopeFrame> chain)
    {
        switch (statement)
        {
            case StructuredStatement.Block block:
                foreach (var item in block.Statements)
                {
                    yield return (item, chain);
                }

                yield break;
            case StructuredStatement.Try guarded:
                var hasFinally = guarded.IsFinally || guarded.Finally is not null;
                var hasCatch = !guarded.IsFinally || !guarded.Catches.IsDefaultOrEmpty;
                var bodyChain = chain;
                if (hasCatch)
                {
                    bodyChain = bodyChain.Add(new ScopeFrame(guarded, ScopeKind.Catch));
                }

                if (hasFinally)
                {
                    bodyChain = bodyChain.Add(new ScopeFrame(guarded, ScopeKind.Cleanup));
                }

                yield return (guarded.Body, bodyChain);
                // 组合 try-catch-finally 中，catch 体同样受外层 finally 保护（离开 catch 前必执行 finally）。
                var catchChain = guarded.Finally is not null
                    ? chain.Add(new ScopeFrame(guarded, ScopeKind.Cleanup))
                    : chain;
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var catchClause in guarded.Catches)
                    {
                        yield return (catchClause.Body, catchChain);
                    }

                    if (guarded.EffectiveFinally is { } multiFinally)
                    {
                        yield return (multiFinally, chain);
                    }
                }
                else
                {
                    yield return (guarded.Handler, guarded.IsFinally || guarded.IsFault ? chain : catchChain);
                    if (guarded.Finally is { } finallyBlock && !ReferenceEquals(finallyBlock, guarded.Handler))
                    {
                        yield return (finallyBlock, chain);
                    }
                }

                yield break;
            case StructuredStatement.Using resource:
                yield return (resource.Body, chain.Add(new ScopeFrame(resource, ScopeKind.Cleanup)));
                yield break;
            case StructuredStatement.ForEach loop:
                yield return (loop.Body, chain.Add(new ScopeFrame(loop, ScopeKind.Cleanup)));
                yield break;
            default:
                foreach (var nested in StructuredBlocks.Children(statement))
                {
                    yield return (nested, chain);
                }

                yield break;
        }
    }

    /// <summary>调用、new、throw、解引用、stackalloc、除模、强转/拆箱/装箱/自增、await、数组访问、读写非 this 成员或触发 .cctor 的静态字段都可能抛。</summary>
    public static bool MayThrow(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.MemoryFence } => false,
            StructuredStatement.Semantic { Statement: SemanticStatement.Throw } => true,
            StructuredStatement.Semantic semantic => MayThrow(semantic.Statement),
            StructuredStatement.Break or StructuredStatement.Continue or StructuredStatement.Goto or StructuredStatement.Label => false,
            StructuredStatement.GotoCase gotoCase => gotoCase.CaseValue is { } caseValue && MayThrow(caseValue),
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
            StructuredStatement.ForEach loop =>
                (loop.Item is { } item && MayThrow(item))
                || MayThrow(loop.Collection)
                || MayThrow(loop.Body),
            StructuredStatement.Using resource =>
                MayThrow(resource.Resource)
                || MayThrow(resource.Initializer)
                || MayThrow(resource.Body),
            StructuredStatement.Switch selection =>
                MayThrow(selection.Selector)
                || selection.Cases.Any(arm => arm.Matches.Any(MayThrow) || MayThrow(arm.Body))
                || MayThrow(selection.Default),
            StructuredStatement.Try guarded =>
                (!guarded.Catches.IsDefaultOrEmpty && guarded.Catches.Any(c => c.Filter is { } f && MayThrow(f)))
                || StructuredBlocks.Children(guarded).Any(MayThrow),
            _ => StructuredBlocks.Children(statement).Any(MayThrow)
        };

    private static bool MayThrow(SemanticStatement statement) =>
        statement is not SemanticStatement.MemoryFence
        && (statement is SemanticStatement.Throw or SemanticStatement.StoreIntrinsic
            || (statement is SemanticStatement.Assign assign && IsIndirectByRefStore(assign))
            || ReadsByRefValue(statement)
            || SemanticExpressionWalk.Roots(statement).Any(MayThrow));

    private static bool MayThrow(SemanticExpression expression) =>
        SemanticExpressionWalk.Evaluated(expression).Any(node => node switch
        {
            SemanticExpression.Call
                or SemanticExpression.NewObject
                or SemanticExpression.NewArray
                or SemanticExpression.ArrayElement
                or SemanticExpression.Dereference
                or SemanticExpression.StackAlloc
                or SemanticExpression.Await => true,
            SemanticExpression.Unknown unknown => !SemanticAbi.IsPlaceholder(unknown),
            SemanticExpression.Field { IsStatic: true } => true,
            SemanticExpression.Field { IsStatic: false, Receiver: not SemanticExpression.Parameter { Index: -1 } } => true,
            SemanticExpression.Binary binary when binary.Operator is "/" or "%" or "/u" or "%u"
                or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" =>
                !IsPureFloatDiv(binary),
            SemanticExpression.Unary unary =>
                unary.Operator is "*" or "deref" or "cast" or "unbox" or "unbox_any" or "checked_cast" or "box"
                || SemanticAliasing.IsMutatingUnary(unary),
            SemanticExpression.RuntimeIntrinsic intrinsic => MayThrowIntrinsic(intrinsic),
            _ => false
        });

    private static bool MayThrowIntrinsic(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (intrinsic.Operation is { } op)
        {
            return (Semantics.HelperOperationMap.DefaultEffects(op)
                & (Semantics.HelperEffect.WritesMemory
                    | Semantics.HelperEffect.Allocates
                    | Semantics.HelperEffect.InitializesRuntime
                    | Semantics.HelperEffect.DispatchesCall
                    | Semantics.HelperEffect.InvokesManagedCode
                    | Semantics.HelperEffect.NoReturn
                    | Semantics.HelperEffect.MayThrow)) != 0;
        }

        return intrinsic.Name is not ("Default" or "Uninitialized")
            && !Semantics.SemanticSubstitution.IsSelect(intrinsic.Name)
            && !intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal)
            && !intrinsic.Name.StartsWith("typeof:", StringComparison.Ordinal);
    }

    private static bool IsPureFloatDiv(SemanticExpression.Binary binary) =>
        binary.Operator is "/" or "%" or "div" or "rem"
        && binary.Type is TypeConstraint.Float
        && binary.Left.Type is not TypeConstraint.Integer
        && binary.Right.Type is not TypeConstraint.Integer;

    private static bool IsByRefPointerForwarding(SemanticStatement.Assign assign) =>
        assign.Target is SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
        && assign.Value is SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
            or SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef };

    private static bool IsIndirectByRefStore(SemanticStatement.Assign assign) =>
        assign.Target is SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
            or SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef }
        && !IsByRefPointerForwarding(assign);

    private static bool ReadsByRefValue(SemanticStatement statement)
    {
        if (statement is SemanticStatement.Assign assign)
        {
            if (IsByRefPointerForwarding(assign))
            {
                return false;
            }

            return ContainsEvaluatedByRefRead(assign.Target, isAssignTarget: true)
                || ContainsEvaluatedByRefRead(assign.Value, isAssignTarget: false);
        }

        return SemanticExpressionWalk.Roots(statement)
            .Any(root => ContainsEvaluatedByRefRead(root, isAssignTarget: false));
    }

    private static bool ContainsEvaluatedByRefRead(SemanticExpression expression, bool isAssignTarget)
    {
        if (isAssignTarget && expression is SemanticExpression.Local or SemanticExpression.Parameter)
        {
            return false;
        }

        var stack = new Stack<SemanticExpression>();
        var children = new List<SemanticExpression>(4);
        stack.Push(expression);
        while (stack.Count > 0)
        {
            var current = stack.Pop();
            if (current is SemanticExpression.Lambda
                or SemanticExpression.RuntimeIntrinsic { Name: "address_of" })
            {
                continue;
            }

            if (current is SemanticExpression.AddressOf { Target: var addrTarget })
            {
                if (addrTarget is not (SemanticExpression.Local
                    or SemanticExpression.Parameter
                    or SemanticExpression.Field { Receiver: SemanticExpression.Local or SemanticExpression.Parameter }))
                {
                    stack.Push(addrTarget);
                }

                continue;
            }

            if (current is SemanticExpression.Unary unary && SemanticAliasing.IsAddressTakenUnary(unary))
            {
                if (unary.Operand is not (SemanticExpression.Local
                    or SemanticExpression.Parameter
                    or SemanticExpression.Field { Receiver: SemanticExpression.Local or SemanticExpression.Parameter }))
                {
                    stack.Push(unary.Operand);
                }

                continue;
            }

            if (current is SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
                or SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef })
            {
                return true;
            }

            children.Clear();
            children.AddRange(SemanticExpressionWalk.Children(current));
            for (var i = children.Count - 1; i >= 0; i--)
            {
                stack.Push(children[i]);
            }
        }

        return false;
    }
}
