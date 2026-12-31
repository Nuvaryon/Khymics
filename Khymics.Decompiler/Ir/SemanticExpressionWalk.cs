namespace Khymics.Decompiler.Ir;

/// <summary>
/// 语义表达式的先序遍历。各处都要"这条语句里出现了哪些局部"这类问题，各写一份容易漏掉
/// 新增的表达式种类。
/// </summary>
public static class SemanticExpressionWalk
{
    public static IEnumerable<SemanticExpression> All(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign assign =>
                All(assign.Target).Concat(All(assign.Value)),
            SemanticStatement.Expression expression => All(expression.Value),
            SemanticStatement.Return { Value: { } value } => All(value),
            SemanticStatement.Throw { IsRethrow: false } thrown => All(thrown.Value),
            SemanticStatement.StoreIntrinsic store => store.Arguments.SelectMany(All),
            SemanticStatement.ConditionalBranch branch => All(branch.Condition),
            SemanticStatement.IndirectBranch indirect => All(indirect.Target),
            _ => []
        };

    public static IEnumerable<SemanticExpression> All(SemanticExpression? expression)
    {
        if (expression is null)
        {
            yield break;
        }

        // 显式栈先序遍历：时间复杂度 O(N)（避免递归 yield return 的 O(depth^2)）且杜绝深树栈溢出。
        var stack = new Stack<SemanticExpression>();
        var children = new List<SemanticExpression>(4);
        stack.Push(expression);
        while (stack.Count > 0)
        {
            var current = stack.Pop();
            yield return current;
            children.Clear();
            children.AddRange(Children(current));
            for (var i = children.Count - 1; i >= 0; i--)
            {
                stack.Push(children[i]);
            }
        }
    }

    /// <summary>
    /// 这条语句自己执行到的表达式：不进 lambda 的体。lambda 表达式只是造出一个委托，体里的调用（连同它自己的异常落地点脚手架）
    /// 不在这条语句里执行。问「这一句做了什么」（收尾 catch、展开、抛出）用这个；问「这个局部还有没有人读」用 <see cref="All(SemanticStatement)"/>。
    /// </summary>
    public static IEnumerable<SemanticExpression> Evaluated(SemanticStatement statement) =>
        Roots(statement).SelectMany(Evaluated);

    /// <inheritdoc cref="Evaluated(SemanticStatement)"/>
    public static IEnumerable<SemanticExpression> Evaluated(SemanticExpression? expression)
    {
        if (expression is null)
        {
            yield break;
        }

        var stack = new Stack<SemanticExpression>();
        var children = new List<SemanticExpression>(4);
        stack.Push(expression);
        while (stack.Count > 0)
        {
            var current = stack.Pop();
            yield return current;
            if (current is SemanticExpression.Lambda)
            {
                continue;
            }

            children.Clear();
            children.AddRange(Children(current));
            for (var i = children.Count - 1; i >= 0; i--)
            {
                stack.Push(children[i]);
            }
        }
    }

    /// <summary>
    /// 按求值的后序访问可能执行的表达式。接收者、实参先于调用，lambda 体不执行。
    /// 短路和条件表达式包含所有可能分支，适用于收集可能的写入，不能据此认定某个分支必执行。
    /// </summary>
    public static IEnumerable<SemanticExpression> EvaluatedPostOrder(SemanticStatement statement)
    {
        var stack = new Stack<(SemanticExpression Expression, bool Expanded)>();
        var children = new List<SemanticExpression>(4);
        foreach (var root in Roots(statement))
        {
            stack.Push((root, false));
            while (stack.TryPop(out var next))
            {
                var current = next.Expression;
                if (next.Expanded || current is SemanticExpression.Lambda)
                {
                    yield return current;
                    continue;
                }

                if (current is SemanticExpression.NewObject { Members: { IsDefaultOrEmpty: false } members } initObj)
                {
                    var ctorArgCount = Math.Max(0, initObj.Arguments.Length - members.Length);
                    for (var i = initObj.Arguments.Length - 1; i >= ctorArgCount; i--)
                    {
                        stack.Push((initObj.Arguments[i], false));
                    }

                    stack.Push((current, true));
                    for (var i = ctorArgCount - 1; i >= 0; i--)
                    {
                        stack.Push((initObj.Arguments[i], false));
                    }

                    continue;
                }

                children.Clear();
                children.AddRange(Children(current));
                stack.Push((current, true));
                for (var i = children.Count - 1; i >= 0; i--)
                {
                    stack.Push((children[i], false));
                }
            }
        }
    }

    /// <summary>直接子表达式（lambda 体里的语句按其表达式展开）。</summary>
    public static IEnumerable<SemanticExpression> Children(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Field field => Wrap(field.Receiver),
            SemanticExpression.Binary binary => Wrap(binary.Left, binary.Right),
            SemanticExpression.Unary unary => Wrap(unary.Operand),
            SemanticExpression.Call call => Wrap(call.Receiver, call.StructureReturn, call.HiddenMethodInfo)
                .Concat(call.Arguments),
            SemanticExpression.RuntimeIntrinsic intrinsic => (intrinsic.StructureReturn is { } structureReturn
                    ? intrinsic.Arguments.Append(structureReturn)
                    : intrinsic.Arguments)
                .Concat(intrinsic.FloatRegisters.IsDefault ? [] : intrinsic.FloatRegisters),
            SemanticExpression.NewObject allocation => allocation.Arguments,
            SemanticExpression.NewArray allocation => allocation.Lengths.Concat(allocation.Elements.IsDefault ? [] : allocation.Elements),
            SemanticExpression.Lambda lambda => lambda.StructuredBody is { } structured
                && StructuredBodyBridge.Adapter is { } adapter
                    ? adapter.DirectRoots(structured)
                    : lambda.BodyStatements.SelectMany(Roots),
            SemanticExpression.Await awaitExpression => Wrap(awaitExpression.Expression),
            SemanticExpression.ArrayElement element => element.ExtraIndices.IsDefaultOrEmpty
                ? Wrap(element.Array, element.Index, element.Second)
                : Wrap(element.Array, element.Index, element.Second).Concat(element.ExtraIndices),
            SemanticExpression.StackAlloc stackAlloc => Wrap(stackAlloc.Count),
            SemanticExpression.Dereference deref => Wrap(deref.Pointer),
            SemanticExpression.AddressOf addr => Wrap(addr.Target),
            _ => []
        };

    /// <summary>一条语句直接持有的表达式（不展开子表达式）。</summary>
    public static IEnumerable<SemanticExpression> Roots(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign assign => Wrap(assign.Target, assign.Value),
            SemanticStatement.Expression expression => Wrap(expression.Value),
            SemanticStatement.Return { Value: { } value } => Wrap(value),
            SemanticStatement.Throw { IsRethrow: false } thrown => Wrap(thrown.Value),
            SemanticStatement.StoreIntrinsic store => store.Arguments,
            SemanticStatement.ConditionalBranch branch => Wrap(branch.Condition),
            SemanticStatement.IndirectBranch indirect => Wrap(indirect.Target),
            _ => []
        };

    /// <summary>
    /// 整个方法里最深的表达式嵌套层数。用显式栈而不是递归：这个数正是用来在表达式失控
    /// （定义链成环、每趟代入翻一倍）时提前止损的，量它自己不能先把栈用光。
    /// </summary>
    public static int MaxDepth(SemanticMethod method)
    {
        var deepest = 0;
        var pending = new Stack<(SemanticExpression Expression, int Depth)>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                foreach (var root in Roots(statement))
                {
                    pending.Push((root, 1));
                }
            }
        }

        while (pending.Count > 0)
        {
            var (expression, depth) = pending.Pop();
            deepest = Math.Max(deepest, depth);
            foreach (var child in Children(expression))
            {
                pending.Push((child, depth + 1));
            }
        }

        return deepest;
    }

    private static IEnumerable<SemanticExpression> Wrap(params SemanticExpression?[] items) =>
        items.Where(item => item is not null)!;
}
