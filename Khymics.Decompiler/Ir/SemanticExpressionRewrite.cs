using System.Collections.Immutable;

namespace Khymics.Decompiler.Ir;

/// <summary>
/// 语义表达式的自底向上重写：先重写子表达式，再把结果交给 <c>rewrite</c>。
/// 与 <see cref="SemanticExpressionWalk"/> 对应的子节点清单保持一致，
/// 避免每条 pass 各写一份、漏掉新增的表达式种类。子树没变时返回原引用。
/// </summary>
public static class SemanticExpressionRewrite
{
    public static SemanticStatement Statement(
        SemanticStatement statement,
        Func<SemanticExpression, SemanticExpression> rewrite,
        bool descendIntoLambdas = false)
    {
        ArgumentNullException.ThrowIfNull(statement);
        ArgumentNullException.ThrowIfNull(rewrite);
        return StatementCore(statement, rewrite, descendIntoLambdas, readsOnly: false);
    }

    /// <summary>
    /// 只重写语句中被「读取」的表达式位置：当语句是向裸局部/参数或值类型接收者字段链赋值（如 <c>assign local = rhs</c>、
    /// <c>s.inner.x = rhs</c>）时，绝不改写作为被修改存储的左值本身（防止值替换把 <c>assign x = v</c> 破坏成 <c>assign 0 = v</c>，
    /// 或把 <c>s.x = v</c> 改写为修改源结构体 <c>a.x = v</c>）；
    /// 对引用类型接收者（<c>obj.f = v</c> / <c>obj.s.x = v</c>）、数组下标（含 2D/3D+ <c>Second</c>/<c>ExtraIndices</c>）
    /// 与解引用地址（<c>*p = v</c>）则正常重写其被读取的子表达式。
    /// </summary>
    public static SemanticStatement StatementReads(
        SemanticStatement statement,
        Func<SemanticExpression, SemanticExpression> rewrite,
        bool descendIntoLambdas = false)
    {
        ArgumentNullException.ThrowIfNull(statement);
        ArgumentNullException.ThrowIfNull(rewrite);
        if (statement is not SemanticStatement.Assign assign)
        {
            return StatementCore(statement, rewrite, descendIntoLambdas, readsOnly: true);
        }

        var value = ExpressionCore(assign.Value, rewrite, descendIntoLambdas, readsOnly: true);
        var target = RewriteTargetReads(assign.Target, rewrite, descendIntoLambdas, readsOnly: true);
        return ReferenceEquals(target, assign.Target) && ReferenceEquals(value, assign.Value)
            ? statement
            : assign with { Target = target, Value = value };
    }

    private static SemanticStatement StatementCore(
        SemanticStatement statement,
        Func<SemanticExpression, SemanticExpression> rewrite,
        bool descendIntoLambdas,
        bool readsOnly)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
            {
                var target = readsOnly
                    ? RewriteTargetReads(assign.Target, rewrite, descendIntoLambdas, readsOnly: true)
                    : ExpressionCore(assign.Target, rewrite, descendIntoLambdas, readsOnly: false);
                var value = ExpressionCore(assign.Value, rewrite, descendIntoLambdas, readsOnly);
                return ReferenceEquals(target, assign.Target) && ReferenceEquals(value, assign.Value)
                    ? statement
                    : assign with { Target = target, Value = value };
            }

            case SemanticStatement.Expression expression:
            {
                var value = ExpressionCore(expression.Value, rewrite, descendIntoLambdas, readsOnly);
                return ReferenceEquals(value, expression.Value) ? statement : expression with { Value = value };
            }

            case SemanticStatement.Return { Value: { } returned } ret:
            {
                var value = ExpressionCore(returned, rewrite, descendIntoLambdas, readsOnly);
                return ReferenceEquals(value, returned) ? statement : ret with { Value = value };
            }

            case SemanticStatement.Throw { IsRethrow: false } thrown:
            {
                var value = ExpressionCore(thrown.Value, rewrite, descendIntoLambdas, readsOnly);
                return ReferenceEquals(value, thrown.Value) ? statement : thrown with { Value = value };
            }

            case SemanticStatement.StoreIntrinsic store:
            {
                var arguments = Arguments(store.Arguments, rewrite, descendIntoLambdas, readsOnly);
                return arguments == store.Arguments ? statement : store with { Arguments = arguments };
            }

            case SemanticStatement.ConditionalBranch branch:
            {
                var condition = ExpressionCore(branch.Condition, rewrite, descendIntoLambdas, readsOnly);
                return ReferenceEquals(condition, branch.Condition)
                    ? statement
                    : branch with { Condition = condition };
            }

            case SemanticStatement.IndirectBranch indirect:
            {
                var target = ExpressionCore(indirect.Target, rewrite, descendIntoLambdas, readsOnly);
                return ReferenceEquals(target, indirect.Target) ? statement : indirect with { Target = target };
            }

            default:
                return statement;
        }
    }

    private static bool IsValueStorageChain(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Local or SemanticExpression.Parameter => expression.Type is TypeConstraint.ManagedValue,
        SemanticExpression.Field { IsStatic: false, Receiver: { } r } => expression.Type is TypeConstraint.ManagedValue && IsValueStorageChain(r),
        _ => false
    };

    private static SemanticExpression RewriteTargetReads(
        SemanticExpression target,
        Func<SemanticExpression, SemanticExpression> rewrite,
        bool descendIntoLambdas,
        bool readsOnly) =>
        target switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter => target,
            SemanticExpression.Field { Receiver: { } receiver } field =>
                (IsValueStorageChain(receiver)
                    ? receiver
                    : ExpressionCore(receiver, rewrite, descendIntoLambdas, readsOnly)) is var nextReceiver
                && ReferenceEquals(nextReceiver, receiver)
                    ? target
                    : field with { Receiver = nextReceiver },
            SemanticExpression.ArrayElement element =>
                RewriteElement(element, rewrite, descendIntoLambdas, readsOnly),
            SemanticExpression.Dereference deref =>
                ExpressionCore(deref.Pointer, rewrite, descendIntoLambdas, readsOnly) is var nextPointer
                && ReferenceEquals(nextPointer, deref.Pointer)
                    ? target
                    : deref with { Pointer = nextPointer },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                ExpressionCore(intrinsic, rewrite, descendIntoLambdas, readsOnly),
            _ => target
        };

    public static SemanticExpression Expression(
        SemanticExpression expression,
        Func<SemanticExpression, SemanticExpression> rewrite,
        bool descendIntoLambdas = false)
    {
        ArgumentNullException.ThrowIfNull(expression);
        ArgumentNullException.ThrowIfNull(rewrite);
        return ExpressionCore(expression, rewrite, descendIntoLambdas, readsOnly: false);
    }

    private static SemanticExpression ExpressionCore(
        SemanticExpression expression,
        Func<SemanticExpression, SemanticExpression> rewrite,
        bool descendIntoLambdas,
        bool readsOnly)
    {
        System.Runtime.CompilerServices.RuntimeHelpers.EnsureSufficientExecutionStack();
        var children = expression switch
        {
            SemanticExpression.Field field when field.Receiver is { } receiver =>
                ExpressionCore(receiver, rewrite, descendIntoLambdas, readsOnly) is var next && ReferenceEquals(next, receiver)
                    ? expression
                    : field with { Receiver = next },
            SemanticExpression.Binary binary => RewriteBinary(binary, rewrite, descendIntoLambdas, readsOnly),
            SemanticExpression.Unary unary =>
                ExpressionCore(unary.Operand, rewrite, descendIntoLambdas, readsOnly) is var operand && ReferenceEquals(operand, unary.Operand)
                    ? expression
                    : unary with { Operand = operand },
            SemanticExpression.Call call => RewriteCall(call, rewrite, descendIntoLambdas, readsOnly),
            SemanticExpression.RuntimeIntrinsic intrinsic => RewriteIntrinsic(intrinsic, rewrite, descendIntoLambdas, readsOnly),
            SemanticExpression.NewObject allocation =>
                Arguments(allocation.Arguments, rewrite, descendIntoLambdas, readsOnly) is var arguments && arguments == allocation.Arguments
                    ? expression
                    : allocation with { Arguments = arguments },
            SemanticExpression.NewArray allocation =>
                ExpressionCore(allocation.Length, rewrite, descendIntoLambdas, readsOnly) is var length
                && Arguments(allocation.ExtraLengths, rewrite, descendIntoLambdas, readsOnly) is var extraLengths
                && Arguments(allocation.Elements, rewrite, descendIntoLambdas, readsOnly) is var elements
                && ReferenceEquals(length, allocation.Length)
                && extraLengths == allocation.ExtraLengths
                && elements == allocation.Elements
                    ? expression
                    : allocation with { Length = length, ExtraLengths = extraLengths, Elements = elements },
            SemanticExpression.Lambda lambda when descendIntoLambdas => RewriteLambda(lambda, rewrite, readsOnly),
            SemanticExpression.Await awaited =>
                ExpressionCore(awaited.Expression, rewrite, descendIntoLambdas, readsOnly) is var inner && ReferenceEquals(inner, awaited.Expression)
                    ? expression
                    : awaited with { Expression = inner },
            SemanticExpression.ArrayElement element => RewriteElement(element, rewrite, descendIntoLambdas, readsOnly),
            SemanticExpression.StackAlloc stackAlloc =>
                ExpressionCore(stackAlloc.Count, rewrite, descendIntoLambdas, readsOnly) is var count && ReferenceEquals(count, stackAlloc.Count)
                    ? expression
                    : stackAlloc with { Count = count },
            SemanticExpression.Dereference deref =>
                ExpressionCore(deref.Pointer, rewrite, descendIntoLambdas, readsOnly) is var pointer && ReferenceEquals(pointer, deref.Pointer)
                    ? expression
                    : deref with { Pointer = pointer },
            SemanticExpression.AddressOf addr =>
                (readsOnly
                    ? RewriteTargetReads(addr.Target, rewrite, descendIntoLambdas, readsOnly)
                    : ExpressionCore(addr.Target, rewrite, descendIntoLambdas, readsOnly)) is var target
                && ReferenceEquals(target, addr.Target)
                    ? expression
                    : addr with { Target = target },
            _ => expression
        };
        return rewrite(children);
    }

    private static SemanticExpression RewriteIntrinsic(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        Func<SemanticExpression, SemanticExpression> rewrite,
        bool descendIntoLambdas,
        bool readsOnly)
    {
        var arguments = Arguments(intrinsic.Arguments, rewrite, descendIntoLambdas, readsOnly);
        var structure = intrinsic.StructureReturn is { } slot ? ExpressionCore(slot, rewrite, descendIntoLambdas, readsOnly) : null;
        var floats = Arguments(intrinsic.FloatRegisters, rewrite, descendIntoLambdas, readsOnly);
        return arguments == intrinsic.Arguments
            && ReferenceEquals(structure, intrinsic.StructureReturn)
            && floats == intrinsic.FloatRegisters
                ? intrinsic
                : intrinsic with { Arguments = arguments, StructureReturn = structure, FloatRegisters = floats };
    }

    private static SemanticExpression RewriteLambda(
        SemanticExpression.Lambda lambda,
        Func<SemanticExpression, SemanticExpression> rewrite,
        bool readsOnly)
    {
        var bodyChanged = false;
        var nextBody = lambda.Body;
        if (!lambda.Body.IsDefaultOrEmpty)
        {
            ImmutableArray<SemanticStatement>.Builder? builder = null;
            for (var i = 0; i < lambda.Body.Length; i++)
            {
                var next = StatementCore(lambda.Body[i], rewrite, descendIntoLambdas: true, readsOnly);
                if (!ReferenceEquals(next, lambda.Body[i]))
                {
                    builder ??= lambda.Body.ToBuilder();
                    builder[i] = next;
                    bodyChanged = true;
                }
            }

            if (builder is not null)
            {
                nextBody = builder.ToImmutable();
            }
        }

        SemanticMethod? nextGraph = lambda.Graph;
        var graphChanged = false;
        if (lambda.Graph is { } graph)
        {
            var rebuilt = new SemanticMethod(graph.Method, graph.IsStatic, graph.ReturnType, graph.Parameters)
            {
                EntryBlockId = graph.EntryBlockId
            };
            rebuilt.CopyMetadataFrom(graph);
            foreach (var block in graph.Blocks)
            {
                ImmutableArray<SemanticStatement>.Builder? builder = null;
                for (var i = 0; i < block.Statements.Length; i++)
                {
                    var next = StatementCore(block.Statements[i], rewrite, descendIntoLambdas: true, readsOnly);
                    if (!ReferenceEquals(next, block.Statements[i]))
                    {
                        builder ??= block.Statements.ToBuilder();
                        builder[i] = next;
                        graphChanged = true;
                    }
                }

                rebuilt.AddBlock(builder is null
                    ? block
                    : block with { Statements = builder.ToImmutable() });
            }

            if (graphChanged)
            {
                foreach (var diagnostic in graph.Diagnostics.Items)
                {
                    rebuilt.Diagnostics.Add(diagnostic);
                }

                nextGraph = rebuilt;
            }
        }

        var nextStructured = lambda.StructuredBody is { } structured
            ? (readsOnly
                ? Structuring.StructuredExpressionMap.MapReads(structured, rewrite)
                : Structuring.StructuredExpressionMap.Map(structured, rewrite))
            : null;
        return !bodyChanged && !graphChanged && ReferenceEquals(nextStructured, lambda.StructuredBody)
            ? lambda
            : lambda with { Body = nextBody, Graph = nextGraph, StructuredBody = nextStructured };
    }

    private static SemanticExpression RewriteBinary(
        SemanticExpression.Binary binary,
        Func<SemanticExpression, SemanticExpression> rewrite,
        bool descendIntoLambdas,
        bool readsOnly)
    {
        var left = ExpressionCore(binary.Left, rewrite, descendIntoLambdas, readsOnly);
        var right = ExpressionCore(binary.Right, rewrite, descendIntoLambdas, readsOnly);
        return ReferenceEquals(left, binary.Left) && ReferenceEquals(right, binary.Right)
            ? binary
            : binary with { Left = left, Right = right };
    }

    private static SemanticExpression RewriteCall(
        SemanticExpression.Call call,
        Func<SemanticExpression, SemanticExpression> rewrite,
        bool descendIntoLambdas,
        bool readsOnly)
    {
        var receiver = call.Receiver is { } existing ? ExpressionCore(existing, rewrite, descendIntoLambdas, readsOnly) : null;
        var structure = call.StructureReturn is { } slot ? ExpressionCore(slot, rewrite, descendIntoLambdas, readsOnly) : null;
        var arguments = Arguments(call.Arguments, rewrite, descendIntoLambdas, readsOnly);
        var hidden = call.HiddenMethodInfo is { } info ? ExpressionCore(info, rewrite, descendIntoLambdas, readsOnly) : null;
        return ReferenceEquals(receiver, call.Receiver)
            && ReferenceEquals(structure, call.StructureReturn)
            && ReferenceEquals(hidden, call.HiddenMethodInfo)
            && arguments == call.Arguments
                ? call
                : call with { Receiver = receiver, StructureReturn = structure, Arguments = arguments, HiddenMethodInfo = hidden };
    }

    private static SemanticExpression RewriteElement(
        SemanticExpression.ArrayElement element,
        Func<SemanticExpression, SemanticExpression> rewrite,
        bool descendIntoLambdas,
        bool readsOnly)
    {
        var array = ExpressionCore(element.Array, rewrite, descendIntoLambdas, readsOnly);
        var index = ExpressionCore(element.Index, rewrite, descendIntoLambdas, readsOnly);
        var second = element.Second is { } existing ? ExpressionCore(existing, rewrite, descendIntoLambdas, readsOnly) : null;
        var extra = Arguments(element.ExtraIndices, rewrite, descendIntoLambdas, readsOnly);
        return ReferenceEquals(array, element.Array)
            && ReferenceEquals(index, element.Index)
            && ReferenceEquals(second, element.Second)
            && extra == element.ExtraIndices
                ? element
                : element with { Array = array, Index = index, Second = second, ExtraIndices = extra };
    }

    private static ImmutableArray<SemanticExpression> Arguments(
        ImmutableArray<SemanticExpression> arguments,
        Func<SemanticExpression, SemanticExpression> rewrite,
        bool descendIntoLambdas,
        bool readsOnly)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var index = 0; index < arguments.Length; index++)
        {
            var next = ExpressionCore(arguments[index], rewrite, descendIntoLambdas, readsOnly);
            if (ReferenceEquals(next, arguments[index]))
            {
                continue;
            }

            builder ??= arguments.ToBuilder();
            builder[index] = next;
        }

        return builder is null ? arguments : builder.ToImmutable();
    }
}
