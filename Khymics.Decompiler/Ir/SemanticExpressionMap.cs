using System.Collections.Immutable;

namespace Khymics.Decompiler.Ir;

/// <summary>
/// 语义表达式的自底向上改写。先改子表达式，再把整棵重建好的表达式交给 <c>map</c>；
/// lambda 的直线体与块图都会进去。各处按种类手写一份 <c>with</c> 容易漏掉新增的表达式种类，
/// 统一放在这里。
/// </summary>
public static class SemanticExpressionMap
{
    public static SemanticExpression Map(
        SemanticExpression expression,
        Func<SemanticExpression, SemanticExpression> map)
    {
        ArgumentNullException.ThrowIfNull(expression);
        ArgumentNullException.ThrowIfNull(map);
        return Core(expression, map, lambdas: true);
    }

    /// <summary>
    /// 和 <see cref="Map(SemanticExpression, Func{SemanticExpression, SemanticExpression})"/> 一样，只是不进 lambda 的体：lambda 表达式只是造出一个委托，
    /// 体里的东西不在这条语句里执行（见 <see cref="SemanticExpressionWalk.Evaluated(SemanticExpression?)"/>）。问的是「这一句自己做了什么」的改写用它——
    /// 把宿主的异常对象、宿主这一点上的值代进去时，lambda 体里同样写法的节点说的是它自己的。lambda 结点本身照常交给 <paramref name="map"/>。
    /// </summary>
    public static SemanticExpression MapEvaluated(
        SemanticExpression expression,
        Func<SemanticExpression, SemanticExpression> map)
    {
        ArgumentNullException.ThrowIfNull(expression);
        ArgumentNullException.ThrowIfNull(map);
        return Core(expression, map, lambdas: false);
    }

    private static SemanticExpression Core(
        SemanticExpression expression,
        Func<SemanticExpression, SemanticExpression> map,
        bool lambdas,
        bool readsOnly = false)
    {
        System.Runtime.CompilerServices.RuntimeHelpers.EnsureSufficientExecutionStack();
        SemanticExpression rebuilt;
        switch (expression)
        {
            case SemanticExpression.Field field:
            {
                var receiver = field.Receiver is { } r ? Core(r, map, lambdas, readsOnly) : null;
                rebuilt = ReferenceEquals(receiver, field.Receiver) ? field : field with { Receiver = receiver };
                break;
            }
            case SemanticExpression.Binary binary:
            {
                var left = Core(binary.Left, map, lambdas, readsOnly);
                var right = Core(binary.Right, map, lambdas, readsOnly);
                rebuilt = ReferenceEquals(left, binary.Left) && ReferenceEquals(right, binary.Right)
                    ? binary
                    : binary with { Left = left, Right = right };
                break;
            }
            case SemanticExpression.Unary unary:
            {
                var operand = Core(unary.Operand, map, lambdas, readsOnly);
                rebuilt = ReferenceEquals(operand, unary.Operand) ? unary : unary with { Operand = operand };
                break;
            }
            case SemanticExpression.Call call:
            {
                var receiver = call.Receiver is { } r ? Core(r, map, lambdas, readsOnly) : null;
                var args = MapAll(call.Arguments, map, lambdas, readsOnly);
                var sret = call.StructureReturn is { } s ? Core(s, map, lambdas, readsOnly) : null;
                var hidden = call.HiddenMethodInfo is { } h ? Core(h, map, lambdas, readsOnly) : null;
                rebuilt = ReferenceEquals(receiver, call.Receiver)
                    && args == call.Arguments
                    && ReferenceEquals(sret, call.StructureReturn)
                    && ReferenceEquals(hidden, call.HiddenMethodInfo)
                    ? call
                    : call with { Receiver = receiver, Arguments = args, StructureReturn = sret, HiddenMethodInfo = hidden };
                break;
            }
            case SemanticExpression.RuntimeIntrinsic intrinsic:
            {
                var args = MapAll(intrinsic.Arguments, map, lambdas, readsOnly);
                var sret = intrinsic.StructureReturn is { } s ? Core(s, map, lambdas, readsOnly) : null;
                var floats = MapAll(intrinsic.FloatRegisters, map, lambdas, readsOnly);
                rebuilt = args == intrinsic.Arguments
                    && ReferenceEquals(sret, intrinsic.StructureReturn)
                    && floats == intrinsic.FloatRegisters
                    ? intrinsic
                    : intrinsic with { Arguments = args, StructureReturn = sret, FloatRegisters = floats };
                break;
            }
            case SemanticExpression.NewObject created:
            {
                var args = MapAll(created.Arguments, map, lambdas, readsOnly);
                rebuilt = args == created.Arguments ? created : created with { Arguments = args };
                break;
            }
            case SemanticExpression.NewArray array:
            {
                var length = Core(array.Length, map, lambdas, readsOnly);
                var extra = MapAll(array.ExtraLengths, map, lambdas, readsOnly);
                var elements = MapAll(array.Elements, map, lambdas, readsOnly);
                rebuilt = ReferenceEquals(length, array.Length)
                    && extra == array.ExtraLengths
                    && elements == array.Elements
                    ? array
                    : array with { Length = length, ExtraLengths = extra, Elements = elements };
                break;
            }
            case SemanticExpression.Lambda lambda when lambdas:
            {
                var body = readsOnly ? MapReadStatements(lambda.Body, map) : MapStatements(lambda.Body, map);
                var graph = lambda.Graph is { } g ? (readsOnly ? MapReadMethod(g, map) : Map(g, map)) : null;
                var structured = lambda.StructuredBody is { } st
                    ? (readsOnly ? Structuring.StructuredExpressionMap.MapReads(st, map) : Structuring.StructuredExpressionMap.Map(st, map))
                    : null;
                rebuilt = body == lambda.Body
                    && ReferenceEquals(graph, lambda.Graph)
                    && ReferenceEquals(structured, lambda.StructuredBody)
                    ? lambda
                    : lambda with { Body = body, Graph = graph, StructuredBody = structured };
                break;
            }
            case SemanticExpression.Await awaited:
            {
                var inner = Core(awaited.Expression, map, lambdas, readsOnly);
                rebuilt = ReferenceEquals(inner, awaited.Expression) ? awaited : awaited with { Expression = inner };
                break;
            }
            case SemanticExpression.ArrayElement element:
            {
                var array = Core(element.Array, map, lambdas, readsOnly);
                var index = Core(element.Index, map, lambdas, readsOnly);
                var second = element.Second is { } s ? Core(s, map, lambdas, readsOnly) : null;
                var extra = MapAll(element.ExtraIndices, map, lambdas, readsOnly);
                rebuilt = ReferenceEquals(array, element.Array)
                    && ReferenceEquals(index, element.Index)
                    && ReferenceEquals(second, element.Second)
                    && extra == element.ExtraIndices
                    ? element
                    : element with { Array = array, Index = index, Second = second, ExtraIndices = extra };
                break;
            }
            case SemanticExpression.StackAlloc stackAlloc:
            {
                var count = Core(stackAlloc.Count, map, lambdas, readsOnly);
                rebuilt = ReferenceEquals(count, stackAlloc.Count) ? stackAlloc : stackAlloc with { Count = count };
                break;
            }
            case SemanticExpression.Dereference deref:
            {
                var pointer = Core(deref.Pointer, map, lambdas, readsOnly);
                rebuilt = ReferenceEquals(pointer, deref.Pointer) ? deref : deref with { Pointer = pointer };
                break;
            }
            case SemanticExpression.AddressOf addr:
            {
                var target = readsOnly
                    ? MapTargetReads(addr.Target, map, lambdas)
                    : Core(addr.Target, map, lambdas, readsOnly);
                rebuilt = ReferenceEquals(target, addr.Target) ? addr : addr with { Target = target };
                break;
            }
            default:
                rebuilt = expression;
                break;
        }

        return map(rebuilt);
    }

    private static bool IsValueStorageChain(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Local or SemanticExpression.Parameter => expression.Type is TypeConstraint.ManagedValue,
        SemanticExpression.Field { IsStatic: false, Receiver: { } r } => expression.Type is TypeConstraint.ManagedValue && IsValueStorageChain(r),
        _ => false
    };

    private static SemanticExpression MapTargetReads(
        SemanticExpression target,
        Func<SemanticExpression, SemanticExpression> map,
        bool lambdas) =>
        target switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter => target,
            SemanticExpression.Field { Receiver: { } receiver } field =>
                (IsValueStorageChain(receiver)
                    ? receiver
                    : Core(receiver, map, lambdas, readsOnly: true)) is var nextReceiver
                && ReferenceEquals(nextReceiver, receiver)
                    ? target
                    : field with { Receiver = nextReceiver },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Core(element.Array, map, lambdas, readsOnly: true),
                Index = Core(element.Index, map, lambdas, readsOnly: true),
                Second = element.Second is { } second ? Core(second, map, lambdas, readsOnly: true) : null,
                ExtraIndices = MapAll(element.ExtraIndices, map, lambdas, readsOnly: true)
            },
            SemanticExpression.Dereference deref => deref with { Pointer = Core(deref.Pointer, map, lambdas, readsOnly: true) },
            SemanticExpression.RuntimeIntrinsic intrinsic => Core(intrinsic, map, lambdas, readsOnly: true),
            var other => other
        };

    /// <summary>
    /// 和 <see cref="Map(SemanticStatement, Func{SemanticExpression, SemanticExpression})"/> 一样，只是赋值目标本身（含值类型接收者链）不当读改写（引用类型接收者、数组下标、解引用地址仍是读）：换成读的写法的改写用它。
    /// <paramref name="written"/> 给出目标本身怎么改写（接收者、下标已经改过）；为空时不动。
    /// </summary>
    public static SemanticStatement MapReads(
        SemanticStatement statement,
        Func<SemanticExpression, SemanticExpression> map,
        Func<SemanticExpression, SemanticExpression>? written = null)
    {
        if (statement is not SemanticStatement.Assign assign)
        {
            return Core(statement, map, lambdas: true, readsOnly: true);
        }

        var target = MapTargetReads(assign.Target, map, lambdas: true);
        return assign with { Target = written?.Invoke(target) ?? target, Value = Core(assign.Value, map, lambdas: true, readsOnly: true) };
    }

    public static SemanticStatement Map(
        SemanticStatement statement,
        Func<SemanticExpression, SemanticExpression> map)
    {
        ArgumentNullException.ThrowIfNull(statement);
        ArgumentNullException.ThrowIfNull(map);
        return Core(statement, map, lambdas: true);
    }

    /// <inheritdoc cref="MapEvaluated(SemanticExpression, Func{SemanticExpression, SemanticExpression})"/>
    public static SemanticStatement MapEvaluated(
        SemanticStatement statement,
        Func<SemanticExpression, SemanticExpression> map)
    {
        ArgumentNullException.ThrowIfNull(statement);
        ArgumentNullException.ThrowIfNull(map);
        return Core(statement, map, lambdas: false);
    }

    private static SemanticStatement Core(
        SemanticStatement statement,
        Func<SemanticExpression, SemanticExpression> map,
        bool lambdas,
        bool readsOnly = false)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
            {
                var target = readsOnly
                    ? MapTargetReads(assign.Target, map, lambdas)
                    : Core(assign.Target, map, lambdas, readsOnly: false);
                var value = Core(assign.Value, map, lambdas, readsOnly);
                return ReferenceEquals(target, assign.Target) && ReferenceEquals(value, assign.Value)
                    ? assign
                    : assign with { Target = target, Value = value };
            }
            case SemanticStatement.Expression expression:
            {
                var value = Core(expression.Value, map, lambdas, readsOnly);
                return ReferenceEquals(value, expression.Value)
                    ? expression
                    : expression with { Value = value };
            }
            case SemanticStatement.Return { Value: { } value } returned:
            {
                var mapped = Core(value, map, lambdas, readsOnly);
                return ReferenceEquals(mapped, value)
                    ? returned
                    : returned with { Value = mapped };
            }
            case SemanticStatement.Throw { IsRethrow: false } thrown:
            {
                var mapped = Core(thrown.Value, map, lambdas, readsOnly);
                return ReferenceEquals(mapped, thrown.Value)
                    ? thrown
                    : thrown with { Value = mapped };
            }
            case SemanticStatement.StoreIntrinsic store:
            {
                var args = MapAll(store.Arguments, map, lambdas, readsOnly);
                return args == store.Arguments
                    ? store
                    : store with { Arguments = args };
            }
            case SemanticStatement.ConditionalBranch branch:
            {
                var cond = Core(branch.Condition, map, lambdas, readsOnly);
                return ReferenceEquals(cond, branch.Condition)
                    ? branch
                    : branch with { Condition = cond };
            }
            case SemanticStatement.IndirectBranch indirect:
            {
                var target = Core(indirect.Target, map, lambdas, readsOnly);
                return ReferenceEquals(target, indirect.Target)
                    ? indirect
                    : indirect with { Target = target };
            }
            default:
                return statement;
        }
    }

    /// <summary>逐块改写整个方法；块 id、入口、异常后继、局部符号表都保持不变。</summary>
    public static SemanticMethod Map(
        SemanticMethod method,
        Func<SemanticExpression, SemanticExpression> map) =>
        MapMethodCore(method, map, readsOnly: false);

    /// <summary>逐块改写整个方法中被读取的表达式位置（保护全部赋值左值及值类型接收者存储链）。</summary>
    public static SemanticMethod MapReads(
        SemanticMethod method,
        Func<SemanticExpression, SemanticExpression> map) =>
        MapMethodCore(method, map, readsOnly: true);

    private static SemanticMethod MapReadMethod(
        SemanticMethod method,
        Func<SemanticExpression, SemanticExpression> map) =>
        MapMethodCore(method, map, readsOnly: true);

    private static SemanticMethod MapMethodCore(
        SemanticMethod method,
        Func<SemanticExpression, SemanticExpression> map,
        bool readsOnly)
    {
        ArgumentNullException.ThrowIfNull(method);
        var rebuilt = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters);
        rebuilt.CopyMetadataFrom(method);
        foreach (var block in method.Blocks)
        {
            rebuilt.AddBlock(new SemanticBlock(
                block.Id,
                [.. block.Statements.Select(statement => readsOnly ? MapReads(statement, map) : Map(statement, map))],
                block.ExceptionSuccessors));
        }

        rebuilt.EntryBlockId = method.EntryBlockId;
        foreach (var diagnostic in method.Diagnostics.Items)
        {
            rebuilt.Diagnostics.Add(diagnostic);
        }

        return rebuilt;
    }

    private static ImmutableArray<SemanticExpression> MapAll(
        ImmutableArray<SemanticExpression> items,
        Func<SemanticExpression, SemanticExpression> map,
        bool lambdas = true,
        bool readsOnly = false)
    {
        if (items.IsDefaultOrEmpty)
        {
            return items;
        }

        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var i = 0; i < items.Length; i++)
        {
            var next = Core(items[i], map, lambdas, readsOnly);
            if (!ReferenceEquals(next, items[i]) && builder is null)
            {
                builder = items.ToBuilder();
            }

            if (builder is not null)
            {
                builder[i] = next;
            }
        }

        return builder is null ? items : builder.MoveToImmutable();
    }

    private static ImmutableArray<SemanticStatement> MapStatements(
        ImmutableArray<SemanticStatement> items,
        Func<SemanticExpression, SemanticExpression> map) =>
        MapStatementsCore(items, map, readsOnly: false);

    private static ImmutableArray<SemanticStatement> MapReadStatements(
        ImmutableArray<SemanticStatement> items,
        Func<SemanticExpression, SemanticExpression> map) =>
        MapStatementsCore(items, map, readsOnly: true);

    private static ImmutableArray<SemanticStatement> MapStatementsCore(
        ImmutableArray<SemanticStatement> items,
        Func<SemanticExpression, SemanticExpression> map,
        bool readsOnly)
    {
        if (items.IsDefaultOrEmpty)
        {
            return items;
        }

        ImmutableArray<SemanticStatement>.Builder? builder = null;
        for (var i = 0; i < items.Length; i++)
        {
            var next = readsOnly ? MapReads(items[i], map) : Map(items[i], map);
            if (!ReferenceEquals(next, items[i]) && builder is null)
            {
                builder = items.ToBuilder();
            }

            if (builder is not null)
            {
                builder[i] = next;
            }
        }

        return builder is null ? items : builder.MoveToImmutable();
    }
}

/// <summary>
/// 把一个方法体里的局部整体平移到另一段编号区间。闭包方法体并进外层方法当 lambda 时，两边的局部都从 0 起编，
/// 不平移就会被当成同一个变量（声明、定型、命名全串）。
/// </summary>
public static class SemanticLocalRenumbering
{
    private const int MaxWrapBuckets = 20_000;
    private static int s_serial;

    /// <summary>外层方法自己的局部都在这个数以下；每个并进来的 lambda 块图各占一段 <see cref="RangeSize"/> 宽的区间。</summary>
    public const int NestedBase = 1_000_000;

    public const int RangeSize = 100_000;

    /// <summary>在给定宿主方法内确定性分配下一段互不重叠的区间起点，彻底消除全局计数溢出与并行非确定性。</summary>
    public static int NextDisjointBase(SemanticMethod host)
    {
        ArgumentNullException.ThrowIfNull(host);
        return host.AllocateLambdaBucketBase();
    }

    /// <summary>无宿主引用时的安全分配：在 [1, MaxWrapBuckets] 范围内取模回绕，永不发生 int 负溢出。</summary>
    public static int NextDisjointBase()
    {
        var raw = (uint)Interlocked.Increment(ref s_serial);
        var bucket = (int)(raw % MaxWrapBuckets) + 1;
        return NestedBase + bucket * RangeSize;
    }

    /// <summary>
    /// 局部所属的编号段：外层方法的局部是 0，每个 lambda 块图各是自己的段号。作用域归一化只声明自己段里的局部——
    /// 别的段要么是外面捕获进来的（在外面声明），要么是更里层 lambda 的（在里面声明）。
    /// </summary>
    public static int Bucket(int localId) => localId < NestedBase ? 0 : localId / RangeSize;

    /// <summary>一个块图自己的局部所在的段：在直接语句里赋值的嵌套段局部中取最高段号（外层捕获段号更低，内层 lambda 在子节点里）。</summary>
    public static int OwnBucket(SemanticMethod graph)
    {
        ArgumentNullException.ThrowIfNull(graph);
        var own = -1;
        foreach (var statement in graph.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: >= NestedBase } local })
            {
                var bucket = Bucket(local.Id);
                if (bucket > own)
                {
                    own = bucket;
                }
            }
        }

        return own;
    }

    public static SemanticMethod Shift(SemanticMethod method, int offset)
    {
        if (offset == 0)
        {
            return method;
        }

        var shifted = SemanticExpressionMap.Map(
            method,
            expression => expression is SemanticExpression.Local local
                ? local with { Id = ShiftId(local.Id, offset) }
                : expression);
        foreach (var symbol in method.Locals.Symbols.Values)
        {
            var nextId = ShiftId(symbol.Id, offset);
            shifted.Locals.Declare(symbol with { Id = nextId, ScopeBucket = Bucket(nextId) });
        }

        return shifted;
    }

    internal static int ShiftId(int id, int offset)
    {
        var sum = (long)id + offset;
        if (sum >= 0 && sum <= int.MaxValue)
        {
            return (int)sum;
        }

        var slot = Math.Abs(id % RangeSize);
        var idBucket = id >= NestedBase ? (long)(id - NestedBase) / RangeSize : 0L;
        var offsetBucket = offset >= NestedBase ? (long)(offset - NestedBase) / RangeSize : (long)offset / RangeSize;
        var wrappedBucket = (int)((ulong)(idBucket + offsetBucket + 1) % MaxWrapBuckets) + 1;
        return NestedBase + wrappedBucket * RangeSize + slot;
    }
}
