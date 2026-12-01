using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 寄存器里算好的是一处存储的地址（<c>add x21, x19, #0x14c</c>），读内存折叠把它的定义写成那处存储（<c>x21 = this.hit</c>）——IR 里没有「引用局部」，
/// 按约定这颗局部就代表那处存储。它在按地址用的位置上（值类型实例方法的接收者、ref / out / in 实参、取它的字段来读写）就是那处存储本身，
/// 求值在使用的那一刻。留成一颗值局部的话，声明处就读了一份快照：定义和使用之间那处存储被写过
/// （<c>this.hit = Physics2D.Raycast(…); if (this.hit) { … this.hit.point … }</c>，地址在调用之前就算好了），用的就成了旧值——
/// MoreMountains MMConeOfVision2D.RaycastAtAngle 读的是上一次射线的结果，没有任何残留。
///
/// 这里把存储代回这些位置，代完没人读的定义删掉。三条前提，都是机器码上的事实：
/// <list type="bullet">
/// <item>局部是不是地址由调用方给（<paramref name="addressLocals"/>）：定义本来是一条地址运算、就在这一趟收成存储的那些。
/// 真的一次读（<c>ldr</c> / <c>ldp</c> 把整颗值读进寄存器）是快照，不能挪；也不跨趟记——之后别的趟可能把读出来的副本并进同一个局部。</item>
/// <item>地址只由寄存器里的值算出来（<see cref="AddressFromRegisters"/>）：基址本身是从内存读出来的引用（<c>this.a.b</c> 的 <c>this.a</c>）时，
/// 重新求值到的可能是另一个对象。</item>
/// <item>那些寄存器从赋值到使用没被改写（<see cref="SemanticValueStability.IsAddressUnchangedSinceAssigned"/>）：地址还是那一个。</item>
/// </list>
/// </summary>
internal static class StorageAliasFolding
{
    public static SemanticMethod Apply(SemanticMethod method, IReadOnlySet<int> addressLocals)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(addressLocals);
        var aliases = Aliases(method, addressLocals);
        if (aliases.Count == 0)
        {
            return method;
        }

        var stability = new SemanticValueStability(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var defined } } && aliases.ContainsKey(defined))
                {
                    continue;
                }

                var at = index;
                SemanticExpression? Storage(SemanticExpression? operand, int depth = 0)
                {
                    if (depth > 8
                        || operand is not SemanticExpression.Local local
                        || !aliases.TryGetValue(local.Id, out var storage)
                        || !stability.IsAddressUnchangedSinceAssigned(local.Id, storage, block.Id, at))
                    {
                        return null;
                    }

                    // 存储自己的接收者也是一颗地址局部（`x22 = &x21.sub`）：一路代到底，不然外面那一层又成了快照。
                    return storage is SemanticExpression.Field { Receiver: { } inner } field && Storage(inner, depth + 1) is { } outer
                        ? field with { Receiver = outer }
                        : storage;
                }

                var next = SemanticExpressionRewrite.Statement(statements[index], expression => expression switch
                {
                    SemanticExpression.Call call => Bind(call, operand => Storage(operand)),
                    SemanticExpression.Field { IsStatic: false, Receiver: var receiver } field when Storage(receiver) is { } storage =>
                        field with { Receiver = storage },
                    _ => expression
                });
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        if (rewritten.Count == 0)
        {
            return method;
        }

        var result = SemanticReachability.KeepReachable(method, rewritten);
        // 代完之后没人读的地址定义删掉（地址运算没有副作用）。一颗地址从另一颗加位移来的时候，外面那颗删了里面那颗才没人读：删到不动为止。
        for (var round = 0; round < aliases.Count; round++)
        {
            var read = result.Blocks
                .SelectMany(block => block.Statements)
                .SelectMany(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
                    ? SemanticExpressionWalk.All(value)
                    : SemanticExpressionWalk.All(statement))
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .ToHashSet();
            var dropped = new Dictionary<int, SemanticBlock>();
            foreach (var block in result.Blocks)
            {
                var kept = block.Statements
                    .Where(statement => statement is not SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id } } || !aliases.ContainsKey(id) || read.Contains(id))
                    .ToImmutableArray();
                if (kept.Length != block.Statements.Length)
                {
                    dropped[block.Id] = new SemanticBlock(block.Id, kept, block.ExceptionSuccessors);
                }
            }

            if (dropped.Count == 0)
            {
                break;
            }

            result = SemanticReachability.KeepReachable(result, dropped);
        }

        return result;
    }

    /// <summary>
    /// 整个方法里只赋过一次、赋的是一处存储的地址局部。<see cref="SemanticDefinitions.Collect(SemanticMethod)"/> 不能用：它把按引用交出去的、
    /// 按部分写过的局部都当成「值变了」丢掉，而对地址局部来说那几处改的是存储里的内容——正是这里要代回去的位置。
    /// </summary>
    private static Dictionary<int, SemanticExpression> Aliases(SemanticMethod method, IReadOnlySet<int> addressLocals)
    {
        var assigned = new Dictionary<int, (int Count, SemanticExpression Value)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } && addressLocals.Contains(target.Id))
            {
                assigned[target.Id] = (assigned.GetValueOrDefault(target.Id).Count + 1, value);
            }

            // lambda / 局部函数体里给外层局部赋值也是一次定义（按引用捕获）。
            foreach (var lambda in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Lambda>())
            {
                foreach (var inner in lambda.BodyStatements)
                {
                    if (inner is SemanticStatement.Assign { Target: SemanticExpression.Local captured, Value: var written } && addressLocals.Contains(captured.Id))
                    {
                        assigned[captured.Id] = (assigned.GetValueOrDefault(captured.Id).Count + 1, written);
                    }
                }
            }
        }

        return assigned
            .Where(entry => entry.Value.Count == 1
                && entry.Value.Value is SemanticExpression.Field or SemanticExpression.ArrayElement
                && AddressFromRegisters(entry.Value.Value)
                && !SemanticExpressionWalk.All(entry.Value.Value).Any(item => item is SemanticExpression.Local local && local.Id == entry.Key))
            .ToDictionary(entry => entry.Key, entry => entry.Value.Value);
    }

    /// <summary>
    /// 存储的地址只由寄存器里的值决定：基址是局部 / 形参，下标是不读内存的式子，中间只穿过内嵌的值类型字段（那是加位移，不是读内存）；
    /// 静态字段的地址是定死的。基址是一次引用读（<c>this.a.b</c>：先读出 <c>this.a</c> 这个对象）时，地址跟着那处内存变——
    /// 机器码里那次读发生在算地址的时候，到使用点再读一遍得到的可能是另一个对象。
    /// </summary>
    private static bool AddressFromRegisters(SemanticExpression storage) => storage switch
    {
        SemanticExpression.Field { IsStatic: true } => true,
        SemanticExpression.Field { Receiver: SemanticExpression.Field or SemanticExpression.ArrayElement } field =>
            field.Receiver.Type is TypeConstraint.ManagedValue && AddressFromRegisters(field.Receiver),
        SemanticExpression.Field { Receiver: { } receiver } => IsRegisterValue(receiver),
        SemanticExpression.ArrayElement element =>
            IsRegisterValue(element.Array) && IsRegisterValue(element.Index) && (element.Second is null || IsRegisterValue(element.Second)),
        _ => false
    };

    private static bool IsRegisterValue(SemanticExpression value) =>
        SemanticExpressionWalk.All(value).All(item => item
            is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Constant
            or SemanticExpression.Binary
            or SemanticExpression.Unary);

    /// <summary>调用里按地址用的位置：值类型实例方法的接收者（this 是地址），声明成按引用的形参上的实参。</summary>
    private static SemanticExpression Bind(SemanticExpression.Call call, Func<SemanticExpression?, SemanticExpression?> storage)
    {
        var receiver = call.Receiver is { Type: TypeConstraint.ManagedValue } && storage(call.Receiver) is { } aliased ? aliased : call.Receiver;
        var arguments = call.Arguments;
        if (!call.ParameterTypes.IsDefaultOrEmpty)
        {
            for (var index = 0; index < arguments.Length && index < call.ParameterTypes.Length; index++)
            {
                if (call.ParameterTypes[index] is TypeConstraint.ManagedByRef && storage(arguments[index]) is { } passed)
                {
                    arguments = arguments.SetItem(index, passed);
                }
            }
        }

        return ReferenceEquals(receiver, call.Receiver) && arguments == call.Arguments
            ? call
            : call with { Receiver = receiver, Arguments = arguments };
    }

    private static readonly bool s_traceInteriorAlias = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ALIAS") == "1";

    /// <summary>
    /// 经来源引擎证实为对象/静态存储内部地址的局部（<see cref="Analysis.Origins.OriginScope.IsInteriorAddress"/>）：
    /// 定义收成稳定字段路径后，该局部是存储别名而非值快照，直接用字段路径替换全部使用并删去定义。
    /// </summary>
    public static (SemanticMethod Method, int Folded) ApplyInteriorAliases(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (Analysis.Origins.OriginScope.CurrentTypes is null)
        {
            return (method, 0);
        }

        var assigned = new Dictionary<int, int>();
        var parameters = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local target }:
                    assigned[target.Id] = assigned.GetValueOrDefault(target.Id) + 1;
                    break;
                case SemanticStatement.Assign { Target: SemanticExpression.Parameter parameter }:
                    parameters.Add(parameter.Index);
                    break;
            }
        }

        static bool IsStableStoragePath(SemanticExpression.Field storage, Dictionary<int, int> assignedCounts, HashSet<int> assignedParams) =>
            storage.IsStatic
            || storage.Receiver switch
            {
                SemanticExpression.Parameter parameter => !assignedParams.Contains(parameter.Index),
                SemanticExpression.Local local => assignedCounts.GetValueOrDefault(local.Id) <= 1,
                SemanticExpression.Field { Type: TypeConstraint.ManagedValue } inner => IsStableStoragePath(inner, assignedCounts, assignedParams),
                _ => false
            };

        var aliases = new Dictionary<int, SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (s_traceInteriorAlias && statement is SemanticStatement.Assign { Target: SemanticExpression.Local traced, Value: SemanticExpression.Field tracedStorage })
            {
                var interior = Analysis.Origins.OriginScope.IsInteriorAddress(traced, out _);
                if (interior is not null)
                {
                    Console.Error.WriteLine(
                        $"[alias] {method.Method.Name} {SemanticDump.Statement(statement)} 赋值次数={assigned.GetValueOrDefault(traced.Id)} 内部地址={interior}（{Analysis.Origins.OriginScope.DescribeAddress(traced)}） 稳定路径={IsStableStoragePath(tracedStorage, assigned, parameters)}");
                }
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local alias, Value: SemanticExpression.Field storage }
                && assigned.GetValueOrDefault(alias.Id) == 1
                && Analysis.Origins.OriginScope.IsInteriorAddress(alias, out _) == true
                && IsStableStoragePath(storage, assigned, parameters))
            {
                aliases[alias.Id] = storage;
            }
        }

        if (aliases.Count == 0)
        {
            return (method, 0);
        }

        SemanticExpression Substitute(SemanticExpression expression) =>
            expression is SemanticExpression.Local local && aliases.TryGetValue(local.Id, out var storage) ? storage : expression;

        var rewritten = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            rewritten.AddBlock(new SemanticBlock(
                block.Id,
                [
                    .. block.Statements
                        .Where(statement => statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target } || !aliases.ContainsKey(target.Id))
                        .Select(statement => SemanticExpressionMap.Map(statement, Substitute))
                ],
                block.ExceptionSuccessors));
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            rewritten.Diagnostics.Add(diagnostic);
        }

        return (rewritten, aliases.Count);
    }
}
