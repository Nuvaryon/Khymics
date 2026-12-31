using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 局部到它定义式的映射。
///
/// 语义 IR 在这一层还很扁：一次访存、一次取位往往各记进一个局部，条件只引用最后那个局部，
/// 要到发射时才内联回来。按形状识别惯用法的 pass 都得先能顺着定义看回去。
/// </summary>
public static class SemanticDefinitions
{
    /// <summary>
    /// 写一次的局部记定义。循环里每轮都写、但每次都是同一棵纯表达式、
    /// 且不引用自己的，也记——那是同一条指令的反复执行，不是 φ。
    /// <c>i = i + 1</c> 这种递推、以及调用，仍然丢掉。
    /// </summary>
    public static Dictionary<int, SemanticExpression> Collect(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        return Collect(method, reachable: null);
    }

    /// <summary>
    /// <paramref name="reachable"/> 非空时只收这些块里的赋值。异常落地点里的
    /// cookie 再赋不能挡住成功路径上的 <c>x = 0; if (x != 0)</c>。
    /// </summary>
    public static Dictionary<int, SemanticExpression> Collect(
        SemanticMethod method,
        IReadOnlySet<int>? reachable) => Collect(method, reachable, null);

    internal static Dictionary<int, SemanticExpression> Collect(
        SemanticMethod method, IReadOnlySet<int>? reachable, IReadOnlySet<int>? byRefWrites)
    {
        ArgumentNullException.ThrowIfNull(method);
        var assigns = new Dictionary<int, List<SemanticExpression>>();
        foreach (var block in method.Blocks)
        {
            if (reachable is not null && !reachable.Contains(block.Id))
            {
                continue;
            }

            foreach (var statement in block.Statements)
            {
                if (statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target
                    } assign)
                {
                    continue;
                }

                // `x = x`（溢出再读回同一个寄存器）什么也没定义：算成第二个定义的话，下面所有看单一定义的折叠都看不穿 x。
                if (assign.Value is SemanticExpression.Local { Id: var copied } && copied == target.Id)
                {
                    continue;
                }

                if (!assigns.TryGetValue(target.Id, out var values))
                {
                    values = [];
                    assigns[target.Id] = values;
                }

                values.Add(assign.Value);
            }
        }

        // lambda / 局部函数体里给外层局部的赋值也是这个局部的定义：C# 按引用捕获，体在别处（调用时、回调时）执行，
        // 写进去的值外层之后读得到（Car.UpdateUpgrades：`newestWheel = null; … Create(…)` 里 `newestWheel = w`，之后外层读 newestWheel）。
        // 体自己的局部已平移到 NestedBase 之后（块图），直线体没有自己的局部，所以只收外层编号段的。
        foreach (var block in method.Blocks)
        {
            if (reachable is not null && !reachable.Contains(block.Id))
            {
                continue;
            }

            foreach (var lambda in block.Statements.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Lambda>())
            {
                foreach (var inner in lambda.BodyStatements)
                {
                    if (inner is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: < SemanticLocalRenumbering.NestedBase } captured } written)
                    {
                        if (!assigns.TryGetValue(captured.Id, out var values))
                        {
                            values = [];
                            assigns[captured.Id] = values;
                        }

                        values.Add(written.Value);
                    }
                }
            }
        }

        // 作 ref / out 实参交给调用的局部，调用之后的值是被调方写的，不是那一次赋值（`lockTaken = false;
        // Monitor.Enter(obj, ref lockTaken); if (lockTaken) …`）。
        var byRef = byRefWrites ?? ByRefArguments(method, reachable);
        // 按部分写过的值类型局部（`result = a; result.position = …`）：那次整颗赋值之后它就不等于赋进去的值了。
        var partial = PartiallyWritten(method, reachable);
        var definitions = new Dictionary<int, SemanticExpression>();
        foreach (var (id, values) in assigns)
        {
            if (byRef.Contains(id) || partial.Contains(id))
            {
                continue;
            }

            // `p = p + 8` 写一次也是递推：顺着定义剥地址会绕回自己，永远剥不完。
            if (values.Count == 1)
            {
                if (!MentionsLocal(values[0], id))
                {
                    definitions[id] = values[0];
                }

                continue;
            }

            if (TryUniform(values, out var expression) && !MentionsLocal(expression, id))
            {
                definitions[id] = expression;
            }
        }

        // 第一遍没定下来的多次赋值再看一遍（到不动点）：拷回自己的那几次不算定义（循环里同一颗值换个寄存器又换回来：
        // `x0' = x0; …; x0 = x0'`），其余几次按已定下的定义展开后结构相同就是同一颗值（`x8 = load(x0, 184)` 与
        // `x8 = x8'`、`x8' = load(x0', 184)`、`x0' = x0`）。以前这种局部整颗没有定义：静态存储指针在循环里重读一次，
        // 经它的读写就都落成了 load / store.unknown（LeanTween.options 的 `i = startSearch`）。
        // 只合并 metadata 侧的不变值（TypeInfo 本身、直接从它身上读的一格）：普通字段读隔着调用重读一次可能已经变了，
        // 合并它会把各路的重读改写成一串汇合局部（BunkerDamage.CheckHealth 的 `this.healthScript`）。
        var unsettled = assigns
            .Where(pair => pair.Value.Count >= 2
                && !definitions.ContainsKey(pair.Key)
                && !byRef.Contains(pair.Key)
                && !partial.Contains(pair.Key))
            .Select(pair => (Id: pair.Key, Values: pair.Value))
            .ToList();
        for (var changed = true; changed && unsettled.Count > 0;)
        {
            changed = false;
            for (var index = unsettled.Count - 1; index >= 0; index--)
            {
                var (id, values) = unsettled[index];
                if (!TryUniformModuloDefinitions(id, values, definitions, out var uniform) || MentionsLocal(uniform, id))
                {
                    continue;
                }

                definitions[id] = uniform;
                unsettled.RemoveAt(index);
                changed = true;
            }
        }

        RemoveCyclicDefinitions(definitions);
        return definitions;
    }

    /// <summary>
    /// 用迭代 Tarjan 强连通分量剔除定义图里所有长度 ≥ 2 的互指环（以及任何残余自环），
    /// 确保 <see cref="Collect"/> 返回的定义表严格成 DAG，下游解引用永不栈溢出或死循环；
    /// 对包含纯局部回边拷贝（如循环步进 <c>shown = i + 1; i = shown</c>）的强连通分量，
    /// 优先只断开纯局部拷贝节点 <c>i = shown</c>，保留有计算语义的 <c>shown = i + 1</c>，
    /// 再迭代验证直至图严格无环。
    /// </summary>
    private static void RemoveCyclicDefinitions(Dictionary<int, SemanticExpression> definitions)
    {
        while (definitions.Count >= 2)
        {
            var adjacency = new Dictionary<int, List<int>>(definitions.Count);
            foreach (var (id, expr) in definitions)
            {
                List<int>? deps = null;
                foreach (var node in SemanticExpressionWalk.All(expr))
                {
                    if (node is SemanticExpression.Local { Id: var dep } && definitions.ContainsKey(dep))
                    {
                        deps ??= [];
                        if (!deps.Contains(dep))
                        {
                            deps.Add(dep);
                        }
                    }
                }

                if (deps is not null)
                {
                    adjacency[id] = deps;
                }
            }

            if (adjacency.Count == 0)
            {
                return;
            }

            var nextIndex = 0;
            var indexOf = new Dictionary<int, int>(definitions.Count);
            var lowLink = new Dictionary<int, int>(definitions.Count);
            var onStack = new HashSet<int>();
            var tarjanStack = new Stack<int>();
            var toRemove = new List<int>();
            var brokeByCopy = false;
            var callStack = new Stack<(int Node, List<int>? Neighbors, int NextNeighbor)>();

            foreach (var start in definitions.Keys)
            {
                if (indexOf.ContainsKey(start))
                {
                    continue;
                }

                indexOf[start] = lowLink[start] = nextIndex++;
                tarjanStack.Push(start);
                onStack.Add(start);
                adjacency.TryGetValue(start, out var startNeighbors);
                callStack.Push((start, startNeighbors, 0));

                while (callStack.Count > 0)
                {
                    var (node, neighbors, next) = callStack.Pop();
                    if (neighbors is not null && next < neighbors.Count)
                    {
                        var neighbor = neighbors[next];
                        callStack.Push((node, neighbors, next + 1));
                        if (!indexOf.ContainsKey(neighbor))
                        {
                            indexOf[neighbor] = lowLink[neighbor] = nextIndex++;
                            tarjanStack.Push(neighbor);
                            onStack.Add(neighbor);
                            adjacency.TryGetValue(neighbor, out var nextNeighbors);
                            callStack.Push((neighbor, nextNeighbors, 0));
                        }
                        else if (onStack.Contains(neighbor))
                        {
                            lowLink[node] = Math.Min(lowLink[node], indexOf[neighbor]);
                        }
                    }
                    else
                    {
                        if (lowLink[node] == indexOf[node])
                        {
                            var component = new List<int>();
                            while (true)
                            {
                                var member = tarjanStack.Pop();
                                onStack.Remove(member);
                                component.Add(member);
                                if (member == node)
                                {
                                    break;
                                }
                            }

                            if (component.Count > 1)
                            {
                                List<int>? copies = null;
                                foreach (var member in component)
                                {
                                    if (definitions.TryGetValue(member, out var memberExpr)
                                        && memberExpr is SemanticExpression.Local)
                                    {
                                        copies ??= [];
                                        copies.Add(member);
                                    }
                                }

                                if (copies is not null)
                                {
                                    toRemove.AddRange(copies);
                                    brokeByCopy = true;
                                }
                                else
                                {
                                    toRemove.AddRange(component);
                                }
                            }
                            else if (adjacency.TryGetValue(node, out var selfEdges) && selfEdges.Contains(node))
                            {
                                toRemove.Add(node);
                            }
                        }

                        if (callStack.Count > 0)
                        {
                            var parent = callStack.Peek().Node;
                            lowLink[parent] = Math.Min(lowLink[parent], lowLink[node]);
                        }
                    }
                }
            }

            if (toRemove.Count == 0)
            {
                return;
            }

            foreach (var id in toRemove)
            {
                definitions.Remove(id);
            }

            if (!brokeByCopy)
            {
                return;
            }
        }
    }

    /// <summary>
    /// 不算拷回自己（<paramref name="id"/>）的那几次，其余赋值按 <paramref name="definitions"/> 里已定下的定义展开后结构都相同。
    /// </summary>
    private static bool TryUniformModuloDefinitions(
        int id,
        IReadOnlyList<SemanticExpression> values,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression expression)
    {
        expression = default!;
        SemanticExpression? first = null;
        foreach (var value in values)
        {
            if (IsCopyOfItself(value, id, definitions))
            {
                continue;
            }

            if (first is null)
            {
                if (!IsSafeUniform(value) || !IsMetadataInvariant(value, definitions))
                {
                    return false;
                }

                first = value;
                continue;
            }

            // this 上同一个字段的地址有好几种写法（`16 + this`、`this + 16`、`ptr.add(this, 16)`、沿用前面算好的那颗局部）：
            // 按「this + 位移」比，不按形状比。迭代器的恢复点沿用序言里算好的 `&this.<>1__state`、首次进入那支重算一遍，
            // 汇合后经它写状态（Newtonsoft QueryFilter.ExecuteFilter）——合不成一个定义，那次写就落不到状态字段上。
            if (!SameShape(first, value, definitions, 0)
                && !(ThisOffset(first, definitions) is { } address && ThisOffset(value, definitions) == address))
            {
                return false;
            }
        }

        if (first is null)
        {
            return false;
        }

        // 合成的定义里要是还经一颗只在某条来路上赋过值的局部读 metadata（`x8 = load(x0, 184)`、`x8 = load(x0', 184)`，x0 / x0' 各是一条路上的
        // `metadata.type:T(…)`：iTween.RetrieveArgs 两条来路各读一次 Defaults 的静态存储块，汇进共用的尾巴），代到汇合之后就读了另一条路上没赋值的局部：
        // 基址换成它展开的那个 metadata 常量本身。
        expression = WithMetadataBase(first, definitions);
        return true;
    }

    /// <summary><c>load(局部, 常数)</c> 里的局部按定义展开是 <c>metadata.*</c>（或本方法自己的 MethodInfo）时换成那个常量本身。</summary>
    private static SemanticExpression WithMetadataBase(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [SemanticExpression.Local basis, .. var rest] } load
        && Expand(basis, definitions) is SemanticExpression.RuntimeIntrinsic metadata
        && IsMetadataEntity(metadata)
            ? load with { Arguments = [metadata, .. rest] }
            : expression;

    /// <summary>
    /// metadata 侧的实体本身：<c>metadata.*</c>（TypeInfo / MethodInfo / usage），或本方法自己的 MethodInfo（完全共享体的隐藏实参
    /// <c>runtime.methodinfo()</c>）。从它身上读的一格（<c>klass-&gt;static_fields</c>、<c>method-&gt;rgctx_data</c>）初始化之后不再变。
    /// </summary>
    private static bool IsMetadataEntity(SemanticExpression.RuntimeIntrinsic intrinsic) =>
        intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal)
        || intrinsic is { Name: "runtime.methodinfo", Arguments.IsEmpty: true };

    /// <summary><c>this + 常数</c>（各种写法，局部按已定下的定义展开）里的那个常数；不是这种地址时为 null。</summary>
    private static long? ThisOffset(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var (left, right) = Expand(expression, definitions) switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "arm64.address_writeback", Arguments: [var basis, var offset] } => (basis, offset),
            SemanticExpression.Binary { Operator: "+" or "add", Left: var basis, Right: var offset } => (basis, offset),
            _ => (null, null)
        };
        if (left is null || right is null)
        {
            return null;
        }

        return IsThisOffset(left, right) && SemanticConstants.TryInt64(right, out var forward) ? forward
            : IsThisOffset(right, left) && SemanticConstants.TryInt64(left, out var backward) ? backward
            : null;
    }

    /// <summary>
    /// metadata 侧的不变值：<c>metadata.*</c>（TypeInfo / MethodInfo / usage）本身，或直接从它身上读的一格
    /// （<c>klass-&gt;static_fields</c>、<c>klass-&gt;rgctx_data</c>）——类初始化之后不会再变。静态存储里的值不算（那是静态字段）。
    /// 对象头里的类指针、从这个类上读的一格（vtable 槽的方法指针 / MethodInfo、接口偏移表）同样不变：对象活着时它的类不变，类结构
    /// 在对象分配（<c>Object::New</c> 先 <c>Class::Init</c>）之后不再改。各臂各读一次同一个对象的同一个槽、汇合后共用一次 <c>blr</c>
    /// （actor-controller BodyShape.Deserialize 的 <c>property.SetValue(this, value, null)</c>：clang 把几臂的虚调用尾巴合到一处）
    /// 就是同一颗值；读的是不是同一个对象由下面按定义展开比形状保证，用处上它有没有被改由稳定性分析判。
    /// this 上某个字段的地址（<c>this + 常数</c>）也不变：this 本身从不改。clang 常在一支里重算一遍、另一支沿用前面算好的
    /// （g3 Dreamteck MeshGenerator.WriteMesh：<c>_markDynamic</c> 那支调过 MarkDynamic 后重算 <c>this + 312</c>，汇合后
    /// 交给 <c>WriteMesh(ref mesh)</c>），两次赋值合不成一个定义，收不成 <c>ref mesh</c>。
    /// </summary>
    private static bool IsMetadataInvariant(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        Expand(expression, definitions) switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: var name } when name.StartsWith("metadata.", StringComparison.Ordinal) => true,
            // 本方法自己的 MethodInfo（完全共享体的隐藏实参）：几条路各从溢出格读回一次也是同一颗。
            SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo", Arguments.IsEmpty: true } => true,
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add" or "arm64.address_writeback",
                Arguments: [var left, var right]
            } => IsThisOffset(left, right) || IsThisOffset(right, left),
            SemanticExpression.Binary { Operator: "+" or "add", Left: var left, Right: var right } =>
                IsThisOffset(left, right) || IsThisOffset(right, left),
            SemanticExpression.RuntimeIntrinsic header when ObjectHeaderLoad.Is(header) => true,
            // 本方法 MethodInfo 上的一格（<c>method-&gt;rgctx_data</c>）：完全共享体先读一次、为空就调初始化再经溢出格读回的 MethodInfo
            // 重读一次，两次赋值汇合后是同一颗（溢出格前递之后读回的那次成了 <c>load(x19, 56)</c>、<c>x19 = runtime.methodinfo()</c>，
            // 与入口那次不再逐字相同：UniTask WhenAll&lt;T1, T2&gt; 的 RGCTX 表项全没认出，alloca 链整片留成 sp 算式）。
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [var basis, SemanticExpression.Constant, ..]
            } => Expand(basis, definitions) is SemanticExpression.RuntimeIntrinsic klass
                && (IsMetadataEntity(klass) || ObjectHeaderLoad.Is(klass)),
            _ => false
        };

    private static bool IsThisOffset(SemanticExpression basis, SemanticExpression offset) =>
        basis is SemanticExpression.Parameter { Index: -1 } && offset is SemanticExpression.Constant;

    /// <summary>局部顺着已定下的定义展开（至多 8 层）。</summary>
    private static SemanticExpression Expand(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        for (var depth = 0; depth < 8 && expression is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var next); depth++)
        {
            expression = next;
        }

        return expression;
    }

    /// <summary>值顺着已定下的拷贝链走回了被赋值的局部自己。</summary>
    private static bool IsCopyOfItself(
        SemanticExpression value,
        int id,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        for (var depth = 0; depth < 8 && value is SemanticExpression.Local local; depth++)
        {
            if (local.Id == id)
            {
                return true;
            }

            if (!definitions.TryGetValue(local.Id, out var next))
            {
                return false;
            }

            value = next;
        }

        return false;
    }

    /// <summary>
    /// 作 byref 实参（形参是 <see cref="TypeConstraint.ManagedByRef"/>，<c>ref</c> / <c>out</c> 都算）交给调用的局部：
    /// 被调方可以经这个引用改写它。
    /// </summary>
    public static HashSet<int> ByRefArguments(SemanticMethod method, IReadOnlySet<int>? reachable = null) =>
        ByRefArguments(method, reachable, null);

    internal static HashSet<int> ByRefArguments(SemanticMethod method, IReadOnlySet<int>? reachable,
        Action<SemanticExpression.Local, SemanticExpression, int>? collectDirectReference,
        Func<SemanticExpression, ImmutableArray<TypeConstraint>>? writeCandidates = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var written = new HashSet<int>();
        HashSet<int>? addresses = null;
        HashSet<int>? interior = null;
        foreach (var statement in StatementsIncludingLambdas(method, reachable))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Type: TypeConstraint.ManagedByRef },
                    Value: SemanticExpression.Local aliased
                }
                && aliased.Type is not (TypeConstraint.ManagedByRef or TypeConstraint.NativePointer)
                && !(addresses ??= AddressLocals(method)).Contains(aliased.Id)
                && !(interior ??= InteriorAddressLocals(method)).Contains(aliased.Id))
            {
                written.Add(aliased.Id);
            }

            foreach (var expr in WalkStatementOutsideLambdas(statement))
            {
                switch (expr)
                {
                    case SemanticExpression.Call call:
                        AddReferences(call, call.Arguments, call.ParameterTypes);
                        break;
                    case SemanticExpression.NewObject newObj:
                        AddReferences(newObj, newObj.Arguments, newObj.ParameterTypes);
                        break;
                    case SemanticExpression.AddressOf addressOf:
                        if (addressOf.Target is SemanticExpression.Local addrLocal)
                        {
                            written.Add(addrLocal.Id);
                        }
                        else if (addressOf.Target is SemanticExpression.Field addrField
                            && FieldRoot(addrField) is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } addrRoot)
                        {
                            written.Add(addrRoot.Id);
                        }

                        break;
                    case SemanticExpression.Unary { Operator: "&" or "ref" or "out" or "addr", Operand: var operand }:
                        if (operand is SemanticExpression.Local unaryLocal)
                        {
                            written.Add(unaryLocal.Id);
                        }
                        else if (operand is SemanticExpression.Field unaryField
                            && FieldRoot(unaryField) is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } unaryRoot)
                        {
                            written.Add(unaryRoot.Id);
                        }

                        break;
                }
            }
        }

        return written;

        void AddReferences(SemanticExpression invocation, ImmutableArray<SemanticExpression> arguments,
            ImmutableArray<TypeConstraint> attached)
        {
            if (arguments.IsDefaultOrEmpty) return;
            var parameters = writeCandidates?.Invoke(invocation) ?? attached;
            if (parameters.IsDefaultOrEmpty) return;
            for (var index = 0; index < Math.Min(arguments.Length, parameters.Length); index++)
            {
                if (parameters[index] is TypeConstraint.ManagedByRef byRef
                    && arguments[index] is SemanticExpression.Local argument
                    // A register can lose its annotation at a use. The shared solver
                    // still needs the contract when another definition supplies the type.
                    && (IsReferencedVariable(argument, byRef)
                        || writeCandidates is not null && argument.Type is TypeConstraint.Unknown)
                    && !((addresses ??= AddressLocals(method)).Contains(argument.Id) && !HoldsReferent(argument, byRef))
                    && !(interior ??= InteriorAddressLocals(method)).Contains(argument.Id))
                {
                    if (collectDirectReference is null) written.Add(argument.Id);
                    else collectDirectReference(argument, invocation, index);
                }
            }
        }
    }

    /// <summary>
    /// 被按部分写过的值类型局部：赋值目标是它的字段（任意层，<c>v.position.x = …</c>），或以它为基址的写
    /// （帧变量恢复把 <c>store(v, sp + o)</c> 写成 <c>store(v, slot, o - start)</c>），或以它作接收者的非只读值类型实例调用
    /// （<c>v.MoveNext()</c> / <c>v.Normalize()</c>）。整颗赋值之后再改了一部分，
    /// 顺着那次赋值看穿就读到了改之前的值（SplinePoint.Lerp：<c>result = a</c> 之后改 result 的字段，代成 a 就写到了形参上）。
    /// 引用类型的局部不算：经引用写的是它指向的对象，局部自己不变。
    /// </summary>
    public static HashSet<int> PartiallyWritten(SemanticMethod method, IReadOnlySet<int>? reachable = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var written = new HashSet<int>();
        foreach (var statement in StatementsIncludingLambdas(method, reachable))
        {
            var root = statement switch
            {
                SemanticStatement.Assign { Target: SemanticExpression.Field field } => FieldRoot(field),
                SemanticStatement.StoreIntrinsic { Arguments.Length: >= 2 } store =>
                    SemanticConstants.TryInt64(store.Arguments[^1], out _) && store.Arguments.Length >= 3 ? store.Arguments[^2] : store.Arguments[^1],
                _ => null
            };
            if (root is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local)
            {
                written.Add(local.Id);
            }

            foreach (var call in WalkStatementOutsideLambdas(statement).OfType<SemanticExpression.Call>())
            {
                if (call is { InlinedAccessor: not InlinedAccessorKind.Getter, Receiver: { } receiver })
                {
                    var recvRoot = receiver is SemanticExpression.Field recvField ? FieldRoot(recvField) : receiver;
                    if (recvRoot is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } valueLocal)
                    {
                        var isStandalone = statement is SemanticStatement.Expression { Value: var discarded } && ReferenceEquals(discarded, call);
                        if (isStandalone || !IsKnownReadOnlyValueQuery(call))
                        {
                            written.Add(valueLocal.Id);
                        }
                    }
                }
            }
        }

        return written;
    }

    private static IEnumerable<SemanticStatement> StatementsIncludingLambdas(
        SemanticMethod method,
        IReadOnlySet<int>? reachable = null)
    {
        var pending = new Stack<SemanticStatement>();
        foreach (var block in method.Blocks)
        {
            if (reachable is not null && !reachable.Contains(block.Id))
            {
                continue;
            }

            foreach (var statement in block.Statements)
            {
                pending.Push(statement);
                while (pending.TryPop(out var current))
                {
                    yield return current;
                    foreach (var expr in WalkStatementOutsideLambdas(current))
                    {
                        if (expr is SemanticExpression.Lambda lambda)
                        {
                            foreach (var nested in lambda.BodyStatements)
                            {
                                pending.Push(nested);
                            }
                        }
                    }
                }
            }
        }
    }

    private static IEnumerable<SemanticExpression> WalkStatementOutsideLambdas(SemanticStatement statement)
    {
        var pending = new Stack<SemanticExpression>();
        foreach (var root in SemanticExpressionWalk.Roots(statement).Reverse())
        {
            pending.Push(root);
        }

        while (pending.TryPop(out var expression))
        {
            yield return expression;
            if (expression is SemanticExpression.Lambda)
            {
                continue;
            }

            foreach (var child in SemanticExpressionWalk.Children(expression).Reverse())
            {
                pending.Push(child);
            }
        }
    }

    private static bool IsKnownReadOnlyValueQuery(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? call.DisplayName;
        return name.StartsWith("get_", StringComparison.Ordinal)
            || name is "GetValueOrDefault" or "Equals" or "GetHashCode" or "ToString" or "CompareTo" or "GetType" or "GetTypeCode";
    }

    private static SemanticExpression FieldRoot(SemanticExpression.Field field)
    {
        SemanticExpression current = field;
        while (current is SemanticExpression.Field { Receiver: { } receiver, IsStatic: false })
        {
            current = receiver;
        }

        return current;
    }

    /// <summary>
    /// 被赋过「对象 + 常量偏移」这种地址的局部（<c>x = ptr.add(136, scr)</c>，即 <c>&amp;scr.meshes</c>）：交给 byref 形参的是
    /// 它指向的字段，它自己不被改写。lowering 常把它定成基对象的类型，单看类型分不出来。
    /// </summary>
    private static HashSet<int> AddressLocals(SemanticMethod method)
    {
        var addresses = new HashSet<int>();
        foreach (var statement in StatementsIncludingLambdas(method))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                && value switch
                {
                    SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var left, var right] } =>
                        left is SemanticExpression.Constant || right is SemanticExpression.Constant,
                    SemanticExpression.Binary { Operator: "+" or "add" } binary =>
                        binary.Left is SemanticExpression.Constant && binary.Right.Type is TypeConstraint.ManagedReference
                        || binary.Right is SemanticExpression.Constant && binary.Left.Type is TypeConstraint.ManagedReference,
                    _ => false
                })
            {
                addresses.Add(local.Id);
            }
        }

        return addresses;
    }

    /// <summary>
    /// 每次赋值都是对象引用（或值类型方法的 ref this）加一个非零常数的局部：装的是对象里某处的地址（字段地址），
    /// 不是哪个变量本身——没有变量的值会是指向别的对象中间的指针。交给 ref 形参时被调方写的是那个字段，局部自己不变，
    /// 指向的类型不明（泛型 <c>ref T</c> 没解出 T）也一样。sa Mirror 生成的 SyncVar 设置器：<c>x21 = this + 376</c>
    /// 先后交给 <c>SyncVarEqual(value, ref …)</c> 与 <c>SetSyncVar(value, ref …, 4)</c>，被当成按 ref 交出的变量后没有定义，
    /// 收不成 <c>ref m_net_additionalStateData</c>，写成了 <c>Ped fieldValue = this + 376</c>。
    /// </summary>
    private static HashSet<int> InteriorAddressLocals(SemanticMethod method)
    {
        var interior = new HashSet<int>();
        var other = new HashSet<int>();
        foreach (var statement in StatementsIncludingLambdas(method))
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
            {
                continue;
            }

            var (left, right) = value switch
            {
                SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var first, var second] } => (first, second),
                SemanticExpression.Binary { Operator: "+" or "add" } binary => (binary.Left, binary.Right),
                _ => ((SemanticExpression?)null, (SemanticExpression?)null)
            };
            // 传给 ref/out 的 sp + k 指向帧槽。即使槽中存的是 IntPtr，写入也不会改动地址寄存器。
            var into = left is not null && right is not null
                && (SemanticConstants.TryInt64(left, out var offset) && IsAddressBase(right)
                    || SemanticConstants.TryInt64(right, out offset) && IsAddressBase(left))
                && offset != 0;
            (into ? interior : other).Add(local.Id);
        }

        interior.ExceptWith(other);
        return interior;

        static bool IsAddressBase(SemanticExpression expression) =>
            expression.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef
            || expression is SemanticExpression.Local { PreferredName: "sp" };
    }

    /// <summary>局部的类型就是 byref 指向的类型（<c>ref</c> 实参要求类型完全一致）；指向的类型不明时按是。</summary>
    private static bool HoldsReferent(SemanticExpression.Local argument, TypeConstraint.ManagedByRef byRef) =>
        byRef.Type is not { } referent
        || argument.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } held } => TypeKey.SameDefinition(held, referent),
            TypeConstraint.ManagedValue { Type: var held } => TypeKey.SameDefinition(held, referent),
            _ => true
        };

    /// <summary>
    /// byref 位置上的局部就是被引用的那个变量（帧变量恢复把 <c>&amp;slot</c> 写成槽局部本身），而不是装着地址的
    /// 整数（<c>sp</c>、<c>x8 = sp + 16</c>）：后者交出去的是它指向的内存，局部自己不变。
    /// 64 位整数只有在被引用的类型本身是 64 位整数时才是那个变量。
    /// </summary>
    private static bool IsReferencedVariable(SemanticExpression.Local argument, TypeConstraint.ManagedByRef byRef) =>
        argument.Type switch
        {
            TypeConstraint.ManagedValue or TypeConstraint.ManagedReference or TypeConstraint.Float or TypeConstraint.Enum => true,
            TypeConstraint.Integer { Width: < 64 } => true,
            TypeConstraint.Integer => byRef.Type is { Namespace: "System", Name: "Int64" or "UInt64" or "IntPtr" or "UIntPtr" },
            _ => false
        };

    /// <summary>
    /// 在 <see cref="Collect"/> 之上，把「代入单赋值拷贝之后同形」的汇合局部也收进来。
    /// InitRgctx 钻石 <c>x = load(method, rgctx); if (x == null) y = load(…); else y = x</c>
    /// 的 <c>y</c> 就是那张表。只给认 RGCTX 槽的 pass 用：全局 Collect 仍不看穿 φ，
    /// 免得空跳板被后续折叠时 jump table 的 case 块号对不上。
    /// </summary>
    public static Dictionary<int, SemanticExpression> CollectSeeingThroughCopies(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = Collect(method);
        var assigns = new Dictionary<int, List<SemanticExpression>>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target
                    } assign)
                {
                    continue;
                }

                if (!assigns.TryGetValue(target.Id, out var values))
                {
                    values = [];
                    assigns[target.Id] = values;
                }

                values.Add(assign.Value);
            }
        }

        var pending = new List<(int Id, List<SemanticExpression> Values)>();
        foreach (var (id, values) in assigns)
        {
            if (definitions.ContainsKey(id) || values.Count < 2)
            {
                continue;
            }

            pending.Add((id, values));
        }

        var changed = true;
        while (changed)
        {
            changed = false;
            for (var index = pending.Count - 1; index >= 0; index--)
            {
                var (id, values) = pending[index];
                if (!TryUniformAfterDeref(values, definitions, out var expression)
                    || MentionsLocal(expression, id))
                {
                    continue;
                }

                definitions[id] = expression;
                pending.RemoveAt(index);
                changed = true;
            }
        }

        RemoveCyclicDefinitions(definitions);
        return definitions;
    }

    /// <summary>定义式里又读了被定义的局部：那是递推，不是可代入的定义。</summary>
    public static bool IsRecurrence(int id, SemanticExpression value)
    {
        ArgumentNullException.ThrowIfNull(value);
        return MentionsLocal(value, id);
    }

    /// <summary>
    /// 片段外已经写下的到达定义。结构化把赋值和 <c>load.unknown</c> 拆到
    /// If / case 两侧之后，片段自己的 <see cref="Collect"/> 看不见父块的字段；
    /// 这里只补缺失的局部，不覆盖片段内的赋值。
    /// </summary>
    public static void AddMissing(
        Dictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression>? reaching)
    {
        ArgumentNullException.ThrowIfNull(definitions);
        if (reaching is null)
        {
            return;
        }

        foreach (var (id, value) in reaching)
        {
            definitions.TryAdd(id, value);
        }
    }

    private static bool TryUniform(
        IReadOnlyList<SemanticExpression> values,
        out SemanticExpression expression)
    {
        expression = values[0];
        if (values.Count == 0 || !IsSafeUniform(expression))
        {
            return false;
        }

        for (var index = 1; index < values.Count; index++)
        {
            if (!SameShape(expression, values[index]))
            {
                return false;
            }
        }

        return true;
    }

    private static bool TryUniformAfterDeref(
        IReadOnlyList<SemanticExpression> values,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression expression)
    {
        expression = default!;
        if (values.Count == 0)
        {
            return false;
        }

        expression = SameLoad(Deref(values[0], definitions), definitions);
        if (!IsSafeUniform(expression, copies: true))
        {
            return false;
        }

        for (var index = 1; index < values.Count; index++)
        {
            if (!SameShape(expression, SameLoad(Deref(values[index], definitions), definitions)))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 一次读的同一种写法：经写回地址的读（`add x23, x0, #56` 之后 `ldr x8, [x23]`）就是 `ldr x8, [x0, #56]`，位移统一成 long 再比。
    /// InitRgctx 钻石里先按位移读一次 `method->rgctx_data`、慢路径之后经保存的地址再读一次（g3 AssembliesUtils.InstantiateInterfaceImplementations）。
    /// </summary>
    private static SemanticExpression SameLoad(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var address, .. var rest] } load
            || rest is not ([] or [_])
            || rest is [var tail] && !SemanticConstants.TryInt64(tail, out _))
        {
            return expression;
        }

        var offset = rest is [var given] && SemanticConstants.TryInt64(given, out var known) ? known : 0;
        var basis = address;
        if (Deref(address, definitions) is SemanticExpression.RuntimeIntrinsic { Name: "arm64.address_writeback", Arguments: [var inner, var delta] }
            && SemanticConstants.TryInt64(delta, out var step))
        {
            basis = inner;
            offset += step;
        }
        else if (rest is [])
        {
            return expression;
        }

        return load with
        {
            Arguments = [basis, new SemanticExpression.Constant(offset, new TypeConstraint.Integer(64, Signedness.Signed, load.Evidence), load.Evidence)]
        };
    }

    private static bool IsSafeUniform(SemanticExpression expression, bool copies = false) =>
        expression switch
        {
            SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Constant => true,
            SemanticExpression.Binary binary =>
                IsSafeUniform(binary.Left, copies) && IsSafeUniform(binary.Right, copies),
            SemanticExpression.Unary unary => IsSafeUniform(unary.Operand, copies),
            SemanticExpression.Field field =>
                field.Receiver is null || IsSafeUniform(field.Receiver, copies),
            SemanticExpression.ArrayElement element =>
                IsSafeUniform(element.Array, copies)
                && IsSafeUniform(element.Index, copies)
                && (element.Second is null || IsSafeUniform(element.Second, copies)),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown"
                    or "load.compound"
                    or "load.compound_part"
                    or "insert.compound_part"
                    // 两寄存器值的寄存器字（x0:x1）与 HFA 的 lane 是同一回事：几条路上各取一次「x0 的第 1 个字」是同一条定义。
                    or RegisterLanes.Load
                    or "ptr.add"
                    or "arm64.add"
                    or "arm64.address_writeback"
                    or "arm64.store_writeback"
            } intrinsic =>
                intrinsic.Arguments.All(item => IsSafeUniform(item, copies)),
            // 本方法自己的 MethodInfo（零个实参的 runtime.methodinfo）在哪里都是同一颗：几条路各从溢出格读回一次（Mirror SyncList.OnDeserializeDelta）。
            SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo", Arguments.IsEmpty: true } => true,
            SemanticExpression.RuntimeIntrinsic { Name: { } name } metadata
                when name.StartsWith("metadata.", StringComparison.Ordinal)
                    || copies
                        && (name.StartsWith("typeof:", StringComparison.Ordinal)
                            || name.StartsWith("runtime.methodinfo", StringComparison.Ordinal)) =>
                metadata.Arguments.All(item => IsSafeUniform(item, copies)),
            _ => false
        };

    private static bool MentionsLocal(SemanticExpression expression, int id) =>
        SemanticExpressionWalk.All(expression).Any(item =>
            item is SemanticExpression.Local local && local.Id == id);

    private static bool SameShape(SemanticExpression left, SemanticExpression right) =>
        SameShape(left, right, null, 0);

    /// <param name="definitions">非空时，号不同的局部按已定下的定义展开再比（至多 8 层）。</param>
    private static bool SameShape(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        int depth)
    {
        if (definitions is not null
            && depth < 8
            && !(left is SemanticExpression.Local sameLeft && right is SemanticExpression.Local sameRight && sameLeft.Id == sameRight.Id))
        {
            if (left is SemanticExpression.Local expandLeft && definitions.TryGetValue(expandLeft.Id, out var leftDefinition))
            {
                return SameShape(leftDefinition, right, definitions, depth + 1);
            }

            if (right is SemanticExpression.Local expandRight && definitions.TryGetValue(expandRight.Id, out var rightDefinition))
            {
                return SameShape(left, rightDefinition, definitions, depth + 1);
            }
        }

        return SameShapeNode(left, right, definitions, depth);
    }

    private static bool SameShapeNode(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        int depth) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Constant first, SemanticExpression.Constant second) =>
                Equals(first.Value, second.Value),
            (SemanticExpression.Binary first, SemanticExpression.Binary second) =>
                first.Operator == second.Operator
                && SameShape(first.Left, second.Left, definitions, depth)
                && SameShape(first.Right, second.Right, definitions, depth),
            (SemanticExpression.Unary first, SemanticExpression.Unary second) =>
                first.Operator == second.Operator
                && SameShape(first.Operand, second.Operand, definitions, depth),
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key.Name == second.Key.Name
                && first.IsStatic == second.IsStatic
                && ((first.Receiver is null && second.Receiver is null)
                    || (first.Receiver is { } leftReceiver
                        && second.Receiver is { } rightReceiver
                        && SameShape(leftReceiver, rightReceiver, definitions, depth))),
            (SemanticExpression.ArrayElement first, SemanticExpression.ArrayElement second) =>
                SameShape(first.Array, second.Array, definitions, depth)
                && SameShape(first.Index, second.Index, definitions, depth)
                && (first.Second is null && second.Second is null
                    || first.Second is { } leftSecond
                        && second.Second is { } rightSecond
                        && SameShape(leftSecond, rightSecond, definitions, depth)),
            // 同一个 metadata 实体就是同一颗值：降层有时套两层（`metadata.type:T(metadata.type:T(槽))`）、有时一层，剥到最里层比槽。
            // 槽不同时只有名字能唯一确定实体才算同一颗：非泛型类型、字符串字面量。方法名不带重载签名、泛型名（带 `）不带实例实参——
            // `ShowUI<ViewGameLoss>` 与 `ShowUI<ViewContinue>` 都叫 `…::ShowUI`1`，按名字认成同一颗就把两条臂的调用合成一个（g4 SetGameOver）。
            (SemanticExpression.RuntimeIntrinsic { Name: var metadataName } first, SemanticExpression.RuntimeIntrinsic second)
                when metadataName.StartsWith("metadata.", StringComparison.Ordinal) && metadataName.Contains(':') && metadataName == second.Name =>
                SameMetadataIdentity(first, second)
                && (NamesUniqueEntity(metadataName) || SameUsageSlot(first, second, definitions, depth)),
            (SemanticExpression.RuntimeIntrinsic first, SemanticExpression.RuntimeIntrinsic second) =>
                first.Name == second.Name
                && first.Arguments.Length == second.Arguments.Length
                && first.Arguments.Zip(second.Arguments, (a, b) => SameShape(a, b, definitions, depth)).All(same => same),
            _ => false
        };

    // RGCTX 令牌可以没有槽实参，名字也只含定义。合并前还须核对实例化键。
    private static bool SameMetadataIdentity(SemanticExpression.RuntimeIntrinsic left, SemanticExpression.RuntimeIntrinsic right)
    {
        static TypeKey? Instance(TypeConstraint type) => type switch
        {
            TypeConstraint.ManagedReference { Type: { IsConstructed: true } key } => key,
            TypeConstraint.ManagedValue { Type: { IsConstructed: true } key } => key,
            _ => null
        };

        return left.IsSlotAddress == right.IsSlotAddress
            && left.UsageMethod == right.UsageMethod
            && left.UsageField == right.UsageField
            && left.UsageType == right.UsageType
            && (!left.Name.StartsWith("metadata.type:", StringComparison.Ordinal) || Instance(left.Type) == Instance(right.Type));
    }

    /// <summary>名字本身就唯一确定那个 metadata 实体：非泛型的类型（名字里没有 `）、字符串字面量（按 usage 下标命名）。</summary>
    private static bool NamesUniqueEntity(string name) =>
        name.StartsWith("metadata.type:", StringComparison.Ordinal) && !name.Contains('`', StringComparison.Ordinal)
        || name.StartsWith("metadata.stringliteral:", StringComparison.Ordinal);

    /// <summary>两边剥掉同名的外层之后，读的是同一个 usage 槽（实参结构相同）。</summary>
    private static bool SameUsageSlot(
        SemanticExpression.RuntimeIntrinsic left,
        SemanticExpression.RuntimeIntrinsic right,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        int depth)
    {
        left = Innermost(left);
        right = Innermost(right);
        return SameMetadataIdentity(left, right)
            && left.Arguments.Length == right.Arguments.Length
            && left.Arguments.Zip(right.Arguments, (a, b) => SameShape(a, b, definitions, depth)).All(same => same);

        static SemanticExpression.RuntimeIntrinsic Innermost(SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            while (intrinsic.Arguments is [SemanticExpression.RuntimeIntrinsic inner] && inner.Name == intrinsic.Name)
            {
                intrinsic = inner;
            }

            return intrinsic;
        }
    }

    /// <summary>
    /// 忽略 Evidence / 类型宽度，只比运算符、局部号、常量。
    /// 同一棵 <c>insert.compound_part</c> 树会各写一次给局部、再内联给字段，
    /// record 相等会因为 Evidence 对不上。
    /// </summary>
    public static bool StructurallyEqual(
        SemanticExpression left,
        SemanticExpression right)
    {
        ArgumentNullException.ThrowIfNull(left);
        ArgumentNullException.ThrowIfNull(right);
        return SameShape(left, right);
    }

    /// <summary>顺着定义把局部换成它记的那个表达式。</summary>
    public static SemanticExpression Deref(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        ArgumentNullException.ThrowIfNull(expression);
        ArgumentNullException.ThrowIfNull(definitions);
        var visited = new HashSet<int>();
        while (expression is SemanticExpression.Local local
            && visited.Add(local.Id)
            && definitions.TryGetValue(local.Id, out var definition))
        {
            expression = definition;
        }

        return expression;
    }

    /// <summary>
    /// 在 <paramref name="block"/> 第 <paramref name="statementIndex"/> 句处的到达定义。
    ///
    /// 语义 IR 不是 SSA：同一局部号会被落地点、φ 边块、第二次同类调用再赋一次。
    /// <see cref="Collect"/> 要求全局只赋一次，落地点 / 不可达 φ 边里的垃圾赋值
    /// 会把成功路径上的真实定义挤掉。到达定义只沿「语句后继」往上看能走到这里的
    /// 路径，跟 Unity 版本、metadata 版本无关。
    /// </summary>
    public static SemanticExpression Reaching(
        SemanticExpression expression,
        SemanticMethod method,
        SemanticBlock block,
        int statementIndex,
        IReadOnlySet<int>? reachable = null)
    {
        ArgumentNullException.ThrowIfNull(expression);
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(block);
        var snapshot = Snapshot(method);
        var blocks = snapshot.Blocks;
        Dictionary<int, ImmutableArray<int>> predecessors;
        if (reachable is null)
        {
            reachable = snapshot.Reachable;
            predecessors = snapshot.Predecessors;
        }
        else if (ReferenceEquals(reachable, snapshot.Reachable))
        {
            predecessors = snapshot.Predecessors;
        }
        else
        {
            // 传入了非快照的可达集合：前驱表必须按它现算（罕见路径，保持原语义）。
            predecessors = StatementPredecessors(method, reachable);
        }

        // 问的地方本身不在这个可达集里：catch 处理器里以 throw 收尾、不汇回成功路径的块（赋值可达集不收它们）。
        // 那里的到达定义按连处理器一起的可达集算——否则处理器体里的每个局部都「到不了定义」，
        // 处理器里的委托 Invoke、装箱、字段读一个也收不了（dv183 之前处理器整个被吞，这个缺口一直没露出来）。
        if (!reachable.Contains(block.Id))
        {
            (reachable, predecessors) = HandlerSnapshot(method);
        }

        var current = expression;
        var seen = new HashSet<int>();
        var siteBlock = block;
        var siteIndex = statementIndex;
        while (current is SemanticExpression.Local local
            && seen.Add(local.Id)
            && TryReachingAssign(
                local.Id,
                siteBlock,
                siteIndex,
                blocks,
                reachable,
                predecessors) is { } found)
        {
            current = found.Value;
            siteBlock = found.Block;
            siteIndex = found.Index;
        }

        return current;
    }

    private static (SemanticExpression Value, SemanticBlock Block, int Index)? TryReachingAssign(
        int localId,
        SemanticBlock block,
        int statementIndex,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlySet<int> reachable,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors)
    {
        var current = block;
        var end = Math.Min(statementIndex, current.Statements.Length);
        var walked = new HashSet<int>();
        while (walked.Add(current.Id))
        {
            for (var index = end - 1; index >= 0; index--)
            {
                if (current.Statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target
                    } assign
                    && target.Id == localId)
                {
                    return (assign.Value, current, index);
                }
            }

            if (!predecessors.TryGetValue(current.Id, out var preds))
            {
                return null;
            }

            var incoming = preds
                .Where(reachable.Contains)
                .Distinct()
                .ToArray();
            if (incoming.Length != 1 || !blocks.TryGetValue(incoming[0], out var previous))
            {
                return null;
            }

            current = previous;
            end = current.Statements.Length;
        }

        return null;
    }

    // Reaching 原实现每次调用重建三个全场结构（可达性 / 块字典 / 前驱表）。对每条
    // compound/unknown 存储的每个实参就是一次全方法扫描——巨型方法上
    // O(存储数 × 实参数 × 全场)，ExpandReplicatedVectorStores 单函数烧 103s 即此。
    // 结构只随块集合变化；用 ConditionalWeakTable 挂在 SemanticMethod 上（弱键、值仅含纯 CFG 表，
    // 不引用会话/FactDb），彻底消除 ThreadStatic 对最后分析方法的强引用钉留与线程泄漏。
    private sealed class MethodSnapshots
    {
        public int ReachingBlockCount = -1;
        public (IReadOnlySet<int> Reachable, Dictionary<int, SemanticBlock> Blocks, Dictionary<int, ImmutableArray<int>> Predecessors) Reaching;
        public int HandlerBlockCount = -1;
        public (IReadOnlySet<int> Reachable, Dictionary<int, ImmutableArray<int>> Predecessors) Handler;
    }

    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<SemanticMethod, MethodSnapshots> Snapshots = new();

    /// <summary>连只经异常边可达的处理器块一起的可达集和前驱表（按方法弱引用缓存）。</summary>
    private static (IReadOnlySet<int> Reachable, Dictionary<int, ImmutableArray<int>> Predecessors) HandlerSnapshot(SemanticMethod method)
    {
        var cache = Snapshots.GetOrCreateValue(method);
        lock (cache)
        {
            if (cache.HandlerBlockCount != method.Blocks.Count)
            {
                var reachable = SemanticReachability.WithHandlers(method);
                cache.Handler = (reachable, StatementPredecessors(method, reachable));
                cache.HandlerBlockCount = method.Blocks.Count;
            }

            return cache.Handler;
        }
    }

    private static (
        IReadOnlySet<int> Reachable,
        Dictionary<int, SemanticBlock> Blocks,
        Dictionary<int, ImmutableArray<int>> Predecessors) Snapshot(SemanticMethod method)
    {
        var cache = Snapshots.GetOrCreateValue(method);
        lock (cache)
        {
            if (cache.ReachingBlockCount != method.Blocks.Count)
            {
                var reachable = SemanticReachability.AssignmentReachable(method);
                cache.Reaching = (
                    reachable,
                    method.Blocks.ToDictionary(item => item.Id),
                    StatementPredecessors(method, reachable));
                cache.ReachingBlockCount = method.Blocks.Count;
            }

            return cache.Reaching;
        }
    }

    private static Dictionary<int, ImmutableArray<int>> StatementPredecessors(
        SemanticMethod method,
        IReadOnlySet<int> reachable)
    {
        var incoming = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            if (!reachable.Contains(block.Id))
            {
                continue;
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (!incoming.TryGetValue(successor, out var list))
                {
                    list = [];
                    incoming[successor] = list;
                }

                list.Add(block.Id);
            }
        }

        return incoming.ToDictionary(
            item => item.Key,
            item => item.Value.ToImmutableArray());
    }
}

/// <summary>先查 <paramref name="local"/>（块内到达定义、块内常量），再查全方法单赋值定义的只读视图。</summary>
internal sealed class DefinitionOverlay(
    IReadOnlyDictionary<int, SemanticExpression> local,
    IReadOnlyDictionary<int, SemanticExpression> global) : IReadOnlyDictionary<int, SemanticExpression>
{
    public SemanticExpression this[int key] => TryGetValue(key, out var value) ? value : throw new KeyNotFoundException();

    public IEnumerable<int> Keys => local.Keys.Union(global.Keys);

    public IEnumerable<SemanticExpression> Values => Keys.Select(key => this[key]);

    public int Count => Keys.Count();

    public bool ContainsKey(int key) => local.ContainsKey(key) || global.ContainsKey(key);

    public bool TryGetValue(int key, out SemanticExpression value) =>
        local.TryGetValue(key, out value!) || global.TryGetValue(key, out value!);

    public IEnumerator<KeyValuePair<int, SemanticExpression>> GetEnumerator() =>
        Keys.Select(key => new KeyValuePair<int, SemanticExpression>(key, this[key])).GetEnumerator();

    System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
}
