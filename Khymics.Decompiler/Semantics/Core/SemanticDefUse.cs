using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 方法级的定义-使用一致性：哪些局部被读到，却在整个方法里没有任何一处给它赋值。
///
/// 这样的读几乎总是某一趟「改了一部分出现的局部编号」留下的（定义换了号、使用没换，或反过来），
/// 后面的死局部消除会顺手把那个看似没人读的定义删掉，值就整个丢了——结构体枚举器的
/// <c>default(Enumerator)</c>、async 状态机恢复路径丢掉 awaiter 都是这样来的。
/// 「可能定义」一律算定义（按引用传参、sret、交给运行时操作的地址），宁可漏报不可误报。
/// </summary>
public static class SemanticDefUse
{
    /// <summary>被读但从未被（可能）定义的局部号。lambda 体（直线或块图）里的语句按同样的规则看：体里的赋值是定义。</summary>
    public static HashSet<int> UndefinedReads(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var defined = new HashSet<int>();
        var read = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            Visit(statement, read, defined);
        }

        read.ExceptWith(defined);
        return read;
    }

    /// <summary>
    /// 路径上的定义-使用（<c>IL2CPP_TRACE_UNDEF=1</c>，只打印）：有一条路走到读的时候局部还没有定义。整方法级的 <see cref="UndefinedReads"/> 看不出 φ 少了一路：
    /// 两条定义删了一条，局部还算"有定义"，发射端把声明写成 <c>T x = default</c>，没走另一路时读到的是默认值或上一轮的值，是静默错码。
    /// 机器码读的寄存器 / 栈槽在每条路上都有来源，所以这种读要么是错码、要么是相关联的两个判断（第一个判断的那条路第二个判断不会走）。
    /// </summary>
    /// <summary>
    /// 同一个字段在一个方法里出现了两把键（<c>IL2CPP_TRACE_FIELDKEYS=1</c>，只打印）：声明类型一处按方法自己的写法
    /// （<c>&lt;Run&gt;d__5&lt;object&gt;</c>）、一处按 metadata 的写法（<c>&lt;Run&gt;d__5`1</c>），键不相等。按键相等判「这次写碰不碰这次读」的
    /// 分析在这种方法里是瞎的：读代过同一个字段的写、覆盖前的写被当成没人读，都是静默错码。有输出就要去看是哪两条绑定路径拼法不一。
    /// </summary>
    public static void ReportMixedFieldKeys(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var byName = new Dictionary<(string Name, bool IsStatic), List<FieldKey>>();
        foreach (var field in method.Blocks
                     .SelectMany(block => block.Statements)
                     .SelectMany(SemanticExpressionWalk.All)
                     .OfType<SemanticExpression.Field>())
        {
            if (!byName.TryGetValue((field.Key.Name, field.IsStatic), out var keys))
            {
                byName[(field.Key.Name, field.IsStatic)] = keys = [];
            }

            if (!keys.Contains(field.Key))
            {
                keys.Add(field.Key);
            }
        }

        foreach (var keys in byName.Values.Where(keys => keys.Count > 1))
        {
            for (var left = 0; left < keys.Count; left++)
            {
                for (var right = left + 1; right < keys.Count; right++)
                {
                    // SameDefinition 去掉 arity 再比，UniTask 与 UniTask<T>、ValueTuple`2 与 ValueTuple`8 的同名字段也算进来了：
                    // 两边都说得出形参个数而且不一样的不是同一个字段，不报。
                    if (FieldKey.SameDefinition(keys[left], keys[right])
                        && !(KnownArity(keys[left]) is { } first && KnownArity(keys[right]) is { } second && first != second))
                    {
                        Console.Error.WriteLine($"[mixed-keys] {method.Method}\t{keys[left]}\t{keys[right]}");
                    }
                }
            }
        }
    }

    /// <summary>
    /// 声明类型的类型形参个数：带实参表的数实参，名字 / 外层名上有反引号的把各层加起来，名字末尾打印着 <c>&lt;…&gt;</c> 的数顶层逗号；
    /// 都没有时，带 token 的键来自 metadata（没有反引号就是非泛型），不带的说不准。
    /// </summary>
    private static int? KnownArity(FieldKey key)
    {
        var type = key.DeclaringType;
        if (type.IsConstructed)
        {
            return type.Arguments.Length;
        }

        var full = type.FullName;
        if (full.Contains('`', StringComparison.Ordinal))
        {
            var total = 0;
            for (var index = full.IndexOf('`'); index >= 0; index = full.IndexOf('`', index + 1))
            {
                var end = index + 1;
                while (end < full.Length && char.IsAsciiDigit(full[end]))
                {
                    end++;
                }

                if (end > index + 1
                    && SafeNumerics.TryParseAsciiInt32(full.AsSpan(index + 1, end - index - 1), out var parsedArity))
                {
                    total += parsedArity;
                }
            }

            return total;
        }

        if (PrintedGenericTypeKeys.TryParse(type, out var constructed))
        {
            return constructed.Arguments.Length;
        }

        return key.Token is null ? null : 0;
    }

    /// <summary>
    /// <paramref name="candidates"/> 里有哪些局部存在「一条路走到读的时候还没有定义」（口径同 <see cref="ReportReadsBeforeDefinition"/>：
    /// 可能定义一律算定义、异常边上块内的定义不算数）。从没读过的、每条路都先写的不在结果里。
    /// </summary>
    public static HashSet<int> ReadBeforeDefinition(SemanticMethod method, IReadOnlySet<int> candidates)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(candidates);
        var found = new HashSet<int>();
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        if (candidates.Count == 0 || !blocks.ContainsKey(method.EntryBlockId))
        {
            return found;
        }

        var effects = method.Blocks.ToDictionary(block => block.Id, block => block.Statements.Select(Effect).ToArray());
        var indirect = SemanticReachability.IndirectTargets(method);
        var maybeUndefined = new Dictionary<int, HashSet<int>> { [method.EntryBlockId] = [.. candidates] };
        var pending = new Queue<int>();
        pending.Enqueue(method.EntryBlockId);
        while (pending.TryDequeue(out var id))
        {
            var entering = maybeUndefined[id];
            var leaving = new HashSet<int>(entering);
            foreach (var effect in effects[id])
            {
                leaving.ExceptWith(effect.Defined);
            }

            var targets = blocks[id].Statements.Any(statement => statement is SemanticStatement.IndirectBranch) ? indirect : [];
            foreach (var successor in SemanticReachability.Successors(blocks[id]).Concat(targets))
            {
                if (!blocks.ContainsKey(successor))
                {
                    continue;
                }

                var flowing = blocks[id].ExceptionSuccessors.Contains(successor) ? entering : leaving;
                if (!maybeUndefined.TryGetValue(successor, out var known))
                {
                    maybeUndefined[successor] = new HashSet<int>(flowing);
                    pending.Enqueue(successor);
                }
                else if (flowing.Any(item => !known.Contains(item)))
                {
                    known.UnionWith(flowing);
                    pending.Enqueue(successor);
                }
            }
        }

        foreach (var (id, entering) in maybeUndefined)
        {
            var state = new HashSet<int>(entering);
            foreach (var (reads, defines) in effects[id])
            {
                found.UnionWith(reads.Where(state.Contains));
                state.ExceptWith(defines);
            }
        }

        return found;
    }

    public static void ReportReadsBeforeDefinition(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        if (!blocks.ContainsKey(method.EntryBlockId))
        {
            return;
        }

        var effects = method.Blocks.ToDictionary(
            block => block.Id,
            block => block.Statements.Select(StatementEffect).ToArray());
        var tracked = effects.Values.SelectMany(items => items).SelectMany(effect => effect.Defined).ToHashSet();
        if (tracked.Count == 0)
        {
            return;
        }

        var indirect = SemanticReachability.IndirectTargets(method);
        var maybeUndefined = new Dictionary<int, HashSet<int>> { [method.EntryBlockId] = tracked };
        var pending = new Queue<int>();
        pending.Enqueue(method.EntryBlockId);
        while (pending.TryDequeue(out var id))
        {
            var entering = maybeUndefined[id];
            var leaving = new HashSet<int>(entering);
            foreach (var effect in effects[id])
            {
                leaving.ExceptWith(effect.Defined);
            }

            var targets = blocks[id].Statements.Any(statement => statement is SemanticStatement.IndirectBranch) ? indirect : [];
            foreach (var successor in SemanticReachability.Successors(blocks[id]).Concat(targets))
            {
                if (!blocks.ContainsKey(successor))
                {
                    continue;
                }

                // 异常可能在块里任何一处抛出，块内的定义都不算数。
                var flowing = blocks[id].ExceptionSuccessors.Contains(successor) ? entering : leaving;
                if (!maybeUndefined.TryGetValue(successor, out var known))
                {
                    maybeUndefined[successor] = new HashSet<int>(flowing);
                    pending.Enqueue(successor);
                }
                else if (flowing.Any(item => !known.Contains(item)))
                {
                    known.UnionWith(flowing);
                    pending.Enqueue(successor);
                }
            }
        }

        foreach (var (id, entering) in maybeUndefined.OrderBy(pair => pair.Key))
        {
            var state = new HashSet<int>(entering);
            for (var index = 0; index < blocks[id].Statements.Length; index++)
            {
                var (reads, defines) = effects[id][index];
                foreach (var local in reads.Where(state.Contains))
                {
                    var text = SemanticDump.Statement(blocks[id].Statements[index]);
                    Console.Error.WriteLine($"[undef-read] {method.Method} local={local} B{id}: {(text.Length > 180 ? text[..180] : text)}");
                }

                state.ExceptWith(defines);
            }
        }

        static (HashSet<int> Reads, HashSet<int> Defined) StatementEffect(SemanticStatement statement) => Effect(statement);
    }

    /// <summary>
    /// 一条语句执行时读了哪些局部、（可能）定义了哪些，口径同 <see cref="UndefinedReads"/>。「可能定义」的那些不算读（按引用交出去、写穿不要求已有值），
    /// 整值赋值 <c>x = x + 1</c> 的读还是读；lambda 体是以后才跑的，它读的捕获变量这时候不用有值，不算这条语句的读。
    /// </summary>
    internal static (HashSet<int> Reads, HashSet<int> Defined) Effect(SemanticStatement statement)
    {
        var read = new HashSet<int>();
        var defined = new HashSet<int>();
        Visit(statement, read, defined);
        var intrinsicReads = CollectRuntimeIntrinsicLocalReads(SemanticExpressionWalk.Roots(statement));
        var target = statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } ? local.Id : -1;
        read.RemoveWhere(id => id != target && !intrinsicReads.Contains(id) && defined.Contains(id));
        foreach (var lambda in SemanticExpressionWalk.Roots(statement).SelectMany(OutsideLambdas).OfType<SemanticExpression.Lambda>())
        {
            read.ExceptWith(lambda.BodyStatements.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>().Select(item => item.Id));
        }

        return (read, defined);
    }

    /// <summary>语句头上的一个式子（条件、选择子、集合）的 <see cref="Effect(SemanticStatement)"/>。</summary>
    internal static (HashSet<int> Reads, HashSet<int> Defined) Effect(SemanticExpression header)
    {
        var read = new HashSet<int>();
        var defined = new HashSet<int>();
        Collect(header, read, defined);
        var intrinsicReads = CollectRuntimeIntrinsicLocalReads([header]);
        read.RemoveWhere(id => !intrinsicReads.Contains(id) && defined.Contains(id));
        foreach (var lambda in OutsideLambdas(header).OfType<SemanticExpression.Lambda>())
        {
            read.ExceptWith(lambda.BodyStatements.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>().Select(item => item.Id));
        }

        return (read, defined);
    }

    private static HashSet<int> CollectRuntimeIntrinsicLocalReads(IEnumerable<SemanticExpression> roots)
    {
        var result = new HashSet<int>();
        foreach (var root in roots)
        {
            foreach (var expr in OutsideLambdas(root))
            {
                if (expr is SemanticExpression.RuntimeIntrinsic intrinsic)
                {
                    foreach (var argument in intrinsic.Arguments)
                    {
                        if (argument is SemanticExpression.Local local)
                        {
                            result.Add(local.Id);
                        }
                    }
                }
            }
        }

        return result;
    }

    /// <summary>
    /// 一组语句与语句头上的式子里被（可能）定义过的局部号，口径同 <see cref="UndefinedReads"/>：
    /// 整值赋值、字段写、按地址写、sret、按引用 / out 实参、交给运行时内建的地址都算。
    /// </summary>
    public static HashSet<int> PossiblyDefined(IEnumerable<SemanticStatement> statements, IEnumerable<SemanticExpression> headers)
    {
        ArgumentNullException.ThrowIfNull(statements);
        ArgumentNullException.ThrowIfNull(headers);
        var defined = new HashSet<int>();
        var read = new HashSet<int>();
        foreach (var statement in statements)
        {
            Visit(statement, read, defined);
        }

        foreach (var header in headers)
        {
            Collect(header, read, defined);
        }

        return defined;
    }

    private static void Visit(SemanticStatement statement, HashSet<int> read, HashSet<int> defined)
    {
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
        {
            defined.Add(target.Id);
            Collect(assign.Value, read, defined);
            return;
        }

        // 写值类型局部的字段（`v.x = …`，可多层）是对它的部分定义。
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field field }
            && FrameRoot(field) is { } partial)
        {
            defined.Add(partial.Id);
        }

        // 折回成属性写的内联 setter（`v.P = …`）在二进制里就是那一次字段写（InlinedAccessorKind.Setter）：同样是部分定义。
        // 真调用的 setter 不算：被调方拿到的是地址，调用前那块存储得先有值（C# 的确定赋值），那次清零 / 赋值才是定义。
        if (statement is SemanticStatement.Expression { Value: SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Setter, Receiver: { } receiver } }
            && (receiver is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } direct
                ? direct
                : receiver is SemanticExpression.Field { Type: TypeConstraint.ManagedValue } inner ? FrameRoot(inner) : null) is { } assigned)
        {
            defined.Add(assigned.Id);
        }

        // 按地址写（store 内建）：值类型局部本身就是一块帧存储，出现在 store 里按「可能定义」算；
        // 参与地址运算（`slot + 16`）的局部同样是被写的那块存储。单独作实参的引用 / 整数局部是被存的值，只是读。
        // 知道哪几格是写下去的值（ValueCount）时只看地址那几格：`store.unknown(sp - 12, sp, -32)` 把一个地址存进槽里，
        // 值里的 sp 只是读——以前算成写，帧基址 `sp = 0 - 96` 被删了闸门也看不出来（g4s OrderedDictionary.set_Item 八处未定义局部）。
        if (statement is SemanticStatement.StoreIntrinsic store)
        {
            foreach (var argument in store.Arguments.Skip(store.KnownAddressStart ?? 0))
            {
                foreach (var local in SemanticExpressionWalk.All(argument).OfType<SemanticExpression.Local>())
                {
                    if (local.Type is TypeConstraint.ManagedValue || !ReferenceEquals(local, argument))
                    {
                        defined.Add(local.Id);
                    }
                }
            }
        }

        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            Collect(root, read, defined);
        }
    }

    /// <summary>
    /// 一趟改写弄丢的定义：改写前有整值定义、改写后却「被读而无定义」的局部，加上改写新铸却从没被定义的局部。
    /// 改写前就只靠「可能定义」沾上定义的局部不算（那条内建被折掉后它「变成未定义」，值并没有丢）。
    /// </summary>
    public static HashSet<int> LostDefinitions(SemanticMethod before, SemanticMethod after)
    {
        ArgumentNullException.ThrowIfNull(before);
        ArgumentNullException.ThrowIfNull(after);
        if (ReferenceEquals(before, after))
        {
            return [];
        }

        var lost = UndefinedReads(after);
        if (lost.Count == 0)
        {
            return lost;
        }

        lost.ExceptWith(UndefinedReads(before));
        if (lost.Count == 0)
        {
            return lost;
        }

        var existing = before.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        var wholly = WhollyDefined(before);
        lost.RemoveWhere(id => existing.Contains(id) && !wholly.Contains(id));
        return lost;
    }

    /// <summary>
    /// 语义数据流不变量门控（Dimension 2）：若单趟改写把改写前有完整定义的局部（或新铸局部）弄成「被读而无定义」，
    /// 自动回滚到改写前的 <paramref name="before"/>，防止静默丢值演变为 <c>未定义局部值</c> 或空循环错码。
    /// </summary>
    public static SemanticMethod Guard(SemanticMethod before, SemanticMethod after, string? passName = null)
    {
        ArgumentNullException.ThrowIfNull(before);
        ArgumentNullException.ThrowIfNull(after);
        if (ReferenceEquals(before, after))
        {
            return after;
        }

        var lost = LostDefinitions(before, after);
        if (lost.Count == 0)
        {
            return after;
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_DEFUSE") == "1")
        {
            Console.Error.WriteLine($"[defuse-guard] {before.Method} pass={passName ?? "?"} rolled back lost=[{string.Join(", ", lost.OrderBy(id => id))}]");
        }

        return before;
    }

    /// <summary>
    /// 有整值定义的局部：被整体赋值、作 sret 接收返回值、或作 out 实参。只经「可能定义」（交给运行时内建的地址、
    /// 部分写、签名不明的实参）沾上定义的不算——某一趟删掉那条内建后它们「变成未定义」，并不是那一趟弄丢了值。
    /// </summary>
    public static HashSet<int> WhollyDefined(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var defined = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
            {
                defined.Add(target.Id);
            }

            foreach (var call in SemanticExpressionWalk.Roots(statement)
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Call>())
            {
                if (call.StructureReturn is SemanticExpression.Local sret)
                {
                    defined.Add(sret.Id);
                }

                var parameters = call.ParameterTypes.IsDefault ? [] : call.ParameterTypes;
                for (var i = 0; i < call.Arguments.Length && i < parameters.Length; i++)
                {
                    if (call.Arguments[i] is SemanticExpression.Local argument
                        && parameters[i] is TypeConstraint.ManagedByRef { Direction: ByRefDirection.Out })
                    {
                        defined.Add(argument.Id);
                    }
                }
            }
        }

        return defined;
    }

    /// <summary>先序遍历，但不进 lambda 体：lambda 节点本身交出来，由调用方按语句去看它的体。</summary>
    private static IEnumerable<SemanticExpression> OutsideLambdas(SemanticExpression root)
    {
        var pending = new Stack<SemanticExpression>();
        pending.Push(root);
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

    /// <summary>字段链一路都是值类型时，存储落在最底下那个值类型局部里。</summary>
    private static SemanticExpression.Local? FrameRoot(SemanticExpression.Field field) =>
        field switch
        {
            { IsStatic: false, Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local } => local,
            { IsStatic: false, Receiver: SemanticExpression.Field { Type: TypeConstraint.ManagedValue } inner } => FrameRoot(inner),
            _ => null
        };

    /// <summary>
    /// 实参位置上的局部会不会被被调方整值写入：out 会；ref / in 先读、自己需要流入的定义，按值传只读，都不算；
    /// 值类型局部交给一个按引用 / 指针收的形参（元数据把 out 结构体标成引用之类）传的是地址，可能整值写入，算。
    /// 签名不明时保守地算定义。
    /// </summary>
    private static bool MayDefine(SemanticExpression.Call call, int index, SemanticExpression.Local argument) =>
        call.ParameterTypes.IsDefaultOrEmpty
        || index >= call.ParameterTypes.Length
        || call.ParameterTypes[index] switch
        {
            TypeConstraint.ManagedByRef { Direction: ByRefDirection.Out } => true,
            TypeConstraint.ManagedByRef or TypeConstraint.ManagedValue => false,
            _ => argument.Type is TypeConstraint.ManagedValue
        };

    private static bool TakesAddress(SemanticExpression.Unary unary, SemanticExpression.Local operand) =>
        unary.Operator is "&" or "ref" or "out"
        || operand.Type is TypeConstraint.ManagedValue && unary.Type is TypeConstraint.NativePointer or TypeConstraint.ManagedByRef;

    private static void Collect(SemanticExpression root, HashSet<int> read, HashSet<int> defined)
    {
        foreach (var expression in OutsideLambdas(root))
        {
            switch (expression)
            {
                case SemanticExpression.Lambda lambda:
                    foreach (var statement in lambda.BodyStatements)
                    {
                        Visit(statement, read, defined);
                    }

                    break;
                case SemanticExpression.Local local:
                    read.Add(local.Id);
                    break;
                case SemanticExpression.Call call:
                    if (call.StructureReturn is SemanticExpression.Local sret)
                    {
                        defined.Add(sret.Id);
                    }

                    // 值类型接收者是「读了再可能改写」：方法先读 this，它自己需要一个流入的定义，不算定义。
                    for (var i = 0; i < call.Arguments.Length; i++)
                    {
                        if (call.Arguments[i] is SemanticExpression.Local argument && MayDefine(call, i, argument))
                        {
                            defined.Add(argument.Id);
                        }
                    }

                    break;
                // 按 lane 取 / 插只在寄存器里搬值，操作数是值不是地址：出现在这里的局部只是被读。
                // 算成「可能定义」的话，只在 `insert.compound_part(v, 1, t)` 里读过一次的帧槽看起来有定义，就被提升成从没写过的局部、读出来是 0
                // （trench LeanTween.drawBezierPath：入口栈上传进来的 c.x、d.x 经 `ld1 {v19.s}[1], [x8]` 读，成了 `float num3 = 0f`）。
                case SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "load.compound_part" or RegisterLanes.Load }:
                    break;
                case SemanticExpression.RuntimeIntrinsic intrinsic:
                    if (intrinsic.StructureReturn is SemanticExpression.Local intrinsicSret)
                    {
                        defined.Add(intrinsicSret.Id);
                    }

                    if (intrinsic.Name.StartsWith("call.", StringComparison.Ordinal))
                    {
                        foreach (var argument in intrinsic.Arguments)
                        {
                            if (argument is SemanticExpression.Local local)
                            {
                                defined.Add(local.Id);
                            }
                        }
                    }

                    break;
                // 取地址（`&x`、`ref x`、`out x`），或者把一颗值类型局部（它本身就是那块帧存储）转成指针 / 按引用的类型交出去：对方可能经地址写它。
                // 别的一元运算（`!x`、`-x`、`(int)x`、`x as T`、截断 / 扩展）只是读——以前不分运算符一律算「可能定义」，
                // 只被 `(T)x`、`x as T` 读过的局部因此看起来有定义：从没写过的值悄悄成了 default，既不报「未定义局部值」，
                // 结构化的数据流闸门也拿它当「改写前有定义」的局部去比（落地点里只读异常对象的 `caught as T`）。
                case SemanticExpression.Unary { Operand: SemanticExpression.Local operand } unary when TakesAddress(unary, operand):
                    defined.Add(operand.Id);
                    break;
            }
        }
    }
}
