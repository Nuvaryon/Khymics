using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 顺着局部定义看穿之后，写回使用点的必须是"搬"而不是"抄"。
///
/// 认惯用形要看穿局部（<c>t = x0; Box(klass, t)</c> 装的其实是 <c>Range(...)</c>），
/// 但定义还留在原处时，把含调用 / 分配的定义式在使用点再写一遍，就让一次 <c>bl</c>
/// 执行了两次：<c>Random.Range</c> 抽两次、<c>Activator.CreateInstance</c> 造两个对象。
/// 这种时候写回持有那个值的局部——单赋值局部的定义支配使用点，值就是那一次调用的结果。
/// 读内存（字段、数组元素、内存读、内联访问器读）同样不能抄：定义和使用之间可能隔着改写那块内存的调用 / 写，
/// 在使用点再读一次读到的是新值——<c>int prev = maxTweeners; IncreaseCapacities(); Box(prev)</c> 抄成
/// <c>Box(maxTweeners)</c>（DOTween <c>TweenManager.GetTweener</c>，静默错码）。这里看不到位置，一律写回局部；
/// 能证明中间没写的（紧邻、值类型局部的投影）由后面按位置判的趟代回去。只有常数、局部、地址算式照旧可以抄。
/// </summary>
public static class SemanticForwarding
{
    private const int MaxDepth = 8;

    /// <param name="origin">使用点原来的表达式（看穿之前）。</param>
    /// <param name="resolved">看穿局部之后认出来的那个值（是 <paramref name="definitions"/> 里的定义式或其子树）。</param>
    /// <param name="definitions">单赋值局部 → 定义式。</param>
    public static SemanticExpression Forwardable(
        SemanticExpression origin,
        SemanticExpression resolved,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        ArgumentNullException.ThrowIfNull(origin);
        ArgumentNullException.ThrowIfNull(resolved);
        ArgumentNullException.ThrowIfNull(definitions);
        if (!MayHaveSideEffect(resolved) && !ReadsMemory(resolved))
        {
            return resolved;
        }

        return HoldingLocal(origin, resolved, definitions, 0, []) ?? resolved;
    }

    /// <summary>
    /// 单赋值局部的定义式（按引用）→ 那个局部。折叠趟拼出新表达式之后用
    /// <see cref="Relocalize"/> 把抄过来的定义式换回局部。
    /// </summary>
    public static Dictionary<SemanticExpression, SemanticExpression.Local> Holders(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(definitions);
        var holders = new Dictionary<SemanticExpression, SemanticExpression.Local>(ReferenceEqualityComparer.Instance);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                && definitions.TryGetValue(target.Id, out var definition)
                && ReferenceEquals(definition, assign.Value))
            {
                holders.TryAdd(definition, target);
            }
        }

        return holders;
    }

    /// <summary>
    /// <paramref name="folded"/> 里恰好是某个单赋值局部定义式本身（同一引用）、且抄一份就会多执行一次的子树，
    /// 换回那个局部。没有这种子树时返回原引用。读内存的子树不在这里管：调用方（IntegerStrengthFolding）自己按
    /// 「定义到使用之间有没有写内存的语句」判过才抄。
    /// </summary>
    public static SemanticExpression Relocalize(
        SemanticExpression folded,
        IReadOnlyDictionary<SemanticExpression, SemanticExpression.Local> holders)
    {
        ArgumentNullException.ThrowIfNull(folded);
        ArgumentNullException.ThrowIfNull(holders);
        if (holders.Count == 0)
        {
            return folded;
        }

        return SemanticExpressionRewrite.Expression(
            folded,
            node => holders.TryGetValue(node, out var holder) && MayHaveSideEffect(node)
                ? holder
                : node);
    }

    /// <summary>
    /// 求值时读可能被别处改写的内存：堆上的字段、数组元素、内存读、内联访问器读。数组 / 字符串的长度建好就不变，不算；
    /// 值类型局部 / 按值形参上的字段投影（<c>localScale.x</c>）是这一颗值自己的，调用改不了它，也不算——
    /// HFA 逐分量的折叠要看到投影本身才认得出是哪一条 lane（BlockDefenders BulletMonkey.OnBulletMoveEnd 的 <c>localScale.x / (skillAttribute2 + 1f)</c>）。
    /// 值取决于在哪儿读，抄到别处之前要证明中间没有改写它的语句。
    /// </summary>
    public static bool ReadsMemory(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(node => IsMemoryRead(node) && !IsValueProjection(node));

    /// <summary>
    /// 值类型局部 / 按值形参上一路取字段（<c>v.position.x</c>），或在它上面按常数位移直接读（<c>load.unknown(v, 12)</c>：
    /// 定型之前的同一次读，g1 DigHandler 的 <c>ldr d0, [sp, #RotationEuler]</c>）。读的都是那颗值自己的字节，不经内存。
    /// </summary>
    private static bool IsValueProjection(SemanticExpression node)
    {
        if (IsValueOffsetLoad(node))
        {
            return true;
        }

        var current = node;
        while (current is SemanticExpression.Field { Receiver: { } receiver })
        {
            current = receiver;
        }

        return !ReferenceEquals(current, node)
            && current is SemanticExpression.Local { Type: TypeConstraint.ManagedValue }
                or SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue };
    }

    /// <summary><c>load.unknown / load.compound(v, 常数)</c>：v 是值类型局部或按值形参（那颗值自己，不是指针）。</summary>
    public static bool IsValueOffsetLoad(SemanticExpression node) =>
        node is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var root, .. var rest] }
        && root is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } or SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue }
        && rest.All(argument => SemanticConstants.TryInt64(argument, out _));

    /// <summary>这个节点自己（不看子树）读内存。</summary>
    public static bool IsMemoryRead(SemanticExpression node) =>
        node switch
        {
            SemanticExpression.Field { Key.Name: "Length", Receiver.Type: TypeConstraint.ManagedReference { Type: { } owner } }
                when ManagedArrayType.IsArray(owner) || owner is { Namespace: "System", Name: "String" } => false,
            SemanticExpression.Field or SemanticExpression.ArrayElement => true,
            SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" or "load.writeback" } => true,
            SemanticExpression.Call call => InlinedAccessorPurity.IsPureLoad(call) || InlinedAccessorPurity.IsPureStaticLoad(call),
            _ => false
        };

    /// <summary>抄一份就会多执行一次的节点：调用、分配、await、未定名的 <c>call.*</c>。</summary>
    public static bool MayHaveSideEffect(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(node => node switch
        {
            SemanticExpression.Call call => !InlinedAccessorPurity.IsPureLoad(call),
            SemanticExpression.NewObject
                or SemanticExpression.NewArray
                or SemanticExpression.Lambda
                or SemanticExpression.Await => true,
            SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] } => true,
            _ => false
        });

    /// <summary>
    /// 在 <paramref name="expression"/> 及其经由局部定义能看到的子树里，找定义式（剥掉一元转换后）
    /// 恰好就是 <paramref name="resolved"/> 这个节点的局部。
    /// </summary>
    private static SemanticExpression.Local? HoldingLocal(
        SemanticExpression expression,
        SemanticExpression resolved,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth,
        HashSet<int> visited)
    {
        if (depth > MaxDepth)
        {
            return null;
        }

        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            if (node is not SemanticExpression.Local local
                || !visited.Add(local.Id)
                || !definitions.TryGetValue(local.Id, out var definition))
            {
                continue;
            }

            for (var current = definition; ; )
            {
                if (ReferenceEquals(current, resolved))
                {
                    return local;
                }

                if (current is SemanticExpression.Unary unary)
                {
                    current = unary.Operand;
                    continue;
                }

                break;
            }

            if (HoldingLocal(definition, resolved, definitions, depth + 1, visited) is { } nested)
            {
                return nested;
            }
        }

        return null;
    }
}
