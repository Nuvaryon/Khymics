using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 内联的 <c>List&lt;T&gt;.Add</c> 折回一次调用，补语义层 <see cref="CollectionAddFolding"/> 在块图上没对上的那些。
/// il2cpp（2021.2 起）给 BCL 的 <c>List&lt;T&gt;.Add</c> 生成内联版本，就是 BCL 源码
/// <c>_version++; T[] array = _items; int size = _size; if ((uint)size &lt; (uint)array.Length) { _size = size + 1; array[size] = item; }
/// else AddWithResize(item);</c>。clang 把元素值的计算排进这几句中间、快路径按字段写槽、读 Count 挪到计算后面，块图上的匹配就散了；
/// 结构化之后它们在同一块里：<c>v = R._version; items = R._items; R._version = 1 + v; …; n = R.Count;
/// if (n &gt;= items.Length) R.AddWithResize(x); else { R._size = n + 1; items[n] = x; }</c>
/// （TrackTerrainLine.BuildWallQuad / BuildRibbonQuad、SeaWaterPlane、SplineMesh 等按顶点拼网格的方法，一次 Add 摊成十来行）。
///
/// <c>AddWithResize</c> 是 List 的私有方法、只由 Add 调用，快路径又写 <c>_size = n + 1</c>：这就是那次内联的 Add，两臂存进去的是
/// 同一个 item（代码生成如此），收成 <c>R.Add(x)</c>，x 取慢路径的实参。夹在中间的语句只能是不碰这个 List 的 _items / _size / _version、
/// 不调用、只写局部的纯计算，原地留着——C# 的 <c>R.Add(x)</c> 本来就先算实参，再做 Add 里面那几步。
/// 读出来的 items / n / v 在整个方法里只出现在这几句里才收。
/// 慢路径若以 <c>return;</c> / <c>continue;</c> 收尾、快路径就是块尾剩下的几句（块尾落到的正是同一处：方法末尾 / 循环下一轮），
/// 结构化器没给 else：<c>if (n &gt;= items.Length) { R.AddWithResize(x); return; } R._size = n + 1; items[n] = x;</c>，一样收。
/// 另：已经收成 <c>R.Add(x)</c> 的调用前面若还挂着那次内联留下的 <c>R._version++</c>（中间只隔着纯计算），一并删掉——Add 自己会加。
/// 判据是 BCL List 的实现与 il2cpp 的内联方式，不绑游戏、方法名或 Unity 版本（2020 不内联 Add，就不会出现这个形状）。
/// </summary>
public sealed class StructuredInlineListAddPass : IStructuredResugaringPass
{
    /// <summary>落出块尾之后去哪：方法末尾（等于 <c>return;</c>）、循环体末尾（等于 <c>continue;</c>），或别处。</summary>
    private enum Tail
    {
        None,
        Return,
        Continue
    }

    /// <summary>
    /// 那次 Add 的 List：慢路径 AddWithResize 的接收者 R，或前面 <c>A = R</c> 抄出来的局部 A——clang 常让快路径与 _version 走 A、
    /// 慢路径和 Count 重读 R（RFCluster 的 <c>newClusterShards = cluster.newClusterShards; newClusterShards._version++; … cluster.newClusterShards.AddWithResize(item)</c>）。
    /// </summary>
    private sealed record ListRef(SemanticExpression Receiver, SemanticExpression.Local? Alias)
    {
        public bool Matches(SemanticExpression owner) =>
            StructuralEquality.Equal(owner, Receiver)
            || Alias is { } alias && Peel(owner) is SemanticExpression.Local local && local.Id == alias.Id;
    }

    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return Block(body, StructuredExpressionWalk.CountLocals(body), Tail.Return);
    }

    private static StructuredStatement.Block Block(StructuredStatement.Block block, IReadOnlyDictionary<int, int> counts, Tail tail)
    {
        var statements = new List<StructuredStatement>(block.Statements.Length);
        var changed = false;
        var last = StructuredContinuation.PreviousVisible(block.Statements, block.Statements.Length);
        for (var position = 0; position < block.Statements.Length; position++)
        {
            var statement = block.Statements[position];
            var rewritten = Statement(statement, counts, position == last ? tail : Tail.None);
            changed |= !ReferenceEquals(rewritten, statement);
            statements.Add(rewritten);
        }

        for (var index = 0; index < statements.Count; index++)
        {
            List<int>? removed = null;
            if (statements[index] is StructuredStatement.If conditional
                && TryInlineAdd(statements, index, conditional, counts, tail, out var add, out var folded, out var trailing, out var transfer))
            {
                statements[index] = add;
                statements.RemoveRange(index + 1, trailing);
                if (transfer is not null)
                {
                    statements.Insert(index + 1, transfer);
                }

                removed = folded;
            }
            else if (statements[index] is StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: SemanticExpression.Call call } }
                && TryStrayVersion(statements, index, call, counts, out var stray))
            {
                removed = stray;
            }

            if (removed is null)
            {
                continue;
            }

            foreach (var at in removed.OrderDescending())
            {
                statements.RemoveAt(at);
                index--;
            }

            changed = true;
        }

        return changed ? block with { Statements = [.. statements] } : block;
    }

    private static StructuredStatement Statement(StructuredStatement statement, IReadOnlyDictionary<int, int> counts, Tail tail)
    {
        switch (statement)
        {
            case StructuredStatement.Block nested:
                return Block(nested, counts, tail);
            case StructuredStatement.If conditional:
            {
                var then = Block(conditional.Then, counts, tail);
                var otherwise = conditional.Else is { } elseBlock ? Block(elseBlock, counts, tail) : null;
                return ReferenceEquals(then, conditional.Then) && ReferenceEquals(otherwise, conditional.Else)
                    ? conditional
                    : conditional with { Then = then, Else = otherwise };
            }
            case StructuredStatement.While loop when Block(loop.Body, counts, Tail.Continue) is var body && !ReferenceEquals(body, loop.Body):
                return loop with { Body = body };
            case StructuredStatement.DoWhile loop when Block(loop.Body, counts, Tail.Continue) is var body && !ReferenceEquals(body, loop.Body):
                return loop with { Body = body };
            case StructuredStatement.For loop when Block(loop.Body, counts, Tail.Continue) is var body && !ReferenceEquals(body, loop.Body):
                return loop with { Body = body };
            case StructuredStatement.ForEach loop when Block(loop.Body, counts, Tail.Continue) is var body && !ReferenceEquals(body, loop.Body):
                return loop with { Body = body };
            case StructuredStatement.Using scope when Block(scope.Body, counts, Tail.None) is var body && !ReferenceEquals(body, scope.Body):
                return scope with { Body = body };
            case StructuredStatement.Switch selection:
            {
                var cases = selection.Cases.Select(item => (Item: item, Body: Block(item.Body, counts, Tail.None))).ToList();
                var fallback = Block(selection.Default, counts, Tail.None);
                return cases.All(pair => ReferenceEquals(pair.Body, pair.Item.Body)) && ReferenceEquals(fallback, selection.Default)
                    ? selection
                    : selection with { Cases = [.. cases.Select(pair => pair.Item with { Body = pair.Body })], Default = fallback };
            }
            case StructuredStatement.Try guarded:
            {
                var body = Block(guarded.Body, counts, Tail.None);
                var handler = Block(guarded.Handler, counts, Tail.None);
                return ReferenceEquals(body, guarded.Body) && ReferenceEquals(handler, guarded.Handler)
                    ? guarded
                    : guarded with { Body = body, Handler = handler };
            }
            default:
                return statement;
        }
    }

    /// <summary>
    /// <c>if (n &gt;= items.Length) R.AddWithResize(x); else { R._size = n + 1; items[n] … = …; }</c>（或反过来的极性）
    /// 连同前面读 n / items / _version、写 _version 的几句收成 <c>R.Add(x)</c>。
    /// 两臂各以同一句转移收尾时（没有 else、慢路径 <c>AddWithResize(x); return list;</c>、块尾 <c>…; return list;</c>，
    /// g2 StaticShadowMap）收成 <c>R.Add(x)</c> 再接那句转移（<paramref name="transfer"/>）。
    /// </summary>
    private static bool TryInlineAdd(
        IReadOnlyList<StructuredStatement> statements,
        int index,
        StructuredStatement.If conditional,
        IReadOnlyDictionary<int, int> counts,
        Tail tail,
        out StructuredStatement add,
        out List<int> removed,
        out int trailing,
        out StructuredStatement? transfer)
    {
        add = null!;
        removed = [];
        trailing = 0;
        transfer = null;
        if (!TryCapacityTest(conditional.Condition, out var size, out var items, out var slowWhenTrue))
        {
            return false;
        }

        StructuredStatement.Block slow;
        StructuredStatement.Block fast;
        if (conditional.Else is { } otherwise)
        {
            (slow, fast) = slowWhenTrue ? (conditional.Then, otherwise) : (otherwise, conditional.Then);
        }
        else
        {
            // 没有 else：取进来的那一臂以落到块尾那一处的转移收尾，另一臂就是块尾剩下的语句。
            var arm = WithoutTransfer(conditional.Then, tail);
            var rest = StructuredStatementFactory.Block(statements.Skip(index + 1));
            if (arm is null && SharedTransfer(conditional.Then, rest) is ({ } thenWithout, { } restWithout, var shared))
            {
                arm = thenWithout;
                rest = restWithout;
                transfer = shared;
            }

            if (arm is null || rest.Statements.Any(StructuredContinuation.AlwaysTransfers))
            {
                return false;
            }

            (slow, fast) = slowWhenTrue ? (arm, rest) : (rest, arm);
            trailing = statements.Count - index - 1;
        }

        if (Sole(slow) is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call
                    {
                        DisplayName: "AddWithResize",
                        Receiver: { } receiver,
                        Arguments: [var item]
                    } resize
                }
            }
            || ListType(receiver, resize) is not { } listType)
        {
            return false;
        }

        // _items 挂在别的局部上：那得是前面从 R 抄出来的副本（下面往前找它的定义）。
        var alias = Peel(items) is SemanticExpression.Field { Key.Name: "_items", Receiver: SemanticExpression.Local copy }
            && !StructuralEquality.Equal(copy, receiver)
                ? copy
                : null;
        var list = new ListRef(receiver, alias);
        if (!IsFastPath(fast, list, items, size))
        {
            return false;
        }

        // items 是局部时它的定义 `items = R._items` 要在前面；直接读字段时就是 R 自己的 _items。
        var itemsLocal = items as SemanticExpression.Local;
        if (itemsLocal is null && !IsListField(items, "_items", list))
        {
            return false;
        }

        int sizeAt = -1, itemsAt = -1, versionAt = -1, versionReadAt = -1, aliasAt = -1;
        SemanticExpression.Local? versionLocal = null;
        SemanticExpression? sizeDefinition = null;
        for (var at = index - 1; at >= 0; at--)
        {
            var statement = statements[at];
            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            if (sizeAt < 0 && IsLocalAssign(statement, size.Id, out var sizeValue) && IsSizeRead(sizeValue, list))
            {
                sizeAt = at;
                sizeDefinition = sizeValue;
                continue;
            }

            if (itemsLocal is not null && itemsAt < 0 && IsLocalAssign(statement, itemsLocal.Id, out var itemsValue)
                && IsListField(itemsValue, "_items", list))
            {
                itemsAt = at;
                continue;
            }

            if (versionAt < 0 && IsVersionIncrement(statement, list, out var read))
            {
                versionAt = at;
                versionLocal = read;
                continue;
            }

            if (versionLocal is not null && versionReadAt < 0 && IsLocalAssign(statement, versionLocal.Id, out var versionValue)
                && IsListField(versionValue, "_version", list))
            {
                versionReadAt = at;
                continue;
            }

            // 副本 A = R 的定义：比它晚的几句都在只写局部的纯计算里，R 在这之间没变；再往前的不必看了。
            if (alias is not null && IsLocalAssign(statement, alias.Id, out var aliasValue))
            {
                if (StructuralEquality.Equal(Peel(aliasValue), receiver))
                {
                    aliasAt = at;
                }

                break;
            }

            // 有副本 A 时，A = R 与内联的 Add 之间求实参的几句可以带调用：C# 的 R.Add(f()) 先把 R 求进 A、再求 f()，内联的 Add 本该一律走 A；
            // Count 与慢路径重读 R，是编译器证明了那次调用没改 R 才敢做的（RFCluster 的 x = cluster.shards[0] 夹在中间）。
            if (!(IsInterleaved(statement, list) || alias is not null && IsArgumentWork(statement, list))
                || WritesReceiverLocal(statement, receiver)
                || alias is not null && IsLocalAssign(statement, alias.Id, out _))
            {
                break;
            }
        }

        // 没有 else 时快路径在 if 之后：连同那几句一起算出现次数。
        var extent = StructuredStatementFactory.Block(statements.Skip(index).Take(trailing + 1));
        var pattern = new[] { sizeAt, itemsAt, versionAt, versionReadAt }.Where(at => at >= 0).Select(at => statements[at]).Append(extent).ToList();
        if (sizeAt < 0
            || alias is not null && aliasAt < 0
            || itemsLocal is not null && itemsAt < 0
            || versionLocal is not null && versionReadAt < 0
            || itemsLocal is not null && !OnlyHere(counts, itemsLocal.Id, statements[itemsAt], extent)
            || versionLocal is not null && !OnlyHere(counts, versionLocal.Id, statements[versionReadAt], statements[versionAt]))
        {
            return false;
        }

        // n 在这几句之外还有人读：用户代码自己也取了 Count（`int index = list.Count; list.Add(v); map[key] = index;`），
        // clang 把它和 Add 里那次读 _size 合成了一个（g2 MeshWelder）。那句定义按 Count 留着，只收 Add；读的是私有 _size 的不留。
        var keepSize = !OnlyHere(counts, size.Id, statements[sizeAt], extent);
        if (keepSize && Peel(sizeDefinition!) is not SemanticExpression.Call)
        {
            return false;
        }

        // 实参里读到要删的 n / items / v（或这个 List 的内部字段）就不是那次 Add 的 item；接在后面的转移也不能读它们。
        var deleted = new[] { keepSize ? -1 : size.Id, itemsLocal?.Id ?? -1, versionLocal?.Id ?? -1 };
        if (transfer is not null && StructuredExpressionWalk.CountLocals(transfer) is var mentioned && deleted.Any(mentioned.ContainsKey))
        {
            return false;
        }
        if (SemanticExpressionWalk.All(item).Any(node =>
                node is SemanticExpression.Local local && deleted.Contains(local.Id)
                || node is SemanticExpression.Field { Key.Name: "_items" or "_size" or "_version" } inner
                    && inner.Receiver is { } owner && list.Matches(owner)))
        {
            return false;
        }

        removed = new[] { keepSize ? -1 : sizeAt, itemsAt, versionAt, versionReadAt }.Where(at => at >= 0).ToList();
        // 副本只在这几句里出现（连同它的定义）时一并删掉；别处还用就留着它的定义。
        if (alias is not null
            && counts.GetValueOrDefault(alias.Id)
                == pattern.Sum(statement => StructuredExpressionWalk.CountLocals(statement).GetValueOrDefault(alias.Id))
                    + StructuredExpressionWalk.CountLocals(statements[aliasAt]).GetValueOrDefault(alias.Id))
        {
            removed.Add(aliasAt);
        }
        add = new StructuredStatement.Semantic(
            new SemanticStatement.Expression(CollectionAddFolding.AddCall(listType, receiver, item, conditional.Evidence), conditional.Evidence),
            conditional.Evidence);
        return true;
    }

    /// <summary>已经收成的 <c>R.Add(x)</c> 前面，只隔着纯计算的那句 <c>R._version++</c> 是那次内联 Add 自己的，删掉。</summary>
    private static bool TryStrayVersion(
        IReadOnlyList<StructuredStatement> statements,
        int index,
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, int> counts,
        out List<int> removed)
    {
        removed = [];
        if (call is not { DisplayName: "Add", Receiver: { } added, Arguments.Length: 1 }
            || ListType(added, call) is null)
        {
            return false;
        }

        var receiver = new ListRef(added, null);

        for (var at = index - 1; at >= 0; at--)
        {
            var statement = statements[at];
            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            if (IsVersionIncrement(statement, receiver, out var read))
            {
                if (read is null)
                {
                    removed.Add(at);
                    return true;
                }

                for (var before = at - 1; before >= 0; before--)
                {
                    if (IsLocalAssign(statements[before], read.Id, out var value)
                        && IsListField(value, "_version", receiver)
                        && OnlyHere(counts, read.Id, statements[before], statement))
                    {
                        removed.AddRange([before, at]);
                        return true;
                    }

                    if (!IsInterleaved(statements[before], receiver))
                    {
                        return false;
                    }
                }

                return false;
            }

            if (!IsInterleaved(statement, receiver))
            {
                return false;
            }
        }

        return false;
    }

    /// <summary>
    /// 容量判断 <c>n &gt;= items.Length</c>（为真走慢路径）/ <c>n &lt; items.Length</c>（为真走快路径），操作数可带宽度转换、可交换。
    /// </summary>
    private static bool TryCapacityTest(
        SemanticExpression condition,
        out SemanticExpression.Local size,
        out SemanticExpression items,
        out bool slowWhenTrue)
    {
        size = null!;
        items = null!;
        slowWhenTrue = false;
        var negated = false;
        while (condition is SemanticExpression.Unary { Operator: "!" } not)
        {
            negated = !negated;
            condition = not.Operand;
        }

        if (condition is not SemanticExpression.Binary binary)
        {
            return false;
        }

        var (left, right) = (Peel(binary.Left), Peel(binary.Right));
        bool? slow;
        if (left is SemanticExpression.Local counted && right is SemanticExpression.Field { Key.Name: "Length", Receiver: { } array })
        {
            size = counted;
            items = Peel(array);
            slow = binary.Operator switch { ">=" => true, "<" => false, _ => null };
        }
        else if (right is SemanticExpression.Local swapped && left is SemanticExpression.Field { Key.Name: "Length", Receiver: { } other })
        {
            size = swapped;
            items = Peel(other);
            slow = binary.Operator switch { "<=" => true, ">" => false, _ => null };
        }
        else
        {
            return false;
        }

        if (slow is not { } value)
        {
            return false;
        }

        slowWhenTrue = value != negated;
        return true;
    }

    /// <summary>快路径：一句 <c>R._size = n + 1</c>，其余全是写 <c>items[n]</c>（整颗或它的字段）。</summary>
    private static bool IsFastPath(
        StructuredStatement.Block block,
        ListRef receiver,
        SemanticExpression items,
        SemanticExpression.Local size)
    {
        var sized = 0;
        var slots = 0;
        foreach (var statement in block.Statements)
        {
            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            // 元素的一段也可能已经折成内联的 setter（`items[n].set_center(v)`，二进制里就是字段写）。
            SemanticExpression target;
            SemanticExpression? value = null;
            switch (statement)
            {
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign }:
                    (target, value) = (assign.Target, assign.Value);
                    break;
                case StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Setter, Receiver: { } setterReceiver } } }:
                    target = setterReceiver;
                    break;
                default:
                    return false;
            }

            if (value is not null && IsListField(target, "_size", receiver) && IsIncrement(value, size))
            {
                sized++;
                continue;
            }

            var root = target;
            while (root is SemanticExpression.Field { Receiver: { } owner })
            {
                root = owner;
            }

            if (root is SemanticExpression.ArrayElement { Second: null, Index: var slot } element
                && Peel(slot) is SemanticExpression.Local { Id: var slotId }
                && slotId == size.Id
                && StructuralEquality.Equal(Peel(element.Array), items))
            {
                slots++;
                continue;
            }

            return false;
        }

        return sized == 1 && slots >= 1;
    }

    /// <summary>
    /// 能跨过去的中间语句：只写局部（或局部结构体的字段）、值里没有调用（内联的纯取值访问器除外）、不碰这个 List 的 _items / _size / _version。
    /// </summary>
    private static bool IsInterleaved(StructuredStatement statement, ListRef receiver)
    {
        if (statement is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var target } assign })
        {
            return false;
        }

        var root = target;
        while (root is SemanticExpression.Field { Receiver: { } owner })
        {
            root = owner;
        }

        return root is SemanticExpression.Local
            && SemanticExpressionWalk.All(assign).All(item => item switch
            {
                SemanticExpression.Call call => InlinedAccessorPurity.IsPureLoad(call),
                SemanticExpression.NewObject created => created.Type is TypeConstraint.ManagedValue,
                SemanticExpression.NewArray or SemanticExpression.Await or SemanticExpression.Lambda
                    or SemanticExpression.Unknown or SemanticExpression.RuntimeIntrinsic => false,
                SemanticExpression.Field { Key.Name: "_items" or "_size" or "_version" } field =>
                    field.Receiver is null || !receiver.Matches(field.Receiver),
                _ => true
            });
    }

    /// <summary>求实参的一句：只写局部（或局部结构体的字段），可以调用，但不分配数组、不 await、不建 lambda，也不碰这个 List 的内部字段。</summary>
    private static bool IsArgumentWork(StructuredStatement statement, ListRef receiver)
    {
        if (statement is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var target } assign })
        {
            return false;
        }

        while (target is SemanticExpression.Field { Receiver: { } owner })
        {
            target = owner;
        }

        return target is SemanticExpression.Local
            && SemanticExpressionWalk.All(assign).All(item => item switch
            {
                SemanticExpression.NewArray or SemanticExpression.Await or SemanticExpression.Lambda
                    or SemanticExpression.Unknown or SemanticExpression.RuntimeIntrinsic => false,
                SemanticExpression.Field { Key.Name: "_items" or "_size" or "_version" } field =>
                    field.Receiver is null || !receiver.Matches(field.Receiver),
                _ => true
            });
    }

    /// <summary>中间语句改写了接收者表达式里读的局部（<c>list = other</c>）：前后两段说的就不是同一个 List。</summary>
    private static bool WritesReceiverLocal(StructuredStatement statement, SemanticExpression receiver)
    {
        if (statement is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var target } })
        {
            return false;
        }

        while (target is SemanticExpression.Field { Receiver: { } owner })
        {
            target = owner;
        }

        return target is SemanticExpression.Local written
            && SemanticExpressionWalk.All(receiver).Any(node => node is SemanticExpression.Local local && local.Id == written.Id);
    }

    private static bool IsVersionIncrement(StructuredStatement statement, ListRef receiver, out SemanticExpression.Local? read)
    {
        read = null;
        if (statement is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: var target, Value: SemanticExpression.Binary { Operator: "+" } sum }
            }
            || !IsListField(target, "_version", receiver))
        {
            return false;
        }

        var (left, right) = (Peel(sum.Left), Peel(sum.Right));
        var other = IsOne(left) ? right : IsOne(right) ? left : null;
        switch (other)
        {
            case SemanticExpression.Local local:
                read = local;
                return true;
            case not null when IsListField(other, "_version", receiver):
                return true;
            default:
                return false;
        }
    }

    private static bool IsSizeRead(SemanticExpression value, ListRef receiver) =>
        Peel(value) switch
        {
            SemanticExpression.Call { DisplayName: "get_Count" or "Count", Arguments.Length: 0, Receiver: { } owner } =>
                receiver.Matches(owner),
            var field => IsListField(field, "_size", receiver)
        };

    private static bool IsIncrement(SemanticExpression value, SemanticExpression.Local size) =>
        Peel(value) is SemanticExpression.Binary { Operator: "+" } sum
        && (IsOne(Peel(sum.Left)) && Peel(sum.Right) is SemanticExpression.Local { Id: var right } && right == size.Id
            || IsOne(Peel(sum.Right)) && Peel(sum.Left) is SemanticExpression.Local { Id: var left } && left == size.Id);

    private static bool IsOne(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value) && value == 1;

    private static bool IsListField(SemanticExpression expression, string name, ListRef receiver) =>
        Peel(expression) is SemanticExpression.Field { IsStatic: false, Receiver: { } owner } field
        && field.Key.Name == name
        && receiver.Matches(owner);

    private static bool IsLocalAssign(StructuredStatement statement, int id, out SemanticExpression value)
    {
        if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var assigned } }
            && local.Id == id)
        {
            value = assigned;
            return true;
        }

        value = null!;
        return false;
    }

    private static TypeKey? ListType(SemanticExpression receiver, SemanticExpression.Call call) =>
        receiver.Type is TypeConstraint.ManagedReference { Type: { } owner } && CollectionAddFolding.IsList(owner)
            ? owner
            : call.Method?.DeclaringType is { } declaring && CollectionAddFolding.IsList(declaring)
                ? declaring
                : null;

    /// <summary>局部在整个方法里的出现次数恰好都在这两句里。</summary>
    private static bool OnlyHere(IReadOnlyDictionary<int, int> counts, int id, StructuredStatement first, StructuredStatement second) =>
        counts.GetValueOrDefault(id)
        == StructuredExpressionWalk.CountLocals(first).GetValueOrDefault(id) + StructuredExpressionWalk.CountLocals(second).GetValueOrDefault(id);

    /// <summary>块以一句和块尾落点相同的转移收尾（方法末尾的 <c>return;</c>、循环体末尾的 <c>continue;</c>）时，去掉它剩下的部分。</summary>
    private static StructuredStatement.Block? WithoutTransfer(StructuredStatement.Block block, Tail tail)
    {
        var last = StructuredContinuation.PreviousVisible(block.Statements, block.Statements.Length);
        if (last < 0
            || !(tail == Tail.Return && block.Statements[last] is StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: null } }
                || tail == Tail.Continue && block.Statements[last] is StructuredStatement.Continue))
        {
            return null;
        }

        return StructuredStatementFactory.Block(block.Statements.Where((_, at) => at != last));
    }

    /// <summary>
    /// 两块各以同一句转移收尾（<c>return list;</c> / <c>return;</c> / <c>continue;</c> / <c>break;</c>）：去掉它之后的两块与那句转移。
    /// </summary>
    private static (StructuredStatement.Block? Then, StructuredStatement.Block? Remainder, StructuredStatement? Transfer) SharedTransfer(
        StructuredStatement.Block then,
        StructuredStatement.Block rest)
    {
        var thenLast = StructuredContinuation.PreviousVisible(then.Statements, then.Statements.Length);
        var restLast = StructuredContinuation.PreviousVisible(rest.Statements, rest.Statements.Length);
        if (thenLast < 0
            || restLast < 0
            || rest.Statements[restLast] is not (StructuredStatement.Break or StructuredStatement.Continue
                or StructuredStatement.Semantic { Statement: SemanticStatement.Return })
            || !StructuralEquality.Equal(then.Statements[thenLast], rest.Statements[restLast]))
        {
            return (null, null, null);
        }

        return (
            StructuredStatementFactory.Block(then.Statements.Where((_, at) => at != thenLast)),
            StructuredStatementFactory.Block(rest.Statements.Take(restLast)),
            rest.Statements[restLast]);
    }

    private static StructuredStatement? Sole(StructuredStatement.Block block)
    {
        StructuredStatement? found = null;
        foreach (var statement in block.Statements)
        {
            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            if (found is not null)
            {
                return null;
            }

            found = statement;
        }

        return found;
    }

    private static SemanticExpression Peel(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary { Operator: "truncate" or "zero_extend" or "sign_extend" or "cast" } conversion)
        {
            expression = conversion.Operand;
        }

        return expression;
    }
}
