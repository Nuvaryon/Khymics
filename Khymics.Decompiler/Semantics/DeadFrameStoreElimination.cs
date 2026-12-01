using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics.Analyst;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 写进一颗之后再没人读的帧上值类型局部的访存：<c>store.unknown / store.compound(v…, t, off)</c>，t 是帧变量恢复出的值类型局部。
/// clang 把 sret 槽在拷走之后接着当别的用、或把一颗结构体的尾巴清零（g2 <c>foreach (var kv in dict)</c>：<c>GetEnumerator</c> 的 sret 槽整颗拷进
/// foreach 的枚举器之后，原槽又被 <c>stp xzr, x8</c> 写了一次），这些写认不出字段、源码里也没有，留成 <c>InvokeVoid("store.compound", …)</c>。
/// 从这次写往后的每条路上 t 都不再出现（作别的写的基址、整颗重新赋值都不算读），写的值又没有副作用时，删掉。
/// 判据只看 IR 的数据流，不看类型名。
/// </summary>
public static class DeadFrameStoreElimination
{
    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var successors = SemanticReachability.LivenessSuccessors(method.Blocks);
        var definitions = SemanticDefinitions.Collect(method);
        // 曾经由 `this`、byref 形参或托管引用/按引用指针赋值的局部（含传递拷贝）以及方法内被取址（&local）的局部，
        // 均可能指向外部对象或已被别名观察，绝不能按死帧写删掉。
        var referenceAliases = new HashSet<int>();
        var addressTakenLocals = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(b => b.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local aliasTarget, Value: var aliasValue }
                && (aliasValue is SemanticExpression.Parameter { Index: -1 }
                    || (aliasValue is SemanticExpression.Parameter byRefParam && ByRefParameterAccessFolding.IsByRef(byRefParam))
                    || aliasValue.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef))
            {
                referenceAliases.Add(aliasTarget.Id);
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (expr is SemanticExpression.AddressOf addressOf)
                {
                    if (addressOf.Target is SemanticExpression.Local addrLocal)
                    {
                        addressTakenLocals.Add(addrLocal.Id);
                    }
                    else if (addressOf.Target is SemanticExpression.Field addrField
                        && Root(addrField) is SemanticExpression.Local addrRoot)
                    {
                        addressTakenLocals.Add(addrRoot.Id);
                    }
                }
            }
        }

        // 传递闭包：若 b = a 且 a 属于外部别名，则 b 也是外部别名。
        var aliasChanged = true;
        while (aliasChanged)
        {
            aliasChanged = false;
            foreach (var statement in method.Blocks.SelectMany(b => b.Statements))
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local dst, Value: SemanticExpression.Local src }
                    && referenceAliases.Contains(src.Id)
                    && referenceAliases.Add(dst.Id))
                {
                    aliasChanged = true;
                }
            }
        }

        var dead = new HashSet<(int Block, int Index)>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                switch (block.Statements[index])
                {
                    case SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                        when Base(store) is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } frame
                            && !referenceAliases.Contains(frame.Id)
                            && !addressTakenLocals.Contains(frame.Id)
                            && Values(store).All(value => Pure(value, definitions))
                            && !ReadAfter(blocks, successors, block.Id, index, frame.Id):
                    // 字段折叠之后同样的写长这样（struct 的逐片搬运：`list.Add(a)` 折回之后，中转那颗局部只剩写）。
                    case SemanticStatement.Assign { Target: SemanticExpression.Field fieldTarget, Value: var written }
                        when Root(fieldTarget) is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } holder
                            && !referenceAliases.Contains(holder.Id)
                            && !addressTakenLocals.Contains(holder.Id)
                            && Pure(written, definitions)
                            && !ReadAfter(blocks, successors, block.Id, index, holder.Id):
                        dead.Add((block.Id, index));
                        break;
                }
            }
        }

        CollectDeadRawFrameStores(method, definitions, dead);

        if (dead.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var group in dead.GroupBy(site => site.Block))
        {
            var statements = blocks[group.Key].Statements;
            var drop = group.Select(site => site.Index).ToHashSet();
            rewritten[group.Key] = new SemanticBlock(
                group.Key,
                statements.Where((_, index) => !drop.Contains(index)).ToImmutableArray(),
                blocks[group.Key].ExceptionSuccessors);
        }

        return SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>基址实参：最后一个是常数位移时是它前面那个，否则是最后一个。</summary>
    private static SemanticExpression? Base(SemanticStatement.StoreIntrinsic store) =>
        store.Arguments.Length >= 2
            ? store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _) ? store.Arguments[^2] : store.Arguments[^1]
            : null;

    /// <summary>写进去的那几路值（基址与常数位移之前的实参）。</summary>
    private static IEnumerable<SemanticExpression> Values(SemanticStatement.StoreIntrinsic store) =>
        store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _)
            ? store.Arguments[..^2]
            : store.Arguments[..^1];

    /// <summary>写的目标是值类型局部（或它里面嵌套的值类型字段）时给出那个局部；穿过引用字段就是别的对象了。</summary>
    private static SemanticExpression? Root(SemanticExpression.Field field) =>
        field.Receiver switch
        {
            SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local => local,
            SemanticExpression.Field { Type: TypeConstraint.ManagedValue } nested => Root(nested),
            _ => null
        };

    private static bool Pure(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 } => true,
            // 成对返回的值在寄存器里的第二格（stp x0, x1 把两格写进槽）：只是读这颗值本身。
            SemanticExpression.RuntimeIntrinsic { Name: "load.register_lane", Arguments: [var whole, ..] } => Pure(whole, definitions),
            // 读自己的帧：不会陷入，也没有别的效果。
            SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var address, ..] } => AddressForm.Of(address, definitions).IsFrame,
            SemanticExpression.Field { Receiver: var receiver } => receiver is null || Pure(receiver, definitions),
            SemanticExpression.Unary { Operand: var operand } => Pure(operand, definitions),
            SemanticExpression.Binary { Left: var left, Right: var right } => Pure(left, definitions) && Pure(right, definitions),
            _ => false
        };

    /// <summary>从 (block, index) 之后往下走，t 会不会被读：别的写只拿它当基址、整颗重新赋值（之后的读看的是新值）都不算。</summary>
    private static bool ReadAfter(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, int[]> successors,
        int start,
        int index,
        int frame)
    {
        if (Scan(blocks[start].Statements, index + 1, frame) is { } decided)
        {
            return decided;
        }

        var visited = new HashSet<int>();
        var pending = new Stack<int>(successors.GetValueOrDefault(start) ?? []);
        foreach (var handler in blocks[start].ExceptionSuccessors)
        {
            pending.Push(handler);
        }

        while (pending.Count > 0)
        {
            var current = pending.Pop();
            if (!visited.Add(current) || !blocks.TryGetValue(current, out var block))
            {
                continue;
            }

            if (Scan(block.Statements, 0, frame) is { } outcome)
            {
                if (outcome)
                {
                    return true;
                }

                continue;
            }

            foreach (var next in successors.GetValueOrDefault(current) ?? [])
            {
                pending.Push(next);
            }

            foreach (var handler in block.ExceptionSuccessors)
            {
                pending.Push(handler);
            }
        }

        return false;
    }

    /// <summary>true：读了；false：整颗重新赋值（这条路到此为止）；null：没碰到，接着往下。</summary>
    private static bool? Scan(ImmutableArray<SemanticStatement> statements, int from, int frame)
    {
        for (var index = from; index < statements.Length; index++)
        {
            var statement = statements[index];
            if (statement is SemanticStatement.StoreIntrinsic store && Base(store) is SemanticExpression.Local { Id: var target } && target == frame)
            {
                if (Values(store).Any(argument => Mentions(argument, frame)))
                {
                    return true;
                }

                continue;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned }, Value: var value } && assigned == frame)
            {
                return Mentions(value, frame) ? true : false;
            }

            // 写它的一个字段不算读它。
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field written, Value: var fieldValue }
                && Root(written) is SemanticExpression.Local { Id: var holder }
                && holder == frame)
            {
                if (Mentions(fieldValue, frame))
                {
                    return true;
                }

                continue;
            }

            if (SemanticExpressionWalk.Roots(statement).Any(root => Mentions(root, frame)))
            {
                return true;
            }
        }

        return null;
    }

    private static bool Mentions(SemanticExpression expression, int frame) =>
        SemanticExpressionWalk.All(expression).OfType<SemanticExpression.Local>().Any(local => local.Id == frame);

    /// <summary>
    /// 不动点消除死原始帧写（<c>store.unknown / store.compound</c> 写到 <c>SP0 + off</c>，<c>off &lt; 0</c>）：
    /// 方法内无未解/间接调用、无栈传出参（所有托管调用实参均落在寄存器内）、无指向帧的外部逃逸或变址帧读时，
    /// 整个方法内从未被任何读或其它存活帧写引用的负偏移帧槽必为死写（如 C++ 异常栈消除后留下的
    /// <c>__leave_target</c> / 死结构体拷贝槽）。按不动点迭代，先删只写槽（例如存着另一个槽地址的槽），
    /// 下一轮再删因之不再逃逸的内层槽。
    /// </summary>
    private static void CollectDeadRawFrameStores(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<(int Block, int Index)> dead)
    {
        if (HasPotentialStackArgOrUnknownCall(method))
        {
            return;
        }

        var localAssignCounts = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(b => b.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
            {
                localAssignCounts[target.Id] = localAssignCounts.GetValueOrDefault(target.Id) + 1;
            }
        }

        for (var round = 0; round < 8; round++)
        {
            var liveRanges = new List<(long Start, long End)>();
            var candidates = new List<(int BlockId, int Index, long Start, long End)>();
            foreach (var block in method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    if (dead.Contains((block.Id, index)))
                    {
                        continue;
                    }

                    var statement = block.Statements[index];
                    if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                        && TryRawFrameStore(store, definitions, out var storeStart, out var storeWidth))
                    {
                        var values = Values(store).ToArray();
                        var valuesPure = true;
                        foreach (var value in values)
                        {
                            if (!Pure(value, definitions))
                            {
                                valuesPure = false;
                            }

                            if (!CollectRawFrameUses(value, definitions, allowDirectFrameValue: true, liveRanges))
                            {
                                return;
                            }
                        }

                        if (valuesPure && storeStart < 0)
                        {
                            candidates.Add((block.Id, index, storeStart, storeStart + storeWidth));
                        }

                        continue;
                    }

                    if (statement is SemanticStatement.Expression
                        {
                            Value: SemanticExpression.RuntimeIntrinsic
                            {
                                Name: "call.memset" or "memset",
                                Arguments: [var memsetDest, var memsetFill, var memsetLen, ..]
                            }
                        }
                        && SemanticConstants.TryInt64(SemanticDefinitions.Deref(memsetFill, definitions), out _)
                        && SemanticConstants.TryInt64(SemanticDefinitions.Deref(memsetLen, definitions), out var memsetBytes)
                        && memsetBytes > 0
                        && AddressForm.Of(memsetDest, definitions) is { IsFrame: true, Constant: var memsetStart })
                    {
                        if (memsetStart < 0)
                        {
                            candidates.Add((block.Id, index, memsetStart, unchecked(memsetStart + memsetBytes)));
                        }

                        continue;
                    }

                    // 单赋值定义帧基址局部（`fp = sp#0 - 224`、`addr = fp + 92`）本身不算消费；
                    // 只有真正使用该局部的语句才会触发读或逃逸检查。
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local targetLocal, Value: var assignedValue }
                        && localAssignCounts.GetValueOrDefault(targetLocal.Id) == 1
                        && AddressForm.Of(assignedValue, definitions).IsFrame)
                    {
                        continue;
                    }

                    if (!CollectStatementRawFrameUses(statement, definitions, liveRanges))
                    {
                        return;
                    }
                }
            }

            var added = 0;
            foreach (var (blockId, index, start, end) in candidates)
            {
                if (!OverlapsAny(start, end, liveRanges) && dead.Add((blockId, index)))
                {
                    added++;
                }
            }

            if (added == 0)
            {
                break;
            }
        }
    }

    private static bool HasPotentialStackArgOrUnknownCall(SemanticMethod method)
    {
        foreach (var node in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is SemanticExpression.RuntimeIntrinsic { Name: var name }
                && name.StartsWith("call.", StringComparison.Ordinal)
                && name is not ("call.__cxa_begin_catch"
                    or "call.__cxa_end_catch"
                    or "call.__cxa_allocate_exception"
                    or "call.__cxa_throw"
                    or "call._Unwind_Resume"
                    or "call.memset"))
            {
                return true;
            }

            if (node is SemanticExpression.Call call && StackArgumentBinding.HasPendingStackArguments(call))
            {
                return true;
            }

            if (node is SemanticExpression.NewObject created
                && created.Arguments.Any(arg => StackArgumentBinding.IsPlaceholder(arg, out _, out _, out _)))
            {
                return true;
            }
        }

        return false;
    }

    private static bool TryRawFrameStore(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out long offset,
        out int width)
    {
        offset = 0;
        width = FrameByteIntervals.ConservativeStoreWidth(store);
        if (store.Arguments.Length < 2)
        {
            return false;
        }

        long disp = 0;
        var hasDisp = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out disp);

        var baseArg = hasDisp ? store.Arguments[^2] : store.Arguments[^1];
        var form = AddressForm.Of(baseArg, definitions);
        if (!form.IsFrame)
        {
            return false;
        }

        offset = unchecked(form.Constant + disp);
        return true;
    }

    private static bool CollectStatementRawFrameUses(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        List<(long Start, long End)> liveRanges)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                return CollectRawFrameUses(assign.Target, definitions, allowDirectFrameValue: false, liveRanges)
                    && CollectRawFrameUses(assign.Value, definitions, allowDirectFrameValue: false, liveRanges);
            case SemanticStatement.Expression expr:
                return CollectRawFrameUses(expr.Value, definitions, allowDirectFrameValue: false, liveRanges);
            case SemanticStatement.Return { Value: { } value }:
                return CollectRawFrameUses(value, definitions, allowDirectFrameValue: false, liveRanges);
            case SemanticStatement.Throw thrown:
                return CollectRawFrameUses(thrown.Value, definitions, allowDirectFrameValue: false, liveRanges);
            case SemanticStatement.ConditionalBranch branch:
                return CollectRawFrameUses(branch.Condition, definitions, allowDirectFrameValue: false, liveRanges);
            case SemanticStatement.IndirectBranch indirect:
                return CollectRawFrameUses(indirect.Target, definitions, allowDirectFrameValue: false, liveRanges);
            case SemanticStatement.StoreIntrinsic store:
                foreach (var arg in store.Arguments)
                {
                    if (!CollectRawFrameUses(arg, definitions, allowDirectFrameValue: false, liveRanges))
                    {
                        return false;
                    }
                }

                return true;
            default:
                return true;
        }
    }

    private static bool CollectRawFrameUses(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool allowDirectFrameValue,
        List<(long Start, long End)> liveRanges)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: 1 or 2 } load)
        {
            var disp = 0L;
            var hasDisp = load.Arguments.Length == 2 && SemanticConstants.TryInt64(load.Arguments[1], out disp);
            if (load.Arguments.Length == 2 && !hasDisp)
            {
                if (AddressForm.Of(load.Arguments[0], definitions).Terms.ContainsKey(AddressForm.FrameAtom)
                    || AddressForm.Of(load.Arguments[1], definitions).Terms.ContainsKey(AddressForm.FrameAtom))
                {
                    return false;
                }

                return CollectRawFrameUses(load.Arguments[0], definitions, false, liveRanges)
                    && CollectRawFrameUses(load.Arguments[1], definitions, false, liveRanges);
            }

            var form = AddressForm.Of(load.Arguments[0], definitions);
            if (form.IsFrame)
            {
                var start = unchecked(form.Constant + disp);
                var width = FrameByteIntervals.ConservativeLoadWidth(load);
                liveRanges.Add((start, start + width));
                return true;
            }

            if (form.Terms.ContainsKey(AddressForm.FrameAtom))
            {
                return false;
            }

            return CollectRawFrameUses(load.Arguments[0], definitions, false, liveRanges);
        }

        if (allowDirectFrameValue)
        {
            var direct = AddressForm.Of(expression, definitions);
            if (direct.IsFrame)
            {
                // 逃逸的帧指针可能承载任意大小结构体（>16B），绝不截断在 +16B。
                liveRanges.Add((direct.Constant, long.MaxValue));
                return true;
            }
        }

        var exprForm = AddressForm.Of(expression, definitions);
        if (exprForm.Terms.ContainsKey(AddressForm.FrameAtom))
        {
            return false;
        }

        switch (expression)
        {
            case SemanticExpression.Unary unary:
                return CollectRawFrameUses(unary.Operand, definitions, false, liveRanges);
            case SemanticExpression.Binary binary:
                return CollectRawFrameUses(binary.Left, definitions, false, liveRanges)
                    && CollectRawFrameUses(binary.Right, definitions, false, liveRanges);
            case SemanticExpression.Field { Receiver: { } recv }:
                return CollectRawFrameUses(recv, definitions, false, liveRanges);
            case SemanticExpression.Dereference deref:
                return CollectRawFrameUses(deref.Pointer, definitions, false, liveRanges);
            case SemanticExpression.AddressOf addressOf:
                return CollectRawFrameUses(addressOf.Target, definitions, false, liveRanges);
            case SemanticExpression.Await awaitExpr:
                return CollectRawFrameUses(awaitExpr.Expression, definitions, false, liveRanges);
            case SemanticExpression.StackAlloc stackAlloc:
                return CollectRawFrameUses(stackAlloc.Count, definitions, false, liveRanges);
            case SemanticExpression.Lambda lambda:
                foreach (var innerStmt in lambda.BodyStatements)
                {
                    if (!CollectStatementRawFrameUses(innerStmt, definitions, liveRanges))
                    {
                        return false;
                    }
                }

                return true;
            case SemanticExpression.ArrayElement element:
                if (!CollectRawFrameUses(element.Array, definitions, false, liveRanges)
                    || !CollectRawFrameUses(element.Index, definitions, false, liveRanges)
                    || (element.Second is not null && !CollectRawFrameUses(element.Second, definitions, false, liveRanges)))
                {
                    return false;
                }

                if (!element.ExtraIndices.IsDefaultOrEmpty)
                {
                    foreach (var extra in element.ExtraIndices)
                    {
                        if (!CollectRawFrameUses(extra, definitions, false, liveRanges))
                        {
                            return false;
                        }
                    }
                }

                return true;
            case SemanticExpression.Call call:
                if (call.Receiver is { } callRecv && !CollectRawFrameUses(callRecv, definitions, false, liveRanges))
                {
                    return false;
                }

                if (call.StructureReturn is { } sret && !CollectRawFrameUses(sret, definitions, false, liveRanges))
                {
                    return false;
                }

                if (call.HiddenMethodInfo is { } hidden && !CollectRawFrameUses(hidden, definitions, false, liveRanges))
                {
                    return false;
                }

                foreach (var arg in call.Arguments)
                {
                    if (!CollectRawFrameUses(arg, definitions, false, liveRanges))
                    {
                        return false;
                    }
                }

                return true;
            case SemanticExpression.NewObject created:
                foreach (var arg in created.Arguments)
                {
                    if (!CollectRawFrameUses(arg, definitions, false, liveRanges))
                    {
                        return false;
                    }
                }

                return true;
            case SemanticExpression.NewArray array:
                if (!CollectRawFrameUses(array.Length, definitions, false, liveRanges))
                {
                    return false;
                }

                if (!array.ExtraLengths.IsDefaultOrEmpty)
                {
                    foreach (var extra in array.ExtraLengths)
                    {
                        if (!CollectRawFrameUses(extra, definitions, false, liveRanges))
                        {
                            return false;
                        }
                    }
                }

                if (!array.Elements.IsDefaultOrEmpty)
                {
                    foreach (var item in array.Elements)
                    {
                        if (!CollectRawFrameUses(item, definitions, false, liveRanges))
                        {
                            return false;
                        }
                    }
                }

                return true;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                if (intrinsic.StructureReturn is { } intrinsicSret
                    && !CollectRawFrameUses(intrinsicSret, definitions, false, liveRanges))
                {
                    return false;
                }

                if (!intrinsic.FloatRegisters.IsDefaultOrEmpty)
                {
                    foreach (var floatReg in intrinsic.FloatRegisters)
                    {
                        if (!CollectRawFrameUses(floatReg, definitions, false, liveRanges))
                        {
                            return false;
                        }
                    }
                }

                foreach (var arg in intrinsic.Arguments)
                {
                    if (!CollectRawFrameUses(arg, definitions, false, liveRanges))
                    {
                        return false;
                    }
                }

                return true;
            default:
                return true;
        }
    }

    private static bool OverlapsAny(long start, long end, List<(long Start, long End)> ranges)
    {
        foreach (var (rStart, rEnd) in ranges)
        {
            if (start < rEnd && rStart < end)
            {
                return true;
            }
        }

        return false;
    }
}
