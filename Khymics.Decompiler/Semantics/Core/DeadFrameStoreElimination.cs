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
    public static SemanticMethod Apply(SemanticMethod method, bool includeRawFrameStores = true)
    {
        ArgumentNullException.ThrowIfNull(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var successors = SemanticReachability.LivenessSuccessors(method.Blocks);
        var definitions = SemanticDefinitions.Collect(method);
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method);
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
                            && Values(store).All(value => Pure(value, definitions, pointerSize))
                            && !ReadAfter(blocks, successors, block.Id, index, frame.Id):
                    // 字段折叠之后同样的写长这样（struct 的逐片搬运：`list.Add(a)` 折回之后，中转那颗局部只剩写）。
                    case SemanticStatement.Assign { Target: SemanticExpression.Field fieldTarget, Value: var written }
                        when Root(fieldTarget) is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } holder
                            && !referenceAliases.Contains(holder.Id)
                            && !addressTakenLocals.Contains(holder.Id)
                            && Pure(written, definitions, pointerSize)
                            && !ReadAfter(blocks, successors, block.Id, index, holder.Id):
                        dead.Add((block.Id, index));
                        break;
                }
            }
        }

        if (includeRawFrameStores)
        {
            var hasCanaryCheck = HasLiveTlsCanaryCheck(method, definitions);
            CollectDeadRawFrameStores(method, definitions, pointerSize, dead, includeTls: !hasCanaryCheck);
        }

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

    /// <summary>基址实参：优先按 KnownAddressStart 解析；否则最后一个是常数位移时是它前面那个，否则是最后一个。</summary>
    private static SemanticExpression? Base(SemanticStatement.StoreIntrinsic store)
    {
        if (store.Arguments.Length < 2)
        {
            return null;
        }

        if (store.KnownAddressStart is { } known && known >= 0 && known < store.Arguments.Length)
        {
            return store.Arguments[known];
        }

        if (store.Name != "store.compound"
            && store.Arguments.Length == 3
            && !SemanticConstants.TryInt64(store.Arguments[^1], out _))
        {
            return null;
        }

        return store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _)
            ? store.Arguments[^2]
            : store.Arguments[^1];
    }

    /// <summary>写进去的那几路值（基址与位移之前的实参）。</summary>
    private static IEnumerable<SemanticExpression> Values(SemanticStatement.StoreIntrinsic store) =>
        store.Arguments.Take(FrameByteIntervals.ValueOperandCount(store));

    /// <summary>写的目标是值类型局部（或它里面嵌套的值类型字段）时给出那个局部；穿过引用字段就是别的对象了。</summary>
    private static SemanticExpression? Root(SemanticExpression.Field field) =>
        field.Receiver switch
        {
            SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local => local,
            SemanticExpression.Field { Type: TypeConstraint.ManagedValue } nested => Root(nested),
            _ => null
        };

    private static bool IsValueRootedField(SemanticExpression.Field field) =>
        field.Receiver switch
        {
            SemanticExpression.Local { Type: TypeConstraint.ManagedValue } => true,
            SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue } => true,
            SemanticExpression.Field { Type: TypeConstraint.ManagedValue } nested => IsValueRootedField(nested),
            _ => false
        };

    private static bool Pure(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant or SemanticExpression.Unknown => true,
            SemanticExpression.RuntimeIntrinsic { Name: var intrName, Arguments.Length: 0 }
                when intrName is "Default" or "arm64.mrs" || intrName.StartsWith("arm64.mrs.", StringComparison.Ordinal) => true,
            // 成对返回的值在寄存器里的第二格（stp x0, x1 把两格写进槽）：只是读这颗值本身。
            SemanticExpression.RuntimeIntrinsic { Name: "load.register_lane", Arguments: [var whole, ..] } => Pure(whole, definitions, pointerSize),
            // 读自己的帧或 AArch64 TLS 保护字（tpidr_el0 + 40）：不会陷入，也没有别的效果。
            SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: var args }
                when (args.Length == 1 || (args.Length == 2 && SemanticConstants.TryInt64(args[1], out _))) =>
                ResolveFrameOrAddressForm(args[0], definitions, null, pointerSize).IsFrame
                || IsTlsBase(args[0], definitions),
            SemanticExpression.Field field => IsValueRootedField(field),
            SemanticExpression.Unary { Operator: var uop, Type: var utype, Operand: var operand }
                when uop is not ("unbox" or "throw" or "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec")
                    && !(uop == "cast" && utype is TypeConstraint.ManagedReference { Type: { Namespace: not "System" } or { Name: not "Object" } }) =>
                Pure(operand, definitions, pointerSize),
            SemanticExpression.Binary { Left: var left, Right: var right } =>
                Pure(left, definitions, pointerSize) && Pure(right, definitions, pointerSize),
            _ => false
        };

    private static AddressForm ResolveFrameOrAddressForm(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, AddressForm>? expanded,
        int pointerSize)
    {
        if (FramePointerAddressFolding.TryFrameOffset(expression, definitions, out var frameOffset))
        {
            return AddressForm.Atom(AddressForm.FrameAtom, expression).Offset(frameOffset);
        }

        return expanded is not null
            ? AddressForm.Of(expression, definitions, expanded, pointerSize)
            : AddressForm.Of(expression, definitions, pointerSize);
    }

    private static bool IsTlsBase(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        return SemanticDefinitions.Deref(expression, definitions) is SemanticExpression.RuntimeIntrinsic { Name: var name }
            && (name == "arm64.mrs" || name.StartsWith("arm64.mrs.", StringComparison.Ordinal));
    }

    private static bool IsTlsStackCanaryValue(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        var seen = new HashSet<int>();
        while (true)
        {
            if (current is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "bit_cast" } u)
            {
                current = u.Operand;
                continue;
            }

            if (current is SemanticExpression.Local l && seen.Add(l.Id) && definitions.TryGetValue(l.Id, out var def))
            {
                current = def;
                continue;
            }

            break;
        }

        return current is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments.IsDefault: false, Arguments.Length: 2 } load
            && SemanticConstants.TryInt64(load.Arguments[1], out var offset)
            && offset == 40
            && IsTlsBase(load.Arguments[0], definitions);
    }

    private static bool HasLiveTlsCanaryCheck(SemanticMethod method, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.ConditionalBranch cond
                    && SemanticExpressionWalk.All(cond.Condition).Any(e => IsTlsStackCanaryValue(e, definitions) || IsTlsBase(e, definitions)))
                {
                    return true;
                }

                if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments.IsDefault: false, Arguments.Length: >= 2 } s
                    && IsTlsStackCanaryValue(s.Arguments[0], definitions))
                {
                    continue;
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.Binary { Operator: "==" or "!=" or "^" } bin
                        && (IsTlsStackCanaryValue(bin.Left, definitions) || IsTlsStackCanaryValue(bin.Right, definitions)))
                    {
                        return true;
                    }

                    if (expr is SemanticExpression.RuntimeIntrinsic { Name: var name }
                        && name.Contains("stack_chk", StringComparison.OrdinalIgnoreCase))
                    {
                        return true;
                    }
                }
            }
        }

        return false;
    }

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

    public static SemanticMethod DropRawStores(SemanticMethod method, out int removed, bool includeTls = false)
    {
        removed = 0;
        ArgumentNullException.ThrowIfNull(method);
        if (!method.Blocks.Any(b => b.Statements.Any(s => s is SemanticStatement.StoreIntrinsic
                or SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.memset" or "memset" } })))
            return method;
        var dead = new HashSet<(int Block, int Index)>();
        var definitions = SemanticDefinitions.Collect(method);
        CollectDeadRawFrameStores(method, definitions, SemanticLayoutHelper.ResolvePointerSize(method), dead, includeTls);
        removed = dead.Count;
        if (removed == 0) return method;
        return SemanticReachability.WithBlocks(method, method.Blocks.Select(b =>
            b with { Statements = [.. b.Statements.Where((_, i) => !dead.Contains((b.Id, i)))] }));
    }

    private readonly record struct FrameWrite(
        int Index,
        ImmutableArray<FrameByteInterval> Intervals,
        bool Exact,
        List<FrameByteInterval>? Dependencies,
        bool EscapesFrame = false)
    {
        public bool Overlaps(FrameByteInterval range)
        {
            foreach (var iv in Intervals)
            {
                if (iv.Overlaps(range))
                {
                    return true;
                }
            }

            return false;
        }
    }

    // Each read requests the contents before its statement. A removable store's
    // own reads (and any intra-frame pointer it stores) become active only when some path needs its result.
    private static void CollectDeadRawFrameStores(
        SemanticMethod method, IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize, HashSet<(int Block, int Index)> dead, bool includeTls)
    {
        var onlyCalleeSavedSpills = HasPotentialStackArgOrUnknownCall(method);
        var graph = SemanticCfg.Build(method);
        var writes = new Dictionary<int, List<FrameWrite>>();
        var candidates = new HashSet<(int Block, int Index)>();
        var isolatedPrologueSites = new HashSet<(int Block, int Index)>();
        var allMethodReads = new List<FrameByteInterval>();
        var framePointerEscaped = false;
        var demanded = new Queue<(int Block, int Before, FrameByteInterval Range, bool Exceptional)>();
        var requested = new HashSet<(int Block, int Before, FrameByteInterval Range, bool Exceptional)>();
        var expanded = new Dictionary<int, AddressForm>();
        AddressForm Form(SemanticExpression e) => ResolveFrameOrAddressForm(e, definitions, expanded, pointerSize);

        // 收集多定义纯帧地址局部（如两分支汇合的 `ptr = sp + 48` / `ptr = sp + 64`）：只要每条赋值均无副作用且摊平为常量帧偏移，
        // 则向该局部的写覆盖全部候选偏移区间；若该局部出现在访存地址之外的位置，仍在 Collect 中记作帧地址外泄。
        var multiDefFrameSets = new Dictionary<int, HashSet<long>>();
        var disqualifiedMulti = new HashSet<int>();
        foreach (var st in method.Blocks.SelectMany(b => b.Statements))
        {
            if (st is not SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var rhs }
                || definitions.ContainsKey(tgt.Id)
                || disqualifiedMulti.Contains(tgt.Id))
            {
                continue;
            }

            if (!EvaluationEffects.AnyObservable(rhs) && Form(rhs) is { IsFrame: true } rhsForm)
            {
                if (!multiDefFrameSets.TryGetValue(tgt.Id, out var set))
                {
                    multiDefFrameSets[tgt.Id] = set = [];
                }

                set.Add(rhsForm.Constant);
            }
            else
            {
                disqualifiedMulti.Add(tgt.Id);
                multiDefFrameSets.Remove(tgt.Id);
            }
        }

        var outgoingRanges = StackArgumentBinding.OutgoingReads(method, definitions);
        foreach (var (outStart, outEnd) in outgoingRanges)
        {
            if (outEnd > outStart)
            {
                allMethodReads.Add(new(outStart, outEnd));
            }
        }

        var roots = new List<FrameByteInterval>();
        foreach (var block in method.Blocks)
        for (var index = 0; index < block.Statements.Length; ++index)
        {
            var site = (block.Id, index);
            if (dead.Contains(site)) continue;
            roots.Clear();
            var statement = block.Statements[index];
            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                && TryRawFrameStoreIntervals(store, definitions, multiDefFrameSets, pointerSize, out var rawIntervals, out var width))
            {
                if (width <= 0 || rawIntervals.IsDefaultOrEmpty) return;
                var values = Values(store).ToArray();
                var tls = values.Length == 1 && IsTlsStackCanaryValue(values[0], definitions);
                var exact = rawIntervals.Length == 1 && FrameByteIntervals.ExactStoreWidth(store) is not null;
                var calleeSavedBackup = values.Length > 0 && values.All(v => IsCalleeSavedLiveInValue(v, definitions));
                var isolatedPrologueBackup = calleeSavedBackup || (tls && includeTls);
                var withinFrame = rawIntervals.All(iv => exact ? iv.End <= 0 : iv.Start < 0);
                var overlapsOutgoing = !isolatedPrologueBackup
                    && outgoingRanges.Any(r => rawIntervals.Any(iv => iv.Overlaps(r.Start, r.End)));
                var clampedIntervals = exact
                    ? rawIntervals
                    : [.. rawIntervals.Select(iv => new FrameByteInterval(iv.Start, iv.Start < 0 ? Math.Min(0L, iv.End) : iv.End))];
                var addrArgs = store.Arguments.Skip(values.Length);
                var removable = (!onlyCalleeSavedSpills || isolatedPrologueBackup)
                    && !overlapsOutgoing
                    && (tls ? includeTls : withinFrame)
                    && values.Length > 0 && store.ZeroFrom == 0
                    && values.All(v => Pure(v, definitions, pointerSize))
                    && addrArgs.All(a => Pure(a, definitions, pointerSize));
                var reads = removable ? new List<FrameByteInterval>() : roots;
                var storeEscapesFrame = false;
                foreach (var value in values)
                {
                    if (!Collect(value, reads, out var valEscapes)) return;
                    storeEscapesFrame |= valEscapes;
                }

                if (!removable && storeEscapesFrame)
                {
                    framePointerEscaped = true;
                }

                if (removable && isolatedPrologueBackup)
                    isolatedPrologueSites.Add(site);
                Record(block.Id, new(index, clampedIntervals, exact, removable ? reads : null, removable && storeEscapesFrame));
            }
            else if (statement is SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic
                    { Name: "call.memset" or "memset", Arguments: [var address, var fill, var length],
                      Operation: null, StructureReturn: null, FloatRegisters.IsDefaultOrEmpty: true } set }
                && Form(address) is { IsFrame: true, Constant: < 0 and var dest }
                && SemanticConstants.TryInt64(SemanticDefinitions.Deref(fill, definitions), out _)
                && SemanticConstants.TryInt64(SemanticDefinitions.Deref(length, definitions), out var count)
                && count > 0 && dest + count <= 0 && !set.Arguments.Any(EvaluationEffects.AnyObservable)
                && !outgoingRanges.Any(r => new FrameByteInterval(dest, dest + count).Overlaps(r.Start, r.End)))
            {
                Record(block.Id, new(index, [new(dest, dest + count)], true, []));
            }
            else if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var rhs })
            {
                if ((definitions.ContainsKey(local.Id) || multiDefFrameSets.ContainsKey(local.Id))
                    && Form(rhs).IsFrame
                    && !EvaluationEffects.AnyObservable(rhs))
                {
                    continue;
                }

                if (!Collect(rhs, roots, out var rhsEscapes)) return;
                framePointerEscaped |= rhsEscapes;
            }
            else
            {
                foreach (var root in SemanticExpressionWalk.Roots(statement))
                {
                    if (!Collect(root, roots, out var rootEscapes)) return;
                    framePointerEscaped |= rootEscapes;
                }
            }

            allMethodReads.AddRange(roots);
            foreach (var read in roots) Demand(block.Id, index, read);
        }

        void ActivateFrameEscape()
        {
            if (framePointerEscaped) return;
            framePointerEscaped = true;
            foreach (var (bId, bWrites) in writes)
            {
                foreach (var w in bWrites)
                {
                    var site = (bId, w.Index);
                    if (!isolatedPrologueSites.Contains(site) && candidates.Remove(site) && w.Dependencies is { } deps)
                    {
                        allMethodReads.AddRange(deps);
                        foreach (var dep in deps) Demand(bId, w.Index, dep);
                    }
                }
            }
        }

        if (framePointerEscaped)
        {
            framePointerEscaped = false;
            ActivateFrameEscape();
        }

        // 先将非候选写（不可删写）的依赖加入全局与局部需求。
        foreach (var (blkId, blkWrites) in writes)
        {
            foreach (var w in blkWrites)
            {
                if (w.Dependencies is { Count: > 0 } deps && !candidates.Contains((blkId, w.Index)))
                {
                    allMethodReads.AddRange(deps);
                    foreach (var dep in deps) Demand(blkId, w.Index, dep);
                }
            }
        }

        if (graph.HasUnresolvedIndirectBranch && candidates.Count > 0)
        {
            var changed = true;
            while (changed && candidates.Count > 0)
            {
                changed = false;
                foreach (var (blkId, blkWrites) in writes)
                {
                    foreach (var w in blkWrites)
                    {
                        var site = (blkId, w.Index);
                        if (!candidates.Contains(site)) continue;
                        if ((framePointerEscaped && !isolatedPrologueSites.Contains(site))
                            || allMethodReads.Any(w.Overlaps))
                        {
                            candidates.Remove(site);
                            changed = true;
                            if (w.Dependencies is { Count: > 0 } deps)
                            {
                                allMethodReads.AddRange(deps);
                            }

                            if (w.EscapesFrame)
                            {
                                ActivateFrameEscape();
                            }
                        }
                    }
                }
            }
        }

        while (candidates.Count != 0 && demanded.TryDequeue(out var request))
        {
            var (block, before, range, exceptional) = request;
            if (writes.TryGetValue(block, out var stores))
            for (var i = stores.Count - 1; i >= 0; --i)
            {
                var write = stores[i];
                if (write.Index >= before || !write.Overlaps(range)) continue;
                if (write.Dependencies is { } reads && candidates.Remove((block, write.Index)))
                {
                    foreach (var read in reads) Demand(block, write.Index, read);
                    if (write.EscapesFrame)
                    {
                        ActivateFrameEscape();
                    }
                }

                // A handler can observe the state before any statement of the
                // throwing block. Only single-target exact normal writes kill byte demands.
                if (exceptional || !write.Exact || write.Intervals.Length != 1) continue;
                var exactBytes = write.Intervals[0];
                if (range.Start < exactBytes.Start)
                    Demand(block, write.Index, new(range.Start, exactBytes.Start));
                range = new(exactBytes.End, range.End);
                if (range.IsEmpty) break;
            }
            if (range.IsEmpty) continue;
            foreach (var parent in graph.PredecessorsOf(block))
            {
                var predecessor = graph.Blocks[parent];
                Demand(parent, predecessor.Statements.Length, range,
                    !predecessor.ExceptionSuccessors.IsDefaultOrEmpty && predecessor.ExceptionSuccessors.Contains(block));
            }
        }
        dead.UnionWith(candidates);

        void Record(int block, FrameWrite write)
        {
            if (!writes.TryGetValue(block, out var list)) writes.Add(block, list = []);
            list.Add(write);
            if (write.Dependencies is not null) candidates.Add((block, write.Index));
        }

        void Demand(int block, int before, FrameByteInterval range, bool exceptional = false)
        {
            var request = (block, before, range, exceptional);
            if (requested.Add(request)) demanded.Enqueue(request);
        }

        bool Collect(SemanticExpression root, List<FrameByteInterval> reads, out bool escapes)
        {
            escapes = false;
            var pending = new Stack<SemanticExpression>();
            pending.Push(root);
            while (pending.TryPop(out var node))
            {
                if (node is SemanticExpression.RuntimeIntrinsic
                    { Name: "load.unknown" or "load.compound", Arguments.Length: 1 or 2,
                      StructureReturn: null, Operation: null, FloatRegisters.IsDefaultOrEmpty: true } load)
                {
                    if (Form(load.Arguments[0]) is { IsFrame: true } basis)
                    {
                        var basisConstant = basis.Constant;
                        long displacement = 0;
                        if (load.Arguments.Length > 1 && !SemanticConstants.TryInt64(load.Arguments[1], out displacement))
                        {
                            escapes = true;
                            if (EvaluationEffects.AnyObservable(load.Arguments[0]))
                            {
                                pending.Push(load.Arguments[0]);
                            }

                            pending.Push(load.Arguments[1]);
                            continue;
                        }

                        var at = unchecked(basisConstant + displacement);
                        int size = FrameByteIntervals.ConservativeLoadWidth(load, pointerSize: pointerSize);
                        if ((displacement >= 0 ? at < basisConstant : at > basisConstant)
                            || size <= 0 || at > long.MaxValue - size || EvaluationEffects.AnyObservable(load.Arguments[0])) return false;
                        reads.Add(new(at, at + size));
                        continue;
                    }

                    if (load.Arguments[0] is SemanticExpression.Local multiLoadBase
                        && multiDefFrameSets.TryGetValue(multiLoadBase.Id, out var loadBaseSet))
                    {
                        long displacement = 0;
                        if (load.Arguments.Length > 1 && !SemanticConstants.TryInt64(load.Arguments[1], out displacement))
                        {
                            escapes = true;
                            pending.Push(load.Arguments[1]);
                            continue;
                        }

                        int size = FrameByteIntervals.ConservativeLoadWidth(load, pointerSize: pointerSize);
                        if (size <= 0) return false;
                        foreach (var bOff in loadBaseSet)
                        {
                            var at = unchecked(bOff + displacement);
                            if ((displacement >= 0 ? at < bOff : at > bOff) || at > long.MaxValue - size) return false;
                            reads.Add(new(at, at + size));
                        }

                        continue;
                    }
                }

                if (Form(node).Terms.ContainsKey(AddressForm.FrameAtom)
                    || (node is SemanticExpression.Local escapedMulti && multiDefFrameSets.ContainsKey(escapedMulti.Id)))
                {
                    escapes = true;
                }
                if (node is SemanticExpression.Lambda { Graph: not null })
                {
                    escapes = true;
                    continue;
                }
                foreach (var child in SemanticExpressionWalk.Children(node)) pending.Push(child);
            }
            return true;
        }
    }
    private static bool HasPotentialStackArgOrUnknownCall(SemanticMethod method)
    {
        foreach (var node in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] } native
                && FrameByteIntervals.RuntimeCallMayReadOutgoingStack(native))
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

    /// <summary>
    /// AAPCS64 被调方保存寄存器（<c>x19..x30</c> / <c>fp</c> / <c>lr</c> / <c>v8..v15</c> / <c>d8..d15</c>）的未绑定入口 live-in 值：
    /// 序言将其备份到栈帧槽仅用于尾声恢复或栈展开，绝不可能作为被调方的出参栈实参；一旦方法内无任何重叠加载且帧指针未外泄即可安全消去。
    /// </summary>
    private static bool IsCalleeSavedLiveInValue(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        var seen = new HashSet<int>();
        while (true)
        {
            if (current is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "bit_cast" } unary)
            {
                current = unary.Operand;
                continue;
            }

            if (current is SemanticExpression.Local local && seen.Add(local.Id) && definitions.TryGetValue(local.Id, out var def))
            {
                current = def;
                continue;
            }

            break;
        }

        if (current is not SemanticExpression.Unknown { Reason: var reason } || string.IsNullOrEmpty(reason))
        {
            return false;
        }

        var hash = reason.IndexOf("#0", StringComparison.Ordinal);
        if (hash <= 0)
        {
            return false;
        }

        var start = hash - 1;
        while (start > 0 && char.IsLetterOrDigit(reason[start - 1]))
        {
            start--;
        }

        var reg = reason.AsSpan(start, hash - start);
        if (reg is "fp" or "lr")
        {
            return true;
        }

        if (reg.Length >= 2 && (reg[0] is 'x' or 'w' or 'X' or 'W') && int.TryParse(reg[1..], out var gpr))
        {
            return gpr is >= 19 and <= 30;
        }

        if (reg.Length >= 2 && (reg[0] is 'v' or 'd' or 'q' or 's' or 'V' or 'D' or 'Q' or 'S') && int.TryParse(reg[1..], out var vec))
        {
            return vec is >= 8 and <= 15;
        }

        return false;
    }

    private static bool TryRawFrameStoreIntervals(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, HashSet<long>> multiDefFrameSets,
        int pointerSize,
        out ImmutableArray<FrameByteInterval> intervals,
        out int width)
    {
        intervals = default;
        width = FrameByteIntervals.ConservativeStoreWidth(store, pointerSize: pointerSize);
        if (store.Arguments.Length < 2 || width <= 0)
        {
            return false;
        }

        SemanticExpression baseArg;
        long disp = 0;
        if (store.KnownAddressStart is { } known && known >= 0 && known < store.Arguments.Length)
        {
            if (known + 1 == store.Arguments.Length)
            {
                baseArg = store.Arguments[known];
            }
            else if (known + 2 == store.Arguments.Length && SemanticConstants.TryInt64(store.Arguments[known + 1], out disp))
            {
                baseArg = store.Arguments[known];
            }
            else
            {
                return false;
            }
        }
        else if (store.Name != "store.compound"
            && store.Arguments.Length == 3
            && !SemanticConstants.TryInt64(store.Arguments[^1], out _))
        {
            return false;
        }
        else
        {
            var hasDisp = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out disp);
            baseArg = hasDisp ? store.Arguments[^2] : store.Arguments[^1];
        }

        if (EvaluationEffects.AnyObservable(baseArg))
        {
            return false;
        }

        var form = ResolveFrameOrAddressForm(baseArg, definitions, null, pointerSize);
        if (form.IsFrame)
        {
            var offset = unchecked(form.Constant + disp);
            if ((disp >= 0 ? offset < form.Constant : offset > form.Constant) || offset > long.MaxValue - width)
            {
                return false;
            }

            intervals = [new FrameByteInterval(offset, offset + width)];
            return true;
        }

        if (baseArg is SemanticExpression.Local multiLocal
            && multiDefFrameSets.TryGetValue(multiLocal.Id, out var baseSet)
            && baseSet.Count > 0)
        {
            var builder = ImmutableArray.CreateBuilder<FrameByteInterval>(baseSet.Count);
            foreach (var baseOff in baseSet)
            {
                var offset = unchecked(baseOff + disp);
                if ((disp >= 0 ? offset < baseOff : offset > baseOff) || offset > long.MaxValue - width)
                {
                    return false;
                }

                builder.Add(new FrameByteInterval(offset, offset + width));
            }

            intervals = builder.ToImmutable();
            return true;
        }

        return false;
    }
}
