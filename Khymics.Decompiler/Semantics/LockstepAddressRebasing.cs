using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 同步更新的两颗局部：<c>q</c> 是对象，<c>p</c> 是它上面的地址 <c>q + C</c>。clang 把 <c>&amp;arr-&gt;max_length</c> 这种地址单独留在
/// 一颗寄存器里跨迭代复用：交错数组初始化 <c>arr[i] = new T[k]</c>（DataTasks.DefaultValues、MenuTaskCenter.Awake）进循环前
/// <c>p = a + 24; q = a</c>，回边上重读字段 <c>p = b + 24; q = b</c>，越界检查读 <c>load(p)</c>。p 是 φ，对不上任何字段，
/// 这次读只能留成访存，赋 p 的那几处留成 <c>arr + 24L</c>。
///
/// 前向数据流：在每个使用点，若每条到达路径上 p 最后一次赋的是 <c>e + C</c>、q 最后一次赋的是同一个 <c>e</c>（先后不论；
/// 两次赋值之间 e 里的局部、形参没变，e 本身不读内存），此刻 p 就是 <c>q + C</c>，这次使用改写成它。
/// 只换地址的写法，不挪动任何读写，中间写不写内存都不影响。q 得是托管引用：对象加常量只能是它上面的地址，
/// 两个同步的整数计数器（<c>j = i + 1</c>）不在此列。
/// </summary>
internal static class LockstepAddressRebasing
{
    public static (SemanticMethod Method, int Rebased) Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var assigned = new Dictionary<int, List<SemanticExpression>>();
        var references = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                continue;
            }

            if (!assigned.TryGetValue(target.Id, out var values))
            {
                assigned[target.Id] = values = [];
            }

            values.Add(value);
            if (target.Type is TypeConstraint.ManagedReference)
            {
                references.Add(target.Id);
            }
        }

        var excluded = new HashSet<int>(DefinitionCoverage.Uncovered(method));
        excluded.UnionWith(SemanticDefinitions.ByRefArguments(method));
        foreach (var node in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is SemanticExpression.AddressOf { Target: SemanticExpression.Local addrLoc })
            {
                excluded.Add(addrLoc.Id);
            }
            else if (node is SemanticExpression.Lambda lambda && !lambda.Body.IsDefaultOrEmpty)
            {
                foreach (var loc in lambda.Body.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                {
                    excluded.Add(loc.Id);
                }
            }
        }

        var (current, rebased) = RebaseOntoParameters(method, assigned);
        foreach (var (pointer, values) in assigned.OrderBy(entry => entry.Key))
        {
            if (values.Count < 2 || excluded.Contains(pointer) || CommonDisplacement(pointer, values) is not { } displacement)
            {
                continue;
            }

            var bases = values.Select(value => TrySplit(value, out var basis, out _, out _) ? basis : value).ToArray();
            var partners = new SortedSet<int>(bases
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .Where(id => id != pointer && references.Contains(id) && !excluded.Contains(id)));
            foreach (var (other, otherValues) in assigned)
            {
                if (other != pointer && references.Contains(other) && !excluded.Contains(other) && otherValues.Any(value => bases.Any(basis => SameValue(basis, value))))
                {
                    partners.Add(other);
                }
            }

            var best = (Partner: -1, Uses: new List<(int Block, int Index)>());
            foreach (var partner in partners)
            {
                var uses = RelatedUses(current, pointer, partner, displacement);
                if (uses.Count > best.Uses.Count)
                {
                    best = (partner, uses);
                }
            }

            if (best.Uses.Count == 0)
            {
                continue;
            }

            var template = values.FirstOrDefault(value => value.Type is TypeConstraint.ManagedReference) ?? values[0];
            TrySplit(template, out _, out _, out var rebuild);
            var partnerLocal = FindLocal(current, best.Partner);
            current = Rewrite(current, pointer, () => rebuild(partnerLocal), best.Uses);
            rebased += best.Uses.Count;
        }

        return (current, rebased);
    }

    /// <summary>
    /// 公共常量偏移提取：一个多赋值地址局部 <c>p</c> 在每条赋值处都是 <c>basis_i + C</c>（允许经单赋值别名局部转发，
    /// 只要基址局部在别名定义到转发赋值之间未被重写），且 <c>p</c> 在整个方法中的所有读仅作为 <c>load.*</c> / <c>store.*</c>
    /// 的直接基址操作数时，按代数恒等式 <c>load(basis_i + C, d) == load(basis_i, d + C)</c> 把公共位移 <c>C</c> 从所有定义
    /// 提到所有访存点。不移动任何内存读写、不依赖中间有无调用或写内存。
    /// </summary>
    public static (SemanticMethod Method, int Factored) FactorCommonDisplacement(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var defCounts = new Dictionary<int, int>();
        var singleDefs = new Dictionary<int, (int Block, int Index, SemanticExpression Value)>();
        var defSites = new Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>>();
        var totalReads = new Dictionary<int, int>();
        var directMemUses = new Dictionary<int, int>();
        var derivedAddrUses = new Dictionary<int, int>();
        var disqualified = new HashSet<int>();

        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                SemanticExpression.Local? assignTarget = null;
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    assignTarget = target;
                    defCounts[target.Id] = defCounts.GetValueOrDefault(target.Id) + 1;
                    if (!defSites.TryGetValue(target.Id, out var list))
                    {
                        defSites[target.Id] = list = [];
                    }

                    list.Add((block.Id, index, value));
                    if (TrySplitAddress(value, out var derivedBase, out _)
                        && derivedBase is SemanticExpression.Local derivedBaseLocal
                        && derivedBaseLocal.Id != target.Id)
                    {
                        derivedAddrUses[derivedBaseLocal.Id] = derivedAddrUses.GetValueOrDefault(derivedBaseLocal.Id) + 1;
                    }
                }

                if (statement is SemanticStatement.StoreIntrinsic store
                    && StoreAddress(store) is SemanticExpression.Local storeAddr)
                {
                    directMemUses[storeAddr.Id] = directMemUses.GetValueOrDefault(storeAddr.Id) + 1;
                }

                var skippedTarget = false;
                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    if (node is SemanticExpression.Lambda lambda)
                    {
                        foreach (var cap in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                        {
                            disqualified.Add(cap.Id);
                        }
                    }

                    if (node is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown" or "load.compound" or "load.field_candidate",
                            Arguments: [SemanticExpression.Local loadAddr, ..]
                        } load
                        && (load.Arguments.Length == 1 || SemanticConstants.TryInt64(load.Arguments[1], out _)))
                    {
                        directMemUses[loadAddr.Id] = directMemUses.GetValueOrDefault(loadAddr.Id) + 1;
                    }

                    if (node is SemanticExpression.Local loc)
                    {
                        if (!skippedTarget && assignTarget is not null && ReferenceEquals(loc, assignTarget))
                        {
                            skippedTarget = true;
                            continue;
                        }

                        totalReads[loc.Id] = totalReads.GetValueOrDefault(loc.Id) + 1;
                    }
                }
            }
        }

        foreach (var (id, list) in defSites)
        {
            if (list.Count == 1)
            {
                singleDefs[id] = list[0];
            }
        }

        var uncovered = DefinitionCoverage.Uncovered(method);
        var byRefArgs = SemanticDefinitions.ByRefArguments(method);
        var excludedPointers = new HashSet<int>(uncovered);
        excludedPointers.UnionWith(byRefArgs);
        foreach (var node in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is SemanticExpression.AddressOf { Target: SemanticExpression.Local addrLoc })
            {
                excludedPointers.Add(addrLoc.Id);
            }
            else if (node is SemanticExpression.Lambda lambda && !lambda.Body.IsDefaultOrEmpty)
            {
                foreach (var loc in lambda.Body.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                {
                    excludedPointers.Add(loc.Id);
                }
            }
        }

        var cfg = SemanticCfg.Build(method);
        var plan = new Dictionary<int, (long Offset, TypeConstraint.ManagedReference? CommonType, Dictionary<(int Block, int Index), SemanticExpression> Bases)>();
        foreach (var (pointer, defs) in defSites.OrderBy(entry => entry.Key))
        {
            var memUses = directMemUses.GetValueOrDefault(pointer);
            var derivedUses = derivedAddrUses.GetValueOrDefault(pointer);
            var allowedUses = memUses + derivedUses;
            if (defs.Count < 2
                || disqualified.Contains(pointer)
                || excludedPointers.Contains(pointer)
                || allowedUses == 0
                || totalReads.GetValueOrDefault(pointer) != allowedUses)
            {
                continue;
            }

            long? commonOffset = null;
            TypeConstraint.ManagedReference? commonType = null;
            var typeConsistent = true;
            var bases = new Dictionary<(int Block, int Index), SemanticExpression>();
            var ok = true;
            foreach (var (blockId, stmtIndex, rawValue) in defs)
            {
                var candidate = rawValue;
                (int Block, int Index)? aliasFrom = null;
                if (candidate is SemanticExpression.Local alias
                    && alias.Id != pointer
                    && singleDefs.TryGetValue(alias.Id, out var aliasDef))
                {
                    candidate = aliasDef.Value;
                    aliasFrom = (aliasDef.Block, aliasDef.Index);
                }

                if (!TrySplitAddress(candidate, out var basis, out var offset)
                    || offset == 0
                    || Mentions(basis, pointer)
                    || basis.Type is not TypeConstraint.ManagedReference { Type: not null } managedRef
                    || (commonOffset is { } prev && prev != offset))
                {
                    ok = false;
                    break;
                }

                if (commonType is null)
                {
                    commonType = managedRef;
                }
                else if (!AccessPathFacts.SameType(commonType.Type, managedRef.Type))
                {
                    typeConsistent = false;
                }

                // 若通过单赋值别名转发，基址用到的所有局部、形参及内存读在别名定义点到本赋值点之间不得被重写。
                if (aliasFrom is { } from)
                {
                    var usedLocals = SemanticExpressionWalk.All(basis)
                        .OfType<SemanticExpression.Local>()
                        .Select(l => l.Id)
                        .ToHashSet();
                    var usedParams = SemanticExpressionWalk.All(basis)
                        .OfType<SemanticExpression.Parameter>()
                        .Select(p => p.Index)
                        .ToHashSet();
                    var basisReadsMemory = SemanticExpressionWalk.All(basis).Any(node =>
                        node is SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference
                            or SemanticExpression.Call or SemanticExpression.NewObject
                            or SemanticExpression.RuntimeIntrinsic { Name: ['l', 'o', 'a', 'd', '.', ..] }
                            or SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
                            or SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef });
                    if ((usedLocals.Count > 0 || usedParams.Count > 0 || basisReadsMemory)
                        && IsAnyModifiedBetween(blocks, cfg, from, (blockId, stmtIndex), usedLocals, usedParams, basisReadsMemory))
                    {
                        ok = false;
                        break;
                    }
                }

                commonOffset = offset;
                bases[(blockId, stmtIndex)] = basis;
            }

            if (ok && commonOffset is { } displacement)
            {
                plan[pointer] = (displacement, typeConsistent ? commonType : null, bases);
            }
        }

        // 若本轮计划中某个指针的基址本身也在计划里，留给下一轮不动点处理，避免同语句同时改写两层。
        var deferred = plan
            .Where(entry => entry.Value.Bases.Values.Any(basis => basis is SemanticExpression.Local loc && plan.ContainsKey(loc.Id)))
            .Select(entry => entry.Key)
            .ToList();
        foreach (var id in deferred)
        {
            plan.Remove(id);
        }

        if (plan.Count == 0)
        {
            return (method, 0);
        }

        var factored = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var statement = statements[index];
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                    && plan.TryGetValue(target.Id, out var defPlan)
                    && defPlan.Bases.TryGetValue((block.Id, index), out var newBasis))
                {
                    var nextTarget = defPlan.CommonType is { } ct && target.Type is TypeConstraint.Unknown
                        ? target with { Type = ct }
                        : target;
                    statements[index] = assign with { Target = nextTarget, Value = newBasis };
                    changed = true;
                    factored++;
                    continue;
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local derivedTarget, Value: var derivedValue } derivedAssign
                    && TryRewriteDerivedAddress(derivedValue, plan, out var rewrittenDerived))
                {
                    statements[index] = derivedAssign with { Value = rewrittenDerived };
                    changed = true;
                    factored++;
                    continue;
                }

                if (statement is SemanticStatement.StoreIntrinsic store
                    && StoreAddress(store) is SemanticExpression.Local storeAddr
                    && plan.TryGetValue(storeAddr.Id, out var storePlan))
                {
                    var hasDisp = SemanticConstants.TryInt64(store.Arguments[^1], out var oldDisp) && store.Arguments.Length >= 3;
                    var addrAt = hasDisp ? store.Arguments.Length - 2 : store.Arguments.Length - 1;
                    var nextStoreAddr = storePlan.CommonType is { } ct && storeAddr.Type is TypeConstraint.Unknown
                        ? storeAddr with { Type = ct }
                        : storeAddr;
                    var newDisp = new SemanticExpression.Constant(
                        unchecked((hasDisp ? oldDisp : 0L) + storePlan.Offset),
                        new TypeConstraint.Integer(64, Signedness.Signed, store.Evidence),
                        store.Evidence);
                    var nextArgs = store.Arguments.SetItem(addrAt, nextStoreAddr);
                    statement = hasDisp
                        ? store with { Arguments = nextArgs.SetItem(nextArgs.Length - 1, newDisp) }
                        : store with { Arguments = nextArgs.Add(newDisp) };
                    statements[index] = statement;
                    changed = true;
                    factored++;
                }

                var updated = SemanticExpressionRewrite.Statement(statements[index], expr =>
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown" or "load.compound" or "load.field_candidate",
                            Arguments: [SemanticExpression.Local loadAddr, ..]
                        } load
                        && plan.TryGetValue(loadAddr.Id, out var loadPlan))
                    {
                        long oldDisp = 0;
                        var hasDisp = load.Arguments.Length >= 2 && SemanticConstants.TryInt64(load.Arguments[1], out oldDisp);
                        if (load.Arguments.Length == 1 || hasDisp)
                        {
                            var nextLoadAddr = loadPlan.CommonType is { } ct && loadAddr.Type is TypeConstraint.Unknown
                                ? loadAddr with { Type = ct }
                                : loadAddr;
                            var newDisp = new SemanticExpression.Constant(
                                unchecked((hasDisp ? oldDisp : 0L) + loadPlan.Offset),
                                new TypeConstraint.Integer(64, Signedness.Signed, load.Evidence),
                                load.Evidence);
                            var nextArgs = load.Arguments.SetItem(0, nextLoadAddr);
                            factored++;
                            return hasDisp
                                ? load with { Arguments = nextArgs.SetItem(1, newDisp) }
                                : load with { Arguments = nextArgs.Add(newDisp) };
                        }
                    }

                    return expr;
                });
                if (!ReferenceEquals(updated, statements[index]))
                {
                    statements[index] = updated;
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return factored == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), factored);

        static bool TryRewriteDerivedAddress(
            SemanticExpression value,
            Dictionary<int, (long Offset, TypeConstraint.ManagedReference? CommonType, Dictionary<(int Block, int Index), SemanticExpression> Bases)> activePlan,
            out SemanticExpression rewrittenValue)
        {
            rewrittenValue = value;
            if (!TrySplitAddress(value, out var basis, out var oldOffset)
                || basis is not SemanticExpression.Local baseLocal
                || !activePlan.TryGetValue(baseLocal.Id, out var basePlan))
            {
                return false;
            }

            var nextBase = basePlan.CommonType is { } ct && baseLocal.Type is TypeConstraint.Unknown
                ? baseLocal with { Type = ct }
                : baseLocal;
            var newOffset = new SemanticExpression.Constant(
                unchecked(oldOffset + basePlan.Offset),
                new TypeConstraint.Integer(64, Signedness.Signed, value.Evidence),
                value.Evidence);
            switch (value)
            {
                case SemanticExpression.Binary { Operator: "+" } binary when SemanticConstants.TryInt64(binary.Right, out _):
                    rewrittenValue = binary with { Left = nextBase, Right = newOffset };
                    return true;
                case SemanticExpression.Binary { Operator: "+" } binary when SemanticConstants.TryInt64(binary.Left, out _):
                    rewrittenValue = binary with { Left = newOffset, Right = nextBase };
                    return true;
                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var first, _] } add
                    when SemanticConstants.TryInt64(first, out _):
                    rewrittenValue = add with { Arguments = [newOffset, nextBase] };
                    return true;
                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [_, var second] } add
                    when SemanticConstants.TryInt64(second, out _):
                    rewrittenValue = add with { Arguments = [nextBase, newOffset] };
                    return true;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback,
                    Arguments: [_, var step]
                } wb when SemanticConstants.TryInt64(step, out _):
                    rewrittenValue = wb with { Arguments = [nextBase, newOffset] };
                    return true;
                default:
                    return false;
            }
        }

        static bool IsAnyModifiedBetween(
            IReadOnlyDictionary<int, SemanticBlock> blockMap,
            SemanticCfg cfg,
            (int Block, int Index) start,
            (int Block, int Index) end,
            HashSet<int> trackedLocals,
            HashSet<int> trackedParams,
            bool basisReadsMemory)
        {
            var visited = new HashSet<int>();
            var queue = new Queue<(int Block, int Start)>();
            queue.Enqueue((start.Block, start.Index + 1));
            while (queue.Count > 0)
            {
                var (bid, fromIndex) = queue.Dequeue();
                if (!blockMap.TryGetValue(bid, out var blk))
                {
                    continue;
                }

                var limit = bid == end.Block && fromIndex <= end.Index ? end.Index : blk.Statements.Length;
                for (var i = fromIndex; i < limit; i++)
                {
                    var stmt = blk.Statements[i];
                    if (basisReadsMemory && WritesMemory(stmt))
                    {
                        return true;
                    }

                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local written } && trackedLocals.Contains(written.Id))
                    {
                        return true;
                    }

                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Parameter writtenParam } && trackedParams.Contains(writtenParam.Index))
                    {
                        return true;
                    }

                    foreach (var root in SemanticExpressionWalk.Roots(stmt))
                    {
                        foreach (var byRef in SemanticFlow.ByRefLocals(root))
                        {
                            if (trackedLocals.Contains(byRef))
                            {
                                return true;
                            }
                        }

                        foreach (var node in SemanticExpressionWalk.All(root))
                        {
                            if (node is SemanticExpression.AddressOf { Target: SemanticExpression.Local addrLoc } && trackedLocals.Contains(addrLoc.Id))
                            {
                                return true;
                            }

                            if (node is SemanticExpression.AddressOf { Target: SemanticExpression.Parameter addrParam } && trackedParams.Contains(addrParam.Index))
                            {
                                return true;
                            }

                            if (node is SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } call)
                            {
                                for (var a = 0; a < call.Arguments.Length && a < call.ParameterTypes.Length; a++)
                                {
                                    if (call.ParameterTypes[a] is TypeConstraint.ManagedByRef
                                        && call.Arguments[a] is SemanticExpression.Parameter refParam
                                        && trackedParams.Contains(refParam.Index))
                                    {
                                        return true;
                                    }
                                }
                            }

                            if (node is SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: false } created)
                            {
                                for (var a = 0; a < created.Arguments.Length && a < created.ParameterTypes.Length; a++)
                                {
                                    if (created.ParameterTypes[a] is TypeConstraint.ManagedByRef
                                        && created.Arguments[a] is SemanticExpression.Parameter refParam
                                        && trackedParams.Contains(refParam.Index))
                                    {
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }

                if (bid == end.Block && fromIndex <= end.Index)
                {
                    continue;
                }

                foreach (var succ in cfg.SuccessorsOf(bid, includeExceptions: true))
                {
                    if (visited.Add(succ))
                    {
                        queue.Enqueue((succ, 0));
                    }
                }
            }

            return false;
        }
    }

    /// <summary>
    /// 地址局部的每次赋值都是同一个不可变基址（未再赋值的形参，或全方法只赋一次、在基址到指针使用之间不会重写的局部）加同一个常量：
    /// <c>add x8, x19, #16</c> 在一条路上算一次，另一条路上是带回写的访存留下的基址（<c>str w9, [x8, #16]!</c> 之后的 x8），
    /// 汇合后 <c>ldr/str [x8]</c>——迭代器里 <c>&amp;this-&gt;&lt;&gt;1__state</c>、闭包显示类上 <c>str [display, #16]!</c> 之后的
    /// 字段读都留在寄存器里跨块复用。这颗局部处处就是 <c>root + C</c>，不需要另一颗同步的对象局部作证：经它读写内存的地方直接写成
    /// <c>root + C</c>，字段折叠才落得到字段上。赋的是别的局部时按那一处的到达定义看。
    /// </summary>
    private static (SemanticMethod Method, int Rebased) RebaseOntoParameters(
        SemanticMethod method,
        IReadOnlyDictionary<int, List<SemanticExpression>> assigned)
    {
        var candidates = assigned.Where(entry => entry.Value.Count >= 2).Select(entry => entry.Key).ToHashSet();
        if (candidates.Count == 0)
        {
            return (method, 0);
        }

        var definitions = SemanticDefinitions.Collect(method);
        var assignedParameters = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Select(assign => assign.Target)
            .OfType<SemanticExpression.Parameter>()
            .Select(parameter => parameter.Index)
            .ToHashSet();
        foreach (var node in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is SemanticExpression.AddressOf { Target: SemanticExpression.Parameter addrParam })
            {
                assignedParameters.Add(addrParam.Index);
            }
            else if (node is SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } call)
            {
                for (var a = 0; a < call.Arguments.Length && a < call.ParameterTypes.Length; a++)
                {
                    if (call.ParameterTypes[a] is TypeConstraint.ManagedByRef
                        && call.Arguments[a] is SemanticExpression.Parameter refParam)
                    {
                        assignedParameters.Add(refParam.Index);
                    }
                }
            }
            else if (node is SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: false } created)
            {
                for (var a = 0; a < created.Arguments.Length && a < created.ParameterTypes.Length; a++)
                {
                    if (created.ParameterTypes[a] is TypeConstraint.ManagedByRef
                        && created.Arguments[a] is SemanticExpression.Parameter refParam)
                    {
                        assignedParameters.Add(refParam.Index);
                    }
                }
            }
        }
        var singleLocalSites = new Dictionary<int, (int Block, int Index)>();
        var pointerSites = new Dictionary<int, HashSet<(int Block, int Index)>>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                {
                    if (assigned.TryGetValue(target.Id, out var defs) && defs.Count == 1)
                    {
                        singleLocalSites[target.Id] = (block.Id, index);
                    }

                    if (candidates.Contains(target.Id))
                    {
                        if (!pointerSites.TryGetValue(target.Id, out var set))
                        {
                            pointerSites[target.Id] = set = [];
                        }

                        set.Add((block.Id, index));
                    }
                }
            }
        }

        var addresses = new Dictionary<int, (SemanticExpression Root, long Displacement, SemanticExpression Sample)?>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var pointer }, Value: var value }
                    || !candidates.Contains(pointer)
                    || addresses.TryGetValue(pointer, out var known) && known is null)
                {
                    continue;
                }

                var resolved = value is SemanticExpression.Local ? SemanticDefinitions.Reaching(value, method, block, index) : value;
                if (!TrySplitAddress(resolved, out var basis, out var displacement)
                    || displacement == 0)
                {
                    addresses[pointer] = null;
                    continue;
                }

                SemanticExpression? candidateRoot = null;
                if (SemanticDefinitions.Deref(basis, definitions) is SemanticExpression.Parameter parameter
                    && !assignedParameters.Contains(parameter.Index))
                {
                    candidateRoot = parameter;
                }
                else if (basis is SemanticExpression.Local localBasis
                    && localBasis.Id != pointer
                    && singleLocalSites.ContainsKey(localBasis.Id))
                {
                    candidateRoot = localBasis;
                }

                if (candidateRoot is null
                    || known is { } seen && (!SameFixedRoot(seen.Root, candidateRoot) || seen.Displacement != displacement))
                {
                    addresses[pointer] = null;
                    continue;
                }

                addresses[pointer] = (candidateRoot, displacement, resolved);
            }
        }

        var byId = method.Blocks.ToDictionary(block => block.Id);
        var current = method;
        var rebased = 0;
        foreach (var (pointer, address) in addresses.OrderBy(entry => entry.Key))
        {
            if (address is not var (root, displacement, sample))
            {
                continue;
            }

            if (root is SemanticExpression.Local rootLocal
                && (!singleLocalSites.TryGetValue(rootLocal.Id, out var rootSite)
                    || !pointerSites.TryGetValue(pointer, out var defs)
                    || RootRedefinedBetween(byId, defs, pointer, rootSite)))
            {
                continue;
            }

            var uses = new List<(int Block, int Index)>();
            foreach (var block in current.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    if (AddressesThrough(block.Statements[index], pointer))
                    {
                        uses.Add((block.Id, index));
                    }
                }
            }

            if (uses.Count == 0)
            {
                continue;
            }

            current = Rewrite(
                current,
                pointer,
                () => new SemanticExpression.RuntimeIntrinsic(
                    "ptr.add",
                    [new SemanticExpression.Constant(displacement, new TypeConstraint.Integer(64, Signedness.Unknown, sample.Evidence), sample.Evidence), root],
                    root.Type,
                    sample.Evidence),
                uses);
            rebased += uses.Count;
        }

        return (current, rebased);

        static bool SameFixedRoot(SemanticExpression left, SemanticExpression right) =>
            (left, right) switch
            {
                (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
                (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
                _ => false
            };

        // 单赋值局部作为基址时，若某条路径从 pointer 的赋值出发、未经 pointer 的下一次赋值就回到 root 的定义点，
        // 说明 root 在循环内已被刷新成新值而 pointer 还留着上一轮的地址，不能直接替换。
        static bool RootRedefinedBetween(
            IReadOnlyDictionary<int, SemanticBlock> blocks,
            HashSet<(int Block, int Index)> pointerDefs,
            int pointerId,
            (int Block, int Index) rootSite)
        {
            var visited = new HashSet<int>();
            var work = new Queue<(int Block, int Start)>();
            foreach (var (blockId, defIndex) in pointerDefs)
            {
                work.Enqueue((blockId, defIndex + 1));
            }

            while (work.Count > 0)
            {
                var (blockId, start) = work.Dequeue();
                if (!blocks.TryGetValue(blockId, out var block))
                {
                    continue;
                }

                var killed = false;
                for (var i = start; i < block.Statements.Length; i++)
                {
                    if (blockId == rootSite.Block && i == rootSite.Index)
                    {
                        return true;
                    }

                    if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id } } && id == pointerId)
                    {
                        killed = true;
                        break;
                    }
                }

                if (killed)
                {
                    continue;
                }

                foreach (var successor in SemanticReachability.Successors(block))
                {
                    if (visited.Add(successor))
                    {
                        work.Enqueue((successor, 0));
                    }
                }
            }

            return false;
        }
    }

    /// <summary>基址加常量：加法、<c>ptr.add</c>，或带回写的访存留下的基址（回写后的寄存器就是 基址 + 立即数）。</summary>
    private static bool TrySplitAddress(SemanticExpression value, out SemanticExpression basis, out long displacement)
    {
        if (TrySplit(value, out basis, out displacement, out _))
        {
            return true;
        }

        if (value is SemanticExpression.RuntimeIntrinsic
            {
                Name: WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback,
                Arguments: [var written, var step]
            }
            && SemanticConstants.TryInt64(step, out displacement))
        {
            basis = written;
            return true;
        }

        return false;
    }

    /// <summary>p 的每次赋值都是「不引用 p 的基址 + 同一个非零常量」时的那个常量。</summary>
    private static long? CommonDisplacement(int pointer, IReadOnlyList<SemanticExpression> values)
    {
        long? common = null;
        foreach (var value in values)
        {
            if (!TrySplit(value, out var basis, out var displacement, out _)
                || displacement == 0
                || Mentions(basis, pointer)
                || common is { } seen && seen != displacement)
            {
                return null;
            }

            common = displacement;
        }

        return common;
    }

    private static bool TrySplit(
        SemanticExpression value,
        out SemanticExpression basis,
        out long displacement,
        out Func<SemanticExpression, SemanticExpression> rebuild)
    {
        switch (value)
        {
            case SemanticExpression.Binary { Operator: "+" } binary when SemanticConstants.TryInt64(binary.Right, out displacement):
                basis = binary.Left;
                rebuild = replacement => binary with { Left = replacement };
                return true;
            case SemanticExpression.Binary { Operator: "+" } binary when SemanticConstants.TryInt64(binary.Left, out displacement):
                basis = binary.Right;
                rebuild = replacement => binary with { Right = replacement };
                return true;
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var first, var second] } add
                when SemanticConstants.TryInt64(first, out displacement):
                basis = second;
                rebuild = replacement => add with { Arguments = [first, replacement] };
                return true;
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var first, var second] } add
                when SemanticConstants.TryInt64(second, out displacement):
                basis = first;
                rebuild = replacement => add with { Arguments = [replacement, second] };
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback,
                Arguments: [var written, var step]
            } wb when SemanticConstants.TryInt64(step, out displacement):
                basis = written;
                rebuild = replacement => new SemanticExpression.RuntimeIntrinsic(
                    "ptr.add",
                    [step, replacement],
                    replacement.Type,
                    wb.Evidence);
                return true;
        }

        basis = value;
        displacement = 0;
        rebuild = _ => value;
        return false;
    }

    /// <summary>某一点上必然成立的事实：p 是 <c>Address + C</c>、q 是 <c>Partner</c>（都不读内存），以及 p 是否就是 <c>q + C</c>。</summary>
    private sealed record Facts(SemanticExpression? Address, SemanticExpression? Partner, bool Related)
    {
        public static readonly Facts Nothing = new(null, null, false);
    }

    /// <summary>
    /// 事实成立、语句又读 p 的位置。块级迭代到不动点（前驱取交）；落地点可能从块里任何一处进来、间接跳转的目标不在语句里，
    /// 都按「什么都不知道」并进去。到不了不动点就一处都不认。
    /// </summary>
    private static List<(int Block, int Index)> RelatedUses(SemanticMethod method, int pointer, int partner, long displacement)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var order = SemanticFlow.ReversePostOrder(method);
        var predecessors = SemanticFlow.Predecessors(method, includeExceptionEdges: false);
        var landings = method.Blocks.SelectMany(block => block.ExceptionSuccessors).ToHashSet();
        var indirect = method.Blocks
            .Where(block => block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch))
            .Select(block => block.Id)
            .ToArray();
        var exits = new Dictionary<int, Facts>();
        var converged = false;
        for (var round = 0; round < 64 && !converged; round++)
        {
            converged = true;
            foreach (var id in order)
            {
                if (Entry(id) is not { } facts)
                {
                    continue;
                }

                foreach (var statement in blocks[id].Statements)
                {
                    facts = Step(statement, facts, pointer, partner, displacement);
                }

                if (!exits.TryGetValue(id, out var old) || !SameFacts(old, facts))
                {
                    exits[id] = facts;
                    converged = false;
                }
            }
        }

        var uses = new List<(int Block, int Index)>();
        if (!converged)
        {
            return uses;
        }

        foreach (var id in order)
        {
            if (Entry(id) is not { } facts)
            {
                continue;
            }

            var statements = blocks[id].Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                if (facts.Related && AddressesThrough(statements[index], pointer))
                {
                    uses.Add((id, index));
                }

                facts = Step(statements[index], facts, pointer, partner, displacement);
            }
        }

        return uses;

        Facts? Entry(int id)
        {
            if (id == method.EntryBlockId || landings.Contains(id))
            {
                return Facts.Nothing;
            }

            Facts? merged = null;
            foreach (var predecessor in predecessors.GetValueOrDefault(id, []).Concat(indirect))
            {
                if (exits.TryGetValue(predecessor, out var facts))
                {
                    merged = merged is null ? facts : Meet(merged, facts);
                }
            }

            return merged;
        }
    }

    private static Facts Meet(Facts left, Facts right) => new(
        left.Address is { } a && right.Address is { } b && SameValue(a, b) ? a : null,
        left.Partner is { } c && right.Partner is { } d && SameValue(c, d) ? c : null,
        left.Related && right.Related);

    private static bool SameFacts(Facts left, Facts right) =>
        left.Related == right.Related
        && SameOptional(left.Address, right.Address)
        && SameOptional(left.Partner, right.Partner);

    private static bool SameOptional(SemanticExpression? left, SemanticExpression? right) =>
        left is null ? right is null : right is not null && SameValue(left, right);

    private static Facts Step(SemanticStatement statement, Facts facts, int pointer, int partner, long displacement)
    {
        // 交给调用按引用传出的局部，调用回来就不一定是原值。
        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            foreach (var id in SemanticFlow.ByRefLocals(root))
            {
                facts = Forget(facts, id, pointer, partner);
            }
        }

        // 任何可能写内存的语句（调用、写内存 intrinsic、非局部赋值）都会使依赖字段读的待配对基址失效。
        if (WritesMemory(statement))
        {
            facts = InvalidateFieldFacts(facts);
        }

        if (statement is not SemanticStatement.Assign { Target: var target, Value: var value })
        {
            return facts;
        }

        switch (target)
        {
            case SemanticExpression.Local { Id: var id } when id == pointer:
            {
                var partnerKnown = Mentions(facts.Partner, pointer) ? null : facts.Partner;
                if (!TrySplit(value, out var basis, out var offset, out _) || offset != displacement || Mentions(basis, pointer))
                {
                    return new Facts(null, partnerKnown, false);
                }

                var related = basis is SemanticExpression.Local { Id: var direct } && direct == partner
                    || partnerKnown is { } known && SameValue(known, basis);
                return new Facts(IsTrackable(basis) ? basis : null, partnerKnown, related);
            }

            case SemanticExpression.Local { Id: var id } when id == partner:
            {
                var related = facts.Address is { } pending && SameValue(pending, value);
                return new Facts(
                    Mentions(facts.Address, partner) ? null : facts.Address,
                    IsTrackable(value) && !Mentions(value, partner) ? value : null,
                    related);
            }

            case SemanticExpression.Local { Id: var id }:
                return Forget(facts, id, pointer, partner);
            case SemanticExpression.Parameter { Index: var index }:
                return facts with
                {
                    Address = MentionsParameter(facts.Address, index) ? null : facts.Address,
                    Partner = MentionsParameter(facts.Partner, index) ? null : facts.Partner
                };
            default:
                return facts;
        }
    }

    private static Facts Forget(Facts facts, int id, int pointer, int partner) => new(
        id == pointer || Mentions(facts.Address, id) ? null : facts.Address,
        id == partner || Mentions(facts.Partner, id) ? null : facts.Partner,
        facts.Related && id != pointer && id != partner);

    private static Facts InvalidateFieldFacts(Facts facts) => new(
        ReadsField(facts.Address) ? null : facts.Address,
        ReadsField(facts.Partner) ? null : facts.Partner,
        facts.Related);

    private static bool WritesMemory(SemanticStatement statement)
    {
        if (statement is SemanticStatement.StoreIntrinsic
            || statement is SemanticStatement.Assign { Target: not SemanticExpression.Local and not SemanticExpression.Parameter })
        {
            return true;
        }

        return SemanticExpressionWalk.All(statement).Any(node =>
            node is SemanticExpression.Call
                or SemanticExpression.NewObject
                or SemanticExpression.NewArray
                or SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" or "call.memcpy" or "call.memmove" or "call.memset" });
    }

    private static bool ReadsField(SemanticExpression? expression) =>
        expression is not null
        && SemanticExpressionWalk.All(expression).Any(item => item is SemanticExpression.Field);

    /// <summary>无副作用的可追踪基址：局部、形参、常量、算术及纯路径上的字段读（链表游标 `num = prev.Next + 16; prev = prev.Next`）。</summary>
    private static bool IsTrackable(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(item => item is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Constant
            or SemanticExpression.Field
            or SemanticExpression.Binary
            or SemanticExpression.Unary
            or SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" });

    private static bool SameValue(SemanticExpression left, SemanticExpression right) => (left, right) switch
    {
        (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
        (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
        (SemanticExpression.Constant a, SemanticExpression.Constant b) =>
            SemanticConstants.TryInt64(a, out var x) && SemanticConstants.TryInt64(b, out var y) && x == y,
        (SemanticExpression.Field a, SemanticExpression.Field b) =>
            a.IsStatic == b.IsStatic
            && a.Key.Equals(b.Key)
            && (a.Receiver is null ? b.Receiver is null : b.Receiver is not null && SameValue(a.Receiver, b.Receiver)),
        (SemanticExpression.Binary a, SemanticExpression.Binary b) =>
            a.Operator == b.Operator && SameValue(a.Left, b.Left) && SameValue(a.Right, b.Right),
        (SemanticExpression.Unary a, SemanticExpression.Unary b) => a.Operator == b.Operator && SameValue(a.Operand, b.Operand),
        (SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var a1, var a2] }, SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var b1, var b2] }) =>
            SameValue(a1, b1) && SameValue(a2, b2),
        _ => false
    };

    private static bool Mentions(SemanticExpression? expression, int id) =>
        expression is not null
        && SemanticExpressionWalk.All(expression).Any(item => item is SemanticExpression.Local local && local.Id == id);

    private static bool MentionsParameter(SemanticExpression? expression, int index) =>
        expression is not null
        && SemanticExpressionWalk.All(expression).Any(item => item is SemanticExpression.Parameter parameter && parameter.Index == index);

    /// <summary>
    /// 语句经 p 读写内存：p 直接是某次读（<c>load.*</c>）的地址操作数，或写的地址操作数。p 在地址算式里（<c>p + i * 72</c>，元素区数据指针加下标）
    /// 不改：那种形状原来就由数组寻址按「各次定义同一组加法」认得出，换成 q + C 反而认不出。
    /// </summary>
    private static bool AddressesThrough(SemanticStatement statement, int pointer) =>
        StoreAddress(statement) is SemanticExpression.Local { Id: var stored } && stored == pointer
        || SemanticExpressionWalk.All(statement).Any(item => item is SemanticExpression.RuntimeIntrinsic { Name: ['l', 'o', 'a', 'd', '.', ..], Arguments: [SemanticExpression.Local { Id: var loaded }, ..] }
            && loaded == pointer);

    /// <summary>写的地址操作数：有位移常数时是倒数第二个实参，否则是最后一个。</summary>
    private static SemanticExpression? StoreAddress(SemanticStatement statement) =>
        statement is SemanticStatement.StoreIntrinsic { Arguments.Length: >= 2 } store
            ? SemanticConstants.TryInt64(store.Arguments[^1], out _) && store.Arguments.Length >= 3 ? store.Arguments[^2] : store.Arguments[^1]
            : null;

    /// <summary>partner 在方法里的一处出现（类型、名字照它）：赋值目标里的那颗优先。</summary>
    private static SemanticExpression FindLocal(SemanticMethod method, int id) =>
        method.Blocks
            .SelectMany(block => block.Statements)
            .Select(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target } local } && target == id ? local : null)
            .FirstOrDefault(local => local is { Type: TypeConstraint.ManagedReference })
        ?? method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .First(local => local.Id == id);

    private static SemanticMethod Rewrite(
        SemanticMethod method,
        int pointer,
        Func<SemanticExpression> address,
        IReadOnlyCollection<(int Block, int Index)> uses)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var group in uses.GroupBy(use => use.Block))
        {
            var block = method.Blocks.First(candidate => candidate.Id == group.Key);
            var statements = block.Statements.ToBuilder();
            foreach (var (_, index) in group)
            {
                var statement = statements[index];
                if (statement is SemanticStatement.StoreIntrinsic store && StoreAddress(store) is SemanticExpression.Local { Id: var stored } && stored == pointer)
                {
                    var at = SemanticConstants.TryInt64(store.Arguments[^1], out _) && store.Arguments.Length >= 3 ? store.Arguments.Length - 2 : store.Arguments.Length - 1;
                    statement = store with { Arguments = store.Arguments.SetItem(at, address()) };
                }

                statements[index] = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                    ? assign with { Value = SemanticExpressionRewrite.Expression(assign.Value, Replace) }
                    : SemanticExpressionRewrite.Statement(statement, Replace);
            }

            rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
        }

        return SemanticReachability.KeepReachable(method, rewritten);

        // 只换读的地址操作数；每处各造一颗新的地址式子：后面按引用替换的趟不会把几处当成同一个节点。
        SemanticExpression Replace(SemanticExpression node) =>
            node is SemanticExpression.RuntimeIntrinsic { Name: ['l', 'o', 'a', 'd', '.', ..], Arguments: [SemanticExpression.Local { Id: var loaded }, ..] } load
                && loaded == pointer
                ? load with { Arguments = load.Arguments.SetItem(0, address()) }
                : node;
    }
}
