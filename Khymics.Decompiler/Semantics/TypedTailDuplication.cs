using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// clang 把几条臂上相同的尾巴合成一份（<c>a = F&lt;A&gt;(); if (a == null) return; s = a.Name;</c> 与 <c>b = F&lt;B&gt;(); if (b == null) return; s = b.Name;</c>，
/// A、B 不相关，只是 Name 恰好在同一个位移上）：汇合块里读的是 φ(a, b)。φ 没有一个类型说得清这次读，<c>load(φ, 位移)</c> 落不到字段上。
///
/// 反过来做：各臂调用返回的类型不同、读到的字段不是同一个字段时，把用到 φ 的那一小段（汇合块往下沿唯一前驱的直线段）抄回每条臂，φ 换成这条臂自己的局部。
/// 抄的是整块，每条路径上语句的先后不变，不需要别的条件；φ 在这一段以外还被读就不动。
/// </summary>
public static class TypedTailDuplication
{
    private const int MaximumRegionBlocks = 4;

    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return method;
        }

        var current = method;
        for (var round = 0; round < 24; round++)
        {
            var next = SplitOne(current, lookup);
            if (next is null)
            {
                return current;
            }

            current = next;
        }

        return current;
    }

    private static SemanticMethod? SplitOne(SemanticMethod method, IInstanceFieldLookup lookup)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = SemanticFlow.Predecessors(method);
        var indirectTargets = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is SemanticStatement.IndirectBranch)
            {
                foreach (var target in SemanticReachability.StatementSuccessors(block))
                {
                    indirectTargets.Add(target);
                }
            }
        }

        var fieldLocals = FieldReadLocals(method).ToList();
        if (fieldLocals.Count == 0)
        {
            return null;
        }

        var wanted = new HashSet<int>(fieldLocals.Select(local => local.Id));
        var readersByLocal = new Dictionary<int, HashSet<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                var nodes = statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
                    ? SemanticExpressionWalk.All(value)
                    : SemanticExpressionWalk.All(statement);
                foreach (var node in nodes)
                {
                    if (node is SemanticExpression.Local read && wanted.Contains(read.Id))
                    {
                        if (!readersByLocal.TryGetValue(read.Id, out var set))
                        {
                            readersByLocal[read.Id] = set = [];
                        }

                        set.Add(block.Id);
                    }
                }
            }
        }

        foreach (var local in fieldLocals)
        {
            if (!readersByLocal.TryGetValue(local.Id, out var readers)
                || readers.Count == 0
                || readers.Count > MaximumRegionBlocks)
            {
                continue;
            }

            // Region(join) 从 join 出发沿唯一前驱往下最多走 MaximumRegionBlocks 块，且必须覆盖全部 readers；
            // 因此 join 只可能是任意一个 reader 沿唯一前驱上溯至多 MaximumRegionBlocks - 1 步得到的块。
            var candidateJoins = new HashSet<int>();
            var anyReader = readers.First();
            var cur = anyReader;
            for (var step = 0; step < MaximumRegionBlocks; step++)
            {
                candidateJoins.Add(cur);
                if (!predecessors.TryGetValue(cur, out var preds) || preds.Count != 1 || preds[0] == cur)
                {
                    break;
                }

                cur = preds[0];
            }

            foreach (var joinId in candidateJoins)
            {
                if (!blocks.TryGetValue(joinId, out var join)
                    || indirectTargets.Contains(joinId)
                    || !predecessors.TryGetValue(join.Id, out var arms)
                    || arms.Count < 2
                    || arms.Distinct().Count() != arms.Count
                    || Region(join, readers, blocks, predecessors) is not { } region
                    || region.Any(block => indirectTargets.Contains(block.Id)))
                {
                    continue;
                }

                var instances = new Dictionary<int, (int Holder, int Index, TypeKey Type, bool IsByRef)>();
                foreach (var armId in arms)
                {
                    if (!blocks.TryGetValue(armId, out var arm)
                        || arm.Statements is not [.., SemanticStatement.Branch { TargetBlock: var target }]
                        || target != join.Id
                        || Assignment(arm, local.Id, blocks, predecessors) is not { } assignment)
                    {
                        instances.Clear();
                        break;
                    }

                    instances[armId] = assignment;
                }

                if (instances.Count == 0 || !ReadsDifferentFields(region, local.Id, instances.Values.Select(item => (item.Type, item.IsByRef)), lookup))
                {
                    continue;
                }

                return Duplicate(method, blocks, region, local, instances);
            }
        }

        return null;
    }

    /// <summary>有未落地字段读/写（<c>load/store(x, 位移)</c>）的局部；指针型 <c>ManagedByRef</c> 允许 0 偏移（值类型首字段）。</summary>
    private static IEnumerable<SemanticExpression.Local> FieldReadLocals(SemanticMethod method)
    {
        var seen = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (TryOffsetFieldStore(statement, out var storeLocal, out _) && seen.Add(storeLocal.Id))
            {
                yield return storeLocal;
            }

            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (TryOffsetFieldLoad(node, out var local, out _) && seen.Add(local.Id))
                {
                    yield return local;
                }
            }
        }
    }

    private static bool TryOffsetFieldStore(
        SemanticStatement statement,
        out SemanticExpression.Local local,
        out long offset)
    {
        local = null!;
        offset = 0;
        if (statement is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
            || AsyncAwaitPlan.StoreDestinationIndex(store) is not { } dest)
        {
            return false;
        }

        if (dest + 1 == store.Arguments.Length)
        {
            return TryAddressOffset(store.Arguments[dest], out local, out offset, allowZero: true);
        }

        if (dest + 2 == store.Arguments.Length
            && store.Arguments[dest] is SemanticExpression.Local direct
            && SemanticConstants.TryInt64(store.Arguments[dest + 1], out var directOff))
        {
            local = direct;
            offset = directOff;
            return true;
        }

        return false;
    }

    private static bool TryAddressOffset(
        SemanticExpression addr,
        out SemanticExpression.Local local,
        out long offset,
        bool allowZero)
    {
        local = null!;
        offset = 0;
        if (allowZero && addr is SemanticExpression.Local direct)
        {
            local = direct;
            offset = 0;
            return true;
        }

        SemanticExpression? l = null;
        SemanticExpression? r = null;
        if (addr is SemanticExpression.Binary { Operator: "+", Left: var bl, Right: var br })
        {
            l = bl;
            r = br;
        }
        else if (addr is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var pl, var pr] })
        {
            l = pl;
            r = pr;
        }

        if (l is not null && r is not null)
        {
            if (l is SemanticExpression.Local leftLocal && SemanticConstants.TryInt64(r, out var rOff) && (allowZero || rOff != 0))
            {
                local = leftLocal;
                offset = rOff;
                return true;
            }

            if (r is SemanticExpression.Local rightLocal && SemanticConstants.TryInt64(l, out var lOff) && (allowZero || lOff != 0))
            {
                local = rightLocal;
                offset = lOff;
                return true;
            }
        }

        return false;
    }

    private static bool TryOffsetFieldLoad(
        SemanticExpression node,
        out SemanticExpression.Local local,
        out long offset)
    {
        local = null!;
        offset = 0;
        if (node is not SemanticExpression.RuntimeIntrinsic load
            || !load.Name.StartsWith("load.", StringComparison.Ordinal))
        {
            return false;
        }

        if (load.Arguments is [SemanticExpression.Local direct, var offExpr]
            && SemanticConstants.TryInt64(offExpr, out var directOff)
            && (directOff != 0 || direct.Type is TypeConstraint.ManagedByRef))
        {
            local = direct;
            offset = directOff;
            return true;
        }

        if (load.Arguments is [var addr])
        {
            return TryAddressOffset(addr, out local, out offset, allowZero: addr.Type is TypeConstraint.ManagedByRef);
        }

        return false;
    }

    private static bool Reads(SemanticStatement statement, int id) =>
        (statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
            ? SemanticExpressionWalk.All(value)
            : SemanticExpressionWalk.All(statement))
        .Any(node => node is SemanticExpression.Local local && local.Id == id);

    /// <summary>从汇合块往下、只有一个前驱的直线段，要盖住全部读。</summary>
    private static List<SemanticBlock>? Region(
        SemanticBlock join,
        HashSet<int> readers,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors)
    {
        var region = new List<SemanticBlock> { join };
        var pending = new HashSet<int>(readers);
        pending.Remove(join.Id);
        while (pending.Count > 0)
        {
            if (region.Count >= MaximumRegionBlocks)
            {
                return null;
            }

            var successors = SemanticReachability.Successors(region[^1]).Distinct()
                .Where(id => blocks.ContainsKey(id) && predecessors.TryGetValue(id, out var above) && above.Count == 1)
                .ToArray();
            // 只跟一条路：另一条（空检查失败）不读这个局部。
            var next = successors.FirstOrDefault(pending.Contains, -1);
            if (next < 0 && successors.Length == 1)
            {
                next = successors[0];
            }

            if (next < 0)
            {
                return null;
            }

            region.Add(blocks[next]);
            pending.Remove(next);
        }

        return region;
    }

    private static (int Holder, int Index, TypeKey Type, bool IsByRef)? Assignment(
        SemanticBlock arm,
        int local,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors)
    {
        var current = arm;
        for (var hop = 0; hop < 4; hop++)
        {
            for (var index = current.Statements.Length - 1; index >= 0; index--)
            {
                // 这条臂上值的类型有确定来源：调用的返回类型（含返回 ref T 的 ManagedByRef，如 StyleDataRef<T>.Write()），或字段的声明类型。
                if (current.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } && target.Id == local)
                {
                    if (value is SemanticExpression.Call or SemanticExpression.Field or SemanticExpression.Local or SemanticExpression.Parameter)
                    {
                        if (value.Type is TypeConstraint.ManagedReference { Type: { } type })
                        {
                            return (current.Id, index, type, false);
                        }

                        if (value.Type is TypeConstraint.ManagedByRef { Type: { } byRefType })
                        {
                            return (current.Id, index, byRefType, true);
                        }
                    }

                    return null;
                }
            }

            if (!predecessors.TryGetValue(current.Id, out var above)
                || above.Count != 1
                || !blocks.TryGetValue(above[0], out var upper)
                || upper.Statements is not [.., SemanticStatement.Branch { TargetBlock: var target2 }]
                || target2 != current.Id)
            {
                return null;
            }

            current = upper;
        }

        return null;
    }

    private static bool ReadsDifferentFields(
        List<SemanticBlock> region,
        int local,
        IEnumerable<(TypeKey Type, bool IsByRef)> typedArms,
        IInstanceFieldLookup lookup)
    {
        var distinct = typedArms.Distinct().ToArray();
        var distinctTypes = distinct.Select(item => item.Type).Distinct().ToArray();
        if (distinctTypes.Length < 2)
        {
            return false;
        }

        bool DiffersAt(long offset)
        {
            // 非 ManagedByRef 的类对象 0 偏移是 Il2CppClass* 对象头，不算托管字段。
            if (offset == 0 && distinct.Any(item => !item.IsByRef && lookup.IsValueType(item.Type) != true))
            {
                return false;
            }

            var fields = distinctTypes.Select(type => lookup.FindInstanceField(type, offset)).ToArray();
            if (fields.All(field => field is not null) && fields.Select(field => field!.Key).Distinct().Skip(1).Any())
            {
                return true;
            }

            // 嵌套值类型字段（如 Color.r / Length.m_Value 落在某值类型字段内部偏移上）：
            // 按覆盖该偏移的最外层字段比对（至少不同类型在该偏移处属于不同字段，或一侧有效一侧嵌套）。
            var covering = distinctTypes.Select(type => CoveringFieldKey(type, offset, lookup)).ToArray();
            return covering.All(key => key is not null) && covering.Select(key => key!.Value).Distinct().Skip(1).Any();
        }

        foreach (var statement in region.SelectMany(block => block.Statements))
        {
            if (TryOffsetFieldStore(statement, out var stored, out var storeOff)
                && stored.Id == local
                && DiffersAt(storeOff))
            {
                return true;
            }

            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (TryOffsetFieldLoad(node, out var read, out var loadOff)
                    && read.Id == local
                    && DiffersAt(loadOff))
                {
                    return true;
                }
            }
        }

        // 几条臂是元素类型不同的数组（AnimationManager.LoadLevel 的 Ingredients[] / CollectItems[]，两个 int 宽的枚举）：数组没有元数据字段，
        // 上面那条查不到；汇合后经 φ 写 / 读元素时一颗局部写不出是哪种数组的哪一格，同样按臂抄回。
        return distinctTypes.All(ManagedArrayType.IsArray)
            && region.SelectMany(block => block.Statements).Any(statement => AccessesElementThrough(statement, local));
    }

    private static FieldKey? CoveringFieldKey(TypeKey type, long offset, IInstanceFieldLookup lookup)
    {
        if (lookup.FindInstanceField(type, offset) is { } exact)
        {
            return exact.Key;
        }

        if (offset <= 0 || lookup.IsValueType(type) != true)
        {
            return null;
        }

        var fields = lookup.ValueTypeInstanceFields(type);
        ValueTypeField? best = null;
        foreach (var field in fields)
        {
            if (field.Offset <= offset && (best is null || field.Offset > best.Offset))
            {
                best = field;
            }
        }

        return best?.Key;
    }

    /// <summary>这一句经局部 <paramref name="local"/> 做的、不是读长度（位移 24）的访存：写里地址提到它，或读的地址式里有它和别的项。</summary>
    private static bool AccessesElementThrough(SemanticStatement statement, int local)
    {
        static bool Mentions(SemanticExpression expression, int id) =>
            SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Local { Id: var seen } && seen == id);

        if (statement is SemanticStatement.StoreIntrinsic store && store.Arguments.Skip(1).Any(argument => Mentions(argument, local)))
        {
            return true;
        }

        return SemanticExpressionWalk.All(statement).Any(node =>
            node is SemanticExpression.RuntimeIntrinsic { Arguments: [var address, ..] } load
            && load.Name.StartsWith("load.", StringComparison.Ordinal)
            && address is not SemanticExpression.Local
            && Mentions(address, local));
    }

    private static SemanticMethod Duplicate(
        SemanticMethod method,
        Dictionary<int, SemanticBlock> blocks,
        List<SemanticBlock> region,
        SemanticExpression.Local local,
        Dictionary<int, (int Holder, int Index, TypeKey Type, bool IsByRef)> instances)
    {
        var nextBlock = method.Blocks.Max(block => block.Id) + 1;
        var nextLocal = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(item => item.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var result = new Dictionary<int, SemanticBlock>(blocks);
        foreach (var (armId, instance) in instances)
        {
            TypeConstraint armType = instance.IsByRef
                ? new TypeConstraint.ManagedByRef(instance.Type, local.Evidence)
                : new TypeConstraint.ManagedReference(instance.Type, local.Evidence);
            var own = local with { Id = nextLocal++, Type = armType };
            var map = region.ToDictionary(block => block.Id, _ => nextBlock++);
            SemanticExpression Rename(SemanticExpression node) =>
                node is SemanticExpression.Local read && read.Id == local.Id ? own : node;
            foreach (var block in region)
            {
                var statements = block.Statements.Select(statement => Retarget(SemanticExpressionMap.Map(statement, Rename), map));
                result[map[block.Id]] = new SemanticBlock(map[block.Id], [.. statements], block.ExceptionSuccessors);
            }

            var holder = result[instance.Holder];
            var assign = (SemanticStatement.Assign)holder.Statements[instance.Index];
            result[instance.Holder] = holder with { Statements = holder.Statements.SetItem(instance.Index, assign with { Target = own }) };
            var arm = result[armId];
            result[armId] = arm with
            {
                Statements = arm.Statements.SetItem(arm.Statements.Length - 1, Retarget(arm.Statements[^1], map))
            };
        }

        return SemanticReachability.KeepReachable(
            AccessPathFolding.WithBlocks(method, result.Values.OrderBy(block => block.Id)),
            new Dictionary<int, SemanticBlock>());
    }

    private static SemanticStatement Retarget(SemanticStatement statement, IReadOnlyDictionary<int, int> map) =>
        statement switch
        {
            SemanticStatement.Branch branch => branch with { TargetBlock = map.GetValueOrDefault(branch.TargetBlock, branch.TargetBlock) },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                TrueBlock = map.GetValueOrDefault(branch.TrueBlock, branch.TrueBlock),
                FalseBlock = map.GetValueOrDefault(branch.FalseBlock, branch.FalseBlock)
            },
            _ => statement
        };
}
