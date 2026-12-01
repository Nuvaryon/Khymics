using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public static partial class FrameVariableRecovery
{
    /// <summary>帧上一次访问：起点、宽度；单值标量读写（<c>store.unknown</c> 一个值 / <c>load.unknown</c>，不宽于 8 字节）才是 Simple。</summary>
    private sealed record SpillAccess(int Block, int Index, long Offset, long Width, bool IsStore, bool Simple, SemanticExpression? Value, TypeConstraint? Type);

    /// <summary>一趟扫描收下的帧访问、取址（地址不作读写基址的出现）和「帧地址加了变量偏移」。</summary>
    private sealed class SpillScan
    {
        public List<SpillAccess> Accesses { get; } = [];

        public List<long> Addresses { get; } = [];

        public bool Dynamic { get; set; }
    }

    /// <summary>
    /// 一格溢出槽先后装过几个变量：寄存器分配给生命期不重叠的溢出共用一格栈（栈槽着色）。TS_Mesh.Combine 的 [fp-120]
    /// 先溢出 bool 形参 overwrite，判完之后又当 int 计数器用；同一起点上 Boolean / Int32 两种写，整格放弃，
    /// 读写全留成 store.unknown / load.unknown。
    /// 按到达定义分网：每次读把能到达它的写连成一张网，连通的读写是同一个变量，网与网互不相干，各给一颗局部——
    /// 写换成赋值、读换成局部。这一格从此没有访存，再走一遍帧恢复也就没有冲突。
    /// 只拆这样的格：所有访问都恰好落在起点上、是单值标量读写，没有别的访问与它重叠；地址除了作读写基址没在别处出现，
    /// 比它低的取址都知道体积、盖不到它，也没有加变量偏移的帧地址；每次读在每条路上都有写到达（不读入口带进来的值）；
    /// 每张网里有类型的写类型一致、宽度一致。
    /// </summary>
    private static (SemanticMethod Method, int Split)? SplitSpillWebs(
        SemanticMethod method,
        FrameAddressResolver resolver,
        List<Candidate> candidates,
        IInstanceFieldLookup lookup,
        JumpTableRegistry? jumpTables)
    {
        var targets = AbandonedSlots(candidates, lookup)
            .Where(item => item.Strong.All(candidate => candidate.Kind is EvidenceKind.TypedStore or EvidenceKind.TypedLoad))
            .Select(item => item.Start)
            .Where(start => candidates.All(candidate => candidate.Start != start || IsSpillKey(candidate.Type, lookup)))
            .ToHashSet();
        if (targets.Count == 0 || HasUnresolvedIndirectBranch(method, jumpTables))
        {
            return null;
        }

        var scan = new SpillScan();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                ScanSpillStatement(block.Statements[index], block.Id, index, resolver, scan);
            }
        }

        if (scan.Dynamic)
        {
            return null;
        }

        var outgoingReads = StackArgumentBinding.OutgoingReads(method);
        var nextId = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var storeLocals = new Dictionary<(int Block, int Index), (Slot Slot, long Width)>();
        var loadLocals = new Dictionary<(int Block, int Index, long Offset), SemanticExpression.Local>();
        var split = 0;
        foreach (var start in targets.OrderBy(start => start))
        {
            if (SpillWebs(method, start, scan, candidates, lookup, jumpTables, outgoingReads) is not { } webs)
            {
                continue;
            }

            foreach (var (type, key, stores, loads) in webs)
            {
                var evidence = stores[0].Value!.Evidence;
                var local = new SemanticExpression.Local(nextId++, null, type, evidence);
                var slot = new Slot(start, stores[0].Width, key ?? default, local, IsScalar: true);
                foreach (var store in stores)
                {
                    storeLocals[(store.Block, store.Index)] = (slot, store.Width);
                }

                foreach (var load in loads)
                {
                    loadLocals[(load.Block, load.Index, start)] = local;
                }

                split += stores.Count + loads.Count;
            }

            if (TraceFrame)
            {
                Console.Error.WriteLine(
                    $"[frame] {method.Method} 溢出格 @{start} 按到达定义拆成 {webs.Count} 张网：{string.Join(" | ", webs.Select(web => $"{SemanticDump.Type(web.Type)} 写{web.Stores.Count}读{web.Loads.Count}"))}");
            }
        }

        if (split == 0)
        {
            return null;
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var blockId = block.Id;
                var position = index;
                var statement = SemanticExpressionMap.Map(
                    block.Statements[index],
                    expression => expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
                        && TryLoadAccess(load, resolver, out var offset, out _)
                        && loadLocals.TryGetValue((blockId, position, offset), out var replacement)
                            ? replacement
                            : expression);
                if (storeLocals.TryGetValue((block.Id, index), out var written)
                    && statement is SemanticStatement.StoreIntrinsic store)
                {
                    statement = new SemanticStatement.Assign(
                        written.Slot.Local,
                        Rewriter.StoredIntoScalar(written.Slot, store.Arguments[0], (int)written.Width),
                        store.Evidence);
                }

                statements.Add(statement);
            }

            result.AddBlock(block with { Statements = statements.MoveToImmutable() });
        }

        result.CopyMetadataFrom(method, copyDiagnostics: true);

        return (result, split);
    }

    /// <summary>基元、引用、枚举：一格就是整颗值，可以按网各给一颗局部。</summary>
    private static bool IsSpillKey(TypeKey type, IInstanceFieldLookup lookup) =>
        IsPrimitive(type)
        || lookup.IsValueType(type) == false
        || lookup.FindInstanceFieldByName(type, "value__") is not null;

    private static TypeConstraint SpillConstraint(TypeKey key, EvidenceSet evidence, IInstanceFieldLookup lookup) =>
        IsPrimitive(key)
            ? PrimitiveConstraint(key, evidence)
            : lookup.IsValueType(key) == false
                ? new TypeConstraint.ManagedReference(key, evidence)
                : new TypeConstraint.ManagedValue(key, evidence);

    private static void ScanSpillStatement(SemanticStatement statement, int block, int index, FrameAddressResolver resolver, SpillScan scan)
    {
        switch (statement)
        {
            case SemanticStatement.StoreIntrinsic store when TryStoreAccess(store, resolver, out var offset, out var values):
            {
                var simple = store.Name == "store.unknown" && values.Length == 1;
                var width = simple
                    ? store.AccessWidth > 0 ? store.AccessWidth : StoredWidth(store, values[0])
                    : store.AccessWidth > 0 ? store.AccessWidth : values.Sum(value => StoredWidth(store, value));
                scan.Accesses.Add(new SpillAccess(block, index, offset, width, IsStore: true, simple && width <= 8, simple ? values[0] : null, null));
                foreach (var value in values)
                {
                    ScanSpillExpression(value, block, index, resolver, scan);
                }

                return;
            }
            case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }:
                // 帧地址的别名（`x8 = sp + 88`、帧基址本身 `sp#525 = sp - 208`）：经它的读写解析得出，算不上取址。
                // 解不出的局部接住了帧地址（多处赋值、汇合）：之后经它的访问这里看不见，整个方法不拆。
                if (resolver.TryOffset(value, out var aliased))
                {
                    if (!resolver.TryOffset(target, out var alias) || alias != aliased)
                    {
                        scan.Dynamic = true;
                    }

                    return;
                }

                ScanSpillExpression(value, block, index, resolver, scan);
                return;
            default:
                foreach (var root in SemanticExpressionWalk.Roots(statement))
                {
                    ScanSpillExpression(root, block, index, resolver, scan);
                }

                return;
        }
    }

    private static void ScanSpillExpression(SemanticExpression expression, int block, int index, FrameAddressResolver resolver, SpillScan scan)
    {
        if (expression is SemanticExpression.Constant)
        {
            return;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
            && TryLoadAccess(load, resolver, out var offset, out var width))
        {
            var simple = load.Name == "load.unknown" && width <= 8;
            scan.Accesses.Add(new SpillAccess(block, index, offset, width, IsStore: false, simple, null, load.Type));
            foreach (var argument in load.Arguments.Skip(1))
            {
                ScanSpillExpression(argument, block, index, resolver, scan);
            }

            return;
        }

        if (resolver.TryOffset(expression, out var address))
        {
            scan.Addresses.Add(address);
            return;
        }

        // 帧地址加了变量偏移（`sp + i * 4`）：指到哪一格说不清。
        if (expression is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } or SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.subtract" }
            && SemanticExpressionWalk.Children(expression).Any(child => child is not SemanticExpression.Constant && resolver.TryOffset(child, out _)))
        {
            scan.Dynamic = true;
            return;
        }

        foreach (var child in SemanticExpressionWalk.Children(expression))
        {
            ScanSpillExpression(child, block, index, resolver, scan);
        }
    }

    /// <summary>
    /// 一格上的网：每张网的类型（有类型的写定的；都没类型时取读的类型，再没有就按宽度给整数）、写和读。
    /// 这一格不满足拆分条件时为 null。
    /// </summary>
    private static List<(TypeConstraint Type, TypeKey? Key, List<SpillAccess> Stores, List<SpillAccess> Loads)>? SpillWebs(
        SemanticMethod method,
        long start,
        SpillScan scan,
        List<Candidate> candidates,
        IInstanceFieldLookup lookup,
        JumpTableRegistry? jumpTables,
        IReadOnlyList<(long Start, long End)> outgoingReads)
    {
        var own = scan.Accesses.Where(access => access.Offset == start).ToList();
        if (own.Count == 0 || own.Exists(access => !access.Simple))
        {
            return null;
        }

        var width = own.Max(access => access.Width);
        if (outgoingReads.Any(range => start < range.End && range.Start < start + width))
        {
            return null;
        }

        if (scan.Accesses.Exists(access => access.Offset != start && access.Offset < start + width && start < access.Offset + access.Width)
            || candidates.Exists(candidate => candidate.Start != start && candidate.Start < start + width && start < candidate.Start + candidate.Size))
        {
            return null;
        }

        // 取址：落在这一格里，或比它低而体积不明 / 盖得到它（被调方经地址写这一格，这里看不见）。
        foreach (var address in scan.Addresses)
        {
            if (address >= start + width)
            {
                continue;
            }

            if (address >= start)
            {
                return null;
            }

            var extent = candidates
                .Where(candidate => candidate.Start == address && candidate.Kind > EvidenceKind.TypedStore)
                .Select(candidate => candidate.Size)
                .DefaultIfEmpty(-1)
                .Max();
            if (extent < 0 || address + extent > start)
            {
                return null;
            }
        }

        var stores = own.Where(access => access.IsStore).OrderBy(access => access.Block).ThenBy(access => access.Index).ToList();
        var loads = own.Where(access => !access.IsStore).ToList();
        if (stores.Count == 0 || loads.Count == 0 || ReachingSpillStores(method, stores, loads, jumpTables) is not { } reaching)
        {
            return null;
        }

        var parent = Enumerable.Range(0, stores.Count).ToArray();
        int Find(int id)
        {
            while (parent[id] != id)
            {
                parent[id] = parent[parent[id]];
                id = parent[id];
            }

            return id;
        }

        foreach (var reached in reaching)
        {
            var first = reached[0];
            foreach (var other in reached.Skip(1))
            {
                parent[Find(other)] = Find(first);
            }
        }

        var webs = new List<(TypeConstraint Type, TypeKey? Key, List<SpillAccess> Stores, List<SpillAccess> Loads)>();
        var byRoot = new Dictionary<int, int>();
        for (var id = 0; id < stores.Count; id++)
        {
            var root = Find(id);
            if (!byRoot.TryGetValue(root, out var web))
            {
                web = webs.Count;
                byRoot[root] = web;
                webs.Add((null!, null, [], []));
            }

            webs[web].Stores.Add(stores[id]);
        }

        for (var load = 0; load < loads.Count; load++)
        {
            webs[byRoot[Find(reaching[load][0])]].Loads.Add(loads[load]);
        }

        if (webs.Count < 2)
        {
            return null;
        }

        for (var web = 0; web < webs.Count; web++)
        {
            var (_, _, webStores, webLoads) = webs[web];
            if (webLoads.Count == 0 || webStores.Select(store => store.Width).Distinct().Count() != 1)
            {
                return null;
            }

            var keys = new List<TypeKey>();
            foreach (var store in webStores)
            {
                if (!IsZeroPlaceholder(store.Value!)
                    && TryFrameSlotType(store.Value!.Type, out var key)
                    && !keys.Exists(existing => SameType(existing, key)))
                {
                    keys.Add(key);
                }
            }

            if (keys.Count == 0)
            {
                foreach (var load in webLoads)
                {
                    if (TryFrameSlotType(load.Type!, out var key) && !keys.Exists(existing => SameType(existing, key)))
                    {
                        keys.Add(key);
                    }
                }
            }

            if (keys.Count > 1 || keys.Exists(key => !IsSpillKey(key, lookup)))
            {
                return null;
            }

            var evidence = webStores[0].Value!.Evidence;
            webs[web] = keys is [var only]
                ? (SpillConstraint(only, evidence, lookup), only, webStores, webLoads)
                : (new TypeConstraint.Integer((int)webStores[0].Width * 8, Signedness.Unknown, evidence), null, webStores, webLoads);
        }

        return webs;
    }

    /// <summary>
    /// 每次读能到达的写（写在 <paramref name="stores"/> 里的下标）。同块里读之前有写就是最后那次；否则是块入口的到达集：
    /// 正常前驱出口的并，加上异常前驱整块里的所有写和它的入口（块里哪一句都可能抛）。入口带进来的值、
    /// 不可达的读都不拆：返回 null。
    /// </summary>
    private static List<List<int>>? ReachingSpillStores(SemanticMethod method, List<SpillAccess> stores, List<SpillAccess> loads, JumpTableRegistry? jumpTables)
    {
        const int Entry = -1;
        var inBlock = new Dictionary<int, List<int>>();
        for (var id = 0; id < stores.Count; id++)
        {
            if (!inBlock.TryGetValue(stores[id].Block, out var list))
            {
                list = [];
                inBlock[stores[id].Block] = list;
            }

            list.Add(id);
        }

        var normal = method.Blocks.ToDictionary(block => block.Id, _ => new List<int>());
        var exceptional = method.Blocks.ToDictionary(block => block.Id, _ => new List<int>());
        foreach (var block in method.Blocks)
        {
            foreach (var successor in FlowSuccessors(block, jumpTables).Distinct())
            {
                normal.GetValueOrDefault(successor)?.Add(block.Id);
            }

            foreach (var successor in block.ExceptionSuccessors.Distinct())
            {
                exceptional.GetValueOrDefault(successor)?.Add(block.Id);
            }
        }

        var entries = method.Blocks.ToDictionary(block => block.Id, _ => new HashSet<int>());
        if (!entries.TryGetValue(method.EntryBlockId, out var start))
        {
            return null;
        }

        start.Add(Entry);
        IEnumerable<int> Exit(int block) =>
            inBlock.TryGetValue(block, out var own) ? [own[^1]] : entries[block];

        var changed = true;
        for (var round = 0; changed; round++)
        {
            if (round > 4 * method.Blocks.Count + 16)
            {
                return null;
            }

            changed = false;
            foreach (var block in method.Blocks)
            {
                var into = entries[block.Id];
                var before = into.Count;
                foreach (var predecessor in normal[block.Id])
                {
                    into.UnionWith(Exit(predecessor));
                }

                foreach (var predecessor in exceptional[block.Id])
                {
                    into.UnionWith(entries[predecessor]);
                    if (inBlock.TryGetValue(predecessor, out var all))
                    {
                        into.UnionWith(all);
                    }
                }

                changed |= into.Count != before;
            }
        }

        var reaching = new List<List<int>>(loads.Count);
        foreach (var load in loads)
        {
            var earlier = inBlock.TryGetValue(load.Block, out var own)
                ? own.Where(id => stores[id].Index < load.Index).ToList()
                : [];
            var reached = earlier.Count > 0 ? [earlier[^1]] : entries[load.Block].ToList();
            if (reached.Count == 0 || reached.Contains(Entry))
            {
                return null;
            }

            reaching.Add(reached);
        }

        return reaching;
    }
}
