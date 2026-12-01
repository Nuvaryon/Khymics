using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public static partial class FrameVariableRecovery
{
    /// <summary>拆完重新恢复的轮数上限：帧到帧的搬运要等下游那段定了型才拆得开，链有多长就要多少轮。</summary>
    private const int WideCopyRounds = 8;

    /// <summary>按网搬开的层数上限：搬开之后各段定了型，宽读写才拆得开，拆开又可能露出下一层共用栈的值。</summary>
    private const int RegionRounds = 3;

    /// <summary>地址的一端：<c>Root</c> 为 null 时在本帧上（<c>Offset</c> 是帧位移），否则相对局部 / 形参 <c>Root</c>。</summary>
    private readonly record struct CopyEnd(SemanticExpression? Root, long Offset)
    {
        public bool SameRootAs(CopyEnd other) => (Root, other.Root) switch
        {
            (null, null) => true,
            ({ } left, { } right) => FrameAddresses.SameRoot(left, right),
            _ => false
        };
    }

    /// <summary>值的一处定义：读 <c>From</c> 起的若干字节；<c>Zero</c> 是常量零。<c>Base + Displacement</c> 是重新发读用的地址。</summary>
    private sealed record CopyRead(int Block, int Index, CopyEnd From, SemanticExpression? Base, long Displacement, bool Zero)
    {
        /// <summary>还没解析的调用把这个寄存器算成了实参：定义先留着，调用解析之后没人用了自然会删。</summary>
        public bool Keep { get; init; }
    }

    /// <summary>一次写里的一路：把读进来的值（每处定义都是 <see cref="CopyRead"/>）写到 <c>To</c> 起的 <c>Width</c> 字节。</summary>
    private sealed record CopyLane(
        int Block,
        int Index,
        int Lane,
        EvidenceSet Evidence,
        CopyEnd To,
        SemanticExpression Base,
        long Displacement,
        int Width,
        ImmutableArray<CopyRead> Reads)
    {
        public long End => To.Offset + Width;

        /// <summary>装着这个值的局部；值已经代进这次写时为空。</summary>
        public int? Carrier { get; init; }
    }

    /// <summary>
    /// 别的搬运已经切出来的一段帧：<c>[Start, Start + Width)</c> 里的字节都由 <c>Pieces</c> 说清了（没列的是填充）。
    /// 说的是走到语句 <c>(Block, Index)</c> 之前这段帧里的内容（那次搬运读它的地方，或它写完之后）：同一段帧先后装过两颗不同的值时
    /// （栈着色：sret 回来的 Ray 读走之后，同一格清零、就地构造成 Ray?），布局只对到达写相同的位置成立。
    /// </summary>
    private sealed record RelayedRange(long Start, long Width, List<CopyPiece> Pieces, int Block, int Index);

    /// <summary>区间按布局切出的一段：相对区间起点的位置、字节数、类型。</summary>
    private readonly record struct CopyPiece(long Offset, int Width, TypeConstraint Type);

    /// <summary>
    /// 结构体拷贝到了机器码就是几次宽读写：<c>ldr q0, [sp, #32]; str q0, [x20]</c> 搬的是 16 个字节，里面是什么字段只有两端的类型知道；
    /// 切点也不管字段边界（<c>ldur q0, [x, #97]</c>、<c>ldur x9, [x, #144]</c> 首尾相接甚至互相重叠，一起才是 55 个字节）。
    /// 宽读一旦按起点收窄成单个字段或单个帧槽，后面那些字节就丢了，再晚的趟救不回来。所以趁读写还是字节的时候整段看：
    /// 值只被读进来、只被同宽写出去的那些块，同一块里写到同根、连成一段、读写位移差一致的并成一次搬运（值有几路定义时每路各算一遍），
    /// 按有类型的那一端（值类型局部 / 对象 / 已定型的帧槽）切成字段，逐段读、逐段写。切出来是普通的字段宽读写，
    /// 后面的帧恢复和字段折叠都认识。切不开（切点落在标量字段中间、哪端都没有类型）就不动。
    /// </summary>
    public static SemanticMethod ApplyWideCopies(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        return lookup is not null ? SplitWideCopies(method, new FrameAddressResolver(method), [], lookup, arrayCursors: false) ?? method : method;
    }

    private static SemanticMethod? SplitWideCopies(
        SemanticMethod method,
        FrameAddressResolver resolver,
        List<Slot> slots,
        IInstanceFieldLookup lookup,
        bool arrayCursors = true)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var paths = new AccessPathResolver(lookup, method.Method.DeclaringType);
        var lanes = CollectCopyLanes(method, resolver, definitions, paths, lookup);
        if (lanes.Count == 0)
        {
            return null;
        }

        var accesses = new FrameAccessRanges(method, resolver);
        var next = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var splitReads = new Dictionary<(int Block, int Index), int>();
        var firstReads = new Dictionary<(int Block, int Index), List<SemanticStatement>>();
        var finished = new Dictionary<(int Block, int Index), HashSet<int>>();
        var lastStores = new Dictionary<(int Block, int Index), List<SemanticStatement>>();
        // 中间夹着别的读写、并不成一次的，就各路归各路：每路自己的读写位置没动，照样能按字段切。
        var groups = lanes
            .GroupBy(lane => lane.Block)
            .SelectMany(CopyGroups)
            .SelectMany(group => group.Count > 1 && !CopyGroupIsQuiet(method, group, accesses)
                ? group.Select(lane => new List<CopyLane> { lane })
                : [group])
            .ToList();
        var layouts = new Dictionary<List<CopyLane>, List<CopyPiece>>();
        var layoutSources = new Dictionary<List<CopyLane>, string?>();
        // 已经定型的整颗值写进帧（同一块里的成对宽读写早一步认成了 `store.compound(cc, sp, 64)`）：写完之后这段帧里装的就是那颗值，
        // 后面跨块、经汇合再成对读出、写到别处的搬运按它的类型切。只对这次写到达的位置成立（RelayedLayout 比到达写）。
        // 不登记的话，32 字节的 CreationContext 按一对 q 寄存器在帧上搬了三手，后两手的布局谁也说不清，整颗拷贝认不出来
        // （UIElements UxmlIntAttributeDescription.GetValueFromBag 的 `store.compound(cc, cc.slotInsertionPoints, …)`）。
        var relayed = TypedFrameWrites(method, resolver, definitions, paths, lookup);
        // 帧到帧的一段（暂存再搬一次）自己没有类型：拆开的那些搬运在帧上的那一头告诉它里面是什么，沿搬运链传过去。
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var group in groups.Where(group => !layouts.ContainsKey(group)))
            {
                if (CopyLayout(method, group, slots, relayed, paths, lookup, accesses, resolver, definitions, arrayCursors, out var layoutSource) is not { } layout)
                {
                    continue;
                }

                layouts[group] = layout;
                layoutSources[group] = layoutSource;
                changed = true;
                var width = group.Max(lane => lane.End) - group[0].To.Offset;
                if (group[0].To.Root is null)
                {
                    relayed.Add(new RelayedRange(group[0].To.Offset, width, layout, group[0].Block, group.Max(lane => lane.Index) + 1));
                }

                relayed.AddRange(group[0].Reads
                    .Where(read => !read.Zero && read.From.Root is null)
                    .Select(read => new RelayedRange(read.From.Offset, width, layout, read.Block, read.Index)));
            }
        }

        foreach (var group in groups)
        {
            var layout = layouts.GetValueOrDefault(group);
            if (TraceFrame)
            {
                Console.Error.WriteLine(
                    $"[wide-copy] B{group[0].Block} {(group[0].To.Root is null ? "frame" : RootName(group[0].To.Root!))}@{group[0].To.Offset} 路={string.Join(",", group.Select(lane => $"{lane.To.Offset}+{lane.Width}"))} "
                    + $"段={(layout is null ? "无" : string.Join(",", layout.Select(piece => $"{piece.Offset}+{piece.Width}")))}"
                    + (layout is null
                        ? $" 来源={string.Join(",", group[0].Reads.Select(read => read.Zero ? "0" : $"{(read.From.Root is null ? "frame" : $"{RootName(read.From.Root)}:{SemanticDump.Type(read.From.Root.Type)}")}@{read.From.Offset}"))}"
                        : $" 依据={layoutSources.GetValueOrDefault(group)}"));
            }

            if (layout is not { } pieces || IsAlreadyFieldwise(group, pieces, resolver, slots))
            {
                continue;
            }

            var evidence = group[0].Evidence;
            var values = pieces.Select(piece => new SemanticExpression.Local(next++, null, piece.Type, evidence)).ToList();
            var low = group[0];
            foreach (var arm in low.Reads.Select(read => read.Block).Distinct())
            {
                var reads = group.SelectMany(lane => lane.Reads).Where(read => read.Block == arm).ToList();
                var anchor = low.Reads.First(read => read.Block == arm);
                var position = reads.Max(read => read.Index);
                if (!firstReads.TryGetValue((arm, position), out var armReads))
                {
                    firstReads[(arm, position)] = armReads = [];
                }

                var readBase = anchor.From.Root is { } srcRoot && IsWritebackAddress(anchor.Base, definitions)
                    ? srcRoot
                    : anchor.Base;
                var readDisplacement = ReferenceEquals(readBase, anchor.From.Root)
                    ? anchor.From.Offset
                    : anchor.Displacement;
                armReads.AddRange(pieces.Select((piece, index) => (SemanticStatement)new SemanticStatement.Assign(
                    values[index],
                    anchor.Zero
                        ? AccessPathFolding.TypedZero(piece.Type, evidence)
                        : new SemanticExpression.RuntimeIntrinsic(
                            "load.unknown",
                            AddressArguments(readBase!, readDisplacement + piece.Offset, evidence),
                            piece.Type,
                            evidence) { AccessWidth = piece.Width },
                    evidence)));
            }

            foreach (var read in group.SelectMany(lane => lane.Reads))
            {
                splitReads[(read.Block, read.Index)] = splitReads.GetValueOrDefault((read.Block, read.Index)) + 1;
            }

            foreach (var lane in group)
            {
                if (!finished.TryGetValue((lane.Block, lane.Index), out var lanesDone))
                {
                    finished[(lane.Block, lane.Index)] = lanesDone = [];
                }

                lanesDone.Add(lane.Lane);
            }

            var last = group.Max(lane => lane.Index);
            if (!lastStores.TryGetValue((low.Block, last), out var stores))
            {
                lastStores[(low.Block, last)] = stores = [];
            }

            var storeBase = low.To.Root is { } dstRoot && IsWritebackAddress(low.Base, definitions)
                ? dstRoot
                : low.Base;
            var storeDisplacement = ReferenceEquals(storeBase, low.To.Root)
                ? low.To.Offset
                : low.Displacement;
            stores.AddRange(pieces.Select((piece, index) => (SemanticStatement)new SemanticStatement.StoreIntrinsic(
                "store.unknown",
                [values[index], .. AddressArguments(storeBase, storeDisplacement + piece.Offset, evidence)],
                evidence) { AccessWidth = piece.Width }));
        }

        if (finished.Count == 0)
        {
            return null;
        }

        // 读只有在它的值每次使用都拆了之后才能删。
        var usesOfRead = lanes
            .SelectMany(lane => lane.Reads)
            .GroupBy(read => (read.Block, read.Index))
            .ToDictionary(group => group.Key, group => (Count: group.Count(), Keep: group.Any(read => read.Keep)));
        var removedReads = splitReads
            .Where(pair => usesOfRead[pair.Key] is var uses && !uses.Keep && uses.Count == pair.Value)
            .Select(pair => pair.Key)
            .ToHashSet();
        if (TraceFrame)
        {
            foreach (var (blockId, index) in removedReads)
            {
                Console.Error.WriteLine($"[wide-copy] 删读 B{blockId}#{index} {SemanticDump.Statement(method.Blocks.First(block => block.Id == blockId).Statements[index])} uses={usesOfRead[(blockId, index)].Count}");
            }
        }

        // 拆完没人用的中转和留着的读当场清掉：下一轮还看得见它们的话，会以为这段帧仍被整块读走。
        return DeadLocalElimination.Apply(AccessPathFolding.WithBlocks(method, method.Blocks.Select(block =>
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (firstReads.TryGetValue((block.Id, index), out var reads))
                {
                    statements.AddRange(reads);
                }

                if (finished.TryGetValue((block.Id, index), out var lanesDone))
                {
                    if (block.Statements[index] is SemanticStatement.StoreIntrinsic split)
                    {
                        statements.AddRange(RemainingLanes(split, lanesDone));
                    }
                }
                else if (!removedReads.Contains((block.Id, index)))
                {
                    statements.Add(block.Statements[index]);
                }

                if (lastStores.TryGetValue((block.Id, index), out var stores))
                {
                    statements.AddRange(stores);
                }
            }

            return block with { Statements = statements.ToImmutable() };
        }))).Method;
    }

    private static ImmutableArray<SemanticExpression> AddressArguments(SemanticExpression address, long displacement, EvidenceSet evidence) =>
        displacement == 0
            ? [address]
            : [address, new SemanticExpression.Constant(displacement, new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence)];

    /// <summary>
    /// 帧上被一颗已定型的值类型值整颗写过的那些段：<c>store.compound(值:T, sp, 位移)</c>，写宽（有的话）盖满 T。
    /// 段里的布局就是整颗 T，从这次写之后起算。
    /// </summary>
    private static List<RelayedRange> TypedFrameWrites(
        SemanticMethod method,
        FrameAddressResolver resolver,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        AccessPathResolver paths,
        IInstanceFieldLookup lookup)
    {
        var found = new List<RelayedRange>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not SemanticStatement.StoreIntrinsic { Name: "store.compound" or "store.unknown" } store
                    || store.Arguments.Length < 2)
                {
                    continue;
                }

                var displacement = 0L;
                var hasDisplacement = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out displacement);
                var values = hasDisplacement ? store.Arguments[..^2] : store.Arguments[..^1];
                var address = hasDisplacement ? store.Arguments[^2] : store.Arguments[^1];
                if (values is not [{ Type: TypeConstraint.ManagedValue { Type: { } type } valueType }]
                    || !paths.IsValueOwner(type)
                    || lookup.UnboxedInstanceSize(type) is not { } size
                    || size <= 0
                    || store.AccessWidth > 0 && store.AccessWidth < size
                    || CopyEndOf(address, displacement, resolver, definitions) is not { Root: null } to)
                {
                    continue;
                }

                found.Add(new RelayedRange(to.Offset, size, [new CopyPiece(0, (int)size, valueType)], block.Id, index + 1));
            }
        }

        return found;
    }

    /// <summary>
    /// 到达 <paramref name="block"/> 第 <paramref name="index"/> 句的 <paramref name="local"/> 的各处赋值：同一块里前面有赋值就只有最近那一处；
    /// 否则沿语句前驱（含跳转表的 case 边）往回，每条路上取最后一处。走到入口、走到没有前驱的块（异常落地点）说不清，为 null。
    /// </summary>
    private static List<(int Block, int Index, SemanticExpression Value)>? ReachingDefinitionSites(
        SemanticMethod method,
        int block,
        int index,
        int local,
        ref Dictionary<int, List<int>>? predecessors)
    {
        var blocks = method.Blocks.ToDictionary(item => item.Id);
        if (!blocks.TryGetValue(block, out var start))
        {
            return null;
        }

        static int LastDefinition(SemanticBlock block, int before, int local)
        {
            for (var position = Math.Min(before, block.Statements.Length) - 1; position >= 0; position--)
            {
                if (block.Statements[position] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id } } && id == local)
                {
                    return position;
                }
            }

            return -1;
        }

        var found = new List<(int Block, int Index, SemanticExpression Value)>();
        if (LastDefinition(start, index, local) is >= 0 and var here)
        {
            found.Add((block, here, ((SemanticStatement.Assign)start.Statements[here]).Value));
            return found;
        }

        predecessors ??= SemanticFlow.Predecessors(method, includeExceptionEdges: false);
        var seen = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(block);
        while (pending.TryPop(out var current))
        {
            if (current == method.EntryBlockId
                || !predecessors.TryGetValue(current, out var incoming)
                || incoming.Count == 0)
            {
                return null;
            }

            foreach (var predecessor in incoming)
            {
                if (!seen.Add(predecessor) || !blocks.TryGetValue(predecessor, out var previous))
                {
                    continue;
                }

                if (LastDefinition(previous, previous.Statements.Length, local) is >= 0 and var at)
                {
                    found.Add((predecessor, at, ((SemanticStatement.Assign)previous.Statements[at]).Value));
                }
                else if (seen.Count > 4096)
                {
                    return null;
                }
                else
                {
                    pending.Push(predecessor);
                }
            }
        }

        return found;
    }

    /// <summary>一条成对写里没搬的那几路各自写一次。</summary>
    private static IEnumerable<SemanticStatement> RemainingLanes(SemanticStatement.StoreIntrinsic store, HashSet<int> done)
    {
        if (StoreLaneParts(store) is not var (values, address, displacement, width))
        {
            yield break;
        }

        for (var lane = 0; lane < values.Length; lane++)
        {
            if (!done.Contains(lane))
            {
                yield return new SemanticStatement.StoreIntrinsic(
                    "store.unknown",
                    [values[lane], .. AddressArguments(address, displacement + lane * width, store.Evidence)],
                    store.Evidence) { AccessWidth = width };
            }
        }
    }

    /// <summary>一次写拆成值、基址、位移、每路宽度。位移为 0 时降层不带偏移实参。</summary>
    private static (ImmutableArray<SemanticExpression> Values, SemanticExpression Address, long Displacement, int Width)? StoreLaneParts(
        SemanticStatement.StoreIntrinsic store)
    {
        if (store.Name is not ("store.unknown" or "store.compound") || store.AccessWidth <= 0 || store.Arguments.Length < 2)
        {
            return null;
        }

        var displacement = 0L;
        var hasDisplacement = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out displacement);
        var values = hasDisplacement ? store.Arguments[..^2] : store.Arguments[..^1];
        var address = hasDisplacement ? store.Arguments[^2] : store.Arguments[^1];
        return values.Length == 0 || store.Name == "store.unknown" && values.Length != 1 || store.AccessWidth % values.Length != 0
            ? null
            : (values, address, displacement, store.AccessWidth / values.Length);
    }

    /// <summary>值只读进来、只作为一路同宽的写用一次的那些写。</summary>
    private static List<CopyLane> CollectCopyLanes(
        SemanticMethod method,
        FrameAddressResolver resolver,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        AccessPathResolver paths,
        IInstanceFieldLookup lookup)
    {
        var mentions = new Dictionary<int, int>();
        var guessedArguments = new HashSet<int>();
        var assignments = new Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var target = (statement as SemanticStatement.Assign)?.Target as SemanticExpression.Local;
                if (target is not null)
                {
                    if (!assignments.TryGetValue(target.Id, out var list))
                    {
                        assignments[target.Id] = list = [];
                    }

                    list.Add((block.Id, index, ((SemanticStatement.Assign)statement).Value));
                }

                // 栈保护失败的那个调用把活着的寄存器都算成了实参，它整条是要拆掉的插桩（见 RemoveStackProtector）。
                var nodes = SemanticExpressionWalk.All(statement).ToList();
                if (nodes.Exists(node => node is SemanticExpression.RuntimeIntrinsic { Name: "call.__stack_chk_fail" }))
                {
                    continue;
                }

                // 同样，这一刻还没解析的调用按调用约定把向量寄存器都列成了实参，不算真的用了这个值。
                var guessed = nodes
                    .OfType<SemanticExpression.RuntimeIntrinsic>()
                    .Where(call => call.Name.StartsWith("call.", StringComparison.Ordinal))
                    .SelectMany(call => call.Arguments)
                    .OfType<SemanticExpression.Local>()
                    .Where(local => local.PreferredName is ['v', >= '0' and <= '9', ..])
                    .ToHashSet(ReferenceEqualityComparer.Instance);
                foreach (var local in nodes.OfType<SemanticExpression.Local>())
                {
                    if (guessed.Contains(local))
                    {
                        guessedArguments.Add(local.Id);
                    }
                    else if (!ReferenceEquals(local, target))
                    {
                        mentions[local.Id] = mentions.GetValueOrDefault(local.Id) + 1;
                    }
                }
            }
        }

        // 汇合处的向量寄存器（<c>v0#2408 = v0#885</c>）只是传给那样的调用，也不算用。
        var relays = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign is { Target: SemanticExpression.Local, Value: SemanticExpression.Local })
            .ToList();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var assign in relays)
            {
                var relay = (SemanticExpression.Local)assign.Target;
                var source = (SemanticExpression.Local)assign.Value;
                if (guessedArguments.Contains(relay.Id)
                    && mentions.GetValueOrDefault(relay.Id) == 0
                    && guessedArguments.Add(source.Id))
                {
                    changed = true;
                }
            }
        }

        foreach (var assign in relays)
        {
            var relay = (SemanticExpression.Local)assign.Target;
            var source = (SemanticExpression.Local)assign.Value;
            if (guessedArguments.Contains(relay.Id) && mentions.GetValueOrDefault(relay.Id) == 0)
            {
                mentions[source.Id] = mentions.GetValueOrDefault(source.Id) - 1;
            }
        }

        var found = new List<CopyLane>();
        var heads = new List<CopyLane>();
        Dictionary<int, List<int>>? predecessorsOf = null;
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                // memcpy 也是一次搬运，只是读写都在这一条里。
                if (TryMemcpyOperands(block.Statements[index], out var copyTo, out var copyFrom, out var bytes, out var copied)
                    && bytes <= 4096
                    && (block.Statements[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local result }
                        || mentions.GetValueOrDefault(result.Id) == 0)
                    && CopyEndOf(copyTo, 0, resolver, definitions) is { } copyEnd
                    && CopyEndOf(copyFrom, 0, resolver, definitions) is { } copySource)
                {
                    found.Add(new CopyLane(
                        block.Id,
                        index,
                        0,
                        copied,
                        copyEnd,
                        copyTo,
                        0,
                        (int)bytes,
                        [new CopyRead(block.Id, index, copySource, copyFrom, 0, false)]));
                    continue;
                }

                if (block.Statements[index] is not SemanticStatement.StoreIntrinsic store
                    || StoreLaneParts(store) is not var (values, address, displacement, width)
                    || CopyEndOf(address, displacement, resolver, definitions) is not { } to)
                {
                    continue;
                }

                for (var lane = 0; lane < values.Length; lane++)
                {
                    // 值可能已经代进了这次写（<c>store.compound(load.compound(sp, 24), x0, 112)</c>）。
                    List<CopyRead?> reads;
                    if (values[lane] is not SemanticExpression.Local value)
                    {
                        reads = [SemanticConstants.TryInt64(values[lane], out _)
                            ? null
                            : ParseCopyRead(block.Id, index, values[lane], width, resolver, definitions, paths, lookup, to.Root is null)];
                    }
                    else if (mentions.GetValueOrDefault(value.Id) >= 1 && assignments.TryGetValue(value.Id, out var defined))
                    {
                        var keep = guessedArguments.Contains(value.Id);
                        // 仅按到达当前存储点的定义判定该通道来源，避免后续块对同一局部的截断/覆写（如 `x27 = truncate(x27)`）污染当前拷贝。
                        var effective = defined.Count > 1
                            && ReachingDefinitionSites(method, block.Id, index, value.Id, ref predecessorsOf) is { Count: > 0 } reached
                                ? reached
                                : defined;
                        reads = [];
                        foreach (var item in effective)
                        {
                            // 槽转发把后面的读换成了前面那次读的值（`v1#2 = v1#1`）：这路搬的还是那次读到的字节。那次读可能另有用处，先留着。
                            // 转手可以不止一次（读回的值先留底、寄存器换位再写出去：`v1#3 = t; t = v0#1; v0#1 = 读`），每一手都只赋值一次就一直追到那次读。
                            var (read, relayed) = (item, false);
                            for (var hops = 0;
                                 hops < 8
                                 && read.Value is SemanticExpression.Local { Id: var relay }
                                 && assignments.TryGetValue(relay, out var relayedFrom)
                                 && relayedFrom is [var single];
                                 hops++)
                            {
                                (read, relayed) = (single, true);
                            }

                            // 转手的源头是汇合变量（B11、B18 两处各把一对 q 寄存器读满，`v0#646 = v0#630` 再写出去）：源头的每处定义各是一路读，
                            // 与直接写出那个汇合变量的那一手一样算（分段读就落在原来那几处读的位置上，读到的是同样的字节）。
                            // 「汇合」按到达这次转手的定义算，不按局部有几处赋值：同一块里先清零再构造（`t = default; t = new Nullable(c)`）
                            // 到达的只有后一处；到达的各处有一处不是读（构造、常数）就不是这种搬运，照原样把源头局部当一次读
                            // （按赋值处数算时 Weapon.Update 的 20 字节 Nullable<Color> 拷贝丢了前 16 字节那一路，尾段 4 字节成了 `t.value.a = t.value.a`）。
                            if (read.Value is SemanticExpression.Local { Id: var merged }
                                && assignments.TryGetValue(merged, out var mergedFrom)
                                && mergedFrom.Count > 1
                                && ReachingDefinitionSites(method, read.Block, read.Index, merged, ref predecessorsOf) is { Count: > 1 } reaching
                                && reaching
                                    .Select(origin => ParseCopyRead(origin.Block, origin.Index, origin.Value, width, resolver, definitions, paths, lookup, to.Root is null))
                                    .ToList() is var mergedReads
                                && mergedReads.All(mergedRead => mergedRead is not null))
                            {
                                reads.AddRange(mergedReads.Select(mergedRead => (CopyRead?)(mergedRead! with { Keep = true })));
                                continue;
                            }

                            var parsed = ParseCopyRead(read.Block, read.Index, read.Value, width, resolver, definitions, paths, lookup, to.Root is null);
                            if (parsed is null && effective.Count == 1 && WholeValueHead(item.Block, item.Index, item.Value, width, paths, lookup) is { } head)
                            {
                                // 先记下，等这一块的各路收齐了再看有没有接着它的那一截（见 HasContinuation）。
                                heads.Add(new CopyLane(
                                    block.Id,
                                    index,
                                    lane,
                                    store.Evidence,
                                    to with { Offset = to.Offset + lane * width },
                                    address,
                                    displacement + lane * width,
                                    width,
                                    [head with { Keep = keep }])
                                {
                                    Carrier = value.Id
                                });
                            }

                            reads.Add(parsed is null ? null : parsed with { Keep = keep || relayed });
                        }
                    }
                    else
                    {
                        continue;
                    }

                    if (reads.All(read => read is not null) && reads.Any(read => read is { Zero: false }))
                    {
                        found.Add(new CopyLane(
                            block.Id,
                            index,
                            lane,
                            store.Evidence,
                            to with { Offset = to.Offset + lane * width },
                            address,
                            displacement + lane * width,
                            width,
                            [.. reads.Select(read => read!)])
                        {
                            Carrier = (values[lane] as SemanticExpression.Local)?.Id
                        });
                    }
                }
            }
        }

        found.AddRange(heads.Where(head => HasContinuation(head, found)));

        // 一个值可以写到几处（`ldr q0, [x]; str q0, [a]; str q0, [b]`）。还有别的用处时读留着，这几次写照样逐字段发：
        // 分段读就在原来读的那一点，读到的是同样的字节。
        var lanesOfCarrier = found
            .Where(lane => lane.Carrier is not null)
            .GroupBy(lane => lane.Carrier!.Value)
            .ToDictionary(group => group.Key, group => group.Count());
        return [.. found.Select(lane => lane.Carrier is { } carrier && mentions.GetValueOrDefault(carrier) != lanesOfCarrier[carrier]
            ? lane with { Reads = [.. lane.Reads.Select(read => read with { Keep = true })] }
            : lane)];
    }

    /// <summary>
    /// 寄存器局部的定义就是一颗已定型的值类型局部 / 形参本身，写出去的又比它窄：栈上构造的 20 字节的值被 <c>ldr q0</c> 读走开头 16 个字节，
    /// <see cref="StackValueTypeCtorFolding"/> 把这次读写成了那颗局部（读得比它窄、又不是它的哪一个字段时没有别的写法）。
    /// 这一路搬的是它从头起的 <paramref name="width"/> 个字节，和 <c>load.*(局部, 0)</c> 是一回事；只是候选，要有接着它的那一截才算数。
    /// </summary>
    private static CopyRead? WholeValueHead(
        int block,
        int index,
        SemanticExpression value,
        int width,
        AccessPathResolver paths,
        IInstanceFieldLookup lookup) =>
        value is SemanticExpression.Local or SemanticExpression.Parameter
        && value.Type is TypeConstraint.ManagedValue { Type: { } held }
        && paths.IsValueOwner(held)
        && lookup.UnboxedInstanceSize(held) is { } size
        && size > width
            ? new CopyRead(block, index, new CopyEnd(value, 0), value, 0, false)
            : null;

    /// <summary>
    /// 同一块里另有一路，读的是同一颗局部上紧接着这一截的字节、写到目的端紧接着的位置（<c>ldr w8, [局部, #16]; str w8, [目的, #16]</c>）：
    /// 两路合起来才是一次分段搬运，头一截确实是那颗局部开头的字节。没有这样的下一截就不认——寄存器局部也可能被定成值类型
    /// （<c>v0 = this.awaiter</c> 的 q0），它后面的写各有各的来路，当成对那颗局部的读只会把本来整颗搬的几段帧拷贝切碎。
    /// </summary>
    private static bool HasContinuation(CopyLane head, List<CopyLane> lanes) =>
        head.Reads is [{ From: { Root: { } root } }]
        && lanes.Exists(next =>
            next.Block == head.Block
            && next.To.SameRootAs(head.To)
            && next.To.Offset == head.To.Offset + head.Width
            && next.Reads is [{ Zero: false, From: { Root: { } continued } from }]
            && FrameAddresses.SameRoot(continued, root)
            && from.Offset == head.Width);

    private static CopyEnd? CopyEndOf(
        SemanticExpression address,
        long displacement,
        FrameAddressResolver resolver,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (resolver.TryOffset(address, out var frame))
        {
            // 入口 sp 之上是调用方压的实参（两寄存器值的高半在栈上），归实参那几趟。
            return frame + displacement < 0 ? new CopyEnd(null, frame + displacement) : null;
        }

        // 前 / 后变址读写（`ldr x11, [x8, #41]!` / `strb w, [x8], #1`）留下的基址也只是加了个常数。
        var total = displacement;
        var current = address;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback,
                    Arguments: [var directInner, var directStep]
                }
                && SemanticConstants.TryInt64(directStep, out var directStepped))
            {
                total += directStepped;
                current = directInner;
                continue;
            }

            if (!FrameAddresses.TryFlatten(current, definitions, null, false, out var root, out var offset))
            {
                return null;
            }

            total += offset;
            if (root is SemanticExpression.Local local
                && definitions.TryGetValue(local.Id, out var defined)
                && defined is SemanticExpression.RuntimeIntrinsic
                {
                    Name: WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback,
                    Arguments: [var inner, var step]
                }
                && SemanticConstants.TryInt64(step, out var stepped))
            {
                total += stepped;
                current = inner;
                continue;
            }

            return root is SemanticExpression.Local or SemanticExpression.Parameter ? new CopyEnd(root, total) : null;
        }

        return null;
    }

    private static bool IsWritebackAddress(SemanticExpression? expression, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback }
        || expression is SemanticExpression.Local local
            && definitions.TryGetValue(local.Id, out var defined)
            && defined is SemanticExpression.RuntimeIntrinsic { Name: WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback };

    private static CopyRead? ParseCopyRead(
        int block,
        int index,
        SemanticExpression value,
        int width,
        FrameAddressResolver resolver,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        AccessPathResolver paths,
        IInstanceFieldLookup lookup,
        bool toFrame)
    {
        switch (value)
        {
            case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load:
            {
                var bytes = load.AccessWidth > 0 ? load.AccessWidth : load.Name == "load.compound" ? 16 : 0;
                var displacement = 0L;
                if (bytes != width
                    || load.Arguments.Length is < 1 or > 2
                    || load.Arguments.Length == 2 && !SemanticConstants.TryInt64(load.Arguments[1], out displacement)
                    || CopyEndOf(load.Arguments[0], displacement, resolver, definitions) is not { } from)
                {
                    return null;
                }

                return new CopyRead(block, index, from, load.Arguments[0], displacement, false);
            }

            case SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local token, var lane], AccessWidth: var bytes }
                when bytes == width
                && SemanticConstants.TryInt64(lane, out var part)
                && definitions.TryGetValue(token.Id, out var whole)
                && whole is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } or SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue }:
                // 成对读的来源已经定成一颗结构体局部（`ldp x20, x21` 读的是 sret 缓冲）：这一路就是它从这里起的字节。
                return new CopyRead(block, index, new CopyEnd(whole, part * bytes), whole, part * bytes, false);

            case SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local token, var lane], AccessWidth: var bytes }
                when bytes == width
                && SemanticConstants.TryInt64(lane, out var part)
                && definitions.TryGetValue(token.Id, out var whole)
                && whole is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } wide:
            {
                var displacement = 0L;
                if (wide.Arguments.Length is < 1 or > 2
                    || wide.Arguments.Length == 2 && !SemanticConstants.TryInt64(wide.Arguments[1], out displacement)
                    || CopyEndOf(wide.Arguments[0], displacement + part * bytes, resolver, definitions) is not { } from)
                {
                    return null;
                }

                return new CopyRead(block, index, from, wide.Arguments[0], displacement + part * bytes, false);
            }

            case SemanticExpression.Field field:
            {
                // 降层看得见基址类型时已经把宽读按起点收成了字段。字段比这路窄时可能是 ldr d 零扩展后的 str q，不算这一块的字节；
                // 多出来的只是字段后面的填充（ldr x 读 int + 4 字节填充）时，读到什么都一样。
                // 写到帧上、读宽记在证据里且够这一路时（`ldr q` 收成了首字段，后面的字节是下一个字段），确实读了这么多字节，帧上那段按布局切；
                // 写到字段上的那次有自己的宽拷贝（UnknownStoreFolding.TryWideFieldCopy）。
                if (FieldChainEnd(field, paths) is not var (root, offset, owner, start)
                    || FieldWidth(field.Type, lookup) is var bytes
                        && bytes < width
                        && !(bytes > 0 && paths.IsPadding(owner, start + bytes, start + width))
                        && !(toFrame && WideAccessEvidence.Read(field.Evidence) is { Width: var read } && read >= width))
                {
                    return null;
                }

                return new CopyRead(block, index, new CopyEnd(root, offset), root, offset, false);
            }

            default:
                return SemanticConstants.TryInt64(value, out var constant) && constant == 0
                    ? new CopyRead(block, index, default, null, 0, true)
                    : null;
        }
    }

    /// <summary>值类型字段链（<c>this.a.b</c>）从根算起的位移。链上经过引用类型字段就不是一段连续内存。</summary>
    private static (SemanticExpression Root, long Offset, TypeKey Owner, long Start)? FieldChainEnd(SemanticExpression.Field field, AccessPathResolver paths)
    {
        var chain = new Stack<SemanticExpression.Field>();
        SemanticExpression current = field;
        while (current is SemanticExpression.Field link)
        {
            chain.Push(link);
            current = link.Receiver!;
        }

        if (current is not (SemanticExpression.Local or SemanticExpression.Parameter)
            || LayoutOwner(current, paths) is not { } owner)
        {
            return null;
        }

        var offset = 0L;
        var start = 0L;
        foreach (var link in chain)
        {
            if (paths.OffsetOf(owner, link.Key.Name) is not { } at)
            {
                return null;
            }

            offset += at;
            start = at;
            if (!ReferenceEquals(link, field))
            {
                if (link.Type is not TypeConstraint.ManagedValue { Type: var nested } || !paths.IsValueOwner(nested))
                {
                    return null;
                }

                owner = nested;
            }
        }

        return (current, offset, owner, start);
    }

    /// <summary>根能给出布局的类型：值类型局部、byref、对象、值类型的 this。</summary>
    private static TypeKey? LayoutOwner(SemanticExpression? root, AccessPathResolver paths) =>
        root?.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } when !ManagedArrayType.IsArray(root.Type) && paths.IsValueThis(root, key) => key,
            TypeConstraint.ManagedReference { Type: { } key } when !ManagedArrayType.IsArray(root.Type) => paths.ObjectLayoutOwner(key),
            TypeConstraint.ManagedByRef { Type: { } key } when paths.IsValueOwner(key) => key,
            TypeConstraint.ManagedValue { Type: { } key } when paths.IsValueOwner(key) => key,
            _ => null
        };

    /// <summary>同一块里写到同根、位移连成一段、每路定义的读写位移差都一致的那些路。</summary>
    private static IEnumerable<List<CopyLane>> CopyGroups(IEnumerable<CopyLane> lanes)
    {
        var sorted = lanes.ToList();
        var seen = new List<CopyLane>();
        foreach (var root in sorted.GroupBy(lane => lane.To.Root is null ? "frame" : RootName(lane.To.Root)))
        {
            List<CopyLane>? current = null;
            foreach (var lane in root.OrderBy(lane => lane.To.Offset))
            {
                if (current is not null && (lane.To.Offset > current.Max(item => item.End) || !SameDeltas(current[0], lane)))
                {
                    yield return current;
                    current = null;
                }

                (current ??= []).Add(lane);
            }

            if (current is not null)
            {
                yield return current;
            }
        }
    }

    private static string RootName(SemanticExpression root) => root switch
    {
        SemanticExpression.Local local => "l" + local.Id,
        SemanticExpression.Parameter parameter => "p" + parameter.Index,
        _ => "?"
    };

    /// <summary>两路的每处定义都在同样的块里，读写位移差相同（或都是零）。</summary>
    private static bool SameDeltas(CopyLane left, CopyLane right)
    {
        if (left.Reads.Length != right.Reads.Length)
        {
            return false;
        }

        foreach (var read in left.Reads)
        {
            if (right.Reads.FirstOrDefault(other => other.Block == read.Block) is not { } matching
                || matching.Zero != read.Zero)
            {
                return false;
            }

            if (!read.Zero
                && (!read.From.SameRootAs(matching.From)
                    || read.From.Offset - left.To.Offset != matching.From.Offset - right.To.Offset))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>这段搬运按哪一端的类型切：有类型的目的、有类型的来源、已定型的帧槽。一端都切不开就不动。</summary>
    private static List<CopyPiece>? CopyLayout(
        SemanticMethod method,
        List<CopyLane> group,
        List<Slot> slots,
        List<RelayedRange> relayed,
        AccessPathResolver paths,
        IInstanceFieldLookup lookup,
        FrameAccessRanges accesses,
        FrameAddressResolver resolver,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool arrayCursors,
        out string? layoutSource)
    {
        var low = group[0];
        var width = (int)(group.Max(lane => lane.End) - low.To.Offset);
        var sources = low.Reads.Where(read => !read.Zero).ToList();
        layoutSource = "typed-to";
        if (TypedLayout(low.To, width, paths, lookup, arrayCursors) is { } written)
        {
            return written;
        }

        layoutSource = "typed-from";
        foreach (var read in sources)
        {
            if (TypedLayout(read.From, width, paths, lookup, arrayCursors) is { } readFrom)
            {
                return readFrom;
            }
        }

        // 没人说清的字节：目的端这次写之后到被盖掉之前没人读，来源端压根没人写，才能不搬。
        var last = group.Max(lane => lane.Index);
        bool DeadInDestination(long start, long end) => !accesses.LiveAfter(low.Block, last, start, end);
        bool NeverWritten(long start, long end) => !accesses.Writes.Exists(range => range.Start < end && start < range.End);

        // 重叠尾写（如 16B `stur q` 写到帧上 `[256..272)`，紧接着同块里 `str w` 覆写 `[271..275)`）：
        // 只有在同块随后、任意读/调用/逃逸之前**确切被后续写覆盖**的尾部字节才是死尾；
        // 不能用 `!accesses.LiveAfter` 判断——逃逸进 invoker args[] 的 alloca 槽在 FrameAccessRanges 里没有直接帧读，会被误裁有效载荷。
        if (low.To.Root is null && width > 1)
        {
            var liveEnd = OverwrittenTailEnd(method, low.Block, last, low.To.Offset, width, resolver, definitions);
            var liveWidth = (int)(liveEnd - low.To.Offset);
            if (liveWidth > 0 && liveWidth < width)
            {
                layoutSource = "typed-from-trimmed";
                foreach (var read in sources)
                {
                    if (TypedLayout(read.From, liveWidth, paths, lookup, arrayCursors) is { } trimmed)
                    {
                        return trimmed;
                    }
                }
            }
        }
        // 别的搬运说的布局只对「同一批写留下的内容」成立：那次搬运看到这段帧的位置，和这次搬运读它（或写完它）的位置，到达写要相同。
        Func<RelayedRange, bool> SameContentAt(int block, int index) => range =>
            accesses.WritersReaching(block, index, range.Start, range.Start + range.Width)
                .SetEquals(accesses.WritersReaching(range.Block, range.Index, range.Start, range.Start + range.Width));
        layoutSource = "relayed-to";
        if (low.To.Root is null && RelayedLayout(low.To.Offset, width, relayed, paths, DeadInDestination, SameContentAt(low.Block, last + 1)) is { } intoRelayed)
        {
            return intoRelayed;
        }

        layoutSource = "relayed-from";
        foreach (var read in sources.Where(read => read.From.Root is null))
        {
            if (RelayedLayout(read.From.Offset, width, relayed, paths, NeverWritten, SameContentAt(read.Block, read.Index)) is { } fromRelayed)
            {
                return fromRelayed;
            }
        }

        layoutSource = "slots-to";
        if (low.To.Root is null && SlotLayout(low.To.Offset, width, slots, paths, DeadInDestination) is { } intoSlots)
        {
            return intoSlots;
        }

        layoutSource = "slots-from";
        foreach (var read in sources.Where(read => read.From.Root is null))
        {
            if (SlotLayout(read.From.Offset, width, slots, paths, NeverWritten) is { } fromSlots)
            {
                return fromSlots;
            }
        }

        layoutSource = null;
        return null;
    }

    /// <summary>
    /// 在同一基本块 <paramref name="blockId"/> 中，从 <paramref name="afterIndex"/> 之后紧接着向前扫描：
    /// 只要尚未遇到任何可能观察 <c>[start, liveEnd)</c> 的读、调用或未知访存，且后续某条帧写
    /// <c>[sStart, sEnd)</c> 盖住了尾部 <c>[sStart, liveEnd)</c>（即 <c>sStart &lt; liveEnd &amp;&amp; sEnd &gt;= liveEnd</c>），
    /// 就把 <c>liveEnd</c> 缩到 <c>Math.Max(start, sStart)</c>。
    /// 典型场景：clang 展开的重叠拷贝（<c>stur q [sp, #256]</c> 写 <c>[256..272)</c>，下一句 <c>str w [sp, #271]</c> 覆写 <c>[271..275)</c>）。
    /// </summary>
    private static long OverwrittenTailEnd(
        SemanticMethod method,
        int blockId,
        int afterIndex,
        long start,
        int width,
        FrameAddressResolver resolver,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var liveEnd = start + width;
        var block = method.Blocks.FirstOrDefault(candidate => candidate.Id == blockId);
        if (block is null)
        {
            return liveEnd;
        }

        for (var index = afterIndex + 1; index < block.Statements.Length && liveEnd > start; index++)
        {
            var statement = block.Statements[index];
            var observesFrame = false;
            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                switch (expr)
                {
                    case SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray:
                        observesFrame = true;
                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: var name }
                        when name.StartsWith("call.", StringComparison.Ordinal):
                        observesFrame = true;
                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load:
                    {
                        var disp = 0L;
                        var hasDisp = load.Arguments.Length >= 2 && SemanticConstants.TryInt64(load.Arguments[1], out disp);
                        if (load.Arguments.Length == 0)
                        {
                            observesFrame = true;
                            break;
                        }

                        var loadEnd = CopyEndOf(load.Arguments[0], hasDisp ? disp : 0L, resolver, definitions);
                        if (loadEnd is null)
                        {
                            observesFrame = true;
                            break;
                        }

                        if (loadEnd.Value.Root is null)
                        {
                            var loadWidth = load.AccessWidth > 0 ? load.AccessWidth : load.Name == "load.compound" ? 16 : 16;
                            if (loadEnd.Value.Offset < liveEnd && start < loadEnd.Value.Offset + loadWidth)
                            {
                                observesFrame = true;
                            }
                        }

                        break;
                    }
                }

                if (observesFrame)
                {
                    break;
                }
            }

            if (observesFrame)
            {
                break;
            }

            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                && store.Arguments.Length >= 2)
            {
                var disp = 0L;
                var hasDisp = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out disp);
                var address = hasDisp ? store.Arguments[^2] : store.Arguments[^1];
                var storeWidth = store.AccessWidth > 0 ? store.AccessWidth : store.Name == "store.compound" ? 16 : 0;
                if (storeWidth > 0
                    && CopyEndOf(address, disp, resolver, definitions) is { Root: null, Offset: var sStart })
                {
                    var sEnd = sStart + storeWidth;
                    if (sStart < liveEnd && sEnd >= liveEnd)
                    {
                        liveEnd = Math.Max(start, sStart);
                    }
                }
            }
        }

        return liveEnd;
    }

    private static List<CopyPiece>? TypedLayout(CopyEnd end, int width, AccessPathResolver paths, IInstanceFieldLookup lookup, bool arrayCursors)
    {
        // 数组基址（或元素游标）加位移：跨单元素或多个连续元素按步长逐段铺满整个 width，
        // 绝不能只按首元素截断（如 float[] 的 8B `ldp`/`ldr d` 跨两个元素，截断成 4B 会静默丢弃下一元素）。
        // 内联 Add 的两臂要等认出来之后才好拆（早趟不看）。
        if (arrayCursors
            && end.Root is { } arrayRoot
            && ManagedArrayType.TryElement(arrayRoot.Type, out var element)
            && end.Offset >= ManagedArrayType.VectorOffset)
        {
            var elementType = ManagedArrayType.KeyOf(element);
            var isValueElem = elementType is { } et && paths.IsValueOwner(et);
            var stride = isValueElem
                ? lookup.UnboxedInstanceSize(elementType!.Value)
                : paths.SlotWidth(element);
            if (stride is > 0 and var elemStride)
            {
                var pieces = new List<CopyPiece>();
                var cursor = 0;
                var ok = true;
                while (cursor < width)
                {
                    var inElement = (end.Offset - ManagedArrayType.VectorOffset + cursor) % elemStride;
                    var slice = (int)Math.Min(elemStride - inElement, width - cursor);
                    if (inElement == 0 && slice == elemStride)
                    {
                        var pieceType = element is TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Enum
                            ? element
                            : isValueElem
                                ? new TypeConstraint.ManagedValue(elementType!.Value, arrayRoot.Evidence)
                                : element;
                        pieces.Add(new CopyPiece(cursor, elemStride, pieceType));
                        cursor += elemStride;
                        continue;
                    }

                    if (inElement == 0 && isValueElem && paths.UsedExtent(elementType!.Value) <= slice)
                    {
                        pieces.Add(new CopyPiece(cursor, elemStride, new TypeConstraint.ManagedValue(elementType!.Value, arrayRoot.Evidence)));
                        cursor += slice;
                        continue;
                    }

                    if (isValueElem
                        && paths.PiecesInSpan(elementType!.Value, inElement, slice) is { Count: > 0 } inner)
                    {
                        pieces.AddRange(inner.Select(piece => new CopyPiece(cursor + (piece.Offset - inElement), piece.Width, piece.Path[^1].Type)));
                        cursor += slice;
                        continue;
                    }

                    ok = false;
                    break;
                }

                if (ok && pieces.Count > 0)
                {
                    return pieces;
                }
            }

            return null;
        }

        if (LayoutOwner(end.Root, paths) is not { } owner)
        {
            return null;
        }

        // 含完全共享泛型占位或未闭合类型形参的值类型（如 ValueTuple<UniTask<T>, ...>）在静态元数据里只有占位布局，
        // 真实运行期字段位移与大小取决于具体类型实参，绝不能按静态位移切片。
        if (paths.IsValueOwner(owner) && !AbiTypeKeys.IsFullyBound(owner))
        {
            return null;
        }

        if (end.Offset == 0
            && paths.IsValueOwner(owner)
            && lookup.UnboxedInstanceSize(owner) is { } size
            && size > 0
            && paths.UsedExtent(owner) <= width
            && width <= size)
        {
            return [new CopyPiece(0, size, new TypeConstraint.ManagedValue(owner, end.Root!.Evidence))];
        }

        return paths.PiecesInSpan(owner, end.Offset, width)?
            .Select(piece => new CopyPiece(piece.Offset - end.Offset, piece.Width, piece.Path[^1].Type))
            .ToList();
    }

    /// <summary>
    /// 帧上一段按别的搬运已经切出来的字段切。没人说清的字节要 <paramref name="droppable"/> 说可以不搬
    /// （q 寄存器搬了 32 字节，下游只用得着中间 16 字节）。有字段被这段切开就算了。
    /// </summary>
    private static List<CopyPiece>? RelayedLayout(
        long start,
        int width,
        List<RelayedRange> relayed,
        AccessPathResolver paths,
        Func<long, long, bool> droppable,
        Func<RelayedRange, bool> sameContent)
    {
        var end = start + width;
        var overlapping = relayed.Where(range => range.Start < end && start < range.Start + range.Width && sameContent(range)).ToList();
        var known = overlapping.Select(range => (range.Start, End: range.Start + range.Width)).OrderBy(range => range.Start).ToList();
        var cursor = start;
        foreach (var (rangeStart, rangeEnd) in known.Append((end, end)))
        {
            if (rangeStart > cursor && !droppable(cursor, rangeStart))
            {
                return null;
            }

            cursor = Math.Max(cursor, rangeEnd);
        }

        var found = new List<CopyPiece>();
        foreach (var range in overlapping)
        {
            foreach (var piece in range.Pieces)
            {
                var at = range.Start + piece.Offset;
                if (at + piece.Width <= start || at >= end)
                {
                    continue;
                }

                if (at < start || at + piece.Width > end)
                {
                    // 这段只搬了一颗结构体字段的一部分：切到它里面的字段上。
                    var from = Math.Max(at, start);
                    var to = Math.Min(at + piece.Width, end);
                    if (piece.Type is not TypeConstraint.ManagedValue { Type: var owner } || !paths.IsValueOwner(owner))
                    {
                        return null;
                    }

                    // 没搬的只是尾部的填充：还是整颗。
                    if (from == at && paths.UsedExtent(owner) <= to - from)
                    {
                        if (!found.Exists(item => item.Offset == at - start))
                        {
                            found.Add(piece with { Offset = at - start });
                        }

                        continue;
                    }

                    if (paths.PiecesInSpan(owner, from - at, (int)(to - from)) is not { } inner)
                    {
                        return null;
                    }

                    foreach (var part in inner)
                    {
                        if (!found.Exists(item => item.Offset == at + part.Offset - start))
                        {
                            found.Add(new CopyPiece(at + part.Offset - start, part.Width, part.Path[^1].Type));
                        }
                    }

                    continue;
                }

                if (!found.Exists(item => item.Offset == at - start))
                {
                    found.Add(piece with { Offset = at - start });
                }
            }
        }

        found.Sort((left, right) => left.Offset.CompareTo(right.Offset));
        for (var index = 1; index < found.Count; index++)
        {
            if (found[index - 1].Offset + found[index - 1].Width > found[index].Offset)
            {
                return null;
            }
        }

        return found.Count == 0 ? null : found;
    }

    /// <summary>帧上一段按已定型的槽切。没有槽的空档要 <paramref name="droppable"/> 说可以不搬，否则切不开。</summary>
    private static List<CopyPiece>? SlotLayout(
        long start,
        int width,
        List<Slot> slots,
        AccessPathResolver paths,
        Func<long, long, bool> droppable)
    {
        var end = start + width;
        var pieces = new List<CopyPiece>();
        var cursor = start;
        var typed = false;
        foreach (var slot in slots.Where(slot => slot.Start < end && start < slot.End).OrderBy(slot => slot.Start))
        {
            if (slot.Versioned || slot.Start < cursor && cursor != start)
            {
                return null;
            }

            if (slot.Start > cursor && !droppable(cursor, slot.Start))
            {
                return null;
            }

            var from = Math.Max(start, slot.Start);
            var to = Math.Min(end, slot.End);
            // 没搬的只是尾部的填充时还是整颗。
            if (from == slot.Start && (to == slot.End || paths.IsValueOwner(slot.Type) && paths.UsedExtent(slot.Type) <= to - from))
            {
                pieces.Add(new CopyPiece(from - start, (int)(to - from), slot.Local.Type));
            }
            else if (paths.IsValueOwner(slot.Type)
                && paths.PiecesInSpan(slot.Type, from - slot.Start, (int)(to - from)) is { } inner)
            {
                pieces.AddRange(inner.Select(piece => new CopyPiece(slot.Start + piece.Offset - start, piece.Width, piece.Path[^1].Type)));
            }
            else
            {
                return null;
            }

            typed = true;
            cursor = to;
        }

        return !typed || cursor < end && !droppable(cursor, end) ? null : pieces;
    }

    /// <summary>这段本来就是逐字段的宽读写（每路正好一个字段），或帧上整颗槽到整颗槽（归 <see cref="WholeSlotCopies"/>）：不用拆。</summary>
    private static bool IsAlreadyFieldwise(List<CopyLane> group, List<CopyPiece> pieces, FrameAddressResolver resolver, List<Slot> slots)
    {
        var start = group[0].To.Offset;
        if (group.Count == pieces.Count
            && group.Zip(pieces).All(pair => pair.First.To.Offset - start == pair.Second.Offset && pair.First.Width == pair.Second.Width))
        {
            return true;
        }

        return pieces.Count == 1
            && group[0].To.Root is null
            && group[0].Reads.All(read => read.From.Root is null && !read.Zero)
            && slots.Any(slot => slot.Start == start && slot.Size == pieces[0].Width)
            && group[0].Reads.All(read => slots.Any(slot => slot.Start == read.From.Offset && slot.Size == pieces[0].Width));
    }

    /// <summary>
    /// 几块并成一次搬运时，读都挪到最后一次读那一点、写都挪到最后一次写那一点。挪动不能越过调用，
    /// 读之间夹的写不能碰前面已经读过的字节（本组的写和来源不重叠才算数），写之间不能有人读目的那一段，也不能改用作基址的局部。
    /// </summary>
    private static bool CopyGroupIsQuiet(SemanticMethod method, List<CopyLane> group, FrameAccessRanges accesses)
    {
        var block = method.Blocks.First(item => item.Id == group[0].Block);
        var low = group[0].To.Offset;
        var high = group.Max(lane => lane.End);
        var groupStores = group.Select(lane => lane.Index).ToHashSet();
        // 重新发读写用的是最低那一路的基址；各路的位移是相对根算的，根也不能变。
        var addresses = group[0].Reads.Select(read => read.Base)
            .Append(group[0].Base)
            .Concat(group.SelectMany(lane => lane.Reads.Select(read => read.From.Root).Append(lane.To.Root)))
            .Where(address => address is not null)
            .SelectMany(address => SemanticExpressionWalk.All(address!))
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        for (var index = groupStores.Min(); index <= groupStores.Max(); index++)
        {
            if (!groupStores.Contains(index)
                && (DisturbsCopy(block.Statements[index], addresses, stores: false)
                    || group[0].To.Root is null && accesses.Reads(group[0].Block, index, low, high)))
            {
                return false;
            }
        }

        foreach (var arm in group[0].Reads.Select(read => read.Block).Distinct())
        {
            var reads = group.SelectMany(lane => lane.Reads).Where(read => read.Block == arm).ToList();
            var from = reads.Min(read => read.Index);
            var to = reads.Max(read => read.Index);
            var statements = method.Blocks.First(item => item.Id == arm).Statements;
            for (var index = from; index <= to; index++)
            {
                if (reads.Exists(read => read.Index == index))
                {
                    continue;
                }

                // 本组的写：只要跟来源不重叠就不影响读到的值。
                if (arm == group[0].Block && groupStores.Contains(index))
                {
                    var overlapping = reads.Any(read => !read.Zero
                        && read.From.SameRootAs(group[0].To)
                        && read.From.Offset < high
                        && low < read.From.Offset + group[0].Width);
                    if (overlapping)
                    {
                        return false;
                    }

                    continue;
                }

                // 读都挪到最后一次读那一点：中间的写只要落在帧上、没碰它前面已经读过的字节，读到的还是那些。
                var at = index;
                var elsewhere = reads.TrueForAll(read => read.Zero || read.From.Root is null)
                    && accesses.WritesElsewhere(arm, at, group
                        .SelectMany(lane => lane.Reads.Where(read => !read.Zero && read.Block == arm && read.Index < at).Select(read => (read.From.Offset, read.From.Offset + lane.Width)))
                        .ToList());
                if (DisturbsCopy(statements[index], addresses, stores: !elsewhere))
                {
                    return false;
                }
            }
        }

        return true;
    }

    private static bool DisturbsCopy(SemanticStatement statement, HashSet<int> addresses, bool stores)
    {
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && addresses.Contains(target.Id))
        {
            return true;
        }

        if (stores && statement is SemanticStatement.StoreIntrinsic or SemanticStatement.Assign { Target: not SemanticExpression.Local })
        {
            return true;
        }

        return SemanticExpressionWalk.All(statement).Any(node => node is SemanticExpression.Call or SemanticExpression.NewObject
            or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] });
    }

    /// <summary>方法里所有落在帧上的读写区间。</summary>
    private sealed class FrameAccessRanges
    {
        private readonly Dictionary<int, SemanticBlock> _blocks;
        private readonly Dictionary<int, int[]> _successors;
        private readonly Dictionary<(int Block, int Index), List<(long Start, long End)>> _reads = [];
        private readonly Dictionary<(int Block, int Index), List<(long Start, long End)>> _writes = [];

        public List<(long Start, long End)> Writes { get; } = [];

        public FrameAccessRanges(SemanticMethod method, FrameAddressResolver resolver)
        {
            _blocks = method.Blocks.ToDictionary(block => block.Id);
            _successors = SemanticReachability.LivenessSuccessors(method.Blocks);
            foreach (var block in method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    var reads = new List<(long Start, long End)>();
                    var writes = new List<(long Start, long End)>();
                    if (statement is SemanticStatement.StoreIntrinsic store
                        && StoreLaneParts(store) is var (values, address, displacement, width)
                        && resolver.TryOffset(address, out var frame))
                    {
                        writes.Add((frame + displacement, frame + displacement + values.Length * width));
                    }

                    if (TryMemcpyOperands(statement, out var copyTo, out var copyFrom, out var copied, out _))
                    {
                        if (resolver.TryOffset(copyTo, out var written))
                        {
                            writes.Add((written, written + copied));
                        }

                        if (resolver.TryOffset(copyFrom, out var read))
                        {
                            reads.Add((read, read + copied));
                        }
                    }

                    foreach (var node in SemanticExpressionWalk.All(statement))
                    {
                        switch (node)
                        {
                            case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
                                when TryLoadAccess(load, resolver, out var offset, out var bytes):
                                reads.Add((offset, offset + bytes));
                                break;
                            // 帧地址交了出去：对方读写多少说不清，从这里往上都算碰过。
                            case SemanticExpression.Call call:
                                Escape(call.Arguments.Append(call.Receiver).Append(call.StructureReturn), reads, writes);
                                break;
                            case SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] } call
                                when !TryMemcpyOperands(statement, out _, out _, out _, out _):
                                // 还没解析的调用经 x8 写回帧上的 sret 结果：缓冲地址不在实参表里，另记在调用上。
                                Escape(call.Arguments.Append(call.StructureReturn), reads, writes);
                                break;
                        }
                    }

                    _reads[(block.Id, index)] = reads;
                    _writes[(block.Id, index)] = writes;
                    Writes.AddRange(writes);
                }
            }

            void Escape(IEnumerable<SemanticExpression?> arguments, List<(long Start, long End)> reads, List<(long Start, long End)> writes)
            {
                foreach (var argument in arguments)
                {
                    if (argument is not null && resolver.TryOffset(argument, out var at))
                    {
                        reads.Add((at, long.MaxValue));
                        writes.Add((at, long.MaxValue));
                    }
                }
            }
        }

        private Dictionary<int, List<int>>? _predecessors;

        /// <summary>
        /// 走到语句 <c>(block, index)</c> 之前，<c>[start, end)</c> 里的字节可能是哪些语句写下的（静态的到达写）：沿每条路往回找碰到这段的写，
        /// 整段盖住它的那次写再往前不看；一路退到入口还没被整段盖住的记 <c>(-1, -1)</c>。两个位置的集合相同，那里就是同一批写留下的内容。
        /// </summary>
        public HashSet<(int Block, int Index)> WritersReaching(int block, int index, long start, long end)
        {
            if (_predecessors is null)
            {
                _predecessors = [];
                foreach (var (from, targets) in _successors)
                {
                    foreach (var target in targets)
                    {
                        if (!_predecessors.TryGetValue(target, out var list))
                        {
                            _predecessors[target] = list = [];
                        }

                        list.Add(from);
                    }
                }
            }

            var found = new HashSet<(int Block, int Index)>();
            if (!_blocks.ContainsKey(block))
            {
                found.Add((-1, -1));
                return found;
            }

            var seen = new HashSet<int>();
            var pending = new Stack<(int Block, int Before)>();
            pending.Push((block, Math.Min(index, _blocks[block].Statements.Length)));
            while (pending.TryPop(out var item))
            {
                var covered = false;
                for (var at = item.Before - 1; at >= 0 && !covered; at--)
                {
                    var writes = _writes[(item.Block, at)];
                    if (writes.Exists(range => range.Start < end && start < range.End))
                    {
                        found.Add((item.Block, at));
                        covered = writes.Exists(range => range.Start <= start && end <= range.End);
                    }
                }

                if (covered)
                {
                    continue;
                }

                var before = _predecessors.GetValueOrDefault(item.Block)?.Where(_blocks.ContainsKey).ToList() ?? [];
                if (before.Count == 0)
                {
                    found.Add((-1, -1));
                }

                foreach (var previous in before)
                {
                    if (seen.Add(previous))
                    {
                        pending.Push((previous, _blocks[previous].Statements.Length));
                    }
                }
            }

            return found;
        }

        /// <summary>这条语句读 <c>[start, end)</c> 里的字节。</summary>
        public bool Reads(int block, int index, long start, long end) =>
            _reads[(block, index)].Exists(range => range.Start < end && start < range.End);

        /// <summary>这条语句写的地方都认得出来，且没碰这些区间。</summary>
        public bool WritesElsewhere(int block, int index, List<(long Start, long End)> ranges) =>
            _writes[(block, index)] is { Count: > 0 } writes
            && !writes.Exists(range => ranges.Exists(other => range.Start < other.End && other.Start < range.End));

        /// <summary>这条语句之后，<c>[start, end)</c> 被整段盖掉之前还有没有路径读它。</summary>
        public bool LiveAfter(int block, int index, long start, long end)
        {
            var seen = new HashSet<int>();
            var pending = new Stack<(int Block, int From)>();
            pending.Push((block, index + 1));
            while (pending.TryPop(out var item))
            {
                var statements = _blocks[item.Block].Statements;
                var covered = false;
                for (var at = item.From; at < statements.Length && !covered; at++)
                {
                    if (_reads[(item.Block, at)].Exists(range => range.Start < end && start < range.End))
                    {
                        return true;
                    }

                    covered = _writes[(item.Block, at)].Exists(range => range.Start <= start && end <= range.End);
                }

                if (!covered)
                {
                    foreach (var next in _successors.GetValueOrDefault(item.Block) ?? [])
                    {
                        if (seen.Add(next) && _blocks.ContainsKey(next))
                        {
                            pending.Push((next, 0));
                        }
                    }
                }
            }

            return false;
        }
    }
}
