using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public static partial class AccessPathFolding
{
    /// <summary>
    /// 按块搬结构体：通用寄存器 <c>ldr x8, [src, #o]</c> … <c>str x8, [dst, #o']</c>，或 SIMD 寄存器 <c>ldr q0</c> … <c>stp q1, q0</c>，
    /// 一块盖住好几个字段（Vector3 的 x、y；normal 加 size），读和写都不是哪一个字段。读出来的局部只写一次、每次使用都是
    /// 同宽的整块写（<c>store.unknown</c> 的值，或 <c>store.compound</c> 的一条 lane），且源区间与每个目标区间的叶子一一对上
    /// （叶子名、类型都相同）时：读拆成逐叶子读进临时量（仍在原来的读那一点），写拆成逐叶子写；同一条成对写里别的 lane
    /// 按 <see cref="LaneAssignments"/> 解，有一条解不开整条写都不动。读写的时机都不变。
    /// </summary>
    private static SemanticMethod SplitChunkCopies(SemanticMethod method, AccessPathResolver resolver, ref int folded)
    {
        var facts = new AccessPathFacts(method);
        var evaluator = new AddressEvaluator(facts);
        var reads = new Dictionary<int, (int Block, int Index, SemanticExpression.RuntimeIntrinsic Load, int Width)>();
        var stores = new List<(int Block, int Index, SemanticStatement.StoreIntrinsic Store)>();
        var escaped = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: SemanticExpression.RuntimeIntrinsic load }
                    && ChunkWidth(load) is { } width
                    && facts.AssignCount(local.Id) == 1
                    && !facts.IsUncovered(local.Id))
                {
                    reads[local.Id] = (block.Id, index, load, width);
                    Escape(SemanticExpressionWalk.All(load));
                    continue;
                }

                if (statement is SemanticStatement.StoreIntrinsic store && StoreLanes(store) is { } lanes)
                {
                    stores.Add((block.Id, index, store));
                    // 地址实参里的局部不是被搬的值；lane 值里嵌着的局部（不是整条 lane 本身）也不是。
                    foreach (var argument in store.Arguments.Skip(lanes.Values.Length))
                    {
                        Escape(SemanticExpressionWalk.All(argument));
                    }

                    foreach (var value in lanes.Values.Where(value => value is not SemanticExpression.Local))
                    {
                        Escape(SemanticExpressionWalk.All(value));
                    }

                    continue;
                }

                Escape(SemanticExpressionWalk.All(statement));
            }
        }

        // 候选：每次使用都是一条同宽 lane，源与目标的叶子按精确相对偏移、宽度与类型一一对上。
        var sources = new Dictionary<int, (SemanticExpression Container, long BaseOffset, List<AccessPathResolver.SpanPiece> Pieces)>();
        var froms = new Dictionary<int, LinearAddress>();
        foreach (var (id, read) in reads)
        {
            if (escaped.Contains(id))
            {
                continue;
            }

            evaluator.Use = (read.Block, read.Index);
            var from = read.Load.Name == "load.compound" ? CompoundAddress(read.Load, evaluator) : LoadAddress(read.Load, evaluator, out _);
            evaluator.Use = null;
            if (from is not null && RangePieces(from, read.Width, resolver) is { } source && source.Pieces.Count >= 1)
            {
                sources[id] = source;
                froms[id] = from;
            }
        }

        var next = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var (wholes, copied) = WholeCopies();
        folded += copied;
        var placeholders = new Dictionary<int, (int Chunk, int Leaf)>();
        var nextPlaceholder = -1;

        var plans = new Dictionary<(int Block, int Index), IReadOnlyList<SemanticStatement>>();
        var used = new HashSet<int>();
        for (var changed = true; changed;)
        {
            changed = false;
            plans.Clear();
            used.Clear();
            foreach (var (blockId, index, store) in stores)
            {
                var lanes = StoreLanes(store)!.Value;
                if (!lanes.Values.Any(value => value is SemanticExpression.Local local && sources.ContainsKey(local.Id)))
                {
                    continue;
                }

                evaluator.Use = (blockId, index);
                var target = evaluator.EvaluateRaw(lanes.Target, out _);
                evaluator.Use = null;
                var assignments = target is null ? null : new List<SemanticStatement>();
                var chunks = new List<int>();
                for (var lane = 0; lane < lanes.Values.Length && assignments is not null; lane++)
                {
                    var value = lanes.Values[lane];
                    var at = AddressEvaluator.Rebase(target! with { Offset = unchecked(target.Offset + lanes.Offset + lane * lanes.Width) });
                    if (at is null)
                    {
                        assignments = null;
                        break;
                    }
                    if (value is SemanticExpression.Local local && sources.TryGetValue(local.Id, out var source))
                    {
                        if (reads[local.Id].Width != lanes.Width
                            || RangePieces(at, lanes.Width, resolver) is not { } destination
                            || !SamePieces(source.Pieces, source.BaseOffset, destination.Pieces, destination.BaseOffset))
                        {
                            assignments = null;
                            break;
                        }

                        chunks.Add(local.Id);
                        assignments.AddRange(destination.Pieces.Select((piece, leaf) => (SemanticStatement)new SemanticStatement.Assign(
                            Chain(destination.Container, piece.Path, store.Evidence),
                            Temporary(local.Id, leaf, piece.Path),
                            store.Evidence)));
                        continue;
                    }

                    if (LaneAssignments(value, at, lanes.Width, store.Evidence, resolver, out _) is not { } resolved)
                    {
                        assignments = null;
                        break;
                    }

                    assignments.AddRange(resolved);
                }

                if (assignments is null)
                {
                    // 这条写拆不开：用到的块局部也都不能拆（它的读拆了，这里的整块写就没有值了）。
                    foreach (var value in lanes.Values)
                    {
                        if (value is SemanticExpression.Local local && sources.Remove(local.Id))
                        {
                            changed = true;
                        }
                    }

                    continue;
                }

                plans[(blockId, index)] = assignments;
                used.UnionWith(chunks);
            }
        }

        foreach (var (position, whole) in wholes)
        {
            plans[position] = whole;
        }

        if (plans.Count == 0)
        {
            return method;
        }

        // 读那一点：逐叶子读进临时量。只拆真用到的。
        var temporaries = new Dictionary<(int Chunk, int Leaf), SemanticExpression.Local>();
        foreach (var id in used)
        {
            var read = reads[id];
            var source = sources[id];
            var evidence = read.Load.Evidence;
            var locals = source.Pieces.Select(piece => new SemanticExpression.Local(next++, null, piece.Path[^1].Type, evidence)).ToList();
            for (var leaf = 0; leaf < locals.Count; leaf++)
            {
                temporaries[(id, leaf)] = locals[leaf];
            }

            plans[(read.Block, read.Index)] =
            [
                .. locals.Select((temporary, leaf) =>
                    (SemanticStatement)new SemanticStatement.Assign(temporary, Chain(source.Container, source.Pieces[leaf].Path, evidence), evidence))
            ];
        }

        folded += used.Count;
        var blocks = method.Blocks.Select(block =>
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (plans.TryGetValue((block.Id, index), out var split))
                {
                    statements.AddRange(split.Select(statement => SemanticExpressionRewrite.Statement(statement, expression =>
                        expression is SemanticExpression.Local { Id: < 0 } placeholder ? temporaries[Unplace(placeholder.Id)] : expression)));
                }
                else
                {
                    statements.Add(block.Statements[index]);
                }
            }

            return block with { Statements = statements.ToImmutable() };
        });
        return WithBlocks(method, blocks);

        void Escape(IEnumerable<SemanticExpression> expressions)
        {
            foreach (var mentioned in expressions.OfType<SemanticExpression.Local>())
            {
                escaped.Add(mentioned.Id);
            }
        }

        // 整颗：一条写的各条 lane 恰是从同一颗槽连续读出的几块（同一块里挨着读，地址同一线性形逐块相接），两头又各是一整颗
        // 同类型的值类型槽、体积正好（BoneWeight 的 ldp q0, q1 / stp q0, q1）：读那一点整颗读进临时量，写那一点整颗写回，不拆叶子。
        (Dictionary<(int Block, int Index), IReadOnlyList<SemanticStatement>> Plans, int Copies) WholeCopies()
        {
            var planned = new Dictionary<(int Block, int Index), IReadOnlyList<SemanticStatement>>();
            var copies = 0;
            var uses = stores
                .SelectMany(item => StoreLanes(item.Store)!.Value.Values)
                .OfType<SemanticExpression.Local>()
                .GroupBy(local => local.Id)
                .ToDictionary(group => group.Key, group => group.Count());
            foreach (var (blockId, index, store) in stores)
            {
                var lanes = StoreLanes(store)!.Value;
                var ids = lanes.Values.Select(value => value is SemanticExpression.Local local ? local.Id : int.MinValue).ToList();
                if (ids.Any(id => !sources.ContainsKey(id) || uses[id] != 1 || reads[id].Width != lanes.Width)
                    || ids.Distinct().Count() != ids.Count)
                {
                    continue;
                }

                var block = reads[ids[0]].Block;
                var positions = ids.Select(id => reads[id].Index).ToList();
                if (ids.Any(id => reads[id].Block != block) || positions.Max() - positions.Min() + 1 != ids.Count
                    || ids.Select((id, lane) => (id, lane)).Any(item => !SameLinear(froms[item.id], froms[ids[0]], item.lane * lanes.Width)))
                {
                    continue;
                }

                evaluator.Use = (blockId, index);
                var target = evaluator.Evaluate(lanes.Target, lanes.Offset, out _);
                evaluator.Use = null;
                var width = lanes.Width * ids.Count;
                var evidence = store.Evidence;
                var unknown = new TypeConstraint.Unknown(evidence);
                if (target is null
                    || ResolveSized(resolver, froms[ids[0]], unknown, evidence, width) is not { Type: TypeConstraint.ManagedValue { Type: var sourceType } } whole
                    || ResolveSized(resolver, target, unknown, evidence, width)
                        is not { Type: TypeConstraint.ManagedValue { Type: var targetType } } slot
                    || !AccessPathFacts.SameType(sourceType, targetType) || resolver.ValueSize(sourceType) != width)
                {
                    continue;
                }

                var first = positions.Min();
                var readEvidence = reads[ids[positions.IndexOf(first)]].Load.Evidence;
                var temporary = new SemanticExpression.Local(next++, null, whole.Type, readEvidence);
                foreach (var id in ids)
                {
                    planned[(block, reads[id].Index)] = reads[id].Index == first
                        ? [new SemanticStatement.Assign(temporary, whole, readEvidence)]
                        : [];
                    sources.Remove(id);
                }

                planned[(blockId, index)] = [new SemanticStatement.Assign(slot, temporary, evidence)];
                copies++;
            }

            return (planned, copies);
        }

        // 写那一侧先放占位（负编号映射到精确的 (chunk, leaf) 键，彻底避免固定乘数打包在 >64 叶子结构体上冲突）。
        SemanticExpression.Local Temporary(int chunk, int leaf, IReadOnlyList<InstanceFieldBinding> path)
        {
            var id = nextPlaceholder--;
            placeholders[id] = (chunk, leaf);
            return new SemanticExpression.Local(id, null, path[^1].Type, new EvidenceSet([]));
        }

        (int Chunk, int Leaf) Unplace(int placeholder) => placeholders[placeholder];
    }

    /// <summary>
    /// 读进来只是为了原样写走的 q 值：只赋值一次、每次使用都是一次写里的整条 lane。这种读盖住的是一段字节，不是打头的那颗值
    /// （<c>ldur q0, [p, #normal]</c> 连着后面的 size 一起搬），认成 <c>normal</c> 就把 size 丢了，留给 <see cref="SplitChunkCopies"/> 按叶子拆。
    /// </summary>
    internal static HashSet<int> ChunkCopiedLocals(SemanticMethod method, AccessPathFacts facts)
    {
        var chunks = new HashSet<int>();
        var escaped = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } load }
                && ChunkWidth(load) is not null
                && facts.AssignCount(local.Id) == 1)
            {
                chunks.Add(local.Id);
                escaped.UnionWith(SemanticExpressionWalk.All(load).OfType<SemanticExpression.Local>().Select(mentioned => mentioned.Id));
            }
            else if (statement is SemanticStatement.StoreIntrinsic store && StoreLanes(store) is { } lanes)
            {
                escaped.UnionWith(store.Arguments.Skip(lanes.Values.Length)
                    .Concat(lanes.Values.Where(value => value is not SemanticExpression.Local))
                    .SelectMany(SemanticExpressionWalk.All)
                    .OfType<SemanticExpression.Local>()
                    .Select(mentioned => mentioned.Id));
            }
            else
            {
                escaped.UnionWith(SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Select(mentioned => mentioned.Id));
            }
        }

        chunks.ExceptWith(escaped);
        return chunks;
    }

    /// <summary>
    /// 整块读进 SIMD 寄存器、之后只按 lane 取用（<c>q = load.compound(addr)</c> 只出现在 <c>load.compound_part(q, i)</c> 里）：
    /// 在原来的读那一点把每条用到的 lane 读成窄读 <c>load.unknown(addr + i·宽)</c> 进临时量（宽度取自那条 lane 的类型），
    /// 取用处换成临时量。地址只许是纯算术（局部 / 形参 / 常数），复制到每条窄读上不改求值。
    /// 只在拆了一定变好时拆：地址现在就求得出、整颗读不是一颗放得进寄存器的结构体（那条路留给整颗读 + lane 落字段，
    /// 基址的类型常常要到后几轮才定下来），且每条用到的 lane 按宽度都解得出字段。
    /// </summary>
    private static SemanticMethod SplitLaneReads(SemanticMethod method, AccessPathResolver resolver)
    {
        var definitions = new Dictionary<int, (int Block, int Index, SemanticExpression.RuntimeIntrinsic Load)>();
        var counts = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
                {
                    counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
                    if (assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: [var address, ..] } load
                        && load.Arguments.Length <= 2
                        && AccessPathFacts.IsLoosePure(address)
                        && (load.Arguments.Length == 1 || AccessPathFacts.TryInteger(load.Arguments[1], out _)))
                    {
                        definitions[local.Id] = (block.Id, index, load);
                    }
                }
            }
        }

        // 每颗候选用到的 lane（序号 → 宽度与类型）；在取用之外出现就不拆。
        var lanes = new Dictionary<int, SortedDictionary<long, (TypeConstraint Type, int Width)>>();
        var spoiled = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                Visit(root, statement is SemanticStatement.Assign { Target: var target } && ReferenceEquals(root, target));
            }
        }

        var facts = new AccessPathFacts(method);
        var evaluator = new AddressEvaluator(facts);
        var chosen = definitions.Keys
            .Where(id => counts.GetValueOrDefault(id) == 1 && !spoiled.Contains(id) && lanes.ContainsKey(id)
                && Resolvable(definitions[id], lanes[id]))
            .ToHashSet();
        if (chosen.Count == 0)
        {
            return method;
        }

        var next = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var temporaries = new Dictionary<(int Value, long Lane), SemanticExpression.Local>();
        var replacements = new Dictionary<(int Block, int Index), IReadOnlyList<SemanticStatement>>();
        foreach (var id in chosen)
        {
            var (blockId, index, load) = definitions[id];
            AccessPathFacts.TryInteger(load.Arguments.Length == 2 ? load.Arguments[1] : new SemanticExpression.Constant(0L, load.Type, load.Evidence), out var offset);
            var statements = new List<SemanticStatement>();
            foreach (var (lane, (type, width)) in lanes[id])
            {
                var temporary = new SemanticExpression.Local(next++, null, type, load.Evidence);
                temporaries[(id, lane)] = temporary;
                var narrow = new SemanticExpression.RuntimeIntrinsic(
                    "load.unknown",
                    [load.Arguments[0], new SemanticExpression.Constant(offset + lane * width, new TypeConstraint.Integer(64, Signedness.Signed, load.Evidence), load.Evidence)],
                    type,
                    load.Evidence) { AccessWidth = width };
                statements.Add(new SemanticStatement.Assign(temporary, narrow, load.Evidence));
            }

            replacements[(blockId, index)] = statements;
        }

        var blocks = method.Blocks.Select(block =>
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (replacements.TryGetValue((block.Id, index), out var split))
                {
                    statements.AddRange(split);
                    continue;
                }

                statements.Add(SemanticExpressionRewrite.Statement(block.Statements[index], expression =>
                    expression is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound_part",
                        Arguments: [SemanticExpression.Local source, var laneArgument]
                    }
                    && chosen.Contains(source.Id)
                    && AccessPathFacts.TryInteger(laneArgument, out var lane)
                        ? temporaries[(source.Id, lane)]
                        : expression));
            }

            return block with { Statements = statements.ToImmutable() };
        });
        return WithBlocks(method, blocks);

        void Visit(SemanticExpression expression, bool isTarget)
        {
            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [SemanticExpression.Local source, var laneArgument]
                } part
                && definitions.ContainsKey(source.Id))
            {
                if (!AccessPathFacts.TryInteger(laneArgument, out var lane) || lane < 0 || LaneBytes(part) is not { } width
                    || (lanes.TryGetValue(source.Id, out var seen) && seen.Count > 0 && seen.Values.First().Width != width)
                    || (seen is not null && seen.TryGetValue(lane, out var same) && !TypeConstraintShape.Same(same.Type, part.Type)))
                {
                    spoiled.Add(source.Id);
                    return;
                }

                if (!lanes.TryGetValue(source.Id, out var used))
                {
                    lanes[source.Id] = used = [];
                }

                used[lane] = (part.Type, width);
                return;
            }

            if (expression is SemanticExpression.Local local && definitions.ContainsKey(local.Id) && !isTarget)
            {
                spoiled.Add(local.Id);
                return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                Visit(child, false);
            }
        }

        bool Resolvable((int Block, int Index, SemanticExpression.RuntimeIntrinsic Load) definition, SortedDictionary<long, (TypeConstraint Type, int Width)> used)
        {
            evaluator.Use = (definition.Block, definition.Index);
            var at = CompoundAddress(definition.Load, evaluator);
            evaluator.Use = null;
            if (at is null)
            {
                return false;
            }

            resolver.Aggregate = true;
            try
            {
                if (resolver.Resolve(at, definition.Load.Type, definition.Load.Evidence, out _) is { Type: TypeConstraint.ManagedValue })
                {
                    return false;
                }
            }
            finally
            {
                resolver.Aggregate = false;
            }

            foreach (var (lane, (type, width)) in used)
            {
                resolver.AccessBytes = width;
                try
                {
                    if (resolver.Resolve(at with { Offset = at.Offset + lane * width }, type, definition.Load.Evidence, out _) is null)
                    {
                        return false;
                    }
                }
                finally
                {
                    resolver.AccessBytes = 0;
                }
            }

            return true;
        }

        // 类型还没定的 lane（`ldp s10, s2, [p, #-12]` 跨 tangent.z 和 tangent2.x）：宽度在指令上。
        static int? LaneBytes(SemanticExpression.RuntimeIntrinsic part) => part.Type switch
        {
            TypeConstraint.Float { Width: (32 or 64) and var bits } => bits / 8,
            TypeConstraint.Integer { Width: (32 or 64) and var bits } => bits / 8,
            TypeConstraint.Unknown when part.AccessWidth is 4 or 8 => part.AccessWidth,
            _ => null
        };
    }

    /// <summary>两个线性地址同基、同项，位移差 <paramref name="delta"/>。</summary>
    private static bool SameLinear(LinearAddress address, LinearAddress origin, long delta) =>
        (address.Base is null
            ? origin.Base is null
            : origin.Base is not null && (AccessPathFacts.SameValue(address.Base, origin.Base) || address.Base.Equals(origin.Base)))
        && address.Offset == unchecked(origin.Offset + delta)
        && address.Terms.Length == origin.Terms.Length
        && address.Terms.All(term => origin.Terms.Any(other => other.Scale == term.Scale && AccessPathFacts.SameValue(other.Index, term.Index)));

    /// <summary>一次读出整块的宽度：<c>load.unknown</c>（2/4/8/16 字节多字段块，如 <c>ldrh</c> 搬相邻 bool），<c>load.compound</c>（<c>ldr q</c>）。</summary>
    private static int? ChunkWidth(SemanticExpression.RuntimeIntrinsic load) => load switch
    {
        { Name: "load.unknown", AccessWidth: >= 2 and var width } => width,
        { Name: "load.compound", AccessWidth: > 4 and var width } => width,
        { Name: "load.compound", AccessWidth: 0 } => 16,
        _ => null
    };

    /// <summary><c>load.compound(addr[, off])</c> 的地址。</summary>
    private static LinearAddress? CompoundAddress(SemanticExpression.RuntimeIntrinsic load, AddressEvaluator evaluator)
    {
        long offset = 0;
        if (load.Arguments.Length is < 1 or > 2
            || (load.Arguments.Length == 2 && !AccessPathFacts.TryInteger(load.Arguments[1], out offset)))
        {
            return null;
        }

        return evaluator.Evaluate(load.Arguments[0], offset, out _);
    }

    /// <summary>
    /// 一次写的各条 lane：<c>store.unknown(v, addr[, off])</c> 是一条整宽 lane，<c>store.compound(v…, addr, off)</c> 按值个数均分宽度。
    /// </summary>
    private static (ImmutableArray<SemanticExpression> Values, SemanticExpression Target, long Offset, int Width)? StoreLanes(
        SemanticStatement.StoreIntrinsic store)
    {
        switch (store.Name)
        {
            case "store.unknown" when store.Arguments.Length is 2 or 3 && store.AccessWidth > 0:
            {
                long offset = 0;
                return store.Arguments.Length == 3 && !AccessPathFacts.TryInteger(store.Arguments[2], out offset)
                    ? null
                    : ([store.Arguments[0]], store.Arguments[1], offset, store.AccessWidth);
            }

            // 位移可以没有：`stp q1, q0, [x9]` 的地址算在 x9 里。
            case "store.compound" when store.Arguments.Length >= 3 && store.AccessWidth > 0
                && SpanStoreParts(store) is var (values, target, displacement) && values.Length > 0:
                return store.AccessWidth % values.Length == 0
                    ? ([.. values], target, displacement, store.AccessWidth / values.Length)
                    : null;

            default:
                return null;
        }
    }

    /// <summary>
    /// 一段地址区间所在的容器、起点偏移与区间里的带偏移叶子：数组元素先解到元素起点（容器是那一格），对象 / 值类型 this / byref / 值类型局部按
    /// <see cref="SpanContainer"/>。区间切进标量字段中间就是 null。
    /// </summary>
    private static (SemanticExpression Container, long BaseOffset, List<AccessPathResolver.SpanPiece> Pieces)? RangePieces(
        LinearAddress at,
        int width,
        AccessPathResolver resolver)
    {
        if (at.Base is { } array && ManagedArrayType.IsArray(array.Type))
        {
            if (resolver.ElementLayout(array.Type) is not ({ } element, var stride))
            {
                return null;
            }

            var within = (at.Offset - ManagedArrayType.VectorOffset) % stride;
            within = within < 0 ? within + stride : within;
            var start = at with { Offset = at.Offset - within };
            var evidence = array.Evidence;
            return resolver.Resolve(start, new TypeConstraint.ManagedValue(element, evidence), evidence, out _) is { } slot
                && resolver.PiecesInSpan(element, within, width) is { } pieces
                    ? (slot, within, pieces)
                    : null;
        }

        return SpanContainer(at, resolver) is ({ } container, var owner)
            && resolver.PiecesInSpan(owner, at.Offset, width) is { } fields
                ? (container, at.Offset, fields)
                : null;
    }

    /// <summary>两段区间的叶子一一对上：个数、相对字节偏移、宽度与类型（不要求跨 DTO/包装类的字段名相同）。</summary>
    private static bool SamePieces(
        List<AccessPathResolver.SpanPiece> left,
        long leftBase,
        List<AccessPathResolver.SpanPiece> right,
        long rightBase) =>
        left.Count == right.Count
        && left.Zip(right).All(pair =>
            pair.First.Offset - leftBase == pair.Second.Offset - rightBase
            && pair.First.Width == pair.Second.Width
            && TypeConstraintShape.Same(pair.First.Path[^1].Type, pair.Second.Path[^1].Type));

    /// <summary>供 <c>SplitCopy</c> 复用的叶子视图：从 <see cref="RangePieces"/> 投影出路径列表。</summary>
    private static (SemanticExpression Container, List<IReadOnlyList<InstanceFieldBinding>> Leaves)? RangeLeaves(
        LinearAddress at,
        int width,
        AccessPathResolver resolver) =>
        RangePieces(at, width, resolver) is var (container, _, pieces)
            ? (container, pieces.Select(piece => piece.Path).ToList())
            : null;

    /// <summary>供 <c>SplitCopy</c> 复用的叶子比较：个数、叶子名、类型。</summary>
    private static bool SameLeaves(
        List<IReadOnlyList<InstanceFieldBinding>> left,
        List<IReadOnlyList<InstanceFieldBinding>> right) =>
        left.Count == right.Count
        && left.Zip(right).All(pair => pair.First[^1].Key.Name == pair.Second[^1].Key.Name
            && TypeConstraintShape.Same(pair.First[^1].Type, pair.Second[^1].Type));
}
