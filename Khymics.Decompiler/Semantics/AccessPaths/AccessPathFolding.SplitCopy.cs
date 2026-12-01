using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public static partial class AccessPathFolding
{
    /// <summary>一块搬运：读进局部 <c>Value</c>，再按同样的宽度写出去。</summary>
    private sealed record CopyChunk(
        int Value,
        int ReadIndex,
        int StoreIndex,
        int StoreLanesTotal,
        int Width,
        LinearAddress From,
        LinearAddress To,
        SemanticExpression.RuntimeIntrinsic Load);

    /// <summary>
    /// clang 把 memcpy 拆成首尾相接、甚至互相重叠的几块（24 字节的 MixerData：<c>ldur q [x, #4]</c> + <c>ldr w [x, #20]</c>；
    /// 32 字节的 LogMessage：<c>ldur q [x, #4]</c> + <c>ldur q [x, #16]</c>；44 字节的 RaycastHit：<c>stp q, q</c> + <c>stur q</c>），
    /// 块边界切在字段中间，单看哪一块都对不上叶子，<see cref="SplitChunkCopies"/> 认不了。合起来看：同一块里几次读同基同项、位移连成一段，
    /// 写到目标时位移差都一样，这一段在两头切出同样的叶子（或正好是一整颗同类型结构体），就是逐叶子 / 整颗赋值。
    /// 读都放到第一次读那一点，写都放到最后一次写那一点；边界只切进已在同块原样拷贝的同一字段时，裁去那几个幂等重叠字节。
    /// </summary>
    private static SemanticMethod CoalesceSplitCopies(SemanticMethod method, AccessPathResolver resolver, ref int folded)
    {
        var facts = new AccessPathFacts(method);
        var evaluator = new AddressEvaluator(facts);
        var mentions = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var target = (statement as SemanticStatement.Assign)?.Target as SemanticExpression.Local;
            foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
            {
                if (!ReferenceEquals(local, target))
                {
                    mentions[local.Id] = mentions.GetValueOrDefault(local.Id) + 1;
                }
            }
        }

        var next = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var plans = new Dictionary<(int Block, int Index), List<SemanticStatement>>();
        var removedReads = new HashSet<(int Block, int Index)>();
        var claimedByValue = new Dictionary<int, int>();
        var readIndexByValue = new Dictionary<int, (int Block, int Index)>();
        foreach (var block in method.Blocks)
        {
            var chunks = Chunks(block);
            var claimed = new HashSet<CopyChunk>();
            foreach (var chunk in chunks)
            {
                if (claimed.Contains(chunk))
                {
                    continue;
                }

                var delta = chunk.To.Offset - chunk.From.Offset;
                var group = chunks
                    .Where(other => !claimed.Contains(other)
                        && SameLinear(other.From, chunk.From, other.From.Offset - chunk.From.Offset)
                        && SameLinear(other.To, chunk.To, other.From.Offset - chunk.From.Offset)
                        && other.To.Offset - other.From.Offset == delta)
                    .OrderBy(other => other.From.Offset)
                    .ToList();
                if (group.Count < 2
                    || !AllLanesComplete(group)
                    || !Contiguous(group)
                    || !Quiet(block, group))
                {
                    continue;
                }

                var start = group[0].From;
                var dstStart = group[0].To;
                var width = (int)(group.Max(item => item.From.Offset + item.Width) - start.Offset);
                var first = group.MinBy(item => item.ReadIndex)!;
                var last = group.MaxBy(item => item.StoreIndex)!;
                var evidence = last.Load.Evidence;

                // 整颗结构体拷贝（例如 RaycastHit 44 字节 = stp q,q + stur q，或 AsyncOperationHandle<T> 24 字节 = ldr q + ldr x 写向多处）：
                // 两头正好是同类型整颗值类型槽时直接整颗赋值。
                var unknown = new TypeConstraint.Unknown(evidence);
                if (ResolveSized(resolver, start, unknown, evidence, width) is { Type: TypeConstraint.ManagedValue { Type: var wholeSrcType } } wholeSrc
                    && ResolveSized(resolver, dstStart, unknown, evidence, width) is { Type: TypeConstraint.ManagedValue { Type: var wholeDstType } } wholeDst
                    && AccessPathFacts.SameType(wholeSrcType, wholeDstType)
                    && resolver.ValueSize(wholeSrcType) == width)
                {
                    var temporary = new SemanticExpression.Local(next++, null, wholeSrc.Type, evidence);
                    foreach (var item in group)
                    {
                        claimedByValue[item.Value] = claimedByValue.GetValueOrDefault(item.Value) + 1;
                        readIndexByValue[item.Value] = (block.Id, item.ReadIndex);
                        plans[(block.Id, item.StoreIndex)] = [];
                        claimed.Add(item);
                    }

                    if (!plans.TryGetValue((block.Id, first.ReadIndex), out var readList))
                    {
                        plans[(block.Id, first.ReadIndex)] = readList = [];
                    }

                    readList.Add(new SemanticStatement.Assign(temporary, wholeSrc, evidence));
                    plans[(block.Id, last.StoreIndex)] = [new SemanticStatement.Assign(wholeDst, temporary, evidence)];
                    folded += group.Count;
                    continue;
                }

                var source = RangeLeaves(start, width, resolver);
                var destination = RangeLeaves(dstStart, width, resolver);
                if ((source is null || destination is null)
                    && TrimIdempotentBoundary(block, group, start, dstStart, width, resolver, facts, out var trimmedStart, out var trimmedDst, out var trimmedWidth))
                {
                    start = trimmedStart;
                    dstStart = trimmedDst;
                    width = trimmedWidth;
                    source = RangeLeaves(start, width, resolver);
                    destination = RangeLeaves(dstStart, width, resolver);
                }

                if (source is not { } resolvedSource
                    || destination is not { } resolvedDestination
                    || resolvedSource.Leaves.Count == 0
                    || !SameLeaves(resolvedSource.Leaves, resolvedDestination.Leaves))
                {
                    continue;
                }

                var temporaries = resolvedSource.Leaves.Select(path => new SemanticExpression.Local(next++, null, path[^1].Type, evidence)).ToList();
                foreach (var item in group)
                {
                    claimedByValue[item.Value] = claimedByValue.GetValueOrDefault(item.Value) + 1;
                    readIndexByValue[item.Value] = (block.Id, item.ReadIndex);
                    plans[(block.Id, item.StoreIndex)] = [];
                    claimed.Add(item);
                }

                if (!plans.TryGetValue((block.Id, first.ReadIndex), out var leafReadList))
                {
                    plans[(block.Id, first.ReadIndex)] = leafReadList = [];
                }

                leafReadList.AddRange(temporaries.Select((temporary, leaf) =>
                    (SemanticStatement)new SemanticStatement.Assign(temporary, Chain(resolvedSource.Container, resolvedSource.Leaves[leaf], evidence), evidence)));
                plans[(block.Id, last.StoreIndex)] =
                [
                    .. temporaries.Select((temporary, leaf) =>
                        (SemanticStatement)new SemanticStatement.Assign(Chain(resolvedDestination.Container, resolvedDestination.Leaves[leaf], evidence), temporary, evidence))
                ];
                folded += group.Count;
            }
        }

        if (plans.Count == 0)
        {
            return method;
        }

        // 仅当某次读局部的所有使用都已被合并拷贝组消费时，才删除原读语句；否则保留原读语句并在其后附加整颗快照赋值（由 DCE 收尾）。
        foreach (var (valueId, count) in claimedByValue)
        {
            if (count == mentions.GetValueOrDefault(valueId) && readIndexByValue.TryGetValue(valueId, out var readSite))
            {
                removedReads.Add(readSite);
            }
        }

        return WithBlocks(method, method.Blocks.Select(block =>
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var key = (block.Id, index);
                if (removedReads.Contains(key))
                {
                    if (plans.TryGetValue(key, out var replacement))
                    {
                        statements.AddRange(replacement);
                    }
                }
                else if (plans.TryGetValue(key, out var replacement))
                {
                    if (block.Statements[index] is SemanticStatement.Assign)
                    {
                        statements.Add(block.Statements[index]);
                    }

                    statements.AddRange(replacement);
                }
                else
                {
                    statements.Add(block.Statements[index]);
                }
            }

            return block with { Statements = statements.ToImmutable() };
        }));

        // 这一块里的搬运：单路或多路宽写（stp q, q），每条 lane 的值都是只读进来一次、别处都没用过的同宽读局部。
        List<CopyChunk> Chunks(SemanticBlock block)
        {
            var reads = new Dictionary<int, (int Index, SemanticExpression.RuntimeIntrinsic Load, int Width, LinearAddress From)>();
            var found = new List<CopyChunk>();
            for (var index = 0; index < block.Statements.Length; index++)
            {
                switch (block.Statements[index])
                {
                    case SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
                    } when facts.AssignCount(local.Id) == 1 && (load.AccessWidth > 0 || load.Name == "load.compound"):
                        evaluator.Use = (block.Id, index);
                        var from = load.Name == "load.compound" ? CompoundAddress(load, evaluator) : LoadAddress(load, evaluator, out _);
                        evaluator.Use = null;
                        if (from is not null)
                        {
                            reads[local.Id] = (index, load, load.AccessWidth > 0 ? load.AccessWidth : QuadWidth, from);
                        }

                        break;
                    case SemanticStatement.StoreIntrinsic store
                        when StoreLanes(store) is { } lane && lane.Values.Length >= 1:
                    {
                        var matched = new List<(int ValueId, (int Index, SemanticExpression.RuntimeIntrinsic Load, int Width, LinearAddress From) Read)>(lane.Values.Length);
                        var allOk = true;
                        foreach (var laneValue in lane.Values)
                        {
                            if (laneValue is SemanticExpression.Local value
                                && mentions.GetValueOrDefault(value.Id) >= 1
                                && reads.TryGetValue(value.Id, out var read)
                                && read.Width == lane.Width)
                            {
                                matched.Add((value.Id, read));
                            }
                            else
                            {
                                allOk = false;
                                break;
                            }
                        }

                        if (!allOk)
                        {
                            break;
                        }

                        evaluator.Use = (block.Id, index);
                        var to = evaluator.EvaluateRaw(lane.Target, out _);
                        evaluator.Use = null;
                        if (to is not null)
                        {
                            for (var laneIndex = 0; laneIndex < matched.Count; laneIndex++)
                            {
                                var (valueId, read) = matched[laneIndex];
                                if (AddressEvaluator.Rebase(to with { Offset = unchecked(to.Offset + lane.Offset + laneIndex * lane.Width) }) is { } dest)
                                {
                                    found.Add(new CopyChunk(
                                        valueId,
                                        read.Index,
                                        index,
                                        matched.Count,
                                        read.Width,
                                        read.From,
                                        dest,
                                        read.Load));
                                }
                            }
                        }

                        break;
                    }
                }
            }

            return found;
        }

        static bool AllLanesComplete(List<CopyChunk> group) =>
            group.GroupBy(item => item.StoreIndex).All(storeGroup => storeGroup.Count() == storeGroup.First().StoreLanesTotal);

        static bool Contiguous(List<CopyChunk> sorted)
        {
            var end = sorted[0].From.Offset + sorted[0].Width;
            foreach (var chunk in sorted.Skip(1))
            {
                if (chunk.From.Offset > end)
                {
                    return false;
                }

                end = Math.Max(end, chunk.From.Offset + chunk.Width);
            }

            return true;
        }

        static bool Quiet(SemanticBlock block, List<CopyChunk> group)
        {
            var firstRead = group.Min(item => item.ReadIndex);
            var lastRead = group.Max(item => item.ReadIndex);
            var lastStore = group.Max(item => item.StoreIndex);
            var groupStores = group.Select(item => item.StoreIndex).ToHashSet();
            var srcLocal = group[0].From.Base is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } s ? s.Id : -1;
            var dstLocal = group[0].To.Base is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } d ? d.Id : -1;
            var localValueCopy = srcLocal >= 0 && dstLocal >= 0 && srcLocal != dstLocal;
            var groupReads = group.Select(item => item.ReadIndex).ToHashSet();
            for (var index = firstRead; index <= lastStore; index++)
            {
                var statement = block.Statements[index];
                if (!localValueCopy)
                {
                    if (statement is SemanticStatement.MemoryFence
                        || SemanticExpressionWalk.All(statement).Any(node => node is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                            or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] }))
                    {
                        return false;
                    }

                    if (!groupStores.Contains(index) && !groupReads.Contains(index))
                    {
                        // firstRead..lastRead 间不得有任何写内存操作（会改写源值）；
                        // lastRead..lastStore 间不得有组外写内存，也不得有读内存（把先前的组内 store 下沉到 lastStore 会令其读到旧值）。
                        if (statement is SemanticStatement.StoreIntrinsic
                            || statement is SemanticStatement.Assign { Target: not SemanticExpression.Local and not SemanticExpression.Parameter }
                            || statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } }
                            || statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef } })
                        {
                            return false;
                        }

                        if (index > firstRead
                            && SemanticExpressionWalk.All(statement).Any(node =>
                                node is SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference
                                    or SemanticExpression.RuntimeIntrinsic { Name: ['l', 'o', 'a', 'd', '.', ..] }))
                        {
                            return false;
                        }
                    }

                    continue;
                }

                // 源与目标都是不同的非逃逸值类型局部：无关的调用与对其它局部/无关字段的写不会别名它们；
                // 但源不能在读完之前被写/逃逸，目标不能在写完之前被读或逃逸。
                if (statement is SemanticStatement.StoreIntrinsic && !groupStores.Contains(index))
                {
                    if (index <= lastRead)
                    {
                        if (MentionsLocal(statement, srcLocal))
                        {
                            return false;
                        }
                    }

                    if (MentionsLocal(statement, dstLocal))
                    {
                        return false;
                    }
                }

                if (statement is SemanticStatement.Assign assign)
                {
                    if (RootLocalId(assign.Target) == srcLocal)
                    {
                        return false;
                    }

                    if (SemanticExpressionWalk.All(assign.Value).Any(node => node is SemanticExpression.Local { Id: var id } && id == dstLocal))
                    {
                        return false;
                    }
                }

                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    if (node is SemanticExpression.Call or SemanticExpression.NewObject
                        or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] })
                    {
                        if (SemanticExpressionWalk.All(node).Any(part => part is SemanticExpression.Local { Id: var id } && (id == srcLocal || id == dstLocal)))
                        {
                            return false;
                        }
                    }
                }
            }

            return true;
        }

        static bool MentionsLocal(SemanticStatement statement, int id) =>
            SemanticExpressionWalk.All(statement).Any(node => node is SemanticExpression.Local local && local.Id == id);

        static int? RootLocalId(SemanticExpression expression) => expression switch
        {
            SemanticExpression.Local local => local.Id,
            SemanticExpression.Field { Receiver: { } receiver } => RootLocalId(receiver),
            _ => null
        };

        /// <summary>
        /// 连续拷贝的头或尾只切进了某个边界字段的前/后几个字节，而同一块里已经有整字段拷贝 <c>dst.F = src.F</c>（含经单定义局部中转）
        /// 且源/目标字段期间未被改写时，那几个重叠字节是幂等覆盖：裁去边界重叠字节再按叶子切。
        /// </summary>
        static bool TrimIdempotentBoundary(
            SemanticBlock block,
            List<CopyChunk> group,
            LinearAddress start,
            LinearAddress dstStart,
            int width,
            AccessPathResolver resolver,
            AccessPathFacts facts,
            out LinearAddress trimmedStart,
            out LinearAddress trimmedDst,
            out int trimmedWidth)
        {
            trimmedStart = start;
            trimmedDst = dstStart;
            trimmedWidth = width;
            if (SpanContainer(start, resolver) is not ({ } srcContainer, var srcOwner)
                || SpanContainer(dstStart, resolver) is not ({ } dstContainer, var dstOwner))
            {
                return false;
            }

            var firstRead = group.Min(item => item.ReadIndex);
            var lastStore = group.Max(item => item.StoreIndex);
            var changed = false;

            // 尾部切进某字段中间：若该字段已在同块完整从源拷到目标，裁去尾部重叠字节。
            var tailByte = trimmedStart.Offset + trimmedWidth - 1;
            var dstTailByte = trimmedDst.Offset + trimmedWidth - 1;
            if (FindStraddlingLeaf(resolver, srcOwner, tailByte, trimmedStart.Offset + trimmedWidth) is var (srcFieldStart, srcFieldEnd, srcPath)
                && srcFieldStart > trimmedStart.Offset
                && srcFieldEnd > trimmedStart.Offset + trimmedWidth
                && FindStraddlingLeaf(resolver, dstOwner, dstTailByte, trimmedDst.Offset + trimmedWidth) is var (dstFieldStart, dstFieldEnd, dstPath)
                && dstFieldStart - trimmedDst.Offset == srcFieldStart - trimmedStart.Offset
                && dstFieldEnd - dstFieldStart == srcFieldEnd - srcFieldStart
                && SameLeaves([srcPath], [dstPath])
                && HasMatchingFieldCopy(block, firstRead, lastStore, srcContainer, srcPath, dstContainer, dstPath, facts))
            {
                trimmedWidth = (int)(srcFieldStart - trimmedStart.Offset);
                changed = true;
            }

            // 头部切进某字段中间：对称裁去头部重叠字节。
            if (trimmedWidth > 0
                && FindStraddlingLeaf(resolver, srcOwner, trimmedStart.Offset, trimmedStart.Offset + trimmedWidth) is var (leadSrcStart, leadSrcEnd, leadSrcPath)
                && leadSrcStart < trimmedStart.Offset
                && leadSrcEnd < trimmedStart.Offset + trimmedWidth
                && FindStraddlingLeaf(resolver, dstOwner, trimmedDst.Offset, trimmedDst.Offset + trimmedWidth) is var (leadDstStart, leadDstEnd, leadDstPath)
                && leadDstEnd - trimmedDst.Offset == leadSrcEnd - trimmedStart.Offset
                && leadDstEnd - leadDstStart == leadSrcEnd - leadSrcStart
                && SameLeaves([leadSrcPath], [leadDstPath])
                && HasMatchingFieldCopy(block, firstRead, lastStore, srcContainer, leadSrcPath, dstContainer, leadDstPath, facts))
            {
                var cut = leadSrcEnd - trimmedStart.Offset;
                trimmedStart = trimmedStart with { Offset = leadSrcEnd };
                trimmedDst = trimmedDst with { Offset = leadDstEnd };
                trimmedWidth -= (int)cut;
                changed = true;
            }

            return changed && trimmedWidth > 0;
        }

        static (long Start, long End, IReadOnlyList<InstanceFieldBinding> Path)? FindStraddlingLeaf(
            AccessPathResolver resolver,
            TypeKey owner,
            long probeByte,
            long spanEnd)
        {
            if (resolver.ValueSize(owner) is not { } ownerSize || probeByte < 0 || probeByte >= ownerSize)
            {
                return null;
            }

            var path = new List<InstanceFieldBinding>();
            var currentOwner = owner;
            var offset = probeByte;
            var baseOffset = 0L;
            for (var depth = 0; depth < 8; depth++)
            {
                var found = resolver.FindFieldCovering(currentOwner, offset);
                if (found is not var (binding, fieldStart, fieldWidth))
                {
                    return null;
                }

                path.Add(binding);
                baseOffset += fieldStart;
                if (binding.Type is TypeConstraint.ManagedValue { Type: var nested } && resolver.IsValueOwner(nested))
                {
                    currentOwner = nested;
                    offset -= fieldStart;
                    continue;
                }

                return (baseOffset, baseOffset + fieldWidth, path);
            }

            return null;
        }

        static bool HasMatchingFieldCopy(
            SemanticBlock block,
            int firstRead,
            int lastStore,
            SemanticExpression srcContainer,
            IReadOnlyList<InstanceFieldBinding> srcPath,
            SemanticExpression dstContainer,
            IReadOnlyList<InstanceFieldBinding> dstPath,
            AccessPathFacts facts)
        {
            for (var index = firstRead; index <= lastStore; index++)
            {
                if (block.Statements[index] is not SemanticStatement.Assign assign)
                {
                    continue;
                }

                if (!MatchesFieldChain(assign.Target, dstContainer, dstPath))
                {
                    continue;
                }

                var rhs = assign.Value;
                if (rhs is SemanticExpression.Local local && facts.SingleDefinition(local.Id) is { } defined)
                {
                    rhs = defined;
                }

                if (MatchesFieldChain(rhs, srcContainer, srcPath))
                {
                    return true;
                }
            }

            return false;
        }

        static bool MatchesFieldChain(
            SemanticExpression expression,
            SemanticExpression expectedContainer,
            IReadOnlyList<InstanceFieldBinding> expectedPath)
        {
            var names = new List<string>();
            var current = expression;
            while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key.Name: var name })
            {
                names.Add(name);
                current = receiver;
            }

            names.Reverse();
            if (names.Count != expectedPath.Count || !AccessPathFacts.SameValue(current, expectedContainer))
            {
                return false;
            }

            for (var i = 0; i < names.Count; i++)
            {
                if (names[i] != expectedPath[i].Key.Name)
                {
                    return false;
                }
            }

            return true;
        }
    }
}
