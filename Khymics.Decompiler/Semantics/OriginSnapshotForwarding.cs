using System.Collections.Immutable;
using Khymics.Decompiler.Analysis.Origins;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 帧模型的第一块（docs/ORIGIN_ENGINE.md M4）：帧上整块拷贝出来的快照。
/// <c>memcpy(帧[K, K+n), 源, n)</c> 之后，从这段帧区间里再拷 / 再读的那几个字节就是源的对应字节——前提是到读的那一点为止，
/// 每条路上这段区间最后一次被写就是这次拷贝，而且源在其间没被改过。满足时把读的地址换成「源 + 区间内位移」。
/// 按值传的大结构体形参进了被调方先整颗拷到帧上（clang 的防御性拷贝）再从拷贝里取字段就是这样：
/// game_10 BattleData.ApplyLevelLoadRequest 的 <c>memcpy(帧, request, 280); memcpy(局部, 帧 + 24, 200)</c>。
///
/// 判据全是事实：地址由来源引擎的线性形给出（帧位移精确）；「最后一次写」是沿控制流的必经分析；
/// 源是按地址传入的值（形参）或静态存储块——前者被经它的写、把它交出去的调用改，后者还可能被任何调用改。
/// 只认整段区间除快照拷贝外没有别的写、地址也没交出去的帧区间（别的情形留给完整的帧模型）。
/// </summary>
internal static class OriginSnapshotForwarding
{
    private sealed record Snapshot(int Id, long Start, long Size, SemanticExpression Source, LinearForm SourceForm, OriginRoot SourceRoot, bool StaticSource);

    private enum Effect { None, Copy, Fill, Store, Call }

    public static SemanticMethod Apply(SemanticMethod method, OriginFacts facts, OriginTypes types, bool trace)
    {
        // 第一遍：每条语句对内存做了什么（地址按线性形）。
        var copies = new List<(int Block, int Index, LinearForm? Target, LinearForm? Source, long Size, SemanticExpression SourceExpression)>();
        var frameWrites = new List<(long Start, long End)>();
        var escaped = new List<long>();
        var exposedRoots = new HashSet<OriginRoot>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                switch (Classify(statement, out var call))
                {
                    case Effect.Copy when call!.Arguments is [var target, var source, var length] && SemanticConstants.TryInt64(length, out var size) && size > 0:
                        copies.Add((block.Id, index, OriginScope.FormOf(target), OriginScope.FormOf(source), size, source));
                        break;
                    case Effect.Copy or Effect.Fill:
                        // 长度不是常数的拷贝 / 填充：写到哪儿说不清，目的在帧上的话整段往后都算写过。
                        if (OriginScope.FormOf(call!.Arguments[0]) is { } unsized && facts.Classify(unsized) is { Kind: AddressKind.Frame } open)
                        {
                            frameWrites.Add((open.Offset, long.MaxValue));
                        }

                        if (call.Name == "call.memset"
                            && call.Arguments is [var filled, _, var fillLength]
                            && SemanticConstants.TryInt64(fillLength, out var fillSize)
                            && OriginScope.FormOf(filled) is { } fillForm
                            && facts.Classify(fillForm) is { Kind: AddressKind.Frame } fillAddress)
                        {
                            frameWrites.Add((fillAddress.Offset, fillAddress.Offset + fillSize));
                        }

                        break;
                    case Effect.Store when statement is SemanticStatement.StoreIntrinsic store:
                        if (StoreSite(store, facts) is { } site && facts.Classify(site.Address) is { Kind: AddressKind.Frame } stored)
                        {
                            frameWrites.Add((stored.Offset, stored.Offset + Math.Max(site.Size, 1)));
                        }

                        // 写下去的值里有帧地址 / 某个根上的地址：那块存储的地址存进了内存，之后谁都可能经它写。
                        foreach (var value in store.Arguments.Take(Math.Max(1, store.ValueCount)))
                        {
                            Expose(value, facts, escaped, exposedRoots);
                        }

                        break;
                    case Effect.Call:
                        foreach (var argument in CallArguments(statement))
                        {
                            Expose(argument, facts, escaped, exposedRoots);
                        }

                        break;
                }

                if (statement is SemanticStatement.Return { Value: { } returned })
                {
                    Expose(returned, facts, escaped, exposedRoots);
                }
            }
        }

        // 候选快照：目的是帧区间、源是按地址传入的值或静态存储块里的地址；这段帧区间除了正好整段的快照拷贝之外没被写过，地址也没交出去。
        var snapshots = new List<Snapshot>();
        var writers = new Dictionary<(int Block, int Index), Snapshot>();
        foreach (var (blockId, index, target, source, size, sourceExpression) in copies)
        {
            if (target is null || source is null
                || facts.Classify(target) is not { Kind: AddressKind.Frame } region
                || facts.Classify(source) is not { Kind: AddressKind.Rooted } from
                || types.TypeOf(from.Base) is not { Runtime: RuntimeKind.ValuePointer or RuntimeKind.StaticStorage } kind)
            {
                continue;
            }

            var start = region.Offset;
            var end = start + size;
            if (escaped.Any(address => address >= start && address < end)
                || frameWrites.Any(write => write.Start < end && start < write.End)
                || copies.Any(other => other.Target is { } otherTarget
                    && facts.Classify(otherTarget) is { Kind: AddressKind.Frame } otherRegion
                    && otherRegion.Offset < end
                    && start < otherRegion.Offset + other.Size
                    && (otherRegion.Offset != start || other.Size != size)))
            {
                continue;
            }

            var snapshot = new Snapshot(snapshots.Count, start, size, sourceExpression, source, from.Base, kind.Runtime == RuntimeKind.StaticStorage);
            snapshots.Add(snapshot);
            writers[(blockId, index)] = snapshot;
        }

        if (snapshots.Count == 0)
        {
            return method;
        }

        // 第二遍：沿控制流的必经分析——到每个点为止，哪些快照在每条路上都还原样（区间最后一次写是它、源没被改）。
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var order = SemanticFlow.ReversePostOrder(method);
        var predecessors = SemanticFlow.Predecessors(method, includeExceptionEdges: true);
        var exit = new Dictionary<int, HashSet<int>>();
        HashSet<int> Entry(int blockId)
        {
            HashSet<int>? joined = null;
            foreach (var predecessor in predecessors.GetValueOrDefault(blockId) ?? [])
            {
                if (!exit.TryGetValue(predecessor, out var state))
                {
                    continue;
                }

                if (joined is null)
                {
                    joined = [.. state];
                }
                else
                {
                    joined.IntersectWith(state);
                }
            }

            return blockId == method.EntryBlockId || joined is null ? [] : joined;
        }

        void Transfer(SemanticStatement statement, (int Block, int Index) at, HashSet<int> valid)
        {
            if (writers.TryGetValue(at, out var written))
            {
                valid.RemoveWhere(id => snapshots[id].Start == written.Start);
                valid.Add(written.Id);
                return;
            }

            if (valid.Count == 0)
            {
                return;
            }

            switch (Classify(statement, out var call))
            {
                case Effect.Copy or Effect.Fill:
                    Clobber(OriginScope.FormOf(call!.Arguments[0]));
                    break;
                case Effect.Store when statement is SemanticStatement.StoreIntrinsic store:
                    Clobber(StoreSite(store, facts)?.Address);
                    break;
                case Effect.Call:
                    // 被调方可以改静态存储；按地址传入的值只有交给了它（或地址早已外泄）才改得到。
                    var passed = CallArguments(statement)
                        .Select(OriginScope.FormOf)
                        .Where(form => form is not null && facts.Classify(form) is { Kind: AddressKind.Rooted })
                        .Select(form => facts.Classify(form!).Base)
                        .ToHashSet();
                    valid.RemoveWhere(id => snapshots[id].StaticSource
                        || passed.Contains(snapshots[id].SourceRoot)
                        || exposedRoots.Contains(snapshots[id].SourceRoot));
                    break;
            }

            void Clobber(LinearForm? address)
            {
                if (address is null)
                {
                    // 写到哪儿说不清：帧区间没外泄，碰不到；源可能被碰到。
                    valid.Clear();
                    return;
                }

                var written = facts.Classify(address);
                if (written.Kind == AddressKind.Rooted)
                {
                    var owner = types.TypeOf(written.Base);
                    valid.RemoveWhere(id => snapshots[id].SourceRoot.Equals(written.Base)
                        || snapshots[id].StaticSource && owner.Runtime == RuntimeKind.StaticStorage
                        || !owner.IsKnown && exposedRoots.Contains(snapshots[id].SourceRoot));
                }
                else if (written.Kind is not (AddressKind.Frame or AddressKind.StackRegion))
                {
                    valid.Clear();
                }
            }
        }

        for (var round = 0; round < 64; round++)
        {
            var changed = false;
            foreach (var blockId in order)
            {
                var valid = Entry(blockId);
                var statements = blocks[blockId].Statements;
                for (var index = 0; index < statements.Length; index++)
                {
                    Transfer(statements[index], (blockId, index), valid);
                }

                if (!exit.TryGetValue(blockId, out var before) || !before.SetEquals(valid))
                {
                    exit[blockId] = valid;
                    changed = true;
                }
            }

            if (!changed)
            {
                break;
            }
        }

        // 第三遍：从快照区间里再拷出去的，源换成「快照的源 + 区间内位移」；一处都没剩的快照拷贝本身删掉。
        var remaining = new Dictionary<int, int>();
        var forwarded = new Dictionary<(int Block, int Index), SemanticStatement>();
        foreach (var blockId in order)
        {
            var valid = Entry(blockId);
            var statements = blocks[blockId].Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                var statement = statements[index];
                if (!writers.ContainsKey((blockId, index))
                    && Classify(statement, out var call) == Effect.Copy
                    && call!.Arguments is [var target, var source, var length]
                    && SemanticConstants.TryInt64(length, out var size)
                    && OriginScope.FormOf(source) is { } from
                    && facts.Classify(from) is { Kind: AddressKind.Frame } read
                    && snapshots.FirstOrDefault(item => read.Offset >= item.Start && read.Offset + size <= item.Start + item.Size) is { } snapshot)
                {
                    if (valid.Contains(snapshot.Id) && statement is SemanticStatement.Expression expression)
                    {
                        var inner = read.Offset - snapshot.Start;
                        var replaced = inner == 0
                            ? snapshot.Source
                            : new SemanticExpression.Binary(
                                "+",
                                snapshot.Source,
                                new SemanticExpression.Constant(inner, new TypeConstraint.Integer(64, Signedness.Unknown, source.Evidence), source.Evidence),
                                source.Type,
                                source.Evidence);
                        forwarded[(blockId, index)] = expression with { Value = call with { Arguments = [target, replaced, length] } };
                        if (trace)
                        {
                            Console.Error.WriteLine($"[origin-land] {method.Method} 从帧上的快照（{snapshot.Size} 字节）里拷 {size} 字节 → 直接取自源 + {inner}");
                        }
                    }
                    else
                    {
                        remaining[snapshot.Id] = remaining.GetValueOrDefault(snapshot.Id) + 1;
                    }
                }

                Transfer(statement, (blockId, index), valid);
            }
        }

        if (forwarded.Count == 0)
        {
            return method;
        }

        // 还有没解析的读（load 访存点落在区间里）时快照留着。
        foreach (var site in facts.Sites)
        {
            if (!site.IsStore && facts.Classify(site.Address) is { Kind: AddressKind.Frame } loaded)
            {
                foreach (var snapshot in snapshots.Where(item => loaded.Offset < item.Start + item.Size && item.Start < loaded.Offset + Math.Max(site.Size, 1)))
                {
                    remaining[snapshot.Id] = remaining.GetValueOrDefault(snapshot.Id) + 1;
                }
            }
        }

        return AccessPathFolding.WithBlocks(method, method.Blocks.Select(block => block with
        {
            Statements =
            [
                .. block.Statements.SelectMany((statement, index) =>
                    writers.TryGetValue((block.Id, index), out var writer) && !remaining.ContainsKey(writer.Id)
                        ? []
                        : new[] { forwarded.GetValueOrDefault((block.Id, index), statement) })
            ]
        }));
    }

    private static Effect Classify(SemanticStatement statement, out SemanticExpression.RuntimeIntrinsic? call)
    {
        call = null;
        switch (statement)
        {
            case SemanticStatement.StoreIntrinsic:
                return Effect.Store;
            case SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memmove" } copy }:
                call = copy;
                return Effect.Copy;
            case SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.memset" } fill }:
                call = fill;
                return Effect.Fill;
        }

        return SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All).Any(IsCall) ? Effect.Call : Effect.None;
    }

    private static bool IsCall(SemanticExpression expression) =>
        expression is SemanticExpression.Call or SemanticExpression.NewObject
        || expression is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.StartsWith("call.", StringComparison.Ordinal);

    private static IEnumerable<SemanticExpression> CallArguments(SemanticStatement statement) =>
        SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All).SelectMany(node => node switch
        {
            SemanticExpression.Call call => call.Arguments.Concat(call.Receiver is { } receiver ? [receiver] : []),
            SemanticExpression.NewObject created => created.Arguments,
            SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic when name.StartsWith("call.", StringComparison.Ordinal) => intrinsic.Arguments,
            _ => []
        });

    /// <summary>一颗交出去的值（调用实参、写进内存的值、返回值）若是地址：帧上的记下位移，某个根上的记下那个根。</summary>
    private static void Expose(SemanticExpression value, OriginFacts facts, List<long> escaped, HashSet<OriginRoot> roots)
    {
        if (OriginScope.FormOf(value) is not { } form)
        {
            return;
        }

        var address = facts.Classify(form);
        if (address.Kind == AddressKind.Frame)
        {
            escaped.Add(address.Offset);
        }
        else if (address.Kind == AddressKind.Rooted)
        {
            roots.Add(address.Base);
        }
    }

    private static MemorySite? StoreSite(SemanticStatement.StoreIntrinsic store, OriginFacts facts)
    {
        MemorySite? found = null;
        foreach (var item in store.Evidence.Items)
        {
            if (item.SourceKind != Evidence.EvidenceSourceKind.Instruction || item.AddressStart is not { } address)
            {
                continue;
            }

            foreach (var site in facts.SitesAt(address).Where(site => site.IsStore))
            {
                if (found is not null && !ReferenceEquals(found, site))
                {
                    return null;
                }

                found = site;
            }
        }

        return found;
    }
}
