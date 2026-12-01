using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record FrameAddressSlotFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 帧上「只存过一次某个帧地址」的格子：从它读出来的永远是那个地址。
///
/// il2cpp 2021+ 把 <c>try/finally</c>（含 <c>lock</c>）编成 FinallyHelper：finally 体是按引用捕获（<c>[&amp;]</c>）的 lambda，
/// lambda 对象里一格一格存着被捕获局部的地址（<c>&amp;lockTaken</c>、<c>&amp;lockObject</c>），析构（或并进来的析构）
/// 经这些格子读写局部：<c>if (*cap0) Monitor.Exit(*cap1)</c>。地址一直待在内存里，帧变量恢复就把被捕获的局部当成逃逸的，
/// 留成裸访存；捕获格子本身还被按对象布局猜成假字段。
///
/// 把对这格的每一次读换成地址本身；这格不再有人读时，那次写也去掉（成对写只去掉那一半），被捕获的局部只剩直接访问，
/// 帧变量恢复照常收。判据：格子在帧上（入口 sp 加减常量）、恰被写过一次且写的是帧地址常量、这次写支配每一次读
/// （含异常边）、没有别的写盖到这格，也没有指向这格及其下方 256 字节内的帧地址交给调用 / 原语或存进内存。
/// 只看 IR 与帧布局，不认 helper 名字。
/// </summary>
public static class FrameAddressSlotFolding
{
    private const string LiveInPrefix = "未绑定的 SSA live-in ";
    // 体积不明的逃逸帧指针可能访问任意大小对象（>256B），不再硬编码 256B 上限。
    private const long ObjectReach = long.MaxValue;

    /// <summary>IL2CPP_TRACE_FRAMEADDR=1：每个存帧地址的格子为什么收 / 不收。</summary>
    private static readonly bool Trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAMEADDR") == "1";

    private sealed record Access(int Block, int Index, long Offset, long Width, int Lane, SemanticExpression? Value);

    public static FrameAddressSlotFoldingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var writes = new List<Access>();
        var escapes = new List<(long Offset, long Extent)>();
        var escapeSites = new List<(int Block, int Index)>();
        var context = method.Method.DeclaringType;
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                Scan(block.Id, index, block.Statements[index], definitions, writes, escapes, lookup, context);
                while (escapeSites.Count < escapes.Count)
                {
                    escapeSites.Add((block.Id, index));
                }
            }
        }

        if (writes.Count == 0)
        {
            return new FrameAddressSlotFoldingResult(method, 0);
        }

        var flow = new EscapeFlow(method);

        // 候选：8 字节、写的是帧地址常量、盖到这格的写写的都是这个地址。
        var candidates = new Dictionary<long, (List<Access> Writes, long Target)>();
        foreach (var write in writes)
        {
            if (candidates.ContainsKey(write.Offset)
                || write.Width != 8
                || write.Value is null
                || FrameOffset(write.Value, definitions, 0) is not { } target)
            {
                continue;
            }

            // 这格被写几次、每次写的都是同一个帧地址（一个方法里几段 foreach / using 的 FinallyHelper 先后摆在同一段栈上，
            // 捕获的又是同一格局部）：不管哪一次写到达，读出来的都是那个地址。别的写（别的值、别的宽度、只盖住一部分）才算改写。
            var overlapping = writes.Where(other => Overlaps(other.Offset, other.Width, write.Offset, 8)).ToList();
            var overwritten = overlapping
                .Where(other => !(other.Offset == write.Offset
                    && other.Width == 8
                    && other.Value is not null
                    && FrameOffset(other.Value, definitions, 0) == target))
                .ToArray();
            var reaching = escapes
                .Select((escaped, at) => (escaped.Offset, escaped.Extent, Site: escapeSites[at]))
                .Where(escaped => escaped.Offset <= write.Offset && write.Offset < escaped.Offset + escaped.Extent)
                // 交出去的时候这格还没写（复用这段栈的 sret 结果），或者交出去以后再也回不到读这格的地方、也回不到方法出口（foreign 异常的清理路）：
                // 那次调用碰不到读这格时看到的值。不看先后的话，同一段栈先装过结构体的 FinallyHelper 永远收不掉。
                .Where(escaped => overlapping.Exists(same => !flow.Harmless(escaped.Site, same, () => ReadsOf(method, write.Offset, definitions))))
                .Select(escaped => escaped.Offset)
                .ToArray();
            if (Trace)
            {
                Console.Error.WriteLine(
                    $"[frameaddr] {method.Method} 格 {write.Offset} 存 {target}：写 {overlapping.Count} 次，别的写 [{string.Join(",", overwritten.Select(other => $"{other.Offset}/{other.Width}"))}] 逃逸 [{string.Join(",", reaching)}]");
            }

            if (overwritten.Length > 0 || reaching.Length > 0)
            {
                continue;
            }

            candidates[write.Offset] = (overlapping, target);
        }

        if (candidates.Count == 0)
        {
            return new FrameAddressSlotFoldingResult(method, 0);
        }

        var dominators = SemanticDominators.WithExceptionEdges(method);
        if (FrameRoot(method) is not { } frameRoot)
        {
            return new FrameAddressSlotFoldingResult(method, 0);
        }

        // 成对读（`ldp x8, x9, [sp, #24]` 一次读回 lambda 对象里相邻的两格）：结果先落在一颗局部上，两格各经 load.compound_part 取。
        // 读发生在成对读那一句，支配关系按它的位置算。
        var pairLoads = new Dictionary<int, (int Block, int Index, long Offset)>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local pair,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: { Length: 1 or 2 } operands }
                    }
                    && definitions.ContainsKey(pair.Id)
                    && FrameOffset(operands[0], definitions, 0) is { } pairBase
                    && (operands.Length == 1 || SemanticConstants.TryInt64(operands[1], out _)))
                {
                    var displacement = operands.Length == 2 && SemanticConstants.TryInt64(operands[1], out var parsed) ? parsed : 0;
                    pairLoads[pair.Id] = (block.Id, index, pairBase + displacement);
                }
            }
        }

        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var stillRead = new HashSet<long>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            var changed = false;
            for (var index = 0; index < statements.Length; index++)
            {
                var statement = statements[index];
                var replaced = SemanticExpressionMap.Map(statement, expression =>
                {
                    if (expression is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part",
                            Arguments: [SemanticExpression.Local source, var laneIndex]
                        }
                        && pairLoads.TryGetValue(source.Id, out var pairLoad)
                        && SemanticConstants.TryInt64(laneIndex, out var lane)
                        && lane is 0 or 1
                        && candidates.TryGetValue(pairLoad.Offset + lane * 8, out var half))
                    {
                        if (!half.Writes.Any(write => Dominates(write, pairLoad.Block, pairLoad.Index, dominators)))
                        {
                            stillRead.Add(pairLoad.Offset + lane * 8);
                            return expression;
                        }

                        folded++;
                        return Address(frameRoot, half.Target, expression);
                    }

                    if (!TryLoad(expression, definitions, out var offset, out var width)
                        || !candidates.TryGetValue(offset, out var candidate))
                    {
                        return expression;
                    }

                    if (width is not (0 or 8) || !candidate.Writes.Any(write => Dominates(write, block.Id, index, dominators)))
                    {
                        stillRead.Add(offset);
                        return expression;
                    }

                    folded++;
                    return Address(frameRoot, candidate.Target, expression);
                });
                if (!ReferenceEquals(replaced, statement))
                {
                    statements = statements.SetItem(index, replaced);
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = statements };
            }
        }

        if (folded == 0)
        {
            return new FrameAddressSlotFoldingResult(method, 0);
        }

        // 没人再读的格子：那次写去掉（成对写换成只写另一半，单写整句删）。下标从后往前删，前面的下标不受影响。
        var dropped = new Dictionary<int, SortedDictionary<int, SemanticStatement?>>();
        foreach (var (offset, candidate) in candidates)
        {
            if (stillRead.Contains(offset) || RemainingReads(rewritten, method, offset, definitions, flow, candidate.Writes))
            {
                continue;
            }

            foreach (var write in candidate.Writes)
            {
                var block = rewritten.GetValueOrDefault(write.Block) ?? method.Blocks.First(item => item.Id == write.Block);
                if (block.Statements[write.Index] is not SemanticStatement.StoreIntrinsic store)
                {
                    continue;
                }

                var edits = dropped.TryGetValue(write.Block, out var existing) ? existing : dropped[write.Block] = [];
                if (store.Arguments.Length == 3 && !IsPairWithoutDisplacement(store, definitions, out _, out _))
                {
                    edits[write.Index] = null;
                }
                else if (!edits.ContainsKey(write.Index) && DropLane(store, write.Lane) is { } kept)
                {
                    edits[write.Index] = kept;
                }
                else if (edits.ContainsKey(write.Index))
                {
                    // 成对写两半都没人读：第二半到这里时整句删掉。
                    edits[write.Index] = null;
                }
            }
        }

        foreach (var (blockId, edits) in dropped)
        {
            var block = rewritten.GetValueOrDefault(blockId) ?? method.Blocks.First(item => item.Id == blockId);
            var statements = block.Statements;
            foreach (var (index, replacement) in edits.Reverse())
            {
                statements = replacement is null ? statements.RemoveAt(index) : statements.SetItem(index, replacement);
            }

            rewritten[blockId] = block with { Statements = statements };
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            result.AddBlock(rewritten.GetValueOrDefault(block.Id, block));
        }

        result.CopyMetadataFrom(method, copyDiagnostics: true);

        return new FrameAddressSlotFoldingResult(result, folded);
    }

    /// <summary>
    /// 被 FinallyHelper 的 lambda 按引用捕获的 <c>__this</c> / <c>method</c>：finally（fault）体里用到它们时，这两个形参的地址存进
    /// lambda 对象，clang 只能把形参放在帧上、每次用都读回来（<c>load(load(sp, 192), 32)</c> 这样取 RGCTX、<c>load(load(sp, 200), 16)</c> 取状态）。
    /// il2cpp 生成的 C++ 从不给 <c>__this</c> / <c>method</c> 赋值，捕获它们的 lambda 只读：那一格从入口那次写起一直是这个形参，
    /// 读它就是读形参。帧上的 helper 对象交给没内联的析构 / 再抛也不影响（<see cref="Apply"/> 因为那些逃逸不敢动存地址的格子，
    /// 形参这一格不用等它）。完全共享的泛型方法里这是整片残留的源头：MethodInfo 读不回来，RGCTX 一项都解不出。
    /// 判据：入口块里把 this / MethodInfo 存进帧上一格 8 字节；整个方法盖到这格的写只有这一次；这格的地址被存进过帧
    /// （按引用捕获的证据），除此之外没有直接交给调用、存进别处内存或赋给追不到的局部。
    /// </summary>
    public static FrameAddressSlotFoldingResult ForwardCapturedArguments(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var entry = method.Blocks.FirstOrDefault(block => block.Id == method.EntryBlockId);
        if (entry is null
            || !entry.Statements.Any(statement => statement is SemanticStatement.StoreIntrinsic store && store.Arguments.Take(Math.Max(0, store.Arguments.Length - 2)).Any(IsIncomingArgument)))
        {
            return new FrameAddressSlotFoldingResult(method, 0);
        }

        var definitions = SemanticDefinitions.Collect(method);
        var writes = new List<Access>();
        var escapes = new List<(long Offset, long Extent)>();
        var context = method.Method.DeclaringType;
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                Scan(block.Id, index, block.Statements[index], definitions, writes, escapes, lookup, context);
            }
        }

        var spills = new Dictionary<long, Access>();
        foreach (var spill in writes.Where(write => write.Block == entry.Id && write.Width == 8 && write.Value is { } value && IsIncomingArgument(value)))
        {
            if (writes.Count(other => Overlaps(other.Offset, other.Width, spill.Offset, 8)) == 1
                && IsCapturedOnly(method, spill.Offset, definitions))
            {
                spills[spill.Offset] = spill;
            }
        }

        if (spills.Count == 0)
        {
            return new FrameAddressSlotFoldingResult(method, 0);
        }

        var pairLoads = new Dictionary<int, long>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local pair,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: { Length: 1 or 2 } operands }
                }
                && definitions.ContainsKey(pair.Id)
                && FrameOffset(operands[0], definitions, 0) is { } pairBase)
            {
                if (operands.Length == 1)
                {
                    pairLoads[pair.Id] = pairBase;
                }
                else if (SemanticConstants.TryInt64(operands[1], out var displacement))
                {
                    pairLoads[pair.Id] = pairBase + displacement;
                }
            }
        }

        var folded = 0;
        var rewritten = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                var position = index;
                var replaced = SemanticExpressionMap.Map(statements[index], expression =>
                {
                    Access? spill = null;
                    if (expression is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part",
                            Arguments: [SemanticExpression.Local source, var laneIndex]
                        }
                        && pairLoads.TryGetValue(source.Id, out var pairOffset)
                        && SemanticConstants.TryInt64(laneIndex, out var lane)
                        && lane is 0 or 1)
                    {
                        spill = spills.GetValueOrDefault(pairOffset + lane * 8);
                    }
                    else if (TryLoad(expression, definitions, out var offset, out var width) && width is 0 or 8)
                    {
                        spill = spills.GetValueOrDefault(offset);
                    }

                    if (spill is null || block.Id == spill.Block && position <= spill.Index)
                    {
                        return expression;
                    }

                    folded++;
                    return spill.Value!;
                });
                if (!ReferenceEquals(replaced, statements[index]))
                {
                    statements = statements.SetItem(index, replaced);
                }
            }

            rewritten.Add(ReferenceEquals(statements, block.Statements) ? block : block with { Statements = statements });
        }

        return folded == 0
            ? new FrameAddressSlotFoldingResult(method, 0)
            : new FrameAddressSlotFoldingResult(AccessPathFolding.WithBlocks(method, rewritten), folded);
    }

    private static bool IsIncomingArgument(SemanticExpression value) =>
        value is SemanticExpression.Parameter { Index: -1 } or SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo", Arguments.IsDefaultOrEmpty: true };

    /// <summary>
    /// 这格的地址只以两种样子出现：读写它自己的地址操作数，和存进帧上别的格子的值（至少一次）。
    /// 直接交给调用、存进帧外的内存、赋给被赋过几次的局部都不算——那是把这格当缓冲区用，里面的值说不准。
    /// </summary>
    private static bool IsCapturedOnly(SemanticMethod method, long slot, Dictionary<int, SemanticExpression> definitions)
    {
        bool Leaks(SemanticExpression expression) =>
            FrameOffset(expression, definitions, 0) == slot
            || expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" or "load.compound_part" }
                && SemanticExpressionWalk.Children(expression).Any(Leaks);

        var captured = false;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            switch (statement)
            {
                case SemanticStatement.StoreIntrinsic { Arguments: { Length: >= 2 } operands } store:
                {
                    var valueCount = FrameByteIntervals.ValueOperandCount(store);
                    if (valueCount >= operands.Length)
                    {
                        return false;
                    }

                    var onFrame = FrameOffset(operands[valueCount], definitions, 0) is not null;
                    for (var i = 0; i < valueCount; i++)
                    {
                        var value = operands[i];
                        if (FrameOffset(value, definitions, 0) == slot)
                        {
                            if (!onFrame)
                            {
                                return false;
                            }

                            captured = true;
                        }
                        else if (Leaks(value))
                        {
                            return false;
                        }
                    }

                    break;
                }

                case SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value } when FrameOffset(value, definitions, 0) == slot:
                    if (!definitions.ContainsKey(local.Id))
                    {
                        return false;
                    }

                    break;
                default:
                    if (SemanticExpressionWalk.Roots(statement).Any(Leaks))
                    {
                        return false;
                    }

                    break;
            }
        }

        return captured;
    }

    /// <summary>方法里读这一格的全部位置。</summary>
    private static List<(int Block, int Index)> ReadsOf(
        SemanticMethod method,
        long slot,
        Dictionary<int, SemanticExpression> definitions)
    {
        var reads = new List<(int Block, int Index)>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (SemanticExpressionWalk.All(block.Statements[index]).Any(node => TryLoad(node, definitions, out var offset, out var _) && offset == slot))
                {
                    reads.Add((block.Id, index));
                }
            }
        }

        return reads;
    }

    /// <summary>块图上的先后：哪次逃逸碰不到某一格的写和读。</summary>
    private sealed class EscapeFlow(SemanticMethod method)
    {
        private readonly Dictionary<int, HashSet<int>> _reachable = [];
        private readonly HashSet<int> _returning = Returning(method);

        public bool Harmless(
            (int Block, int Index) escape,
            Access write,
            Func<List<(int Block, int Index)>> reads)
        {
            if (!Reaches((write.Block, write.Index), escape))
            {
                return true;
            }

            return !_returning.Contains(escape.Block)
                && !reads().Exists(read => Reaches(escape, read));
        }

        public bool Reaches((int Block, int Index) from, (int Block, int Index) to) =>
            from.Block == to.Block && from.Index < to.Index
            || ReachableFrom(from.Block).Contains(to.Block);

        /// <summary>从这块的后继出发走得到的块（走回自己才算自己）。</summary>
        private HashSet<int> ReachableFrom(int start)
        {
            if (_reachable.TryGetValue(start, out var known))
            {
                return known;
            }

            var blocks = method.Blocks.ToDictionary(block => block.Id);
            var seen = new HashSet<int>();
            var pending = new Stack<int>(SemanticReachability.Successors(blocks[start]));
            while (pending.TryPop(out var id))
            {
                if (seen.Add(id) && blocks.TryGetValue(id, out var block))
                {
                    foreach (var next in SemanticReachability.Successors(block))
                    {
                        pending.Push(next);
                    }
                }
            }

            return _reachable[start] = seen;
        }

        /// <summary>走得到 <c>return</c> 的块。</summary>
        private static HashSet<int> Returning(SemanticMethod method)
        {
            var predecessors = new Dictionary<int, List<int>>();
            var returning = new HashSet<int>();
            var pending = new Stack<int>();
            foreach (var block in method.Blocks)
            {
                foreach (var next in SemanticReachability.Successors(block))
                {
                    (predecessors.TryGetValue(next, out var list) ? list : predecessors[next] = []).Add(block.Id);
                }

                if (block.Statements.LastOrDefault() is SemanticStatement.Return && returning.Add(block.Id))
                {
                    pending.Push(block.Id);
                }
            }

            while (pending.TryPop(out var id))
            {
                foreach (var previous in predecessors.GetValueOrDefault(id, []))
                {
                    if (returning.Add(previous))
                    {
                        pending.Push(previous);
                    }
                }
            }

            return returning;
        }
    }

    /// <summary>
    /// 末趟清理：帧上没有任何读、也没有交出去的帧地址够得着的格子，写进去的值没人用，写本身删掉（成对写只删那一半）。
    /// 前面各趟把帧读都收成局部之后，剩下的裸帧写（<c>V = NULL</c> 一类的开帧清零）就是这种。方法里只要还有说不清读哪里的帧读
    /// （帧地址加变量下标）就整趟不动。判据只看 IR 里的读写与逃逸，与 helper 无关。
    /// </summary>
    public static FrameAddressSlotFoldingResult RemoveUnreadStores(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var writes = new List<Access>();
        var escapes = new List<(long Offset, long Extent)>();
        var returns = new List<(long Offset, long Extent)>();
        var context = method.Method.DeclaringType;
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                Scan(block.Id, index, block.Statements[index], definitions, writes, escapes, lookup, context, returns);
            }
        }

        // 帧上的局部都收完了也可能剩这种写（`stp x30, xzr, [sp, #-16]!` 里 sret 槽的清零，基址就是入口 sp）。
        if (writes.Count == 0 && returns.Count == 0)
        {
            return new FrameAddressSlotFoldingResult(method, 0);
        }

        var reads = new List<(long Offset, long Width)>();
        // 出参区保护：可能被调方读到的栈传实参（NSAA）绝不可当未读死写删除。
        foreach (var (outStart, outEnd) in StackArgumentBinding.OutgoingReads(method, definitions))
        {
            if (outEnd > outStart)
            {
                reads.Add((outStart, outEnd - outStart));
            }
        }

        foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is not SemanticExpression.RuntimeIntrinsic { Name: var name } load
                || !name.StartsWith("load.", StringComparison.Ordinal))
            {
                continue;
            }

            long? start = load.Arguments.Length switch
            {
                1 => FrameOffset(load.Arguments[0], definitions, 0),
                2 when SemanticConstants.TryInt64(load.Arguments[1], out var displacement) => FrameOffset(load.Arguments[0], definitions, 0) + displacement,
                _ => null
            };
            if (start is { } at)
            {
                reads.Add((at, FrameByteIntervals.ConservativeLoadWidth(load, lookup, context)));
            }
            else if (load.Arguments.Any(argument => SemanticExpressionWalk.All(argument).Any(node => FrameOffset(node, definitions, 0) is not null)))
            {
                // 读帧上说不清的位置：哪一格都可能被它读到。
                return new FrameAddressSlotFoldingResult(method, 0);
            }
        }

        // 结果缓冲那几个字节没人读、地址也没另外交出去：这次调用的结果没人要，缓冲从调用上拿掉（完全共享体里经 invoker 调返回 bool 的
        // 方法、结果丢弃：留着它，`fp - 20` 这句地址和帧基址就一直有人引用，产物里多两句 `long num = 0 - 96; long num2 = num - 20;`）。
        // 还有人读的缓冲照旧挡着盖到它的写。
        var unread = returns
            .Where(buffer => !reads.Any(read => Overlaps(read.Offset, read.Width, buffer.Offset, buffer.Extent))
                && !escapes.Any(escaped => Overlaps(escaped.Offset, escaped.Extent, buffer.Offset, buffer.Extent)))
            .ToHashSet();
        escapes.AddRange(returns.Where(buffer => !unread.Contains(buffer)));

        var dead = new Dictionary<int, SortedDictionary<int, SemanticStatement?>>();
        var removed = 0;
        foreach (var write in writes)
        {
            if (write.Lane < 0
                || reads.Any(read => Overlaps(read.Offset, read.Width, write.Offset, write.Width))
                || escapes.Any(escaped => Overlaps(escaped.Offset, escaped.Extent, write.Offset, write.Width)))
            {
                continue;
            }

            var block = method.Blocks.First(item => item.Id == write.Block);
            if (block.Statements[write.Index] is not SemanticStatement.StoreIntrinsic store)
            {
                continue;
            }

            var edits = dead.TryGetValue(write.Block, out var existing) ? existing : dead[write.Block] = [];
            if (store.Arguments.Length is 2 or 3 && !IsPairWithoutDisplacement(store, definitions, out _, out _))
            {
                edits[write.Index] = null;
                removed++;
            }
            else if (!edits.ContainsKey(write.Index) && DropLane(store, write.Lane) is { } kept)
            {
                // 成对写两半都没人读：第二半到这里时整句删掉。
                edits[write.Index] = kept;
                removed++;
            }
            else if (edits.TryGetValue(write.Index, out var half) && half is not null)
            {
                edits[write.Index] = null;
            }
        }

        if (removed == 0 && unread.Count == 0)
        {
            return new FrameAddressSlotFoldingResult(method, 0);
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            if (dead.TryGetValue(block.Id, out var edits))
            {
                foreach (var (index, replacement) in edits.Reverse())
                {
                    statements = replacement is null ? statements.RemoveAt(index) : statements.SetItem(index, replacement);
                }
            }

            for (var index = 0; index < statements.Length && unread.Count > 0; index++)
            {
                var rewritten = SemanticExpressionRewrite.Statement(
                    statements[index],
                    expression => expression is SemanticExpression.Call { StructureReturn: { } buffer } call
                        && FrameOffset(buffer, definitions, 0) is { } offset
                        && ResultBytes(call.Type, lookup, context) is { } bytes
                        && unread.Contains((offset, bytes))
                            ? call with { StructureReturn = null }
                            : expression);
                if (!ReferenceEquals(rewritten, statements[index]))
                {
                    statements = statements.SetItem(index, rewritten);
                    removed++;
                }
            }

            result.AddBlock(statements == block.Statements ? block : block with { Statements = statements });
        }

        result.CopyMetadataFrom(method, copyDiagnostics: true);
        return new FrameAddressSlotFoldingResult(result, removed);
    }

    /// <summary>
    /// 一条语句里的帧写（每条 lane 一项）与逃逸的帧地址：交给调用 / 原语的实参、存进内存的值、返回值。
    /// 读写的地址操作数不算逃逸；把帧地址赋给局部也不算（局部的用处另外看）。
    /// </summary>
    /// <param name="returns">给出时，落在帧上、量得出结果体积的调用结果缓冲记在这里（那是一次写），不算逃逸。</param>
    private static void Scan(
        int block,
        int index,
        SemanticStatement statement,
        Dictionary<int, SemanticExpression> definitions,
        List<Access> writes,
        List<(long Offset, long Extent)> escapes,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        List<(long Offset, long Extent)>? returns = null)
    {
        void Escaping(SemanticExpression expression) => FindEscapes(expression, definitions, escapes, lookup, context, returns: returns);
        switch (statement)
        {
            case SemanticStatement.StoreIntrinsic store:
            {
                var lanes = Lanes(store, lookup, context);
                if (store.Arguments.Length >= 3
                    && SemanticConstants.TryInt64(store.Arguments[^1], out var displacement)
                    && FrameOffset(store.Arguments[^2], definitions, 0) is { } baseOffset)
                {
                    for (var lane = 0; lane < lanes.Count; lane++)
                    {
                        writes.Add(new Access(block, index, baseOffset + displacement + lanes[lane].Start, lanes[lane].Width, lane, store.Arguments[lane]));
                    }

                    if (lanes.Count == 0)
                    {
                        // 宽度说不清的帧写：按 16 字节记，挡住附近的候选。
                        writes.Add(new Access(block, index, baseOffset + displacement, 16, -1, null));
                    }
                }
                else if (IsPairWithoutDisplacement(store, definitions, out var pairOffset, out var pairStride))
                {
                    // 成对写、地址整个在基址里（`add x21, sp, #144; stp x1, x0, [x21]`）：没有位移那一项。
                    writes.Add(new Access(block, index, pairOffset, pairStride, 0, store.Arguments[0]));
                    writes.Add(new Access(block, index, pairOffset + pairStride, pairStride, 1, store.Arguments[1]));
                    Escaping(store.Arguments[0]);
                    Escaping(store.Arguments[1]);
                    return;
                }
                else if (store.Arguments is [var whole, var wholeBase] && FrameOffset(wholeBase, definitions, 0) is { } wholeOffset)
                {
                    // 没有位移的单写（`str q0, [sp]`）。
                    writes.Add(new Access(block, index, wholeOffset, store.AccessWidth > 0 ? store.AccessWidth : 16, 0, whole));
                    Escaping(whole);
                    return;
                }
                else if (store.Arguments.Length >= 2)
                {
                    // 地址说不清（帧地址加变量下标）：里面出现的帧地址都当逃逸，挡住它上方的候选。
                    Escaping(store.Arguments[^2]);
                }

                for (var lane = 0; lane < store.Arguments.Length - 2; lane++)
                {
                    Escaping(store.Arguments[lane]);
                }

                return;
            }
            // throw 的操作数是托管堆上的异常对象：帧地址出现在这里只能是 IR 已经错了，不是地址交出去。
            case SemanticStatement.Throw { Value: var thrown } when FrameOffset(thrown, definitions, 0) is not null:
                return;
            case SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                when FrameOffset(value, definitions, 0) is { } assigned:
                // 单一定义的局部按定义式看它的每处用法；被赋过几次的局部追不到用处，当逃逸。
                if (!definitions.ContainsKey(local.Id))
                {
                    escapes.Add((assigned, ObjectReach));
                }

                return;
        }

        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            Escaping(root);
        }
    }

    /// <summary>
    /// 不在读的地址位置上的帧地址都算逃逸；读的地址操作数里面不再往下看。逃逸范围：按引用交给调用的实参、sret 结果槽
    /// 按那个值类型的体积；量不出体积的一律 <see cref="ObjectReach"/>。
    /// </summary>
    private static void FindEscapes(
        SemanticExpression expression,
        Dictionary<int, SemanticExpression> definitions,
        List<(long Offset, long Extent)> escapes,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        long extent = ObjectReach,
        List<(long Offset, long Extent)>? returns = null)
    {
        if (FrameOffset(expression, definitions, 0) is { } offset)
        {
            escapes.Add((offset, extent));
            return;
        }

        switch (expression)
        {
            // GC 写屏障只记一笔「这个地址刚被写过」，不经它读写、也不留着它。
            case SemanticExpression.RuntimeIntrinsic { Name: var barrier, Arguments: [var target, var stored] }
                when barrier.StartsWith("il2cpp.write_barrier", StringComparison.Ordinal):
                if (FrameOffset(target, definitions, 0) is null)
                {
                    FindEscapes(target, definitions, escapes, lookup, context, returns: returns);
                }

                FindEscapes(stored, definitions, escapes, lookup, context, returns: returns);
                return;
            // 常量长度的 memcpy：只碰 [dst, dst+n) 与 [src, src+n)，指针不留下。
            case SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memmove", Arguments: [var destination, var source, var count] }
                when SemanticConstants.TryInt64(count, out var length) && length > 0:
                FindEscapes(destination, definitions, escapes, lookup, context, length, returns);
                FindEscapes(source, definitions, escapes, lookup, context, length, returns);
                return;
            case SemanticExpression.RuntimeIntrinsic { Name: var name } load
                when name.StartsWith("load.", StringComparison.Ordinal) && load.Arguments.Length is 1 or 2:
                if (FrameOffset(load.Arguments[0], definitions, 0) is null)
                {
                    FindEscapes(load.Arguments[0], definitions, escapes, lookup, context, returns: returns);
                }

                return;
            case SemanticExpression.Call call:
                if (call.Receiver is { } receiver)
                {
                    FindEscapes(receiver, definitions, escapes, lookup, context, Extent(call.Method?.DeclaringType, lookup, context), returns);
                }

                if (call.StructureReturn is { } structureReturn)
                {
                    // 结果缓冲（sret、invoker 的 ret）：被调方只往里填结果，不读它、也不留着这个地址——是一次写，不是逃逸。
                    if (returns is not null
                        && FrameOffset(structureReturn, definitions, 0) is { } buffer
                        && ResultBytes(call.Type, lookup, context) is { } bytes)
                    {
                        returns.Add((buffer, bytes));
                    }
                    else
                    {
                        FindEscapes(structureReturn, definitions, escapes, lookup, context, Extent(call.Type, lookup, context), returns);
                    }
                }

                for (var index = 0; index < call.Arguments.Length; index++)
                {
                    var parameter = call.ParameterTypes.IsDefault || index >= call.ParameterTypes.Length ? null : call.ParameterTypes[index];
                    FindEscapes(call.Arguments[index], definitions, escapes, lookup, context, Extent(parameter, lookup, context), returns);
                }

                return;
        }

        foreach (var child in SemanticExpressionWalk.Children(expression))
        {
            FindEscapes(child, definitions, escapes, lookup, context, returns: returns);
        }
    }

    /// <summary>这种类型的结果写进缓冲占几个字节；量不出（类型形参、没定型）为空。</summary>
    private static long? ResultBytes(TypeConstraint? type, IInstanceFieldLookup? lookup, TypeKey context) =>
        type switch
        {
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
            TypeConstraint.Integer { Width: > 0 } integer => (integer.Width + 7) / 8,
            TypeConstraint.Float { Width: > 0 } floating => floating.Width / 8,
            TypeConstraint.Enum { Underlying: { } underlying } => ResultBytes(underlying, lookup, context),
            TypeConstraint.ManagedValue { Type: var key } when lookup?.UnboxedInstanceSize(key, context) is { } size and > 0 => size,
            _ => null
        };

    private static long Extent(TypeConstraint? type, IInstanceFieldLookup? lookup, TypeKey context) =>
        type switch
        {
            TypeConstraint.ManagedByRef { Type: { } referent } => Extent(referent, lookup, context),
            TypeConstraint.ManagedValue { Type: var value } => Extent(value, lookup, context),
            _ => ObjectReach
        };

    private static long Extent(TypeKey? type, IInstanceFieldLookup? lookup, TypeKey context) =>
        type is { } key && lookup?.UnboxedInstanceSize(key, context) is { } size and > 0 ? size : ObjectReach;

    /// <summary>每条 lane 在这次写里的起点与宽度：成对写按 abi.pair-stride，单写按指令宽度。说不清返回空。</summary>
    private static List<(long Start, long Width)> Lanes(SemanticStatement.StoreIntrinsic store, IInstanceFieldLookup? lookup, TypeKey context)
    {
        var values = store.Arguments.Length - 2;
        if (values == 1 && (store.AccessWidth > 0 ? store.AccessWidth : ValueWidth(store.Arguments[0], lookup, context)) is > 0 and var width)
        {
            return [(0, width)];
        }

        if (values == 2 && PairStride(store) is { } stride)
        {
            return [(0, stride), (stride, stride)];
        }

        return [];
    }

    /// <summary>写指令宽度丢了时按值的形状推：读出来的值按那次读的宽度，否则按类型；推不出返回 0。</summary>
    private static long ValueWidth(SemanticExpression value, IInstanceFieldLookup? lookup, TypeKey context) =>
        value switch
        {
            SemanticExpression.RuntimeIntrinsic { AccessWidth: > 0 } load => load.AccessWidth,
            _ => value.Type switch
            {
                TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
                TypeConstraint.Integer { Width: > 0 } integer => integer.Width / 8,
                TypeConstraint.Float { Width: > 0 } floating => floating.Width / 8,
                TypeConstraint.ManagedValue { Type: var key } => lookup?.UnboxedInstanceSize(key, context) ?? 0,
                _ => 0
            }
        };

    private static long? PairStride(SemanticStatement statement)
    {
        foreach (var item in statement.Evidence.Items)
        {
            if (item.RuleId == "abi.pair-stride" && long.TryParse(item.Note, out var stride) && stride is 4 or 8 or 16)
            {
                return stride;
            }
        }

        return null;
    }

    /// <summary><c>store.compound(v0, v1, 基址)</c>：两个值、地址整个在基址里（没有位移项）的成对帧写。</summary>
    private static bool IsPairWithoutDisplacement(
        SemanticStatement.StoreIntrinsic store,
        Dictionary<int, SemanticExpression> definitions,
        out long offset,
        out long stride)
    {
        offset = 0;
        stride = 0;
        if (store.Name != "store.compound"
            || store.Arguments is not [_, _, var address]
            || SemanticConstants.TryInt64(address, out _)
            || FrameOffset(address, definitions, 0) is not { } start
            || PairStride(store) is not { } step)
        {
            return false;
        }

        offset = start;
        stride = step;
        return true;
    }

    /// <summary>成对写去掉一条 lane，换成只写另一条的单写；说不清 lane 的布局时返回 null（保留原样）。</summary>
    private static SemanticStatement? DropLane(SemanticStatement.StoreIntrinsic store, int lane)
    {
        // 没有位移项的成对写（见 IsPairWithoutDisplacement）：留下的那一半位移是 0 或一个步长。
        if (store is { Name: "store.compound", Arguments: [var first, var second, var address] }
            && !SemanticConstants.TryInt64(address, out _)
            && PairStride(store) is { } step
            && lane is 0 or 1)
        {
            return new SemanticStatement.StoreIntrinsic(
                "store.unknown",
                [lane == 0 ? second : first, address, new SemanticExpression.Constant(lane == 0 ? step : 0L, address.Type, address.Evidence)],
                store.Evidence)
            {
                AccessWidth = (int)step
            };
        }

        if (store.Arguments.Length != 4 || PairStride(store) is not { } stride || lane is not (0 or 1))
        {
            return null;
        }

        if (!SemanticConstants.TryInt64(store.Arguments[3], out var displacement))
        {
            return null;
        }

        var keptValue = store.Arguments[1 - lane];
        var keptDisplacement = displacement + (lane == 0 ? stride : 0);
        return new SemanticStatement.StoreIntrinsic(
            "store.unknown",
            [keptValue, store.Arguments[2], new SemanticExpression.Constant(keptDisplacement, store.Arguments[3].Type, store.Arguments[3].Evidence)],
            store.Evidence)
        {
            AccessWidth = (int)stride
        };
    }

    /// <summary>帧上的读：<c>load.*(地址)</c> 或 <c>load.*(基址, 位移)</c>，地址是帧地址常量。</summary>
    private static bool TryLoad(SemanticExpression expression, Dictionary<int, SemanticExpression> definitions, out long offset, out int width)
    {
        offset = 0;
        width = 0;
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load)
        {
            return false;
        }

        width = load.AccessWidth;
        switch (load.Arguments.Length)
        {
            case 1 when FrameOffset(load.Arguments[0], definitions, 0) is { } direct:
                offset = direct;
                return true;
            case 2 when SemanticConstants.TryInt64(load.Arguments[1], out var displacement)
                && FrameOffset(load.Arguments[0], definitions, 0) is { } baseOffset:
                offset = baseOffset + displacement;
                return true;
            default:
                return false;
        }
    }

    private static bool RemainingReads(
        Dictionary<int, SemanticBlock> rewritten,
        SemanticMethod method,
        long offset,
        Dictionary<int, SemanticExpression> definitions,
        EscapeFlow flow,
        List<Access> writes)
    {
        foreach (var block in method.Blocks)
        {
            var current = rewritten.GetValueOrDefault(block.Id, block);
            for (var index = 0; index < current.Statements.Length; index++)
            foreach (var expression in SemanticExpressionWalk.All(current.Statements[index]))
            {
                if (expression is SemanticExpression.RuntimeIntrinsic { Name: var name } load
                    && name.StartsWith("load.", StringComparison.Ordinal)
                    && load.Arguments.Length is 1 or 2)
                {
                    var start = load.Arguments.Length == 2 && SemanticConstants.TryInt64(load.Arguments[1], out var displacement)
                        ? FrameOffset(load.Arguments[0], definitions, 0) + displacement
                        : FrameOffset(load.Arguments[0], definitions, 0);
                    var width = FrameByteIntervals.ConservativeLoadWidth(load);
                    // 这次写到不了的读（复用这段栈的上一颗值，读在写之前）不是读这次写的。
                    if (start is not null && !writes.Exists(write => flow.Reaches((write.Block, write.Index), (block.Id, index))))
                    {
                        continue;
                    }

                    if (start is { } at ? Overlaps(at, width, offset, 8) : SemanticExpressionWalk.All(load.Arguments[0]).Any(node => FrameOffset(node, definitions, 0) is not null))
                    {
                        // 读到这格，或读的是帧上说不清的位置：那次写得留着。
                        return true;
                    }
                }
            }
        }

        return false;
    }

    /// <summary>相对入口 sp 的帧位移：入口 sp（live-in）加减常量，或定义成那样的局部。</summary>
    internal static long? FrameOffset(SemanticExpression expression, Dictionary<int, SemanticExpression> definitions, int depth)
    {
        if (depth > 8)
        {
            return null;
        }

        // 入口 sp 的 live-in 已经丢成占位之后的开帧（`default - N`、`writeback(default, -N)`）：还是那一帧，位移照样从入口 sp 算。
        // 完全共享的方法体（帧里有动态 alloca、帧基址经 x29 取）到末趟都是这个样子；只认 live-in 的话这些方法的帧对这里整个不可见。
        if (FramePointerAddressFolding.TryLostStackPointer(expression, out var lost))
        {
            return lost;
        }

        switch (expression)
        {
            case SemanticExpression.Unknown unknown when IsStackPointerLiveIn(unknown.Reason):
                return 0;
            case SemanticExpression.Local local when definitions.TryGetValue(local.Id, out var defined):
                return FrameOffset(defined, definitions, depth + 1);
            case SemanticExpression.Binary { Operator: "+" } binary when SemanticConstants.TryInt64(binary.Left, out var left):
                return FrameOffset(binary.Right, definitions, depth + 1) + left;
            case SemanticExpression.Binary { Operator: "+" or "-" } binary when SemanticConstants.TryInt64(binary.Right, out var right):
                return FrameOffset(binary.Left, definitions, depth + 1) + (binary.Operator == "-" ? -right : right);
            // 预变址写回（stp x29, x30, [sp, #-N]!）的结果就是写回后的地址。
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.store_writeback" or "arm64.address_writeback", Arguments: [var written, var delta] }
                when SemanticConstants.TryInt64(delta, out var step):
                return FrameOffset(written, definitions, depth + 1) + step;
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var a, var b] }:
                return SemanticConstants.TryInt64(b, out var addB) ? FrameOffset(a, definitions, depth + 1) + addB
                    : SemanticConstants.TryInt64(a, out var addA) ? FrameOffset(b, definitions, depth + 1) + addA
                    : null;
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.sub", Arguments: [var a, var b] } when SemanticConstants.TryInt64(b, out var sub):
                return FrameOffset(a, definitions, depth + 1) - sub;
            default:
                return null;
        }
    }

    private static bool IsStackPointerLiveIn(string reason)
    {
        if (!reason.StartsWith(LiveInPrefix, StringComparison.Ordinal))
        {
            return false;
        }

        var rest = reason.AsSpan(LiveInPrefix.Length);
        var hash = rest.IndexOf('#');
        return (hash >= 0 ? rest[..hash] : rest) is "sp";
    }

    /// <summary>方法里表示帧的那个局部：定义成帧地址的单一定义局部里位移最低的（开完帧之后的 sp）。</summary>
    private static (SemanticExpression Root, long Offset)? FrameRoot(SemanticMethod method)
    {
        var definitions = SemanticDefinitions.Collect(method);
        (SemanticExpression Root, long Offset)? best = null;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local }
                && definitions.ContainsKey(local.Id)
                && FrameOffset(local, definitions, 0) is { } offset
                && (best is null || offset < best.Value.Offset))
            {
                best = (local, offset);
            }
        }

        return best;
    }

    /// <summary>帧地址写成 <c>root + (target - root 位移)</c>，类型沿用原来那次读的结果类型。</summary>
    private static SemanticExpression Address((SemanticExpression Root, long Offset) frame, long target, SemanticExpression load)
    {
        var delta = target - frame.Offset;
        return delta == 0
            ? frame.Root
            : new SemanticExpression.Binary(
                "+",
                new SemanticExpression.Constant(delta, frame.Root.Type, load.Evidence),
                frame.Root,
                frame.Root.Type,
                load.Evidence);
    }

    private static bool Overlaps(long start, long width, long otherStart, long otherWidth)
    {
        var end = width == long.MaxValue || (width > 0 && start > long.MaxValue - width) ? long.MaxValue : start + width;
        var otherEnd = otherWidth == long.MaxValue || (otherWidth > 0 && otherStart > long.MaxValue - otherWidth) ? long.MaxValue : otherStart + otherWidth;
        return start < otherEnd && otherStart < end;
    }

    private static bool Dominates(Access write, int block, int index, Dictionary<int, HashSet<int>> dominators) =>
        write.Block == block
            ? write.Index < index
            : dominators.TryGetValue(block, out var owners) && owners.Contains(write.Block);

}
